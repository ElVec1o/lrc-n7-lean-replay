// n7conv.rs : converts a zf certificate (region + stream) into piece files for the Lean checker N7K4.Check,
// simulating that checker EXACTLY (same arithmetic on (p,q) entries, same index-list updates, same leaf test).
// usage: n7conv REGION CERT OUTDIR N [CHECKONLY]
//   N = maximal number of tokens-nodes (splits + leaves + holes) per piece.
// Output (OUTDIR): region.txt, pieces.txt (4 lines per piece, descending id so that children come first), summary.txt
use std::cmp::Ordering;
use std::io::{BufRead, BufReader, Write};

type U = u128;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct E { p: U, q: U }
const INF: E = E { p: 0, q: 1 };
const ONE: E = E { p: 1, q: 1 };

fn gcd(mut a: U, mut b: U) -> U { while b != 0 { let t = a % b; a = b; b = t; } a }
fn red(p: U, q: U) -> E { let g = gcd(p, q); E { p: p / g, q: q / g } }
fn wmul(a: U, b: U) -> (U, U) {
    let (a0, a1) = (a as u64 as U, a >> 64); let (b0, b1) = (b as u64 as U, b >> 64);
    let ll = a0 * b0; let lh = a0 * b1; let hl = a1 * b0; let hh = a1 * b1;
    let (mid, c1) = lh.overflowing_add(hl);
    let (lo, c2) = ll.overflowing_add(mid << 64);
    let hi = hh + (mid >> 64) + ((c1 as U) << 64) + (c2 as U);
    (hi, lo)
}
fn mule(x: E, y: E) -> E {
    // mirrors Lean `mulE`: reduce the product by its gcd, then the digit is `noB` if a part does not fit in 128 bits.
    // All entries are reduced fractions, so gcd(xp*yp, xq*yq) = gcd(xp,yq)*gcd(yp,xq) and the reduced product
    // is (xp/g1)*(yp/g2) / ((xq/g2)*(yq/g1)); a u128 overflow of a part means the part is >= 2^128 = T, i.e. noB.
    if x.p == 0 || y.p == 0 { return INF; }
    let g1 = gcd(x.p, y.q); let g2 = gcd(y.p, x.q);
    let p = (x.p / g1).checked_mul(y.p / g2); let q = (x.q / g2).checked_mul(y.q / g1);
    match (p, q) { (Some(p), Some(q)) => E { p, q }, _ => INF }
}
// x < y as fractions (y may be INF => true if x finite)
fn lt(x: E, y: E) -> bool {
    if x.p == 0 { return false; }
    if y.p == 0 { return true; }
    wmul(x.p, y.q) < wmul(y.p, x.q)
}
type Mat = [E; 64];
fn ident() -> Mat { let mut m = [INF; 64]; for a in 0..8 { m[9 * a] = ONE; } m }

// the update rule of the Lean checker: for k in idxs: M[k] := mulE (mulE Mold[a][i] c) Mold[j][b]
fn cand(m: &Mat, i: usize, j: usize, c: E, a: usize, b: usize) -> E { mule(mule(m[8 * a + i], c), m[8 * j + b]) }
// compute the index list (improving entries) and the new matrix; returns None if the zone is empty (a diagonal < 1)
fn add_edge(m: &Mat, i: usize, j: usize, c: E) -> (Mat, Vec<usize>) {
    let mut nm = *m; let mut idx = Vec::new();
    for k in 0..64 { let (a, b) = (k / 8, k % 8); let cd = cand(m, i, j, c, a, b);
        if lt(cd, m[k]) { nm[k] = cd; idx.push(k); } }
    (nm, idx)
}
fn empty(m: &Mat) -> bool { (0..8).any(|a| lt(m[9 * a], ONE)) }

// ---------------- Big (768 bit) ----------------
const L: usize = 24;
#[derive(Clone, Copy)] struct Big([u64; L]);
impl Big {
    fn zero() -> Big { Big([0; L]) }
    fn from(x: U) -> Big { let mut b = [0u64; L]; b[0] = x as u64; b[1] = (x >> 64) as u64; Big(b) }
    fn mul(&self, o: &Big) -> Big {
        let mut r = [0u64; L];
        for i in 0..L { if self.0[i] == 0 { continue; } let mut carry: u128 = 0;
            for j in 0..L - i { let t = self.0[i] as u128 * o.0[j] as u128 + r[i + j] as u128 + carry; r[i + j] = t as u64; carry = t >> 64; }
            if carry != 0 { panic!("Big overflow"); } }
        for i in 0..L { for j in 0..L { if i + j >= L && self.0[i] != 0 && o.0[j] != 0 { panic!("Big overflow (hi)"); } } }
        Big(r)
    }
    fn add(&self, o: &Big) -> Big { let mut r = [0u64; L]; let mut c = 0u128;
        for i in 0..L { let t = self.0[i] as u128 + o.0[i] as u128 + c; r[i] = t as u64; c = t >> 64; } if c != 0 { panic!("Big add overflow"); } Big(r) }
    fn cmp(&self, o: &Big) -> Ordering { for i in (0..L).rev() { if self.0[i] != o.0[i] { return self.0[i].cmp(&o.0[i]); } } Ordering::Equal }
    fn is_zero(&self) -> bool { self.0.iter().all(|&x| x == 0) }
}

// ---------------- leaf test (mirror of Lean leafOK) ----------------
fn wl(kf: U, c: U, g: usize, r: usize) -> Vec<U> {
    if g == 0 { return vec![2 * c; r]; }
    let mut v = vec![2 * kf]; for x in wl(kf, c, g - 1, r) { v.push(2 * x); } v
}
fn wsig(m: &Mat, i: usize, k0: usize, w: &[U]) -> (Big, Big) {
    if w.is_empty() { return (Big::zero(), Big::from(1)); }
    let e = m[8 * i + k0];
    let (n, d) = wsig(m, i, k0 + 1, &w[1..]);
    if e.p == 0 { return (Big::zero(), Big::zero()); }
    (n.mul(&Big::from(e.q)).add(&Big::from(w[0]).mul(&Big::from(e.p)).mul(&d), ), d.mul(&Big::from(e.q)))
}
fn relb(st: bool, x: &Big, y: &Big) -> bool { let c = x.cmp(y); if st { c == Ordering::Less } else { c != Ordering::Greater } }

fn leaf_ok(dd: U, m: &Mat, f: usize, g: usize, ms: &[U]) -> Result<(), String> {
    if f > 7 { return Err("f>7".into()); }
    let shape = (f == 0 && g == 0) || (f > 0 && g < f && { let r = f - g; r == 1 || 2 * (r as U) < dd });
    if !shape { return Err("shape".into()); }
    if ms.is_empty() || ms[0] >= 2 { return Err("round".into()); }
    let s = 7 - f; let r = f - g;
    let st = r >= 2;
    let kf: U = if r <= 1 { 1 } else { dd - 2 * r as U };
    let c: U = if r <= 1 { 1 } else { dd - 2 };
    let w = wl(kf, c, g, r);
    for i in 0..=s {
        let (n, d) = wsig(m, i, s + 1, &w);
        if d.is_zero() { return Err(format!("row {}: infinite free ratio", i)); }
        let mi = *ms.get(i).unwrap_or(&0);
        let rhs0 = Big::from((dd * mi + (dd - 1)) * kf);
        for j in 0..=s {
            let e = if j == i { ONE } else { m[8 * i + j] };
            if e.p == 0 { return Err(format!("pair ({},{}) infinite", i, j)); }
            let mj = *ms.get(j).unwrap_or(&0);
            let lhs = Big::from((dd * mj + 1) * kf).mul(&Big::from(e.p)).mul(&d).add(&n.mul(&Big::from(e.q)));
            let rhs = rhs0.mul(&Big::from(e.q)).mul(&d);
            if !relb(st, &lhs, &rhs) { return Err(format!("pair ({},{}) fails", i, j)); }
        }
    }
    for t in 0..g {
        let k0 = s + 1 + t;
        let (n, d) = wsig(m, k0, k0 + 1, &wl(kf, c, g - 1 - t, r));
        if d.is_zero() { return Err("cap infinite".into()); }
        let rhs = Big::from((dd - 2) * kf).mul(&d);
        if !relb(st, &n, &rhs) { return Err(format!("cap {} fails", t + 1)); }
    }
    Ok(())
}


// ---------------- counted leaf test (mirror of N7K4S.CCore.leafCOK, all relations strict, Kf = 1) ----------------
fn wln(ns: &[U], g: usize) -> Vec<U> {
    if g == 0 { return ns.iter().map(|x| 2 * x).collect(); }
    let mut v = vec![2u128]; for x in wln(ns, g - 1) { v.push(2 * x); } v
}
fn wsig_d(m: &Mat, i: usize, k0: usize, w: &[U]) -> (Big, Big) {
    if w.is_empty() { return (Big::zero(), Big::from(1)); }
    let e = if i == k0 { ONE } else { m[8 * i + k0] };
    let (n, d) = wsig_d(m, i, k0 + 1, &w[1..]);
    if e.p == 0 { return (Big::zero(), Big::zero()); }
    (n.mul(&Big::from(e.q)).add(&Big::from(w[0]).mul(&Big::from(e.p)).mul(&d), ), d.mul(&Big::from(e.q)))
}
fn leaf_c_ok(dd: U, m: &Mat, f: usize, g: usize, ms: &[U], ns: &[U]) -> Result<(), String> {
    if f > 7 || g >= f { return Err("shape".into()); }
    let r = f - g; let s = 7 - f;
    if ns.len() != r || ns.iter().any(|&x| x == 0) { return Err("multiplicities".into()); }
    if ms.is_empty() || ms[0] >= 2 { return Err("round".into()); }
    let w = wln(ns, g);
    for i in 0..=s {
        let (n, d) = wsig(m, i, s + 1, &w);
        if d.is_zero() { return Err(format!("row {}: infinite free ratio", i)); }
        let mi = *ms.get(i).unwrap_or(&0);
        let rhs0 = Big::from(dd * mi + (dd - 1));
        for j in 0..=s {
            let e = if j == i { ONE } else { m[8 * i + j] };
            if e.p == 0 { return Err(format!("pair ({},{}) infinite", i, j)); }
            let mj = *ms.get(j).unwrap_or(&0);
            let lhs = Big::from(dd * mj + 1).mul(&Big::from(e.p)).mul(&d).add(&n.mul(&Big::from(e.q)));
            let rhs = rhs0.mul(&Big::from(e.q)).mul(&d);
            if !relb(true, &lhs, &rhs) { return Err(format!("pair ({},{}) fails", i, j)); }
        }
    }
    for t in 0..g {
        let k0 = s + 1 + t;
        let (n, d) = wsig(m, k0, k0 + 1, &wln(ns, g - 1 - t));
        if d.is_zero() { return Err("cap infinite".into()); }
        let rhs = Big::from(dd - 2).mul(&d);
        if !relb(true, &n, &rhs) { return Err(format!("cap {} fails", t + 1)); }
    }
    let k0 = s + g + 1;
    for idx in 0..r {
        let (n, d) = wsig_d(m, k0 + idx, k0, ns);
        if d.is_zero() { return Err("c2 infinite".into()); }
        let lhs = n.mul(&Big::from(2));
        let rhs = Big::from(dd).mul(&Big::from(ns[idx])).mul(&d);
        if !relb(true, &lhs, &rhs) { return Err(format!("c2 fails at {}", idx)); }
    }
    Ok(())
}

// ---------------- certificate tree ----------------
#[derive(Clone)]
struct Node { kind: u8, i: u8, j: u8, p: U, q: U, f: u8, g: u8, keys: u32 }
struct Tree { nodes: Vec<Node>, keys: Vec<U>, size: Vec<u32> }

fn parse_cert(path: &str) -> Tree {
    let rd = BufReader::new(std::fs::File::open(path).expect("cert"));
    let mut nodes = Vec::new(); let mut keys = Vec::new();
    for line in rd.lines() { let line = line.unwrap(); let v: Vec<&str> = line.split_whitespace().collect(); if v.is_empty() { continue; }
        match v[0] {
            "S" => { assert!(v.len() == 5); nodes.push(Node { kind: 0, i: v[1].parse().unwrap(), j: v[2].parse().unwrap(), p: v[3].parse().unwrap(), q: v[4].parse().unwrap(), f: 0, g: 0, keys: 0 }); }
            "L" => { let f: u8 = v[1].parse().unwrap(); let g: u8 = v[2].parse().unwrap(); let ks = keys.len() as u32;
                for x in &v[3..] { keys.push(x.parse::<U>().unwrap()); }
                assert!(v.len() - 3 == 8 - f as usize, "key length");
                nodes.push(Node { kind: 1, i: 0, j: 0, p: 0, q: 0, f, g, keys: ks }); }
            "C" => { let f: u8 = v[1].parse().unwrap(); let g: u8 = v[2].parse().unwrap(); let ks = keys.len() as u32;
                for x in &v[3..] { keys.push(x.parse::<U>().unwrap()); }
                assert!(v.len() - 3 == 8 - g as usize, "counted key length");
                nodes.push(Node { kind: 2, i: 0, j: 0, p: 0, q: 0, f, g, keys: ks }); }
            _ => panic!("bad line {}", line) } }
    let n = nodes.len(); let mut size = vec![0u32; n];
    for v in (0..n).rev() { if nodes[v].kind >= 1 { size[v] = 1; } else { let l = v + 1; let r = l + size[l] as usize; size[v] = 1 + size[l] + size[r]; } }
    assert!(size[0] as usize == n, "certificate is not a single tree: size {} nodes {}", size[0], n);
    Tree { nodes, keys, size }
}

fn pack(t: &Tree, v: usize, cap: usize, is_root: &mut Vec<bool>) -> usize {
    if t.nodes[v].kind >= 1 { return 1; }
    let l = v + 1; let r = l + t.size[l] as usize;
    let mut a = pack(t, l, cap, is_root); let mut b = pack(t, r, cap, is_root);
    while 1 + a + b > cap {
        if a >= b && a > 1 { is_root[l] = true; a = 1; } else if b > 1 { is_root[r] = true; b = 1; } else { break; }
    }
    1 + a + b
}

struct Piece { mat: Mat, holes: Vec<usize>, stream: Vec<U> }
struct Ctx<'a> { cleaves: u64, t: &'a Tree, dd: U, is_root: Vec<bool>, pieces: Vec<Piece>, leaves: u64, splits: u64, empties: u64, maxdepth: usize, byf: [u64; 8], noop_edges: u64 }

fn walk(cx: &mut Ctx, v: usize, m: &Mat, piece: usize, depth: usize) -> Result<(), String> {
    if depth > cx.maxdepth { cx.maxdepth = depth; }
    let nd = cx.t.nodes[v].clone();
    if nd.kind == 2 {
        let ks = nd.keys as usize; let sl = 8 - nd.f as usize; let r = (nd.f - nd.g) as usize;
        let ms = &cx.t.keys[ks..ks + sl]; let ns = &cx.t.keys[ks + sl..ks + sl + r];
        leaf_c_ok(cx.dd, m, nd.f as usize, nd.g as usize, ms, ns).map_err(|e| format!("counted leaf node {}: {}", v, e))?;
        cx.leaves += 1; cx.byf[nd.f as usize] += 1; cx.cleaves += 1;
        let st = &mut cx.pieces[piece].stream; st.push(4); st.push(nd.f as U); st.push(nd.g as U); for &k in ms { st.push(k); } for &k in ns { st.push(k); }
        return Ok(());
    }
    if nd.kind == 1 {
        let ks = nd.keys as usize; let s = 7 - nd.f as usize;
        let ms = &cx.t.keys[ks..ks + s + 1];
        leaf_ok(cx.dd, m, nd.f as usize, nd.g as usize, ms).map_err(|e| format!("leaf node {}: {}", v, e))?;
        cx.leaves += 1; cx.byf[nd.f as usize] += 1;
        let st = &mut cx.pieces[piece].stream; st.push(2); st.push(nd.f as U); st.push(nd.g as U); for &k in ms { st.push(k); }
        return Ok(());
    }
    cx.splits += 1;
    let (i, j) = (nd.i as usize, nd.j as usize);
    if i >= 8 || j >= 8 || i == j || nd.p == 0 || nd.q == 0 { return Err(format!("bad split at node {}", v)); }
    let c1 = red(nd.p, nd.q); let c2 = red(nd.q, nd.p);
    let (m1, idx1) = add_edge(m, i, j, c1); let (m2, idx2) = add_edge(m, j, i, c2);
    if empty(&m1) || empty(&m2) { cx.empties += 1; return Err(format!("empty child at node {}", v)); }
    if idx1.is_empty() || idx2.is_empty() { cx.noop_edges += 1; }
    {
        let st = &mut cx.pieces[piece].stream;
        st.push(1); st.push(i as U); st.push(j as U); st.push(nd.p); st.push(nd.q);
        st.push(idx1.len() as U); for &k in &idx1 { st.push(k as U); }
        st.push(idx2.len() as U); for &k in &idx2 { st.push(k as U); }
    }
    let l = v + 1; let r = l + cx.t.size[l] as usize;
    for (c, mc) in [(l, &m1), (r, &m2)] {
        if cx.is_root[c] {
            let id = cx.pieces.len();
            cx.pieces.push(Piece { mat: *mc, holes: vec![], stream: vec![] });
            cx.pieces[piece].stream.push(3); cx.pieces[piece].holes.push(id);
            walk(cx, c, mc, id, depth + 1)?;
        } else { walk(cx, c, mc, piece, depth + 1)?; }
    }
    Ok(())
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (mut d, mut dd) = (0usize, 0u128); let mut cons: Vec<(usize, usize, U, U)> = Vec::new();
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() { let f: Vec<&str> = line.split_whitespace().collect(); if f.is_empty() || f[0].starts_with('#') { continue; }
        match f[0] { "d" => d = f[1].parse().unwrap(), "D" => dd = f[1].parse().unwrap(), "rounds" => assert!(f[1] == "2"),
            "c" => cons.push((f[1].parse().unwrap(), f[2].parse().unwrap(), f[3].parse().unwrap(), f[4].parse().unwrap())), _ => panic!("bad region line") } }
    assert!(d == 7, "d must be 7");
    let cap: usize = a[4].parse().unwrap();
    let outdir = &a[3]; std::fs::create_dir_all(outdir).unwrap();
    // region matrix with index lists
    let mut rm = ident(); let mut rw = std::fs::File::create(format!("{}/region.txt", outdir)).unwrap();
    writeln!(rw, "{} {}", dd, cons.len()).unwrap();
    for &(i, j, p, q) in &cons { let c = red(p, q); let (nm, idx) = add_edge(&rm, i, j, c); rm = nm;
        write!(rw, "{} {} {} {} {}", i, j, p, q, idx.len()).unwrap(); for k in idx { write!(rw, " {}", k).unwrap(); } writeln!(rw).unwrap(); }
    if empty(&rm) { panic!("empty region"); }
    let t = parse_cert(&a[2]);
    let mut is_root = vec![false; t.nodes.len()];
    let top = pack(&t, 0, cap, &mut is_root);
    let mut cx = Ctx { cleaves: 0, t: &t, dd, is_root, pieces: vec![Piece { mat: rm, holes: vec![], stream: vec![] }], leaves: 0, splits: 0, empties: 0, maxdepth: 0, byf: [0; 8], noop_edges: 0 };
    if let Err(e) = walk(&mut cx, 0, &rm, 0, 0) { eprintln!("SIMULATION FAILED: {}", e); std::process::exit(2); }
    let np = cx.pieces.len();
    let mut w = std::io::BufWriter::new(std::fs::File::create(format!("{}/pieces.txt", outdir)).unwrap());
    let (mut maxsz, mut tot_tokens) = (0usize, 0usize);
    for id in (0..np).rev() { let p = &cx.pieces[id];
        // number of nodes (splits+leaves+holes) in the piece = count of tags
        writeln!(w, "{} {} {}", id, p.stream.len(), p.holes.len()).unwrap();
        let mut s = String::new(); for e in p.mat.iter() { s.push_str(&format!("{} {} ", e.p, e.q)); } writeln!(w, "{}", s.trim_end()).unwrap();
        writeln!(w, "{}", p.holes.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
        writeln!(w, "{}", p.stream.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
        tot_tokens += p.stream.len(); maxsz = maxsz.max(p.stream.len()); }
    w.flush().unwrap();
    let msg = format!("N7CONV region={} cert={} cap={} nodes={} leaves={} cleaves={} splits={} pieces={} root_piece_residual={} maxdepth={} max_stream_tokens={} total_tokens={} noop_edges={} byf={:?}",
        a[1], a[2], cap, t.nodes.len(), cx.leaves, cx.cleaves, cx.splits, np, top, cx.maxdepth, maxsz, tot_tokens, cx.noop_edges, cx.byf);
    println!("{}", msg);
    std::fs::write(format!("{}/summary.txt", outdir), msg + "\n").unwrap();
}
