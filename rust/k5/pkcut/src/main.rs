// pkconv: zf certificate (region + S/L stream) -> pieces for the Lean packed checker Delta5.Packed.
// State per node: M (fixed-point lanes, 64 x 128 bit; lane (a,b) = v: if v < INF then z_a 2^K <= v z_b) and
// X (exact direct-edge matrix in the OLD N7K4 digit format p*2^128+q: z_a q <= p z_b, p = 0: none).
// Simulates the Lean checker exactly (lane arithmetic identical to the packed operations).
// usage: pkconv REGION CERT OUTDIR CAP K NAME [LEANDIR]
use std::io::{BufRead, BufReader, Write};
type U = u128;
const INF: U = 1 << 62;
const CMAX: U = 1 << 63;
type Mat = [U; 64];
type XM = [(U, U); 64];

// ---- small bigint (for exact fix checks) ----
#[derive(Clone)] struct Big(Vec<u64>);
impl Big {
    fn from(x: U) -> Big { Big(vec![x as u64, (x >> 64) as u64]) }
    fn norm(mut self) -> Big { while self.0.len() > 1 && *self.0.last().unwrap() == 0 { self.0.pop(); } self }
    fn mul(&self, o: &Big) -> Big { let mut r = vec![0u64; self.0.len() + o.0.len()];
        for i in 0..self.0.len() { let mut c: u128 = 0; for j in 0..o.0.len() { let t = self.0[i] as u128 * o.0[j] as u128 + r[i + j] as u128 + c; r[i + j] = t as u64; c = t >> 64; }
            let mut k = i + o.0.len(); while c != 0 { let t = r[k] as u128 + c; r[k] = t as u64; c = t >> 64; k += 1; } }
        Big(r).norm() }
    fn add(&self, o: &Big) -> Big { let n = self.0.len().max(o.0.len()) + 1; let mut r = vec![0u64; n]; let mut c = 0u128;
        for i in 0..n { let t = *self.0.get(i).unwrap_or(&0) as u128 + *o.0.get(i).unwrap_or(&0) as u128 + c; r[i] = t as u64; c = t >> 64; } Big(r).norm() }
    fn lt(&self, o: &Big) -> bool { let (a, b) = (self.clone().norm(), o.clone().norm()); if a.0.len() != b.0.len() { return a.0.len() < b.0.len(); }
        for i in (0..a.0.len()).rev() { if a.0[i] != b.0[i] { return a.0[i] < b.0[i]; } } false }
}

struct P { k: u32 }
impl P {
    fn one(&self) -> U { 1u128 << self.k }
    fn ceil_k(&self, x: U) -> U { (x + (1u128 << self.k) - 1) >> self.k }
    fn cst(&self, p: U, q: U) -> Option<U> { let num = p.checked_mul(1u128 << self.k)?; let c = (num + q - 1) / q; if c < CMAX { Some(c) } else { None } }
}
fn ident(pp: &P) -> Mat { let mut m = [INF; 64]; for a in 0..8 { m[9 * a] = pp.one(); } m }
fn upd(pp: &P, m: &Mat, i: usize, j: usize, c: U) -> Mat {
    let mut nm = *m;
    for a in 0..8 { let cc = m[8 * a + i]; let e1 = cc < INF; let x = if e1 { pp.ceil_k(cc * c) } else { 0 };
        let e2 = e1 && x < INF; let xf = if e2 { x } else { 0 };
        for b in 0..8 { let r = m[8 * j + b]; let e3 = r < INF; let rf = if e3 { r } else { 0 };
            let cand = pp.ceil_k(xf * rf); let k = 8 * a + b;
            if e2 && e3 && cand < m[k] { nm[k] = cand; } } }
    nm
}
fn gcd(mut a: U, mut b: U) -> U { while b != 0 { let t = a % b; a = b; b = t; } a }
fn better(x: &XM, i: usize, j: usize, p: U, q: U) -> bool { let (op, oq) = x[8 * i + j]; op == 0 || Big::from(p).mul(&Big::from(oq)).lt(&Big::from(op).mul(&Big::from(q))) }

fn kf_of(dd: U, r: usize) -> U { if r <= 1 { 1 } else { dd - 2 * r as U } }
fn c_of(dd: U, r: usize) -> U { if r <= 1 { 1 } else { dd - 2 } }
fn wgt(s: usize, g: usize, kf: U, c: U, b: usize) -> U { if b <= s + g { (1u128 << (b - s)) * kf } else { (1u128 << g) * 2 * c } }

static mut NFIX: u64 = 0; static mut NFIXLEAF: u64 = 0;
// exact check of pair (i,j) along path i -> ks... -> j through X
fn fix_ok(x: &XM, i: usize, j: usize, path: &[usize], coef: U, sig: U, thr: U, one: U, e: U) -> bool {
    let mut pp = Big::from(1); let mut qq = Big::from(1); let mut cur = i;
    for &k in path.iter().chain(std::iter::once(&j)) { let (p, q) = x[8 * cur + k]; if p == 0 { return false; } pp = pp.mul(&Big::from(p)); qq = qq.mul(&Big::from(q)); cur = k; }
    // strict test, mirror of Lean Core2.fix1S: coef*P*2^K + (sig+e)*Q < thr*Q + e
    Big::from(coef).mul(&pp).mul(&Big::from(one)).add(&Big::from(sig + e).mul(&qq)).lt(&Big::from(thr).mul(&qq).add(&Big::from(e)))
}
fn find_fix(x: &XM, i: usize, j: usize, coef: U, sig: U, thr: U, one: U, e: U) -> Option<Vec<usize>> {
    // enumerate simple paths by increasing length, ranked by f64 product
    let mut cands: Vec<(f64, Vec<usize>)> = Vec::new();
    fn dfs(x: &XM, cur: usize, j: usize, used: u32, path: &mut Vec<usize>, w: f64, out: &mut Vec<(f64, Vec<usize>)>) {
        let (p, q) = x[8 * cur + j]; if p > 0 && cur != j { out.push((w * p as f64 / q as f64, path.clone())); }
        if path.len() >= 6 { return; }
        for k in 0..8 { if used & (1 << k) != 0 || k == j { continue; } let (p, q) = x[8 * cur + k]; if p == 0 { continue; }
            path.push(k); dfs(x, k, j, used | (1 << k), path, w * p as f64 / q as f64, out); path.pop(); } }
    let mut path = Vec::new(); dfs(x, i, j, 1 << i, &mut path, 1.0, &mut cands);
    cands.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    for (_, p) in cands.iter().take(50) { if fix_ok(x, i, j, p, coef, sig, thr, one, e) { return Some(p.clone()); } }
    None
}
// mirror of Lean leafP; returns the fix list (i, j, path) or an error
fn leaf_ok(pp: &P, dd: U, m: &Mat, x: &XM, f: usize, g: usize, ms: &[U]) -> Result<Vec<(usize, usize, Vec<usize>)>, String> {
    if f > 7 { return Err("f>7".into()); }
    let shape = (f == 0 && g == 0) || (f > 0 && g < f && { let r = f - g; r == 1 || 2 * (r as U) < dd });
    if !shape { return Err("shape".into()); }
    if ms[0] >= 2 { return Err("round".into()); }
    let s = 7 - f; let r = f - g; let st = r >= 2; let kf = kf_of(dd, r); let c = c_of(dd, r);
    let e: U = if st { 0 } else { 1 };
    let mut sig = [0u128; 8];
    for b in s + 1..8 { let w = wgt(s, g, kf, c, b); for a in 0..b { sig[a] += w * m[8 * a + b]; } }
    let one = pp.one();
    let mut thr = [0u128; 8];
    for i in 0..=s { thr[i] = kf * (dd * ms[i] + dd - 1) * one + e; }
    for h in 1..=g { thr[s + h] = (dd - 2) * kf * (1u128 << h) * one + e; }
    for a in 0..8 { if thr[a] >= (1u128 << 62) { return Err("thr bound".into()); } }
    for h in 1..=g { if !(sig[s + h] < thr[s + h]) { return Err(format!("cap {} fails", h)); } }
    let mut fixes = Vec::new();
    for j in 0..=s { let coef = kf * (dd * ms[j] + 1); if coef >= (1u128 << 40) { return Err("coef bound".into()); }
        for i in 0..=s { let pv = m[8 * i + j] * coef + sig[i];
            if pv < thr[i] { continue; }
            match find_fix(x, i, j, coef, sig[i], thr[i], one, e) { Some(p) => fixes.push((i, j, p)), None => return Err(format!("pair ({},{}) fails, no exact path", i, j)) } } }
    if !fixes.is_empty() { unsafe { NFIX += fixes.len() as u64; NFIXLEAF += 1; } }
    Ok(fixes)
}


// ---- counted leaf: exact mirror of Lean CCore.leafCOK on toMat M (digit = lane/2^40, lane>=INF or 0: none) ----
fn ent_lane(m: &Mat, a: usize, b: usize) -> Option<(U, U)> { let v = m[8 * a + b]; if v < INF && v > 0 { Some((v, 1u128 << 40)) } else { None } }
fn wsig_gen(m: &Mat, i: usize, k0: usize, w: &[U], diag: bool) -> Option<(Big, Big)> {
    if w.is_empty() { return Some((Big::from(0), Big::from(1))); }
    let (n, d) = wsig_gen(m, i, k0 + 1, &w[1..], diag)?;
    let e = if diag && i == k0 { Some((1u128, 1u128)) } else { ent_lane(m, i, k0) }; let (p, q) = e?;
    Some((n.mul(&Big::from(q)).add(&Big::from(w[0]).mul(&Big::from(p)).mul(&d)), d.mul(&Big::from(q))))
}
fn wln(ns: &[U], g: usize) -> Vec<U> { if g == 0 { ns.iter().map(|x| 2 * x).collect() } else { let mut v = vec![2u128]; v.extend(wln(ns, g - 1).iter().map(|x| 2 * x)); v } }
fn leafc_ok(dd: U, m: &Mat, f: usize, g: usize, ms: &[U], ns: &[U]) -> Result<(), String> {
    if f > 7 || g >= f { return Err("shape".into()); }
    if ns.len() != f - g || ns.iter().any(|&n| n == 0) { return Err("ns".into()); }
    if ms[0] >= 2 { return Err("round".into()); }
    let s = 7 - f; let w = wln(ns, g);
    for i in 0..=s {
        let (n, d) = wsig_gen(m, i, s + 1, &w, false).ok_or(format!("row {} unbounded", i))?;
        for j in 0..=s {
            let (p, q) = if i == j { (1u128, 1u128) } else { ent_lane(m, i, j).ok_or(format!("pair ({},{}) none", i, j))? };
            let lhs = Big::from(dd * ms[j] + 1).mul(&Big::from(p)).mul(&d).add(&n.mul(&Big::from(q)));
            let rhs = Big::from(dd * ms[i] + dd - 1).mul(&Big::from(q)).mul(&d);
            if !lhs.lt(&rhs) { return Err(format!("row pair ({},{}) fails", i, j)); } } }
    for t in 0..g {
        let k0 = s + 1 + t; let (n, d) = wsig_gen(m, k0, k0 + 1, &wln(ns, g - 1 - t), false).ok_or(format!("cap {} unbounded", t))?;
        if !n.lt(&Big::from(dd - 2).mul(&d)) { return Err(format!("cap {} fails", t)); } }
    let k0 = s + g + 1;
    for idx in 0..(f - g) {
        let (n, d) = wsig_gen(m, k0 + idx, k0, ns, true).ok_or(format!("c2 {} unbounded", idx))?;
        if !Big::from(2).mul(&n).lt(&Big::from(dd * ns[idx]).mul(&d)) { return Err(format!("c2 {} fails", idx)); } }
    Ok(())
}

#[derive(Clone)] struct Node { kind: u8, i: u8, j: u8, p: U, q: U, f: u8, g: u8, keys: u32 }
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
                assert!(v.len() - 3 == (8 - f as usize) + (f - g) as usize, "C key length");
                nodes.push(Node { kind: 2, i: 0, j: 0, p: 0, q: 0, f, g, keys: ks }); }
            _ => panic!("bad line {}", line) } }
    let n = nodes.len(); let mut size = vec![0u32; n];
    for v in (0..n).rev() { if nodes[v].kind >= 1 { size[v] = 1; } else { let l = v + 1; let r = l + size[l] as usize; size[v] = 1 + size[l] + size[r]; } }
    assert!(size[0] as usize == n, "not a single tree");
    Tree { nodes, keys, size }
}
fn pack(t: &Tree, v: usize, cap: usize, is_root: &mut Vec<bool>) -> usize {
    if t.nodes[v].kind >= 1 { return 1; }
    let l = v + 1; let r = l + t.size[l] as usize;
    let mut a = pack(t, l, cap, is_root); let mut b = pack(t, r, cap, is_root);
    while 1 + a + b > cap { if a >= b && a > 1 { is_root[l] = true; a = 1; } else if b > 1 { is_root[r] = true; b = 1; } else { break; } }
    1 + a + b
}
// a 320-bit token (5 x u64, little endian)
#[derive(Clone, Copy)] struct Tok([u64; 5]);
impl Tok { fn zero() -> Tok { Tok([0; 5]) }
    fn set(&mut self, o: usize, w: usize, v: U) { for b in 0..w { if (v >> b) & 1 == 1 { let p = o + b; self.0[p / 64] |= 1u64 << (p % 64); } } assert!(w == 128 || v >> w == 0); }
    fn hex(&self) -> String { format!("{:016x}{:016x}{:016x}{:016x}{:016x}", self.0[4], self.0[3], self.0[2], self.0[1], self.0[0]) } }
struct Piece { mat: Mat, x: XM, holes: Vec<usize>, stream: Vec<Tok>, leaves: u64, cb: Vec<bool> }
struct Ctx<'a> { pp: P, t: &'a Tree, dd: U, is_root: Vec<bool>, pieces: Vec<Piece>, leaves: u64, splits: u64, fails: u64, firstfail: String, maxdepth: usize, xw: u64, cleaves: u64 }
fn put(b: &mut Vec<bool>, v: U, w: usize) { assert!(w == 128 || v >> w == 0); for k in 0..w { b.push((v >> k) & 1 == 1); } }
fn blen(v: U) -> usize { (128 - v.leading_zeros()) as usize }
fn walk(cx: &mut Ctx, v: usize, m: &Mat, x: &XM, piece: usize, depth: usize) {
    if depth > cx.maxdepth { cx.maxdepth = depth; }
    let nd = cx.t.nodes[v].clone();
    if nd.kind == 2 {
        let ks = nd.keys as usize; let f = nd.f as usize; let g = nd.g as usize;
        let ms: Vec<U> = cx.t.keys[ks..ks + 8 - f].to_vec(); let ns: Vec<U> = cx.t.keys[ks + 8 - f..ks + 8 - f + f - g].to_vec();
        if let Err(e) = leafc_ok(cx.dd, m, f, g, &ms, &ns) { cx.fails += 1; if cx.firstfail.is_empty() { cx.firstfail = format!("C leaf node {}: {}", v, e); } }
        cx.leaves += 1; cx.cleaves += 1; cx.pieces[piece].leaves += 1;
        assert!(ms.iter().all(|&x| x < (1u128 << 32)) && ns.iter().all(|&x| x < (1u128 << 32)));
        let cb = &mut cx.pieces[piece].cb; let wm = blen(ms.iter().fold(0u128, |a, &x| a | x)); let wn = blen(ns.iter().fold(0u128, |a, &x| a | x));
        put(cb, 0, 2); put(cb, f as U, 3); put(cb, g as U, 3); put(cb, wm as U, 6); for &x in &ms { put(cb, x, wm); }
        put(cb, wn as U, 6); for &x in &ns { put(cb, x, wn); }
        return;
    }
    if nd.kind == 1 {
        let ks = nd.keys as usize; let s = 7 - nd.f as usize;
        let ms: Vec<U> = cx.t.keys[ks..ks + s + 1].to_vec();
        let fixes = match leaf_ok(&cx.pp, cx.dd, m, x, nd.f as usize, nd.g as usize, &ms) {
            Ok(fx) => fx, Err(e) => { cx.fails += 1; if cx.firstfail.is_empty() { cx.firstfail = format!("leaf node {}: {}", v, e); } vec![] } };
        cx.leaves += 1; cx.pieces[piece].leaves += 1;
        assert!(fixes.len() < 256 && ms.iter().all(|&m| m < (1u128 << 32)));
        let mut t = Tok::zero(); t.set(0, 4, 2); t.set(4, 4, nd.f as U); t.set(8, 4, nd.g as U); t.set(12, 8, fixes.len() as U);
        for (i, &m) in ms.iter().enumerate() { t.set(32 + 32 * i, 32, m); }
        if let Ok(d) = std::env::var("PKDUMP") { if d.split(',').any(|x| x.parse::<u64>().unwrap() == cx.leaves) {
            eprintln!("DUMP {} f={} g={} nfix={} M=0x{} X=0x{} T=0x{}", cx.leaves, nd.f, nd.g, fixes.len(), &hex_lanes(m)[2..], &hex_x(x)[2..], t.hex()); } }
        { let cb = &mut cx.pieces[piece].cb; assert!(fixes.len() < 128);
          let orm = ms.iter().fold(0u128, |a, &m| a | m); let wm = blen(orm);
          put(cb, 2, 2); put(cb, nd.f as U, 3); put(cb, nd.g as U, 3); put(cb, fixes.len() as U, 7); put(cb, wm as U, 6);
          for &m in &ms { put(cb, m, wm); }
          for (i, j, p) in &fixes { put(cb, *i as U, 3); put(cb, *j as U, 3); put(cb, p.len() as U, 4); for &k in p { put(cb, k as U, 3); } } }
        let st = &mut cx.pieces[piece].stream; st.push(t);
        for (i, j, p) in &fixes { assert!(p.len() < 16); let mut u = Tok::zero(); u.set(0, 4, *i as U); u.set(4, 4, *j as U); u.set(8, 4, p.len() as U);
            for (k, &x) in p.iter().enumerate() { u.set(12 + 4 * k, 4, x as U); } st.push(u); }
        return;
    }
    cx.splits += 1;
    let (i, j) = (nd.i as usize, nd.j as usize);
    assert!(i < 8 && j < 8 && i != j && nd.p > 0 && nd.q > 0 && nd.p < (1 << 32) && nd.q < (1 << 32));
    let c1 = cx.pp.cst(nd.p, nd.q).expect("c1 range"); let c2 = cx.pp.cst(nd.q, nd.p).expect("c2 range");
    let m1 = upd(&cx.pp, m, i, j, c1); let m2 = upd(&cx.pp, m, j, i, c2);
    let g = gcd(nd.p, nd.q); let (rp, rq) = (nd.p / g, nd.q / g);
    let mut x1 = *x; let mut x2 = *x; let mut w = 0;
    if better(x, i, j, rp, rq) { x1[8 * i + j] = (nd.p, nd.q); w |= 1; }
    if better(x, j, i, rq, rp) { x2[8 * j + i] = (nd.q, nd.p); w |= 2; }
    if w != 0 { cx.xw += 1; }
    { let mut t = Tok::zero(); t.set(0, 4, 1); t.set(4, 4, i as U); t.set(8, 4, j as U); t.set(12, 2, w); t.set(16, 32, nd.p); t.set(48, 32, nd.q);
      cx.pieces[piece].stream.push(t);
      let cb = &mut cx.pieces[piece].cb; let (lp, lq) = (blen(nd.p), blen(nd.q));
      put(cb, 1, 2); put(cb, i as U, 3); put(cb, j as U, 3); put(cb, w as U, 2); put(cb, lp as U, 6); put(cb, lq as U, 6); put(cb, nd.p, lp); put(cb, nd.q, lq); }
    let l = v + 1; let r = l + cx.t.size[l] as usize;
    for (c, mc, xc) in [(l, m1, x1), (r, m2, x2)] {
        if cx.is_root[c] { let id = cx.pieces.len(); cx.pieces.push(Piece { mat: mc, x: xc, holes: vec![], stream: vec![], leaves: 0, cb: vec![] });
            { let mut t = Tok::zero(); t.set(0, 4, 3); cx.pieces[piece].stream.push(t); put(&mut cx.pieces[piece].cb, 3, 2); } cx.pieces[piece].holes.push(id); walk(cx, c, &mc, &xc, id, depth + 1);
        } else { walk(cx, c, &mc, &xc, piece, depth + 1); }
    }
}
fn hex_lanes(m: &Mat) -> String { let mut s = String::from("0x"); for l in (0..64).rev() { s.push_str(&format!("{:032x}", m[l])); } s }
fn hex_x(x: &XM) -> String { let mut s = String::from("0x"); for l in (0..64).rev() { s.push_str(&format!("{:032x}{:032x}", x[l].0, x[l].1)); } s }
fn hex_bits(b: &[bool]) -> String { let n = (b.len() + 3) / 4; let mut s = String::from("0x"); for k in (0..n).rev() { let mut d = 0u32; for t in 0..4 { let i = 4 * k + t; if i < b.len() && b[i] { d |= 1 << t; } } s.push_str(&format!("{:x}", d)); } s }
fn hex_tokens(t: &[Tok]) -> String { if t.is_empty() { return "0".into(); } let mut s = String::from("0x"); for x in t.iter().rev() { s.push_str(&x.hex()); } s }
fn selftest() {
    // deliberately weak-fix instance (same as PACKED_EXT/exp/WeakFix.lean): D=3, e=1, pair (0,1), path 0->2->1
    let mut x: XM = [(0, 1); 64]; x[2] = (38568011, 1048584); x[17] = (114035, 2097163);
    let one: U = 1 << 40; let (coef, sig, thr, e) = (1u128, 0u128, 2 * one + 1, 1u128);
    let strict = fix_ok(&x, 0, 1, &[2], coef, sig, thr, one, e);
    // weak (old) test: coef*P*2^K + sig*Q < thr*Q
    let (mut pp, mut qq) = (Big::from(1), Big::from(1)); for &(a, b) in &[(0usize, 2usize), (2, 1)] { let (p, q) = x[8 * a + b]; pp = pp.mul(&Big::from(p)); qq = qq.mul(&Big::from(q)); }
    let weak = Big::from(coef).mul(&pp).mul(&Big::from(one)).add(&Big::from(sig).mul(&qq)).lt(&Big::from(thr).mul(&qq));
    println!("selftest: weak test accepts={} strict test accepts={} (expected true false)", weak, strict);
    assert!(weak && !strict); println!("SELFTEST OK: strict fix test rejects the weak-fix leaf");
}
// ---- LEAN_K5 additions: PKROOT (choose the root by node index) and PKPLAN (cut the tree into sub-boxes + top skeleton) ----
fn path_to(t: &Tree, target: usize) -> Vec<(usize, usize, U, U)> {
    let mut path = vec![]; let mut v = 0usize;
    while v != target {
        assert!(t.nodes[v].kind == 0 && target > v, "PKROOT target not below node {}", v);
        let nd = &t.nodes[v]; let (i, j, p, q) = (nd.i as usize, nd.j as usize, nd.p, nd.q);
        let l = v + 1; let r = l + t.size[l] as usize;
        if target < r { path.push((i, j, p, q)); v = l; } else { path.push((j, i, q, p)); v = r; }
    }
    path
}
fn cons_lit(c: &Vec<(usize, usize, U, U)>) -> String { format!("[{}]", c.iter().map(|(i, j, p, q)| format!("({}, {}, {}, {})", i, j, p, q)).collect::<Vec<_>>().join(", ")) }
fn plan_rec(t: &Tree, lv: &Vec<usize>, v: usize, maxl: usize, name: &str, cons: &Vec<(usize, usize, U, U)>, cuts: &mut Vec<(usize, usize)>) -> String {
    if lv[v] <= maxl || t.nodes[v].kind >= 1 { let k = cuts.len(); cuts.push((v, lv[v])); return format!("Delta5.Packed.Data.{}S{}.box", name, k); }
    let nd = &t.nodes[v]; let (i, j, p, q) = (nd.i as usize, nd.j as usize, nd.p, nd.q);
    let l = v + 1; let r = l + t.size[l] as usize;
    let mut c1 = cons.clone(); c1.push((i, j, p, q)); let mut c2 = cons.clone(); c2.push((j, i, q, p));
    let a = plan_rec(t, lv, l, maxl, name, &c1, cuts); let b = plan_rec(t, lv, r, maxl, name, &c2, cuts);
    format!("(Delta5.K5.box_split' {} {} {} {} {} {} {} rfl rfl\n  {}\n  {})", cons_lit(cons), cons_lit(&c1), cons_lit(&c2), i, j, p, q, a, b)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() > 1 && a[1] == "selftest" { selftest(); return; }
    let (mut dd, mut cons) = (0u128, Vec::<(usize, usize, U, U)>::new());
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() { let f: Vec<&str> = line.split_whitespace().collect(); if f.is_empty() || f[0].starts_with('#') { continue; }
        match f[0] { "d" => assert!(f[1] == "7"), "D" => dd = f[1].parse().unwrap(), "rounds" => assert!(f[1] == "2"),
            "c" => cons.push((f[1].parse().unwrap(), f[2].parse().unwrap(), f[3].parse().unwrap(), f[4].parse().unwrap())), _ => panic!("bad region line") } }
    let outdir = &a[3]; let cap: usize = a[4].parse().unwrap(); let k: u32 = a[5].parse().unwrap(); let name = &a[6];
    std::fs::create_dir_all(outdir).unwrap();
    let pp = P { k };
    let mut rm = ident(&pp);
    for &(i, j, p, q) in &cons { let c = pp.cst(p, q).expect("region c"); rm = upd(&pp, &rm, i, j, c); }
    // X root: exact closure of the region constraints (Lean side: regionX, computed by the kernel and compared)
    let mut rx: XM = [(0, 1); 64]; for a in 0..8 { rx[9 * a] = (1, 1); }
    for &(i, j, p, q) in &cons { rx[8 * i + j] = (p, q); }
    let t = parse_cert(&a[2]);
    // optional subtree pilot: PKSUB=lo,hi picks the first node (preorder) whose subtree has between lo and hi leaves and makes it the root;
    // the region then gets the path constraints (left child: z_i q <= p z_j ; right child: z_j p <= q z_i)
    let mut root = 0usize;
    if let (Err(_), Ok(sb)) = (std::env::var("PKROOT"), std::env::var("PKSUB")) {
        let v: Vec<usize> = sb.split(',').map(|x| x.parse().unwrap()).collect(); let (lo, hi) = (v[0], v[1]);
        let n = t.nodes.len(); let mut lv = vec![0usize; n];
        for v in (0..n).rev() { if t.nodes[v].kind >= 1 { lv[v] = 1; } else { let l = v + 1; let r = l + t.size[l] as usize; lv[v] = lv[l] + lv[r]; } }
        // iterative preorder with path
        let mut stack: Vec<(usize, Vec<(usize, usize, U, U)>)> = vec![(0, vec![])]; let mut found = None;
        while let Some((v, path)) = stack.pop() {
            if lv[v] >= lo && lv[v] <= hi { found = Some((v, path)); break; }
            if t.nodes[v].kind == 0 { let nd = &t.nodes[v]; let l = v + 1; let r = l + t.size[l] as usize;
                let (i, j, p, q) = (nd.i as usize, nd.j as usize, nd.p, nd.q);
                let mut pr = path.clone(); pr.push((j, i, q, p)); stack.push((r, pr));
                let mut pl = path.clone(); pl.push((i, j, p, q)); stack.push((l, pl)); } }
        let (v, path) = found.expect("no subtree in range"); root = v;
        for c in path { cons.push(c); }
        eprintln!("PKSUB: root node {} leaves {} extra constraints {}", root, lv[root], cons.len());
        // rebuild region matrices with the new constraints
        rm = ident(&pp);
        for &(i, j, p, q) in &cons { let c = pp.cst(p, q).expect("region c"); rm = upd(&pp, &rm, i, j, c); }
        rx = [(0, 1); 64]; for a in 0..8 { rx[9 * a] = (1, 1); }
        for &(i, j, p, q) in &cons { rx[8 * i + j] = (p, q); }
    }
    if let Ok(rs) = std::env::var("PKROOT") {
        let target: usize = rs.parse().unwrap();
        let path = path_to(&t, target); root = target; for c in path { cons.push(c); }
        rm = ident(&pp); for &(i, j, p, q) in &cons { let c = pp.cst(p, q).expect("region c"); rm = upd(&pp, &rm, i, j, c); }
        rx = [(0, 1); 64]; for a in 0..8 { rx[9 * a] = (1, 1); }
        for &(i, j, p, q) in &cons { rx[8 * i + j] = (p, q); }
    }
    if let Ok(ps) = std::env::var("PKPLAN") {
        let maxl: usize = ps.parse().unwrap(); let n = t.nodes.len(); let mut lv = vec![0usize; n];
        for v in (0..n).rev() { if t.nodes[v].kind >= 1 { lv[v] = 1; } else { let l = v + 1; let r = l + t.size[l] as usize; lv[v] = lv[l] + lv[r]; } }
        let region: Vec<(usize, usize, U, U)> = cons.clone(); let mut cuts: Vec<(usize, usize)> = vec![];
        let term = plan_rec(&t, &lv, 0, maxl, name, &region, &mut cuts);
        let mut o = String::new();
        o += "import LRSpectrumFull.Delta5.K5.Final.BoxSplit\n";
        for k in 0..cuts.len() { o += &format!("import LRSpectrumFull.Delta5.Packed.Data.{}S{}\n", name, k); }
        o += &format!("\n/-! generated by pkcut (PKPLAN={}) from {}: top skeleton over {} sub-boxes -/\nset_option maxRecDepth 100000\nset_option Elab.async false\n\n", maxl, a[2], cuts.len());
        o += &format!("theorem Delta5.Packed.Data.{}Top.box : Delta5.Plan.K5.BoxStmt {} :=\n  {}\n\n#print axioms Delta5.Packed.Data.{}Top.box\n", name, cons_lit(&region), term, name);
        std::fs::create_dir_all(outdir).unwrap();
        std::fs::write(format!("{}/{}Top.lean", outdir, name), o).unwrap();
        let mut tsv = String::new(); for (k, (v, l)) in cuts.iter().enumerate() { tsv += &format!("{}\t{}\t{}\n", k, v, l); }
        std::fs::write(format!("{}/plan_{}.tsv", outdir, name), tsv).unwrap();
        let mx = cuts.iter().map(|c| c.1).max().unwrap_or(0);
        println!("PKPLAN name={} total_leaves={} subboxes={} max_sub_leaves={} nodes_top={}", name, lv[0], cuts.len(), mx, n); return;
    }
    let mut is_root = vec![false; t.nodes.len()]; pack(&t, root, cap, &mut is_root);
    let mut cx = Ctx { pp, t: &t, dd, is_root, pieces: vec![Piece { mat: rm, x: rx, holes: vec![], stream: vec![], leaves: 0, cb: vec![] }], leaves: 0, splits: 0, fails: 0, firstfail: String::new(), maxdepth: 0, xw: 0, cleaves: 0 };
    walk(&mut cx, root, &rm, &rx, 0, 0);
    let np = cx.pieces.len(); let tot: usize = cx.pieces.iter().map(|p| p.stream.len()).sum();
    let msg = unsafe { format!("PKCONV region={} cert={} K={} cap={} leaves={} cleaves={} splits={} FAILS={} first_fail=[{}] fixes={} fixleaves={} xwrites={} pieces={} tokens={} maxdepth={}",
        a[1], a[2], k, cap, cx.leaves, cx.cleaves, cx.splits, cx.fails, cx.firstfail, NFIX, NFIXLEAF, cx.xw, np, tot, cx.maxdepth) };
    println!("{}", msg); std::fs::write(format!("{}/summary.txt", outdir), msg.clone() + "\n").unwrap();
    if cx.fails > 0 { std::process::exit(2); }
    if a.len() <= 7 { return; }
    let k5 = std::env::var("PKFMT").map(|v| v == "k5").unwrap_or(false); let compact = k5 || std::env::var("PKFMT").map(|v| v == "compact").unwrap_or(false);
    let imp = if k5 { "LRSpectrumFull.Delta5.K5.CLeaf" } else { "LRSpectrumFull.Delta5.Packed.Ext1" }; let chkn = if k5 { "Delta5.K5.chkK" } else { "Delta5.Packed.chkV" };
    if let Some(dir) = std::env::var("PKSTAT").ok() { let nb: usize = cx.pieces.iter().map(|p| p.cb.len() + 1).sum(); let nn = cx.leaves + cx.splits;
        let line = format!("{} nodes={} compact_bits={} bits/node={:.2} fixed_bits={} bits/node={:.2}\n", name, nn, nb, nb as f64 / nn as f64, tot * 320, (tot * 320) as f64 / nn as f64); print!("{}", line); let _ = std::fs::write(dir, line); }
    let base = format!("Delta5.Packed.Data.{}", name);
    // chunking: PKCLEAVES=n starts a new module (NAME_k, importing NAME_{k-1}) after n leaves
    let chunk_leaves: u64 = std::env::var("PKCLEAVES").ok().map(|v| v.parse().unwrap()).unwrap_or(u64::MAX);
    let modpfx = "LRSpectrumFull.Delta5.Packed.Data";
    let mut chunk = 0usize; let mut in_chunk = 0u64;
    let fname = |k: usize| if chunk_leaves == u64::MAX { format!("{}/{}.lean", a[7], name) } else { format!("{}/{}_{}.lean", a[7], name, k) };
    let mut o = std::io::BufWriter::new(std::fs::File::create(fname(0)).unwrap());
    writeln!(o, "import {}\n\n/-! generated by pkconv from {} ({} pieces, {} leaves, K={}); computational half, core Lean only -/\n\nset_option maxRecDepth 100000\nset_option Elab.async false\n", imp, a[2], np, cx.leaves, k).unwrap();
    for id in (0..np).rev() { let p = &cx.pieces[id]; let nm = format!("{}.p{}", base, id);
        if in_chunk >= chunk_leaves { o.flush().unwrap(); chunk += 1; in_chunk = 0;
            o = std::io::BufWriter::new(std::fs::File::create(fname(chunk)).unwrap());
            writeln!(o, "import {}\nimport {}.{}_{}\n\nset_option maxRecDepth 100000\nset_option Elab.async false\n", imp, modpfx, name, chunk - 1).unwrap(); }
        in_chunk += p.leaves;
        writeln!(o, "def {}.mat : Nat := {}", nm, hex_lanes(&p.mat)).unwrap();
        writeln!(o, "def {}.xm : Nat := {}", nm, hex_x(&p.x)).unwrap();
        writeln!(o, "def {}.H : List (Nat × Nat) := [{}]", nm, p.holes.iter().map(|h| format!("({}.p{}.mat, {}.p{}.xm)", base, h, base, h)).collect::<Vec<_>>().join(", ")).unwrap();
        if compact { let mut b = p.cb.clone(); b.push(true); writeln!(o, "def {}.code : Nat := {}", nm, hex_bits(&b)).unwrap();
            writeln!(o, "-- leaves {}\ntheorem {}.chk : {} {} {}.mat {}.xm {}.H {}.code = true := by decide +kernel", p.leaves, nm, chkn, dd, nm, nm, nm, nm).unwrap();
        } else { writeln!(o, "def {}.code : Nat := {}", nm, hex_tokens(&p.stream)).unwrap();
            writeln!(o, "-- leaves {}\ntheorem {}.chk : Delta5.Packed.chkC {} {}.mat {}.xm {}.H {}.code = true := by decide +kernel", p.leaves, nm, dd, nm, nm, nm, nm).unwrap(); }
        writeln!(o, "theorem {}.inv : Delta5.Packed.invB {}.mat = true := by decide +kernel", nm, nm).unwrap();
        let allp = p.holes.iter().rev().fold(format!("(Delta5.Packed.allP_nil {})", dd), |acc, h| format!("(Delta5.Packed.allP_cons {} _ _ {}.p{}.sem {})", dd, base, h, acc));
        writeln!(o, "theorem {}.sem : Delta5.Packed.SemP {} {}.mat {}.xm :=\n  {} _ _ _ _ {}.inv {}.chk {}\n", nm, dd, nm, nm, if k5 { "Delta5.K5.piece_semK" } else if compact { "Delta5.Packed.piece_semV" } else { "Delta5.Packed.piece_semC" }, nm, nm, allp).unwrap(); }
    writeln!(o, "def {}.cons : List (Nat × Nat × Nat × Nat) := [{}]", base, cons.iter().map(|(i, j, p, q)| format!("({}, {}, {}, {})", i, j, p, q)).collect::<Vec<_>>().join(", ")).unwrap();
    writeln!(o, "theorem {}.root : Delta5.Packed.rootOKS {}.cons {}.p0.mat {}.p0.xm = true := by decide +kernel", base, base, base, base).unwrap();
    writeln!(o, "theorem {}.box : ∀ z : ℕ → ℝ, z 0 = 1 → (∀ k, k ≤ 7 → 0 < z k) → Delta5.Packed.ConsP z {}.cons → Delta5.N7K4.Hit {} z :=\n  fun z hz0 hpos hc => Delta5.Packed.box_hit _ _ _ {}.root {}.p0.sem z hz0 hpos hc", base, base, dd, base, base).unwrap();
    writeln!(o, "#print axioms {}.box", base).unwrap();
    o.flush().unwrap();
}
