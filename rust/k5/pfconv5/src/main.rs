// pfconv LIST CERT REGFILES... > Lean data module body
// Converts a pf5 certificate (S/U/E/C/R/X lines) into the token stream of Delta5.Plan.K5.pfGo,
// the table (pinned patterns used by cells, exact kappa vectors of rays) and the X-region list.
use std::collections::HashMap;
use std::env;
type I = i128;
#[derive(Clone, Copy, PartialEq, Debug)]
struct F { n: I, d: I }
fn g(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn fr(n: I, d: I) -> F { let k = g(n, d).max(1); if d < 0 { F { n: -n / k, d: -d / k } } else { F { n: n / k, d: d / k } } }
fn leq(a: F, b: F) -> bool { a.n * b.d <= b.n * a.d }
fn mulf(a: F, b: F) -> F { fr(a.n * b.n, a.d * b.d) }
fn addf(a: F, b: F) -> F { fr(a.n * b.d + b.n * a.d, a.d * b.d) }
fn pq(s: &str) -> F { let mut t = s.split('/'); let n: I = t.next().unwrap().parse().unwrap(); let d: I = t.next().map_or(1, |x| x.parse().unwrap()); fr(n, d) }
fn qs(a: F) -> String { format!("({}, {})", a.n, a.d) }
struct Rec { start: usize, end: usize, y: [(F,F);2], c0: F, c1: Option<F>, s1: bool, kids: Vec<usize> }
struct St { recs: Vec<Rec>, toks: Vec<u64>, depth: usize, maxd: usize, nx: usize, nc: usize, nr: usize,
  dsets: Vec<Vec<I>>, pats: Vec<Vec<Vec<I>>>, tbl: Vec<Vec<(I, I)>>, tblix: HashMap<Vec<(I, I)>, usize>,
  regs: Vec<[F; 6]>, regs_inf: Vec<bool>, lines: Vec<String>, pos: usize }
fn zz(s: I) -> u64 { if s >= 0 { (2 * s) as u64 } else { (2 * (-s - 1) + 1) as u64 } }
fn tbl_ix(st: &mut St, d: &Vec<I>, k: &Vec<I>) -> usize {
    let key: Vec<(I, I)> = d.iter().cloned().zip(k.iter().cloned()).collect();
    if let Some(&i) = st.tblix.get(&key) { return i; }
    let i = st.tbl.len(); st.tbl.push(key.clone()); st.tblix.insert(key, i); i
}
fn classify(st: &St, di: usize, t: &[I]) -> Option<(usize, bool, I)> {
    let d = &st.dsets[di];
    for (pi, p) in st.pats[di].iter().enumerate() {
        let s = (t[0] - p[0]).div_euclid(d[0]);
        if (0..d.len()).all(|i| t[i] - p[i] == s * d[i]) { return Some((pi, false, s)); }
        let s = (t[0] + p[0] + 1).div_euclid(d[0]);
        if (0..d.len()).all(|i| t[i] + p[i] + 1 == s * d[i]) { return Some((pi, true, s)); }
    }
    None
}
// node: y[0]=(l1,h1), y[1]=(l2,h2), c0, c1
fn walk(st: &mut St, y: [(F, F); 2], c0: F, c1: Option<F>, s1: bool, depth: usize) -> usize {
    let id = st.recs.len(); st.recs.push(Rec { start: st.toks.len(), end: 0, y, c0, c1, s1, kids: vec![] });
    st.maxd = st.maxd.max(depth);
    let line = st.lines[st.pos].clone(); st.pos += 1;
    let w: Vec<&str> = line.split_whitespace().collect();
    match w[0] {
        "S" => { let a: usize = w[1].parse().unwrap(); st.toks.push(0); st.toks.push((a - 1) as u64);
            if a == 1 || a == 2 { let i = a - 1; let mid = mulf(addf(y[i].0, y[i].1), fr(1, 2)); let (mut lo, mut hi) = (y, y); lo[i].1 = mid; hi[i].0 = mid; let s1l = s1; let s1r = if a == 1 { true } else { s1 }; let k1 = walk(st, lo, c0, c1, s1l, depth + 1); let k2 = walk(st, hi, c0, c1, s1r, depth + 1); st.recs[id].kids = vec![k1, k2]; }
            else { let c1v = c1.unwrap(); let mid = mulf(addf(c0, c1v), fr(1, 2)); let k1 = walk(st, y, c0, Some(mid), s1, depth + 1); let k2 = walk(st, y, mid, Some(c1v), s1, depth + 1); st.recs[id].kids = vec![k1, k2]; } }
        "U" => { st.toks.push(1); let c2 = mulf(c0, fr(2, 1)); let k1 = walk(st, y, c0, Some(c2), s1, depth + 1); let k2 = walk(st, y, c2, None, s1, depth + 1); st.recs[id].kids = vec![k1, k2]; }
        "E" => { st.toks.push(4); }
        "X" => { st.nx += 1; let c1v = c1.expect("X on unbounded node");
            let bx = [y[0].0, y[0].1, y[1].0, y[1].1, c0, c1v];
            let mut found = None;
            for (ri, r) in st.regs.iter().enumerate() { if st.regs_inf[ri] { continue; } if leq(r[0], bx[0]) && leq(bx[1], r[1]) && leq(r[2], bx[2]) && leq(bx[3], r[3]) && leq(r[4], bx[4]) && leq(bx[5], r[5]) { found = Some(ri); break; } }
            st.toks.push(5); st.toks.push(found.expect("X box not in any region") as u64); }
        "C" => { st.nc += 1; let di: usize = w[1].parse().unwrap(); let ms: Vec<I> = w[2..].iter().map(|x| x.parse().unwrap()).collect();
            let (pi, r, s) = classify(st, di, &ms).expect("class");
            let d = st.dsets[di].clone(); let k = st.pats[di][pi].clone(); let li = tbl_ix(st, &d, &k);
            st.toks.push(2); st.toks.push(li as u64); st.toks.push(r as u64); st.toks.push(zz(s)); }
        "R" => { st.nr += 1; let di: usize = w[1].parse().unwrap(); let d = st.dsets[di].clone(); let ks: Vec<I> = w[2..2 + d.len()].iter().map(|x| x.parse().unwrap()).collect();
            let n: I = w[2 + d.len()].parse().unwrap(); let dn: I = w[3 + d.len()].parse().unwrap();
            let li = tbl_ix(st, &d, &ks);
            st.toks.push(3); st.toks.push(li as u64); st.toks.push(0); st.toks.push(n as u64); st.toks.push(dn as u64); }
        _ => panic!("unknown line {}", line),
    }
    st.recs[id].end = st.toks.len(); id
}
fn parse_reg(path: &str) -> ([F; 6], bool) {
    // constraint `c i j p q`: z_i * q <= p * z_j.  i = 0: z_j >= q/p.  j = 0: z_i <= p/q.
    let mut lo = [fr(1, 1); 3]; let mut hi: [Option<F>; 3] = [None; 3];
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let w: Vec<&str> = line.split_whitespace().collect(); if w.is_empty() || w[0] != "c" { continue; }
        let (i, j): (usize, usize) = (w[1].parse().unwrap(), w[2].parse().unwrap()); let (p, q): (I, I) = (w[3].parse().unwrap(), w[4].parse().unwrap());
        if i == 0 && (1..=3).contains(&j) { let v = fr(q, p); if leq(lo[j - 1], v) { lo[j - 1] = v; } }
        else if j == 0 && (1..=3).contains(&i) { let v = fr(p, q); hi[i - 1] = Some(match hi[i - 1] { Some(o) if leq(o, v) => o, _ => v }); }
    }
    let inf = hi.iter().any(|h| h.is_none());
    let h = |k: usize| hi[k].unwrap_or(fr(0, 1));
    ([lo[0], h(0), lo[1], h(1), lo[2], h(2)], inf)
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let mut st = St { recs: vec![], toks: vec![], depth: 0, maxd: 0, nx: 0, nc: 0, nr: 0, dsets: vec![], pats: vec![], tbl: vec![], tblix: HashMap::new(), regs: vec![], regs_inf: vec![], lines: vec![], pos: 0 };
    let mut pinned_lists: Vec<Vec<(I, I)>> = vec![];
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let tok = match line.split_whitespace().next() { Some(t) => t, None => continue }; if tok.starts_with('#') { continue; }
        let mut d = vec![]; let mut k = vec![];
        for e in tok.split(',') { let mut t = e.split(':'); d.push(t.next().unwrap().parse::<I>().unwrap()); k.push(t.next().unwrap().parse::<I>().unwrap()); }
        pinned_lists.push(d.iter().cloned().zip(k.iter().cloned()).collect());
        let di = match st.dsets.iter().position(|x| *x == d) { Some(i) => i, None => { st.dsets.push(d); st.pats.push(vec![]); st.dsets.len() - 1 } };
        st.pats[di].push(k);
    }
    st.lines = std::fs::read_to_string(&a[2]).unwrap().lines().map(|s| s.to_string()).collect();
    for r in &a[3..] { let (b, inf) = parse_reg(r); st.regs.push(b); st.regs_inf.push(inf); }
    let h: Vec<String> = st.lines[0].split_whitespace().map(|x| x.to_string()).collect(); st.pos = 1;
    let y = [(pq(&h[1]), pq(&h[2])), (pq(&h[3]), pq(&h[4]))]; let c0 = pq(&h[5]); let c1 = if h[6] == "inf" { None } else { Some(pq(&h[6])) };
    let root_id = walk(&mut st, y, c0, c1, false, 0);
    assert!(st.pos == st.lines.len(), "stream not consumed");
    eprintln!("tokens {} maxdepth {} C {} R {} X {} table {} pinned {}", st.toks.len(), st.maxd, st.nc, st.nr, st.nx, st.tbl.len(), pinned_lists.len());
    // output
    let envs = |k: &str, d: &str| env::var(k).unwrap_or(d.to_string());
    let mode = envs("MODE", "stats"); let out = envs("OUT", "."); let mut dd = |d: &str| d.to_string(); let _ = &mut dd;
    let fmt_l = |l: &Vec<(I, I)>| format!("[{}]", l.iter().map(|(j, k)| format!("({}, {})", j, k)).collect::<Vec<_>>().join(", "));
    let node_s = |r: &Rec| format!("⟨{}, {}, {}, {}, {}, {}, {}⟩", qs(r.y[0].0), qs(r.y[0].1), qs(r.y[1].0), qs(r.y[1].1), qs(r.c0), match r.c1 { Some(c) => format!("some {}", qs(c)), None => "none".to_string() }, r.s1);
    // packed blocks of BLK tokens (each token < 2^32)
    let blk: usize = envs("BLK", "64").parse().unwrap();
    let pack = |ts: &[u64], blk: usize| -> String {
        let mut parts: Vec<String> = vec![];
        for c in ts.chunks(blk) {
            let mut hex = String::new();
            for k in (0..c.len()).rev() { assert!(c[k] < (1u64 << 32)); hex.push_str(&format!("{:08x}", c[k])); }
            let hex = hex.trim_start_matches('0').to_string();
            parts.push(format!("(0x{}, {})", if hex.is_empty() { "0".to_string() } else { hex }, c.len()));
        }
        format!("[{}]", parts.join(",\n  "))
    };
    let tabmod = envs("TABMOD", "LRSpectrumFull.Delta5.K5.Data.PF32Tab");
    let mut wit: Vec<usize> = vec![];
    for l in st.tbl.iter() {
        let mut found = None;
        'pins: for (pi, p) in pinned_lists.iter().enumerate() {
            if p.len() != l.len() { continue; }
            for r in [false, true] {
                let le: Vec<(I, I)> = p.iter().map(|&(j, k)| (j, if r { -k - 1 } else { k })).collect();
                if le[0].0 == 0 { continue; }
                let c = (l[0].1 - le[0].1).div_euclid(le[0].0);
                if le.iter().zip(l.iter()).all(|(a, b)| a.0 == b.0 && b.1 == a.1 + a.0 * c) { found = Some(pi); break 'pins; }
            }
        }
        wit.push(found.expect("table entry not derived from a pin"));
    }
    // LEAN_K5: keep only the pins that some table entry refers to (fewer St(5) lines to prove); wit is re-indexed
    { let mut used: Vec<usize> = wit.clone(); used.sort(); used.dedup();
      let remap: HashMap<usize, usize> = used.iter().enumerate().map(|(n, &o)| (o, n)).collect();
      eprintln!("pins before {} after pruning {}", pinned_lists.len(), used.len());
      pinned_lists = used.iter().map(|&o| pinned_lists[o].clone()).collect();
      for w in wit.iter_mut() { *w = remap[&*w]; }
      let pt: String = pinned_lists.iter().map(|l| l.iter().map(|&(j, k)| format!("{}:{}", j, k)).collect::<Vec<_>>().join(",") + "\n").collect();
      let _ = std::fs::write(format!("{}/pins.txt", std::env::var("OUT").unwrap_or(".".to_string())), pt); }
    let tab_file = || -> String {
        let mut o = String::new();
        o += "import LRSpectrumFull.Delta5.K5.PFTable\nimport LRSpectrumFull.Delta5.N7K4.Fast\n\n/-! Generated by LEAN_PF32_CHUNK/pfconv2 from K5_PHASE/cert/pf_c32.cert and lists/l5_final2.txt (untrusted data; checked by the kernel). Table, pins, X boxes. -/\nset_option Elab.async false\nnamespace Delta5.Plan.K5.PF32\nopen Delta5.Plan.K5\n\n";
        let enc = |l: &Vec<(I, I)>| -> (String, usize) { let ts: Vec<u64> = l.iter().map(|&(j, k)| (j as u64) + 65536 * zz(k)).collect(); let p = pack(&ts, 1000); let h = p.trim_start_matches('[').split(',').next().unwrap().trim_start_matches('(').to_string(); (h, ts.len()) };
        let _ = &enc;
        let codes = |ls: &Vec<Vec<(I, I)>>| -> String { ls.iter().map(|l| { let ts: Vec<u64> = l.iter().map(|&(j, k)| { assert!(j < 65536); (j as u64) + 65536 * zz(k) }).collect(); let mut hex = String::new(); for k in (0..ts.len()).rev() { hex.push_str(&format!("{:08x}", ts[k])); } let hex = hex.trim_start_matches('0').to_string(); format!("(0x{}, {})", if hex.is_empty() { "0".to_string() } else { hex }, ts.len()) }).collect::<Vec<_>>().join(",\n  ") };
        o += "def decEnt (n : Nat) : Entry := (n % 65536, zz (n / 65536))\ndef unL (p : Nat × Nat) : List Entry := (Delta5.N7K4.Fast.decode p.1 p.2).map decEnt\n";
        o += &format!("def tblC : List (Nat × Nat) := [{}]\ndef tbl : List (List Entry) := tblC.map unL\n", codes(&st.tbl));
        o += &format!("def pinsC : List (Nat × Nat) := [{}]\ndef pins : List (List Entry) := pinsC.map unL\n", codes(&pinned_lists));
        o += &format!("def xs : List XBox := [{}]\n", st.regs.iter().map(|r| format!("({}, {}, {}, {}, {}, {})", qs(r[0]), qs(r[1]), qs(r[2]), qs(r[3]), qs(r[4]), qs(r[5]))).collect::<Vec<_>>().join(",\n  "));
        o += &format!("def wit : List Nat := {:?}\n\nend Delta5.Plan.K5.PF32\n", wit);
        o
    };
    let wr = |name: &str, body: String| { std::fs::write(format!("{}/{}", out, name), body).unwrap(); };
    match mode.as_str() {
        "tab" => { wr("PF32Tab.lean", tab_file());
            wr("PF32Der.lean", "import LRSpectrumFull.Delta5.K5.Data.PF32Tab\nimport LRSpectrumFull.Delta5.K5.Data.PFSkel\n\nset_option Elab.async false\nnamespace Delta5.Plan.K5.PF32\nopen Delta5.Plan.K5\n\n/-- every table list is a shift/reflection of the pin with the stored index -/\ntheorem derived : witChk pins tbl wit = true := by decide +kernel\n\nend Delta5.Plan.K5.PF32\n".to_string()); }
        "probe_old" | "probe_new" => {
            let kk: usize = envs("K", "1").parse().unwrap(); let nt = (kk * 2048).min(st.toks.len());
            let ts = &st.toks[..nt];
            let mut o = format!("import {}\nimport LRSpectrumFull.Delta5.N7K4.Fast\n\nset_option Elab.async false\nnamespace Delta5.Plan.K5.PF32\nopen Delta5.Plan.K5\n\n", tabmod);
            if mode == "probe_old" {
                let mut parts = vec![]; for c in ts.chunks(2048) { let mut hex = String::new(); for k in (0..c.len()).rev() { hex.push_str(&format!("{:08x}", c[k])); } let hex = hex.trim_start_matches('0').to_string(); parts.push(format!("(0x{}, {})", hex, c.len())); }
                o += &format!("set_option maxHeartbeats 4000000 in\ndef codes : List (Nat × Nat) := [{}]\n", parts.join(",\n  "));
            } else { o += &format!("def codes : List (Nat × Nat) := {}\n", pack(ts, blk)); }
            o += "def toks : List Nat := codes.flatMap fun p => Delta5.N7K4.Fast.decode p.1 p.2\n";
            o += "theorem probe : pfChk tbl xs root32 toks = false := by decide +kernel\n\nend Delta5.Plan.K5.PF32\n";
            wr(&format!("PFProbe_{}_{}.lean", mode, kk), o);
        }
        "chunks" => {
            // frontier: maximal subtrees with size <= T
            let tmax: usize = envs("T", "8000").parse().unwrap(); let gmax: usize = envs("G", "16000").parse().unwrap();
            let mut front: Vec<usize> = vec![]; let mut skel: Vec<u64> = vec![];
            fn cut(st: &St, id: usize, tmax: usize, front: &mut Vec<usize>, skel: &mut Vec<u64>) {
                let r = &st.recs[id];
                if r.end - r.start <= tmax { skel.push(6); skel.push(front.len() as u64); front.push(id); return; }
                assert!(!r.kids.is_empty(), "oversized leaf");
                skel.push(st.toks[r.start]); if st.toks[r.start] == 0 { skel.push(st.toks[r.start + 1]); }
                for &k in &r.kids { cut(st, k, tmax, front, skel); }
            }
            cut(&st, root_id, tmax, &mut front, &mut skel);
            // groups in DFS order
            let mut groups: Vec<Vec<usize>> = vec![]; let mut cur: Vec<usize> = vec![]; let mut csz = 0usize;
            for (fi, &id) in front.iter().enumerate() { let sz = st.recs[id].end - st.recs[id].start; if csz + sz > gmax && !cur.is_empty() { groups.push(std::mem::take(&mut cur)); csz = 0; } cur.push(fi); csz += sz; }
            if !cur.is_empty() { groups.push(cur); }
            let mut summary = String::new();
            for (gi, g) in groups.iter().enumerate() {
                let mut o = format!("import {}\nimport LRSpectrumFull.Delta5.K5.Data.PFSkel\n\n/-! Generated (LEAN_PF32_CHUNK/pfconv2): chunk group {} of the `z_3 >= 32` phase-frame certificate, chunk items {}..{}. Untrusted data; the kernel checks it. -/\nset_option Elab.async false\nnamespace Delta5.Plan.K5.PF32.G{:02}\nopen Delta5.Plan.K5 Delta5.Plan.K5.PF32\n\n", tabmod, gi, g[0], g[g.len() - 1], gi);
                let mut items = vec![]; let mut tot = 0;
                for &fi in g { let r = &st.recs[front[fi]]; tot += r.end - r.start; items.push(format!("({},\n  {})", node_s(r), pack(&st.toks[r.start..r.end], blk))); }
                o += &format!("def items : List Item := [{}]\n\n", items.join(",\n "));
                o += &format!("/-- {} chunks, {} tokens -/\ntheorem chk : itemsChk tbl xs items = true := by decide +kernel\n\nend Delta5.Plan.K5.PF32.G{:02}\n", g.len(), tot, gi);
                wr(&format!("PF32G{:02}.lean", gi), o);
                summary += &format!("G{:02} chunks {} tokens {}\n", gi, g.len(), tot);
            }
            // assembly data: node list and skeleton
            let mut o = String::from("import LRSpectrumFull.Delta5.K5.Data.PFSkel\n\nnamespace Delta5.Plan.K5.PF32\n\n");
            o += &format!("def skel : List Nat := {:?}\n\nend Delta5.Plan.K5.PF32\n", skel.iter().map(|x| *x as usize).collect::<Vec<_>>());
            o += &format!("\n-- ngroups {}\n", groups.len());
            wr("PF32Skel.lean", o);
            eprintln!("chunks {} groups {} skeleton tokens {}\n{}", front.len(), groups.len(), skel.len(), summary);
            let mut sizes: Vec<usize> = front.iter().map(|&id| st.recs[id].end - st.recs[id].start).collect(); sizes.sort(); eprintln!("chunk sizes min {} med {} max {}", sizes[0], sizes[sizes.len()/2], sizes[sizes.len()-1]);
        }
        _ => { eprintln!("stats only"); }
    }
}
