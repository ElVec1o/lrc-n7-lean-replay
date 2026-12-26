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
type Geom = ([(F,F);2], F, Option<F>, bool);
struct Rec { start: u32, end: u32, kids: [u32;2], nk: u8 }
struct St { recs: Vec<Rec>, toks: Vec<u32>, geoms: HashMap<usize, Geom>, tmax: usize, rdr: std::io::Lines<std::io::BufReader<std::fs::File>>, depth: usize, maxd: usize, nx: usize, nc: usize, nr: usize,
  dsets: Vec<Vec<I>>, pats: Vec<Vec<Vec<I>>>, tbl: Vec<Vec<(I, I)>>, tblix: HashMap<Vec<(I, I)>, usize>,
  regs: Vec<[F; 6]>, regs_inf: Vec<bool> }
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
fn pt(st: &mut St, v: u64) { assert!(v < (1u64 << 32)); st.toks.push(v as u32); }
fn fin(st: &mut St, id: usize, kids: &[(usize, Geom)]) {
    let e = st.toks.len() as u32; st.recs[id].end = e;
    for (n, (k, _)) in kids.iter().enumerate() { st.recs[id].kids[n] = *k as u32; }
    st.recs[id].nk = kids.len() as u8;
    if (e - st.recs[id].start) as usize > st.tmax { for (k, g) in kids { let r = &st.recs[*k]; if ((r.end - r.start) as usize) <= st.tmax { st.geoms.insert(*k, *g); } } }
}
fn walk(st: &mut St, y: [(F, F); 2], c0: F, c1: Option<F>, s1: bool, depth: usize) -> usize {
    let id = st.recs.len(); st.recs.push(Rec { start: st.toks.len() as u32, end: 0, kids: [0, 0], nk: 0 });
    st.maxd = st.maxd.max(depth);
    let line = st.rdr.next().expect("eof").unwrap();
    let w: Vec<&str> = line.split_whitespace().collect();
    match w[0] {
        "S" => { let a: usize = w[1].parse().unwrap(); pt(st, 0); pt(st, (a - 1) as u64);
            if a == 1 || a == 2 { let i = a - 1; let mid = mulf(addf(y[i].0, y[i].1), fr(1, 2)); let (mut lo, mut hi) = (y, y); lo[i].1 = mid; hi[i].0 = mid; let s1l = s1; let s1r = if a == 1 { true } else { s1 };
                let k1 = walk(st, lo, c0, c1, s1l, depth + 1); let k2 = walk(st, hi, c0, c1, s1r, depth + 1);
                fin(st, id, &[(k1, (lo, c0, c1, s1l)), (k2, (hi, c0, c1, s1r))]); }
            else { let c1v = c1.unwrap(); let mid = mulf(addf(c0, c1v), fr(1, 2));
                let k1 = walk(st, y, c0, Some(mid), s1, depth + 1); let k2 = walk(st, y, mid, Some(c1v), s1, depth + 1);
                fin(st, id, &[(k1, (y, c0, Some(mid), s1)), (k2, (y, mid, Some(c1v), s1))]); } }
        "U" => { pt(st, 1); let c2 = mulf(c0, fr(2, 1)); let k1 = walk(st, y, c0, Some(c2), s1, depth + 1); let k2 = walk(st, y, c2, None, s1, depth + 1);
            fin(st, id, &[(k1, (y, c0, Some(c2), s1)), (k2, (y, c2, None, s1))]); }
        "E" => { pt(st, 4); fin(st, id, &[]); }
        "X" => { st.nx += 1; let c1v = c1.expect("X on unbounded node");
            let bx = [y[0].0, y[0].1, y[1].0, y[1].1, c0, c1v];
            let mut found = None;
            for (ri, r) in st.regs.iter().enumerate() { if st.regs_inf[ri] { continue; } if leq(r[0], bx[0]) && leq(bx[1], r[1]) && leq(r[2], bx[2]) && leq(bx[3], r[3]) && leq(r[4], bx[4]) && leq(bx[5], r[5]) { found = Some(ri); break; } }
            pt(st, 5); pt(st, found.expect("X box not in any region") as u64); fin(st, id, &[]); }
        "C" => { st.nc += 1; let di: usize = w[1].parse().unwrap(); let ms: Vec<I> = w[2..].iter().map(|x| x.parse().unwrap()).collect();
            let (pi, r, s) = classify(st, di, &ms).expect("class");
            let d = st.dsets[di].clone(); let k = st.pats[di][pi].clone(); let li = tbl_ix(st, &d, &k);
            pt(st, 2); pt(st, li as u64); pt(st, r as u64); pt(st, zz(s)); fin(st, id, &[]); }
        "R" => { st.nr += 1; let di: usize = w[1].parse().unwrap(); let d = st.dsets[di].clone(); let ks: Vec<I> = w[2..2 + d.len()].iter().map(|x| x.parse().unwrap()).collect();
            let n: I = w[2 + d.len()].parse().unwrap(); let dn: I = w[3 + d.len()].parse().unwrap();
            let li = tbl_ix(st, &d, &ks);
            pt(st, 3); pt(st, li as u64); pt(st, 0); pt(st, n as u64); pt(st, dn as u64); fin(st, id, &[]); }
        _ => panic!("unknown line {}", line),
    }
    id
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
fn main() { let h = std::thread::Builder::new().stack_size(2usize<<30).spawn(real_main).unwrap(); h.join().unwrap(); }
fn real_main() {
    let a: Vec<String> = env::args().collect();
    let tmax0: usize = env::var("T").unwrap_or("8000".to_string()).parse().unwrap();
    let mut st = St { recs: vec![], toks: vec![], geoms: HashMap::new(), tmax: tmax0, rdr: std::io::BufRead::lines(std::io::BufReader::new(std::fs::File::open(&a[2]).unwrap())), depth: 0, maxd: 0, nx: 0, nc: 0, nr: 0, dsets: vec![], pats: vec![], tbl: vec![], tblix: HashMap::new(), regs: vec![], regs_inf: vec![] };
    let mut pinned_lists: Vec<Vec<(I, I)>> = vec![];
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let tok = match line.split_whitespace().next() { Some(t) => t, None => continue }; if tok.starts_with('#') { continue; }
        let mut d = vec![]; let mut k = vec![];
        for e in tok.split(',') { let mut t = e.split(':'); d.push(t.next().unwrap().parse::<I>().unwrap()); k.push(t.next().unwrap().parse::<I>().unwrap()); }
        pinned_lists.push(d.iter().cloned().zip(k.iter().cloned()).collect());
        let di = match st.dsets.iter().position(|x| *x == d) { Some(i) => i, None => { st.dsets.push(d); st.pats.push(vec![]); st.dsets.len() - 1 } };
        st.pats[di].push(k);
    }
    for r in &a[3..] { let (b, inf) = parse_reg(r); st.regs.push(b); st.regs_inf.push(inf); }
    let hl = st.rdr.next().unwrap().unwrap(); let h: Vec<String> = hl.split_whitespace().map(|x| x.to_string()).collect();
    let y = [(pq(&h[1]), pq(&h[2])), (pq(&h[3]), pq(&h[4]))]; let c0 = pq(&h[5]); let c1 = if h[6] == "inf" { None } else { Some(pq(&h[6])) };
    let root_id = walk(&mut st, y, c0, c1, false, 0);
    assert!(st.rdr.next().is_none(), "stream not consumed");
    { let r = &st.recs[root_id]; if ((r.end - r.start) as usize) <= st.tmax { st.geoms.insert(root_id, (y, c0, c1, false)); } }
    eprintln!("tokens {} maxdepth {} C {} R {} X {} table {} pinned {}", st.toks.len(), st.maxd, st.nc, st.nr, st.nx, st.tbl.len(), pinned_lists.len());
    // output
    let envs = |k: &str, d: &str| env::var(k).unwrap_or(d.to_string());
    let mode = envs("MODE", "stats"); let out = envs("OUT", "."); let mut dd = |d: &str| d.to_string(); let _ = &mut dd;
    let fmt_l = |l: &Vec<(I, I)>| format!("[{}]", l.iter().map(|(j, k)| format!("({}, {})", j, k)).collect::<Vec<_>>().join(", "));
    let node_s = |g: &Geom| format!("⟨{}, {}, {}, {}, {}, {}, {}⟩", qs(g.0[0].0), qs(g.0[0].1), qs(g.0[1].0), qs(g.0[1].1), qs(g.1), match g.2 { Some(c) => format!("some {}", qs(c)), None => "none".to_string() }, g.3);
    // packed blocks of BLK tokens (each token < 2^32)
    let blk: usize = envs("BLK", "64").parse().unwrap();
    let pack = |ts: &[u32], blk: usize| -> String {
        let mut parts: Vec<String> = vec![];
        for c in ts.chunks(blk) {
            let mut hex = String::new();
            for k in (0..c.len()).rev() { hex.push_str(&format!("{:08x}", c[k])); }
            let hex = hex.trim_start_matches('0').to_string();
            parts.push(format!("(0x{}, {})", if hex.is_empty() { "0".to_string() } else { hex }, c.len()));
        }
        format!("[{}]", parts.join(",\n  "))
    };
    let ns0 = envs("NS", "PF16"); let tabmod = format!("LRSpectrumFull.Delta5.K5.Data.{}Tab", ns0);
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
        o += &"import LRSpectrumFull.Delta5.K5.PFTable\nimport LRSpectrumFull.Delta5.N7K4.Fast\n\n/-! Generated by LEAN_PF16/pfconv3 from K5_1632/cert/pf16b.cert and lists/l5_cur.txt (untrusted data; checked by the kernel). Table, pins, X boxes. -/\nset_option Elab.async false\nnamespace Delta5.Plan.K5.{NS}\nopen Delta5.Plan.K5\n\n".replace("{NS}", &ns0);

        let codes = |ls: &Vec<Vec<(I, I)>>| -> String { ls.iter().map(|l| { let ts: Vec<u64> = l.iter().map(|&(j, k)| { assert!(j < 65536); (j as u64) + 65536 * zz(k) }).collect(); let mut hex = String::new(); for k in (0..ts.len()).rev() { hex.push_str(&format!("{:08x}", ts[k])); } let hex = hex.trim_start_matches('0').to_string(); format!("(0x{}, {})", if hex.is_empty() { "0".to_string() } else { hex }, ts.len()) }).collect::<Vec<_>>().join(",\n  ") };
        o += "def decEnt (n : Nat) : Entry := (n % 65536, zz (n / 65536))\ndef unL (p : Nat × Nat) : List Entry := (Delta5.N7K4.Fast.decode p.1 p.2).map decEnt\n";
        o += &format!("def tblC : List (Nat × Nat) := [{}]\ndef tbl : List (List Entry) := tblC.map unL\n", codes(&st.tbl));
        o += &format!("def pinsC : List (Nat × Nat) := [{}]\ndef pins : List (List Entry) := pinsC.map unL\n", codes(&pinned_lists));
        o += &format!("def xs : List XBox := [{}]\n", st.regs.iter().map(|r| format!("({}, {}, {}, {}, {}, {})", qs(r[0]), qs(r[1]), qs(r[2]), qs(r[3]), qs(r[4]), qs(r[5]))).collect::<Vec<_>>().join(",\n  "));
        o += &format!("def wit : List Nat := {:?}\n\nend Delta5.Plan.K5.{}\n", wit, ns0);
        o
    };
    let wr = |name: &str, body: String| { std::fs::write(format!("{}/{}", out, name), body).unwrap(); };
    let ns = envs("NS", "PF16");
    match mode.as_str() {
        "tab" => { wr(&format!("{}Tab.lean", ns), tab_file());
            wr(&format!("{}Der.lean", ns), format!("import LRSpectrumFull.Delta5.K5.Data.{ns}Tab\nimport LRSpectrumFull.Delta5.K5.Data.PFSkel\n\nset_option Elab.async false\nnamespace Delta5.Plan.K5.{ns}\nopen Delta5.Plan.K5\n\n/-- every table list is a shift/reflection of the pin with the stored index -/\ntheorem derived : witChk pins tbl wit = true := by decide +kernel\n\nend Delta5.Plan.K5.{ns}\n", ns = ns)); }
        "chunks" => {
            let tmax = st.tmax; let gmax: usize = envs("G", "16000").parse().unwrap();
            let mut front: Vec<usize> = vec![]; let mut skel: Vec<u32> = vec![];
            fn cut(st: &St, id: usize, tmax: usize, front: &mut Vec<usize>, skel: &mut Vec<u32>) {
                let r = &st.recs[id];
                if (r.end - r.start) as usize <= tmax { skel.push(6); skel.push(front.len() as u32); front.push(id); return; }
                assert!(r.nk > 0, "oversized leaf");
                let s = r.start as usize;
                skel.push(st.toks[s]); if st.toks[s] == 0 { skel.push(st.toks[s + 1]); }
                for n in 0..r.nk as usize { cut(st, r.kids[n] as usize, tmax, front, skel); }
            }
            cut(&st, root_id, tmax, &mut front, &mut skel);
            let mut groups: Vec<Vec<usize>> = vec![]; let mut cur: Vec<usize> = vec![]; let mut csz = 0usize;
            for (fi, &id) in front.iter().enumerate() { let sz = (st.recs[id].end - st.recs[id].start) as usize; if csz + sz > gmax && !cur.is_empty() { groups.push(std::mem::take(&mut cur)); csz = 0; } cur.push(fi); csz += sz; }
            if !cur.is_empty() { groups.push(cur); }
            let mut summary = String::new();
            for (gi, g) in groups.iter().enumerate() {
                let mut o = format!("import {}\nimport LRSpectrumFull.Delta5.K5.Data.PFSkel\n\n/-! Generated (LEAN_PF16/pfconv3): chunk group {} of the `[16,32]` phase-frame certificate, chunk items {}..{}. Untrusted data; the kernel checks it. -/\nset_option Elab.async false\nnamespace Delta5.Plan.K5.{}.G{:04}\nopen Delta5.Plan.K5 Delta5.Plan.K5.{}\n\n", tabmod, gi, g[0], g[g.len() - 1], ns, gi, ns);
                let mut items = vec![]; let mut tot = 0usize; let (mut nc, mut nx, mut ns_) = (0, 0, 0);
                for &fi in g { let r = &st.recs[front[fi]]; let sl = &st.toks[r.start as usize..r.end as usize]; tot += sl.len();
                    let mut p = 0; while p < sl.len() { match sl[p] { 0 => { ns_ += 1; p += 2 } 1 => { p += 1 } 2 => { nc += 1; p += 4 } 3 => { p += 5 } 4 => { p += 1 } 5 => { nx += 1; p += 2 } _ => panic!("tok") } }
                    items.push(format!("({},\n  {})", node_s(&st.geoms[&front[fi]]), pack(sl, blk))); }
                o += &format!("def items : List Item := [{}]\n\n", items.join(",\n "));
                o += &format!("/-- {} chunks, {} tokens -/\ntheorem chk : itemsChk tbl xs items = true := by decide +kernel\n\nend Delta5.Plan.K5.{}.G{:04}\n", g.len(), tot, ns, gi);
                wr(&format!("{}G{:04}.lean", ns, gi), o);
                summary += &format!("G{:04} chunks {} tokens {} C {} X {} S {}\n", gi, g.len(), tot, nc, nx, ns_);
            }
            let mut o = String::from("import LRSpectrumFull.Delta5.K5.Data.PFSkel\n\nset_option Elab.async false\nnamespace Delta5.Plan.K5.");
            o += &format!("{}\n\nopen Delta5.Plan.K5\n\ndef skelC : List (Nat × Nat) := {}\ndef skel : List Nat := unpack skelC\n\nend Delta5.Plan.K5.{}\n", ns, pack(&skel, blk), ns);
            o += &format!("\n-- ngroups {}\n", groups.len());
            wr(&format!("{}Skel.lean", ns), o);
            { let np: usize = envs("NP", "4").parse().unwrap(); let per = (front.len() + np - 1) / np;
              for (pi, ch) in front.chunks(per).enumerate() {
                let o = format!("import LRSpectrumFull.Delta5.K5.Data.PFSkel\n\nset_option Elab.async false\nnamespace Delta5.Plan.K5.{}.N{}\nopen Delta5.Plan.K5\n\n/-- chunk nodes {}..{} in skeleton order (untrusted data) -/\ndef nodes : List Node := [{}]\n\nend Delta5.Plan.K5.{}.N{}\n", ns, pi, pi * per, pi * per + ch.len() - 1, ch.iter().map(|&id| node_s(&st.geoms[&id])).collect::<Vec<_>>().join(",\n  "), ns, pi);
                wr(&format!("{}Nodes{}.lean", ns, pi), o); } }
            let skt: usize = envs("SKT", "0").parse().unwrap();
            if skt > 0 {
                // two-level skeleton: pieces = maximal skeleton subtrees with <= skt skeleton tokens
                fn sksz(st: &St, id: usize, tmax: usize) -> usize { let r = &st.recs[id]; if (r.end - r.start) as usize <= tmax { return 2; } let s = r.start as usize; let mut n = if st.toks[s] == 0 { 2 } else { 1 }; for k in 0..r.nk as usize { n += sksz(st, r.kids[k] as usize, tmax); } n }
                fn kidg(g: &Geom, tk: &[u32]) -> Vec<Geom> { let (y, c0, c1, s1) = *g;
                    if tk[0] == 1 { let c2 = mulf(c0, fr(2, 1)); return vec![(y, c0, Some(c2), s1), (y, c2, None, s1)]; }
                    let a = tk[1] as usize;
                    if a == 0 || a == 1 { let mid = mulf(addf(y[a].0, y[a].1), fr(1, 2)); let (mut lo, mut hi) = (y, y); lo[a].1 = mid; hi[a].0 = mid; let s1r = if a == 0 { true } else { s1 }; vec![(lo, c0, c1, s1), (hi, c0, c1, s1r)] }
                    else { let c1v = c1.unwrap(); let mid = mulf(addf(c0, c1v), fr(1, 2)); vec![(y, c0, Some(mid), s1), (y, mid, Some(c1v), s1)] } }
                // piece list: (root id, geom)
                let mut pieces: Vec<(usize, Geom)> = vec![]; let mut top: Vec<u32> = vec![];
                fn pcut(st: &St, id: usize, g: Geom, tmax: usize, skt: usize, pieces: &mut Vec<(usize, Geom)>, top: &mut Vec<u32>) {
                    if sksz(st, id, tmax) <= skt { top.push(6); top.push(pieces.len() as u32); pieces.push((id, g)); return; }
                    let r = &st.recs[id]; let s = r.start as usize; let tk: Vec<u32> = if st.toks[s] == 0 { vec![0, st.toks[s + 1]] } else { vec![1, 0] };
                    top.push(tk[0]); if tk[0] == 0 { top.push(tk[1]); }
                    let kg = kidg(&g, &tk);
                    for n in 0..r.nk as usize { pcut(st, r.kids[n] as usize, kg[n], tmax, skt, pieces, top); }
                }
                pcut(&st, root_id, (y, c0, c1, false), tmax, skt, &mut pieces, &mut top);
                // per piece: skeleton tokens and chunk nodes (DFS order)
                let mut psum = String::new();
                for (pi, (pid, pg)) in pieces.iter().enumerate() {
                    let mut ptoks: Vec<u32> = vec![]; let mut pn: Vec<Geom> = vec![];
                    fn pc(st: &St, id: usize, g: Geom, tmax: usize, ptoks: &mut Vec<u32>, pn: &mut Vec<Geom>, kidg: &dyn Fn(&Geom, &[u32]) -> Vec<Geom>) {
                        let r = &st.recs[id];
                        if (r.end - r.start) as usize <= tmax { ptoks.push(6); ptoks.push(pn.len() as u32); pn.push(g); return; }
                        let s = r.start as usize; let tk: Vec<u32> = if st.toks[s] == 0 { vec![0, st.toks[s + 1]] } else { vec![1, 0] };
                        ptoks.push(tk[0]); if tk[0] == 0 { ptoks.push(tk[1]); }
                        let kg = kidg(&g, &tk);
                        for n in 0..r.nk as usize { pc(st, r.kids[n] as usize, kg[n], tmax, ptoks, pn, kidg); }
                    }
                    pc(&st, *pid, *pg, tmax, &mut ptoks, &mut pn, &kidg);
                    let o = format!("import LRSpectrumFull.Delta5.K5.Data.PF16Sk2\nimport LRSpectrumFull.Delta5.K5.Data.PF16Gen\n\n/-! Generated (LEAN_PF16/pfconv3): skeleton piece {} of the `[16,32]` certificate: {} chunk nodes, {} skeleton tokens. Untrusted data; the kernel checks it. -/\nset_option Elab.async false\nnamespace Delta5.Plan.K5.{}.P{:03}\nopen Delta5.Plan.K5\n\ndef root : Node := {}\ndef nodes : List Node := [{}]\ndef skelC : List (Nat × Nat) := {}\n\ntheorem chk : skChk2 nodes root (unpack skelC) = true := by decide +kernel\ntheorem wf : wfNodeB root = true := by decide +kernel\n\nend Delta5.Plan.K5.{}.P{:03}\n", pi, pn.len(), ptoks.len(), ns, pi, node_s(pg), pn.iter().map(|g| node_s(g)).collect::<Vec<_>>().join(",\n  "), pack(&ptoks, blk), ns, pi);
                    wr(&format!("{}P{:03}.lean", ns, pi), o);
                    psum += &format!("P{:03} nodes {} sktokens {}\n", pi, pn.len(), ptoks.len());
                }
                let o = format!("import LRSpectrumFull.Delta5.K5.Data.PF16Sk2\n\n/-! Generated (LEAN_PF16/pfconv3): top skeleton over {} piece roots. -/\nset_option Elab.async false\nnamespace Delta5.Plan.K5.{}.Top\nopen Delta5.Plan.K5\n\ndef roots : List Node := [{}]\ndef skelC : List (Nat × Nat) := {}\n\ntheorem chk : skChk2 roots (Delta5.Plan.K5.root1632) (unpack skelC) = true := by decide +kernel\n\nend Delta5.Plan.K5.{}.Top\n", pieces.len(), ns, pieces.iter().map(|(_, g)| node_s(g)).collect::<Vec<_>>().join(",\n  "), pack(&top, blk), ns);
                wr(&format!("{}Top.lean", ns), o);
                wr("pieces.txt", psum);
                eprintln!("pieces {} top tokens {}", pieces.len(), top.len());
            }
            wr("groups.txt", summary);
            eprintln!("chunks {} groups {} skeleton tokens {}", front.len(), groups.len(), skel.len());
            let mut sizes: Vec<usize> = front.iter().map(|&id| (st.recs[id].end - st.recs[id].start) as usize).collect(); sizes.sort(); eprintln!("chunk sizes min {} med {} max {}", sizes[0], sizes[sizes.len()/2], sizes[sizes.len()-1]);
        }
        _ => { eprintln!("stats only"); }
    }
}
