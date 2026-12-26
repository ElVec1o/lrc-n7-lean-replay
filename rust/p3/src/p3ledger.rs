// P3_TILER / p3ledger.rs : EXACT tiling ledger + landing/ray re-verification for a p3plan plan.  Shares no code with p3plan.rs.
// usage: p3ledger PLAN [RESULTS...]
//  (1) hard-coded list table: every LIST line of the plan must equal the table (names P12345, P12345r, F12356, F12356r, L26, L26r, S7, S7r)
//  (2) every LAND box: exact Lemma LAND test with the stated integer N (clock set + z1 arc, per entry), all in integer cross-multiplication
//  (3) every ULOW box: exact ray test (K6_P3 p3ray rule) with the stated x0 and C: z1 in [a0,a1], every z2 >= C is covered by the list (hull over r in [0, a1/C])
//  (4) all boxes (LAND/TILE/ULOW, half-open product [lo,hi)) lie in TARGET, pairwise interior-disjoint (sweep), total area = target area exactly
//      => union is the target up to a null set; all certificates are for CLOSED boxes, a finite closed union of full measure covers the closed target.
//  (5) TILE boxes: z3 = [z2lo, inf]; with RESULTS files given, every TILE box needs one ACCEPT-COMPLETE line (HK6MCHK or CHK2) with root z1,z2 equal and c0 = z2lo and X=0.
type I = i128;
fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy, Debug)]
struct F { n: I, d: I } // d > 0
fn mk(n: I, d: I) -> F { assert!(d != 0); let s = if d < 0 { -1 } else { 1 }; let g = gcd(n, d).max(1); F { n: s * n / g, d: s * d / g } }
fn i(n: I) -> F { F { n, d: 1 } }
fn pl(a: F, b: F) -> F { mk(a.n * b.d + b.n * a.d, a.d * b.d) }
fn ml(a: F, b: F) -> F { mk(a.n * b.n, a.d * b.d) }
fn dv(a: F, b: F) -> F { mk(a.n * b.d, a.d * b.n) }
fn lte(a: F, b: F) -> bool { a.n * b.d <= b.n * a.d }
fn flo(a: F) -> I { a.n.div_euclid(a.d) }
fn par(s: &str) -> F { match s.split_once('/') { Some((n, d)) => mk(n.parse().unwrap(), d.parse().unwrap()), None => i(s.parse().unwrap()) } }
fn rng(s: &str) -> (F, F, bool) { let t = s.trim_start_matches('[').trim_end_matches(']'); let (a, b) = t.split_once(',').unwrap(); if b == "inf" { (par(a), i(1_000_000), true) } else { (par(a), par(b), false) } }
fn key<'a>(l: &'a str, p: &str) -> &'a str { l.split_whitespace().find(|x| x.starts_with(p)).unwrap_or_else(|| panic!("missing {} in {}", p, l)).trim_start_matches(p) }
fn table(name: &str) -> Vec<(I, I)> {
    let r = |v: Vec<(I, I)>| -> Vec<(I, I)> { v.iter().map(|&(j, k)| (j, -1 - k)).collect() };
    let l26: Vec<(I, I)> = (2..=6).map(|j| (j, 0)).collect(); let p: Vec<(I, I)> = (1..=5).map(|j| (j, 0)).collect(); let fl: Vec<(I, I)> = vec![(1, 0), (2, 0), (3, 0), (5, 0), (6, 0)];
    let s7: Vec<(I, I)> = vec![(1, 0), (2, 0), (3, 0), (4, 0), (5, -2), (6, -4), (1, 1), (2, 1), (3, 1), (2, -1), (3, -1), (4, -1), (7, -6)];
    match name { "L26" => l26, "L26r" => r(l26), "S7" => s7.clone(), "S7r" => r(s7), "P12345" => p, "P12345r" => r(p), "F12356" => fl, "F12356r" => r(fl), _ => panic!("unknown list {}", name) }
}
// good arc containing [lo,hi] and a clock round?
fn arc_ok(lo: F, hi: F) -> bool { let l = flo(lo); lte(pl(i(l), mk(1, 9)), lo) && lte(hi, pl(i(l), mk(8, 9))) }
fn land_ok(l: &[(I, I)], n: I, a0: F, a1: F, c0: F, c1: F) -> bool {
    l.iter().all(|&(j, k)| { let m = j * n + k; if m < 0 { return false; }
        let tlo = dv(pl(i(m), mk(1, 9)), c1); let thi = dv(pl(i(m), mk(8, 9)), c0);
        let clock = (lte(mk(1, 9), tlo) && lte(thi, mk(8, 9))) || (lte(mk(10, 9), tlo) && lte(thi, mk(17, 9)));
        clock && arc_ok(ml(a0, tlo), ml(a1, thi)) })
}
fn ray_ok(l: &[(I, I)], x0: F, rho: F, a0: F, a1: F) -> bool {
    l.iter().all(|&(j, k)| { let p = ml(i(j), x0); let e1 = pl(p, ml(pl(i(k), mk(1, 9)), rho)); let e2 = pl(p, ml(pl(i(j + k), mk(8, 9)), rho));
        let lo = if lte(p, e1) { p } else { e1 }; let hi = if lte(e2, p) { p } else { e2 };
        arc_ok(lo, hi) && ((lte(ml(a1, mk(1, 9)), lo) && lte(hi, ml(a0, mk(8, 9)))) || (lte(ml(a1, mk(10, 9)), lo) && lte(hi, ml(a0, mk(17, 9))))) })
}
#[derive(Clone)]
struct Bx { kind: u8, a0: F, a1: F, c0: F, c1: F, line: usize }
fn main() {
    let a: Vec<String> = std::env::args().collect(); let txt = std::fs::read_to_string(&a[1]).unwrap();
    let (t_a0, t_a1, t_c0, t_c1) = (i(1), mk(11, 2), i(16), i(320));
    let mut boxes: Vec<Bx> = vec![]; let (mut nland, mut nulow, mut ntile, mut bad) = (0, 0, 0, 0u64); let mut tile_idx: Vec<usize> = vec![];
    for (ln, l) in txt.lines().enumerate() {
        if l.starts_with("LIST ") { let mut p = l.split_whitespace().skip(1); let nm = p.next().unwrap(); let ent: Vec<(I, I)> = p.next().unwrap().split(',').map(|s| { let (x, y) = s.split_once(':').unwrap(); (x.parse().unwrap(), y.parse().unwrap()) }).collect();
            if ent != table(nm) { println!("BAD LIST {}", nm); bad += 1; } }
        let kind = if l.starts_with("LAND") { 1 } else if l.starts_with("TILE") { 2 } else if l.starts_with("ULOW") { 3 } else { continue };
        let (a0, a1, _) = rng(key(l, "z1=")); let (c0, c1, _) = rng(key(l, "z2="));
        match kind {
            1 => { nland += 1; let nm = key(l, "list="); let n: I = key(l, "N=").parse().unwrap(); if !land_ok(&table(nm), n, a0, a1, c0, c1) { bad += 1; println!("BAD LAND line {}", ln + 1); } }
            3 => { nulow += 1; let nm = key(l, "list="); let x0 = par(key(l, "x0=")); let cc: I = key(l, "C=").parse().unwrap();
                if !(lte(c0, i(cc.min(320))) && lte(i(cc.min(320)), c0)) { bad += 1; println!("BAD ULOW z2 start line {}", ln + 1); }
                if !ray_ok(&table(nm), x0, mk(a1.n, a1.d * cc), a0, a1) { bad += 1; println!("BAD ULOW ray line {}", ln + 1); } }
            _ => { ntile += 1; let (z3a, _, inf) = rng(key(l, "z3=")); if !inf || !(lte(z3a, c0) && lte(c0, z3a)) { bad += 1; println!("BAD TILE z3 line {}", ln + 1); } tile_idx.push(boxes.len()); }
        }
        boxes.push(Bx { kind, a0, a1, c0, c1, line: ln + 1 });
    }
    // common denominators per axis
    let mut d1: I = 1; let mut d2: I = 1;
    for b in &boxes { for x in [b.a0, b.a1] { d1 = d1 / gcd(d1, x.d) * x.d; } for x in [b.c0, b.c1] { d2 = d2 / gcd(d2, x.d) * x.d; } }
    for x in [t_a0, t_a1] { d1 = d1 / gcd(d1, x.d) * x.d; } for x in [t_c0, t_c1] { d2 = d2 / gcd(d2, x.d) * x.d; }
    let sc = |x: F, d: I| -> I { assert!(d % x.d == 0); x.n * (d / x.d) };
    let ib: Vec<[I; 4]> = boxes.iter().map(|b| [sc(b.a0, d1), sc(b.a1, d1), sc(b.c0, d2), sc(b.c1, d2)]).collect();
    let tg = [sc(t_a0, d1), sc(t_a1, d1), sc(t_c0, d2), sc(t_c1, d2)];
    let mut area: I = 0; let mut outside = 0u64;
    for b in &ib { if b[0] >= b[1] || b[2] >= b[3] { bad += 1; } area += (b[1] - b[0]) * (b[3] - b[2]); if b[0] < tg[0] || b[1] > tg[1] || b[2] < tg[2] || b[3] > tg[3] { outside += 1; } }
    let tarea = (tg[1] - tg[0]) * (tg[3] - tg[2]);
    // overlap sweep on z1
    let mut ord: Vec<usize> = (0..ib.len()).collect(); ord.sort_by_key(|&k| (ib[k][0], ib[k][2])); let mut active: Vec<usize> = vec![]; let mut overlaps = 0u64;
    for &k in &ord { active.retain(|&m| ib[m][1] > ib[k][0]); for &m in &active { if ib[m][2].max(ib[k][2]) < ib[m][3].min(ib[k][3]) { overlaps += 1; if overlaps <= 5 { println!("OVERLAP lines {} {}", boxes[m].line, boxes[k].line); } } } active.push(k); }
    println!("boxes: LAND {} ULOW {} TILE {}   target area (units 1/({}*{})) = {}   sum of box areas = {}   outside-target {}   overlapping pairs {}", nland, nulow, ntile, d1, d2, tarea, area, outside, overlaps);
    let tile_ok_cov = area == tarea && outside == 0 && overlaps == 0;
    // results
    let mut have = vec![false; ib.len()]; let mut nres = 0;
    for f in a.iter().skip(2) { for l in std::fs::read_to_string(f).unwrap().lines() {
        if !(l.contains("ACCEPT-COMPLETE")) || !(l.starts_with("HK6MCHK") || l.starts_with("CHK2")) { continue; }
        if !l.split_whitespace().any(|x| x == "X=0") { continue; }
        let root = l.split_whitespace().skip_while(|x| *x != "root" && !x.starts_with("z1=")).collect::<Vec<_>>(); let g = |p: &str| root.iter().find(|x| x.starts_with(p)).map(|x| x.trim_start_matches(p).to_string());
        let (z1, z2, c0) = match (g("z1="), g("z2="), g("c0=")) { (Some(x), Some(y), Some(z)) => (x, y, z), _ => continue };
        let (r1, r2) = (rng(&z1), rng(&z2)); let key4 = [sc(r1.0, d1), sc(r1.1, d1), sc(r2.0, d2), sc(r2.1, d2)];
        for &t in &tile_idx { if ib[t] == key4 && lte(boxes[t].c0, par(&c0)) && lte(par(&c0), boxes[t].c0) { if !have[t] { nres += 1; } have[t] = true; } } } }
    if a.len() > 2 { println!("TILE boxes with an exact ACCEPT-COMPLETE X=0 result: {} of {}", nres, ntile); }
    println!("VERDICT plan-internal checks (lists, LAND, ULOW, tiling): {}", if bad == 0 && tile_ok_cov { "PASS" } else { "FAIL" });
    if bad > 0 || !tile_ok_cov { std::process::exit(2); }
}
