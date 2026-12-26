// chk2.rs -- SECOND exact checker for hk6v certificates (all leaf kinds S U G E C R P Q F B M N V T X), ROUND7/K6_P1P2_CHECK.
// Written from the leaf-rule comments of hk6vchk.rs / FABLE_K6 PROOFS (semantics) but shares NO code with hk6vchk.rs, hk6v.rs, indep.rs:
// own rational type (checked i128), own window test, own interval algebra (survivor lists, not pairwise-merge), own coverage sweep,
// own class test for P.  Tighter finite ranges than hk6vchk (exact last non-empty bad interval).  Output hash = same FNV-1a over the
// non-blank stream lines as hk6vchk, so stream identity with the stored .res lines can be compared.
// usage: chk2 LISTFILE < cert      env FRULE=new enables sharp constants; SH3=n/d SH4=n/d override them (default 44/63, 102/63).
use std::env;
use std::io::{BufRead, Write};
type I = i128;
#[derive(Clone, Copy, PartialEq, Debug)]
struct Q { n: I, d: I }
fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: I, d: I) -> Q { assert!(d != 0, "zero den"); let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * (n / g), d: s * (d / g) } }
fn qi(n: I) -> Q { Q { n, d: 1 } }
fn mul_(a: I, b: I) -> I { a.checked_mul(b).expect("i128 overflow") }
fn add_(a: I, b: I) -> I { a.checked_add(b).expect("i128 overflow") }
fn add(a: Q, b: Q) -> Q { q(add_(mul_(a.n, b.d), mul_(b.n, a.d)), mul_(a.d, b.d)) }
fn neg(a: Q) -> Q { Q { n: -a.n, d: a.d } }
fn sub(a: Q, b: Q) -> Q { add(a, neg(b)) }
fn mul(a: Q, b: Q) -> Q { q(mul_(a.n, b.n), mul_(a.d, b.d)) }
fn div(a: Q, b: Q) -> Q { q(mul_(a.n, b.d), mul_(a.d, b.n)) }
fn cmp(a: Q, b: Q) -> std::cmp::Ordering { mul_(a.n, b.d).cmp(&mul_(b.n, a.d)) }
fn lt(a: Q, b: Q) -> bool { cmp(a, b) == std::cmp::Ordering::Less }
fn le(a: Q, b: Q) -> bool { cmp(a, b) != std::cmp::Ordering::Greater }
fn maxq(a: Q, b: Q) -> Q { if lt(a, b) { b } else { a } }
fn minq(a: Q, b: Q) -> Q { if lt(b, a) { b } else { a } }
fn floor(a: Q) -> I { a.n.div_euclid(a.d) }
fn ceil(a: Q) -> I { -(neg(a).n.div_euclid(a.d)) }
fn parse(s: &str) -> Q { let mut t = s.split('/'); let n: I = t.next().unwrap().parse().expect("num"); let d: I = t.next().map_or(1, |x| x.parse().expect("den")); assert!(d > 0); q(n, d) }
fn nine(k: I) -> Q { q(k, 9) } // k/9
fn fail(msg: &str) -> ! { println!("CHK2 REJECT {}", msg); std::process::exit(1) }

// Lemma G window: [u,v] lies in one lap of R(1/9) (lap 0 or lap 1) and for every box [l,h] there is an integer k with k+1/9 <= u*l, v*h <= k+8/9.
fn gwin(u: Q, v: Q, boxes: &[(Q, Q)]) -> bool {
    if !le(u, v) { return false; }
    let lap0 = le(nine(1), u) && le(v, nine(8));
    let lap1 = le(nine(10), u) && le(v, nine(17));
    if !(lap0 || lap1) { return false; }
    for &(l, h) in boxes {
        let k = floor(sub(mul(u, l), nine(1)));
        if !le(mul(v, h), add(qi(k), nine(8))) { return false; }
    }
    true
}

// ---------- open-interval algebra for M / V ----------
type Iv = (Q, Q); // open interval (l,r), l<r
// bad set of window [u,w] (u,w>0) within the range (lo,hi) : intervals ((9n-1)/(9u),(9n+1)/(9w)), n>=0, merged, clipped to those meeting [lo,hi]
fn bad_set(u: Q, w: Q, lo: Q, hi: Q) -> Option<Vec<Iv>> {
    let n0 = (floor(sub(mul(lo, w), nine(1))) - 1).max(0);
    let n1 = ceil(add(mul(hi, u), nine(1))) + 1;
    if n1 - n0 > 200000 { return None; }
    let mut out: Vec<Iv> = Vec::new();
    for n in n0..=n1 {
        let a = div(q(9 * n - 1, 9), u); let b = div(q(9 * n + 1, 9), w);
        if !lt(a, b) { continue; }
        if !(lt(a, hi) && lt(lo, b)) { continue; }
        if let Some(last) = out.last_mut() { if lt(a, last.1) { if lt(last.1, b) { last.1 = b; } continue; } }
        out.push((a, b));
    }
    Some(out)
}
// intersection of a survivor list with a (sorted, merged) list, both open; result kept only if it meets [lo,hi]
fn meet(cur: &[Iv], bad: &[Iv], lo: Q, hi: Q) -> Vec<Iv> {
    let mut out = Vec::new();
    for &(a, b) in cur {
        // first bad interval whose right end exceeds a (binary search)
        let (mut x, mut y) = (0usize, bad.len());
        while x < y { let mid = (x + y) / 2; if le(bad[mid].1, a) { x = mid + 1; } else { y = mid; } }
        let mut j = x;
        while j < bad.len() && lt(bad[j].0, b) {
            let l = maxq(a, bad[j].0); let r = minq(b, bad[j].1);
            if lt(l, r) && lt(l, hi) && lt(lo, r) { out.push((l, r)); }
            j += 1;
        }
    }
    out
}
// does the family of windows leave NO v in [lo,hi] bad on all of them?   (windows given as (u,w) with u,w>0, may be improper for V pairs)
fn no_common_bad(wins: &[(Q, Q)], lo: Q, hi: Q) -> bool {
    let mut cur: Option<Vec<Iv>> = None;
    for &(u, w) in wins {
        let b = match bad_set(u, w, lo, hi) { Some(b) => b, None => continue };
        let nx = match &cur { None => b, Some(c) => meet(c, &b, lo, hi) };
        if nx.is_empty() { return true; }
        cur = Some(nx);
    }
    false
}
// finite bound: for a proper window U<W every bad point is below (9 nmax + 1)/(9 W), nmax = largest n with 9 n (W-U) < U+W
fn finite_bound(u: Q, w: Q) -> Q {
    let t = div(add(u, w), mul(qi(9), sub(w, u)));
    let nmax = ceil(t) - 1;
    div(q(9 * nmax + 1, 9), w)
}

struct Ck { dsets: Vec<Vec<I>>, pats: Vec<Vec<Vec<I>>>, zpat: Vec<bool>, toks: Box<dyn Iterator<Item = String>>, hash: u64, cnt: std::collections::BTreeMap<&'static str, u64>, nodes: u64, sharp: bool, sh3: Q, sh4: Q, fsh: u64, x: u64 }
fn bump(ck: &mut Ck, k: &'static str) { *ck.cnt.entry(k).or_insert(0) += 1; ck.nodes += 1; }
fn next_tok(ck: &mut Ck) -> Vec<String> {
    let l = match ck.toks.next() { Some(l) => l, None => fail("truncated") };
    for b in l.bytes().chain(std::iter::once(b'\n')) { ck.hash ^= b as u64; ck.hash = ck.hash.wrapping_mul(0x100000001b3); }
    l.split_whitespace().map(|s| s.to_string()).collect()
}
// P class: exists listed pattern k with  m - k = s*d  or  m + k + 1 = s*d  for one integer s
fn in_class(ck: &Ck, di: usize, m: &[I]) -> bool {
    let d = &ck.dsets[di];
    if m.len() != d.len() { return false; }
    for k in &ck.pats[di] {
        for refl in [false, true] {
            let diff: Vec<I> = (0..d.len()).map(|i| if refl { m[i] + k[i] + 1 } else { m[i] - k[i] }).collect();
            if diff[0] % d[0] != 0 { continue; }
            let s = diff[0] / d[0];
            if (0..d.len()).all(|i| diff[i] == s * d[i]) { return true; }
        }
    }
    false
}
fn windows(t: &[String], boxes: &[(Q, Q)]) -> Vec<(Q, Q)> {
    let k: usize = t[1].parse().expect("k"); if k == 0 || t.len() != 2 + 4 * k { fail("window arity"); }
    let mut w = Vec::new();
    for j in 0..k {
        let g = |i: usize| -> I { t[2 + 4 * j + i].parse().expect("int") };
        if g(1) <= 0 || g(3) <= 0 { fail("window den"); }
        let (u, v) = (q(g(0), g(1)), q(g(2), g(3)));
        if !gwin(u, v, boxes) { fail("window not good for the boxes"); }
        w.push((u, v));
    }
    w
}
// M leaf (a = 6): last runner in [lo,hi] (hi None = unbounded)
fn leaf_m(w: &[(Q, Q)], lo: Q, hi0: Option<Q>) {
    let hi = match hi0 { Some(h) => h, None => {
        let mut best: Option<Q> = None;
        for &(u, v) in w { if lt(u, v) { let b = finite_bound(u, v); best = Some(match best { None => b, Some(x) => minq(x, b) }); } }
        match best { Some(b) => maxq(b, lo), None => fail("M unbounded: no proper window") } } };
    if !no_common_bad(w, lo, hi) { fail("M bad speed remains"); }
}
// N leaf (a = 4,5): base in [lo,hi], mm1 = 6-a further runners.  v fine via (window [p,q], lap n) iff min(q v, n+8/9) - max(p v, n+1/9) >= cm (> if strict)
fn leaf_n(w: &[(Q, Q)], lo: Q, hi: Q, mm1: usize) {
    let (cm, strict) = match mm1 { 1 => (q(2, 9), false), 2 => (q(4, 9), true), _ => fail("N arity") };
    let mut iv: Vec<(Q, Q)> = Vec::new();
    for &(p, qq) in w {
        if !lt(p, qq) { continue; }
        // set of v : v >= cm/(q-p), v >= (n+1/9+cm)/q, v <= (n+8/9-cm)/p
        let nlo = (floor(sub(mul(lo, p), sub(q(8, 9), cm))) - 1).max(0);
        let nhi = ceil(sub(mul(hi, qq), add(q(1, 9), cm))) + 2;
        if nhi - nlo > 200000 { fail("N range"); }
        for n in nlo..=nhi {
            let l = maxq(div(add(add(qi(n), q(1, 9)), cm), qq), div(cm, sub(qq, p)));
            let r = div(sub(add(qi(n), q(8, 9)), cm), p);
            if lt(l, r) || (!strict && l == r) { iv.push((l, r)); }
        }
    }
    iv.sort_by(|a, b| cmp(a.0, b.0));
    let (mut reach, mut rc) = (lo, false); // [lo,reach) covered, reach itself covered iff rc
    for &(l, r) in &iv {
        if !(lt(l, reach) || (l == reach && (!strict || rc))) { if lt(reach, l) { break; } else { continue; } }
        if lt(reach, r) { reach = r; rc = !strict; } else if reach == r && !strict { rc = true; }
        if lt(hi, reach) || (hi == reach && rc) { return; }
    }
    fail("N not covered");
}
// V leaf (a = 5): base in [al,be]; z_7 = y >= al
fn leaf_v(w: &[(Q, Q)], al: Q, be: Q) {
    if !lt(qi(0), al) || !le(al, be) { fail("V piece"); }
    let mut pairs: Vec<(Q, Q)> = Vec::new();
    for &(p, qq) in w {
        let nlo = ceil(sub(mul(p, be), nine(8))).max(0);
        let nhi = floor(sub(mul(qq, al), nine(1)));
        if nhi - nlo > 100000 { fail("V range"); }
        for n in nlo..=nhi {
            let u = maxq(p, div(q(9 * n + 1, 9), al));
            let ww = minq(qq, div(q(9 * n + 8, 9), be));
            if !(lt(qi(0), u) && lt(qi(0), ww)) { fail("V nonpositive"); }
            pairs.push((u, ww));
        }
    }
    let mut hi: Option<Q> = None;
    for &(u, ww) in &pairs { if lt(u, ww) { let b = finite_bound(u, ww); hi = Some(match hi { None => b, Some(x) => minq(x, b) }); } }
    let hi = match hi { Some(h) => maxq(h, al), None => fail("V needs a proper pair") };
    if !no_common_bad(&pairs, al, hi) { fail("V bad speed remains"); }
}

#[derive(Clone, Copy)]
enum Base { Bd(Q, Q), Ub(Q), No }
fn walk(ck: &mut Ck, y: Vec<(Q, Q, usize)>, base: Base) {
    let level: usize = y.iter().map(|b| b.2).sum();
    let t = next_tok(ck);
    // clipped boxes: running maximum of the lower ends
    let mut yc: Vec<(Q, Q)> = Vec::new(); let mut run: Option<Q> = None;
    for b in &y { let lo = match run { Some(r) => maxq(r, b.0), None => b.0 }; run = Some(lo); yc.push((lo, b.1)); }
    let lo_last = run.unwrap();
    let c0 = match base { Base::Bd(p, _) | Base::Ub(p) => Some(p), Base::No => None };
    let c1 = match base { Base::Bd(_, r) => Some(r), _ => None };
    let cc0 = c0.map(|c| maxq(c, lo_last));
    let inv = |c: Q| div(qi(1), c);
    match t[0].as_str() {
        "S" => { bump(ck, "S"); let i: usize = t[1].parse().expect("S idx");
            if i == 0 { let (p, r) = match base { Base::Bd(p, r) => (p, r), _ => fail("S0 on non-bounded base") }; let md = div(add(p, r), qi(2));
                walk(ck, y.clone(), Base::Bd(p, md)); walk(ck, y, Base::Bd(md, r)); }
            else { if i > y.len() { fail("S index"); } if y[i - 1].2 != 1 { fail("S on multiple box"); }
                let md = div(add(y[i - 1].0, y[i - 1].1), qi(2)); let mut a = y.clone(); let mut b = y; a[i - 1].1 = md; b[i - 1].0 = md; walk(ck, a, base); walk(ck, b, base); } }
        "U" => { bump(ck, "U"); let p = match base { Base::Ub(p) => p, _ => fail("U on non-unbounded base") }; let c2 = mul(cc0.unwrap(), qi(2));
            walk(ck, y.clone(), Base::Bd(p, c2)); walk(ck, y, Base::Ub(c2)); }
        "G" => { bump(ck, "G"); let (p, r) = match base { Base::Bd(p, r) => (p, r), _ => fail("G on non-bounded base") }; if level >= 7 { fail("G level"); }
            for rr in 1..=(7 - level) { let mut ny = y.clone(); ny.push((p, r, rr)); walk(ck, ny, if level + rr == 7 { Base::No } else { Base::Ub(r) }); } }
        "T" => { bump(ck, "T"); if level < 2 || level > 5 { fail("T level"); } let (p, r) = match base { Base::Bd(p, r) => (p, r), _ => fail("T on non-bounded base") };
            let mut ny = y.clone(); ny.push((p, r, 1)); walk(ck, ny, Base::Ub(p)); }
        "E" => { bump(ck, "E"); let mut empty = yc.iter().any(|b| lt(b.1, b.0)); if let Some(r) = c1 { if lt(r, lo_last) { empty = true; } } if !empty { fail("E: boxes not empty"); } }
        "C" => { bump(ck, "C"); if level < 3 || level > 6 { fail("C level"); } let r = match base { Base::Bd(_, r) => r, _ => fail("C base") };
            let m: I = t[1].parse().expect("lap"); if m < 0 { fail("C lap"); }
            let u = div(q(9 * m + 1, 9), r); let v = div(q(9 * m + 8, 9), cc0.unwrap());
            if !gwin(u, v, &yc) { fail("C window"); } }
        "R" => { bump(ck, "R"); if level < 3 || level > 6 { fail("R level"); } if !matches!(base, Base::Ub(_)) { fail("R base"); }
            let t0 = q(t[1].parse().unwrap(), t[2].parse().unwrap()); if t0.n < 0 { fail("R t0"); }
            let v = add(t0, mul(q(17, 9), inv(cc0.unwrap()))); if !gwin(t0, v, &yc) { fail("R window"); } }
        "P" => { bump(ck, "P"); if level != 2 || y.len() != 2 { fail("P level"); } let r = match base { Base::Bd(_, r) => r, _ => fail("P base") };
            let di: usize = t[1].parse().unwrap(); let dl = ck.dsets[di].len(); if t.len() != 2 + dl { fail("P arity"); }
            let ms: Vec<I> = t[2..].iter().map(|s| s.parse().unwrap()).collect();
            if !in_class(ck, di, &ms) { fail("P class"); }
            for &m in &ms { if m < 0 { fail("P lap"); } let u = div(q(9 * m + 1, 9), r); let v = div(q(9 * m + 8, 9), cc0.unwrap()); if !gwin(u, v, &yc) { fail("P window"); } } }
        "Q" => { bump(ck, "Q"); if level != 2 || y.len() != 2 || !matches!(base, Base::Ub(_)) { fail("Q placement"); }
            let di: usize = t[1].parse().unwrap(); if !ck.zpat[di] { fail("Q no zero pattern"); }
            let t0 = q(t[2].parse().unwrap(), t[3].parse().unwrap()); if t0.n < 0 { fail("Q t0"); }
            let r0 = inv(cc0.unwrap());
            let ds = ck.dsets[di].clone();
            for &j in &ds { let u = mul(qi(j), t0); let v = add(u, mul(q(9 * j + 8, 9), r0)); if !gwin(u, v, &yc) { fail("Q window"); } } }
        "F" => { bump(ck, "F"); if level < 3 || level > 6 { fail("F level"); } if matches!(base, Base::No) { fail("F base"); }
            let u = q(t[1].parse().unwrap(), t[2].parse().unwrap()); let v = q(t[3].parse().unwrap(), t[4].parse().unwrap());
            if !gwin(u, v, &yc) { fail("F interval"); }
            let len = sub(v, u); let r = inv(cc0.unwrap()); let m = 7 - level;
            let need = |c: Q| mul(c, r);
            let old = match m { 1 => le(need(q(2, 9)), len), 2 => lt(need(q(4, 9)), len), 3 => lt(need(q(10, 9)), len), 4 => lt(need(q(56, 9)), len), _ => fail("F m") };
            let sh = match m { 3 => le(need(ck.sh3), len), 4 => le(need(ck.sh4), len), _ => false };
            if !(old || (ck.sharp && sh)) { fail("F length"); }
            if !old { ck.fsh += 1; } }
        "B" => { bump(ck, "B"); if level != 7 || !matches!(base, Base::No) { fail("B placement"); }
            let t0 = q(t[1].parse().unwrap(), t[2].parse().unwrap()); if !gwin(t0, t0, &yc) { fail("B time"); } }
        "M" => { bump(ck, "M"); if level != 6 { fail("M level"); } let w = windows(&t, &yc);
            match base { Base::Bd(_, r) => leaf_m(&w, cc0.unwrap(), Some(r)), Base::Ub(_) => leaf_m(&w, cc0.unwrap(), None), Base::No => fail("M base") } }
        "N" => { bump(ck, "N"); if level != 4 && level != 5 { fail("N level"); } let r = match base { Base::Bd(_, r) => r, _ => fail("N base") };
            let w = windows(&t, &yc); leaf_n(&w, cc0.unwrap(), r, 6 - level); }
        "V" => { bump(ck, "V"); if level != 5 { fail("V level"); } let w = windows(&t, &yc);
            match base { Base::Bd(_, r) => leaf_v(&w, cc0.unwrap(), r), _ => fail("V base") } }
        "X" => { bump(ck, "X"); ck.x += 1; }
        _ => fail("unknown token"),
    }
}
fn run() {
    let a: Vec<String> = env::args().collect();
    let mut dsets: Vec<Vec<I>> = Vec::new(); let mut pats: Vec<Vec<Vec<I>>> = Vec::new(); let mut zpat: Vec<bool> = Vec::new();
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let w = line.split_whitespace().next().unwrap_or(""); if w.is_empty() || w.starts_with('#') { continue; }
        let es: Vec<(I, I)> = w.split(',').map(|e| { let mut t = e.split(':'); (t.next().unwrap().parse().unwrap(), t.next().unwrap().parse().unwrap()) }).collect();
        let d: Vec<I> = es.iter().map(|e| e.0).collect(); let k: Vec<I> = es.iter().map(|e| e.1).collect();
        let di = match dsets.iter().position(|x| *x == d) { Some(i) => i, None => { dsets.push(d.clone()); pats.push(vec![]); zpat.push(false); dsets.len() - 1 } };
        if k.iter().all(|&x| x == 0) { zpat[di] = true; } pats[di].push(k);
    }
    let sh3 = parse(&env::var("SH3").unwrap_or("44/63".into())); let sh4 = parse(&env::var("SH4").unwrap_or("102/63".into()));
    let toks: Box<dyn Iterator<Item = String>> = Box::new(std::io::BufReader::with_capacity(1 << 20, std::io::stdin()).lines().map(|l| l.unwrap()).filter(|l| !l.trim().is_empty()));
    let mut ck = Ck { dsets, pats, zpat, toks, hash: 0xcbf29ce484222325, cnt: Default::default(), nodes: 0, sharp: env::var("FRULE").map(|x| x == "new").unwrap_or(false), sh3, sh4, fsh: 0, x: 0 };
    let h = next_tok(&mut ck); if (h.len() != 6 && h.len() != 7) || h[0] != "H" { fail("header"); }
    let (z1l, z1h, z2l, z2h, c0) = (parse(&h[1]), parse(&h[2]), parse(&h[3]), parse(&h[4]), parse(&h[5]));
    if h.len() == 6 { walk(&mut ck, vec![(z1l, z1h, 1), (z2l, z2h, 1)], Base::Ub(c0)); }
    else { walk(&mut ck, vec![(z1l, z1h, 1), (z2l, z2h, 1), (c0, parse(&h[6]), 1)], Base::Ub(c0)); }
    if ck.toks.next().is_some() { fail("trailing tokens"); }
    let z3hi = if h.len() == 7 { h[6].clone() } else { "inf".to_string() };
    let g = |k: &str| *ck.cnt.get(k).unwrap_or(&0);
    println!("CHK2 {} BOX z1=[{},{}] z2=[{},{}] z3=[{},{}] nodes={} S={} U={} G={} E={} C={} R={} P={} Q={} X={} F={} B={} M={} N={} V={} T={} Fsharp_only={} hash={:016x}",
        if ck.x == 0 { "ACCEPT-COMPLETE" } else { "ACCEPT-WITH-RESIDUAL" }, h[1], h[2], h[3], h[4], h[5], z3hi, ck.nodes,
        g("S"), g("U"), g("G"), g("E"), g("C"), g("R"), g("P"), g("Q"), g("X"), g("F"), g("B"), g("M"), g("N"), g("V"), g("T"), ck.fsh, ck.hash);
    std::io::stdout().flush().unwrap();
}
fn main() { let h = std::thread::Builder::new().stack_size(256 << 20).spawn(run).unwrap(); if h.join().is_err() { println!("CHK2 REJECT panic (overflow or malformed token)"); std::process::exit(2); } }
