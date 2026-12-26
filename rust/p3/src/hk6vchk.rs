// hk6gchk.rs -- INDEPENDENT exact checker for hk6g certificates (group descent G, box leaf B; boxes carry multiplicities) (K = 6 hierarchy, delta = 1/9).  Seat ROUND7/K6_ROUTE_C.
// Written separately from hk6.rs: no component lists; every window is tested by Lemma G directly (checked i128 arithmetic);
// class test by direct comparison with the pinned list (no canonical form).  Reads the certificate on stdin.
// usage: hk6chk LISTFILE < cert
// ACCEPT means: IF every pattern of LISTFILE is a true St(5;l) and St(4;{(1,0)}) holds (EXACT, PHASE_FABLE), THEN every
// z_1 <= z_2 <= ... <= z_7 with z_1, z_2 in the header boxes and z_3 >= c0 lies in an X box printed, or has t in R with
// ||z_i t|| >= 1/9 for all i.  Leaf rules: see hk6.rs header and REPORT.md sec. 2.
use std::env;
use std::io::{BufRead, Write};
type I = i128;
fn m(a: I, b: I) -> I { a.checked_mul(b).expect("overflow") }
fn ad(a: I, b: I) -> I { a.checked_add(b).expect("overflow") }
#[derive(Clone, Copy, PartialEq, Debug)]
struct F { n: I, d: I }
fn g(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn fr(n: I, d: I) -> F { assert!(d != 0); let k = g(n, d).max(1); if d < 0 { F { n: -n / k, d: -d / k } } else { F { n: n / k, d: d / k } } }
fn leq(a: F, b: F) -> bool { m(a.n, b.d) <= m(b.n, a.d) }
fn mulf(a: F, b: F) -> F { fr(m(a.n, b.n), m(a.d, b.d)) }
fn addf(a: F, b: F) -> F { fr(ad(m(a.n, b.d), m(b.n, a.d)), m(a.d, b.d)) }
fn halfsum(a: F, b: F) -> F { mulf(addf(a, b), fr(1, 2)) }
fn pq(s: &str) -> F { let mut t = s.split('/'); let n: I = t.next().unwrap().parse().expect("int"); let d: I = t.next().map_or(1, |x| x.parse().expect("int")); assert!(d > 0); fr(n, d) }
fn floorf(a: F) -> I { a.n.div_euclid(a.d) }
fn fmax(a: F, b: F) -> F { if leq(a, b) { b } else { a } }
// Lemma G: [u,v] in R and every y in every box has k + 1/9 <= y t <= k + 8/9 on [u,v]
fn lem_g(u: F, v: F, y: &[(F, F)]) -> bool {
    if !leq(u, v) { return false; }
    let ok_r = (0..2).any(|r| leq(fr(9 * r + 1, 9), u) && leq(v, fr(9 * r + 8, 9)));
    if !ok_r { return false; }
    for &(l, h) in y { let k = floorf(addf(mulf(u, l), fr(-1, 9))); if k < 0 { return false; } if !leq(mulf(v, h), fr(ad(m(9, k), 8), 9)) { return false; } }
    true
}
struct Ck { dsets: Vec<Vec<I>>, pats: Vec<Vec<Vec<I>>>, zpat: Vec<bool>, toks: Box<dyn Iterator<Item = String>>, ntok: u64, cnt: [u64; 10], hash: u64, xs: u64, bcnt: u64, mcnt: u64, ncnt: u64, vcnt: u64, tcnt: u64, sharp: bool, fsh: u64 }
fn next(ck: &mut Ck) -> Vec<String> {
    let l = match ck.toks.next() { Some(l) => l, None => fail("truncated") }; ck.ntok += 1;
    for b in l.bytes().chain(std::iter::once(b'\n')) { ck.hash ^= b as u64; ck.hash = ck.hash.wrapping_mul(0x100000001b3); }
    l.split_whitespace().map(|s| s.to_string()).collect()
}
fn in_class(ck: &Ck, di: usize, t: &[I]) -> bool {
    let d = &ck.dsets[di];
    for p in &ck.pats[di] {
        let s = (t[0] - p[0]).div_euclid(d[0]); if (0..d.len()).all(|i| t[i] - p[i] == s * d[i]) { return true; }
        let s = (t[0] + p[0] + 1).div_euclid(d[0]); if (0..d.len()).all(|i| t[i] + p[i] + 1 == s * d[i]) { return true; }
    }
    false
}

// ===== K6_MULTI extension: leaves M (a = 6) and N (a = 4, 5), written for this checker (exact, checked i128) =====
fn ltf(a: F, b: F) -> bool { m(a.n, b.d) < m(b.n, a.d) }
fn fminf(a: F, b: F) -> F { if leq(a, b) { a } else { b } }
fn ceilf(a: F) -> I { -((-a.n).div_euclid(a.d)) }
// windows "k u1n u1d v1n v1d ...": every window must pass Lemma G (inside R and inside Gamma(boxes))
fn read_wins(t: &[String], yc: &[(F, F)]) -> Vec<(F, F)> {
    let k: usize = t[1].parse().unwrap(); if k == 0 || t.len() != 2 + 4 * k { fail("window arity"); }
    let mut w = Vec::new();
    for j in 0..k { let p = |i: usize| -> I { t[2 + 4 * j + i].parse().unwrap() };
        if p(1) <= 0 || p(3) <= 0 { fail("window den"); }
        let (u, v) = (fr(p(0), p(1)), fr(p(2), p(3))); if !lem_g(u, v, yc) { fail("window not in Gamma"); } w.push((u, v)); }
    w
}
// M leaf: last runner v in [lo, hi] (hi = None: unbounded).  v is bad on all of window [u,w] iff v in some open interval
// ((9n-1)/(9u), (9n+1)/(9w)).  Accept iff no v in [lo,hi] lies in the bad set of every window.
fn bad_list(u: F, w: F, lo: F, hi: F) -> Option<Vec<(F, F)>> {
    let n0 = (floorf(addf(mulf(lo, w), fr(-1, 9))) - 1).max(0); let n1 = ceilf(addf(mulf(hi, u), fr(1, 9))) + 1;
    if n1 - n0 > 200000 { return None; } // too many bad intervals: this window is skipped (fewer windows only weakens the leaf: sound)
    let mut out: Vec<(F, F)> = Vec::new();
    for n in n0..=n1 { let l = mulf(fr(9 * n - 1, 9), fr(u.d, u.n)); let r = mulf(fr(9 * n + 1, 9), fr(w.d, w.n));
        if ltf(l, r) && ltf(lo, r) && ltf(l, hi) { if let Some(x) = out.last_mut() { if ltf(l, x.1) { x.1 = fmax(x.1, r); continue; } } out.push((l, r)); } }
    Some(out)
}
fn leaf_m(w: &[(F, F)], lo: F, hi0: Option<F>) {
    let hi = match hi0 { Some(h) => h, None => {
        // unbounded: a non-degenerate window [u,w] has no bad interval with n (w-u) >= (u+w)/9, so its bad set is below (9N+1)/(9w)
        let mut best: Option<F> = None;
        for &(u, ww) in w { if !ltf(u, ww) { continue; } let d = addf(ww, fr(-u.n, u.d)); let nmax = floorf(mulf(addf(u, ww), fr(d.d, 9 * d.n))) + 1;
            let b = mulf(fr(9 * nmax + 1, 9), fr(ww.d, ww.n)); best = Some(match best { None => b, Some(x) => fminf(x, b) }); }
        match best { Some(b) => fmax(b, lo), None => fail("M unbounded needs a proper window") } } };
    let mut cur: Option<Vec<(F, F)>> = None;
    for &(u, ww) in w { let bk = match bad_list(u, ww, lo, hi) { Some(b) => b, None => continue };
        let ns = match &cur { None => bk, Some(c) => { let mut out = Vec::new(); let (mut i, mut j) = (0, 0);
            while i < c.len() && j < bk.len() { let l = fmax(c[i].0, bk[j].0); let r = fminf(c[i].1, bk[j].1);
                if ltf(l, r) && ltf(lo, r) && ltf(l, hi) { out.push((l, r)); } if ltf(c[i].1, bk[j].1) { i += 1; } else { j += 1; } } out } };
        if ns.is_empty() { xchk(w, lo, hi, 0); return; } cur = Some(ns); }
    fail("M bad speed remains");
}
// N leaf: base runner v in [lo, hi] (bounded), m - 1 further free runners >= v.  Via window [p,q] and lap n, v is fine iff
// min(q v, n+8/9) - max(p v, n+1/9) >= cm (m-1 = 1, cm = 2/9) or > cm (m-1 = 2, cm = 4/9): then the sub-window of length >= cm/v
// on which v is good contains a good time for the others by the checker's own F constants.
fn leaf_n(w: &[(F, F)], lo: F, hi: F, mm1: usize) {
    let (cm, strict) = match mm1 { 1 => (fr(2, 9), false), 2 => (fr(4, 9), true), _ => fail("N m") };
    // intervals [l, r] (closed if !strict, open if strict); cover [lo, hi]
    let mut iv: Vec<(F, F)> = Vec::new();
    for &(p, qq) in w { if !ltf(p, qq) { continue; } let d = addf(qq, fr(-p.n, p.d));
        let n0 = (floorf(addf(mulf(lo, p), addf(fr(-8, 9), cm))) - 1).max(0); let n1 = ceilf(addf(mulf(hi, qq), addf(fr(-1, 9), fr(-cm.n, cm.d)))) + 1;
        if n1 - n0 > 200000 { fail("N range"); }
        for n in n0..=n1 { let l = fmax(mulf(addf(fr(9 * n + 1, 9), cm), fr(qq.d, qq.n)), mulf(cm, fr(d.d, d.n)));
            let r = mulf(addf(fr(9 * n + 8, 9), fr(-cm.n, cm.d)), fr(p.d, p.n));
            if ltf(l, r) || (!strict && l == r) { iv.push((l, r)); } } }
    iv.sort_by(|x, y| if ltf(x.0, y.0) { std::cmp::Ordering::Less } else if x.0 == y.0 { std::cmp::Ordering::Equal } else { std::cmp::Ordering::Greater });
    // sweep: every point of [lo, reach) is covered; rc = reach itself covered.  Interval [l,r] (closed) or (l,r) (open, strict).
    let mut reach = lo; let mut rc = false; let closed_i = !strict;
    for &(l, r) in &iv {
        let connects = ltf(l, reach) || (l == reach && closed_i);
        if !connects { if ltf(reach, l) { break; } else { continue; } }
        if ltf(reach, r) { reach = r; rc = closed_i; } else if reach == r && closed_i { rc = true; }
        if ltf(hi, reach) || (hi == reach && rc) { xchk(w, lo, hi, mm1); return; } }
    fail("N not covered");
}


// V leaf (FABLE_K6 Lemma V, virtual windows), a = 5, base z_6 in [al, be], windows in Gamma(Y).  For every window [p,q] and lap n >= 0 with
// p*be <= n+8/9 and n+1/9 <= q*al put U = max(p, (n+1/9)/al), W = min(q, (n+8/9)/be) (U > W allowed).  A z_7 = y >= al that is bad on the whole
// moving good fragment of z_6 lies in Bad+(U,W) = union_m>=0 ((9m-1)/(9U), (9m+1)/(9W)).  Accept iff some pair has U < W and no y >= al lies in
// Bad+ of every admissible pair.  Bad+(U,W) lies below (9M+1)/(9W), M = floor((U+W)/(9(W-U)))+1, for U < W; this bounds the range.
// Uses every admissible pair (a superset of any chosen list: sound).  Exact checked i128 rationals.
fn leaf_v(w: &[(F, F)], al: F, be: F) {
    if !ltf(fr(0, 1), al) || !leq(al, be) { fail("V piece"); }
    let mut pairs: Vec<(F, F)> = Vec::new();
    for &(p, q) in w {
        let nlo = ceilf(addf(mulf(p, be), fr(-8, 9))).max(0); let nhi = floorf(addf(mulf(q, al), fr(-1, 9)));
        if nhi - nlo > 100000 { fail("V range"); }
        for n in nlo..=nhi {
            let u = fmax(p, mulf(fr(9 * n + 1, 9), fr(al.d, al.n))); let ww = fminf(q, mulf(fr(9 * n + 8, 9), fr(be.d, be.n)));
            if !(ltf(fr(0, 1), u) && ltf(fr(0, 1), ww)) { fail("V nonpositive"); }
            pairs.push((u, ww));
        }
    }
    // best proper pair gives the finite range
    let mut hi: Option<F> = None; let mut bi = 0usize;
    for (i, &(u, ww)) in pairs.iter().enumerate() { if !ltf(u, ww) { continue; }
        let d = addf(ww, fr(-u.n, u.d)); let mm = floorf(mulf(addf(u, ww), fr(d.d, 9 * d.n))) + 1;
        let b = mulf(fr(9 * mm + 1, 9), fr(ww.d, ww.n));
        if hi.map_or(true, |h| ltf(b, h)) { hi = Some(b); bi = i; } }
    let hi = match hi { Some(h) => fmax(h, al), None => fail("V needs a proper pair") };
    let mut order: Vec<usize> = (0..pairs.len()).collect(); order.swap(0, bi);
    let mut cur: Option<Vec<(F, F)>> = None;
    for &i in &order { let (u, ww) = pairs[i]; let bk = match bad_list(u, ww, al, hi) { Some(b) => b, None => continue };
        let ns = match &cur { None => bk, Some(c) => { let mut out = Vec::new(); let (mut i, mut j) = (0, 0);
            while i < c.len() && j < bk.len() { let l = fmax(c[i].0, bk[j].0); let r = fminf(c[i].1, bk[j].1);
                if ltf(l, r) && ltf(al, r) && ltf(l, hi) { out.push((l, r)); } if ltf(c[i].1, bk[j].1) { i += 1; } else { j += 1; } } out } };
        if ns.is_empty() { return; } cur = Some(ns); }
    fail("V bad speed remains");
}
// XCHK: independent f64 cross-check of an accepted M/N leaf on a grid of 401 speeds (closed-form test, tolerance 1e-9)
static XBAD: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn ff(a: F) -> f64 { a.n as f64 / a.d as f64 }
fn xchk(w: &[(F, F)], lo: F, hi: F, mm1: usize) {
    if env::var("XCHK").is_err() { return; }
    let (l, h) = (ff(lo), ff(hi)); let cm = match mm1 { 0 => 0.0, 1 => 2.0 / 9.0, _ => 4.0 / 9.0 };
    for i in 0..=400 { let v = l + (h - l) * (i as f64) / 400.0; let mut ok = false;
        for &(p, q) in w { let (pv, qv) = (ff(p) * v, ff(q) * v);
            let j0 = (pv - 2.0).floor() as i64; let j1 = (qv + 2.0).ceil() as i64;
            for j in j0..=j1 { let jf = j as f64; if qv.min(jf + 8.0 / 9.0) - pv.max(jf + 1.0 / 9.0) >= cm - 1e-9 { ok = true; break; } }
            if ok { break; } }
        if !ok { XBAD.fetch_add(1, std::sync::atomic::Ordering::Relaxed); eprintln!("XFAIL v={} lo={} hi={} m-1={}", v, l, h, mm1); } }
}
fn fail(msg: &str) -> ! { println!("HK6MCHK REJECT {}", msg); std::process::exit(1) }
// base: Bd(c0,c1) | Ub(C0) | No.   y: distinct tracked boxes (lo, hi, multiplicity); level a = sum of multiplicities
#[derive(Clone, Copy)]
enum Bs { Bd(F, F), Ub(F), No }
fn walk(ck: &mut Ck, y: Vec<(F, F, usize)>, b: Bs) {
    let a: usize = y.iter().map(|x| x.2).sum(); let nb = y.len();
    let t = next(ck);
    let mut yc: Vec<(F, F)> = y.iter().map(|x| (x.0, x.1)).collect(); for i in 1..nb { yc[i].0 = fmax(yc[i].0, yc[i - 1].0); }
    let lo_last = yc[nb - 1].0;
    let (c0, c1) = match b { Bs::Bd(p, q) => (Some(p), Some(q)), Bs::Ub(p) => (Some(p), None), Bs::No => (None, None) };
    let cc0 = c0.map(|c| fmax(c, lo_last));
    let inv = |c: F| fr(c.d, c.n);
    match t[0].as_str() {
        "S" => { let i: usize = t[1].parse().unwrap(); ck.cnt[0] += 1;
            if i == 0 { let (p, q) = match b { Bs::Bd(p, q) => (p, q), _ => fail("S0 not bounded") }; let md = halfsum(p, q); walk(ck, y.clone(), Bs::Bd(p, md)); walk(ck, y, Bs::Bd(md, q)); }
            else { if i > nb { fail("S index"); } if y[i - 1].2 != 1 { fail("S on shared box"); } let md = halfsum(y[i - 1].0, y[i - 1].1); let (mut lo, mut hi) = (y.clone(), y); lo[i - 1].1 = md; hi[i - 1].0 = md; walk(ck, lo, b); walk(ck, hi, b); } }
        "U" => { let p = match b { Bs::Ub(p) => p, _ => fail("U not unbounded") }; ck.cnt[1] += 1; let c2 = mulf(cc0.unwrap(), fr(2, 1)); walk(ck, y.clone(), Bs::Bd(p, c2)); walk(ck, y, Bs::Ub(c2)); }
        "G" => { let (p, q) = match b { Bs::Bd(p, q) => (p, q), _ => fail("G not bounded") }; if a >= 7 { fail("G at a=7"); } ck.cnt[2] += 1;
            for r in 1..=(7 - a) { let mut ny = y.clone(); ny.push((p, q, r)); walk(ck, ny, if a + r == 7 { Bs::No } else { Bs::Ub(q) }); } }
        "E" => { ck.cnt[3] += 1; let emp = (0..nb).any(|i| !leq(yc[i].0, yc[i].1)) || c1.map_or(false, |c1| !leq(lo_last, c1)); if !emp { fail("E not empty"); } }
        "C" => { if a < 3 || a > 6 { fail("C level"); } let c1 = match b { Bs::Bd(_, q) => q, _ => fail("C not bounded") }; ck.cnt[4] += 1;
            let mm: I = t[1].parse().unwrap(); if mm < 0 { fail("C lap<0"); }
            let u = mulf(fr(9 * mm + 1, 9), inv(c1)); let v = mulf(fr(9 * mm + 8, 9), inv(cc0.unwrap()));
            if !lem_g(u, v, &yc) { fail("C window"); } }
        "R" => { if a < 3 || a > 6 { fail("R level"); } if !matches!(b, Bs::Ub(_)) { fail("R not unbounded"); } ck.cnt[5] += 1;
            let t0 = fr(t[1].parse().unwrap(), t[2].parse().unwrap()); if t0.n < 0 { fail("R T0<0"); }
            let v = addf(t0, mulf(fr(17, 9), inv(cc0.unwrap())));
            if !lem_g(t0, v, &yc) { fail("R window"); } }
        "P" => { if a != 2 || nb != 2 { fail("P level"); } let c1 = match b { Bs::Bd(_, q) => q, _ => fail("P not bounded") }; ck.cnt[6] += 1;
            let di: usize = t[1].parse().unwrap(); let d = ck.dsets[di].clone(); if t.len() != 2 + d.len() { fail("P arity"); }
            let ms: Vec<I> = t[2..].iter().map(|s| s.parse().unwrap()).collect();
            if !in_class(ck, di, &ms) { fail("P class"); }
            for &mm in &ms { if mm < 0 { fail("P lap<0"); } let u = mulf(fr(9 * mm + 1, 9), inv(c1)); let v = mulf(fr(9 * mm + 8, 9), inv(cc0.unwrap())); if !lem_g(u, v, &yc) { fail("P window"); } } }
        "Q" => { if a != 2 || nb != 2 || !matches!(b, Bs::Ub(_)) { fail("Q misplaced"); } ck.cnt[7] += 1;
            let di: usize = t[1].parse().unwrap(); if !ck.zpat[di] { fail("Q no zero pattern"); }
            let t0 = fr(t[2].parse().unwrap(), t[3].parse().unwrap()); if t0.n < 0 { fail("Q T0<0"); }
            let r0 = inv(cc0.unwrap());
            for &j in &ck.dsets[di].clone() { let u = mulf(fr(j, 1), t0); let v = addf(u, mulf(fr(9 * j + 8, 9), r0)); if !lem_g(u, v, &yc) { fail("Q window"); } } }
        "F" => { if a < 3 || a > 6 { fail("F level"); } if matches!(b, Bs::No) { fail("F no base"); } ck.cnt[9] += 1;
            let u = fr(t[1].parse().unwrap(), t[2].parse().unwrap()); let v = fr(t[3].parse().unwrap(), t[4].parse().unwrap());
            if !lem_g(u, v, &yc) { fail("F interval"); }
            let l = addf(v, fr(-u.n, u.d)); let r = inv(cc0.unwrap());
            let m = 7 - a; let nr_of = |need: F| mulf(need, r);
            let old_ok = match m { 1 => leq(nr_of(fr(2, 9)), l), 2 => leq(nr_of(fr(4, 9)), l) && nr_of(fr(4, 9)) != l, 3 => leq(nr_of(fr(10, 9)), l) && nr_of(fr(10, 9)) != l, 4 => leq(nr_of(fr(56, 9)), l) && nr_of(fr(56, 9)) != l, _ => fail("F m") };
            let sh_ok = match m { 3 => leq(nr_of(fr(44, 63)), l), 4 => leq(nr_of(fr(102, 63)), l), _ => false };
            let ok = old_ok || (ck.sharp && sh_ok); if ok && !old_ok { ck.fsh += 1; }
            if !ok { fail("F length"); } }
        "B" => { if a != 7 || !matches!(b, Bs::No) { fail("B misplaced"); } ck.cnt[6] += 0; ck.cnt[9] += 0; ck.bcnt += 1;
            let t0 = fr(t[1].parse().unwrap(), t[2].parse().unwrap()); if !lem_g(t0, t0, &yc) { fail("B time"); } }
        "M" => { if a != 6 || nb == 0 { fail("M level"); } let w = read_wins(&t, &yc); ck.mcnt += 1;
            match b { Bs::Bd(_, q) => leaf_m(&w, cc0.unwrap(), Some(q)), Bs::Ub(_) => leaf_m(&w, cc0.unwrap(), None), Bs::No => fail("M no base") } }
        "N" => { if a != 4 && a != 5 { fail("N level"); } let q = match b { Bs::Bd(_, q) => q, _ => fail("N not bounded") }; let w = read_wins(&t, &yc); ck.ncnt += 1;
            leaf_n(&w, cc0.unwrap(), q, 6 - a) }
        "T" => { if a < 2 || a > 5 { fail("T level"); } let (p, q) = match b { Bs::Bd(p, q) => (p, q), _ => fail("T not bounded") }; ck.tcnt += 1;
            let mut ny = y.clone(); ny.push((p, q, 1)); walk(ck, ny, Bs::Ub(p)); }
        "V" => { if a != 5 || nb == 0 { fail("V level"); } let w = read_wins(&t, &yc); ck.vcnt += 1;
            match b { Bs::Bd(_, q) => leaf_v(&w, cc0.unwrap(), q), _ => fail("V not bounded") } }
        "X" => { ck.cnt[8] += 1; ck.xs += 1; }
        _ => fail("token"),
    }
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let mut dsets: Vec<Vec<I>> = Vec::new(); let mut pats: Vec<Vec<Vec<I>>> = Vec::new(); let mut zpat: Vec<bool> = Vec::new();
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let w = line.split_whitespace().next().unwrap_or(""); if w.is_empty() || w.starts_with('#') { continue; }
        let es: Vec<(I, I)> = w.split(',').map(|e| { let mut t = e.split(':'); (t.next().unwrap().parse().unwrap(), t.next().unwrap().parse().unwrap()) }).collect();
        let d: Vec<I> = es.iter().map(|e| e.0).collect(); let k: Vec<I> = es.iter().map(|e| e.1).collect();
        let di = match dsets.iter().position(|x| *x == d) { Some(i) => i, None => { dsets.push(d.clone()); pats.push(vec![]); zpat.push(false); dsets.len() - 1 } };
        if k.iter().all(|&x| x == 0) { zpat[di] = true; } pats[di].push(k);
    }
    let toks: Box<dyn Iterator<Item = String>> = Box::new(std::io::BufReader::with_capacity(1 << 20, std::io::stdin()).lines().map(|l| l.unwrap()).filter(|l| !l.trim().is_empty()));
    let mut ck = Ck { dsets, pats, zpat, toks, ntok: 0, cnt: [0; 10], hash: 0xcbf29ce484222325, xs: 0, bcnt: 0, mcnt: 0, ncnt: 0, vcnt: 0, tcnt: 0, sharp: env::var("FRULE").map(|x| x == "new").unwrap_or(false), fsh: 0 };
    let h = next(&mut ck); if (h.len() != 6 && h.len() != 7) || h[0] != "H" { fail("header"); }
    let (z1lo, z1hi, z2lo, z2hi, c0) = (pq(&h[1]), pq(&h[2]), pq(&h[3]), pq(&h[4]), pq(&h[5]));
    // 6 fields: root a = 2, z_3 >= c0.  7 fields: root a = 3 with z_3 in [c0, C3], z_4 >= c0 (region z_3 <= C3).
    if h.len() == 6 { walk(&mut ck, vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1)], Bs::Ub(c0)); } else { walk(&mut ck, vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1), (c0, pq(&h[6]), 1)], Bs::Ub(c0)); }
    if ck.toks.next().is_some() { fail("trailing tokens"); }
    let c = ck.cnt;
    println!("HK6MCHK {} root z1=[{},{}] z2=[{},{}] c0={} S={} U={} G={} E={} C={} R={} P={} Q={} X={} F={} B={} M={} N={} V={} T={} Fsharp_only={} hash={:016x}", if ck.xs == 0 { "ACCEPT-COMPLETE" } else { "ACCEPT-WITH-RESIDUAL" },
        h[1], h[2], h[3], h[4], h[5], c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], ck.bcnt, ck.mcnt, ck.ncnt, ck.vcnt, ck.tcnt, ck.fsh, ck.hash);
    if env::var("XCHK").is_ok() { println!("XCHK grid failures: {}", XBAD.load(std::sync::atomic::Ordering::Relaxed)); }
    std::io::stdout().flush().unwrap();
}
