// hk6w.rs (WOW_B copy of K6_ROUTE_C/src/hk6g.rs; only change: env FRULE=new uses the sharp free-top thresholds 44/63 (m=3) and 102/63 (m=4) of WOW_B/PROOFS.md)
// hk6.rs -- hierarchical PF tiler for K = 6 (z_1 < 8 <= z_2 <= ... <= z_7), delta = 1/9.  Seat ROUND7/K6_ROUTE_C.
// Generator only: soundness is decided by the separately written checker src/hk6chk.rs.
// Mathematics (quoted, not new): Theorem PF / Cor. PF-cell / Cor. PF-ray (PHASE_OPUS_A), Corollary H (PHASE_FABLE sec. 5:
// for a >= 3 tracked runners a single base lap inside Gamma(Y) suffices, from the EXACT St(4;{(1,0)})), a = 2 cells/rays with the
// pinned St(5) list of K5_PHASE (l5_ext.txt).  Functions gamma/lapset/feasible/ray for a = 2 are adapted from K5_PHASE/src/pf5.rs.
//
// Node = (a tracked boxes Y_1..Y_a for z_1..z_a, base c = z_{a+1} in [c0,c1] or [C0,inf)).  Boxes are clipped by sorting before
// every test: lo(Y_{i+1}) := max(lo(Y_{i+1}), lo(Y_i)), c0 := max(c0, lo(Y_a)).
// Certificate tokens (pre-order, one per line):
//   H z1lo z1hi z2lo z2hi c0            root: a = 2, base z_3 in [c0, inf)
//   S i      bisect tracked box i (1..a) at its (unclipped) midpoint; lower half first
//   S 0      bisect bounded base range at its midpoint
//   U        unbounded base [C0,inf) -> [C0,2C0] then [2C0,inf)
//   G        group descent on bounded base [c0,c1] at level a (m = 7 - a free): m subtrees r = 1..m, subtree r = the free runners
//            with exactly r of them in [c0,c1]: new tracked box [c0,c1] of multiplicity r, new base [c1,inf) (none if a + r = 7)
//   B n d    (a = 7) single time t = n/d in Gamma(all boxes)
//   F un ud vn vd  free-top interval rule (m = 7 - a, see free_rule)
//   E        empty by sorting
//   C M      (a >= 3, bounded) single window lap M
//   R n d    (a >= 3, unbounded) single window ray, T0 = n/d
//   P di M.. (a = 2, bounded) St(5) cell
//   Q di n d (a = 2, unbounded) St(5) kappa = 0 ray
//   X        open
use std::collections::HashSet;
use std::env;
use std::io::{BufWriter, Write};
type I = i128;
#[derive(Clone, Copy, Debug, PartialEq)]
struct Q { n: I, d: I }
fn gcd(a: I, b: I) -> I { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: I, d: I) -> Q { let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn le(a: Q, b: Q) -> bool { a.n * b.d <= b.n * a.d }
fn lt(a: Q, b: Q) -> bool { a.n * b.d < b.n * a.d }
fn mul(a: Q, b: Q) -> Q { q(a.n * b.n, a.d * b.d) }
fn add(a: Q, b: Q) -> Q { q(a.n * b.d + b.n * a.d, a.d * b.d) }
fn sub(a: Q, b: Q) -> Q { q(a.n * b.d - b.n * a.d, a.d * b.d) }
fn fl(a: Q) -> I { a.n.div_euclid(a.d) }
fn ce(a: Q) -> I { -((-a.n).div_euclid(a.d)) }
fn qmax(a: Q, b: Q) -> Q { if le(a, b) { b } else { a } }
fn qmin(a: Q, b: Q) -> Q { if le(a, b) { a } else { b } }
fn f(a: Q) -> f64 { a.n as f64 / a.d as f64 }
fn pq(s: &str) -> Q { let mut t = s.split('/'); let n: I = t.next().unwrap().parse().unwrap(); let d: I = t.next().map_or(1, |x| x.parse().unwrap()); q(n, d) }
fn show(a: Q) -> String { if a.d == 1 { format!("{}", a.n) } else { format!("{}/{}", a.n, a.d) } }
fn mid(a: Q, b: Q) -> Q { mul(add(a, b), q(1, 2)) }
fn gamma(boxes: &[(Q, Q)]) -> Vec<(Q, Q)> {
    let mut cur = vec![(q(1, 9), q(8, 9)), (q(10, 9), q(17, 9))];
    for &(lo, hi) in boxes {
        let mut nx = Vec::new();
        for &(l, u) in &cur {
            let k0 = (fl(mul(l, lo)) - 1).max(0); let kmax = fl(mul(u, hi)) + 1;
            for k in k0..=kmax { let a = q((9 * k + 1) * lo.d, 9 * lo.n); let b = q((9 * k + 8) * hi.d, 9 * hi.n); let (x, y) = (qmax(a, l), qmin(b, u)); if le(x, y) { nx.push((x, y)); } }
        }
        cur = nx; if cur.is_empty() { break; }
    }
    cur
}
fn clip(bx: &[(Q, Q)]) -> Vec<(Q, Q)> { let mut v = bx.to_vec(); for i in 1..v.len() { if lt(v[i].0, v[i - 1].0) { v[i].0 = v[i - 1].0; } } v }
fn lapset(g: &[(Q, Q)], c0: Q, c1: Q) -> Vec<bool> {
    let mmax = fl(mul(c1, q(17, 9))) + 2; let mut s = vec![false; mmax as usize + 1];
    for &(a, b) in g { let lo = ce(sub(mul(c1, a), q(1, 9))).max(0); let hi = fl(sub(mul(c0, b), q(8, 9))).min(mmax); let mut m = lo; while m <= hi { s[m as usize] = true; m += 1; } }
    s
}
fn canon(d: &[i64], kap: &[i64]) -> Vec<i64> { let c = kap[0].div_euclid(d[0]); kap.iter().zip(d).map(|(k, j)| k - c * j).collect() }
struct Cfg { dsets: Vec<Vec<i64>>, cls: Vec<HashSet<Vec<i64>>>, zero: Vec<bool>, k0: i64 }
fn feasible(cfg: &Cfg, s: &[bool]) -> Option<(usize, Vec<i64>)> {
    let k0 = cfg.k0; let mmax = s.len() as i64 - 1;
    for (di, d) in cfg.dsets.iter().enumerate() {
        let nmax = mmax / d[0] + 1;
        for n in 0..=nmax {
            let mut ks: Vec<Vec<i64>> = Vec::new(); let mut ok = true;
            for &j in d { let mut v = Vec::new(); for k in -k0..=k0 { let m = j * n + k; if m >= 0 && m <= mmax && s[m as usize] { v.push(m); } } if v.is_empty() { ok = false; break; } ks.push(v); }
            if !ok { continue; }
            let mut idx = vec![0usize; d.len()];
            loop {
                let ms: Vec<i64> = (0..d.len()).map(|t| ks[t][idx[t]]).collect();
                if cfg.cls[di].contains(&canon(d, &ms)) { return Some((di, ms)); }
                let mut t = 0; loop { if t == d.len() { break; } idx[t] += 1; if idx[t] < ks[t].len() { break; } idx[t] = 0; t += 1; }
                if t == d.len() { break; }
            }
        }
    }
    None
}
// interval system: T0 >= 0 with [j T0, j T0 + (j + 8/9) rho0] inside one component for every j in d
fn ray_d(g: &[(Q, Q)], d: &[i64], c: Q) -> Option<Q> {
    let r0 = q(c.d, c.n); let mut cur: Vec<(Q, Q)> = vec![(q(0, 1), q(2, 1))];
    for &j in d {
        let mut nx = Vec::new(); let len = mul(q(9 * j as I + 8, 9), r0);
        for &(a, b) in g { let hi = sub(b, len); if lt(hi, a) { continue; } let lo = q(a.n, a.d * j as I); let hi = q(hi.n, hi.d * j as I);
            for &(x, y) in &cur { let (u, v) = (qmax(x, lo), qmin(y, hi)); if le(u, v) { nx.push((u, v)); } } }
        cur = nx; if cur.is_empty() { return None; }
    }
    let mut best = cur[0]; for &(u, v) in &cur { if lt(sub(best.1, best.0), sub(v, u)) { best = (u, v); } }
    let (u, v) = best; if u == v { return Some(u); }
    let mut den: I = 16; loop { let n = ce(mul(u, q(den, 1))); let t = q(n, den); if le(u, t) && le(t, v) { return Some(t); } den *= 2; if den > (1 << 50) { return Some(u); } }
}
// free-top rule (Lemma C0 of N7K4_SHORT, union bound): m = 7 - a free runners all >= c0; J in Gamma with
// m = 1: |J| >= 2/(9 c0); m = 2: |J| > 4/(9 c0) (two-runner chain lemma); m = 3: |J| > 10/(9 c0), m = 4: |J| > 56/(9 c0)
// (component-length lemma).  Proofs: REPORT.md sec. 2.
// WOW_E: FRULE=lam adds the phase-aware rule c0*|J| > Lam_m(x), x = c0 * left end of J, from the table in env LAMT
// ("3:1=0.55,2=0.6;5:3=0.8"; grid point = smallest key >= x; beyond the last key no rule).  f64, CONDITIONAL on the table.
static LAMTAB: std::sync::OnceLock<Vec<Vec<(f64, f64)>>> = std::sync::OnceLock::new();
fn lamtab() -> &'static Vec<Vec<(f64, f64)>> { LAMTAB.get_or_init(|| { let mut t = vec![Vec::new(); 8]; let s = env::var("LAMT").unwrap_or_default();
    for part in s.split(';') { if part.is_empty() { continue; } let mut it = part.split(':'); let m: usize = it.next().unwrap().parse().unwrap();
        for e in it.next().unwrap().split(',') { let mut kv = e.split('='); let x: f64 = kv.next().unwrap().parse().unwrap(); let v: f64 = kv.next().unwrap().parse().unwrap(); t[m].push((x, v)); } t[m].sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); }
    t }) }
fn lam_ok(m: usize, c0: Q, u: Q, l: Q) -> bool { let x = f(c0) * f(u); for &(k, v) in &lamtab()[m] { if k >= x { return f(c0) * f(l) > v; } } false }
// WOW_E rule M1 (one free runner, all components of Gamma at once; PROOFS sec. 7).  The last free runner, speed v in [c0, c1]
// (c1 = inf allowed), is bad on all of a component J = [a, b] iff v lies in B_J = union_n ((n - 1/9)/a, (n + 1/9)/b).  If
// [c0, c1] meets no point of the intersection of the B_J over the components used, some t in Gamma is good for v: leaf.
// f64 with the bad intervals enlarged by 1e-9 (conservative); generator/probe only, a checker must redo it exactly.
fn m1_rule(g: &[(Q, Q)], c0: Q, c1: Option<Q>) -> bool {
    if env::var("M1").map(|x| x != "1").unwrap_or(true) { return false; }
    let (c0f, c1f) = (f(c0), c1.map(f).unwrap_or(f64::INFINITY)); let e = 1e-9;
    let mut comps: Vec<(f64, f64)> = g.iter().map(|&(u, v)| (f(u), f(v))).filter(|&(a, b)| b - a > 1e-12).collect();
    if comps.is_empty() { return false; }
    comps.sort_by(|x, y| (y.1 - y.0).partial_cmp(&(x.1 - x.0)).unwrap());
    let mut s: Option<Vec<(f64, f64)>> = None;
    for &(a, b) in &comps {
        let nmax_ne = ((a + b) / (9.0 * (b - a))).ceil() as i64 + 1; let nlo = ((c0f * b - 1.0 / 9.0).floor() as i64 - 1).max(0);
        let nhi = if c1f.is_finite() { ((c1f * a + 1.0 / 9.0).ceil() as i64 + 1).min(nmax_ne) } else { nmax_ne };
        if nhi - nlo > 20000 { continue; }
        let mut bk: Vec<(f64, f64)> = Vec::new();
        for n in nlo..=nhi { let (p, q) = ((n as f64 - 1.0 / 9.0) / a - e, (n as f64 + 1.0 / 9.0) / b + e); if p < q && q > c0f && p < c1f { bk.push((p.max(c0f - e), q.min(if c1f.is_finite() { c1f + e } else { q }))); } }
        let ns: Vec<(f64, f64)> = match &s { None => bk, Some(cur) => { let mut out = Vec::new(); let (mut i, mut j) = (0, 0);
            while i < cur.len() && j < bk.len() { let lo = cur[i].0.max(bk[j].0); let hi = cur[i].1.min(bk[j].1); if lo < hi { out.push((lo, hi)); } if cur[i].1 < bk[j].1 { i += 1; } else { j += 1; } } out } };
        if ns.is_empty() { return true; }
        s = Some(ns);
    }
    false
}

// K6_MULTI rule MF (multi-component, generator side, f64 conservative): base runner v = z_{a+1} in [c0,c1] handled exactly against
// every component J=[a,b] of Gamma; the other m-1 free runners (speeds >= v) by the free-top constant cm (old constants: m-1=1: 2/9, m-1=2: 4/9).
// v is fine via (J,n) iff min(b v, n+8/9) - max(a v, n+1/9) >= cm, i.e. v in [max((n+1/9+cm)/b, cm/(b-a)), (n+8/9-cm)/a].
static STATS: [std::sync::atomic::AtomicU64; 16] = [const { std::sync::atomic::AtomicU64::new(0) }; 16];
fn bump(i: usize) { STATS[i].fetch_add(1, std::sync::atomic::Ordering::Relaxed); }

// K6_MULTI: exact rational M1 for a bounded base (degenerate one-point components allowed): v in [c0,c1] is bad for component
// [u,w] iff v in the open interval ((9n-1)/(9u), (9n+1)/(9w)) for some n; the node closes iff no v in [c0,c1] lies in all of them.
fn wins(t: &str, g: &[(Q, Q)]) -> String { let mut s = format!("{} {}", t, g.len()); for &(u, v) in g { s.push_str(&format!(" {} {} {} {}", u.n, u.d, v.n, v.d)); } s }
fn m1x(g: &[(Q, Q)], c0: Q, c1: Q) -> bool {
    if g.is_empty() { return false; }
    let mut cur: Option<Vec<(Q, Q)>> = None;
    for &(u, w) in g {
        let nlo = (fl(sub(mul(c0, w), q(1, 9))) - 1).max(0); let nhi = ce(add(mul(c1, u), q(1, 9))) + 1;
        if nhi - nlo > 20000 { continue; }
        let mut bk: Vec<(Q, Q)> = Vec::new();
        for n in nlo..=nhi { let lo = q(9 * n - 1, 1); let lo = Q { n: lo.n * u.d, d: 9 * u.n }; let lo = q(lo.n, lo.d);
            let hi = q((9 * n + 1) * w.d, 9 * w.n);
            if lt(lo, hi) && lt(c0, hi) && lt(lo, c1) { if let Some(l) = bk.last_mut() { if lt(lo, l.1) { l.1 = qmax(l.1, hi); continue; } } bk.push((lo, hi)); } }
        let ns: Vec<(Q, Q)> = match &cur { None => bk, Some(c) => { let mut out = Vec::new(); let (mut i, mut j) = (0, 0);
            while i < c.len() && j < bk.len() { let lo = qmax(c[i].0, bk[j].0); let hi = qmin(c[i].1, bk[j].1);
                if lt(lo, hi) && lt(c0, hi) && lt(lo, c1) { out.push((lo, hi)); } if lt(c[i].1, bk[j].1) { i += 1; } else { j += 1; } } out } };
        if ns.is_empty() { return true; }
        cur = Some(ns);
    }
    false
}
fn mf_rule(g: &[(Q, Q)], a: usize, c0: Q, c1: Option<Q>) -> bool {
    if env::var("MF").map(|x| x != "1").unwrap_or(true) { return false; }
    let m = 7 - a; let n3 = env::var("N3").map(|x| x == "1").unwrap_or(false); let cm = match m { 2 => 2.0 / 9.0, 3 => 4.0 / 9.0 + 1e-9, 4 if n3 => 44.0 / 63.0, _ => return false };
    let c0f = f(c0); let e = 1e-9;
    let comps: Vec<(f64, f64)> = g.iter().map(|&(u, v)| (f(u), f(v))).filter(|&(x, y)| y - x > 1e-12).collect();
    if comps.is_empty() { return false; }
    // upper end: bounded base, or for an unbounded base the point V0 beyond which the longest component alone covers every v
    let c1f = match c1 { Some(c) => f(c), None => {
        let (la, lb) = comps.iter().cloned().fold((0.0, 0.0), |acc, x| if x.1 - x.0 > acc.1 - acc.0 { x } else { acc });
        // consecutive n intervals overlap iff n (b-a) >= a (10/9 + cm) - b (8/9 - cm)
        let nst = ((la * (10.0 / 9.0 + cm) - lb * (8.0 / 9.0 - cm)) / (lb - la)).ceil().max(0.0) + 1.0;
        let v0 = (cm / (lb - la)).max((nst + 1.0 / 9.0 + cm) / lb) * (1.0 + 1e-9) + 1e-9;
        if v0 > 1e7 { return false; }
        v0.max(c0f) } };
    let mut iv: Vec<(f64, f64)> = Vec::new();
    for &(x, y) in &comps {
        let nlo = ((x * c0f - 8.0 / 9.0 + cm).floor() as i64 - 1).max(0); let nhi = (y * c1f - 1.0 / 9.0 - cm).ceil() as i64 + 1;
        if nhi - nlo > 20000 { continue; }
        for n in nlo..=nhi { let nf = n as f64; let lo = ((nf + 1.0 / 9.0 + cm) / y).max(cm / (y - x)) + e; let hi = (nf + 8.0 / 9.0 - cm) / x - e;
            if lo < hi && hi > c0f && lo < c1f { iv.push((lo, hi)); } }
    }
    iv.sort_by(|p, q| p.0.partial_cmp(&q.0).unwrap());
    let mut reach = c0f; // need every v in [c0f, c1f] inside some closed interval
    for &(lo, hi) in &iv { if lo > reach { return false; } if hi > reach { reach = hi; } if reach >= c1f { return true; } }
    reach >= c1f
}

// FABLE_K6 prototype (f64, SAMPLED in v1: optimistic, counts only): exact pair rule M2 at a = 5.  For v1 = x the good fragments of v1
// inside the windows are I = [max(p,(n+1/9)/x), min(q,(n+8/9)/x)]; (x, v2) fails iff v2 >= x is bad on every fragment.
fn m2_point(g: &[(f64, f64)], x: f64) -> bool {
    let mut fr: Vec<(f64, f64)> = Vec::new();
    for &(p, q) in g { let n0 = ((p * x - 8.0 / 9.0).floor() as i64).max(0); let n1 = (q * x - 1.0 / 9.0).ceil() as i64;
        for n in n0..=n1 { let u = p.max((n as f64 + 1.0 / 9.0) / x); let w = q.min((n as f64 + 8.0 / 9.0) / x); if u <= w { if w - u >= 2.0 / (9.0 * x) { return true; } fr.push((u, w)); } } }
    if fr.is_empty() { return false; }
    fr.sort_by(|a, b| (b.1 - b.0).partial_cmp(&(a.1 - a.0)).unwrap());
    let (u0, w0) = fr[0]; if w0 - u0 < 1e-9 { return false; }
    let kk = ((u0 + w0) / (9.0 * (w0 - u0))).floor() as i64 + 1; if kk > 200000 { return false; }
    let e = 1e-11;
    let mut cur: Vec<(f64, f64)> = Vec::new();
    for k in 0..=kk { let lo = (k as f64 - 1.0 / 9.0) / u0 - e; let hi = (k as f64 + 1.0 / 9.0) / w0 + e; if lo < hi && hi > x { cur.push((lo.max(x - e), hi)); } }
    let vmax = (kk as f64 + 1.0 / 9.0) / w0 + 1.0;
    for &(u, w) in &fr[1..] { if cur.is_empty() { return true; }
        let mut out = Vec::new();
        for &(a, b) in &cur { let k0 = ((a * w - 1.0 / 9.0).floor() as i64 - 1).max(0); let k1 = (b * u + 1.0 / 9.0).ceil() as i64 + 1;
            for k in k0..=k1 { let lo = ((k as f64 - 1.0 / 9.0) / u - e).max(a); let hi = ((k as f64 + 1.0 / 9.0) / w + e).min(b); if lo < hi { out.push((lo, hi)); if out.len() > 400000 { return false; } } } }
        cur = out; }
    let _ = vmax; cur.is_empty()
}
fn m2_rule(g: &[(Q, Q)], c0: Q, c1: Q) -> bool {
    let ns: usize = env::var("M2S").ok().and_then(|x| x.parse().ok()).unwrap_or(0); if ns == 0 { return false; }
    let gf: Vec<(f64, f64)> = g.iter().map(|&(u, v)| (f(u), f(v))).collect(); if gf.is_empty() { return false; }
    let (a, b) = (f(c0), f(c1));
    for i in 0..=ns { let x = a + (b - a) * i as f64 / ns as f64; if !m2_point(&gf, x) { return false; } }
    true
}

// FABLE_K6 Lemma V (virtual windows), f64 generator side.  Piece [al,be] of v1, window (p,q) in Gamma, lap n with p*be <= n+8/9 and
// n+1/9 <= q*al: for every x in the piece the fragment [max(p,(n+1/9)/x), min(q,(n+8/9)/x)] is non-empty, and a v2 bad on all of it lies in
// Bad+(U,W) = union_m ((m-1/9)/U, (m+1/9)/W), U = max(p,(n+1/9)/al), W = min(q,(n+8/9)/be) (U > W allowed).  Leaf iff no y >= al in all Bad+.
fn merge(mut v: Vec<(f64, f64)>) -> Vec<(f64, f64)> { v.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap()); let mut o: Vec<(f64, f64)> = Vec::new(); for (a, b) in v { if let Some(l) = o.last_mut() { if a <= l.1 { if b > l.1 { l.1 = b; } continue; } } o.push((a, b)); } o }
fn m2v(g: &[(f64, f64)], al: f64, be: f64) -> bool {
    let mut fr: Vec<(f64, f64)> = Vec::new(); let e = 1e-11;
    for &(p, q) in g { let n0 = ((p * be - 8.0 / 9.0).ceil() as i64).max(0); let n1 = (q * al - 1.0 / 9.0).floor() as i64;
        for n in n0..=n1 { let nf = n as f64; if p * be > nf + 8.0 / 9.0 - e || nf + 1.0 / 9.0 > q * al - e { continue; }
            let u = p.max((nf + 1.0 / 9.0) / al) + e; let w = q.min((nf + 8.0 / 9.0) / be) - e; fr.push((u, w)); } }
    if fr.is_empty() { return false; }
    fr.sort_by(|a, b| (b.1 - b.0).partial_cmp(&(a.1 - a.0)).unwrap());
    let (u0, w0) = fr[0]; if w0 - u0 < 1e-7 { return false; }
    let kk = ((u0 + w0) / (9.0 * (w0 - u0))).floor() as i64 + 1; if kk > 100000 { return false; }
    let mut cur: Vec<(f64, f64)> = Vec::new();
    for k in 0..=kk { let lo = (k as f64 - 1.0 / 9.0) / u0; let hi = (k as f64 + 1.0 / 9.0) / w0; if lo < hi && hi > al { cur.push((lo.max(al - e), hi)); } }
    cur = merge(cur);
    for &(u, w) in &fr[1..] { if cur.is_empty() { return true; }
        if u - w > 0.5 / cur[0].0.max(al) { continue; }
        let mut out = Vec::new();
        for &(a, b) in &cur { let k0 = ((a * u.min(w) - 1.0 / 9.0).floor() as i64 - 1).max(0); let k1 = (b * u.max(w) + 1.0 / 9.0).ceil() as i64 + 1;
            for k in k0..=k1 { let lo = ((k as f64 - 1.0 / 9.0) / u).max(a); let hi = ((k as f64 + 1.0 / 9.0) / w).min(b); if lo < hi { out.push((lo, hi)); if out.len() > 400000 { return false; } } } }
        cur = merge(out); if cur.len() > 200000 { return false; } }
    cur.is_empty()
}

// K6_FABLE_IMPL: EXACT version of the Lemma V leaf test (rational Q, no f64); the checker hk6vchk re-decides every emitted V leaf independently.
// pairs (U,W) over windows [p,q] of g and laps n >= 0 with p*be <= n+8/9, n+1/9 <= q*al; accept iff some pair has U < W and no y >= al lies in
// Bad+(U,W) = union_m ((9m-1)/(9U), (9m+1)/(9W)) for every pair.
fn bad_plus(u: Q, w: Q, lo: Q, hi: Q) -> Option<Vec<(Q, Q)>> {
    let n0 = (fl(sub(mul(lo, w), q(1, 9))) - 1).max(0); let n1 = ce(add(mul(hi, u), q(1, 9))) + 1;
    let mut out: Vec<(Q, Q)> = Vec::new();
    if n1 - n0 > 20000 { return None; }
    for n in n0..=n1 { let l = q((9 * n - 1) * u.d, 9 * u.n); let r = q((9 * n + 1) * w.d, 9 * w.n);
        if lt(l, r) && lt(lo, r) && lt(l, hi) { if let Some(x) = out.last_mut() { if lt(l, x.1) { x.1 = qmax(x.1, r); continue; } } out.push((l, r)); } }
    Some(out)
}
fn v_exact(g: &[(Q, Q)], al: Q, be: Q) -> bool {
    if g.is_empty() || !lt(q(0, 1), al) || lt(be, al) { return false; }
    let mut pairs: Vec<(Q, Q)> = Vec::new();
    for &(p, qq) in g {
        let nlo = ce(sub(mul(p, be), q(8, 9))).max(0); let nhi = fl(sub(mul(qq, al), q(1, 9)));
        if nhi < nlo { continue; } if nhi - nlo > 3000 { return false; }
        for n in nlo..=nhi { let u = qmax(p, q((9 * n + 1) * al.d, 9 * al.n)); let w = qmin(qq, q((9 * n + 8) * be.d, 9 * be.n)); pairs.push((u, w)); }
    }
    if pairs.is_empty() { return false; }
    pairs.sort_by(|a, b| { let c = (a.0.n * b.0.d).cmp(&(b.0.n * a.0.d)); if c != std::cmp::Ordering::Equal { c } else { (a.1.n * b.1.d).cmp(&(b.1.n * a.1.d)) } });
    pairs.dedup();
    let mut hi: Option<Q> = None; let mut bi = 0usize;
    for (i, &(u, w)) in pairs.iter().enumerate() { if !lt(u, w) { continue; }
        let d = sub(w, u); let mm = fl(mul(add(u, w), q(d.d, 9 * d.n))) + 1; let b = q((9 * mm + 1) * w.d, 9 * w.n);
        if hi.map_or(true, |h| lt(b, h)) { hi = Some(b); bi = i; } }
    let hi = match hi { Some(h) => qmax(h, al), None => return false };
    pairs.swap(0, bi);
    let mut cur: Option<Vec<(Q, Q)>> = None;
    for &(u, w) in &pairs { let bk = match bad_plus(u, w, al, hi) { Some(b) => b, None => continue };
        let ns = match &cur { None => bk, Some(c) => { let mut out = Vec::new(); let (mut i, mut j) = (0, 0);
            while i < c.len() && j < bk.len() { let l = qmax(c[i].0, bk[j].0); let r = qmin(c[i].1, bk[j].1);
                if lt(l, r) && lt(al, r) && lt(l, hi) { out.push((l, r)); } if lt(c[i].1, bk[j].1) { i += 1; } else { j += 1; } } out } };
        if ns.is_empty() { return true; } cur = Some(ns); }
    false
}
fn free_rule(g: &[(Q, Q)], a: usize, c0: Q) -> Option<(Q, Q)> {
    let m = 7 - a;
    if env::var("FRULE").map(|x| x == "lam").unwrap_or(false) { for &(u, v) in g { let l = sub(v, u); if lam_ok(m, c0, u, l) { return Some((u, v)); } } }
    let newr = env::var("FRULE").map(|x| x == "new" || x == "lam").unwrap_or(false);
    for &(u, v) in g { let l = sub(v, u); let ok = if newr { match m { 1 => le(q(2 * c0.d, 9 * c0.n), l), 2 => lt(q(4 * c0.d, 9 * c0.n), l), 3 => le(q(44 * c0.d, 63 * c0.n), l), 4 => le(q(102 * c0.d, 63 * c0.n), l), _ => false } } else { match m { 1 => le(q(2 * c0.d, 9 * c0.n), l), 2 => lt(q(4 * c0.d, 9 * c0.n), l), 3 => lt(q(10 * c0.d, 9 * c0.n), l), 4 => lt(q(56 * c0.d, 9 * c0.n), l), _ => false } }; if ok { return Some((u, v)); } }
    None
}
#[derive(Clone, Copy)]
enum Base { B(Q, Q), Unb(Q), Non }
struct St { th_g: f64, probe: bool, rng: u64, th_b: f64, eps: Q, buf: Vec<u8>, cfg: Cfg, cnt: [u64; 12], lvl: [u64; 8], th_c: f64, minw: f64, cmax: f64, nodes: u64, work: u64, limit: u64, xs: Vec<String>, lw: [f64; 8], kw: [f64; 12] }
// counters: 0 S, 1 U, 2 G, 3 E, 4 C, 5 R, 6 P, 7 Q, 8 X, 9 F, 10 B
fn emit(st: &mut St, s: &str, k: usize) { if st.work % 1000000 == 0 { eprintln!("  progress work={} X={} lvl={:?}", st.work, st.cnt[8], &st.lvl[2..8]); } st.buf.extend_from_slice(s.as_bytes()); st.buf.push(b'\n'); if st.buf.len() > (1 << 22) { use std::io::Write as _; let mut o = std::io::stdout().lock(); o.write_all(&st.buf).unwrap(); st.buf.clear(); } st.cnt[k] += 1; st.nodes += 1; st.work += 1; }
type Bx = Vec<(Q, Q, usize)>;
fn boxes(bx: &Bx) -> Vec<(Q, Q)> { bx.iter().map(|b| (b.0, b.1)).collect() }
fn level(bx: &Bx) -> usize { bx.iter().map(|b| b.2).sum() }
fn xleaf(st: &mut St, bx: &Bx, b: Base) -> bool {
    let bs = match b { Base::B(c0, c1) => format!("[{},{}]", show(c0), show(c1)), Base::Unb(c0) => format!("[{},inf)", show(c0)), Base::Non => "none".to_string() };
    if st.xs.len() < 100000 { st.xs.push(format!("a={} {} base {}", level(bx), bx.iter().map(|&(l, h, r)| format!("[{},{}]x{}", show(l), show(h), r)).collect::<Vec<_>>().join(" "), bs)); }
    emit(st, "X", 8); false
}
fn point_ok(st: &St, cb: &[(Q, Q)], a: usize, c0: Q, c1: Q) -> bool {
    let e = st.eps; let pts: Vec<(Q, Q)> = cb.iter().map(|&(l, h)| { let m = mid(l, h); (qmax(l, sub(m, e)), qmin(h, add(m, e))) }).collect();
    let c = mid(c0, c1); let (ca, cz) = (qmax(c0, sub(c, e)), qmin(c1, add(c, e)));
    let g = gamma(&pts); if g.is_empty() { return false; }
    if free_rule(&g, a, ca).is_some() { return true; }
    if a == 2 { return feasible(&st.cfg, &lapset(&g, ca, cz)).is_some(); }
    for &(u, v) in &g { let lo = ce(sub(mul(cz, u), q(1, 9))).max(0); let hi = fl(sub(mul(ca, v), q(8, 9))); if lo <= hi { return true; } }
    false
}
enum Dec { Leaf(String, usize, bool), Kids(String, usize, Vec<(Bx, Base)>) }
fn lf(s: String, k: usize) -> Dec { Dec::Leaf(s, k, true) }
fn xdec(st: &mut St, bx: &Bx, b: Base) -> Dec {
    let bs = match b { Base::B(c0, c1) => format!("[{},{}]", show(c0), show(c1)), Base::Unb(c0) => format!("[{},inf)", show(c0)), Base::Non => "none".to_string() };
    if !st.probe && st.xs.len() < 100000 { st.xs.push(format!("a={} {} base {}", level(bx), bx.iter().map(|&(l, h, r)| format!("[{},{}]x{}", show(l), show(h), r)).collect::<Vec<_>>().join(" "), bs)); }
    Dec::Leaf("X".to_string(), 8, false)
}
// WOW_E: shared split (needs a checker extension; generator/probe only).  A box of multiplicity r >= 2 is split at its midpoint m
// into r+1 children s = 0..r: s of its speeds in [lo,m], r-s in [m,hi] (s = number of those speeds <= m; exact partition).
fn wsplit(bx: &Bx, b: Base, i: usize) -> Dec {
    let (lo, hi, r) = bx[i]; let m = mid(lo, hi); let mut kids = Vec::new();
    for s in 0..=r { let mut nb: Bx = Vec::new(); for (j, &x) in bx.iter().enumerate() { if j != i { nb.push(x); } else { if s > 0 { nb.push((lo, m, s)); } if r - s > 0 { nb.push((m, hi, r - s)); } } } kids.push((nb, b)); }
    Dec::Kids(format!("W {}", i + 1), 0, kids)
}
fn sbox(bx: &Bx, b: Base, i: usize) -> Dec {
    if bx[i].2 > 1 { return wsplit(bx, b, i); }
    let m = mid(bx[i].0, bx[i].1); let (mut lo, mut hi) = (bx.clone(), bx.clone()); lo[i].1 = m; hi[i].0 = m;
    Dec::Kids(format!("S {}", i + 1), 0, vec![(lo, b), (hi, b)])
}
fn sc(bx: &Bx, c0r: Q, c1: Q) -> Dec { let m = mid(c0r, c1); Dec::Kids("S 0".to_string(), 0, vec![(bx.clone(), Base::B(c0r, m)), (bx.clone(), Base::B(m, c1))]) }
fn decide(st: &mut St, bx: &Bx, b: Base) -> Dec {
    let a = level(bx); let nb = bx.len();
    st.lvl[a] += 1;
    let cb = clip(&boxes(bx));
    for i in 0..nb { if lt(cb[i].1, cb[i].0) { return lf("E".into(), 3); } }
    let lo_a = cb[nb - 1].0;
    if let Base::B(_, c1) = b { if lt(c1, lo_a) { return lf("E".into(), 3); } }
    if st.work > st.limit { return xdec(st, bx, b); }
    let g = gamma(&cb);
    // only multiplicity-1 boxes may be bisected (a shared box of multiplicity r > 1 is never split: unsound)
    let shs = env::var("SHSPLIT").map(|x| x == "1").unwrap_or(false);
    let wid: Vec<f64> = cb.iter().zip(bx.iter()).map(|(&(l, h), x)| if x.2 == 1 || shs { f(h) - f(l) } else { -1.0 }).collect();
    let (wi, wmax) = wid.iter().enumerate().fold((0, -1.0), |acc, (i, &w)| if w > acc.1 { (i, w) } else { acc });
    match b {
        Base::Non => {
            if let Some(&(u, _)) = g.first() { let r = bx[nb - 1].2; bump(if r >= 2 { 1 } else { 0 }); return lf(format!("B {} {}", u.n, u.d), 10); }
            bump(2);
            if wmax < st.minw { return xdec(st, bx, b); }
            sbox(bx, b, wi)
        }
        Base::Unb(c0r) => {
            let c0 = qmax(c0r, lo_a);
            if let Some((u, v)) = free_rule(&g, a, c0) { return lf(format!("F {} {} {} {}", u.n, u.d, v.n, v.d), 9); }
            if a == 6 && m1_rule(&g, c0, None) { return lf(wins("M", &g), 11); }
            if a == 2 {
                for (di, d) in st.cfg.dsets.iter().enumerate() { if !st.cfg.zero[di] { continue; } if let Some(t) = ray_d(&g, d, c0) { return lf(format!("Q {} {} {}", di, t.n, t.d), 7); } }
            } else {
                let len = q(17 * c0.d, 9 * c0.n);
                for &(u, v) in &g { if le(add(u, len), v) { return lf(format!("R {} {}", u.n, u.d), 5); } }
            }
            if g.is_empty() && wmax < st.minw { return xdec(st, bx, b); }
            if f(c0) < st.cmax && !g.is_empty() { let c2 = mul(c0, q(2, 1)); return Dec::Kids("U".into(), 1, vec![(bx.clone(), Base::B(c0r, c2)), (bx.clone(), Base::Unb(c2))]); }
            if wmax < st.minw { return xdec(st, bx, b); }
            sbox(bx, b, wi)
        }
        Base::B(c0r, c1) => {
            let c0 = qmax(c0r, lo_a);
            if let Some((u, v)) = free_rule(&g, a, c0) { return lf(format!("F {} {} {} {}", u.n, u.d, v.n, v.d), 9); }
            if a == 6 && m1_rule(&g, c0, Some(c1)) { return lf(wins("M", &g), 11); }
            if a == 6 && env::var("M1X").map(|x| x == "1").unwrap_or(false) && m1x(&g, c0, c1) { bump(14); return lf(wins("M", &g), 11); }
            if a == 6 && !g.is_empty() { if let Ok(ym) = env::var("YFIRST") { let ym: f64 = ym.parse().unwrap(); if wmax > ym { bump(15); return sbox(bx, b, wi); } } }
            if (a == 3 || a == 4 || a == 5) && mf_rule(&g, a, c0, Some(c1)) { return lf(wins("N", &g), 11); }
            if a == 5 { if let Some(mw) = env::var("M2V").ok().and_then(|x| x.parse::<f64>().ok()) {
                let gf: Vec<(f64, f64)> = g.iter().map(|&(u, v)| (f(u), f(v))).collect();
                let pre = env::var("VPRE").map(|x| x == "1").unwrap_or(false);
                if !gf.is_empty() { let fv = m2v(&gf, f(c0), f(c1));
                    if !pre || fv { let ev = v_exact(&g, c0, c1); if fv && !ev { bump(0 + 3); } if !fv && ev { bump(4); } if ev { bump(10); return lf(wins("V", &g), 11); } }
                    let wc = f(c1) - f(c0); if wc > mw && m2_rule(&g, c0, c1) { bump(11); return sc(bx, c0r, c1); } } } }
            if a == 5 && env::var("M2V").is_err() && m2_rule(&g, c0, c1) { bump(10); return lf(wins("M2", &g), 11); }
            if (a == 4 || a == 5) && !g.is_empty() { if let Ok(ym) = env::var("YFIRST5") { let ym: f64 = ym.parse().unwrap(); if wmax > ym { bump(15); return sbox(bx, b, wi); } } }
            if a == 2 {
                if let Some((di, ms)) = feasible(&st.cfg, &lapset(&g, c0, c1)) { return lf(format!("P {} {}", di, ms.iter().map(|m| m.to_string()).collect::<Vec<_>>().join(" ")), 6); }
            } else {
                for &(u, v) in &g { let lo = ce(sub(mul(c1, u), q(1, 9))).max(0); let hi = fl(sub(mul(c0, v), q(8, 9))); if lo <= hi { return lf(format!("C {}", lo), 4); } }
            }
            let wc = f(c1) - f(c0);
            if g.is_empty() && wmax.max(wc) < st.minw { return xdec(st, bx, b); }
            if wc > st.th_c * f(c0) && wc >= wmax { return sc(bx, c0r, c1); }
            if wmax > st.th_b { return sbox(bx, b, wi); }
            if a >= 2 && !point_ok(st, &cb, a, c0, c1) {
                let thg = match a { 5 => env::var("THG5").ok().and_then(|x| x.parse().ok()).unwrap_or(st.th_g), 4 => env::var("THG4").ok().and_then(|x| x.parse().ok()).unwrap_or(st.th_g), 3 => env::var("THG3").ok().and_then(|x| x.parse().ok()).unwrap_or(st.th_g), _ => st.th_g };
                if wc > thg { return sc(bx, c0r, c1); }
                let tn: usize = env::var("TN").ok().and_then(|x| x.parse().ok()).unwrap_or(0);
                let tmin: usize = env::var("TNMIN").ok().and_then(|x| x.parse().ok()).unwrap_or(3);
                if tn > 0 && a < 6 && a >= tmin { let mut nbx = bx.clone(); nbx.push((c0r, c1, 1)); bump(3 + a);
                    if tn == 1 { return Dec::Kids("T".into(), 2, vec![(nbx, Base::Unb(c0r))]); }
                    return Dec::Kids("T2".into(), 2, vec![(nbx.clone(), Base::B(c0r, c1)), (nbx, Base::Unb(c1))]); }
                let m = 7 - a; let mut kids = Vec::new();
                for r in 1..=m { let mut nbx = bx.clone(); nbx.push((c0r, c1, r)); kids.push((nbx, if a + r == 7 { Base::Non } else { Base::Unb(c1) })); }
                bump(3 + a);
                if a == 6 { let mut b7 = boxes(bx); b7.push((c0r, c1)); let g7 = gamma(&clip(&b7)); if !g7.is_empty() { bump(12); if g7.iter().all(|&(u, v)| f(v) - f(u) < 1e-12) { bump(13); } } }
                return Dec::Kids("G".into(), 2, kids);
            }
            if wmax.max(wc) < st.minw { return xdec(st, bx, b); }
            if wc >= wmax { return sc(bx, c0r, c1); }
            sbox(bx, b, wi)
        }
    }
}
fn node(st: &mut St, bx: Bx, b: Base) -> bool {
    match decide(st, &bx, b) {
        Dec::Leaf(s, k, ok) => { emit(st, &s, k); ok }
        Dec::Kids(s, k, kids) => {
            emit(st, &s, k); let n = kids.len(); let mut all = true;
            for (idx, (cbx, cb)) in kids.into_iter().enumerate() {
                let ok = node(st, cbx, cb); all &= ok;
                if !ok && st.work > st.limit { for _ in idx + 1..n { emit(st, "X", 8); } return false; }
            }
            all
        }
    }
}
// Knuth random-probe estimate of the subtree size: one random root-to-leaf path; returns (estimated nodes, estimated X leaves)
fn probe(st: &mut St, bx: Bx, b: Base) -> (f64, f64) {
    let (mut w, mut tot, mut cur) = (1.0f64, 0.0f64, (bx, b));
    let trace: f64 = env::var("TRACE").map(|x| x.parse().unwrap()).unwrap_or(f64::INFINITY);
    let mut path: Vec<String> = Vec::new();
    loop {
        tot += w; let lv = level(&cur.0); st.lw[lv] += w;
        match decide(st, &cur.0, cur.1) {
            Dec::Leaf(s, k, _) => { st.kw[k] += w;
                if tot >= trace {
                    let bs = match cur.1 { Base::B(c0, c1) => format!("[{:.6},{:.6}]", f(c0), f(c1)), Base::Unb(c0) => format!("[{:.6},inf)", f(c0)), Base::Non => "none".to_string() };
                    let cb = clip(&boxes(&cur.0));
                    println!("TRACE est={:.3e} leaf={} a={} boxes={} base={} path={}", tot, s, level(&cur.0),
                        cb.iter().zip(cur.0.iter()).map(|(&(l, h), x)| format!("[{:.6},{:.6}]x{}", f(l), f(h), x.2)).collect::<Vec<_>>().join(" "), bs, path.join(","));
                }
                return (tot, if k == 8 { w } else { 0.0 });
            }
            Dec::Kids(s, _, kids) => { let n = kids.len(); st.rng ^= st.rng << 13; st.rng ^= st.rng >> 7; st.rng ^= st.rng << 17; let i = (st.rng % n as u64) as usize; w *= n as f64;
                let tag = s.replace(' ', ""); path.push(if tag == "G" { format!("G{}", i + 1) } else { tag });
                cur = kids.into_iter().nth(i).unwrap(); }
        }
    }
}
fn main() {
    let a: Vec<String> = env::args().collect();
    let ev = |k: &str, d: &str| env::var(k).unwrap_or(d.to_string());
    let mut dsets: Vec<Vec<i64>> = Vec::new(); let mut cls: Vec<HashSet<Vec<i64>>> = Vec::new(); let mut zero: Vec<bool> = Vec::new();
    for line in std::fs::read_to_string(&a[1]).unwrap().lines() {
        let line = line.split_whitespace().next().unwrap_or(""); if line.is_empty() || line.starts_with('#') { continue; }
        let es: Vec<(i64, i64)> = line.split(',').map(|e| { let mut t = e.split(':'); (t.next().unwrap().parse().unwrap(), t.next().unwrap().parse().unwrap()) }).collect();
        let d: Vec<i64> = es.iter().map(|e| e.0).collect(); let kap: Vec<i64> = es.iter().map(|e| e.1).collect();
        let di = match dsets.iter().position(|x| *x == d) { Some(i) => i, None => { dsets.push(d.clone()); cls.push(HashSet::new()); zero.push(false); dsets.len() - 1 } };
        cls[di].insert(canon(&d, &kap)); let r: Vec<i64> = kap.iter().map(|k| -k - 1).collect(); cls[di].insert(canon(&d, &r));
        if kap.iter().all(|&k| k == 0) { zero[di] = true; }
    }
    let cfg = Cfg { dsets, cls, zero, k0: ev("K0", "2").parse().unwrap() };
    let (z1lo, z1hi, z2lo, z2hi, c0) = (pq(&ev("Z1LO", "1")), pq(&ev("Z1HI", "8")), pq(&ev("Z2LO", "8")), pq(&ev("Z2HI", "16")), pq(&ev("C0", "8")));
    let mut st = St { th_g: ev("THG", "1").parse().unwrap(), probe: false, rng: 0x9E3779B97F4A7C15 ^ ev("SEED", "1").parse::<u64>().unwrap().wrapping_mul(0x2545F4914F6CDD1D), th_b: ev("THB", "1").parse().unwrap(), eps: pq(&ev("EPS", "1/2")), buf: Vec::new(), cfg, cnt: [0; 12], lvl: [0; 8], th_c: ev("THC", "0.0625").parse().unwrap(),
        minw: ev("MINW", "0.002").parse().unwrap(), cmax: ev("CMAX", "4096").parse().unwrap(), nodes: 0, work: 0, limit: ev("MAXWORK", "100000000").parse().unwrap(), xs: Vec::new(), lw: [0.0; 8], kw: [0.0; 12] };
    let mut w = BufWriter::with_capacity(1 << 20, std::io::stdout());
    let r3 = ev("ROOT3", "");
    if r3.is_empty() { writeln!(w, "H {} {} {} {} {}", show(z1lo), show(z1hi), show(z2lo), show(z2hi), show(c0)).unwrap(); }
    else { writeln!(w, "H {} {} {} {} {} {}", show(z1lo), show(z1hi), show(z2lo), show(z2hi), show(c0), r3).unwrap(); }
    w.flush().unwrap();
    let t0 = std::time::Instant::now();
    let np: usize = ev("PROBES", "0").parse().unwrap();
    if np > 0 {
        st.probe = true; let root: Bx = if r3.is_empty() { vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1)] } else { vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1), (c0, pq(&r3), 1)] };
        let (mut s1, mut s2, mut sx, mut mx) = (0.0f64, 0.0f64, 0.0f64, 0.0f64);
        let mut all: Vec<f64> = Vec::with_capacity(np);
        for _ in 0..np { let (e, x) = probe(&mut st, root.clone(), Base::Unb(c0)); all.push(e); s1 += e; s2 += e * e; sx += x; if e > mx { mx = e; } }
        all.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let qn = |p: f64| all[((all.len() as f64 - 1.0) * p) as usize];
        let top: f64 = all.iter().rev().take((np / 1000).max(1)).sum::<f64>() / s1;
        let tl: f64 = st.lw.iter().sum(); let tk: f64 = st.kw.iter().sum();
        println!("LEVELS share a=2..7: {}  LEAVES share E={:.3} C={:.3} R={:.3} P={:.3} Q={:.3} F={:.3} B={:.3} M={:.3}", (2..8).map(|i| format!("{:.3}", st.lw[i] / tl)).collect::<Vec<_>>().join(" "), st.kw[3] / tk, st.kw[4] / tk, st.kw[5] / tk, st.kw[6] / tk, st.kw[7] / tk, st.kw[9] / tk, st.kw[10] / tk, st.kw[11] / tk);
        println!("QUANT p50={:.3e} p90={:.3e} p99={:.3e} p999={:.3e} max={:.3e} share_of_top0.1pct={:.3}", qn(0.5), qn(0.9), qn(0.99), qn(0.999), mx, top);
        let mean = s1 / np as f64; let sd = ((s2 / np as f64 - mean * mean).max(0.0) / np as f64).sqrt();
        println!("PROBE frule={} root z1=[{},{}] z2=[{},{}] c0={} root3={} THC={} EPS={} probes={} est_nodes={:.4e} stderr={:.2e} max_single={:.3e} est_X_leaves={:.3e} secs={:.1}", env::var("FRULE").unwrap_or("old".into()), show(z1lo), show(z1hi), show(z2lo), show(z2hi), show(c0), r3, st.th_c, show(st.eps), np, mean, sd, mx, sx / np as f64, t0.elapsed().as_secs_f64());
        return;
    }
    if r3.is_empty() { node(&mut st, vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1)], Base::Unb(c0)); }
    else { node(&mut st, vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1), (c0, pq(&r3), 1)], Base::Unb(c0)); }
    w.write_all(&st.buf).unwrap(); w.flush().unwrap();
    let c = st.cnt;
    eprintln!("HK6G root z1=[{},{}] z2=[{},{}] c0={} root3={} THC={} THB={} MINW={} CMAX={} EPS={}", show(z1lo), show(z1hi), show(z2lo), show(z2hi), show(c0), r3, st.th_c, st.th_b, st.minw, st.cmax, show(st.eps));
    eprintln!("  tokens={} S={} U={} G={} E={} C={} R={} P={} Q={} X={} F={} B={} leaves={} secs={:.1}", st.nodes, c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[3] + c[4] + c[5] + c[6] + c[7] + c[8] + c[9] + c[10], t0.elapsed().as_secs_f64());
    eprintln!("  nodes visited per level a=2..7: {:?}", &st.lvl[2..8]);
    eprintln!("  STATS B_last_mult1={} B_last_mult>=2={} Bfail_split={} G_by_level a=3..6: {} {} {} {} G6_child_B_ok={} of_which_degenerate={} M1X_extra={} yfirst_splits={} M2/V={} Vsplit={}", STATS[0].load(std::sync::atomic::Ordering::Relaxed), STATS[1].load(std::sync::atomic::Ordering::Relaxed), STATS[2].load(std::sync::atomic::Ordering::Relaxed), STATS[6].load(std::sync::atomic::Ordering::Relaxed), STATS[7].load(std::sync::atomic::Ordering::Relaxed), STATS[8].load(std::sync::atomic::Ordering::Relaxed), STATS[9].load(std::sync::atomic::Ordering::Relaxed), STATS[12].load(std::sync::atomic::Ordering::Relaxed), STATS[13].load(std::sync::atomic::Ordering::Relaxed), STATS[14].load(std::sync::atomic::Ordering::Relaxed), STATS[15].load(std::sync::atomic::Ordering::Relaxed), STATS[10].load(std::sync::atomic::Ordering::Relaxed), STATS[11].load(std::sync::atomic::Ordering::Relaxed));
    eprintln!("  VSTATS f64true_exactfalse={} f64false_exacttrue={}", STATS[3].load(std::sync::atomic::Ordering::Relaxed), STATS[4].load(std::sync::atomic::Ordering::Relaxed));
    let xf = ev("XOUT", ""); if !xf.is_empty() { std::fs::write(&xf, st.xs.join("\n") + "\n").unwrap(); }
}
