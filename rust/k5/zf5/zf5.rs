// SHRINK_FABLE / zf.rs : zone engine with FREE-TOP cells (exact decisions, binary-split certificate stream).
//
// Speeds z_0 = 1 (base), z_1..z_d. Zone = multiplicative difference-bound matrix M: z_i/z_j <= M[i][j] (strict if flagged),
// entries positive rationals (u128/u128 reduced) or +inf.  (DBM primitives after N_INDEP_FABLE/zx.rs.)
//
// Cell kinds (level 1/D, rounds r < ROUNDS).  Slow set S = {0..s}, s = d - f, free set = the f top indices s+1..d.
//   lap pattern (r = m_0, m_1..m_s):  time window of z:  [ max_j (D m_j + 1)/(D z_j) , min_i (D m_i + D - 1)/(D z_i) ],  length L(z).
//   free rule (f, g), r = f - g in 1..4 (2r < D):  nested runners a_1 < .. < a_g = the g slowest free indices, measure set = the r fastest.
//     weights (times D, times Kf):  Kf = 1 if r = 1 else D - 2r;
//        W[a_t] = 2 * 2^(t-1) * Kf ;  W[k] = 2^g * 2 (r = 1) ;  W[k] = 2^g * 2 (D-2) (r >= 2)
//     z is covered if  L(z) >= sum_k (W_k / (D Kf)) / z_k   and for t = 1..g:  (D-2) Kf 2^t / z_{a_t} >= sum_{k > a_t} W_k / z_k
//     (strict inequalities when r >= 2).  f = 0 is the plain lap cell.  Proof: REPORT.md sec. 1.
// Zone leaf test (EXACT, sufficient):  for all i, j in S (i = j included, M[i][i] = 1):
//        (D m_j + 1) Kf M[i][j] + sum_k W_k M[i][k]  <=  (D m_i + D - 1) Kf          (strict if r >= 2)
//   and for t = 1..g:   sum_{k > a_t} W_k M[a_t][k] <= (D-2) Kf 2^t                   (strict if r >= 2)
//   with sum_k W_k M[i][k] replaced by the upper bound sum_k W_k ceil(2^40 M[i][k]) / 2^40.
// Certificate (text, depth-first pre-order):
//   "S i j p q"  : split the current zone into  {z_i/z_j <= p/q}  (first subtree)  and  {z_i/z_j > p/q}  (second subtree);
//                  an empty child has no lines.
//   "L f g r m_1 .. m_s" : leaf, the zone passes the leaf test for this cell.
// Search heuristics (f64, never decide anything): sample point of the zone, good components of the slow sub-systems, choice of cell,
// tightened facets tau (dyadic, rounded down), caps rho on z_s/z_k.
//
// usage: zf REGIONFILE [CERTFILE]     env: FMAX (4) GMAX (3) LMAX (2.0) UNB (2.0) MAXN TB (10 bits) SELF (tie rule) NOFREE
use std::cmp::Ordering;
use std::env;
use std::io::Write;

fn gcd(mut a: u128, mut b: u128) -> u128 { while b != 0 { let t = a % b; a = b; b = t; } a }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Q { n: u128, d: u128 } // d == 0 means +infinity
const QINF: Q = Q { n: 1, d: 0 };
fn q(n: u128, d: u128) -> Q { let g = gcd(n, d); Q { n: n / g, d: d / g } }
fn qmul(a: Q, b: Q) -> Q {
    if a.d == 0 || b.d == 0 { return QINF; }
    let g1 = gcd(a.n, b.d); let g2 = gcd(b.n, a.d);
    Q { n: (a.n / g1).checked_mul(b.n / g2).expect("u128 overflow in numerator"), d: (a.d / g2).checked_mul(b.d / g1).expect("u128 overflow in denominator") }
}
const M64: u128 = (1u128 << 64) - 1;
fn mul256(a: u128, b: u128) -> (u128, u128) {
    let (a1, a0) = (a >> 64, a & M64); let (b1, b0) = (b >> 64, b & M64);
    let p00 = a0 * b0; let p01 = a0 * b1; let p10 = a1 * b0; let p11 = a1 * b1;
    let mid = (p00 >> 64) + (p01 & M64) + (p10 & M64);
    (p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64), (p00 & M64) | ((mid & M64) << 64))
}
fn qcmp(a: Q, b: Q) -> Ordering {
    match (a.d == 0, b.d == 0) { (true, true) => Ordering::Equal, (true, false) => Ordering::Greater, (false, true) => Ordering::Less,
        _ => mul256(a.n, b.d).cmp(&mul256(b.n, a.d)) }
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct B { q: Q, s: bool }
fn tighter(a: B, b: B) -> bool { match qcmp(a.q, b.q) { Ordering::Less => true, Ordering::Equal => a.s && !b.s, _ => false } }
fn implies(a: B, b: B) -> bool { match qcmp(a.q, b.q) { Ordering::Less => true, Ordering::Equal => !b.s || a.s, _ => false } }
fn badd(a: B, b: B) -> B { B { q: qmul(a.q, b.q), s: a.s || b.s } }
type Z = Vec<B>;
fn empty_diag(m: &Z, n: usize) -> bool { for a in 0..n { let e = m[a * n + a]; if e.q.d != 0 && (e.q.n < e.q.d || (e.q.n == e.q.d && e.s)) { return true; } } false }
fn close_full(m: &mut Z, n: usize) -> bool {
    for k in 0..n { for i in 0..n { if m[i * n + k].q.d == 0 { continue; } for j in 0..n { let c = badd(m[i * n + k], m[k * n + j]); if tighter(c, m[i * n + j]) { m[i * n + j] = c; } } } }
    !empty_diag(m, n)
}
fn qmul_opt(a: Q, b: Q) -> Option<Q> {
    if a.d == 0 || b.d == 0 { return Some(QINF); }
    let g1 = gcd(a.n, b.d); let g2 = gcd(b.n, a.d);
    Some(Q { n: (a.n / g1).checked_mul(b.n / g2)?, d: (a.d / g2).checked_mul(b.d / g1)? })
}
// 512-bit product of four u128 (exact), little-endian u64 limbs
fn mul4(a: u128, b: u128, c: u128, d: u128) -> [u64; 8] {
    let mut w = [0u64; 8]; w[0] = a as u64; w[1] = (a >> 64) as u64;
    for &m in &[b, c, d] { let (m0, m1) = (m as u64 as u128, (m >> 64) as u64 as u128); let mut r = [0u64; 9];
        for k in 0..8 { if w[k] == 0 { continue; } let x = w[k] as u128;
            let mut carry: u128 = 0; let mut pos = k;
            for &mm in &[m0, m1] { if pos < 9 { let t = x * mm + r[pos] as u128 + carry; r[pos] = t as u64; carry = t >> 64; pos += 1; } }
            while carry != 0 && pos < 9 { let t = r[pos] as u128 + carry; r[pos] = t as u64; carry = t >> 64; pos += 1; } }
        assert!(r[8] == 0, "512-bit overflow"); w.copy_from_slice(&r[..8]); }
    w
}
// exact comparison of x*b*y with cur (all finite)
fn cmp3(x: Q, b: Q, y: Q, cur: Q) -> Ordering { let l = mul4(x.n, b.n, y.n, cur.d); let r = mul4(cur.n, x.d, b.d, y.d);
    for k in (0..8).rev() { if l[k] != r[k] { return l[k].cmp(&r[k]); } } Ordering::Equal }
// add z_i/z_j <= b to a closed zone. Some(false) = empty, Some(true) = nonempty, None = a NEEDED entry does not fit in u128.
// A product that overflows is first compared exactly (512 bits); only an overflowing product that would tighten an entry aborts.
fn constrain(m: &mut Z, n: usize, i: usize, j: usize, b: B) -> Option<bool> {
    if !tighter(b, m[i * n + j]) { return Some(true); }
    m[i * n + j] = b;
    for a in 0..n { let x = m[a * n + i]; if x.q.d == 0 { continue; }
        for c in 0..n { let y = m[j * n + c]; if y.q.d == 0 { continue; } let cur = m[a * n + c]; let st = x.s || b.s || y.s;
            let prod = qmul_opt(x.q, b.q).and_then(|t| qmul_opt(t, y.q)).or_else(|| qmul_opt(b.q, y.q).and_then(|t| qmul_opt(x.q, t)));
            match prod { Some(t) => { let t = B { q: t, s: st }; if tighter(t, cur) { m[a * n + c] = t; } }
                None => { if cur.q.d == 0 { return None; } let o = cmp3(x.q, b.q, y.q, cur.q); if o == Ordering::Less || (o == Ordering::Equal && st && !cur.s) { return None; } } } } }
    Some(!empty_diag(m, n))
}
fn qf(x: Q) -> f64 { if x.d == 0 { 1e30 } else { (x.n as f64).ln() - (x.d as f64).ln() } }
// f64 point of the zone (heuristic): y_i = ln z_i at the middle of its current range; an unbounded coordinate sits at lo + unb
fn point(m: &Z, n: usize, unb: f64) -> Vec<f64> {
    let mut lg: Vec<f64> = m.iter().map(|b| qf(b.q)).collect(); let mut y = vec![0.0; n];
    for i in 1..n {
        let hi = lg[i * n]; let lo = -lg[i];
        let v = if hi > 1e29 { lo + unb } else if hi >= lo { 0.5 * (lo + hi) } else { 0.5 * (lo + hi) }; y[i] = v;
        for &(a, b, w) in &[(i, 0usize, v), (0usize, i, -v)] { if w < lg[a * n + b] { lg[a * n + b] = w;
            for p in 0..n { for c in 0..n { let t = lg[p * n + a] + w + lg[b * n + c]; if t < lg[p * n + c] { lg[p * n + c] = t; } } } } }
    }
    y.iter().map(|v| v.exp()).collect()
}
fn comps(sp: &[f64], dl: f64, te: f64) -> Vec<(f64, f64)> {
    let mut arcs: Vec<(f64, f64)> = Vec::with_capacity(1024);
    for &s in sp { let mmax = (te * s).ceil() as i64 + 1; for m in 0..=mmax { let mf = m as f64; arcs.push(((mf - dl) / s, (mf + dl) / s)); } }
    arcs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());
    let mut out = Vec::new(); let mut cur = 0.0f64;
    for &(a, b) in &arcs { if a >= cur - 1e-11 && cur < te { let hi = a.min(te); out.push((cur, hi.max(cur))); } if b > cur { cur = b; } if cur >= te { break; } }
    if cur < te - 1e-13 { out.push((cur, te)); }
    out.into_iter().filter(|c| c.0 >= dl - 1e-9).collect()
}
// weights of the free rule (f, g): (Kf, W[0..f) for free indices in increasing order, strict)
fn weights(dd: u128, f: usize, g: usize, nv: Option<&[u128]>) -> Option<(u128, Vec<u128>, bool)> {
    if let Some(nv) = nv { // counted rule C: Kf = 1, nested 2*2^(t-1), counted 2^g * 2 n_k, strict
        if g >= f || nv.len() != f - g || nv.iter().any(|&x| x == 0 || x > 1000) { return None; }
        let mut w = Vec::with_capacity(f); for t in 1..=g { w.push(2 * (1u128 << (t - 1))); }
        for &x in nv { w.push((1u128 << g) * 2 * x); }
        return Some((1, w, true)); }
    if f == 0 { return Some((1, vec![], false)); }
    if g >= f { return None; } let r = f - g; if r > 1 && 2 * r as u128 >= dd { return None; }
    let kf: u128 = if r == 1 { 1 } else { dd - 2 * r as u128 };
    let mut w = Vec::with_capacity(f);
    for t in 1..=g { w.push(2 * (1u128 << (t - 1)) * kf); }
    for _ in 0..r { w.push(if r == 1 { (1u128 << g) * 2 } else { (1u128 << g) * 2 * (dd - 2) }); }
    Some((kf, w, r >= 2))
}
const FP: u32 = 40;
// upper bound of 2^FP * (n/d)
fn ceil_fp(x: Q) -> Option<u128> { if x.d == 0 { return None; } let (mut n, mut d) = (x.n, x.d);
    while n >> (127 - FP) != 0 { n = (n >> 1) + 1; d >>= 1; if d == 0 { return None; } }
    let num = n << FP; Some(num / d + if num % d != 0 { 1 } else { 0 }) }
// EXACT zone leaf test
fn leaf_ok(z: &Z, n: usize, dd: u128, f: usize, g: usize, key: &[i64], nv: Option<&[u128]>) -> bool {
    let d = n - 1; let s = d - f; if key.len() != s + 1 { return false; }
    let (kf, w, strict) = match weights(dd, f, g, nv) { Some(x) => x, None => return false };
    if let Some(nv) = nv { // counted caps: for k in R:  2 sum_{j in R} n_j M[k][j] < D n_k   (M[k][k] = 1)
        let r0 = s + g + 1;
        for (a, k) in (r0..=d).enumerate() { let mut sig: u128 = (2 * nv[a]) << FP;
            for (b, j) in (r0..=d).enumerate() { if j == k { continue; } match ceil_fp(z[k * n + j].q) { None => return false, Some(c) => { sig = match (2 * nv[b]).checked_mul(c).and_then(|x| sig.checked_add(x)) { Some(v) => v, None => return false }; } } }
            if sig >= (dd * nv[a]) << FP { return false; } } }
    for i in 0..=s {
        let mut sig: u128 = 0; // 2^FP * sum_k W_k M[i][k]  (upper bound)
        for (t, k) in (s + 1..=d).enumerate() { match ceil_fp(z[i * n + k].q) { None => return false, Some(c) => { sig = match w[t].checked_mul(c).and_then(|x| sig.checked_add(x)) { Some(v) => v, None => return false }; } } }
        let up = (dd * (key[i] as u128 + 1) - 1) * kf; let upf = up << FP;
        if sig > upf { return false; } let rem = upf - sig; // 2^FP * (up*Kf - sum)
        for j in 0..=s {
            let e = if i == j { q(1, 1) } else { z[i * n + j].q }; if e.d == 0 { return false; }
            let low = ((dd * key[j] as u128 + 1) * kf) << FP;
            // low * e.n / e.d <= rem   <=>  low * e.n <= rem * e.d
            let c = mul256(low, e.n).cmp(&mul256(rem, e.d));
            if c == Ordering::Greater || (strict && c == Ordering::Equal) { return false; }
        }
    }
    let g_ = g; for t in 1..=g_ { let a = s + t; let mut sig: u128 = 0;
        for k in a + 1..=d { match ceil_fp(z[a * n + k].q) { None => return false, Some(c) => { sig = match w[k - s - 1].checked_mul(c).and_then(|x| sig.checked_add(x)) { Some(v) => v, None => return false }; } } }
        let rhs = ((dd - 2) * kf * (1u128 << t)) << FP;
        if sig > rhs || (strict && sig == rhs) { return false; } }
    true
}
// dyadic rational with `bits` significant bits, rounded down (up = false) or up
fn dyadic(x: f64, bits: i32, up: bool) -> Option<Q> {
    if !(x > 0.0) || !x.is_finite() || x > 1e30 || x < 1e-30 { return None; }
    let e = x.log2().floor() as i32; let k = bits - 1 - e;
    let sc = (2.0f64).powi(k); let v = x * sc; let p = if up { v.ceil() } else { v.floor() }; if p < 1.0 { return None; }
    let p = p as u128; if k >= 0 { if k > 120 { return None; } Some(q(p, 1u128 << k)) } else { if -k > 100 { return None; } Some(q(p << (-k), 1)) }
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> f64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; (self.0 >> 11) as f64 / (1u64 << 53) as f64 } }
// random f64 point of the zone (self-test only)
fn rpoint(m: &Z, n: usize, rng: &mut Rng) -> Vec<f64> {
    let mut lg: Vec<f64> = m.iter().map(|b| qf(b.q)).collect(); let mut y = vec![0.0; n];
    for i in 1..n { let hi = lg[i * n]; let lo = -lg[i]; let f = rng.next();
        let v = if hi > 1e29 { lo + 4.0 * f * f } else { lo + f * (hi - lo) }; y[i] = v;
        for &(a, b, w) in &[(i, 0usize, v), (0usize, i, -v)] { if w < lg[a * n + b] { lg[a * n + b] = w;
            for p in 0..n { for c in 0..n { let t = lg[p * n + a] + w + lg[b * n + c]; if t < lg[p * n + c] { lg[p * n + c] = t; } } } } } }
    y.iter().map(|v| v.exp()).collect()
}
// SELF-TEST (f64, not part of any proof): at a sampled point of a leaf zone, brute-force search of a time in the slow window I(z)
// that is good for every free runner. Returns (window ok, time found).
fn brute(pt: &[f64], dl: f64, f: usize, key: &[i64]) -> (bool, bool) {
    let d = pt.len() - 1; let s = d - f; let mut a = f64::MIN; let mut b = f64::MAX;
    for j in 0..=s { a = a.max((key[j] as f64 + dl) / pt[j]); b = b.min((key[j] as f64 + 1.0 - dl) / pt[j]); }
    if !(b >= a - 1e-9) { return (false, false); }
    let mut arcs: Vec<(f64, f64)> = Vec::new();
    for k in s + 1..=d { let v = pt[k]; let m0 = (a * v).floor() as i64 - 1; let m1 = (b * v).ceil() as i64 + 1; for m in m0..=m1 { arcs.push(((m as f64 - dl) / v, (m as f64 + dl) / v)); } }
    arcs.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
    let mut cur = a; for &(x, y) in &arcs { if x >= cur - 1e-12 { return (true, true); } if y > cur { cur = y; } if cur > b + 1e-12 { return (true, false); } }
    (true, cur <= b + 1e-12)
}
struct Cand { f: usize, g: usize, key: Vec<i64>, len: f64, slack: f64, facets: Vec<(usize, usize, Q)>, nv: Option<Vec<u128>> }
fn main() {
    let a: Vec<String> = env::args().collect();
    let txt = std::fs::read_to_string(&a[1]).expect("region file");
    let (mut d, mut dd, mut rounds) = (0usize, 0u128, 2u32); let mut cons: Vec<(usize, usize, u128, u128)> = Vec::new();
    for line in txt.lines() { let f: Vec<&str> = line.split_whitespace().collect(); if f.is_empty() || f[0].starts_with('#') { continue; }
        match f[0] { "d" => d = f[1].parse().unwrap(), "D" => dd = f[1].parse().unwrap(), "rounds" => rounds = f[1].parse().unwrap(),
            "c" => cons.push((f[1].parse().unwrap(), f[2].parse().unwrap(), f[3].parse().unwrap(), f[4].parse().unwrap())), _ => panic!("bad line {}", line) } }
    let n = d + 1; let dl = 1.0 / dd as f64; let te = rounds as f64; let ddf = dd as f64;
    let envf = |k: &str, dflt: f64| -> f64 { env::var(k).ok().map(|v| v.parse().unwrap()).unwrap_or(dflt) };
    let fmax = (envf("FMAX", 4.0) as usize).min(d); let gmax = envf("GMAX", 3.0) as usize; let lmax = envf("LMAX", 2.0); let unb = envf("UNB", 2.0).ln();
    let maxn = envf("MAXN", 2e9) as u64; let tb = envf("TB", 10.0) as i32; let self_ = envf("SELF", 0.0) as i64; let eta = envf("ETA", 0.5);
    let cmode = envf("CMODE", 1.0) as i64; let nmax = envf("NMAX", 3.0) as u64; let cmarg = envf("CMARG", 1.02); let clam = envf("CLAM", 1e9); let mut cleaves = 0u64;
    let rmax = envf("RMAX", 4.0) as usize; let fpen = envf("FPEN", 0.0) as i64; let prog = envf("PROG", 2e6) as u64; let kap = envf("KAPPA", 1.0);
    let one = B { q: q(1, 1), s: false }; let inf = B { q: QINF, s: false };
    let mut r: Z = vec![inf; n * n]; for i in 0..n { r[i * n + i] = one; }
    for &(i, j, p, qq) in &cons { let b = B { q: q(p, qq), s: false }; if tighter(b, r[i * n + j]) { r[i * n + j] = b; } }
    if !close_full(&mut r, n) { println!("EMPTY REGION"); return; }
    let mut cert: Option<std::io::BufWriter<std::fs::File>> = if a.len() > 2 { Some(std::io::BufWriter::new(std::fs::File::create(&a[2]).unwrap())) } else { None };
    let mut stack: Vec<(Z, u32)> = vec![(r, 0)];
    let (mut znodes, mut leaves, mut splits, mut maxdepth, mut maxbits, mut fb, mut corefail) = (0u64, 0u64, 0u64, 0u32, 0u32, 0u64, 0u64);
    let mut byfg = vec![0u64; 64]; let mut r2 = 0u64; let mut lastp = 0u64; let (mut ovf, mut ovsplit) = (0u64, 0u64);
    let nsamp = envf("SAMPLE", 0.0) as usize; let mut rng = Rng(0x9E3779B97F4A7C15); let (mut st_n, mut st_win, mut st_fail) = (0u64, 0u64, 0u64);
    let t0 = std::time::Instant::now(); let mut status = "COMPLETE".to_string();
    macro_rules! emit { ($($arg:tt)*) => { if let Some(w) = cert.as_mut() { writeln!(w, $($arg)*).unwrap(); } } }
    while let Some((z, dep)) = stack.pop() {
        znodes += 1; if dep > maxdepth { maxdepth = dep; }
        if znodes > maxn { status = "UNRESOLVED (node cap)".to_string(); break; }
        if znodes >= lastp + prog { lastp = znodes; eprintln!("progress znodes={} leaves={} splits={} stack={} secs={:.0}", znodes, leaves, splits, stack.len(), t0.elapsed().as_secs_f64()); }
        let p = point(&z, n, unb);
        let lg: Vec<f64> = z.iter().map(|b| qf(b.q)).collect();
        // smallest unbounded index (all unbounded coordinates must be free)
        let mut fmin = 0usize; for k in 1..=d { if z[k * n].q.d == 0 { fmin = fmin.max(d - k + 1); } }
        let mut cands: Vec<Cand> = Vec::new(); let mut leaf: Option<(usize, usize, Vec<i64>, Option<Vec<u128>>)> = None;
        'search: for f in fmin..=fmax { let s = d - f; if f > 0 && env::var("NOFREE").is_ok() { break; }
            let cs = comps(&p[..=s], dl, te);
            for &(lo, hi) in &cs { let t = 0.5 * (lo + hi);
                let key: Vec<i64> = p[..=s].iter().map(|&zi| (t * zi).floor() as i64).collect();
                if key[0] as f64 >= te { continue; }
                let up = |i: usize| ddf * (key[i] as f64 + 1.0) - 1.0; let low = |j: usize| ddf * key[j] as f64 + 1.0;
                if f == 0 {
                    let mut viol = Vec::new();
                    for i in 0..n { for j in 0..n { if i != j { let l = q(dd * (key[i] as u128 + 1) - 1, dd * key[j] as u128 + 1); if qcmp(z[i * n + j].q, l) == Ordering::Greater { viol.push((i, j, l)); } } } }
                    if viol.is_empty() { leaf = Some((0, 0, key, None)); break 'search; }
                    cands.push(Cand { f: 0, g: 0, key, len: hi - lo, slack: 1.0, facets: viol, nv: None });
                    continue;
                }
                for g in 0..f.min(gmax + 1) { if f - g > rmax { continue; }
                  let r_ = f - g; let r0 = s + g + 1;
                  let mut variants: Vec<Option<Vec<u128>>> = Vec::new(); if cmode != 2 { variants.push(None); }
                  if cmode >= 1 && r_ >= 2 && r_ <= 4 && lg[d * n + r0] < 1e29 {
                      for n1 in 1..=nmax { for rd in 0..2 {
                          let nvv: Vec<u128> = (r0..=d).map(|k| { let x = n1 as f64 * p[k] / p[r0]; (if rd == 0 { x.round() } else { x.ceil() }).max(1.0) as u128 }).collect();
                          if nvv.iter().any(|&x| x > 1000) { continue; }
                          let mut okv = true; for (a, k) in (r0..=d).enumerate() { let mut c = 0.0; for (b, j) in (r0..=d).enumerate() { c += nvv[b] as f64 * p[k] / p[j]; } if !(2.0 * c * cmarg < ddf * nvv[a] as f64) { okv = false; } }
                          if okv && !variants.iter().any(|v| v.as_ref() == Some(&nvv)) { variants.push(Some(nvv)); } } } }
                  for nv in variants.iter() {
                    let (kf, w, _strict) = match weights(dd, f, g, nv.as_deref()) { Some(x) => x, None => continue }; let kff = kf as f64;
                    let wf: Vec<f64> = w.iter().map(|&x| x as f64 / kff).collect(); // weights times D
                    let need: f64 = (0..f).map(|t| wf[t] / p[s + 1 + t]).sum::<f64>() / ddf;
                    if !(hi - lo > need * kap * (1.0 + 1e-9)) { continue; }
                    let slack = (hi - lo) / need.max(1e-300);
                    // caps at the point and on the zone (nested runners)
                    let mut okc = true; for t in 1..=g { let at = s + t; let mut sg = 0.0; for k in at + 1..=d { sg += wf[k - s - 1] * lg[at * n + k].exp(); } if !(sg < (ddf - 2.0) * (1u64 << t) as f64 * (1.0 - 1e-9)) { okc = false; } }
                    if !okc { continue; }
                    // caps rho_k on z_s / z_k ; two tries: lambda from the slack, then lambda close to 1
                    let mut built: Option<Vec<(usize, usize, Q)>> = None;
                    for &lam in &[slack.powf(eta).min(lmax).max(1.0), 1.02f64] {
                    let mut rho: Vec<Option<Q>> = Vec::with_capacity(f); let mut rhof = Vec::with_capacity(f);
                    for k in s + 1..=d { let want = lam * p[s] / p[k]; let cur = lg[s * n + k].exp();
                        if cur <= want { rho.push(None); rhof.push(cur); } else { match dyadic(want, tb, true) { Some(x) => { rhof.push(x.n as f64 / x.d as f64); rho.push(Some(x)); } None => { rho.push(None); rhof.push(cur); } } } }
                    let mut facets: Vec<(usize, usize, Q)> = Vec::new(); let mut ok = true;
                    for (t, k) in (s + 1..=d).enumerate() { if let Some(x) = rho[t] { facets.push((s, k, x)); } }
                    let mut sig = vec![0.0f64; s + 1];
                    for i in 0..=s { for (t, k) in (s + 1..=d).enumerate() {
                            let via = if i == s { rhof[t] } else { lg[i * n + s].exp().min(up(i) / low(s)) * rhof[t] };
                            sig[i] += wf[t] * lg[i * n + k].exp().min(via); }
                        if !(up(i) - sig[i] >= low(i) * (1.0 + 1e-9)) { ok = false; break; } }
                    if !ok { continue; }
                    'pairs: for i in 0..=s { for j in 0..=s { if i == j { continue; }
                        let tau = (up(i) - sig[i]) / low(j) * (1.0 - 1e-9);
                        if !(p[i] / p[j] <= tau * (1.0 - 1e-9)) { ok = false; break 'pairs; }
                        if lg[i * n + j].exp() <= tau * (1.0 - 1e-9) { continue; }
                        match dyadic(tau, tb, false) { Some(x) => { if !(p[i] / p[j] <= (x.n as f64 / x.d as f64) * (1.0 - 1e-9)) { ok = false; break 'pairs; }
                            if qcmp(z[i * n + j].q, x) == Ordering::Greater { facets.push((i, j, x)); } } None => { ok = false; break 'pairs; } } } }
                    if ok { if let Some(nvv) = nv { // counted caps among the measure set: z_k/z_j <= beta_kj
                        'cc: for (a, k) in (r0..=d).enumerate() { let mut c = 0.0; for (b, j) in (r0..=d).enumerate() { if j != k { c += nvv[b] as f64 * p[k] / p[j]; } }
                            let bud = (ddf / 2.0 - 1.0) * nvv[a] as f64; if !(c < bud * (1.0 - 1e-6)) { ok = false; break 'cc; } let kappa = (bud / c).min(clam) * (1.0 - 1e-6);
                            for j in r0..=d { if j == k { continue; } let want = kappa * p[k] / p[j]; if lg[k * n + j].exp() <= want { continue; }
                                match dyadic(want, tb, false) { Some(x) => { if !(p[k] / p[j] <= (x.n as f64 / x.d as f64) * (1.0 - 1e-9)) { ok = false; break 'cc; } facets.push((k, j, x)); } None => { ok = false; break 'cc; } } } } } }
                    if ok { built = Some(facets); break; }
                    }
                    let facets = match built { Some(x) => x, None => continue };
                    if facets.is_empty() { if leaf_ok(&z, n, dd, f, g, &key, nv.as_deref()) { leaf = Some((f, g, key, nv.clone())); break 'search; } else { continue; } }
                    cands.push(Cand { f, g, key: key.clone(), len: hi - lo, slack, facets, nv: nv.clone() });
                  }
                }
            }
        }
        if let Some((f, g, key, nv)) = leaf {
            leaves += 1; byfg[f * 8 + g] += 1; if key[0] > 0 { r2 += 1; }
            match &nv { None => { emit!("L {} {} {}", f, g, key.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); }
                Some(v) => { cleaves += 1; emit!("C {} {} {} {}", f, g, key.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); } }
            for _ in 0..nsamp { let pt = rpoint(&z, n, &mut rng); let (w, t) = brute(&pt, dl, f, &key); st_n += 1; if !w { st_win += 1; } else if !t { st_fail += 1; if st_fail <= 5 { eprintln!("SELFTEST FAIL f={} g={} key={:?} z={:?}", f, g, key, &pt[1..]); } } }
            continue;
        }
        if cands.is_empty() {
            if fmin == 0 { println!("NO CELL (f64, check exactly) at z={:?}", &p[1..]); status = "CANDIDATE COUNTEREXAMPLE".to_string(); break; }
            // fallback: split the slowest unbounded coordinate at the sample point
            let k = d + 1 - fmin; let v = match dyadic(p[k], tb, true) { Some(x) => x, None => { status = "STUCK (fallback)".to_string(); break; } };
            fb += 1; splits += 1; emit!("S {} 0 {} {}", k, v.n, v.d);
            let mut c1 = z.clone(); let mut c2 = z.clone();
            let a1 = constrain(&mut c1, n, k, 0, B { q: v, s: false }); let a2 = constrain(&mut c2, n, 0, k, B { q: Q { n: v.d, d: v.n }, s: true });
            let (a1, a2) = match (a1, a2) { (Some(x), Some(y)) => (x, y), _ => { status = "OVERFLOW (fallback split)".to_string(); break; } };
            if a2 { stack.push((c2, dep + 1)); } if a1 { stack.push((c1, dep + 1)); }
            continue;
        }
        let score = |c: &Cand| -> (i64, i64, i64) { let lenk = ((1.0 - c.len) * 1e9) as i64; let sl = (-(c.slack.min(1e6)) * 1e6) as i64;
            match self_ { 0 => (c.facets.len() as i64 + if c.f > 0 { fpen } else { 0 }, -(c.f as i64), if c.f > 0 { sl } else { lenk }), 1 => (c.facets.len() as i64, c.f as i64, lenk), 2 => (-(c.f as i64), c.facets.len() as i64, sl), _ => (c.facets.len() as i64, lenk, 0) } };
        let mut order: Vec<usize> = (0..cands.len()).collect(); order.sort_by_key(|&c| score(&cands[c]));
        // build the children of a candidate without emitting anything; None = u128 overflow in a needed entry
        let build = |c: &Cand| -> Option<(Vec<(usize, usize, Q)>, Vec<Z>, Option<Z>)> {
            let mut acc = z.clone(); let mut pend: Vec<Z> = Vec::new(); let mut used = Vec::new(); let mut alive = true;
            for &(i, j, b) in &c.facets { let lb = B { q: b, s: false }; if implies(acc[i * n + j], lb) { continue; }
                used.push((i, j, b));
                let mut ch = acc.clone(); let inv = B { q: Q { n: b.d, d: b.n }, s: true };
                if constrain(&mut ch, n, j, i, inv)? { pend.push(ch); }
                if !constrain(&mut acc, n, i, j, lb)? { alive = false; break; } }
            Some((used, pend, if alive { Some(acc) } else { None })) };
        let mut done = false;
        for &ci in &order { let best = &cands[ci];
            let (used, pend, core) = match build(best) { Some(x) => x, None => { ovf += 1; continue; } };
            for &(i, j, b) in &used { splits += 1; emit!("S {} {} {} {}", i, j, b.n, b.d); }
            for k in &pend { for e in k.iter() { if e.q.d != 0 { let b = 128 - e.q.n.max(e.q.d).leading_zeros(); if b > maxbits { maxbits = b; } } } }
            for k in pend.into_iter() { stack.push((k, dep + 1)); }
            if let Some(acc) = core {
                if leaf_ok(&acc, n, dd, best.f, best.g, &best.key, best.nv.as_deref()) {
                    leaves += 1; byfg[best.f * 8 + best.g] += 1; if best.key[0] > 0 { r2 += 1; }
                    match &best.nv { None => { emit!("L {} {} {}", best.f, best.g, best.key.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); }
                        Some(v) => { cleaves += 1; emit!("C {} {} {} {}", best.f, best.g, best.key.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" "), v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); } }
                    for _ in 0..nsamp { let pt = rpoint(&acc, n, &mut rng); let (w, t) = brute(&pt, dl, best.f, &best.key); st_n += 1; if !w { st_win += 1; } else if !t { st_fail += 1; if st_fail <= 5 { eprintln!("SELFTEST FAIL f={} g={} key={:?} z={:?}", best.f, best.g, best.key, &pt[1..]); } } }
                } else { corefail += 1; stack.push((acc, dep + 1)); }
            }
            done = true; break; }
        if !done {
            // every candidate overflowed: bisect the widest bounded coordinate at a short dyadic value near the sample point
            let mut kb = 0usize; let mut wb = -1.0f64; for k in 1..=d { if z[k * n].q.d != 0 { let w = lg[k * n] + lg[k]; if w > wb { wb = w; kb = k; } } }
            let v = match (kb, dyadic(p[kb.max(1)], 6, true)) { (0, _) | (_, None) => { status = "OVERFLOW".to_string(); break; } (_, Some(x)) => x };
            let mut c1 = z.clone(); let mut c2 = z.clone();
            let a1 = constrain(&mut c1, n, kb, 0, B { q: v, s: false }); let a2 = constrain(&mut c2, n, 0, kb, B { q: Q { n: v.d, d: v.n }, s: true });
            let (a1, a2) = match (a1, a2) { (Some(x), Some(y)) => (x, y), _ => { status = "OVERFLOW".to_string(); break; } };
            if !(a1 && a2) { status = "OVERFLOW (degenerate bisection)".to_string(); break; }
            ovsplit += 1; splits += 1; emit!("S {} 0 {} {}", kb, v.n, v.d);
            stack.push((c2, dep + 1)); stack.push((c1, dep + 1));
        }
    }
    if let Some(w) = cert.as_mut() { w.flush().unwrap(); }
    let mut fg = String::new(); for f in 0..8 { for g in 0..8 { if byfg[f * 8 + g] > 0 { fg += &format!("f{}g{}:{} ", f, g, byfg[f * 8 + g]); } } }
    if nsamp > 0 { println!("SELFTEST (f64 brute force at random points of the leaf zones): points={} window_fail={} no_good_time={}", st_n, st_win, st_fail); }
    println!("ZF5 region={} d={} D={} rounds={} FMAX={} GMAX={} LMAX={} status={} leaves={} cleaves={} splits={} nodes={} zone_nodes={} round2_leaves={} fallback_splits={} corefail={} overflow_retries={} overflow_bisections={} maxdepth={} maxbits={} pending={} secs={:.2} byfg=[{}]",
        a[1].rsplit('/').next().unwrap(), d, dd, rounds, fmax, gmax, lmax, status, leaves, cleaves, splits, leaves + splits, znodes, r2, fb, corefail, ovf, ovsplit, maxdepth, maxbits, stack.len(), t0.elapsed().as_secs_f64(), fg.trim());
}
