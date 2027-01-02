mod exact7;
// n6c.rs -- N_6 exact-layer engine. Port of LP_CHAINS/n6_fable_f/pcv11.rs (FABLE_N6F 7.2) with:
//   * the exact (integer Farkas) layer of FABLE_N6F 7.4 (rounding, small denominator, fail counted),
//   * the tree-only certificate stream (grammar in FORMAT.md),
//   * the resumable work queue of FABLE_N6F 7.5.
// Search behaviour (candidate order, peel order, LP, pool, path cache) is unchanged from pcv11.rs; options pfix, pool, kn, score=2, subs=0,
// wtry=8, wtry2=8, mm=1 are hard-wired to the brief's values.  Everything numerical in the SEARCH is f64; only the proofs are exact.
use std::env;
use std::time::Instant;
use std::io::Write;
use std::collections::{HashSet as StdSet, VecDeque};
#[derive(Default, Clone, Copy)] struct Fx64(u64);
impl std::hash::Hasher for Fx64 { fn finish(&self) -> u64 { self.0 ^ (self.0 >> 29) } fn write(&mut self, b: &[u8]) { for c in b.chunks(8) { let mut x = [0u8; 8]; x[..c.len()].copy_from_slice(c); self.write_u64(u64::from_le_bytes(x)); } } fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517cc1b727220a95); } fn write_usize(&mut self, x: usize) { self.write_u64(x as u64) } }
type HashSet<T> = StdSet<T, std::hash::BuildHasherDefault<Fx64>>;
use std::sync::{Arc, Mutex};

const MV: usize = 12;
const NM: usize = 28;
const SC: f64 = 9.0; const SCR: f64 = 589824.0; // OPUS_CAI67 D=9 port: scale 9, SCR = 9 * 2^16 (shifted cuts g -/+ e/SCR)
const T_CHILDS: u8 = 8; const T_CHILD11: u8 = 11; // integer scale of all rows: every coefficient of every row is a multiple of 1/8
static CCL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
// K7_THEORY: SC3=1 ranks candidates by the distance from the centre to the nearest witness facet (inradius proxy) instead of rel/j
static SC3: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static CTRY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(4);
static CBASE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(100000);
static SAMP: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static IL: std::sync::OnceLock<Vec<(usize, Vec<(i64, i64)>)>> = std::sync::OnceLock::new();
fn nlists() -> usize { IL.get().map(|v| v.len()).unwrap_or(0) }
fn clist(lid: usize) -> (usize, Vec<(i64, i64)>) { if let Some(v) = IL.get() { if lid < v.len() { return v[lid].clone(); } } (99, Vec::new()) }
const K: usize = MV + 1;
type Form = [f64; MV + 1]; // [0] constant, [1+v] coefficient of variable v; the cell keeps form >= 0
const EPS: f64 = 1e-11;    // reduced cost tolerance

#[derive(Clone, Copy)]
struct Row { g: [f64; MV], h: f64, ir: [i64; MV + 1] }

#[derive(Clone)]
struct Lp { ids: [i32; K], binv: [[f64; K]; K], lam: [f64; K], y: [f64; K], piv: u32 }

fn zf() -> Form { [0.0; MV + 1] }
fn fsub(a: &Form, b: &Form) -> Form { let mut c = zf(); for i in 0..=MV { c[i] = a[i] - b[i]; } c }
fn fneg(a: &Form) -> Form { let mut c = zf(); for i in 0..=MV { c[i] = -a[i]; } c }
fn fscale(a: &Form, k: f64) -> Form { let mut c = zf(); for i in 0..=MV { c[i] = a[i] * k; } c }
fn feval(a: &Form, x: &[f64; K]) -> f64 { let mut s = a[0]; for v in 0..MV { s += a[1 + v] * x[v]; } s }
fn fkey(g: &Form) -> [i32; MV + 1] { let mut k = [0i32; MV + 1]; for i in 0..=MV { k[i] = (g[i] * SC).round() as i32; } k }
fn frac(s: &str) -> (f64, f64) { let mut it = s.split('/'); let a: f64 = it.next().unwrap().parse().unwrap(); let b: f64 = it.next().map(|x| x.parse().unwrap()).unwrap_or(1.0); (a, b) }

// ---- varints ----
fn put_u(o: &mut Vec<u8>, mut x: u64) { while x >= 128 { o.push((x & 127) as u8 | 128); x >>= 7; } o.push(x as u8); }
fn put_i(o: &mut Vec<u8>, x: i64) { put_u(o, ((x << 1) ^ (x >> 63)) as u64); }
fn get_u(b: &[u8], p: &mut usize) -> u64 { let mut x = 0u64; let mut s = 0; loop { let c = b[*p]; *p += 1; x |= ((c & 127) as u64) << s; if c < 128 { return x; } s += 7; } }
fn get_i(b: &[u8], p: &mut usize) -> i64 { let u = get_u(b, p); ((u >> 1) as i64) ^ -((u & 1) as i64) }
fn fnv(h: u64, b: &[u8]) -> u64 { let mut h = h; for &c in b { h ^= c as u64; h = h.wrapping_mul(0x100000001b3); } h }
const FNV0: u64 = 0xcbf29ce484222325;

// stream tags (FORMAT.md)
const T_ENTER: u8 = 1; const T_CHILD: u8 = 2; const T_CLOSE: u8 = 3; const T_ITEM: u8 = 4; const T_DEAD: u8 = 5; const T_UNRES: u8 = 6; const T_BAD: u8 = 7;

#[derive(Clone)]
struct Seg { enter: Vec<u8>, cuts: Vec<(u16, u64)>, fin: u16, fine: u64 } // fin: 0 = remainder (all cuts apply), 1+idx = child of facet idx, 1000+idx = child of the shifted facet {f <= 2^-19}; cuts: idx, or 256+idx = shifted cut f >= 2^-19

struct Eng {
    n: usize, d: f64, nv: usize, wins: Vec<(i64, f64, f64)>, rows: Vec<Row>, gb: Vec<[[f64; 8]; 13]>,
    nodes: u64, bad: u64, lps: u64, pivs: u64, anomalies: u64, thin: u64, refac: u64, cold: u64, budget: u64, tlim: f64, start: Instant, trunc: bool, bhit: bool, abort: bool,
    wlps: u64, maxrows: usize, first_bad: Option<Vec<f64>>, first_unres: Option<Vec<f64>>, stop: bool, maxdepth: usize, wtry: usize, hist: [u64; 16],
    zp: bool, mm: bool, subs: bool, sb: f64, leaves: u64, pieces: u64, unres: u64, rmin: f64, kmin: usize, score: u32, wl: [u64; 40], kl: [u64; 9],
    wtry2: usize, skipc: u64, newpts: Vec<[f64; K]>, known: HashSet<[i32; MV + 1]>, trail: Vec<[i32; MV + 1]>, khit: u64, nk: HashSet<[i32; MV + 1]>, trail2: Vec<[i32; MV + 1]>, ncert: u64, ncert0: u64,
    want: bool, cert: Option<([i32; K], [f64; K], f64)>, docert: bool, calive: u64, cnone: u64, cc0: u64, cok1: u64, cok2: u64, cok3: u64, cfail: u64, cdmax: u32, inexact: u64, icl: u32, tol: f64, cl: [u64; 8],
    // exact-layer / certificate output
    unproved: u64, rgraft: u64, rfixed: u64, rnodes: u64, rnull: u64, rnocover: u64, rbad: u64, tiny: u64, residual: u64, xtrue: u64, xfalse: u64, xempty: u64, xunk: u64, ban: Vec<Vec<u8>>, cempty: u64, fdepth: u32, forced: u64, hardfail: u64, qmode: bool, path: Vec<Seg>, newitems: Vec<(u64, Vec<u8>)>, sbuf: Vec<u8>, sw: Option<std::io::BufWriter<std::fs::File>>, sbytes: u64, shash: u64, nitems: u64,
    uthin: u64, qd: u64, wt: [f64; MV], o: Opt, nrootrows: usize, kn: bool,
}

impl Eng {
    fn r(&self, i: usize) -> usize { 1 + i - 2 }
    fn y(&self, i: usize) -> usize { 1 + self.n - 1 + i - 2 }
    fn over(&mut self) -> bool {
        if self.trunc { return true; }
        if self.nodes >= self.budget { self.trunc = true; self.bhit = true; }
        if (self.lps & 1023 == 0 && self.start.elapsed().as_secs_f64() > self.tlim) || (self.stop && self.bad > 0) { self.trunc = true; self.abort = true; }
        self.trunc
    }
    fn put(&mut self, r: Row) { let i = self.rows.len(); if i / 8 >= self.gb.len() { self.gb.push([[0.0; 8]; 13]); } let b = &mut self.gb[i / 8]; for v in 0..MV { b[v][i & 7] = r.g[v]; } b[12][i & 7] = r.h; self.rows.push(r); }
    // one extra row on an optimal basis: the first dual pivot without copying the basis. None = dead after that pivot (or thin), Some = continue
    #[inline] fn quick_dead(&self, lp: &Lp, f: &Form) -> bool {
        if self.want || lp.piv > 24 { return false; }
        let nv = self.nv; let kk = nv + 1;
        let mut s = 0.0; for v in 0..nv { let x = f[1 + v] * self.wt[v]; s += x * x; } let s = s.sqrt(); if s < 1e-300 { return f[0] <= 0.0; }
        let inv = 1.0 / s; let mut g = [0.0; MV]; for v in 0..nv { g[v] = -f[1 + v] * inv; } let h = f[0] * inv;
        let yt = lp.y[nv]; let mut sl = h - yt; for v in 0..nv { sl -= g[v] * lp.y[v]; }
        if sl >= -EPS { return false; }
        let mut th = f64::INFINITY;
        for k in 0..kk { let b = &lp.binv[k]; let mut a0 = b[nv]; let mut a1 = 0.0; let mut a2 = 0.0; let mut a3 = 0.0; for q in 0..3 { let v = 4 * q; a0 += b[v] * g[v]; a1 += b[v + 1] * g[v + 1]; a2 += b[v + 2] * g[v + 2]; a3 += b[v + 3] * g[v + 3]; } let dc = (a0 + a1) + (a2 + a3);
            if dc > 1e-11 { let x = lp.lam[k].max(0.0) / dc; if x < th { th = x; } } }
        th.is_finite() && yt + sl * th <= self.tol
    }
    fn push(&mut self, f: &Form) {
        let mut s = 0.0; for v in 0..self.nv { let x = f[1 + v] * self.wt[v]; s += x * x; }
        let s = s.sqrt();
        let mut ir = [0i64; MV + 1]; for i in 0..=MV { ir[i] = (f[i] * SCR).round() as i64; if (f[i] * SCR - ir[i] as f64).abs() > 1e-9 { self.inexact += 1; } }
        if s < 1e-300 { self.put(Row { g: [0.0; MV], h: if f[0] > 0.0 { 10.0 } else { 0.0 }, ir }); return; } // constant form: "t <= 10" (no constraint) or "t <= 0" (dead)
        let mut g = [0.0; MV]; for v in 0..self.nv { g[v] = -f[1 + v] / s; }
        self.put(Row { g, h: f[0] / s, ir });
        if self.rows.len() > self.maxrows { self.maxrows = self.rows.len(); }
    }
    fn cold(&mut self, lp: &mut Lp) {
        self.cold += 1;
        let kk = self.nv + 1;
        for k in 0..kk { lp.ids[k] = -(k as i32) - 1; for c in 0..kk { lp.binv[k][c] = if k == c { 1.0 } else { 0.0 }; } lp.lam[k] = 0.0; }
        lp.lam[self.nv] = 1.0; lp.piv = 0;
    }
    fn refactor(&mut self, lp: &mut Lp) -> bool {
        self.refac += 1;
        let kk = self.nv + 1; let nv = self.nv;
        // B[c][k] = entry c of basic column k
        let mut a = [[0.0f64; 2 * K]; K];
        for k in 0..kk {
            let id = lp.ids[k];
            if id < 0 { a[(-id - 1) as usize][k] = 1.0; } else { let r = &self.rows[id as usize]; for v in 0..nv { a[v][k] = r.g[v]; } a[nv][k] = 1.0; }
        }
        for c in 0..kk { a[c][kk + c] = 1.0; }
        for col in 0..kk {
            let mut p = col; let mut best = a[col][col].abs();
            for r in col + 1..kk { if a[r][col].abs() > best { best = a[r][col].abs(); p = r; } }
            if best < 1e-13 { return false; }
            if p != col { a.swap(p, col); }
            let inv = 1.0 / a[col][col];
            for c in 0..2 * kk { a[col][c] *= inv; }
            for r in 0..kk { if r != col { let f = a[r][col]; if f != 0.0 { for c in 0..2 * kk { a[r][c] -= f * a[col][c]; } } } }
        }
        for k in 0..kk { for c in 0..kk { lp.binv[k][c] = a[k][kk + c]; } lp.lam[k] = lp.binv[k][nv]; if lp.lam[k] < -1e-7 { return false; } }
        lp.piv = 0;
        true
    }
    // true = the cell given by self.rows (all of them) has inradius > TOL; lp must be a dual-feasible basis for a prefix of rows
    fn lp_solve(&mut self, lp: &mut Lp) -> bool {
        self.lps += 1;
        let kk = self.nv + 1; let nv = self.nv; let m = self.rows.len();
        if lp.piv > 24 { if !self.refactor(lp) { self.cold(lp); } }
        let mut it = 0u32; let mut bland = false;
        loop {
            let mut cb = [0.0f64; K];
            for k in 0..kk { cb[k] = if lp.ids[k] < 0 { 2.0 } else { self.rows[lp.ids[k] as usize].h }; }
            let mut obj = 0.0; for k in 0..kk { obj += cb[k] * lp.lam[k]; }
            if obj <= self.tol && (!self.want || obj < -1e-6) { if obj > -1e-7 { self.thin += 1; } if self.want { self.cert = Some((lp.ids, lp.lam, obj)); } return false; }
            { let mut y = [0.0f64; K]; for k in 0..kk { let b = &lp.binv[k]; let x = cb[k]; for c in 0..K { y[c] += x * b[c]; } } lp.y = y; }
            let mut best = -EPS; let mut q = usize::MAX;
            let yt = lp.y[nv];
            'pr: for (bi, b) in self.gb[..(m + 7) / 8].iter().enumerate() {
                let mut s = [0.0f64; 8]; for l in 0..8 { s[l] = b[12][l] - yt; }
                for v in 0..nv { let y = lp.y[v]; let bv = &b[v]; for l in 0..8 { s[l] -= bv[l] * y; } }
                let e = (m - 8 * bi).min(8);
                if e == 8 { let mut mn = s[0]; for l in 1..8 { if s[l] < mn { mn = s[l]; } } if mn >= best { continue; } }
                for l in 0..e { if s[l] < best { best = s[l]; q = 8 * bi + l; if bland { break 'pr; } } }
            }
            if q == usize::MAX { if self.want && obj <= self.tol { self.cert = Some((lp.ids, lp.lam, obj)); return false; } return yt > self.tol; }
            let rq = self.rows[q];
            let mut dc = [0.0f64; K];
            for k in 0..kk { if cfg!(not(feature = "loose")) { let mut s = lp.binv[k][nv]; for v in 0..nv { s += lp.binv[k][v] * rq.g[v]; } dc[k] = s; continue; } let b = &lp.binv[k]; let g = &rq.g; let mut a0 = b[nv]; let mut a1 = 0.0; let mut a2 = 0.0; let mut a3 = 0.0; for q in 0..3 { let v = 4 * q; a0 += b[v] * g[v]; a1 += b[v + 1] * g[v + 1]; a2 += b[v + 2] * g[v + 2]; a3 += b[v + 3] * g[v + 3]; } dc[k] = (a0 + a1) + (a2 + a3); }
            let mut r = usize::MAX; let mut th = f64::INFINITY;
            for k in 0..kk { if dc[k] > 1e-11 { let x = lp.lam[k].max(0.0) / dc[k];
                if r == usize::MAX || x < th - 1e-15 || (x <= th + 1e-15 && !bland && dc[k] > dc[r]) { th = x; r = k; } } }
            if r == usize::MAX { self.anomalies += 1; return true; }
            let inv = 1.0 / dc[r];
            for c in 0..K { lp.binv[r][c] *= inv; }
            lp.lam[r] = th; let br = lp.binv[r];
            for k in 0..kk { if k != r { let f = dc[k]; if f != 0.0 { let bk = &mut lp.binv[k]; for c in 0..K { bk[c] -= f * br[c]; } lp.lam[k] -= f * th; } } }
            lp.ids[r] = q as i32; lp.piv += 1; self.pivs += 1; it += 1;
            if it == 300 { bland = true; if !self.refactor(lp) { self.cold(lp); } }
            if it > 6000 { self.anomalies += 1; return true; }
        }
    }
    // push one cut and solve from a copy of lp; returns the new state if alive (the row stays pushed in both cases)
    fn cut(&mut self, lp: &Lp, f: &Form) -> Option<Lp> {
        self.push(f);
        let mut q = lp.clone();
        if self.lp_solve(&mut q) { Some(q) } else { None }
    }
    fn wlo(&self, w: usize) -> f64 { self.wins[w].1 }
    fn whi(&self, w: usize) -> f64 { self.wins[w].2 }
    // inradius of cell ∩ {f >= 0}, or None if dead
    fn radius_with(&mut self, lp: &Lp, f: &Form) -> Option<[f64; K]> {
        if self.quick_dead(lp, f) { self.lps += 1; self.qd += 1; return None; } let m = self.rows.len(); let r = self.cut(lp, f).map(|q| q.y); self.rows.truncate(m); r
    }
    // jump form for skipping runners k+1..n (nested cascade), and its validity forms (each must be >= 0)
    // Witness = (window w, tracked set T (bitmask, bit i-2 for runner i), one gap per tracked runner, jump id for the skipped set G).
    // Sufficient condition: the common part of the window and the chosen gaps is an interval of length >= J_G.
    // id = 0: nested cascade over G (fastest first: L = 2 L' + a_g, valid when L' <= (1 - 2/D) rho_g).
    // id > 0: Lemma M (FABLE_SHRINK section 2) with C = 0, multiplicity n_g = 2-bit digit of id (order: increasing runner index in G):
    //         J = sum n_g a_g (a_g = 2 rho_g / D), valid when J <= n_g rho_g for every g in G.
    fn skipped(&self, mask: i64) -> Vec<usize> { (2..=self.n).filter(|i| (mask >> (i - 2)) & 1 == 0).collect() }
    fn jump(&self, mask: i64, id: i64) -> (Form, Vec<Form>) {
        let d = self.d; let mut l = zf(); let mut val = Vec::new();
        let g = self.skipped(mask);
        if id > 0 {
            for (q, &i) in g.iter().enumerate() { let ni = ((id >> (2 * q)) & 3) as f64; l[self.r(i)] += ni * 2.0 / d; }
            for (q, &i) in g.iter().enumerate() { let ni = ((id >> (2 * q)) & 3) as f64; let mut c = fneg(&l); c[self.r(i)] += ni; val.push(c); }
            return (l, val);
        }
        for (q, &i) in g.iter().enumerate().rev() {
            if q + 1 < g.len() { let mut c = fneg(&l); c[self.r(i)] += (d - 2.0) / d; val.push(c); }
            let mut nl = fscale(&l, 2.0); nl[self.r(i)] += 2.0 / d; l = nl;
        }
        (l, val)
    }
    fn cands(&mut self, c: &[f64; K]) -> Vec<(f64, usize, usize, [i64; NM])> {
        let n = self.n; let d = self.d;
        let mut cands: Vec<(f64, usize, usize, [i64; NM])> = Vec::new();
        let mut arcs: Vec<(f64, f64)> = Vec::new();
        let full: i64 = (1i64 << (n - 1)) - 1;
        for mask in 0..=full {
            let k = mask.count_ones() as usize;
            if k + 1 < self.kmin { continue; }
            if !self.o.sub && mask != (1i64 << k) - 1 { continue; } // subs=0: only "slowest k tracked" (suffix skipped)
            let nf = n - 1 - k;
            let mut bid: i64 = -1; let mut bl = f64::INFINITY;
            let tot: i64 = if self.mm && nf >= 1 { 1i64 << (2 * nf) } else { 1 };
            { // same minimiser as the enumeration over all ids (ascending id, strict improvement), on scalars
                let (lk, val) = self.jump(mask, 0); if !val.iter().any(|f| feval(f, c) <= 0.0) { bl = feval(&lk, c); bid = 0; }
                if tot > 1 { let mut a = [0.0f64; 8]; let mut rh = [0.0f64; 8]; { let mut q = 0; for i in 2..=n { if (mask >> (i - 2)) & 1 == 0 { rh[q] = c[self.r(i) - 1]; a[q] = rh[q] * 2.0 / d; q += 1; } } }
                    // digits from the last (most significant) to the first, so ids come in ascending order
                    fn go(q: usize, id: i64, l: f64, need: f64, a: &[f64; 8], rh: &[f64; 8], bl: &mut f64, bid: &mut i64) { // need = min over chosen digits of n*rho
                        if l >= *bl || l >= need { return; }
                        if q == 0 { *bl = l; *bid = id; return; }
                        for x in 1..4i64 { go(q - 1, id | (x << (2 * (q - 1))), l + x as f64 * a[q - 1], need.min(x as f64 * rh[q - 1]), a, rh, bl, bid); }
                    }
                    go(nf, 0, 0.0, f64::INFINITY, &a, &rh, &mut bl, &mut bid); }
            }
            for id in 0..0i64 {
                if id > 0 { let mut okd = true; for q in 0..nf { if (id >> (2 * q)) & 3 == 0 { okd = false; break; } } if !okd { continue; } }
                let (lk, val) = self.jump(mask, id);
                if val.iter().any(|f| feval(f, c) <= 0.0) { continue; }
                let lv = feval(&lk, c); if lv < bl { bl = lv; bid = id; }
            }
            if bid < 0 { continue; }
            let lval = bl;
            'win: for w in 0..self.wins.len() {
                let j = self.wins[w].0 as f64;
                let wl = self.wlo(w); let wh = self.whi(w);
                if wh - wl < lval { continue; }
                arcs.clear();
                for i in 2..=n {
                    if (mask >> (i - 2)) & 1 == 0 { continue; }
                    let rho = c[self.r(i) - 1]; if rho <= 1e-12 { continue 'win; }
                    let o = if self.zp { 0.0 } else { j * c[self.y(i) - 1] }; let h = rho / d;
                    let m0 = ((wl + o - h) / rho).floor() as i64; let m1 = ((wh + o + h) / rho).ceil() as i64;
                    if m1 - m0 > 4000 { continue 'win; }
                    for m in m0..=m1 { let ctr = m as f64 * rho - o; arcs.push((ctr - h, ctr + h)); }
                }
                arcs.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap());
                let mut e = wl;
                let mut gaps: Vec<(f64, f64)> = Vec::new();
                for &(l, r) in arcs.iter() {
                    if l > e { let hi = l.min(wh); if hi - e - lval > 0.0 { gaps.push((e, hi)); } }
                    if r > e { e = r; }
                    if e >= wh { break; }
                }
                if e < wh && wh - e - lval > 0.0 { gaps.push((e, wh)); }
                for &(g0, g1) in gaps.iter() {
                    let t = 0.5 * (g0 + g1);
                    let mut mi = [0i64; NM]; mi[0] = bid; mi[1] = mask;
                    for i in 2..=n { if (mask >> (i - 2)) & 1 == 0 { continue; } let rho = c[self.r(i) - 1]; let o = if self.zp { 0.0 } else { j * c[self.y(i) - 1] }; mi[i] = ((t + o) / rho).floor() as i64; }
                    let rel = (g1 - g0 - lval) / (wh - wl).max(1e-12);
                    let sc = match self.score { 0 => rel, 1 => g1 - g0 - lval, 2 => rel / j.max(1.0), _ => rel / j.max(1.0) * self.sb.powi(nf as i32) };
                    cands.push((sc, w, k, mi));
                }
            }
        }
        if self.icl > 0 { self.icands(c, &mut cands); }
        if CCL.load(std::sync::atomic::Ordering::Relaxed) > 0 { self.ccands(c, &mut cands); }
        if SC3.load(std::sync::atomic::Ordering::Relaxed) > 0 { let nv = self.nv;
            for cd in cands.iter_mut() { let fs = self.facets(cd.1, cd.2, &cd.3); let mut dm = f64::INFINITY;
                for g in &fs { let mut nn = 0.0; for q in 1..=nv { nn += g[q] * g[q]; } if nn == 0.0 { continue; } let d = feval(g, c) / nn.sqrt(); if d < dm { dm = d; } }
                cd.0 = dm; } }
        cands.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap());
        cands
    }
    // ---- witness records (FORMAT.md) ----
    fn enc_wit(&self, w: usize, mi: &[i64; NM], o: &mut Vec<u8>) {
        if mi[0] <= -201 {
            let lid = (-201 - mi[0]) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            o.push(3); put_u(o, lid as u64); put_u(o, mi[1] as u64); put_u(o, mi[3] as u64); put_i(o, mi[NM - 2]);
            for e in 0..l.len() { for t in 0..k { put_i(o, mi[4 + e * k + t]); } }
        } else if mi[0] <= -101 {
            let lid = (-101 - mi[0]) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            o.push(2); put_u(o, lid as u64); put_u(o, mi[1] as u64); put_u(o, mi[3] as u64);
            for e in 0..l.len() { for t in 0..k { put_i(o, mi[4 + e * k + t]); } }
        } else {
            o.push(0); put_u(o, mi[0] as u64); put_u(o, mi[1] as u64); put_u(o, w as u64);
            for i in 2..=self.n { if (mi[1] >> (i - 2)) & 1 == 1 { put_i(o, mi[i]); } }
        }
    }
    fn dec_wit(&self, b: &[u8]) -> (usize, [i64; NM]) {
        let mut p = 0usize; let mut mi = [0i64; NM];
        let kind = b[p]; p += 1;
        if kind == 3 {
            let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            mi[0] = -201 - lid as i64; mi[1] = get_u(b, &mut p) as i64; mi[3] = get_u(b, &mut p) as i64; mi[NM - 2] = get_i(b, &mut p);
            for e in 0..l.len() { for t in 0..k { mi[4 + e * k + t] = get_i(b, &mut p); } }
            (((mi[3] & 63) as usize), mi)
        } else if kind == 2 {
            let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1;
            mi[0] = -101 - lid as i64; mi[1] = get_u(b, &mut p) as i64; mi[3] = get_u(b, &mut p) as i64;
            for e in 0..l.len() { for t in 0..k { mi[4 + e * k + t] = get_i(b, &mut p); } }
            (((mi[3] & 63) as usize), mi)
        } else {
            mi[0] = get_u(b, &mut p) as i64; mi[1] = get_u(b, &mut p) as i64; let w = get_u(b, &mut p) as usize;
            for i in 2..=self.n { if (mi[1] >> (i - 2)) & 1 == 1 { mi[i] = get_i(b, &mut p); } }
            (w, mi)
        }
    }
    // ---- stream output ----
    fn wr(&mut self, b: &[u8]) {
        if let Some(w) = self.sw.as_mut() { w.write_all(b).unwrap(); self.sbytes += b.len() as u64; self.shash = fnv(self.shash, b); }
    }
    fn serialize_path(&self) -> Vec<u8> {
        let mut b = Vec::new(); put_u(&mut b, self.path.len() as u64);
        for s in &self.path { put_u(&mut b, s.enter.len() as u64); b.extend_from_slice(&s.enter); put_u(&mut b, s.cuts.len() as u64); for &(c, e) in &s.cuts { put_u(&mut b, c as u64); if c >= 256 { put_u(&mut b, e); } } put_u(&mut b, s.fin as u64); if s.fin >= 1000 { put_u(&mut b, s.fine); } }
        b
    }
    fn emit_item(&mut self) {
        let b = self.serialize_path(); let id = fnv(FNV0, &b);
        self.newitems.push((id, b)); self.nitems += 1;
        let mut t = vec![T_ITEM]; t.extend_from_slice(&id.to_le_bytes()); self.wr(&t);
    }
    fn wr_unres(&mut self, kind: u8) { self.wr(&[T_UNRES, kind]); }
    fn wr_bad(&mut self, c: &[f64; K]) { if self.sw.is_some() { let mut t = vec![T_BAD]; for v in 0..self.nv { t.extend_from_slice(&c[v].to_bits().to_le_bytes()); } self.wr(&t); } }
    fn fidx(fs: &[Form], g: &Form) -> usize { fs.iter().position(|x| x == g).unwrap() }
    // ---- exact layer: integer Farkas proof of "g >= 0 on the cell (rows as they stand)" ----
    // Uses the f64 dual vector of the dead LP "cell with -g >= 0".  Returns 1 = rounded multipliers (scale 2^44) with box slack,
    // 2 = small common denominator (<= 5040), 0 = not proved by these two stages.  The check itself is exact i128 arithmetic.
    fn certify_ge(&mut self, lp: &Lp, g: &Form) -> u32 {
        let nv = self.nv; let m = self.rows.len();
        self.want = true; self.cert = None;
        let dead = self.radius_with(lp, &fneg(g)).is_none();
        self.want = false;
        if !dead { self.calive += 1; return 0; }
        let (ids, lam, _obj) = match self.cert.take() { Some(c) => c, None => { self.cnone += 1; return 0; } };
        let gi = { let mut k = [0i128; MV + 1]; for i in 0..=MV { k[i] = (g[i] * SCR).round() as i128; } k };
        let norm = |ir: &[i64; MV + 1]| -> f64 { let mut s = 0.0; for v in 0..nv { let a = ir[1 + v] as f64 / SCR; s += a * a; } s.sqrt() };
        let mut mc = 0.0f64; let mut terms: Vec<(i32, f64)> = Vec::new();
        for k in 0..=nv { let id = ids[k]; let l = lam[k]; if l <= 0.0 { continue; }
            if id < 0 { terms.push((id, l * SCR)); }
            else if id as usize == m { let mut s = 0.0; for v in 0..nv { s += g[1 + v] * g[1 + v]; } mc = l / s.sqrt(); }
            else { let s = norm(&self.rows[id as usize].ir); if s < 1e-300 { continue; } terms.push((id, l / s)); } }
        if mc <= 1e-14 { self.cc0 += 1; return 0; }
        let try_scale = |eng: &Eng, sc: f64, exactint: bool| -> bool {
            let mcr = (mc * sc).round(); if mcr < 1.0 { return false; }
            let mut e = [0i128; MV + 1]; for i in 0..=MV { e[i] = (mcr as i128) * gi[i]; }
            for &(id, w) in &terms { let x = w * sc; let r = x.round(); if exactint && (x - r).abs() > 1e-5 * (1.0 + x.abs()) { return false; } let mu = r as i128; if mu <= 0 { continue; }
                if id < 0 { let v = (-id - 1) as usize; if v < nv { e[0] -= 2 * mu; e[1 + v] += mu; } else { e[0] -= 2 * mu; } }
                else { let ir = &eng.rows[id as usize].ir; for i in 0..=MV { e[i] -= mu * ir[i] as i128; } } }
            let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo += e[1 + v]; } }
            lo >= 0 };
        if try_scale(self, 17592186044416.0, false) { self.cok1 += 1; return 1; }
        for d in 1..=5040u32 { if try_scale(self, d as f64 / mc, true) { self.cok2 += 1; if d > self.cdmax { self.cdmax = d; } return 2; } }
        self.cfail += 1; 0
    }
    fn prove(&mut self, lp: &Lp, g: &Form) -> bool {
        if !self.docert { return true; }
        if self.certify_ge(lp, g) != 0 { return true; }
        let mut gx = [0i128; ex::NVMAX + 1]; for i in 0..=MV { let x = g[i] * SCR; let r = x.round(); if (x - r).abs() > 1e-9 { self.unproved += 1; return false; } gx[i] = r as i128; }
        let rows: Vec<ex::F> = self.rows.iter().map(|r| { let mut f = [0i128; ex::NVMAX + 1]; for i in 0..=MV { f[i] = r.ir[i] as i128; } f }).collect();
        if ex::prove_x(&rows, &gx, self.nv) { self.cok3 += 1; return true; }
        // exact rung (DESIGN_THIN 2.1): rational simplex, warm-started from the f64 basis
        let nv = self.nv;
        let warm: Vec<usize> = ex::solve_lp(&rows, &gx, nv).map(|l| l.basis.clone()).unwrap_or_default();
        let rv: Vec<Vec<i128>> = rows.iter().map(|r| r[..=nv].to_vec()).collect(); let gv: Vec<i128> = gx[..=nv].to_vec();
        match exact7::decide(&rv, &gv, nv, &warm) {
            exact7::Fx::True => { self.xtrue += 1; true }
            exact7::Fx::Empty => { self.xempty += 1; true }
            exact7::Fx::False => { self.xfalse += 1; self.unproved += 1; false }
            exact7::Fx::Unknown => { self.xunk += 1; self.unproved += 1; false }
        }
    }

    // ---- interval-form cluster witnesses (Lemma ICW of FABLE_N6F): free real t instead of the integer nn; needs a common t-interval of length >= rho_c ----
    // mi layout: [0] = -101 - lid, [1] = mask, [3] = packed window indices, [4 + e*k + t] = gap indices (as for the integer form)
    fn icands(&mut self, c: &[f64; K], cands: &mut Vec<(f64, usize, usize, [i64; NM])>) {
        let n = self.n; let d = self.d;
        for lid in 0..nlists() {
            if (self.icl >> lid) & 1 == 0 { continue; }
            let (f, l) = clist(lid);
            if f + 1 > n { continue; }
            let a = n - f; let k = a - 1;
            if 4 + l.len() * k > NM { continue; }
            let cc = a + 1; let rc = c[self.r(cc) - 1]; if rc <= 1e-12 { continue; }
            let mask: i64 = (1i64 << k) - 1;
            // cur: list of (t_lo, t_hi, mi)
            let mut cur: Vec<(f64, f64, [i64; NM])> = Vec::new();
            let mut m0 = [0i64; NM]; m0[0] = -101 - lid as i64; m0[1] = mask;
            cur.push((f64::NEG_INFINITY, f64::INFINITY, m0));
            for (e, &(jp, kap)) in l.iter().enumerate() {
                let jf = jp as f64;
                // allowed t-intervals of this entry
                let mut lst: Vec<(f64, f64, i64, [i64; 4])> = Vec::new();
                for w in 0..self.wins.len() {
                    if !self.zp && self.wins[w].0 != jp { continue; }
                    let (wl, wh) = (self.wlo(w), self.whi(w));
                    // gaps of the tracked runners inside the window, by recursion over runners
                    let mut gs: Vec<(f64, f64, [i64; 4])> = vec![(wl, wh, [0; 4])];
                    for i in 2..=a {
                        let rho = c[self.r(i) - 1]; if rho <= 1e-12 { gs.clear(); break; }
                        let oi = if self.zp { 0.0 } else { jf * c[self.y(i) - 1] };
                        let mut ng = Vec::new();
                        for &(g0, g1, mm) in gs.iter() {
                            let ma = ((g0 + oi) / rho - 1.0).floor() as i64; let mb = ((g1 + oi) / rho).ceil() as i64;
                            if mb - ma > 4000 { continue; }
                            for m in ma..=mb { let lo = (m as f64 + 1.0 / d) * rho - oi; let hi = (m as f64 + 1.0 - 1.0 / d) * rho - oi;
                                let (x0, x1) = (g0.max(lo), g1.min(hi)); if x1 - x0 > (1.0 - 2.0 / d) * rc { let mut m2 = mm; m2[i - 2] = m; ng.push((x0, x1, m2)); } }
                        }
                        gs = ng;
                    }
                    for &(g0, g1, mm) in gs.iter() {
                        let t0 = (g0 - (kap as f64 + 1.0 / d) * rc) / jf; let t1 = (g1 - (kap as f64 + 1.0 - 1.0 / d) * rc) / jf;
                        if t1 > t0 { lst.push((t0, t1, w as i64, mm)); }
                    }
                }
                let mut nxt = Vec::new();
                for &(a0, a1, mi) in cur.iter() { for &(t0, t1, w, mm) in lst.iter() {
                    let (x0, x1) = (a0.max(t0), a1.min(t1));
                    if x1 - x0 > rc { let mut m2 = mi; m2[3] |= w << (6 * e); for q in 0..k { m2[4 + e * k + q] = mm[q]; } nxt.push((x0, x1, m2)); }
                } }
                cur = nxt; if cur.is_empty() { break; }
                if cur.len() > 20000 { cur.clear(); break; }
            }
            for &(x0, x1, mi) in cur.iter() { let mut mi = mi; mi[NM - 1] = (1000.0 * (x1 - x0) / rc.max(1e-9)).min(1e15) as i64; let w0 = (mi[3] & 63) as usize; cands.push((1e6_f64 * 2.0 * (x1 - x0 - rc) / rc.max(1e-9), w0, k, mi)); }
        }
    }
    // ---- integer-form cluster witness (Lemma CW, unit frame): fixed integer N; entry (j,kappa) uses the base-runner period M = j N + kappa ----
    // facets: (M+1/D) rho_c >= A, (M+1-1/D) rho_c <= B, (M+1/D) rho_c >= (m+1/D) rho_i, (M+1-1/D) rho_c <= (m+1-1/D) rho_i for tracked i.
    fn ccands(&mut self, c: &[f64; K], out: &mut Vec<(f64, usize, usize, [i64; NM])>) {
        let mut cv: Vec<(f64, usize, usize, [i64; NM])> = Vec::new();
        self.ccands0(c, &mut cv);
        cv.sort_by(|x, y| y.0.partial_cmp(&x.0).unwrap()); cv.truncate(16); out.extend(cv);
    }
    fn ccands0(&mut self, c: &[f64; K], cands: &mut Vec<(f64, usize, usize, [i64; NM])>) {
        let n = self.n; let d = self.d; let ccl = CCL.load(std::sync::atomic::Ordering::Relaxed); let cbase = CBASE.load(std::sync::atomic::Ordering::Relaxed) as f64;
        let wmax = self.wins.iter().map(|w| w.2).fold(0.0, f64::max);
        for lid in 0..nlists() {
            if (ccl >> lid) & 1 == 0 { continue; }
            let (f, l) = clist(lid);
            if f + 1 > n { continue; }
            let a = n - f; let k = a - 1;
            if 4 + l.len() * k > NM - 2 { continue; }
            let cc = a + 1; let rc = c[self.r(cc) - 1]; if rc <= 1e-3 { continue; }
            let mask: i64 = (1i64 << k) - 1;
            let jmin = l.iter().map(|e| e.0).min().unwrap() as f64;
            let yc = if self.zp { 0.0 } else { c[self.y(cc) - 1] };
            let (n0, n1) = if self.zp { (0i64, (wmax / rc / jmin) as i64 + 2) } else { ((-3.0 / rc) as i64 - 2, (4.0 / rc) as i64 + 2) };
            'nn: for nn in n0..=n1 {
                let mut mi = [0i64; NM]; mi[0] = -201 - lid as i64; mi[1] = mask; mi[NM - 2] = nn;
                let mut slack = f64::INFINITY;
                for (e, &(jp, kap)) in l.iter().enumerate() {
                    let jf = jp as f64; let base = jf * (nn as f64 * rc - yc) + kap as f64 * rc;
                    if self.zp && jp * nn + kap < 0 { continue 'nn; }
                    let a0 = base + rc / d; let b0 = base + (1.0 - 1.0 / d) * rc;
                    let mut wsel = usize::MAX;
                    for w in 0..self.wins.len() { if !self.zp && self.wins[w].0 != jp { continue; } if a0 > self.wlo(w) && b0 < self.whi(w) { wsel = w; slack = slack.min(a0 - self.wlo(w)).min(self.whi(w) - b0); break; } }
                    if wsel == usize::MAX { continue 'nn; }
                    mi[3] |= (wsel as i64) << (6 * e);
                    for i in 2..=a {
                        let rho = c[self.r(i) - 1]; if rho <= 1e-12 { continue 'nn; }
                        let oi = if self.zp { 0.0 } else { jf * c[self.y(i) - 1] };
                        let g = ((a0 + oi) / rho - 1.0 / d).floor(); let lo = (g + 1.0 / d) * rho - oi; let hi = (g + 1.0 - 1.0 / d) * rho - oi;
                        if !(a0 > lo && b0 < hi) { continue 'nn; }
                        slack = slack.min(a0 - lo).min(hi - b0);
                        mi[4 + e * k + (i - 2)] = g as i64;
                    }
                }
                cands.push((cbase * (1.0 + slack / rc), (mi[3] & 63) as usize, k, mi));
            }
        }
    }
    fn cfacets(&self, mi: &[i64; NM]) -> Vec<Form> {
        let d = self.d; let lid = (-201 - mi[0]) as usize; let (f, l) = clist(lid);
        let a = self.n - f; let k = a - 1; let cc = a + 1; let nn = mi[NM - 2];
        let mut out = Vec::new();
        for (e, &(jp, kap)) in l.iter().enumerate() {
            let jf = jp as f64; let m = (jp * nn + kap) as f64; let w = ((mi[3] >> (6 * e)) & 63) as usize;
            // lo_s = (M + 1/D) rho_c - j y_c ; hi_s = (M + 1 - 1/D) rho_c - j y_c   (y_c absent in the unit frame)
            let mut los = zf(); los[self.r(cc)] = m + 1.0 / d; let mut his = zf(); his[self.r(cc)] = m + 1.0 - 1.0 / d;
            if !self.zp { los[self.y(cc)] = -jf; his[self.y(cc)] = -jf; }
            let mut g = los; g[0] -= self.wlo(w); out.push(g);
            let mut g = fneg(&his); g[0] += self.whi(w); out.push(g);
            for i in 2..=a {
                let mg = mi[4 + e * k + (i - 2)] as f64;
                let mut gl = zf(); gl[self.r(i)] = mg + 1.0 / d; let mut gh = zf(); gh[self.r(i)] = mg + 1.0 - 1.0 / d;
                if !self.zp { gl[self.y(i)] = -jf; gh[self.y(i)] = -jf; }
                out.push(fsub(&los, &gl)); out.push(fsub(&gh, &his));
            }
        }
        out
    }
    fn ifacets(&self, mi: &[i64; NM]) -> Vec<Form> {
        let d = self.d; let lid = (-101 - mi[0]) as usize; let (f, l) = clist(lid);
        let a = self.n - f; let k = a - 1; let cc = a + 1;
        // lower bounds j' t >= A - (kappa + 1/D) rho_c ; upper bounds j' t <= B - (kappa + 1 - 1/D) rho_c
        let mut los: Vec<(f64, Form)> = Vec::new(); let mut ups: Vec<(f64, Form)> = Vec::new();
        for (e, &(jp, kap)) in l.iter().enumerate() {
            let jf = jp as f64; let w = ((mi[3] >> (6 * e)) & 63) as usize;
            let mut lo = zf(); lo[0] = self.wlo(w); lo[self.r(cc)] -= kap as f64 + 1.0 / d; los.push((jf, lo));
            let mut up = zf(); up[0] = self.whi(w); up[self.r(cc)] -= kap as f64 + 1.0 - 1.0 / d; ups.push((jf, up));
            for i in 2..=a {
                let m = mi[4 + e * k + (i - 2)] as f64;
                let mut lo = zf(); lo[self.r(i)] = m + 1.0 / d; if !self.zp { lo[self.y(i)] = -jf; } lo[self.r(cc)] -= kap as f64 + 1.0 / d; los.push((jf, lo));
                let mut up = zf(); up[self.r(i)] = m + 1.0 - 1.0 / d; if !self.zp { up[self.y(i)] = -jf; } up[self.r(cc)] -= kap as f64 + 1.0 - 1.0 / d; ups.push((jf, up));
            }
        }
        let mut out = Vec::new();
        for (ju, up) in ups.iter() { for (jl, lo) in los.iter() {
            // up/ju - lo/jl - rho_c >= 0, multiplied by ju*jl
            let mut g = fsub(&fscale(up, *jl), &fscale(lo, *ju)); g[self.r(cc)] -= ju * jl; out.push(g);
        } }
        out
    }
    fn facets(&self, w: usize, _k: usize, mi: &[i64; NM]) -> Vec<Form> {
        if mi[0] <= -201 { return self.cfacets(mi); }
        if mi[0] <= -101 { return self.ifacets(mi); }
        let d = self.d; let j = self.wins[w].0 as f64; let mask = mi[1];
        let (lk, val) = self.jump(mask, mi[0]);
        let lz = lk.iter().all(|&x| x == 0.0);
        let mut lows: Vec<Form> = Vec::new(); let mut ups: Vec<Form> = Vec::new();
        let mut f = zf(); f[0] = self.wlo(w); lows.push(f); let mut f = zf(); f[0] = self.whi(w); ups.push(f);
        for i in 2..=self.n {
            if (mask >> (i - 2)) & 1 == 0 { continue; }
            let m = mi[i] as f64;
            let mut lo = zf(); lo[self.r(i)] = m + 1.0 / d; if !self.zp { lo[self.y(i)] = -j; }
            let mut hi = zf(); hi[self.r(i)] = m + 1.0 - 1.0 / d; if !self.zp { hi[self.y(i)] = -j; }
            lows.push(lo); ups.push(hi);
        }
        let mut out = val;
        for (ia, lo) in lows.iter().enumerate() { for (ib, up) in ups.iter().enumerate() {
            if ia == ib && lz { continue; }
            out.push(fsub(&fsub(up, lo), &lk));
        } }
        out
    }
    // as violated2, with two free tests first: ball (facet nearer to the centre than r is violated) and pool; the LPs then run nearest facet first
    fn violated3(&mut self, lp: &Lp, fs: &[Form], cap: usize, pts: &[[f64; K]]) -> Option<Vec<(f64, Form)>> {
        let mut v: Vec<(f64, Form)> = Vec::with_capacity(16); let mut rest: Vec<(f64, u16)> = Vec::with_capacity(fs.len()); let c = lp.y; let r = c[self.nv];
        for (i, g) in fs.iter().enumerate() {
            let mut nn = 0.0; for q in 1..=MV { let x = g[q] * self.wt[q - 1]; nn += x * x; }
            if nn == 0.0 { if g[0] < 0.0 { return None; } continue; }
            let dl = feval(g, &c) / nn.sqrt();
            if dl < r - 1e-9 { v.push((-1.0, *g)); if v.len() > cap { return None; } } else { rest.push((dl, i as u16)); } }
        let mut k2: Vec<(f64, u16)> = Vec::with_capacity(rest.len());
        for (dl, i) in rest { let g = &fs[i as usize]; if self.kn && self.known.contains(&fkey(g)) { self.khit += 1; continue; }
            if pts.iter().any(|x| feval(g, x) < -1e-9) { v.push((-1.0, *g)); if v.len() > cap { return None; } } else { k2.push((dl, i)); } }
        if self.o.fast2 { k2.sort_unstable_by(|a, b| a.partial_cmp(b).unwrap()); }
        for (_, i) in k2 { let g = fs[i as usize]; self.wlps += 1; if let Some(y) = self.radius_with(lp, &fneg(&g)) { v.push((y[self.nv], g)); self.newpts.push(y); if v.len() > cap { return None; } } else if self.kn { let k = fkey(&g); if self.known.insert(k) { self.trail.push(k); } } }
        Some(v)
    }
    // point-pool variant of violated: facets with a pool point outside are counted without an LP (radius -1 = not computed)
    fn violated2(&mut self, lp: &Lp, fs: &[Form], cap: usize, pts: &[[f64; K]]) -> Option<Vec<(f64, Form)>> {
        if self.o.fast { return self.violated3(lp, fs, cap, pts); } let mut v = Vec::new(); let mut rest: Vec<Form> = Vec::new();
        for g in fs {
            if g[1..].iter().all(|&x| x == 0.0) { if g[0] < 0.0 { return None; } continue; }
            if self.kn && self.known.contains(&fkey(g)) { self.khit += 1; continue; }
            if pts.iter().any(|x| feval(g, x) < -1e-9) { v.push((-1.0, *g)); if v.len() > cap { return None; } } else { rest.push(*g); }
        }
        for g in rest { self.wlps += 1; if let Some(y) = self.radius_with(lp, &fneg(&g)) { v.push((y[self.nv], g)); self.newpts.push(y); if v.len() > cap { return None; } } else if self.kn { let k = fkey(&g); if self.known.insert(k) { self.trail.push(k); } } }
        Some(v)
    }
    fn inrows(&self, x: &[f64; K], from: usize) -> bool {
        for r in &self.rows[from..] { let mut s = 0.0; for v in 0..self.nv { s += r.g[v] * x[v]; } if s > r.h + 1e-12 { return false; } } true
    }
    fn solve2_base(&mut self, lp: Lp, depth: usize, ppts: &[[f64; K]], prow: usize) {
        let (m1, m2) = (self.trail.len(), self.trail2.len());
        let np = self.path.len(); let tsave = self.tol;
        let cc = lp.y; let tag = self.shadow_pre(&cc, &lp); if tag > 0 { SH_INSIDE.store(1, RX); } let n0 = self.nodes;
        let rz = R1MODE.load(RX) == 9; let s0 = if rz { reuse_enter() } else { 0 };
        self.solve2i(lp, depth, ppts, prow); self.tol = tsave; self.shadow_post(tag, n0);
        if rz { reuse_exit(s0, self.nodes - n0); }
        self.path.truncate(np);
        while self.trail.len() > m1 { let k = self.trail.pop().unwrap(); self.known.remove(&k); }
        while self.trail2.len() > m2 { let k = self.trail2.pop().unwrap(); self.nk.remove(&k); }
    }
    fn solve2i(&mut self, lp: Lp, depth: usize, ppts: &[[f64; K]], prow: usize) {
        let qrest = |s: &Eng| s.qmode && s.bhit && !s.abort;
        if self.over() { if qrest(self) { self.emit_item(); } return; }
        if FAM_ACTIVE.load(RX) > 0 && self.nodes >= FAM_CAPN.load(RX) { FAM_FAILED.store(1, RX); self.bad += 1; return; }
        self.nodes += 1;
        if depth > self.maxdepth { self.maxdepth = depth; }
        let mut lp = lp; if lp.piv > self.o.rf { let y = lp.y; if !self.refactor(&mut lp) { self.cold(&mut lp); self.lp_solve(&mut lp); } else { lp.y = y; } }
        let c = lp.y; let nv = self.nv;
        self.tol = (1e-7 * c[nv]).max(1e-14).min(1e-9); if c[nv] < 1e-12 { self.tiny += 1; }
        if c[nv] < self.rmin { self.unres += 1; if self.first_unres.is_none() { self.first_unres = Some(self.point(&c)); } self.wr_unres(1); return; }
        if R1MODE.load(RX) == 1 || R1MODE.load(RX) == 2 { if self.r1_hook(depth) { self.leaves += 1; return; }
            if R1MODE.load(RX) == 2 { if let Some((v, mid, ww)) = R1SPLIT.with(|c| c.get()) { if ww > R1TAU.load(RX) as f64 / 1000.0 {
                R1_BIS.fetch_add(1, RX); let m0 = self.rows.len();
                let mut f = zf(); if v >= 100 { let i = v - 100; f[self.r(i)] = mid; f[self.y(i)] = -1.0; } else { f[0] = mid; f[1 + v] = -1.0; }
                if let Some(q) = self.cut(&lp, &f) { self.solve2(q, depth + 1, &[], self.rows.len()); } self.rows.truncate(m0);
                let f = fneg(&f); if let Some(q) = self.cut(&lp, &f) { self.solve2(q, depth + 1, &[], self.rows.len()); } self.rows.truncate(m0);
                return; } } } }
        let mut pts: Vec<[f64; K]> = Vec::new();
        for x in ppts { if self.inrows(x, prow) { pts.push(*x); } } pts.push(c);
        let nrow = self.rows.len();
        let cands = self.cands(&c);
        let cands = if FAM_ACTIVE.load(RX) > 0 { self.fam_filter(cands, &c) } else { cands };
        if cands.is_empty() && self.sw.is_some() { // f64 centre uncovered (often outside the domain in a thin cell): decide the cell exactly (rnode) before any BAD
            let mut ob = Vec::new(); let rb0 = self.rbad; self.rgraft += 1; let ok = self.rnode(&mut ob, 0);
            if ok { self.rfixed += 1; self.wr(&ob); return; }
            if self.rbad == rb0 { self.residual += 1; self.unres += 1; self.wr(&ob); return; } // open, not bad: residual
        }
        if cands.is_empty() { self.bad += 1; if self.first_bad.is_none() { self.first_bad = Some(self.point(&c)); } self.wr_bad(&c); return; }
        let mut best: Option<(usize, Vec<Form>, Vec<(f64, Form)>)> = None;
        let banned: Vec<bool> = cands.iter().map(|&(_, w, _, mi)| { if self.ban.is_empty() { return false; } let mut e = Vec::new(); self.enc_wit(w, &mi, &mut e); self.ban.contains(&e) }).collect();
        let idxs: Vec<usize> = { let mut ct = CTRY.load(std::sync::atomic::Ordering::Relaxed) as usize; let (mut a, mut b) = (0usize, 0usize);
            if cands.iter().any(|x| x.3[0] <= -101 && x.3[0] > -201 && x.0 >= 2e6) { ct = 0; }
            let (mut vi, mut vc, mut vo) = (Vec::new(), Vec::new(), Vec::new());
            for i in 0..cands.len() { if banned[i] { continue; } let t = cands[i].3[0];
                if t <= -201 { if a < ct { a += 1; vc.push(i); } } else if b < (if FAM_ACTIVE.load(RX) > 0 { self.wtry2.max(FAM_W2.load(RX) as usize) } else { self.wtry2 }) { b += 1; if t <= -101 { vi.push(i); } else { vo.push(i); } } }
            vi.extend(vc); vi.extend(vo); vi };
        let mut top: Vec<(usize, Vec<Form>, Vec<(f64, Form)>)> = Vec::new();
        if self.o.sel > 0 { best = self.choose(&lp, &cands, &banned, &mut pts); } else { for &ci in &idxs { let (_, w, k, mi) = cands[ci];
            let fs = self.facets(w, k, &mi);
            let fs = if FAM_ACTIVE.load(RX) > 0 { match self.fam_kept(&fs, &cands[ci]) { Some(kp) => kp, None => continue } } else { fs };
            if fs.iter().any(|g| feval(g, &c) < 0.0) { continue; }
            let cap = match &best { Some(b) => b.2.len().saturating_sub(1), None => if self.o.look > 0 && c[nv] > self.o.lkr { top.first().map(|t: &(usize, Vec<Form>, Vec<(f64, Form)>)| t.2.len().saturating_sub(1)).unwrap_or(usize::MAX) } else if top.len() >= self.o.look { let mut l: Vec<usize> = top.iter().map(|t| t.2.len()).collect(); l.sort_unstable(); if self.o.look > 0 { l[self.o.look - 1].saturating_sub(1) } else { usize::MAX } } else { usize::MAX } };
            let r = self.violated2(&lp, &fs, cap, &pts);
            { let np = std::mem::take(&mut self.newpts); pts.extend(np); if pts.len() > 64 { let d = pts.len() - 64; pts.drain(0..d); } }
            match r { None => { self.skipc += 1; }, Some(v) => { let better = match (&best, top.first()) { (None, None) => true, (Some(b), _) => v.len() < b.2.len(), (None, Some(t)) => self.o.look > 0 && v.len() < t.2.len() }; if self.o.look > 0 { let z = v.is_empty(); if z { top.clear(); } if c[nv] > self.o.lkr && !better { continue; } if c[nv] > self.o.lkr { top.clear(); } top.push((ci, fs.clone(), v.clone())); if z { best = Some((ci, fs, v)); break; } continue; } if better { let z = v.is_empty(); best = Some((ci, fs, v)); if z { break; } } } }
        } }
        if self.o.look > 0 && best.is_none() && !top.is_empty() { top.sort_by_key(|t| t.2.len()); let one = c[nv] > self.o.lkr || top[0].2.len() > self.o.lkv; top.truncate(if one { 1 } else { self.o.look }); best = self.lookahead(&lp, top, &pts); }
        let mut r1sel = false;
        if R1MODE.load(RX) == 3 { if let Some((fs1, info)) = self.r1_wit(&c) { R3_CAND.fetch_add(1, RX);
            let capv = match &best { Some(b) => b.2.len() + R3BIAS.load(RX) as usize, None => usize::MAX };
            let kn0 = self.kn; self.kn = false; let r = self.violated2(&lp, &fs1, capv, &pts); self.kn = kn0;
            { let np = std::mem::take(&mut self.newpts); pts.extend(np); if pts.len() > 64 { let d = pts.len() - 64; pts.drain(0..d); } }
            if R1DBG.load(RX) >= R3_CAND.load(RX) { println!("DBG3 node {} depth {} r={:.4} ord_viol={:?} r1: e={} eta={} S={} n2={} facets={} viol={:?}", self.nodes, depth, c[nv], best.as_ref().map(|b| b.2.len()), info.e, info.eta, info.s_used, info.n2, fs1.len(), r.as_ref().map(|v| v.len())); }
            if let Some(v) = r { R3_NODES.fetch_add(1, RX); R3_SUMS.fetch_add(info.s_used as u64, RX); R3_SUMN2.fetch_add(info.n2 as u64, RX); R3_SUMF.fetch_add(fs1.len() as u64, RX); R3_SUMV.fetch_add(v.len() as u64, RX); R3_SUMFE.fetch_add(info.fe as u64, RX);
                R3_MAXN2.fetch_max(info.n2 as u64, RX); R3_E[info.e.min(7)].fetch_add(1, RX); if v.is_empty() { R3_LEAF.fetch_add(1, RX); R3_LEAFS.fetch_add(info.s_used as u64, RX); R3_LEAFN2.fetch_add(info.n2 as u64, RX); } let _ = info.eta;
                best = Some((usize::MAX, fs1, v)); r1sel = true; } } }
        let (ci, fs, viol0) = match best { Some(b) => b, None => { self.unres += 1; self.wr_unres(2); return; } };
        let (w_sel, k_sel, mi_sel) = if r1sel { (0usize, self.n - 1, [0i64; NM]) } else { let (_, w, k, mi) = cands[ci]; (w, k, mi) };
        if REUSE.load(RX) > 0 && !r1sel { FAMW.with(|f| { let mut f = f.borrow_mut(); if !f.iter().any(|(w, mi)| *w == w_sel && *mi == mi_sel) { f.push((w_sel, mi_sel)); } }); }
        if mi_sel[0] <= -201 { self.cl[k_sel.min(3)] += 1; } else if mi_sel[0] <= -101 { self.cl[4 + k_sel.min(3)] += 1; } self.wl[w_sel.min(39)] += 1; self.kl[k_sel] += 1;
        if SAMP.load(std::sync::atomic::Ordering::Relaxed) > 0 && self.nodes % SAMP.load(std::sync::atomic::Ordering::Relaxed) == 0 {
            let mut t = format!("S d={} r={:.3e} k={} icw={} bid={} nv={} rows={} z=", depth, c[nv], k_sel, if mi_sel[0] <= -201 { -1200 - mi_sel[0] } else if mi_sel[0] <= -101 { -100 - mi_sel[0] } else { 0 }, mi_sel[0], viol0.len(), self.rows.len());
            for v in 0..nv { t += &format!("{:.5},", 1.0 / c[v]); }
            t += " m="; for i in 2..=self.n { t += &format!("{},", mi_sel[i]); } t += &format!(" w={}", w_sel);
            println!("{}", t);
        }
        // certificate stream: ENTER record
        if self.sw.is_some() || self.qmode {
            let mut e = vec![T_ENTER]; self.enc_wit(w_sel, &mi_sel, &mut e); self.wr(&e);
            if self.qmode { self.path.push(Seg { enter: e[1..].to_vec(), cuts: Vec::new(), fin: 0, fine: 0 }); }
        }
        let fs_full: Vec<Form> = if FAM_ACTIVE.load(RX) > 0 && !r1sel { self.facets(w_sel, k_sel, &mi_sel) } else { fs.clone() };
        let mut forced: Vec<Form> = Vec::new();
        // facts: every facet of the chosen witness that is not violated on the cell must be >= 0 there
        if !r1sel { for g in &fs { if g[1..].iter().all(|&x| x == 0.0) { continue; } if viol0.iter().any(|x| x.1 == *g) { continue; } self.ncert0 += 1; let k = fkey(g); if self.nk.insert(k) { self.trail2.push(k); self.ncert += 1; if !self.prove(&lp, g) { self.nk.remove(&k); self.trail2.pop(); forced.push(*g); } } } }
        // radii of the point-detected facets
        let mut viol: Vec<(f64, Form)> = Vec::new();
        for (r, g) in viol0 { if r >= 0.0 { viol.push((r, g)); } else { self.wlps += 1; if let Some(y) = self.radius_with(&lp, &fneg(&g)) { viol.push((y[nv], g)); } else if !self.prove(&lp, &g) { viol.push((-1.0, g)); } } }
        for g in forced { viol.push((-1.0, g)); }
        let sw = self.sw.is_some();
        if viol.is_empty() { self.leaves += 1; self.hist[0] += 1; if sw { self.wr(&[T_CLOSE, 0]); } rec_leaf(self, w_sel, &mi_sel); rec_leaf2(self, w_sel, k_sel, &mi_sel, &c); return; }
        self.hist[viol.len().min(15)] += 1;
        let m0 = self.rows.len(); debug_assert!(m0 == nrow);
        let mut cur = lp;
        loop {
            if viol.is_empty() { self.leaves += 1; if sw { self.wr(&[T_CLOSE, 0]); } rec_leaf(self, w_sel, &mi_sel); rec_leaf2(self, w_sel, k_sel, &mi_sel, &cur.y); break; }
            if qrest(self) { // budget exhausted: the remainder cell is a pending item (this node becomes a pure split)
                if sw { self.wr(&[T_CLOSE, 2]); } self.emit_item(); break; }
            let mut b = 0;
            for i in 1..viol.len() { if (self.o.ord == 0 && viol[i].0 > viol[b].0) || (self.o.ord == 1 && viol[i].0 < viol[b].0) { b = i; } }
            if self.o.ord >= 2 && viol.len() > 1 { let mut bs = f64::INFINITY; let cc = cur.y;
                for i in 0..viol.len() { let g = viol[i].1; let mut nn = 0.0; for q in 1..=nv { nn += g[q] * g[q]; } let dl = feval(&g, &cc) / nn.sqrt(); let ri = viol[i].0;
                    let sc = match self.o.ord { 2 => dl, 3 => { self.wlps += 1; self.radius_with(&cur, &g).map(|y| y[nv]).unwrap_or(0.0) }, 4 => dl - ri, 5 => { self.wlps += 1; self.radius_with(&cur, &g).map(|y| y[nv]).unwrap_or(0.0) - ri }, _ => { let rr = self.radius_with(&cur, &g).map(|y| y[nv]).unwrap_or(0.0); rr.powf(self.o.pw) + ri.powf(self.o.pw) } };
                    if sc < bs { bs = sc; b = i; } } }
            let g = viol[b].1; let gi = Eng::fidx(&fs_full, &g) as u8;
            let m1 = self.rows.len();
            // (1) ordinary child {g <= 0}, or DEAD only with an exact proof of g >= 0 on cur
            let mut handled = false; let mut esh: u64 = 0;
            match self.cut(&cur, &fneg(&g)) {
                Some(q) => { if sw { let tk = TAMPER.load(RX); let gw = if tk > 0 && TAMPER_N.fetch_add(1, RX) + 1 == tk { TAMPER_HIT.fetch_add(1, RX); ((gi as usize + 1) % fs_full.len()) as u8 } else { gi }; self.wr(&[T_CHILD, gw]); } if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 1 + gi as u16; } self.solve2(q, depth + 1, &pts, nrow); if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 0; } self.rows.truncate(m1); handled = true; }
                None => { self.rows.truncate(m1); if self.prove(&cur, &g) { if sw { self.wr(&[T_DEAD, gi]); } handled = true; } }
            }
            // (2) g >= 0 is not provable and the child is f64-dead: radius-proportional shifted child (record 11), witness banned
            if !handled {
                let cc = cur.y; let r = cc[nv]; let gcv = feval(&g, &cc); let mut gn = 0.0; for v in 0..nv { gn += g[1 + v] * g[1 + v]; } let gn = gn.sqrt();
                let emax = ((gcv * 0.5 * SCR).floor()).max(0.0) as u64;
                let mut e = ((2f64.powi(-10) * r * gn).min(gcv * 0.5) * SCR).ceil().max(1.0) as u64; if e > emax { e = emax; }
                let mut q0 = None;
                if self.fdepth < 24 && emax >= 1 { loop { let mut gc = fneg(&g); gc[0] += e as f64 / SCR; q0 = self.cut(&cur, &gc); if q0.is_some() { break; } self.rows.truncate(m1); if e >= emax { break; } e = (e.saturating_mul(8)).min(emax); } }
                match q0 {
                    Some(q) => { self.forced += 1; self.fdepth += 1; let mut wb = Vec::new(); self.enc_wit(w_sel, &mi_sel, &mut wb); self.ban.push(wb);
                        if sw { let mut rb = vec![T_CHILD11, gi]; put_u(&mut rb, e); self.wr(&rb); }
                        if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 1000 + gi as u16; self.path[l - 1].fine = e; }
                        self.solve2(q, depth + 1, &pts, nrow);
                        if self.qmode { let l = self.path.len(); self.path[l - 1].fin = 0; self.path[l - 1].fine = 0; }
                        self.ban.pop(); self.fdepth -= 1; self.rows.truncate(m1); esh = e; }
                    None => { self.rows.truncate(m1); // residual: the rest of this cell is left open (UNRES), never accepted
                        self.residual += 1; self.unres += 1; if sw { self.wr(&[T_CLOSE, 2]); self.wr_unres(4); } break; }
                }
            }
            if self.over() && !qrest(self) { break; }
            let mut gp = g; gp[0] -= esh as f64 / SCR;
            let m2 = self.rows.len();
            match self.cut(&cur, &gp) { Some(q) => cur = q, None => { self.rows.truncate(m2);
                if self.prove(&cur, &fneg(&gp)) { if sw { self.wr(&[T_CLOSE, 1]); } break; }
                // continuation f64-dead but not provably empty: residual (open, rejected by the checker), never a CLOSE 1 without proof
                self.residual += 1; self.unres += 1;
                if sw { self.wr(&[T_CLOSE, 2]); self.wr_unres(4); } break; } }
            if self.qmode { let l = self.path.len(); if esh > 0 { self.path[l - 1].cuts.push((256 + gi as u16, esh)); } else { self.path[l - 1].cuts.push((gi as u16, 0)); } }
            self.pieces += 1;
            if esh == 0 && !r1sel { let k = fkey(&g); if self.nk.insert(k) { self.trail2.push(k); } if self.known.insert(k) { self.trail.push(k); } }
            let old = std::mem::take(&mut viol); let was = old.len();
            for (i, (_, f)) in old.iter().enumerate() { if i == b { continue; } self.wlps += 1; if let Some(y) = self.radius_with(&cur, &fneg(f)) { viol.push((y[nv], *f)); } else if !self.prove(&cur, f) { viol.push((-1.0, *f)); } }
            // re-choose the witness for the remainder: CLOSE 2 followed by a fresh node on the same cell (existing grammar)
            if viol.len() >= self.o.re && was > viol.len() { if sw { self.wr(&[T_CLOSE, 2]); } self.solve2(cur, depth + 1, &pts, nrow); break; }
        }
        self.rows.truncate(m0);
    }
    fn point(&self, c: &[f64; K]) -> Vec<f64> {
        let mut v = Vec::new(); for i in 2..=self.n { v.push(1.0 / c[self.r(i) - 1]); } if !self.zp { for i in 2..=self.n { v.push(c[self.y(i) - 1] / c[self.r(i) - 1]); } } v.push(c[self.nv]); v
    }
}

#[derive(Clone)]
struct Cfg { n: usize, d: f64, zp: bool, nv: usize, wins: Vec<(i64, f64, f64)>, rootf: Vec<Form>, icl: u32, rmin: f64, tol: f64, tlim: f64, budget: u64, stop: bool, wtry: usize, wtry2: usize, docert: bool, nostream: bool, args: String }

#[derive(Clone, Copy)] struct Opt { sel: u32, pw: f64, ord: u32, scr: usize, kc: f64, look: usize, sub: bool, re: usize, fast: bool, fast2: bool, rf: u32, lkr: f64, lkv: usize }
impl Opt { const D: Opt = Opt { sel: 0, pw: 3.0, ord: 0, scr: 10000, kc: 0.0, look: 0, sub: false, re: 99, fast: false, fast2: false, rf: 24, lkr: 9.0, lkv: 99 }; }
static WT: std::sync::OnceLock<[f64; MV]> = std::sync::OnceLock::new();
static OPT: std::sync::OnceLock<Opt> = std::sync::OnceLock::new();
impl Eng {
    // is there one candidate witness (from the centre of this cell) with no violated facet?  leaves self.known as it was
    fn closed(&mut self, lp: &Lp, pts: &[[f64; K]], from: usize) -> bool {
        let c = lp.y; let r = c[self.nv]; let nv = self.nv; let m1 = self.trail.len(); let mut res = false;
        let mut pp: Vec<[f64; K]> = pts.iter().filter(|x| self.inrows(&x[..].try_into().unwrap(), from)).cloned().collect();
        let cands = self.cands(&c); let mut tried = 0;
        'c: for (_, w, k, mi) in cands { let fs = self.facets(w, k, &mi); let mut v: Vec<usize> = Vec::new();
            for (i, g) in fs.iter().enumerate() { let mut nn = 0.0; for q in 1..=nv { nn += g[q] * g[q]; } if nn == 0.0 { if g[0] < 0.0 { continue 'c; } continue; }
                if feval(g, &c) / nn.sqrt() < r - 1e-9 || pp.iter().any(|x| feval(g, x) < -1e-9) { continue 'c; }
                if !self.known.contains(&fkey(g)) { v.push(i); } }
            tried += 1; if tried > self.wtry2 { break; }
            for i in v { self.wlps += 1; if let Some(y) = self.radius_with(lp, &fneg(&fs[i])) { pp.push(y); continue 'c; } let k = fkey(&fs[i]); if self.known.insert(k) { self.trail.push(k); } }
            res = true; break; }
        while self.trail.len() > m1 { let k = self.trail.pop().unwrap(); self.known.remove(&k); }
        res
    }
    // one-step lookahead among the `look` best witnesses: cost = sum over children that do not close at once of (kc + (r_i/r)^pw)
    fn lookahead(&mut self, lp: &Lp, top: Vec<(usize, Vec<Form>, Vec<(f64, Form)>)>, pts: &[[f64; K]]) -> Option<(usize, Vec<Form>, Vec<(f64, Form)>)> {
        let r = lp.y[self.nv]; let mut best: Option<(f64, (usize, Vec<Form>, Vec<(f64, Form)>))> = None;
        if top.len() == 1 || top[0].2.is_empty() { return top.into_iter().next(); }
        for (ci, fs, mut v) in top { let bc = best.as_ref().map(|b| b.0).unwrap_or(f64::INFINITY); let mut tot = 0.0; let m = self.rows.len(); let mut out = Vec::new();
            v.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
            for (_, g) in v { self.wlps += 1; let q = self.cut(lp, &fneg(&g));
                if let Some(q) = q { out.push((q.y[self.nv], g)); if tot < bc && !self.closed(&q, pts, m) { tot += self.o.kc + (q.y[self.nv] / r).powf(self.o.pw); } }
                self.rows.truncate(m); if tot >= bc { break; } }
            if tot < bc { let z = tot == 0.0; best = Some((tot, (ci, fs, out))); if z { break; } } }
        best.map(|b| b.1)
    }
    // witness selection with free lower bounds: a facet at distance dl < r from the centre is violated, and its child has inradius >= (r - dl)/2
    // sel=1: fewest violated facets; sel=2: smallest sum of (kc + (child radius / r)^pw)
    fn choose(&mut self, lp: &Lp, cands: &[(f64, usize, usize, [i64; NM])], banned: &[bool], pts: &mut Vec<[f64; K]>) -> Option<(usize, Vec<Form>, Vec<(f64, Form)>)> {
        let c = lp.y; let nv = self.nv; let r = c[nv]; let o = self.o; let cost = |x: f64| if o.sel == 1 { 1.0 } else { o.kc + (x / r).powf(o.pw) };
        let mut l: Vec<(f64, usize, Vec<Form>, Vec<(f64, u16)>)> = Vec::new();
        'c: for ci in 0..cands.len().min(o.scr) { if banned[ci] { continue; } let (_, w, k, mi) = cands[ci];
            let fs = self.facets(w, k, &mi); let mut v: Vec<(f64, u16)> = Vec::new(); let mut lb = 0.0;
            for (i, g) in fs.iter().enumerate() {
                let mut nn = 0.0; for q in 1..=nv { nn += g[q] * g[q]; } if nn == 0.0 { if g[0] < 0.0 { continue 'c; } continue; }
                let gc = feval(g, &c); if gc < 0.0 { continue 'c; }
                let dl = gc / nn.sqrt();
                if dl < r - 1e-9 { let h = 0.5 * (r - dl); lb += cost(h); v.push((h, i as u16)); continue; }
                if self.kn && self.known.contains(&fkey(g)) { continue; }
                if pts.iter().any(|x| feval(g, x) < -1e-9) { lb += cost(0.0); v.push((0.0, i as u16)); } else { v.push((-1.0, i as u16)); }
            }
            l.push((lb, ci, fs, v)); }
        l.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap().then(a.1.cmp(&b.1)));
        let mut best: Option<(f64, usize, Vec<Form>, Vec<(f64, Form)>)> = None; let mut tried = 0;
        for (lb, ci, fs, mut v) in l {
            let bc = best.as_ref().map(|b| b.0).unwrap_or(f64::INFINITY);
            if lb >= bc || tried >= self.wtry2 { break; } tried += 1;
            v.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
            let mut tot = lb; let mut out: Vec<(f64, Form)> = Vec::new(); let mut ok = true;
            for (h, i) in v { let g = fs[i as usize];
                if o.sel == 1 && h >= 0.0 { out.push((-1.0, g)); continue; }
                if h < 0.0 && pts.iter().rev().take(8).any(|x| feval(&g, x) < -1e-9) { tot += cost(0.0); if o.sel == 1 { out.push((-1.0, g)); if tot >= bc { ok = false; break; } continue; } else if tot >= bc { ok = false; break; } tot -= cost(0.0); }
                self.wlps += 1;
                match self.radius_with(lp, &fneg(&g)) {
                    Some(y) => { if h >= 0.0 { tot -= cost(h); } tot += cost(y[nv]); out.push((y[nv], g)); pts.push(y); if tot >= bc { ok = false; break; } }
                    None => { if h >= 0.0 { tot -= cost(h); } if self.kn { let k = fkey(&g); if self.known.insert(k) { self.trail.push(k); } } } } }
            if pts.len() > 64 { let d = pts.len() - 64; pts.drain(0..d); }
            if ok { let z = out.is_empty(); best = Some((tot, ci, fs, out)); if z { break; } } else { self.skipc += 1; }
        }
        best.map(|b| (b.1, b.2, b.3))
    }
}
fn build(cfg: &Cfg) -> (Eng, Lp) {
    let mut e = Eng { n: cfg.n, d: cfg.d, nv: cfg.nv, wins: cfg.wins.clone(), rows: Vec::new(), gb: Vec::new(), nodes: 0, bad: 0, lps: 0, pivs: 0, anomalies: 0, thin: 0, refac: 0, cold: 0,
        budget: cfg.budget, tlim: cfg.tlim, start: Instant::now(), trunc: false, bhit: false, abort: false, wlps: 0, maxrows: 0, first_bad: None, first_unres: None, stop: cfg.stop, maxdepth: 0,
        wtry: cfg.wtry, hist: [0; 16], zp: cfg.zp, mm: true, subs: false, sb: 2.0, leaves: 0, pieces: 0, unres: 0, rmin: cfg.rmin, kmin: 1, score: 2, wl: [0; 40], kl: [0; 9],
        wtry2: cfg.wtry2, skipc: 0, newpts: Vec::new(), known: HashSet::default(), trail: Vec::new(), khit: 0, nk: HashSet::default(), trail2: Vec::new(), ncert: 0, ncert0: 0,
        want: false, cert: None, docert: cfg.docert, calive: 0, cnone: 0, cc0: 0, cok1: 0, cok2: 0, cok3: 0, cfail: 0, cdmax: 0, inexact: 0, icl: cfg.icl, tol: cfg.tol, cl: [0; 8],
        unproved: 0, rgraft: 0, rfixed: 0, rnodes: 0, rnull: 0, rnocover: 0, rbad: 0, tiny: 0, residual: 0, xtrue: 0, xfalse: 0, xempty: 0, xunk: 0, ban: Vec::new(), cempty: 0, fdepth: 0, forced: 0, hardfail: 0, qmode: false, path: Vec::new(), newitems: Vec::new(), sbuf: Vec::new(), sw: None, sbytes: 0, shash: FNV0, nitems: 0, uthin: 0, qd: 0, wt: { let mut w = [1.0; MV]; if let Some(x) = WT.get() { w = *x; } w }, o: *OPT.get().unwrap_or(&Opt::D), nrootrows: 0, kn: true };
    for f in &cfg.rootf { e.push(f); }
    e.nrootrows = e.rows.len();
    let mut lp = Lp { ids: [0; K], binv: [[0.0; K]; K], lam: [0.0; K], y: [0.0; K], piv: 0 };
    e.cold(&mut lp); e.cold = 0;
    let alive = e.lp_solve(&mut lp);
    assert!(alive, "empty root");
    (e, lp)
}

fn parse_cfg(args: &[String]) -> Cfg {
    let get = |k: &str, dflt: &str| -> String { let p = format!("{}=", k); for a in args { if a.starts_with(&p) { return a[p.len()..].to_string(); } } dflt.to_string() };
    { let il = get("il", ""); let mut v = Vec::new(); if !il.is_empty() { for part in il.split(';') { let mut it = part.split(','); let f: usize = it.next().unwrap().parse().unwrap(); let es: Vec<(i64, i64)> = it.map(|e| { let mut q = e.split(':'); (q.next().unwrap().parse().unwrap(), q.next().unwrap().parse().unwrap()) }).collect(); v.push((f, es)); } } IL.set(v).ok(); }
    let n: usize = get("n", "5").parse().unwrap(); let d: f64 = get("D", "8").parse().unwrap();
    assert!(d == 9.0, "D=9 port: level 1/9 only");
    let zp = get("zp", "0") == "1";
    let nv = if zp { n - 1 } else { 2 * (n - 1) }; assert!(nv <= MV);
    let wins: Vec<(i64, f64, f64)> = get("wins", "1:0,2:0,3:0,4:0,5:0").split(',').map(|s| { let mut it = s.split(':'); let j: i64 = it.next().unwrap().parse().unwrap(); let ks = it.next().unwrap();
        if ks.contains('~') { let mut t = ks.split('~'); let (a, b) = frac(t.next().unwrap()); let (c, e) = frac(t.next().unwrap()); (j, a / b, c / e) } else { let (a, b) = frac(ks); (j, a / b + 1.0 / d, a / b + 1.0 - 1.0 / d) } }).collect();
    // root rows in the order of pcv11.rs
    let r = |i: usize| 1 + i - 2; let yv = |i: usize| 1 + n - 1 + i - 2;
    let mut rootf: Vec<Form> = Vec::new();
    for v in 0..nv { let mut f = zf(); f[1 + v] = 1.0; rootf.push(f); let mut f = zf(); f[0] = 1.0; f[1 + v] = -1.0; rootf.push(f); }
    for i in 3..=n { let mut f = zf(); f[r(i - 1)] = 1.0; f[r(i)] = -1.0; rootf.push(f); }
    if !zp { for i in 2..=n { let mut f = zf(); f[r(i)] = 1.0; f[yv(i)] = -1.0; rootf.push(f); } }
    let w2 = get("w2max", ""); if !w2.is_empty() { let (a, b) = frac(&w2); let mut f = zf(); f[r(2)] = a; f[0] = -b; rootf.push(f); }
    let w2m = get("w2min", ""); if !w2m.is_empty() { let (a, b) = frac(&w2m); let mut f = zf(); f[r(2)] = -a; f[0] = b; rootf.push(f); }
    let caps = get("caps", ""); if !caps.is_empty() { for (idx, s) in caps.split(',').enumerate() { let i = idx + 3; if i > n { break; } if s == "-" { continue; } let (a, b) = frac(s); let mut f = zf(); f[r(i)] = a; f[r(i - 1)] = -b; rootf.push(f); } }
    let lows = get("lows", ""); if !lows.is_empty() { for (idx, s) in lows.split(',').enumerate() { let i = idx + 3; if i > n || s == "-" { continue; } let (a, b) = frac(s); let mut f = zf(); f[r(i)] = -a; f[r(i - 1)] = b; rootf.push(f); } }
    // extra root rows (integer coefficients, scaled 1): "xrow=c0:c1:...:cnv" meaning c0 + sum c_v x_v >= 0
    for a in args { if a.starts_with("xrow=") { let mut f = zf(); for (q, t) in a[5..].split(':').enumerate() { let (x, y) = frac(t); f[q] = x / y; } rootf.push(f); } }
    Cfg { n, d, zp, nv, wins, rootf, icl: get("icl", "0").parse().unwrap(), rmin: get("rmin", "1e-7").parse().unwrap(), tol: get("tol", "1e-9").parse().unwrap(), tlim: get("tlim", "1e12").parse().unwrap(),
        budget: get("nb", "18446744073709551615").parse().unwrap(), stop: get("stop", "0") == "1", wtry: get("wtry", "8").parse().unwrap(), wtry2: get("wtry2", "8").parse().unwrap(), docert: get("cert", "0") == "1", nostream: get("nostream", "0") == "1", args: args[1..].join(" ") }
}

// rebuild the cell of an item (path) from the root; returns None if some cut is dead in f64
fn replay(e: &mut Eng, mut lp: Lp, path: &[Seg]) -> Option<Lp> {
    for s in path {
        let (w, mi) = e.dec_wit(&s.enter); let fs = e.facets(w, 0, &mi);
        for &(c, ev) in &s.cuts { if c >= 256 { let mut f = fs[c as usize - 256]; f[0] -= ev as f64 / SCR; lp = e.cut(&lp, &f)?; } else { lp = e.cut(&lp, &fs[c as usize])?; } }
        if s.fin >= 1000 { let mut f = fneg(&fs[s.fin as usize - 1000]); f[0] += s.fine as f64 / SCR; lp = e.cut(&lp, &f)?; } else if s.fin > 0 { lp = e.cut(&lp, &fneg(&fs[s.fin as usize - 1]))?; }
    }
    Some(lp)
}
fn parse_path(b: &[u8]) -> Vec<Seg> {
    let mut p = 0usize; let n = get_u(b, &mut p) as usize; let mut v = Vec::new();
    for _ in 0..n { let l = get_u(b, &mut p) as usize; let enter = b[p..p + l].to_vec(); p += l; let nc = get_u(b, &mut p) as usize; let mut cuts = Vec::new(); for _ in 0..nc { let c = get_u(b, &mut p) as u16; let ev = if c >= 256 { get_u(b, &mut p) } else { 0 }; cuts.push((c, ev)); } let fin = get_u(b, &mut p) as u16; let fine = if fin >= 1000 { get_u(b, &mut p) } else { 0 }; v.push(Seg { enter, cuts, fin, fine }); }
    v
}

fn write_hdr(cfg: &Cfg, path: &str) {
    let mut s = String::new();
    s += "N6CERT 1\n"; s += &format!("args {}\n", cfg.args); { let id = cfg.args.split(' ').find(|t| t.starts_with("id=")).map(|t| t[3..].to_string()).unwrap_or("adhoc".to_string()); s += &format!("id {}\n", id); }
    s += &format!("mode {}\nn {}\nnv {}\nscale 9\n", if cfg.zp { "unit" } else { "phase" }, cfg.n, cfg.nv);
    for w in &cfg.wins { s += &format!("win {} {} {}\n", w.0, (w.1 * 9.0).round() as i64, (w.2 * 9.0).round() as i64); }
    for f in &cfg.rootf { s += "root"; for i in 0..=cfg.nv { let x = f[i] * SC; assert!((x - x.round()).abs() < 1e-9, "root row not integral at scale 9"); s += &format!(" {}", x.round() as i64); } s += "\n"; }
    for lid in 0..nlists() { let (f, l) = clist(lid); s += &format!("list {} {}", lid, f); for (j, k) in l { s += &format!(" {}:{}", j, k); } s += "\n"; }
    s += &format!("icl {}\n", cfg.icl);
    std::fs::write(path, s).unwrap();
}

fn summary(e: &Eng, secs: f64) -> String {
    format!("n6c {} nodes={} leaves={} pieces={} bad={} unres={} lps={} secs={:.3} nodes_per_s={:.0} maxrows={} maxdepth={} thin={} anomalies={} hist={:?} | ncert={} ncert0={} cert_round={} cert_smallden={} cert_fail={} cert_alive={} cert_none={} cert_c0={} dmax={} unproved={} inexact_rows={} items={} stream_bytes={} stream_hash={:016x} forced={} hardfail={} exact_rung={} empty_rung={} x_true={} x_false={} x_empty={} x_unknown={} residual={} tiny_nodes={}",
        if e.trunc { "TRUNCATED" } else { "COMPLETE" }, e.nodes, e.leaves, e.pieces, e.bad, e.unres, e.lps, secs, e.nodes as f64 / secs.max(1e-9), e.maxrows, e.maxdepth, e.thin, e.anomalies, e.hist,
        e.ncert, e.ncert0, e.cok1, e.cok2, e.cfail, e.calive, e.cnone, e.cc0, e.cdmax, e.unproved, e.inexact, e.nitems, e.sbytes, e.shash, e.forced, e.hardfail, e.cok3, e.cempty, e.xtrue, e.xfalse, e.xempty, e.xunk, e.residual, e.tiny)
}

struct Shared { q: VecDeque<u64>, running: usize, stop: bool }

fn read_done(dir: &str) -> HashSet<u64> {
    let mut s = HashSet::default();
    if let Ok(t) = std::fs::read_to_string(format!("{}/done.log", dir)) { for l in t.lines() { let f: Vec<&str> = l.split(' ').collect(); if f.len() >= 16 && f[0] != "seed" { if let Ok(id) = u64::from_str_radix(f[0], 16) { s.insert(id); } } } }
    s
}

fn process_item(cfg: &Cfg, dir: &str, id: u64, qb: u64, sh: &Arc<Mutex<Shared>>) -> String {
    let t0 = Instant::now();
    let bytes = std::fs::read(format!("{}/items/{:016x}.item", dir, id)).unwrap();
    let path = parse_path(&bytes);
    let mut c2 = cfg.clone(); c2.budget = qb;
    let (mut e, lp) = build(&c2);
    e.qmode = true; e.docert = cfg.docert;
    let tmp = format!("{}/pieces/{:016x}.tmp", dir, id);
    if !cfg.nostream { e.sw = Some(std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&tmp).unwrap())); }
    let mut replay_dead = 0u64;
    match replay(&mut e, lp, &path) {
        Some(lp2) => { e.nodes = 0; e.lps = 0; e.path = path.clone(); e.solve2(lp2, 0, &[], 0); }
        None => { replay_dead = 1; e.wr_unres(3); }
    }
    if let Some(w) = e.sw.as_mut() { w.flush().unwrap(); } e.sw = None;
    let (sb, sh_) = (e.sbytes, e.shash);
    if !(e.abort) && !cfg.nostream { std::fs::rename(&tmp, format!("{}/pieces/{:016x}.bin", dir, id)).unwrap(); }
    let split = !e.newitems.is_empty();
    {
        let mut g = sh.lock().unwrap();
        let mut ql = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/queue.log", dir)).unwrap();
        for (nid, b) in e.newitems.iter() {
            let pth = format!("{}/items/{:016x}.item", dir, nid);
            if !std::path::Path::new(&pth).exists() { std::fs::write(&pth, b).unwrap(); writeln!(ql, "{:016x}", nid).unwrap(); g.q.push_back(*nid); }
        }
        if e.bad > 0 { let mut f = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/bad.txt", dir)).unwrap(); writeln!(f, "item {:016x} first_bad {:?}", id, e.first_bad).unwrap(); if cfg.stop { g.stop = true; } }
    }
    if R1MODE.load(RX) >= 4 { sh_report(&format!("{:016x}", id), e.nodes); }
    if R1MODE.load(RX) == 7 { pc_report(&format!("{:016x}", id), e.nodes); }
    if R1MODE.load(RX) == 9 { rz_report(&format!("{:016x}", id), e.nodes); }
    if R1MODE.load(RX) == 10 { e.argmax_root(&format!("{:016x}", id)); }
    if R1MODE.load(RX) == 11 { e.argmax_lp(&format!("{:016x}", id), dir); }
    if R1MODE.load(RX) == 3 { r3_report(&format!("{:016x} nodes={} secs={:.1}", id, e.nodes, t0.elapsed().as_secs_f64())); }
    if R1MODE.load(RX) > 0 { r1_report(&format!("{:016x} nodes={} leaves={} secs={:.1}", id, e.nodes, e.leaves, t0.elapsed().as_secs_f64())); }
    format!("{:016x} {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:.1} {}", id, if split { "split" } else { "done" }, e.nodes, e.leaves, e.lps, e.ncert, e.cok1 + e.cok2, e.cfail, e.unproved, e.bad, e.unres + replay_dead + e.anomalies, sb, e.cdmax, sh_, t0.elapsed().as_secs_f64(), e.newitems.len())
}

fn run_queue(cfg: Cfg, dir: String, thr: usize, seedn: u64, qb: u64, wall: f64) {
    let t_start = Instant::now();
    std::fs::create_dir_all(format!("{}/items", dir)).unwrap(); std::fs::create_dir_all(format!("{}/pieces", dir)).unwrap();
    if !std::path::Path::new(&format!("{}/hdr.txt", dir)).exists() { write_hdr(&cfg, &format!("{}/hdr.txt", dir)); }
    let mut dl = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/done.log", dir)).unwrap();
    if !std::path::Path::new(&format!("{}/seed.done", dir)).exists() {
        let mut c2 = cfg.clone(); c2.budget = seedn;
        let (mut e, lp) = build(&c2); e.qmode = true; e.docert = cfg.docert;
        if !cfg.nostream { e.sw = Some(std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(format!("{}/seed.bin", dir)).unwrap())); }
        let t0 = Instant::now(); e.solve2(lp, 0, &[], 0);
        if let Some(w) = e.sw.as_mut() { w.flush().unwrap(); } e.sw = None;
        let mut ql = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/queue.log", dir)).unwrap();
        for (nid, b) in e.newitems.iter() { let pth = format!("{}/items/{:016x}.item", dir, nid); if !std::path::Path::new(&pth).exists() { std::fs::write(&pth, b).unwrap(); writeln!(ql, "{:016x}", nid).unwrap(); } }
        writeln!(dl, "seed {} {} {} {} {} {} {} {} {} {} {} {} {:016x} {:.1} {}", if e.newitems.is_empty() { "done" } else { "split" }, e.nodes, e.leaves, e.lps, e.ncert, e.cok1 + e.cok2, e.cfail, e.unproved, e.bad, e.unres + e.anomalies, e.sbytes, e.cdmax, e.shash, t0.elapsed().as_secs_f64(), e.newitems.len()).unwrap();
        dl.flush().unwrap();
        if e.bad > 0 { let mut f = std::fs::OpenOptions::new().append(true).create(true).open(format!("{}/bad.txt", dir)).unwrap(); writeln!(f, "seed first_bad {:?}", e.first_bad).unwrap(); }
        std::fs::write(format!("{}/seed.done", dir), "1").unwrap();
        println!("seed: {}", summary(&e, t0.elapsed().as_secs_f64()));
    }
    // queue = queue.log order minus done
    let done = read_done(&dir);
    let mut q = VecDeque::new();
    if let Ok(t) = std::fs::read_to_string(format!("{}/queue.log", dir)) { for l in t.lines() { if let Ok(id) = u64::from_str_radix(l.trim(), 16) { if !done.contains(&id) { q.push_back(id); } } } }
    println!("queue: {} open items, {} done", q.len(), done.len()); 
    let sh = Arc::new(Mutex::new(Shared { q, running: 0, stop: false }));
    let dlm = Arc::new(Mutex::new(dl));
    let mut hs = Vec::new();
    for _ in 0..thr {
        let (sh, dlm, cfg, dir, t_start) = (sh.clone(), dlm.clone(), cfg.clone(), dir.clone(), t_start);
        hs.push(std::thread::Builder::new().stack_size(512 << 20).spawn(move || {
            loop {
                if std::path::Path::new(&format!("{}/STOP", dir)).exists() || t_start.elapsed().as_secs_f64() > wall { break; }
                let id = { let mut g = sh.lock().unwrap(); if g.stop { break; } match g.q.pop_front() { Some(id) => { g.running += 1; Some(id) }, None => { if g.running == 0 { break; } None } } };
                match id {
                    None => std::thread::sleep(std::time::Duration::from_millis(200)),
                    Some(id) => {
                        let line = process_item(&cfg, &dir, id, qb, &sh);
                        { let mut d = dlm.lock().unwrap(); writeln!(d, "{}", line).unwrap(); d.flush().unwrap(); }
                        sh.lock().unwrap().running -= 1;
                    }
                }
            }
        }).unwrap());
    }
    for h in hs { h.join().unwrap(); }
    let g = sh.lock().unwrap();
    println!("queue finished: open items left {}, stop flag {}", g.q.len(), g.stop);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let get = |k: &str, dflt: &str| -> String { let p = format!("{}=", k); for a in &args { if a.starts_with(&p) { return a[p.len()..].to_string(); } } dflt.to_string() };
    let gf = |k: &str, d: f64| -> f64 { let s = get(k, ""); if s.is_empty() { d } else { s.parse().unwrap() } };
    { let t = get("wt", ""); if !t.is_empty() { let mut w = [1.0; MV]; for (i, x) in t.split(',').enumerate() { w[i] = x.parse().unwrap(); } WT.set(w).ok(); } }
    { let a: Vec<String> = std::env::args().collect(); if a.iter().any(|x| x == "sc3=1") { SC3.store(1, std::sync::atomic::Ordering::Relaxed); } }
    OPT.set(Opt { sel: gf("sel", 0.0) as u32, pw: gf("pw", 3.0), ord: gf("ord", 0.0) as u32, scr: gf("scr", 1e4) as usize, kc: gf("kc", 0.0), look: gf("look", 0.0) as usize, sub: gf("sub", 0.0) > 0.0, re: gf("re", 99.0) as usize, fast: gf("fast", 0.0) > 0.0, fast2: gf("fast", 0.0) > 1.0, rf: gf("rf", 24.0) as u32, lkr: gf("lkr", 9.0), lkv: gf("lkv", 99.0) as usize }).ok();
    let cfg = parse_cfg(&args);
    let rf = get("resfix", ""); if !rf.is_empty() { let ids: Vec<u64> = rf.split(',').filter(|x| !x.is_empty()).map(|x| u64::from_str_radix(x, 16).unwrap()).collect(); resfix(&cfg, &get("dir", ""), &ids); return; }
    SAMP.store(get("samp","0").parse().unwrap(), std::sync::atomic::Ordering::Relaxed);
    R1MODE.store(get("r1","0").parse().unwrap(), RX); R1REF.store(get("r1ref","10").parse().unwrap(), RX); R1CAP.store(get("r1cap","400").parse().unwrap(), RX); R1MIN.store(get("r1min","0").parse().unwrap(), RX); R1DBG.store(get("r1dbg","0").parse().unwrap(), RX); R3BIAS.store(get("r3bias","0").parse().unwrap(), RX); R2NR.store(get("r2nr","6").parse().unwrap(), RX); R1DUMP.store(get("r1dump","0").parse().unwrap(), RX); R1E.store(get("r1e","0").parse().unwrap(), RX); R1RS.store(get("r1rs","0").parse().unwrap(), RX); R2NY.store(get("r2ny","16").parse().unwrap(), RX); R1WY.store(get("r1wy","200").parse().unwrap(), RX); R1TAU.store(get("r1tau","20").parse().unwrap(), RX); PCCAP.store(get("pccap","300").parse().unwrap(), RX); PCTOP.store(get("pctop","6").parse().unwrap(), RX); PCPRE.store(get("pcpre","1").parse().unwrap(), RX); PCLOG.store(get("pclog","1").parse().unwrap(), RX); PCFAIL.store(get("pcfail","0").parse().unwrap(), RX); PCGROW.store(get("pcgrow","0").parse().unwrap(), RX); PCDUMP.store(get("pcdump","0").parse().unwrap(), RX); RZLOG.store(get("rzlog","0").parse().unwrap(), RX); AMEP.store(get("amep","400").parse().unwrap(), RX); AMNS.store(get("amns","6").parse().unwrap(), RX); AMGAM.store(get("amgam","0").parse().unwrap(), RX); AMROUNDS.store(get("amrounds","40").parse().unwrap(), RX); AMADD.store(get("amadd","12").parse().unwrap(), RX); AMRELAB.store(get("amrelab","0").parse().unwrap(), RX); AMINT.store(get("amint","0").parse().unwrap(), RX); AMOUTER.store(get("amouter","1").parse().unwrap(), RX);
    { let df = get("dec", ""); if !df.is_empty() { let mut m = std::collections::HashMap::new(); for l in std::fs::read_to_string(&df).unwrap().lines() { let mut it = l.split_whitespace(); if let (Some(k), Some(v)) = (it.next(), it.next()) { m.insert(u64::from_str_radix(k, 16).unwrap(), if v == "R" { 1u8 } else if v == "S" { 2u8 } else { 0u8 }); } } DECG.set(m).ok(); } }
    FAM_DBG.store(get("famdbg","0").parse().unwrap(), RX);
    TAMPER.store(get("tamper","0").parse().unwrap(), RX);
    NOCUT.store(get("nocut","0").parse().unwrap(), RX); MINPN.store(get("minpn","2").parse().unwrap(), RX);
    DMAX.store(get("dmax","64").parse().unwrap(), RX);
    FAM_W2.store(get("famw2","64").parse().unwrap(), RX);
    CCL.store(get("ccl","0").parse().unwrap(), std::sync::atomic::Ordering::Relaxed); CTRY.store(get("ctry","4").parse().unwrap(), std::sync::atomic::Ordering::Relaxed); CBASE.store(get("cbase","100000").parse().unwrap(), std::sync::atomic::Ordering::Relaxed);
    let gd = get("geom", ""); if !gd.is_empty() { geom(&cfg, &gd); return; }
    let itf = get("item", ""); if !itf.is_empty() { item_mode(&cfg, &itf); return; }
    let out = get("out", "");
    if !out.is_empty() { run_queue(cfg, out, get("thr", "1").parse().unwrap(), get("seedn", "20000").parse().unwrap(), get("qb", "2000000").parse().unwrap(), get("wall", "1e12").parse().unwrap()); return; }
    let (mut e, lp) = build(&cfg);
    let tree = get("tree", "");
    if !tree.is_empty() { std::fs::create_dir_all(&tree).unwrap(); e.sw = Some(std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(format!("{}/seed.bin", tree)).unwrap())); write_hdr(&cfg, &format!("{}/hdr.txt", tree)); }
    e.solve2(lp, 0, &[], 0);
    if let Some(w) = e.sw.as_mut() { w.flush().unwrap(); }
    if !tree.is_empty() { let mut dl = std::fs::File::create(format!("{}/done.log", tree)).unwrap(); writeln!(dl, "seed done {} {} {} {} {} {} {} {} {} {} {} {:016x} {:.1} 0", e.nodes, e.leaves, e.lps, e.ncert, e.cok1 + e.cok2, e.cfail, e.unproved, e.bad, e.unres + e.anomalies, e.sbytes, e.cdmax, e.shash, e.start.elapsed().as_secs_f64()).unwrap(); }
    let secs = e.start.elapsed().as_secs_f64();
    println!("{}", summary(&e, secs));
    if let Some(v) = &e.first_bad { println!("first_bad(z,X..,inradius)={:?}", v); }
    if let Some(v) = &e.first_unres { println!("first_unres={:?}", v); }
}
// ---- residual solver (DESIGN_THIN 2.4): re-search every UNRES cell of a closed piece in exact mode and graft the result in place ----
impl Eng {
    fn wit_len(&self, b: &[u8]) -> usize {
        let mut p = 0usize; let kind = b[p]; p += 1;
        if kind == 3 { let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1; get_u(b, &mut p); get_u(b, &mut p); get_i(b, &mut p); for _ in 0..l.len() * k { get_i(b, &mut p); } }
        else if kind == 2 { let lid = get_u(b, &mut p) as usize; let (f, l) = clist(lid); let k = self.n - f - 1; get_u(b, &mut p); get_u(b, &mut p); for _ in 0..l.len() * k { get_i(b, &mut p); } }
        else { get_u(b, &mut p); let mask = get_u(b, &mut p); get_u(b, &mut p); for i in 2..=self.n { if (mask >> (i - 2)) & 1 == 1 { get_i(b, &mut p); } } }
        p
    }
    fn rows_int(&self) -> Vec<Vec<i128>> { let nv = self.nv; self.rows.iter().map(|r| r.ir[..=nv].iter().map(|&x| x as i128).collect()).collect() }
    fn form_int(&self, g: &Form) -> Option<Vec<i128>> { let mut v = Vec::new(); for i in 0..=self.nv { let x = g[i] * SCR; let r = x.round(); if (x - r).abs() > 1e-9 { return None; } v.push(r as i128); } Some(v) }
    fn shifted(f: &Form, e: u64) -> Form { let mut h = *f; h[0] -= e as f64 / SCR; h }
    /// rows-only replay of an item path (no f64 LP, so thin cells are fine)
    fn rreplay(&mut self, path: &[Seg]) {
        for s in path {
            let (w, mi) = self.dec_wit(&s.enter); let fs = self.facets(w, 0, &mi);
            for &(c, ev) in &s.cuts { if c >= 256 { let h = Eng::shifted(&fs[c as usize - 256], ev); self.push(&h); } else { self.push(&fs[c as usize]); } }
            if s.fin >= 1000 { let h = Eng::shifted(&fs[s.fin as usize - 1000], s.fine); self.push(&fneg(&h)); } else if s.fin > 0 { self.push(&fneg(&fs[s.fin as usize - 1])); }
        }
    }
    /// copy one node (or ITEM / UNRES) of a piece stream, tracking the cell rows; UNRES records are replaced by an exact-mode subtree
    fn rwalk(&mut self, b: &[u8], p: &mut usize, out: &mut Vec<u8>) {
        let tag = b[*p];
        match tag {
            4 => { out.extend_from_slice(&b[*p..*p + 9]); *p += 9; }
            7 => { *p += 1 + 8 * self.nv; self.rgraft += 1; let ok = self.rnode(out, 0); eprintln!("BADCELL rnode -> {}", ok); if ok { self.rfixed += 1; } }
            6 => { *p += 2; self.rgraft += 1; let ok = self.rnode(out, 0); if ok { self.rfixed += 1; } }
            1 => {
                let l = self.wit_len(&b[*p + 1..]); let enter = b[*p + 1..*p + 1 + l].to_vec(); out.extend_from_slice(&b[*p..*p + 1 + l]); *p += 1 + l;
                let (w, mi) = self.dec_wit(&enter); let fs = self.facets(w, 0, &mi);
                let m0 = self.rows.len();
                loop {
                    let t = b[*p];
                    match t {
                        2 => { let idx = b[*p + 1] as usize; out.extend_from_slice(&b[*p..*p + 2]); *p += 2; let m1 = self.rows.len(); self.push(&fneg(&fs[idx])); self.rwalk(b, p, out); self.rows.truncate(m1); self.push(&fs[idx]); }
                        8 | 11 => { let idx = b[*p + 1] as usize; let st = *p; *p += 2; let e = if t == 8 { 1 } else { get_u(b, p) }; out.extend_from_slice(&b[st..*p]);
                            let h = Eng::shifted(&fs[idx], e); let m1 = self.rows.len(); self.push(&fneg(&h)); self.rwalk(b, p, out); self.rows.truncate(m1); self.push(&h); }
                        5 => { let idx = b[*p + 1] as usize; out.extend_from_slice(&b[*p..*p + 2]); *p += 2; self.push(&fs[idx]); }
                        3 => { let flag = b[*p + 1]; out.extend_from_slice(&b[*p..*p + 2]); *p += 2; if flag == 2 { self.rwalk(b, p, out); } self.rows.truncate(m0); return; }
                        _ => panic!("rwalk: unexpected tag {} inside node", t),
                    }
                }
            }
            _ => panic!("rwalk: unexpected tag {}", tag),
        }
    }
    /// exact-mode search of the cell given by self.rows; writes one node; false = gave up (UNRES written)
    fn rnode(&mut self, out: &mut Vec<u8>, depth: u32) -> bool {
        let nv = self.nv;
        if depth > 40 { { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; }
        self.rnodes += 1;
        let rv = self.rows_int();
        // exact interior point: maximise t subject to row_i(x) >= w_i t  (w_i = L1 norm of the linear part), t in [0,1]
        let mut r2: Vec<Vec<i128>> = Vec::new();
        for r in &rv { let mut x = vec![0i128; nv + 2]; for k in 0..=nv { x[k] = r[k]; } let w: i128 = (1..=nv).map(|k| r[k].abs()).sum(); x[nv + 1] = -w; r2.push(x); }
        let mut gt = vec![0i128; nv + 2]; gt[nv + 1] = -1;
        let (p, tq): (Vec<num_rational::BigRational>, num_rational::BigRational) = match exact7::argmin(&r2, &gt, nv + 1) {
            Some((phi, x)) => (x[..nv].to_vec(), -phi),
            None => {
                if exact7::is_empty(&rv, nv) { // empty cell: any witness; every fact holds by the emptiness certificate
                    let c = [0.0f64; K]; let cands = self.cands(&c);
                    if let Some(&(_, w, _, mi)) = cands.first() { let mut e = vec![T_ENTER]; self.enc_wit(w, &mi, &mut e); out.extend_from_slice(&e); out.extend_from_slice(&[T_CLOSE, 0]); return true; }
                }
                { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; }
        };
        if !num_traits::Signed::is_positive(&tq) { self.rnull += 1; { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; } // no interior (null cell): not handled
        let mut c = [0.0f64; K]; for v in 0..nv { c[v] = exact7::qf(&p[v]); } c[nv] = exact7::qf(&tq);
        let cands = self.cands(&c);
        if cands.is_empty() { self.rbad += 1; eprintln!("RESBAD exact point {:?}", p.iter().map(|q| q.to_string()).collect::<Vec<_>>()); { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; }
        // choose the witness covering p exactly with the fewest facets not provable on the cell
        let mut best: Option<(usize, Vec<Form>, Vec<usize>)> = None;
        for (ci, &(_, w, k, mi)) in cands.iter().enumerate().take(24) {
            let fs = self.facets(w, k, &mi);
            let mut okp = true; let mut gi = Vec::new();
            for g in &fs { match self.form_int(g) { Some(gv) => { if num_traits::Signed::is_negative(&exact7::eval(&gv, &p, nv)) { okp = false; break; } gi.push(gv); } None => { okp = false; break; } } }
            if !okp { continue; }
            let mut bad = Vec::new();
            for (i, gv) in gi.iter().enumerate() { if gv[1..].iter().all(|&x| x == 0) { continue; } if !matches!(exact7::decide(&rv, gv, nv, &[]), exact7::Fx::True | exact7::Fx::Empty) { bad.push(i); } }
            let better = match &best { None => true, Some(b) => bad.len() < b.2.len() };
            if better { let z = bad.is_empty(); best = Some((ci, fs, bad)); if z { break; } }
        }
        let (ci, fs, bad) = match best { Some(b) => b, None => { self.rnocover += 1; { self.tiny += 0; RUNRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); out.extend_from_slice(&[T_UNRES, 4]); } return false; } };
        let (_, w, _, mi) = cands[ci];
        let mut e = vec![T_ENTER]; self.enc_wit(w, &mi, &mut e); out.extend_from_slice(&e);
        let m0 = self.rows.len(); let mut ok = true;
        for &i in &bad {
            let g = fs[i]; let gv = self.form_int(&g).unwrap();
            if matches!(exact7::decide(&self.rows_int(), &gv, nv, &[]), exact7::Fx::True | exact7::Fx::Empty) { continue; }
            out.extend_from_slice(&[T_CHILD, i as u8]);
            let m1 = self.rows.len(); self.push(&fneg(&g)); if !self.rnode(out, depth + 1) { ok = false; } self.rows.truncate(m1); self.push(&g);
        }
        out.extend_from_slice(&[T_CLOSE, 0]);
        self.rows.truncate(m0);
        ok
    }
}

/// resfix mode: for every listed closed item (or the seed, id 0), rebuild its cell from the root + path, walk its piece and replace each UNRES
/// by an exact-mode subtree; writes pieces/<id>.bin.res and prints a done.log replacement line (bytes, hash, remaining unres).
fn resfix(cfg: &Cfg, dir: &str, ids: &[u64]) {
    for &id in ids {
        RUNRES.store(0, std::sync::atomic::Ordering::Relaxed); let (mut e, _lp) = build(cfg); e.docert = true;
        let path = if id == 0 { Vec::new() } else { parse_path(&std::fs::read(format!("{}/items/{:016x}.item", dir, id)).unwrap()) };
        e.rreplay(&path);
        let src = if id == 0 { format!("{}/seed.bin", dir) } else { format!("{}/pieces/{:016x}.bin", dir, id) };
        let b = std::fs::read(&src).unwrap(); let mut p = 0usize; let mut out = Vec::new();
        while p < b.len() { e.rwalk(&b, &mut p, &mut out); }
        let rem = RUNRES.swap(0, std::sync::atomic::Ordering::Relaxed); // exact count: UNRES records written by rnode for this item (every original UNRES/BAD is replaced)
        std::fs::write(format!("{}.res", src), &out).unwrap();
        println!("RESFIX {:016x} grafts={} fixed={} exact_nodes={} null={} nocover={} badpts={} bytes {} -> {} hash {:016x} unres={}", id, e.rgraft, e.rfixed, e.rnodes, e.rnull, e.rnocover, e.rbad, b.len(), out.len(), fnv(FNV0, &out), rem);
    }
}

static RUNRES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
#[allow(dead_code)]
mod ex {
pub const NVMAX: usize = 12;
pub type F = [i128; NVMAX + 1];
pub fn zero() -> F { [0; NVMAX + 1] }
pub fn neg(a: &F) -> F { let mut c = zero(); for i in 0..=NVMAX { c[i] = -a[i]; } c }
pub fn lin_zero(a: &F) -> bool { a[1..].iter().all(|&x| x == 0) }
pub struct Lp { nv: usize, m: usize, t: Vec<Vec<f64>>, pub basis: Vec<usize>, flip: Vec<bool>, phi: f64, x: Vec<f64> }

pub fn solve_lp(rows: &[F], g: &F, nv: usize) -> Option<Lp> {
    let m = rows.len(); let nc = m + 2 * nv; // columns: lam_0..lam_m-1, u_0.., s_0..
    let mut t = vec![vec![0.0f64; nc + 1]; nv]; let mut flip = vec![false; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv {
        let rhs = -(g[1 + v] as f64);
        let fl = rhs < 0.0; flip[v] = fl; let sg = if fl { -1.0 } else { 1.0 };
        for i in 0..m { t[v][i] = sg * (-(rows[i][1 + v] as f64)); }
        t[v][m + v] = sg; t[v][m + nv + v] = -sg; t[v][nc] = sg * rhs;
        basis[v] = if fl { m + nv + v } else { m + v };
    }
    // costs (maximize): lam_i: -b_i ; u_v: -1 ; s_v: 0
    let mut cost = vec![0.0f64; nc]; for i in 0..m { cost[i] = -(rows[i][0] as f64); } for v in 0..nv { cost[m + v] = -1.0; }
    // reduced-cost row d_j = c_j - sum_r c_B(r) t[r][j]; objective value = g0 + sum_r c_B(r) rhs_r
    let mut d = vec![0.0f64; nc + 1];
    for j in 0..nc { let mut s = cost[j]; for r in 0..nv { s -= cost[basis[r]] * t[r][j]; } d[j] = s; }
    let mut obj = 0.0; for r in 0..nv { obj += cost[basis[r]] * t[r][nc]; } d[nc] = -obj;
    let mut it = 0usize;
    loop {
        it += 1; if it > 20000 { return None; }
        // entering: Dantzig, then Bland after 300 iterations
        let mut q = usize::MAX; let mut best = 1e-9;
        for j in 0..nc { if d[j] > best { q = j; best = d[j]; if it > 300 { break; } } }
        if q == usize::MAX { break; }
        let mut r = usize::MAX; let mut th = f64::INFINITY;
        for i in 0..nv { if t[i][q] > 1e-9 { let x = t[i][nc] / t[i][q]; if r == usize::MAX || x < th - 1e-13 || (x <= th + 1e-13 && basis[i] < basis[r]) { th = x; r = i; } } }
        if r == usize::MAX { return None; } // unbounded: infeasible cell
        let piv = t[r][q]; for j in 0..=nc { t[r][j] /= piv; }
        for i in 0..nv { if i != r { let f = t[i][q]; if f != 0.0 { for j in 0..=nc { t[i][j] -= f * t[r][j]; } } } }
        let f = d[q]; for j in 0..=nc { d[j] -= f * t[r][j]; }
        basis[r] = q;
    }
    let phi = rows_g0(g) - d[nc];
    let x: Vec<f64> = (0..nv).map(|v| -d[m + nv + v]).collect();
    Some(Lp { nv, m, t, basis, flip, phi, x })
}
pub fn rows_g0(g: &F) -> f64 { g[0] as f64 }
pub fn check_identity(rows: &[F], g: &F, nv: usize, d: i128, mu: &[i128]) -> bool {
    // e = d*g - sum mu_i row_i ; need e0 + sum_v min(e_v,0) >= 0   (all arithmetic checked)
    let mut e = [0i128; NVMAX + 1];
    for t in 0..=nv { match d.checked_mul(g[t]) { Some(x) => e[t] = x, None => return false } }
    for (i, &m) in mu.iter().enumerate() { if m == 0 { continue; } for t in 0..=nv { let p = match m.checked_mul(rows[i][t]) { Some(x) => x, None => return false }; e[t] = match e[t].checked_sub(p) { Some(x) => x, None => return false }; } }
    let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo = match lo.checked_add(e[1 + v]) { Some(x) => x, None => return false }; } }
    lo >= 0
}
pub fn exact_solve(a: &Vec<Vec<i128>>, rhs: &Vec<i128>) -> Option<(Vec<i128>, i128)> {
    let n = a.len(); let mut m: Vec<Vec<i128>> = (0..n).map(|i| { let mut r = a[i].clone(); r.push(rhs[i]); r }).collect();
    let mut prev: i128 = 1; let mut sign = 1i128;
    for k in 0..n {
        if m[k][k] == 0 { let mut p = None; for i in k + 1..n { if m[i][k] != 0 { p = Some(i); break; } } match p { Some(i) => { m.swap(k, i); sign = -sign; } None => return None } }
        for i in k + 1..n { for j in k + 1..=n {
            let x = m[i][j].checked_mul(m[k][k])?.checked_sub(m[i][k].checked_mul(m[k][j])?)?; if x % prev != 0 { return None; } m[i][j] = x / prev; }
            m[i][k] = 0; }
        prev = m[k][k];
    }
    // back substitution in fractions over det = prev*sign : use rational with common denominator det
    let det = prev * sign; // determinant of A (up to the sign convention of swaps)
    // z_i = (rhs_i' - sum_{j>i} u_ij z_j) / u_ii ; carry numerators over det
    let mut z = vec![0i128; n]; // z_k = z[k]/det
    for i in (0..n).rev() {
        let mut s = m[i][n].checked_mul(det)?; for j in i + 1..n { s = s.checked_sub(m[i][j].checked_mul(z[j])?)?; }
        if s % m[i][i] != 0 { return None; } z[i] = s / m[i][i];
    }
    if det < 0 { for x in z.iter_mut() { *x = -*x; } return Some((z, -det)); }
    if det == 0 { return None; }
    Some((z, det))
}

pub fn prove_x(rows: &[F], g: &F, nv: usize) -> bool {
    // trivial: constant facet
    if lin_zero(g) { return g[0] >= 0; }
    // skip box rows (they are implied by the form of the check)
    let lp = match solve_lp(rows, g, nv) { Some(l) => l, None => return false };
    let m = lp.m;
    let mut lam = vec![0.0f64; m];
    let nc = m + 2 * nv; for r in 0..nv { let c = lp.basis[r]; if c < m { lam[c] = lp.t[r][nc].max(0.0); } }
    if lp.phi < -1e-6 * (1.0 + (g[0] as f64).abs()) { return false; }
    // stage a: rounding at 2^44
    let dd: i128 = 1i128 << 44;
    let mu: Vec<i128> = lam.iter().map(|&l| (l * 17592186044416.0).round() as i128).collect();
    if check_identity(rows, g, nv, dd, &mu) { return true; }
    // stage b: small common denominator
    for d in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = lam[i] * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok && check_identity(rows, g, nv, d, &mu) { return true; }
    }
    // stage c: exact solve of the final basis
    {
        let mut a = vec![vec![0i128; nv]; nv]; let mut rhs = vec![0i128; nv];
        for v in 0..nv { rhs[v] = if lp.flip[v] { g[1 + v] } else { -g[1 + v] }; }
        for (k, &c) in lp.basis.iter().enumerate() {
            for v in 0..nv { let sg: i128 = if lp.flip[v] { -1 } else { 1 };
                a[v][k] = if c < m { sg * (-rows[c][1 + v]) } else if c < m + nv { if c - m == v { sg } else { 0 } } else { if c - m - nv == v { -sg } else { 0 } }; }
        }
        if let Some((z, det)) = exact_solve(&a, &rhs) {
            if z.iter().all(|&x| x >= 0) {
                let mut mu = vec![0i128; m]; for (k, &c) in lp.basis.iter().enumerate() { if c < m { mu[c] = z[k]; } }
                if check_identity(rows, g, nv, det, &mu) { return true; }
            }
        }
    }
    false
}
pub fn refute(rows: &[F], g: &F, nv: usize) -> Option<String> {
    let l0 = solve_lp(rows, g, nv)?; if l0.phi >= 0.0 { return None; }
    let mut verts: Vec<Vec<f64>> = vec![l0.x.clone()];
    let mut sd: u64 = 88172645463325252;
    for _ in 0..(3 * nv + 6) {
        let mut f = zero(); for v in 0..nv { sd ^= sd << 13; sd ^= sd >> 7; sd ^= sd << 17; f[1 + v] = (sd % 2001) as i128 - 1000; }
        if let Some(l) = solve_lp(rows, &f, nv) { verts.push(l.x); }
    }
    let mut c = vec![0.0f64; nv]; for x in &verts { for v in 0..nv { c[v] += x[v] / verts.len() as f64; } }
    for &sh in &[6, 10, 14, 18, 22] {
        let t = 1.0 - 1.0 / (1u64 << sh) as f64;
        let p: Vec<i128> = (0..nv).map(|v| (((1.0 - t) * c[v] + t * l0.x[v]) * (1u64 << 50) as f64).round() as i128).collect();
        let ev = |r: &F| -> i128 { let mut s = r[0] << 50; for v in 0..nv { s += r[1 + v] * p[v]; } s };
        if rows.iter().all(|r| ev(r) >= 0) { let gv = ev(g); if gv < 0 { return Some(format!("REFUTED: exact point (denominator 2^50) satisfies all {} cell rows and g(p)*2^50 = {} < 0", rows.len(), gv)); } }
    }
    None
}
pub fn prove_empty(rows: &[F], nv: usize) -> bool {
    let m = rows.len(); let nc = m + 2 * nv;
    let mut t = vec![vec![0.0f64; nc + 1]; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv { for i in 0..m { t[v][i] = -(rows[i][1 + v] as f64); } t[v][m + v] = 1.0; t[v][m + nv + v] = -1.0; basis[v] = m + v; }
    let mut cost = vec![0.0f64; nc]; for i in 0..m { cost[i] = -(rows[i][0] as f64); } for v in 0..nv { cost[m + v] = -1.0; }
    let mut d = vec![0.0f64; nc + 1];
    for j in 0..nc { let mut s = cost[j]; for r in 0..nv { s -= cost[basis[r]] * t[r][j]; } d[j] = s; }
    let mut it = 0usize;
    let ray: Vec<f64>;
    loop {
        it += 1; if it > 20000 { return false; }
        let mut q = usize::MAX; let mut best = 1e-9;
        for j in 0..nc { if d[j] > best { q = j; best = d[j]; if it > 300 { break; } } }
        if q == usize::MAX { return false; } // bounded: no certificate from this LP
        let mut r = usize::MAX; let mut th = f64::INFINITY;
        for i in 0..nv { if t[i][q] > 1e-9 { let x = t[i][nc] / t[i][q]; if r == usize::MAX || x < th - 1e-13 || (x <= th + 1e-13 && basis[i] < basis[r]) { th = x; r = i; } } }
        if r == usize::MAX { // unbounded ray: entering q, basics decrease by t[i][q]
            let mut lam = vec![0.0f64; m]; if q < m { lam[q] = 1.0; }
            for i in 0..nv { if basis[i] < m { lam[basis[i]] = (-t[i][q]).max(0.0); } }
            ray = lam; break;
        }
        let piv = t[r][q]; for j in 0..=nc { t[r][j] /= piv; }
        for i in 0..nv { if i != r { let f = t[i][q]; if f != 0.0 { for j in 0..=nc { t[i][j] -= f * t[r][j]; } } } }
        let f = d[q]; for j in 0..=nc { d[j] -= f * t[r][j]; }
        basis[r] = q;
    }
    let mut g = zero(); g[0] = -1;
    let mx = ray.iter().cloned().fold(0.0f64, f64::max); if mx <= 0.0 { return false; }
    for &sc in &[1e3f64, 1e6, 1e9, 1e12, 1.7592186044416e13] {
        let mu: Vec<i128> = ray.iter().map(|&l| (l / mx * sc).round() as i128).collect();
        for dd in [1i128, 1 << 10, 1 << 20] { if check_identity(rows, &g, nv, dd, &mu) { return true; } }
    }
    for den in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = ray[i] / mx * den as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok { for dd in [1i128, 1 << 10] { if check_identity(rows, &g, nv, dd, &mu) { return true; } } }
    }
    false
}
}
// ---- FABLE_SHRINK diagnostic: geometry of every item cell of a statement directory (read-only on DIR) ----
fn geom(cfg: &Cfg, dir: &str) {
    let mut names: Vec<String> = std::fs::read_dir(format!("{}/items", dir)).unwrap().filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().to_string()).filter(|s| s.ends_with(".item")).collect();
    names.sort();
    for nm in names {
        let bytes = match std::fs::read(format!("{}/items/{}", dir, nm)) { Ok(b) => b, Err(_) => continue };
        let path = parse_path(&bytes);
        let (mut e, lp) = build(cfg);
        let ncut: usize = path.iter().map(|s| s.cuts.len() + if s.fin > 0 { 1 } else { 0 }).sum();
        let nicw = path.iter().filter(|s| s.enter[0] == 2).count();
        let lp2 = match replay(&mut e, lp, &path) { Some(q) => q, None => { println!("G {} dead", &nm[..16]); continue; } };
        let c = lp2.y; let nv = e.nv;
        let mut s = format!("G {} seg={} cut={} icw={} r={:.3e} z=", &nm[..16], path.len(), ncut, nicw, c[nv]);
        { let pt = e.point(&c); for v in 0..nv { s += &format!("{:.6},", pt[v]); } }
        s += " box=";
        for v in 0..nv {
            // bisection for min and max of x_v on the cell
            let (mut lo, mut hi) = (c[v], 1.0f64);
            for _ in 0..34 { let m = 0.5 * (lo + hi); let mut f = zf(); f[1 + v] = 1.0; f[0] = -m; if e.radius_with(&lp2, &f).is_some() { lo = m; } else { hi = m; } }
            let mx = lo;
            let (mut lo, mut hi) = (0.0f64, c[v]);
            for _ in 0..34 { let m = 0.5 * (lo + hi); let mut f = zf(); f[1 + v] = -1.0; f[0] = m; if e.radius_with(&lp2, &f).is_some() { hi = m; } else { lo = m; } }
            s += &format!("{:.6e}:{:.6e},", hi, mx);
        }
        println!("{}", s);
    }
}

#[repr(C)] struct Ts { s: i64, n: i64 }
extern "C" { fn clock_gettime(c: i32, t: *mut Ts) -> i32; }
fn cpu() -> f64 { let mut t = Ts { s: 0, n: 0 }; unsafe { clock_gettime(12, &mut t); } t.s as f64 + 1e-9 * t.n as f64 } // 12 = CLOCK_PROCESS_CPUTIME_ID on macOS
// item=F1,F2,..: replay each saved item and search it to the end (or nb nodes); prints node, LP, CPU figures
fn item_mode(cfg: &Cfg, fs: &str) {
    let (mut tn, mut tl, mut tc) = (0u64, 0u64, 0f64);
    for f in fs.split(',') {
        let path = parse_path(&std::fs::read(f).unwrap());
        let (mut e, lp) = build(cfg);
        let lp2 = match replay(&mut e, lp, &path) { Some(q) => q, None => { println!("{} replay dead", f); continue; } };
        e.nodes = 0; e.lps = 0; e.pivs = 0; let t = cpu();
        e.solve2(lp2, 0, &[], 0);
        let dt = cpu() - t; tn += e.nodes; tl += e.lps; tc += dt;
        let b = f.rsplit('/').next().unwrap();
        println!("{} {} nodes={} lps={} pivs={} cpu={:.2} bad={} unres={} anom={} maxrows={} depth={} qd={} kl={:?} cl={:?} wl={:?} hist={:?}", &b[..8], if e.trunc { "TRUNC" } else { "ok" }, e.nodes, e.lps, e.pivs, dt, e.bad, e.unres, e.anomalies, e.maxrows, e.maxdepth, e.qd, e.kl, e.cl, &e.wl[..e.wins.len()], e.hist);
    }
    println!("TOTAL nodes={} lps={} cpu={:.2} knps={:.2} usperlp={:.2}", tn, tl, tc, tn as f64 / tc / 1e3, tc * 1e6 / tl as f64);
}

// ======================= FABLE_R1 (2027-01-02): R1 "remove one runner" leaf trial (f64 measurement, NOT a certificate) =======================
// Cell C = self.rows (12 variables). For every runner i the projection P_i of C on the (rho_i, y_i) plane is outer-approximated by a convex
// polygon (support LPs). For an eliminated runner e: robust outer gaps of the other runners give constant intervals [A_s, B_s] (dilation j_s);
// the fiber polygon F = P_e must be covered by bands N(s,m) = { (m+8/9) rho - j y >= A_s, (m+1/9) rho - j y <= B_s } (2-D BSP cover).
use std::sync::atomic::{AtomicU64, Ordering::Relaxed as RX};
static R1MODE: AtomicU64 = AtomicU64::new(0); static R1REF: AtomicU64 = AtomicU64::new(10); static R1CAP: AtomicU64 = AtomicU64::new(400);
static R1MIN: AtomicU64 = AtomicU64::new(0); // minimum depth for a trial
static R1_TRIALS: AtomicU64 = AtomicU64::new(0); static R1_LEAVES: AtomicU64 = AtomicU64::new(0); static R1_SUMS: AtomicU64 = AtomicU64::new(0);
static R1_SUMN2: AtomicU64 = AtomicU64::new(0); static R1_SUMINT: AtomicU64 = AtomicU64::new(0); static R1_LPS: AtomicU64 = AtomicU64::new(0);
static R1_SUMEDGE: AtomicU64 = AtomicU64::new(0); static R1_MAXN2: AtomicU64 = AtomicU64::new(0); static R1_SUMFE: AtomicU64 = AtomicU64::new(0);
static R1_E: [AtomicU64; 8] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
static R1_N2H: [AtomicU64; 8] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
static R1DBG: AtomicU64 = AtomicU64::new(0); static R1WY: AtomicU64 = AtomicU64::new(200); static R1TAU: AtomicU64 = AtomicU64::new(20); static R1_BIS: AtomicU64 = AtomicU64::new(0);
thread_local! { static R1SPLIT: std::cell::Cell<Option<(usize, f64, f64)>> = std::cell::Cell::new(None); }
static R2_LEAVES: AtomicU64 = AtomicU64::new(0); static R2_TRIALS: AtomicU64 = AtomicU64::new(0);
type P2 = (f64, f64);
thread_local! { static BANDS: std::cell::RefCell<Vec<(usize, f64)>> = std::cell::RefCell::new(Vec::new()); }
static R1DUMP: AtomicU64 = AtomicU64::new(0); static R1E: AtomicU64 = AtomicU64::new(0); static R1RS: AtomicU64 = AtomicU64::new(0);
fn clip2(p: &[P2], a: f64, b: f64, c: f64) -> Vec<P2> { // keep a*rho + b*y + c >= 0
    let n = p.len(); let mut o = Vec::with_capacity(n + 2); if n == 0 { return o; }
    for i in 0..n { let (x0, y0) = p[i]; let (x1, y1) = p[(i + 1) % n]; let v0 = a * x0 + b * y0 + c; let v1 = a * x1 + b * y1 + c;
        if v0 >= 0.0 { o.push((x0, y0)); }
        if (v0 > 0.0 && v1 < 0.0) || (v0 < 0.0 && v1 > 0.0) { let t = v0 / (v0 - v1); o.push((x0 + t * (x1 - x0), y0 + t * (y1 - y0))); } }
    o
}
fn area2(p: &[P2]) -> f64 { let n = p.len(); if n < 3 { return 0.0; } let mut s = 0.0; for i in 0..n { let (x0, y0) = p[i]; let (x1, y1) = p[(i + 1) % n]; s += x0 * y1 - x1 * y0; } 0.5 * s.abs() }
fn isect(a: &[P2], b: &[P2]) -> Vec<P2> { let mut o = Vec::new(); let (mut i, mut k) = (0, 0);
    while i < a.len() && k < b.len() { let lo = a[i].0.max(b[k].0); let hi = a[i].1.min(b[k].1); if lo <= hi { o.push((lo, hi)); } if a[i].1 < b[k].1 { i += 1; } else { k += 1; } } o }
pub struct R1Res { pub e: usize, pub s_used: usize, pub n2: usize, pub nint: usize, pub fe: usize }
// 2-D BSP cover of q by bands; ints = (j, A, B). returns false if some point is not covered (or cap hit)
fn cover2(q: &[P2], ints: &[(f64, f64, f64)], used: &mut [bool], cnt: &mut usize, cap: usize, unc: &mut f64) -> bool {
    if q.len() < 3 || area2(q) < 1e-13 { return true; }
    if *cnt >= cap { *unc += area2(q); return false; }
    let n = q.len() as f64; let (mut zr, mut zy) = (0.0, 0.0); for &(r, y) in q { zr += r; zy += y; } zr /= n; zy /= n;
    if zr < 1e-6 { *unc += area2(q); return false; }
    let mut best: Option<(f64, usize, f64)> = None;
    for (si, &(j, a, b)) in ints.iter().enumerate() {
        let m0 = ((a + j * zy) / zr - 8.0 / 9.0 - 1e-12).ceil(); let m1 = ((b + j * zy) / zr - 1.0 / 9.0 + 1e-12).floor();
        let mut m = m0; while m <= m1 {
            let q1 = clip2(&clip2(q, m + 8.0 / 9.0, -j, -a), -(m + 1.0 / 9.0), j, b); let ar = area2(&q1);
            if best.map_or(true, |x| ar > x.0) { best = Some((ar, si, m)); }
            m += 1.0; }
    }
    let (_, si, m) = match best { Some(x) => x, None => { *unc += area2(q); return false; } };
    let (j, a, b) = ints[si]; *cnt += 1; used[si] = true; BANDS.with(|v| v.borrow_mut().push((si, m)));
    let q1 = clip2(q, -(m + 8.0 / 9.0), j, a);
    let q2 = clip2(&clip2(q, m + 8.0 / 9.0, -j, -a), m + 1.0 / 9.0, -j, -b);
    let a = cover2(&q1, ints, used, cnt, cap, unc); let b = cover2(&q2, ints, used, cnt, cap, unc); a && b
}
impl Eng {
    // maximise f over the cell (all rows); returns (max value, argmax).  Dual simplex, cold start; None = numerical failure / empty
    fn lin_max(&self, f: &Form) -> Option<(f64, [f64; MV])> {
        R1_LPS.fetch_add(1, RX);
        let nv = self.nv; let kk = nv + 1; let m = self.rows.len();
        let mut s = 0.0; for v in 0..nv { s += f[1 + v].abs(); } if s < 1e-300 { return None; }
        let mut go = [0.0f64; MV]; for v in 0..nv { go[v] = -f[1 + v] / s; } // objective row: go.x + t <= 0
        let mut ids = [0i32; K]; let mut binv = [[0.0f64; K]; K]; let mut lam = [0.0f64; K];
        for k in 0..kk { ids[k] = -(k as i32) - 1; binv[k][k] = 1.0; } lam[nv] = 1.0;
        let mut it = 0u32;
        loop {
            let mut cb = [0.0f64; K]; for k in 0..kk { cb[k] = if ids[k] < 0 { 2.0 } else if ids[k] as usize == m { 0.0 } else { self.rows[ids[k] as usize].h }; }
            let mut y = [0.0f64; K]; for k in 0..kk { let x = cb[k]; if x != 0.0 { for c in 0..kk { y[c] += x * binv[k][c]; } } }
            let bland = it > 400;
            let mut best = -1e-10; let mut q = usize::MAX;
            { let mut sl = -y[nv]; for v in 0..nv { sl -= go[v] * y[v]; } if sl < best { best = sl; q = m; } }
            if !(bland && q != usize::MAX) { for (i, r) in self.rows.iter().enumerate() { let mut sl = r.h; for v in 0..nv { sl -= r.g[v] * y[v]; } if sl < best { best = sl; q = i; if bland { break; } } } }
            if q == usize::MAX { let mut x = [0.0f64; MV]; for v in 0..nv { x[v] = y[v]; } return Some((y[nv] * s + f[0], x)); }
            let (gq, tq) = if q == m { (go, 1.0) } else { (self.rows[q].g, 0.0) };
            let mut dc = [0.0f64; K]; for k in 0..kk { let mut a = binv[k][nv] * tq; for v in 0..nv { a += binv[k][v] * gq[v]; } dc[k] = a; }
            let mut r = usize::MAX; let mut th = f64::INFINITY;
            for k in 0..kk { if dc[k] > 1e-11 { let x = lam[k].max(0.0) / dc[k]; if r == usize::MAX || x < th - 1e-15 || (x <= th + 1e-15 && !bland && dc[k] > dc[r]) { th = x; r = k; } } }
            if r == usize::MAX { return None; }
            let inv = 1.0 / dc[r]; for c in 0..kk { binv[r][c] *= inv; } lam[r] = th; let br = binv[r];
            for k in 0..kk { if k != r { let f2 = dc[k]; if f2 != 0.0 { for c in 0..kk { binv[k][c] -= f2 * br[c]; } lam[k] -= f2 * th; } } }
            ids[r] = q as i32; it += 1; if it > 3000 { return None; }
        }
    }
    fn supp(&self, a: usize, b: usize, dx: f64, dy: f64) -> Option<(f64, P2)> { let mut f = zf(); f[1 + a] = dx; f[1 + b] = dy; let (v, x) = self.lin_max(&f)?; Some((v, (x[a], x[b]))) }
    // outer polygon of the projection of the cell on (x_a, x_b); (polygon ccw, number of half-planes used)
    fn proj2(&self, a: usize, b: usize, budget: usize) -> Option<(Vec<P2>, usize)> {
        let (xe, pe) = self.supp(a, b, 1.0, 0.0)?; let (yn, pn) = self.supp(a, b, 0.0, 1.0)?; let (xw, pw) = self.supp(a, b, -1.0, 0.0)?; let (ys, ps) = self.supp(a, b, 0.0, -1.0)?;
        let (x1, x0, y1, y0) = (xe, -xw, yn, -ys);
        let mut poly = vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1)]; let mut nh = 4usize;
        let mut stack = vec![(pe, pn), (pn, pw), (pw, ps), (ps, pe)]; let mut left = budget;
        while let Some((p, q)) = stack.pop() {
            if left == 0 { break; }
            let (dx, dy) = (q.1 - p.1, -(q.0 - p.0)); let nn = (dx * dx + dy * dy).sqrt(); if nn < 1e-7 { continue; }
            let (dx, dy) = (dx / nn, dy / nn); left -= 1;
            let (h, s) = self.supp(a, b, dx, dy)?;
            poly = clip2(&poly, -dx, -dy, h + 1e-12); nh += 1;
            if h - (dx * p.0 + dy * p.1) > 1e-6 { stack.push((p, s)); stack.push((s, q)); }
        }
        Some((poly, nh))
    }
    fn r1_gaps(&self, poly: &[P2]) -> Option<Vec<Vec<P2>>> { // robust gaps of one runner in every window, or None if unusable
        let rmin = poly.iter().map(|p| p.0).fold(f64::INFINITY, f64::min); if rmin < 1e-3 || poly.len() < 3 { return None; }
        let mut out = Vec::with_capacity(self.wins.len());
        for w in 0..self.wins.len() { let j = self.wins[w].0 as f64; let (wl, wh) = (self.wlo(w), self.whi(w));
            let mut m0 = f64::INFINITY; let mut m1 = f64::NEG_INFINITY; for &(r, y) in poly { m0 = m0.min((wl + j * y) / r); m1 = m1.max((wh + j * y) / r); }
            let m0 = (m0 - 8.0 / 9.0).floor(); let m1 = (m1 - 1.0 / 9.0).ceil(); if m1 - m0 > 300.0 { return None; }
            let mut g = Vec::new(); let mut m = m0;
            while m <= m1 { let mut l = f64::NEG_INFINITY; let mut u = f64::INFINITY; for &(r, y) in poly { l = l.max((m + 1.0 / 9.0) * r - j * y); u = u.min((m + 8.0 / 9.0) * r - j * y); }
                let (a, b) = (l.max(wl), u.min(wh)); if a <= b { g.push((a, b)); } m += 1.0; }
            out.push(g); }
        Some(out)
    }
    fn r1_try(&mut self) -> (Option<R1Res>, Option<(usize, f64, f64)>) {
        let n = self.n; let budget = R1REF.load(RX) as usize; let cap = R1CAP.load(RX) as usize;
        R1_TRIALS.fetch_add(1, RX);
        let mut polys: Vec<Vec<P2>> = Vec::new(); let mut nhs = Vec::new();
        for i in 2..=n { let (p, nh) = match self.proj2(i - 2, n + i - 3, budget) { Some(x) => x, None => return (None, None) }; polys.push(p); nhs.push(nh); }
        let mut bestu: (f64, usize) = (f64::INFINITY, 0);
        let gaps: Vec<Option<Vec<Vec<P2>>>> = polys.iter().map(|p| self.r1_gaps(p)).collect();
        let dbg = R1DBG.load(RX) > 0 && R1_TRIALS.load(RX) <= R1DBG.load(RX);
        if dbg { let mut t = format!("DBG trial {} rows={}:", R1_TRIALS.load(RX), self.rows.len()); for (i, p) in polys.iter().enumerate() { let (mut r0, mut r1, mut y0, mut y1) = (f64::INFINITY, f64::NEG_INFINITY, f64::INFINITY, f64::NEG_INFINITY); for &(r, y) in p { r0 = r0.min(r); r1 = r1.max(r); y0 = y0.min(y); y1 = y1.max(y); }
            t += &format!(" | i={} rho[{:.3},{:.3}] y[{:.3},{:.3}] ar={:.4} ng={}", i + 2, r0, r1, y0, y1, area2(p), gaps[i].as_ref().map_or(-1, |g| g.iter().map(|x| x.len() as i64).sum::<i64>())); } println!("{}", t); }
        let mut best: Option<R1Res> = None;
        for e in 2..=n { if R1E.load(RX) > 0 && R1E.load(RX) as usize != e { continue; }
            if (2..=n).any(|i| i != e && gaps[i - 2].is_none()) { continue; }
            let f = &polys[e - 2]; if f.len() < 3 { continue; }
            let mut ints: Vec<(f64, f64, f64)> = Vec::new();
            for w in 0..self.wins.len() { let mut s: Option<Vec<P2>> = None;
                for i in 2..=n { if i == e { continue; } let g = &gaps[i - 2].as_ref().unwrap()[w]; s = Some(match s { None => g.clone(), Some(x) => isect(&x, g) }); if s.as_ref().unwrap().is_empty() { break; } }
                for (a, b) in s.unwrap() { if b - a > 2e-9 { ints.push((self.wins[w].0 as f64, a + 1e-9, b - 1e-9)); } } }
            if ints.is_empty() { if dbg { println!("DBG   e={} ints=0", e); } if 1.0 < bestu.0 { bestu = (1.0, e); } continue; }
            ints.sort_by(|x, y| (y.2 - y.1).partial_cmp(&(x.2 - x.1)).unwrap());
            let mut used = vec![false; ints.len()]; let mut cnt = 0usize; let mut q = f.clone();
            let lmax = ints[0].2 - ints[0].1;
            if e == n { // fastest runner: the part rho <= 4.5 lmax is one cascade piece (jump form of the skipped runner)
                let rmin = q.iter().map(|p| p.0).fold(f64::INFINITY, f64::min);
                if rmin < 4.5 * lmax { cnt += 1; used[0] = true; q = clip2(&q, 1.0, 0.0, -4.5 * lmax); } }
            BANDS.with(|v| v.borrow_mut().clear());
            let mut unc = 0.0; if !cover2(&q, &ints, &mut used, &mut cnt, cap, &mut unc) { let fr = unc / area2(f).max(1e-300); if dbg { println!("DBG   e={} ints={} lmax={:.4} uncovered={:.4} cnt={}", e, ints.len(), lmax, fr, cnt); } if fr < bestu.0 { bestu = (fr, e); } continue; }
            let su = used.iter().filter(|&&x| x).count();
            if R1DUMP.load(RX) > 0 && (cnt >= 4 && su >= 2 || R1E.load(RX) > 0) { R1DUMP.fetch_sub(1, RX);
                println!("DUMP R1 leaf: rows={} e={} S_used={} N2={} F(rho,y)={:?}", self.rows.len(), e, su, cnt, f.iter().map(|p| (format!("{:.5}", p.0), format!("{:.5}", p.1))).collect::<Vec<_>>());
                for (k, it) in ints.iter().enumerate() { if used[k] { println!("DUMP   s={} j={} A={:.6} B={:.6} len={:.6}", k, it.0, it.1, it.2, it.2 - it.1); } }
                println!("DUMP   cover tree (preorder, (s,m)): {:?}", BANDS.with(|v| v.borrow().clone()));
                let mut t = String::from("DUMP   outer polygons:"); for i in 2..=n { if i != e { let p = &polys[i - 2]; let (mut r0, mut r1, mut y0, mut y1) = (f64::INFINITY, f64::NEG_INFINITY, f64::INFINITY, f64::NEG_INFINITY); for &(r, y) in p { r0 = r0.min(r); r1 = r1.max(r); y0 = y0.min(y); y1 = y1.max(y); } t += &format!(" i={} rho[{:.5},{:.5}] y[{:.5},{:.5}] nv={}", i, r0, r1, y0, y1, p.len()); } } println!("{}", t); }
            let r = R1Res { e, s_used: su, n2: cnt, nint: ints.len(), fe: nhs[e - 2] };
            if best.as_ref().map_or(true, |b| 10 * r.s_used + r.n2 < 10 * b.s_used + b.n2) { best = Some(r); }
        }
        if best.is_some() { return (best, None); }
        // split proposal (polar cuts): for the most promising eliminated runner e*, cut the widest weighted outer coordinate: rho_i at mid, or the phase X_i = y_i/rho_i at mid (row y - X rho)
        let wy = R1WY.load(RX) as f64 / 100.0; let mut ext: Vec<(f64, f64, f64, f64)> = Vec::new();
        for i in 2..=n { let p = &polys[i - 2]; let (mut r0, mut r1, mut x0, mut x1) = (f64::INFINITY, f64::NEG_INFINITY, f64::INFINITY, f64::NEG_INFINITY);
            for &(r, y) in p { r0 = r0.min(r); r1 = r1.max(r); if r > 1e-9 { x0 = x0.min(y / r); x1 = x1.max(y / r); } } if p.len() < 3 || !x0.is_finite() { r0 = 0.0; r1 = 0.0; x0 = 0.0; x1 = 0.0; } ext.push((r0, r1, x0, x1)); }
        let wr = |q: &(f64, f64, f64, f64)| 2.0 * (q.1 - q.0) / (0.5 * (q.0 + q.1)).max(1e-3); let wx = |q: &(f64, f64, f64, f64)| wy * (q.3 - q.2) * 0.5 * (q.0 + q.1);
        let mut es = bestu.1; if bestu.0 >= 1.0 { let mut bw = -1.0; for i in 2..=n { let w = wr(&ext[i - 2]).max(wx(&ext[i - 2])); if w > bw { bw = w; es = i; } } }
        let mut sp: Option<(usize, f64, f64)> = None;
        for i in 2..=n { if i == es { continue; } let q = &ext[i - 2];
            if sp.map_or(true, |x| wr(q) > x.2) { sp = Some((i - 2, 0.5 * (q.0 + q.1), wr(q))); }
            if sp.map_or(true, |x| wx(q) > x.2) { sp = Some((100 + i, 0.5 * (q.2 + q.3), wx(q))); } }
        if dbg { println!("DBG   split e*={} sp={:?}", es, sp); }
        (None, sp)
    }
    fn r1_hook(&mut self, depth: usize) -> bool {
        if (depth as u64) < R1MIN.load(RX) { return false; }
        let (res, sp) = self.r1_try(); R1SPLIT.with(|c| c.set(sp));
        match res { None => false, Some(r) => {
            R1_LEAVES.fetch_add(1, RX); R1_SUMS.fetch_add(r.s_used as u64, RX); R1_SUMN2.fetch_add(r.n2 as u64, RX); R1_SUMINT.fetch_add(r.nint as u64, RX); R1_SUMFE.fetch_add(r.fe as u64, RX);
            R1_E[r.e.min(7)].fetch_add(1, RX); R1_MAXN2.fetch_max(r.n2 as u64, RX);
            let b = match r.n2 { 0..=2 => 0, 3..=4 => 1, 5..=8 => 2, 9..=16 => 3, 17..=32 => 4, 33..=64 => 5, 65..=128 => 6, _ => 7 }; R1_N2H[b].fetch_add(1, RX);
            true } }
    }
}
fn r1_report(tag: &str) {
    let l = R1_LEAVES.load(RX).max(1) as f64;
    println!("R1STAT {} trials={} r1leaves={} meanS={:.2} meanN2={:.2} maxN2={} meanInts={:.1} meanFedges={:.1} lps={} e_hist={:?} n2_hist(<=2,4,8,16,32,64,128,more)={:?} bisections={} r2trials={} r2leaves={}", tag, R1_TRIALS.load(RX), R1_LEAVES.load(RX),
        R1_SUMS.load(RX) as f64 / l, R1_SUMN2.load(RX) as f64 / l, R1_MAXN2.load(RX), R1_SUMINT.load(RX) as f64 / l, R1_SUMFE.load(RX) as f64 / l, R1_LPS.load(RX),
        R1_E.iter().map(|x| x.load(RX)).collect::<Vec<_>>(), R1_N2H.iter().map(|x| x.load(RX)).collect::<Vec<_>>(), R1_BIS.load(RX), R2_TRIALS.load(RX), R2_LEAVES.load(RX));
}

// ---- R1 witness (mode 3): constants A_s, B_s = centre values shrunk by eta_s; facets A_s - lo_i^s >= 0, up_i^s - B_s >= 0 (outer runners only) ----
static R3_NODES: AtomicU64 = AtomicU64::new(0); static R3_SUMS: AtomicU64 = AtomicU64::new(0); static R3_SUMN2: AtomicU64 = AtomicU64::new(0); static R3_SUMF: AtomicU64 = AtomicU64::new(0);
static R3_SUMV: AtomicU64 = AtomicU64::new(0); static R3_CAND: AtomicU64 = AtomicU64::new(0); static R3_LEAF: AtomicU64 = AtomicU64::new(0); static R3_MAXN2: AtomicU64 = AtomicU64::new(0); static R3_SUMFE: AtomicU64 = AtomicU64::new(0);
static R3BIAS: AtomicU64 = AtomicU64::new(0); static R3_LEAFS: AtomicU64 = AtomicU64::new(0); static R3_LEAFN2: AtomicU64 = AtomicU64::new(0);
static R3_E: [AtomicU64; 8] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
pub struct R3Info { e: usize, s_used: usize, n2: usize, eta: f64, fe: usize }
impl Eng {
    fn r1_point_ints(&self, c: &[f64; K], e: usize) -> Vec<(usize, f64, f64, [i64; 8])> {
        let n = self.n; let mut out = Vec::new();
        for w in 0..self.wins.len() { let j = self.wins[w].0 as f64; let mut list: Vec<(f64, f64, [i64; 8])> = vec![(self.wlo(w), self.whi(w), [0; 8])];
            for i in 2..=n { if i == e { continue; } let rho = c[i - 2]; let y = c[n + i - 3]; if rho < 1e-3 { return Vec::new(); }
                let mut nl = Vec::new();
                for &(a, b, l) in &list { let m0 = ((a + j * y) / rho - 8.0 / 9.0).ceil(); let m1 = ((b + j * y) / rho - 1.0 / 9.0).floor(); if m1 - m0 > 300.0 { return Vec::new(); }
                    let mut m = m0; while m <= m1 { let lo = (m + 1.0 / 9.0) * rho - j * y; let up = (m + 8.0 / 9.0) * rho - j * y; let (a2, b2) = (a.max(lo), b.min(up)); if b2 > a2 { let mut l2 = l; l2[i] = m as i64; nl.push((a2, b2, l2)); } m += 1.0; } }
                list = nl; if list.is_empty() { break; } }
            for (a, b, l) in list { out.push((w, a, b, l)); } }
        out
    }
    fn r1_wit(&mut self, c: &[f64; K]) -> Option<(Vec<Form>, R3Info)> {
        let n = self.n; let budget = R1REF.load(RX) as usize; let cap = R1CAP.load(RX) as usize;
        const LAD: [f64; 14] = [0.10, 0.07, 0.05, 0.035, 0.025, 0.018, 0.012, 0.008, 0.0055, 0.004, 0.0028, 0.002, 0.001, 0.0005];
        let mut best: Option<(f64, usize, Vec<(usize, f64, f64, [i64; 8])>, usize, usize)> = None; // eta, e, used intervals (with shrunk A, B), n2, fe
        for e in 2..=n {
            let pi = self.r1_point_ints(c, e); if pi.is_empty() { continue; }
            let (f, fe) = match self.proj2(e - 2, n + e - 3, budget) { Some(x) => x, None => continue }; if f.len() < 3 { continue; }
            for (li, &eta) in LAD.iter().enumerate() {
                if let Some(b) = &best { if eta < b.0 || (eta == b.0) { break; } } let _ = li;
                let mut ints: Vec<(f64, f64, f64)> = Vec::new(); let mut src: Vec<usize> = Vec::new();
                for (q, &(w, a, b, _)) in pi.iter().enumerate() { let j = self.wins[w].0 as f64; let es = eta * (j + 1.0) * 0.5; if b - a > 2.0 * es + 1e-9 { ints.push((j, a + es, b - es)); src.push(q); } }
                if ints.is_empty() { continue; }
                let mut ord: Vec<usize> = (0..ints.len()).collect(); ord.sort_by(|&x, &y| (ints[y].2 - ints[y].1).partial_cmp(&(ints[x].2 - ints[x].1)).unwrap());
                let ints: Vec<(f64, f64, f64)> = ord.iter().map(|&k| ints[k]).collect(); let src: Vec<usize> = ord.iter().map(|&k| src[k]).collect();
                let mut used = vec![false; ints.len()]; let mut cnt = 0usize; let mut q = f.clone(); let lmax = ints[0].2 - ints[0].1;
                if e == n { let rmin = q.iter().map(|p| p.0).fold(f64::INFINITY, f64::min); if rmin < 4.5 * lmax { cnt += 1; used[0] = true; q = clip2(&q, 1.0, 0.0, -4.5 * lmax); } }
                let mut unc = 0.0; if !cover2(&q, &ints, &mut used, &mut cnt, cap, &mut unc) { continue; }
                let ui: Vec<(usize, f64, f64, [i64; 8])> = (0..ints.len()).filter(|&k| used[k]).map(|k| { let (w, _, _, l) = pi[src[k]]; (w, ints[k].1, ints[k].2, l) }).collect();
                if R1DBG.load(RX) > R3_CAND.load(RX) { println!("DBG3   e={} pts_ints={} eta={} S={} n2={} Farea={:.4} Frho[{:.3},{:.3}]", e, pi.len(), eta, ui.len(), cnt, area2(&f), f.iter().map(|p| p.0).fold(f64::INFINITY, f64::min), f.iter().map(|p| p.0).fold(0.0, f64::max)); }
                best = Some((eta, e, ui, cnt, fe)); break;
            }
        }
        let (eta, e, ui, n2, fe) = best?;
        let mut fs: Vec<Form> = Vec::new();
        for &(w, a, b, l) in &ui { let j = self.wins[w].0 as f64;
            for i in 2..=n { if i == e { continue; } let m = l[i] as f64;
                let mut g = zf(); g[0] = a; g[self.r(i)] = -(m + 1.0 / 9.0); g[self.y(i)] = j; fs.push(g);
                let mut g = zf(); g[0] = -b; g[self.r(i)] = m + 8.0 / 9.0; g[self.y(i)] = -j; fs.push(g); } }
        if fs.len() > 250 { return None; }
        Some((fs, R3Info { e, s_used: ui.len(), n2, eta, fe }))
    }
}
fn r3_report(tag: &str) { let l = R3_NODES.load(RX).max(1) as f64; let lf = R3_LEAF.load(RX).max(1) as f64;
    println!("R3STAT {} r1cands={} r1nodes={} r1leafnodes={} meanS={:.2} meanN2={:.2} maxN2={} meanFacets={:.1} meanViol={:.2} meanFedges={:.1} leafS={:.2} leafN2={:.2} lps={} e_hist={:?}", tag, R3_CAND.load(RX), R3_NODES.load(RX), R3_LEAF.load(RX), R3_SUMS.load(RX) as f64 / l, R3_SUMN2.load(RX) as f64 / l, R3_MAXN2.load(RX),
        R3_SUMF.load(RX) as f64 / l, R3_SUMV.load(RX) as f64 / l, R3_SUMFE.load(RX) as f64 / l, R3_LEAFS.load(RX) as f64 / lf, R3_LEAFN2.load(RX) as f64 / lf, R1_LPS.load(RX), R3_E.iter().map(|x| x.load(RX)).collect::<Vec<_>>()); }

// ---- shadow modes (4 = R1, 5 = R1 then R2): test the leaf at every node of the PRODUCTION tree (top-down, maximal), then run the production subtree anyway and count what the leaf would replace ----
static SH_INSIDE: AtomicU64 = AtomicU64::new(0);
static SH_CNT: [AtomicU64; 4] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)]; static SH_SUB: [AtomicU64; 4] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
static SH_H1: [AtomicU64; 8] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
static SH_H2: [AtomicU64; 8] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
static SH_BIG1: AtomicU64 = AtomicU64::new(0); static SH_BIG2: AtomicU64 = AtomicU64::new(0); static R2NR: AtomicU64 = AtomicU64::new(6); static R2NY: AtomicU64 = AtomicU64::new(16);
fn inpoly(p: &[P2], z: P2) -> bool { let n = p.len(); let mut sg = 0.0f64; for i in 0..n { let (a, b) = (p[i], p[(i + 1) % n]); let cr = (b.0 - a.0) * (z.1 - a.1) - (b.1 - a.1) * (z.0 - a.0); if cr.abs() < 1e-14 { continue; } if sg == 0.0 { sg = cr.signum(); } else if cr.signum() != sg { return false; } } true }
impl Eng {
    fn shadow_pre(&mut self, c: &[f64; K], lpc: &Lp) -> usize {
        let mode = R1MODE.load(RX);
        if mode == 7 && SH_INSIDE.load(RX) == 0 && !self.trunc { return self.pc_pre(c, lpc); }
        if (mode != 4 && mode != 5 && mode != 6) || SH_INSIDE.load(RX) > 0 || self.trunc { return 0; }
        let (res, _) = self.r1_try();
        if let Some(r) = res { R1_LEAVES.fetch_add(1, RX); R1_SUMS.fetch_add(r.s_used as u64, RX); R1_SUMN2.fetch_add(r.n2 as u64, RX); R1_SUMINT.fetch_add(r.nint as u64, RX); R1_SUMFE.fetch_add(r.fe as u64, RX); R1_E[r.e.min(7)].fetch_add(1, RX); R1_MAXN2.fetch_max(r.n2 as u64, RX);
            let b = match r.n2 { 0..=2 => 0, 3..=4 => 1, 5..=8 => 2, 9..=16 => 3, 17..=32 => 4, 33..=64 => 5, 65..=128 => 6, _ => 7 }; R1_N2H[b].fetch_add(1, RX); return 1; }
        if mode == 5 { R2_TRIALS.fetch_add(1, RX); if self.r2_try() { R2_LEAVES.fetch_add(1, RX); return 2; } }
        if mode == 6 { R2_TRIALS.fetch_add(1, RX); if self.r1p_try(c) { R2_LEAVES.fetch_add(1, RX); return 2; } }
        0
    }
    fn shadow_post(&mut self, tag: usize, n0: u64) { if tag == 0 { return; } SH_INSIDE.store(0, RX); let sub = self.nodes - n0; if R1MODE.load(RX) == 7 { pc_post(sub, tag); if tag == 3 { SH_CNT[3].fetch_add(1, RX); SH_SUB[3].fetch_add(sub, RX); return; } } SH_CNT[tag].fetch_add(1, RX); SH_SUB[tag].fetch_add(sub, RX);
        let b = match sub { 0..=1 => 0, 2..=3 => 1, 4..=9 => 2, 10..=30 => 3, 31..=100 => 4, 101..=1000 => 5, 1001..=10000 => 6, _ => 7 }; if tag == 1 { SH_H1[b].fetch_add(1, RX); SH_BIG1.fetch_max(sub, RX); } else { SH_H2[b].fetch_add(1, RX); SH_BIG2.fetch_max(sub, RX); } }
    // OPTIMISTIC R2 test (grid on the first eliminated runner, exact 2-D cover for the second): an upper bound on what an R2 leaf can close
    fn r2_try(&mut self) -> bool {
        let n = self.n; let budget = R1REF.load(RX) as usize; let cap = R1CAP.load(RX) as usize; let (nr, ny) = (R2NR.load(RX) as usize, R2NY.load(RX) as usize);
        let mut polys: Vec<Vec<P2>> = Vec::new();
        for i in 2..=n { match self.proj2(i - 2, n + i - 3, budget) { Some(x) => polys.push(x.0), None => return false } }
        let gaps: Vec<Option<Vec<Vec<P2>>>> = polys.iter().map(|p| self.r1_gaps(p)).collect();
        let mut sz: Vec<(f64, usize)> = (2..=n).map(|i| { let p = &polys[i - 2]; let rm = p.iter().map(|q| q.0).fold(0.0, f64::max).max(1e-6); (area2(p) / (rm * rm), i) }).collect();
        sz.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        let top: Vec<usize> = sz.iter().take(4).map(|x| x.1).collect();
        for a in 0..top.len() { for b in (a + 1)..top.len() { let (e2, e1) = (top[a], top[b]); // e2 = larger fiber (exact), e1 = smaller fiber (grid)
            if (2..=n).any(|i| i != e1 && i != e2 && gaps[i - 2].is_none()) { continue; }
            let mut ints: Vec<(f64, f64, f64)> = Vec::new();
            for w in 0..self.wins.len() { let mut s: Option<Vec<P2>> = None;
                for i in 2..=n { if i == e1 || i == e2 { continue; } let g = &gaps[i - 2].as_ref().unwrap()[w]; s = Some(match s { None => g.clone(), Some(x) => isect(&x, g) }); if s.as_ref().unwrap().is_empty() { break; } }
                for (lo, hi) in s.unwrap() { if hi - lo > 2e-9 { ints.push((self.wins[w].0 as f64, lo + 1e-9, hi - 1e-9)); } } }
            if ints.is_empty() { continue; }
            let p1 = &polys[e1 - 2]; let f2 = &polys[e2 - 2]; if p1.len() < 3 || f2.len() < 3 { continue; }
            let (mut r0, mut r1, mut y0, mut y1) = (f64::INFINITY, f64::NEG_INFINITY, f64::INFINITY, f64::NEG_INFINITY); for &(r, y) in p1 { r0 = r0.min(r); r1 = r1.max(r); y0 = y0.min(y); y1 = y1.max(y); }
            if r0 < 1e-3 { continue; }
            let mut pts: Vec<P2> = p1.clone();
            for a2 in 0..nr { for b2 in 0..ny { let z = (r0 + (r1 - r0) * (a2 as f64 + 0.5) / nr as f64, y0 + (y1 - y0) * (b2 as f64 + 0.5) / ny as f64); if inpoly(p1, z) { pts.push(z); } } }
            let mut ok = true;
            for &(rho, y) in &pts {
                let mut res: Vec<(f64, f64, f64)> = Vec::new();
                for &(j, lo, hi) in &ints { let m0 = ((lo + j * y) / rho - 8.0 / 9.0).ceil(); let m1 = ((hi + j * y) / rho - 1.0 / 9.0).floor(); let mut m = m0;
                    while m <= m1 { let (x0, x1) = (lo.max((m + 1.0 / 9.0) * rho - j * y), hi.min((m + 8.0 / 9.0) * rho - j * y)); if x1 - x0 > 1e-9 { res.push((j, x0, x1)); } m += 1.0; } }
                if res.is_empty() { ok = false; break; }
                res.sort_by(|x, y2| (y2.2 - y2.1).partial_cmp(&(x.2 - x.1)).unwrap());
                let mut used = vec![false; res.len()]; let mut cnt = 0usize; let mut q = f2.clone(); let lmax = res[0].2 - res[0].1;
                if e2 == n { let rmin = q.iter().map(|p| p.0).fold(f64::INFINITY, f64::min); if rmin < 4.5 * lmax { q = clip2(&q, 1.0, 0.0, -4.5 * lmax); } }
                let mut unc = 0.0; if !cover2(&q, &res, &mut used, &mut cnt, cap, &mut unc) { ok = false; break; }
            }
            if ok { return true; }
        } }
        false
    }
}
fn sh_report(tag: &str, nodes: u64) {
    let (c1, s1, c2, s2) = (SH_CNT[1].load(RX), SH_SUB[1].load(RX), SH_CNT[2].load(RX), SH_SUB[2].load(RX));
    let p1 = nodes - s1 + c1; let p12 = nodes - s1 - s2 + c1 + c2;
    println!("SHADOW {} prod_nodes={} R1: closable_maximal={} subsumed_nodes={} pruned_tree={} ratio={:.3} biggest={} hist(1,2-3,4-9,10-30,31-100,101-1000,1001-10000,more)={:?} | R1+R2(optimistic): r2_closable={} r2_subsumed={} pruned_tree={} ratio={:.3} biggest={} hist={:?}",
        tag, nodes, c1, s1, p1, nodes as f64 / p1.max(1) as f64, SH_BIG1.load(RX), SH_H1.iter().map(|x| x.load(RX)).collect::<Vec<_>>(), c2, s2, p12, nodes as f64 / p12.max(1) as f64, SH_BIG2.load(RX), SH_H2.iter().map(|x| x.load(RX)).collect::<Vec<_>>());
}

// ---- mode 6: OPTIMISTIC parametric R1 (p-dependent intervals): outer witness set Sigma fixed at the centre; the cover of F = P_e by the bands of Sigma is re-tested
// with the intervals [a_s(p), b_s(p)] evaluated at every sampled extreme point p of the cell (the LP vertices).  Passing at all samples is necessary for a
// parametric R1 leaf with this Sigma and this F; it is NOT sufficient (no proof between samples): an upper bound on what a parametric R1 leaf can close.
thread_local! { static SAMPLES: std::cell::RefCell<Vec<[f64; MV]>> = std::cell::RefCell::new(Vec::new()); }
impl Eng {
    fn r1p_try(&mut self, c: &[f64; K]) -> bool {
        let n = self.n; let budget = R1REF.load(RX) as usize; let cap = R1CAP.load(RX) as usize;
        SAMPLES.with(|s| s.borrow_mut().clear());
        let mut polys: Vec<Vec<P2>> = Vec::new();
        for i in 2..=n { match self.proj2s(i - 2, n + i - 3, budget) { Some(x) => polys.push(x), None => return false } }
        let mut samp: Vec<[f64; MV]> = SAMPLES.with(|s| s.borrow().clone()); { let mut x = [0.0; MV]; for v in 0..self.nv { x[v] = c[v]; } samp.push(x); }
        'e: for e in 2..=n {
            let sig = self.r1_point_ints(c, e); if sig.is_empty() { continue; } let f = &polys[e - 2]; if f.len() < 3 { continue; }
            for p in &samp {
                let mut ints: Vec<(f64, f64, f64)> = Vec::new();
                for &(w, _, _, l) in &sig { let j = self.wins[w].0 as f64; let (mut a, mut b) = (self.wlo(w), self.whi(w));
                    for i in 2..=n { if i == e { continue; } let (rho, y) = (p[i - 2], p[n + i - 3]); let m = l[i] as f64; a = a.max((m + 1.0 / 9.0) * rho - j * y); b = b.min((m + 8.0 / 9.0) * rho - j * y); }
                    if b - a > 2e-9 { ints.push((j, a + 1e-9, b - 1e-9)); } }
                if ints.is_empty() { continue 'e; }
                ints.sort_by(|x, y| (y.2 - y.1).partial_cmp(&(x.2 - x.1)).unwrap());
                let mut used = vec![false; ints.len()]; let mut cnt = 0usize; let mut q = f.clone(); let lmax = ints[0].2 - ints[0].1;
                if e == n { let rmin = q.iter().map(|z| z.0).fold(f64::INFINITY, f64::min); if rmin < 4.5 * lmax { q = clip2(&q, 1.0, 0.0, -4.5 * lmax); } }
                let mut unc = 0.0; if !cover2(&q, &ints, &mut used, &mut cnt, cap, &mut unc) { continue 'e; }
            }
            // r1rs > 0: stronger necessary test.  N random interior points (random convex combinations of the sampled vertices); at each the point's own
            // (rho_e, y_e) must lie in a band (or the cascade piece) of Sigma with the intervals evaluated at that point, margin 1e-9 against.
            let nrs = R1RS.load(RX) as usize;
            if nrs > 0 { let mut st: u64 = 0x9E3779B97F4A7C15 ^ ((e as u64) << 32) ^ (samp.len() as u64);
                let mut rnd = || { st ^= st << 13; st ^= st >> 7; st ^= st << 17; (st >> 11) as f64 / (1u64 << 53) as f64 };
                for t in 0..nrs { let k = if t % 3 == 0 { samp.len() } else { 2 + (t % 5) }; let mut x = [0.0; MV]; let mut wsum = 0.0;
                    for q in 0..k { let idx = if k == samp.len() { q } else { (rnd() * samp.len() as f64) as usize % samp.len() }; let wt = -(rnd().max(1e-12)).ln(); wsum += wt; for v in 0..self.nv { x[v] += wt * samp[idx][v]; } }
                    for v in 0..self.nv { x[v] /= wsum; }
                    let (re, ye) = (x[e - 2], x[n + e - 3]); let mut ok = false;
                    for &(w, _, _, l) in &sig { let j = self.wins[w].0 as f64; let (mut a, mut b) = (self.wlo(w), self.whi(w));
                        for i in 2..=n { if i == e { continue; } let (rho, y) = (x[i - 2], x[n + i - 3]); let m = l[i] as f64; a = a.max((m + 1.0 / 9.0) * rho - j * y); b = b.min((m + 8.0 / 9.0) * rho - j * y); }
                        let (a, b) = (a + 1e-9, b - 1e-9); if b < a { continue; }
                        if e == n && re <= 4.5 * (b - a) { ok = true; break; }
                        let mlo = ((a + j * ye) / re - 8.0 / 9.0).ceil(); let mhi = ((b + j * ye) / re - 1.0 / 9.0).floor(); if mlo <= mhi { ok = true; break; } }
                    if !ok { continue 'e; } } }
            PE.with(|z| z.set(e)); return true;
        }
        false
    }
    fn proj2s(&self, a: usize, b: usize, budget: usize) -> Option<Vec<P2>> { // proj2 that also records the 12-dim LP vertices
        let mut sup = |dx: f64, dy: f64| -> Option<(f64, P2)> { let mut f = zf(); f[1 + a] = dx; f[1 + b] = dy; let (v, x) = self.lin_max(&f)?; SAMPLES.with(|s| s.borrow_mut().push(x)); Some((v, (x[a], x[b]))) };
        let (xe, pe) = sup(1.0, 0.0)?; let (yn, pn) = sup(0.0, 1.0)?; let (xw, pw) = sup(-1.0, 0.0)?; let (ys, ps) = sup(0.0, -1.0)?;
        let (x1, x0, y1, y0) = (xe, -xw, yn, -ys);
        let mut poly = vec![(x0, y0), (x1, y0), (x1, y1), (x0, y1)];
        let mut stack = vec![(pe, pn), (pn, pw), (pw, ps), (ps, pe)]; let mut left = budget;
        while let Some((p, q)) = stack.pop() {
            if left == 0 { break; }
            let (dx, dy) = (q.1 - p.1, -(q.0 - p.0)); let nn = (dx * dx + dy * dy).sqrt(); if nn < 1e-7 { continue; }
            let (dx, dy) = (dx / nn, dy / nn); left -= 1;
            let (h, s) = sup(dx, dy)?;
            poly = clip2(&poly, -dx, -dy, h + 1e-12);
            if h - (dx * p.0 + dy * p.1) > 1e-6 { stack.push((p, s)); stack.push((s, q)); }
        }
        Some(poly)
    }
}

// ======================= R1_IDEAS (2027-01-02): mode 7 = certifiable parametric cover ("pcover"), f64 measurement =======================
// On a cell that passes FABLE_R1's sampled parametric test (mode 6 test A, plus B when r1rs > 0) we try to BUILD a cover certificate made only of
// existing RD-grammar steps: (i) cell-level dominance lemmas low_a <= low_k / up_b >= up_k (outer runners and window, per outer witness s),
// (ii) cuts along genuine facets of kind-0 witnesses W(s, m) of the family (window + outer laps of s fixed at the cell centre, lap m of the
// eliminated runner e free), (iii) dominance leaves of W(s, m) (or of the cascade witness Wc(s) when e = n), (iv) empty (Farkas) closes.
// The recursion is the production peel, restricted to the family and to the non-dominated facets.  Node convention = production (one node per
// recursive call).  Everything f64; "violated" = positive inradius of the violated part (the production notion).
thread_local! { static PE: std::cell::Cell<usize> = std::cell::Cell::new(0); static PCN: std::cell::Cell<u64> = std::cell::Cell::new(0); }
static PC_TRY: AtomicU64 = AtomicU64::new(0); static PC_OK: AtomicU64 = AtomicU64::new(0); static PC_NODES: AtomicU64 = AtomicU64::new(0);
static PC_LEAVES: AtomicU64 = AtomicU64::new(0); static PC_EMPTY: AtomicU64 = AtomicU64::new(0); static PC_LEM: AtomicU64 = AtomicU64::new(0);
static PC_DOM: AtomicU64 = AtomicU64::new(0); static PC_ORA: AtomicU64 = AtomicU64::new(0); static PC_FCAP: AtomicU64 = AtomicU64::new(0);
static PC_FNC: AtomicU64 = AtomicU64::new(0); static PC_AS: AtomicU64 = AtomicU64::new(0); static PC_BS: AtomicU64 = AtomicU64::new(0); static PC_SIG: AtomicU64 = AtomicU64::new(0);
static PC_SUSED: AtomicU64 = AtomicU64::new(0); static PC_WORSE: AtomicU64 = AtomicU64::new(0); static PC_CUTS: AtomicU64 = AtomicU64::new(0);
static PCDUMP: AtomicU64 = AtomicU64::new(0); static PCGROW: AtomicU64 = AtomicU64::new(0); static PC_GROW: AtomicU64 = AtomicU64::new(0); static PCFAIL: AtomicU64 = AtomicU64::new(0); static PCCAP: AtomicU64 = AtomicU64::new(300); static PCTOP: AtomicU64 = AtomicU64::new(6); static PCPRE: AtomicU64 = AtomicU64::new(1); static PCLOG: AtomicU64 = AtomicU64::new(1);
const CASC: i64 = i64::MIN;
#[derive(Clone)] struct PSig { j: f64, lows: Vec<Form>, ups: Vec<Form>, am: Vec<usize>, bm: Vec<usize>, ndom: usize }
#[derive(Default)] struct PcSt { grow: u64, nodes: u64, leaves: u64, empty: u64, lem: u64, cuts: u64, fail_nc: bool, used: Vec<bool> }
fn pkey(g: &Form) -> [i64; MV + 1] { let mut k = [0i64; MV + 1]; for i in 0..=MV { k[i] = (g[i] * 72.0 * 65536.0).round() as i64; } k }
impl Eng {
    fn pc_sigs(&mut self, c: &[f64; K], e: usize) -> Vec<PSig> {
        let n = self.n; let mut out = Vec::new();
        for (w, _, _, l) in self.r1_point_ints(c, e) {
            let j = self.wins[w].0 as f64;
            let mut lows = Vec::new(); let mut ups = Vec::new();
            let mut f = zf(); f[0] = self.wlo(w); lows.push(f); let mut f = zf(); f[0] = self.whi(w); ups.push(f);
            for i in 2..=n { if i == e { continue; } let m = l[i] as f64;
                let mut lo = zf(); lo[self.r(i)] = m + 1.0 / 9.0; lo[self.y(i)] = -j; lows.push(lo);
                let mut up = zf(); up[self.r(i)] = m + 8.0 / 9.0; up[self.y(i)] = -j; ups.push(up); }
            // dominance on the whole cell: a is dropped if some other low k has low_a <= low_k everywhere on the cell (one cell-level lemma)
            let mut am = Vec::new(); let mut bm = Vec::new(); let mut ndom = 0;
            for a in 0..lows.len() { let mut dom = false; for k in 0..lows.len() { if k == a { continue; } let d = fsub(&lows[a], &lows[k]);
                    if d[1..].iter().all(|&x| x == 0.0) { if d[0] <= 0.0 && (d[0] < 0.0 || k < a) { dom = true; break; } continue; }
                    if let Some((v, _)) = self.lin_max(&d) { if v <= 1e-12 { dom = true; break; } } }
                if dom { ndom += 1; } else { am.push(a); } }
            for b in 0..ups.len() { let mut dom = false; for k in 0..ups.len() { if k == b { continue; } let d = fsub(&ups[k], &ups[b]);
                    if d[1..].iter().all(|&x| x == 0.0) { if d[0] <= 0.0 && (d[0] < 0.0 || k < b) { dom = true; break; } continue; }
                    if let Some((v, _)) = self.lin_max(&d) { if v <= 1e-12 { dom = true; break; } } }
                if dom { ndom += 1; } else { bm.push(b); } }
            if am.is_empty() || bm.is_empty() { continue; }
            out.push(PSig { j, lows, ups, am, bm, ndom });
        }
        out
    }
    fn pc_sigs_k(&mut self, c: &[f64; K], e: usize) -> Vec<(usize, [i64; 8], PSig)> {
        let n = self.n; let mut out = Vec::new();
        for (w, _, _, l) in self.r1_point_ints(c, e) {
            let j = self.wins[w].0 as f64;
            let mut lows = Vec::new(); let mut ups = Vec::new();
            let mut f = zf(); f[0] = self.wlo(w); lows.push(f); let mut f = zf(); f[0] = self.whi(w); ups.push(f);
            for i in 2..=n { if i == e { continue; } let m = l[i] as f64;
                let mut lo = zf(); lo[self.r(i)] = m + 1.0 / 9.0; lo[self.y(i)] = -j; lows.push(lo);
                let mut up = zf(); up[self.r(i)] = m + 8.0 / 9.0; up[self.y(i)] = -j; ups.push(up); }
            // dominance on the whole cell: a is dropped if some other low k has low_a <= low_k everywhere on the cell (one cell-level lemma)
            let mut am = Vec::new(); let mut bm = Vec::new(); let mut ndom = 0;
            for a in 0..lows.len() { let mut dom = false; for k in 0..lows.len() { if k == a { continue; } let d = fsub(&lows[a], &lows[k]);
                    if d[1..].iter().all(|&x| x == 0.0) { if d[0] <= 0.0 && (d[0] < 0.0 || k < a) { dom = true; break; } continue; }
                    if let Some((v, _)) = self.lin_max(&d) { if v <= 1e-12 { dom = true; break; } } }
                if dom { ndom += 1; } else { am.push(a); } }
            for b in 0..ups.len() { let mut dom = false; for k in 0..ups.len() { if k == b { continue; } let d = fsub(&ups[k], &ups[b]);
                    if d[1..].iter().all(|&x| x == 0.0) { if d[0] <= 0.0 && (d[0] < 0.0 || k < b) { dom = true; break; } continue; }
                    if let Some((v, _)) = self.lin_max(&d) { if v <= 1e-12 { dom = true; break; } } }
                if dom { ndom += 1; } else { bm.push(b); } }
            if am.is_empty() || bm.is_empty() { continue; }
            out.push((w, l, PSig { j, lows, ups, am, bm, ndom }));
        }
        out
    }
    fn pc_rows(&self, s: &PSig, e: usize, m: i64) -> Vec<Form> {
        let mut v = Vec::new();
        if m == CASC { for &a in &s.am { for &b in &s.bm { let mut g = fsub(&s.ups[b], &s.lows[a]); g[self.r(e)] -= 2.0 / 9.0; v.push(g); } } return v; }
        for &a in &s.am { for &b in &s.bm { if a != b { v.push(fsub(&s.ups[b], &s.lows[a])); } } }
        let mf = m as f64; let mut loe = zf(); loe[self.r(e)] = mf + 1.0 / 9.0; loe[self.y(e)] = -s.j; let mut upe = zf(); upe[self.r(e)] = mf + 8.0 / 9.0; upe[self.y(e)] = -s.j;
        for &a in &s.am { v.push(fsub(&upe, &s.lows[a])); }
        for &b in &s.bm { v.push(fsub(&s.ups[b], &loe)); }
        v
    }
    fn pc_rec(&mut self, lp: Lp, sigs: &mut Vec<PSig>, e: usize, st: &mut PcSt, pts0: &[[f64; K]], path: &mut Vec<[i64; MV + 1]>) -> bool {
        st.nodes += 1; if st.nodes > PCCAP.load(RX) { return false; }
        let n = self.n; let nv = self.nv; let c = lp.y; let tsave = self.tol; self.tol = (1e-7 * c[nv]).max(1e-14).min(1e-9);
        let mut pts: Vec<[f64; K]> = pts0.iter().filter(|x| self.inrows(x, 0)).cloned().collect(); pts.push(c);
        let (re, ye) = (c[e - 2], c[n + e - 3]);
        let mut cand: Vec<(usize, i64, Vec<Form>, usize)> = Vec::new();
        for (si, s) in sigs.iter().enumerate() {
            let a = s.am.iter().map(|&i| feval(&s.lows[i], &c)).fold(f64::NEG_INFINITY, f64::max);
            let b = s.bm.iter().map(|&i| feval(&s.ups[i], &c)).fold(f64::INFINITY, f64::min);
            if b < a || re < 1e-6 { continue; }
            if e == n && re <= 4.5 * (b - a) { let r = self.pc_rows(s, e, CASC); cand.push((si, CASC, r, 0)); }
            let mlo = ((a + s.j * ye) / re - 8.0 / 9.0).ceil() as i64; let mhi = ((b + s.j * ye) / re - 1.0 / 9.0).floor() as i64;
            let mut m = mlo; while m <= mhi && m - mlo < 50 { let r = self.pc_rows(s, e, m); cand.push((si, m, r, 0)); m += 1; }
        }
        if cand.is_empty() && PCGROW.load(RX) > 0 && st.grow < 64 { // dynamic family growth: outer witnesses live at this centre (dominance over the current region)
            let ns = self.pc_sigs(&c, e); st.grow += 1; let k0 = sigs.len();
            for s2 in ns { if !sigs.iter().any(|t| t.j == s2.j && t.lows == s2.lows && t.ups == s2.ups) { sigs.push(s2); st.used.push(false); } }
            if sigs.len() > k0 { st.nodes -= 1; self.tol = tsave; return self.pc_rec(lp, sigs, e, st, pts0, path); } }
        if cand.is_empty() && PCDUMP.load(RX) > 0 { PCDUMP.fetch_sub(1, RX);
            let mut t = format!("PDUMP e={} nsig={} x=", e, sigs.len()); for v in 0..nv { t += &format!("{:e},", c[v]); } println!("{}", t);
            for r in &self.rows { let mut t = String::from("PDUMP row"); for i in 0..=MV { t += &format!(" {}", r.ir[i]); } println!("{}", t); }
            for s in sigs.iter() { let mut t = format!("PDUMP sig j={} lows", s.j); for f in &s.lows { t += " ["; for i in 0..=MV { t += &format!("{:e} ", f[i]); } t += "]"; } t += " ups"; for f in &s.ups { t += " ["; for i in 0..=MV { t += &format!("{:e} ", f[i]); } t += "]"; } println!("{}", t); } }
        if cand.is_empty() { st.fail_nc = true; self.tol = tsave; return false; }
        for cd in cand.iter_mut() { cd.3 = cd.2.iter().filter(|g| pts.iter().any(|x| feval(g, x) < -1e-9)).count(); }
        cand.sort_by_key(|cd| cd.3);
        let top = PCTOP.load(RX) as usize;
        let mut best: Option<(usize, Vec<(f64, Form)>)> = None;
        for ci in 0..cand.len().min(top) {
            let cap = best.as_ref().map_or(usize::MAX, |b| b.1.len().saturating_sub(1)); if cand[ci].3 > cap { continue; }
            let mut v: Vec<(f64, Form)> = Vec::new(); let mut over = false;
            for g in cand[ci].2.clone() { if pts.iter().any(|x| feval(&g, x) < -1e-9) { v.push((-1.0, g)); } else if let Some(y) = self.radius_with(&lp, &fneg(&g)) { v.push((y[nv], g)); pts.push(y); } if v.len() > cap { over = true; break; } }
            if over { continue; }
            let z = v.is_empty(); best = Some((ci, v)); if z { break; }
        }
        let (ci, mut viol) = match best { Some(b) => b, None => { st.fail_nc = true; self.tol = tsave; return false; } };
        st.used[cand[ci].0] = true;
        let rows_all = cand[ci].2.clone();
        for r in viol.iter_mut() { if r.0 < 0.0 { r.0 = self.radius_with(&lp, &fneg(&r.1)).map(|y| y[nv]).unwrap_or(0.0); } }
        let m0 = self.rows.len(); let p0 = path.len(); let mut cur = lp; let mut ok = true;
        loop {
            viol.retain(|x| x.0 > 0.0);
            if viol.is_empty() { st.leaves += 1; st.lem += rows_all.iter().filter(|g| !path.contains(&pkey(g))).count() as u64; break; }
            let mut b = 0; for i in 1..viol.len() { if viol[i].0 > viol[b].0 { b = i; } }
            let g = viol[b].1; let m1 = self.rows.len();
            match self.cut(&cur, &fneg(&g)) {
                Some(q) => { st.cuts += 1; path.push(pkey(&fneg(&g))); let ok2 = self.pc_rec(q, sigs, e, st, &pts, path); path.pop(); self.rows.truncate(m1); if !ok2 { ok = false; break; } }
                None => { self.rows.truncate(m1); st.lem += 1; }
            }
            match self.cut(&cur, &g) { Some(q) => { cur = q; path.push(pkey(&g)); }, None => { st.empty += 1; st.lem += 1; break; } }
            let old = std::mem::take(&mut viol);
            for (i, (_, f)) in old.iter().enumerate() { if i == b { continue; } if let Some(y) = self.radius_with(&cur, &fneg(f)) { viol.push((y[nv], *f)); } }
        }
        self.rows.truncate(m0); path.truncate(p0); self.tol = tsave; ok
    }
    fn pc_pre(&mut self, c: &[f64; K], lpc: &Lp) -> usize {
        if PCPRE.load(RX) > 0 { if !self.r1p_try(c) { return 0; } }
        let e = PE.with(|z| z.get()); if e < 2 { return 0; }
        PC_TRY.fetch_add(1, RX);
        let mut sigs = self.pc_sigs(c, e); if sigs.is_empty() { PC_FNC.fetch_add(1, RX); return if PCFAIL.load(RX) > 0 { 3 } else { 0 }; }
        let mut st = PcSt { used: vec![false; sigs.len()], ..Default::default() }; let mut path = Vec::new();
        let m0 = self.rows.len(); let ok = self.pc_rec(lpc.clone(), &mut sigs, e, &mut st, &[], &mut path); PC_GROW.fetch_add(st.grow, RX); self.rows.truncate(m0);
        if !ok { if st.fail_nc { PC_FNC.fetch_add(1, RX); } else { PC_FCAP.fetch_add(1, RX); } return if PCFAIL.load(RX) > 0 { 3 } else { 0 }; }
        let dom: usize = sigs.iter().zip(st.used.iter()).filter(|x| *x.1).map(|x| x.0.ndom).sum();
        let su = st.used.iter().filter(|&&x| x).count();
        let (asz, bsz): (usize, usize) = sigs.iter().zip(st.used.iter()).filter(|x| *x.1).map(|x| (x.0.am.len(), x.0.bm.len())).fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        PC_OK.fetch_add(1, RX); PC_NODES.fetch_add(st.nodes, RX); PC_LEAVES.fetch_add(st.leaves, RX); PC_EMPTY.fetch_add(st.empty, RX); PC_LEM.fetch_add(st.lem, RX); PC_CUTS.fetch_add(st.cuts, RX);
        PC_DOM.fetch_add(dom as u64, RX); PC_SUSED.fetch_add(su as u64, RX); PC_AS.fetch_add(asz as u64, RX); PC_BS.fetch_add(bsz as u64, RX); PC_SIG.fetch_add(sigs.len() as u64, RX);
        PCN.with(|z| z.set(st.nodes));
        if PCLOG.load(RX) > 0 { println!("PCELL e={} sig={} used={} nodes={} leaves={} empty={} cuts={} lem={} dom={} A={} B={}", e, sigs.len(), su, st.nodes, st.leaves, st.empty, st.cuts, st.lem, dom, asz, bsz); }
        2
    }
}
fn pc_post(sub: u64, tag: usize) { if tag == 3 { if PCLOG.load(RX) > 0 { println!("PFAIL sub={}", sub); } return; } let p = PCN.with(|z| z.get()); PC_ORA.fetch_add(p.min(sub), RX); if p > sub { PC_WORSE.fetch_add(1, RX); } if PCLOG.load(RX) > 0 { println!("PPOST sub={} pc={}", sub, p); } }
fn pc_report(tag: &str, nodes: u64) {
    let (c2, s2) = (SH_CNT[2].load(RX), SH_SUB[2].load(RX)); let pn = PC_NODES.load(RX); let ok = PC_OK.load(RX).max(1) as f64;
    let t1 = nodes - s2 + pn; let t2 = nodes - s2 + PC_ORA.load(RX);
    println!("PCSTAT {} failcells={} failsub={} prod={} tried={} ok={} fail_cap={} fail_nocand={} repl_cells={} prod_nodes_replaced={} pc_nodes={} tree_always={} ratio_always={:.3} tree_oracle={} ratio_oracle={:.3} worse_cells={} grow_events={} | per ok cell: leaves={:.2} empty={:.2} cuts={:.2} lem={:.2} dom={:.2} sig={:.1} s_used={:.2} A={:.2} B={:.2}",
        tag, SH_CNT[3].load(RX), SH_SUB[3].load(RX), nodes, PC_TRY.load(RX), PC_OK.load(RX), PC_FCAP.load(RX), PC_FNC.load(RX), c2, s2, pn, t1, nodes as f64 / t1.max(1) as f64, t2, nodes as f64 / t2.max(1) as f64, PC_WORSE.load(RX), PC_GROW.load(RX),
        PC_LEAVES.load(RX) as f64 / ok, PC_EMPTY.load(RX) as f64 / ok, PC_CUTS.load(RX) as f64 / ok, PC_LEM.load(RX) as f64 / ok, PC_DOM.load(RX) as f64 / ok, PC_SIG.load(RX) as f64 / ok, PC_SUSED.load(RX) as f64 / ok, PC_AS.load(RX) as f64 / ok, PC_BS.load(RX) as f64 / ok);
}

// ======================= R1_IDEAS mode 9: witness-reuse ceiling of a K-ary "argmax" split =======================
// For every production node: N = subtree nodes, D = number of distinct witnesses at its leaves.  If a subtree is replaced by one K-ary split
// node with D children (one convex piece per distinct witness; coverage certified by argmax of affine functions), it costs 1 + D nodes
// (1 if D = 1: the cell is inside one witness polytope).  best(node) = min(1 + sum best(children), that).  This is an UPPER BOUND on the
// node saving of any scheme that uses each production witness once per piece; realisability (affine psi) is not tested here.
thread_local! { static LEAFW: std::cell::RefCell<Vec<u64>> = std::cell::RefCell::new(Vec::new()); static RZACC: std::cell::RefCell<Vec<[u64; 7]>> = std::cell::RefCell::new(Vec::new()); static RZBEST: std::cell::Cell<[u64; 7]> = std::cell::Cell::new([0; 7]); }
const RZD: [u64; 7] = [1, 2, 4, 8, 16, 32, u64::MAX];
static RZ_H: [AtomicU64; 8] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
fn rec_leaf(e: &Eng, w: usize, mi: &[i64; NM]) { if (R1MODE.load(RX) == 14 || SEEDREC.load(RX) > 0) && FAM_ACTIVE.load(RX) == 0 { LEAFL.with(|v| v.borrow_mut().push((w, e.n - 1, *mi))); } if R1MODE.load(RX) != 9 { return; } let mut b = Vec::new(); e.enc_wit(w, mi, &mut b); let h = fnv(FNV0, &b); LEAFW.with(|v| v.borrow_mut().push(h)); }
fn reuse_enter() -> usize { RZACC.with(|a| a.borrow_mut().push([0; 7])); LEAFW.with(|v| v.borrow().len()) }
fn reuse_exit(s0: usize, n: u64) {
    let d = LEAFW.with(|v| { let v = v.borrow(); let mut x: Vec<u64> = v[s0..].to_vec(); x.sort_unstable(); x.dedup(); x.len() as u64 });
    let acc = RZACC.with(|a| a.borrow_mut().pop().unwrap());
    let comp = if d <= 1 { 1 } else { 1 + d }; let mut best = [0u64; 7];
    for q in 0..7 { best[q] = if d <= RZD[q] { (1 + acc[q]).min(comp) } else { 1 + acc[q] }; }
    let top = RZACC.with(|a| { let mut a = a.borrow_mut(); if let Some(t) = a.last_mut() { for q in 0..7 { t[q] += best[q]; } false } else { true } });
    if top { RZBEST.with(|z| z.set(best)); }
    if n >= 8 { let r = n as f64 / d.max(1) as f64; let b = if r < 2.0 { 0 } else if r < 4.0 { 1 } else if r < 8.0 { 2 } else if r < 16.0 { 3 } else if r < 32.0 { 4 } else if r < 64.0 { 5 } else if r < 128.0 { 6 } else { 7 }; RZ_H[b].fetch_add(1, RX); }
    if n >= 200 && RZLOG.load(RX) > 0 { println!("RZNODE N={} D={}", n, d); }
}
static RZLOG: AtomicU64 = AtomicU64::new(0);
fn rz_report(tag: &str, nodes: u64) { let b = RZBEST.with(|z| z.get()); let nd = LEAFW.with(|v| { let mut x = v.borrow().clone(); x.sort_unstable(); x.dedup(); x.len() });
    println!("RZSTAT {} prod={} distinct_witnesses_item={} best_tree_by_Dmax(1,2,4,8,16,32,inf)={:?} ratios={:?} hist_N/D={:?}", tag, nodes, nd, b, b.iter().map(|&x| format!("{:.2}", nodes as f64 / x.max(1) as f64)).collect::<Vec<_>>(), RZ_H.iter().map(|x| x.load(RX)).collect::<Vec<_>>()); }
// ======================= R1_IDEAS mode 10: realisability of ONE K-ary argmax split at the item root =======================
// Labels = distinct production leaf witnesses.  Samples = leaf centres + points 90% of the way to random extreme points of the leaf.
// ok(p) = labels whose witness polytope contains p (all facets >= -1e-10).  Multiclass perceptron finds affine psi_l with argmax in ok(p).
// Then every label region Q_l = root cell ∩ {psi_l >= psi_k for all k} is checked by LP: every facet of witness l is >= -tol on Q_l.
static AMEP: AtomicU64 = AtomicU64::new(400); static AMNS: AtomicU64 = AtomicU64::new(6); static AMGAM: AtomicU64 = AtomicU64::new(0);
thread_local! { static AML: std::cell::RefCell<Vec<(usize, usize, [i64; NM])>> = std::cell::RefCell::new(Vec::new());
    static AMH: std::cell::RefCell<std::collections::HashMap<u64, usize>> = std::cell::RefCell::new(std::collections::HashMap::new());
    static AMS: std::cell::RefCell<Vec<(usize, [f64; K])>> = std::cell::RefCell::new(Vec::new());
    static AMCNT: std::cell::RefCell<Vec<u64>> = std::cell::RefCell::new(Vec::new()); }
fn rec_leaf2(e: &Eng, w: usize, k: usize, mi: &[i64; NM], c: &[f64; K]) {
    if R1MODE.load(RX) != 10 && R1MODE.load(RX) != 11 { return; }
    let mut b = Vec::new(); e.enc_wit(w, mi, &mut b); let h = fnv(FNV0, &b);
    let li = AMH.with(|m| { let mut m = m.borrow_mut(); let n = m.len(); *m.entry(h).or_insert(n) });
    AML.with(|v| { let mut v = v.borrow_mut(); if li == v.len() { v.push((w, k, *mi)); } });
    AMCNT.with(|v| { let mut v = v.borrow_mut(); if li == v.len() { v.push(0); } v[li] += 1; });
    AMS.with(|s| s.borrow_mut().push((li, *c)));
    let ns = AMNS.load(RX) as usize; let mut st: u64 = 0x9E3779B97F4A7C15 ^ (h.rotate_left(7));
    for _ in 0..ns { let mut f = zf(); for v in 0..e.nv { st ^= st << 13; st ^= st >> 7; st ^= st << 17; f[1 + v] = ((st >> 11) as f64 / (1u64 << 53) as f64) - 0.5; }
        if let Some((_, x)) = e.lin_max(&f) { let mut p = [0.0; K]; for v in 0..e.nv { p[v] = c[v] + 0.9 * (x[v] - c[v]); } AMS.with(|s| s.borrow_mut().push((li, p))); } }
}
impl Eng {
    fn argmax_root(&mut self, tag: &str) {
        let labels = AML.with(|v| v.borrow().clone()); let samples = AMS.with(|s| s.borrow().clone()); let cnt = AMCNT.with(|v| v.borrow().clone());
        let d = labels.len(); let nv = self.nv; if d == 0 { return; }
        let facs: Vec<Vec<Form>> = labels.iter().map(|&(w, k, mi)| self.facets(w, k, &mi)).collect();
        // ok sets
        let ok: Vec<Vec<bool>> = samples.iter().map(|(_, p)| facs.iter().map(|fs| fs.iter().all(|g| feval(g, p) >= -1e-10)).collect()).collect();
        let nok_own = samples.iter().zip(ok.iter()).filter(|((l, _), o)| !o[*l]).count();
        let avg_ok = ok.iter().map(|o| o.iter().filter(|&&x| x).count()).sum::<usize>() as f64 / samples.len().max(1) as f64;
        // perceptron (averaged), features (1, p)
        let mut psi = vec![[0.0f64; K]; d]; let mut acc = vec![[0.0f64; K]; d]; let gam = AMGAM.load(RX) as f64 * 1e-4;
        let phi = |p: &[f64; K]| -> [f64; K] { let mut f = [0.0; K]; f[0] = 1.0; for v in 0..nv { f[1 + v] = p[v]; } f };
        let dot = |a: &[f64; K], b: &[f64; K]| -> f64 { let mut s = 0.0; for i in 0..=nv { s += a[i] * b[i]; } s };
        let mut last_err = usize::MAX; let mut ep_used = 0; let mut order: Vec<usize> = (0..samples.len()).collect(); let mut st: u64 = 12345;
        for ep in 0..AMEP.load(RX) as usize { let mut err = 0usize; ep_used = ep + 1;
            for i in (1..order.len()).rev() { st ^= st << 13; st ^= st >> 7; st ^= st << 17; let j = (st % (i as u64 + 1)) as usize; order.swap(i, j); }
            for &si in &order { let f = phi(&samples[si].1); let o = &ok[si];
                let (mut bi, mut bv) = (usize::MAX, f64::NEG_INFINITY); let (mut ti, mut tv) = (usize::MAX, f64::NEG_INFINITY);
                for l in 0..d { let v = dot(&psi[l], &f); if o[l] { if v > tv { tv = v; ti = l; } } else if v > bv { bv = v; bi = l; } }
                if ti == usize::MAX { continue; }
                if bi != usize::MAX && bv >= tv - gam { err += 1; for q in 0..=nv { psi[ti][q] += f[q]; psi[bi][q] -= f[q]; } } }
            for l in 0..d { for q in 0..=nv { acc[l][q] += psi[l][q]; } }
            last_err = err; if err == 0 { break; } }
        let use_avg = last_err != 0; let psf: Vec<[f64; K]> = if use_avg { acc.clone() } else { psi.clone() };
        let mut train_err = 0usize; for (si, (_, p)) in samples.iter().enumerate() { let f = phi(p); let mut bi = 0; let mut bv = f64::NEG_INFINITY; for l in 0..d { let v = dot(&psf[l], &f); if v > bv { bv = v; bi = l; } } if !ok[si][bi] { train_err += 1; } }
        // LP verification of every region
        let m0 = self.rows.len(); let (mut nonempty, mut good, mut badl, mut bad_leaves) = (0usize, 0usize, 0usize, 0u64); let mut worst = 0.0f64; let mut nbr_sum = 0usize;
        for l in 0..d {
            for k in 0..d { if k == l { continue; } let mut g = zf(); g[0] = psf[l][0] - psf[k][0]; for v in 0..nv { g[1 + v] = psf[l][1 + v] - psf[k][1 + v]; } self.push(&g); }
            let mut lp = Lp { ids: [0; K], binv: [[0.0; K]; K], lam: [0.0; K], y: [0.0; K], piv: 0 }; self.cold(&mut lp); let t0 = self.tol; self.tol = 1e-12;
            let alive = self.lp_solve(&mut lp); self.tol = t0;
            if alive { nonempty += 1; let mut okl = true; let mut wv = 0.0f64;
                for g in &facs[l] { if g[1..].iter().all(|&x| x == 0.0) { continue; } if let Some((v, _)) = self.lin_max(&fneg(g)) { let mut nn = 0.0; for q in 1..=nv { nn += g[q] * g[q]; } let v = v / nn.sqrt(); if v > 1e-9 { okl = false; if v > wv { wv = v; } } } }
                if okl { good += 1; } else { badl += 1; bad_leaves += cnt[l]; if wv > worst { worst = wv; } }
                // neighbours actually binding: rows with positive value range crossing zero are not counted here (reported as D-1 upper bound)
                nbr_sum += d - 1; }
            self.rows.truncate(m0);
        }
        println!("AMSTAT {} prod_leaves={} D={} samples={} own_label_not_ok={} avg_ok={:.2} epochs={} last_epoch_err={} train_err={} ({:.4}) regions_nonempty={} regions_good={} regions_bad={} leaves_of_bad_labels={} worst_violation={:.3e} est_tree(1+D+bad_leaves)={}",
            tag, cnt.iter().sum::<u64>(), d, samples.len(), nok_own, avg_ok, ep_used, last_err, train_err, train_err as f64 / samples.len().max(1) as f64, nonempty, good, badl, bad_leaves, worst, 1 + nonempty as u64 + bad_leaves);
        let _ = nbr_sum;
    }
}

// ======================= R1_IDEAS mode 11: exact LP (glpsol, cutting planes) for the argmax split on samples, then LP verification of regions ============
// LP: variables psi_k (13 each, |psi| <= 1e4), slack s_p >= 0 per sample; for sample p with target label t(p) (its production leaf label, or after
// relabelling the best ok label) and every label l NOT containing p:  psi_t . phi(p) - psi_l . phi(p) + s_p >= 1.  minimise sum s_p.
// Constraints are added lazily (most violated first).  s = 0 on all samples is necessary for a valid argmax split; the regions are then verified
// exactly in f64 by LP over the cell (every facet of witness l >= -1e-9 on {psi_l >= psi_k for all k}).
static AMOUTER: AtomicU64 = AtomicU64::new(1); static AMINT: AtomicU64 = AtomicU64::new(0); static AMROUNDS: AtomicU64 = AtomicU64::new(40); static AMADD: AtomicU64 = AtomicU64::new(12); static AMRELAB: AtomicU64 = AtomicU64::new(0);
impl Eng {
    fn am_verify(&mut self, psf: &[[f64; K]], facs: &[Vec<Form>], cnt: &[u64], cex: &mut Vec<[f64; K]>) -> (usize, usize, usize, u64, f64, usize) {
        let d = psf.len(); let nv = self.nv; let m0 = self.rows.len(); let (mut nonempty, mut good, mut badl, mut bad_leaves) = (0usize, 0usize, 0usize, 0u64); let mut worst = 0.0f64; let mut nbr = 0usize;
        for l in 0..d {
            let mut pushed = Vec::new();
            for k in 0..d { if k == l { continue; } let mut g = zf(); g[0] = psf[l][0] - psf[k][0]; for v in 0..nv { g[1 + v] = psf[l][1 + v] - psf[k][1 + v]; } self.push(&g); pushed.push(g); }
            let mut lp = Lp { ids: [0; K], binv: [[0.0; K]; K], lam: [0.0; K], y: [0.0; K], piv: 0 }; self.cold(&mut lp); let t0 = self.tol; self.tol = 1e-12;
            let alive = self.lp_solve(&mut lp); self.tol = t0;
            if alive { nonempty += 1; let mut okl = true; let mut wv = 0.0f64;
                let mut bx: Option<[f64; K]> = None; for g in &facs[l] { if g[1..].iter().all(|&x| x == 0.0) { continue; } if let Some((v, xx)) = self.lin_max(&fneg(g)) { let mut nn = 0.0; for q in 1..=nv { nn += g[q] * g[q]; } let v = v / nn.sqrt(); if v > 1e-9 { okl = false; if v > wv { wv = v; let mut p = [0.0; K]; for q in 0..nv { p[q] = xx[q]; } bx = Some(p); } } } }
                if let Some(p) = bx { cex.push(p); }
                // neighbour count: region rows that are not redundant (max of -row over the region > 0 means the row is binding somewhere)
                for g in &pushed { if let Some((v, _)) = self.lin_max(&fneg(g)) { if v > -1e-9 { nbr += 1; } } }
                if okl { good += 1; } else { badl += 1; bad_leaves += cnt[l]; if wv > worst { worst = wv; } } }
            self.rows.truncate(m0);
        }
        (nonempty, good, badl, bad_leaves, worst, nbr)
    }
    fn argmax_lp(&mut self, tag: &str, dir: &str) {
        let labels = AML.with(|v| v.borrow().clone()); let samples = AMS.with(|s| s.borrow().clone()); let cnt = AMCNT.with(|v| v.borrow().clone());
        let d = labels.len(); let nv = self.nv; let ns = samples.len(); if d == 0 { return; }
        let facs: Vec<Vec<Form>> = labels.iter().map(|&(w, k, mi)| self.facets(w, k, &mi)).collect();
        let ok: Vec<Vec<bool>> = samples.iter().map(|(_, p)| facs.iter().map(|fs| fs.iter().all(|g| feval(g, p) >= -1e-10)).collect()).collect();
        let phi = |p: &[f64; K]| -> [f64; K] { let mut f = [0.0; K]; f[0] = 1.0; for v in 0..nv { f[1 + v] = p[v]; } f };
        let dot = |a: &[f64; K], b: &[f64; K]| -> f64 { let mut s = 0.0; for i in 0..=nv { s += a[i] * b[i]; } s };
        let mut tgt: Vec<usize> = samples.iter().map(|x| x.0).collect();
        let mut psi = vec![[0.0f64; K]; d]; let mut slack = vec![0.0f64; ns];
        { let mut pc = vec![[0.0f64; K]; d]; let mut acc = vec![[0.0f64; K]; d]; let mut order: Vec<usize> = (0..ns).collect(); let mut st: u64 = 777;
          for _ in 0..AMEP.load(RX) as usize { for i in (1..order.len()).rev() { st ^= st << 13; st ^= st >> 7; st ^= st << 17; let j = (st % (i as u64 + 1)) as usize; order.swap(i, j); }
            for &si in &order { let f = phi(&samples[si].1); let o = &ok[si]; let (mut bi, mut bv) = (usize::MAX, f64::NEG_INFINITY); let (mut ti, mut tv) = (usize::MAX, f64::NEG_INFINITY);
              for l in 0..d { let v = dot(&pc[l], &f); if o[l] { if v > tv { tv = v; ti = l; } } else if v > bv { bv = v; bi = l; } }
              if ti != usize::MAX && bi != usize::MAX && bv >= tv { for q in 0..=nv { pc[ti][q] += f[q]; pc[bi][q] -= f[q]; } } }
            for l in 0..d { for q in 0..=nv { acc[l][q] += pc[l][q]; } } }
          let mut mx = 1e-300f64; for l in 0..d { for q in 0..=nv { mx = mx.max(acc[l][q].abs()); } } for l in 0..d { for q in 0..=nv { psi[l][q] = acc[l][q] / mx * 100.0; } }
          for si in 0..ns { let f = phi(&samples[si].1); let mut bt = tgt[si]; let mut bv = f64::NEG_INFINITY; for l in 0..d { if ok[si][l] { let v = dot(&psi[l], &f); if v > bv { bv = v; bt = l; } } } tgt[si] = bt; } }
        let mut cons: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
        let lpf = format!("{}/am.lp", dir); let solf = format!("{}/am.sol", dir);
        let mut samples = samples; let mut ok = ok; let mut ns = ns;
        for outer in 0..AMOUTER.load(RX) as usize {
        let mut last = (0usize, 0.0f64); let mut rounds = 0;
        for rd in 0..AMROUNDS.load(RX) as usize { rounds = rd + 1;
            // add most violated constraints per sample
            let mut added = 0usize;
            for si in 0..ns { let f = phi(&samples[si].1); let t = tgt[si]; let vt = dot(&psi[t], &f);
                let mut vs: Vec<(f64, usize)> = (0..d).filter(|&l| !ok[si][l]).map(|l| (dot(&psi[l], &f) - vt + 1.0 - slack[si], l)).filter(|x| x.0 > 1e-7).collect();
                vs.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
                for &(_, l) in vs.iter().take(AMADD.load(RX) as usize) { if cons.insert((si, l)) { added += 1; } } }
            if added == 0 { break; }
            // write LP
            { let mut w = std::io::BufWriter::new(std::fs::File::create(&lpf).unwrap());
              writeln!(w, "Minimize").unwrap(); write!(w, " obj:").unwrap(); for si in 0..ns { write!(w, " + s{}", si).unwrap(); if si % 20 == 19 { writeln!(w).unwrap(); } } writeln!(w, "\nSubject To").unwrap();
              let mut ci = 0; for &(si, l) in cons.iter() { let t = tgt[si]; let f = phi(&samples[si].1); write!(w, " c{}:", ci).unwrap(); ci += 1;
                  for q in 0..=nv { if f[q] != 0.0 { write!(w, " + {:.12e} p{}_{} - {:.12e} p{}_{}", f[q], t, q, f[q], l, q).unwrap(); } } writeln!(w, " + s{} >= 1", si).unwrap(); }
              writeln!(w, "Bounds").unwrap(); for k in 0..d { for q in 0..=nv { writeln!(w, " -1e4 <= p{}_{} <= 1e4", k, q).unwrap(); } } writeln!(w, "End").unwrap(); }
            let mut ga: Vec<&str> = vec!["--lp", &lpf, "--write", &solf]; if AMINT.load(RX) > 0 { ga.push("--interior"); } let st = std::process::Command::new("/opt/homebrew/bin/glpsol").args(&ga).stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).status();
            if st.is_err() { println!("AMLP glpsol failed to start"); return; }
            // read columns in order of first appearance in the LP: glpsol numbers columns by first appearance; parse the names via --wcpxlp is heavy, so re-derive order
            let txt = std::fs::read_to_string(&solf).unwrap_or_default();
            let mut order: Vec<String> = Vec::new(); { let lp = std::fs::read_to_string(&lpf).unwrap(); let mut seen = std::collections::HashSet::new();
                for tok in lp.split(|c: char| c.is_whitespace() || c == ':') { if (tok.starts_with('s') || tok.starts_with('p')) && tok.len() > 1 && tok[1..2].chars().all(|c| c.is_ascii_digit()) { if seen.insert(tok.to_string()) { order.push(tok.to_string()); } } } }
            let mut obj = f64::NAN; let mut vals: Vec<f64> = Vec::new(); let mut ipt = false;
            for l in txt.lines() { let f: Vec<&str> = l.split_whitespace().collect(); if f.is_empty() { continue; }
                if f[0] == "s" && f.len() >= 2 { ipt = f[1] == "ipt"; obj = f[f.len() - 1].parse().unwrap_or(f64::NAN); }
                if f[0] == "j" && f.len() >= 4 { let j: usize = f[1].parse().unwrap(); if vals.len() < j { vals.resize(j, 0.0); } vals[j - 1] = f[if ipt { 2 } else { 3 }].parse().unwrap_or(0.0); } }
            if vals.len() != order.len() { println!("AMLP parse mismatch vals={} names={}", vals.len(), order.len()); return; }
            for (nm, &v) in order.iter().zip(vals.iter()) { if let Some(r) = nm.strip_prefix('s') { slack[r.parse::<usize>().unwrap()] = v; } else { let r = &nm[1..]; let mut it = r.split('_'); let k: usize = it.next().unwrap().parse().unwrap(); let q: usize = it.next().unwrap().parse().unwrap(); psi[k][q] = v; } }
            let nbad = slack.iter().filter(|&&x| x > 1e-6).count(); last = (nbad, obj);
            println!("AMLP round {} constraints={} added={} obj={:.4} samples_with_slack={}", rd, cons.len(), added, obj, nbad);
            if AMRELAB.load(RX) > 0 { for si in 0..ns { let f = phi(&samples[si].1); let mut bt = tgt[si]; let mut bv = f64::NEG_INFINITY; for l in 0..d { if ok[si][l] { let v = dot(&psi[l], &f); if v > bv { bv = v; bt = l; } } } if bt != tgt[si] { tgt[si] = bt; cons.retain(|&(s2, _)| s2 != si); } } }
        }
        // full check on samples
        let mut err = 0usize; for si in 0..ns { let f = phi(&samples[si].1); let mut bi = 0; let mut bv = f64::NEG_INFINITY; for l in 0..d { let v = dot(&psi[l], &f); if v > bv { bv = v; bi = l; } } if !ok[si][bi] { err += 1; } }
        let mut cex: Vec<[f64; K]> = Vec::new();
        let (ne, good, badl, badlv, worst, nbr) = self.am_verify(&psi, &facs, &cnt, &mut cex);
        println!("AMLPSTAT {} outer={} prod_leaves={} D={} samples={} rounds={} lp_obj={:.4} lp_samples_with_slack={} argmax_sample_err={} regions_nonempty={} regions_good={} regions_bad={} leaves_of_bad_labels={} worst={:.3e} mean_binding_rows_per_region={:.1} new_cex={}",
            tag, outer, cnt.iter().sum::<u64>(), d, ns, rounds, last.1, last.0, err, ne, good, badl, badlv, worst, nbr as f64 / ne.max(1) as f64, cex.len());
        if last.0 > 0 || cex.is_empty() { break; }
        for p in cex { let o: Vec<bool> = facs.iter().map(|fs| fs.iter().all(|g| feval(g, &p) >= -1e-10)).collect(); if !o.iter().any(|&x| x) { println!("AMLP cex point in no witness (outside item domain?)"); continue; }
            let f = phi(&p); let mut bt = 0; let mut bv = f64::NEG_INFINITY; for l in 0..d { if o[l] { let v = dot(&psi[l], &f); if v > bv { bv = v; bt = l; } } }
            samples.push((bt, p)); ok.push(o); tgt.push(bt); slack.push(0.0); ns += 1; }
        }
    }
}

// ======================= CUTTREE (2027-01-02): per-cell best-of, family-restricted cut tree in the REAL production grammar =======================
// mode 12 (measure): at every maximal cell that passes the family prefilter (r1p_try), run the production subtree (counted) and then a SHADOW run of
//   the same production recursion with the witness candidates restricted to the family W(s,m) (outer laps of s frozen, lap of runner e free; plus the
//   cascade witness for e = n), family grown dynamically.  Both are ordinary production nodes, so their counts are in the same units.  Output CUTCELL lines.
// mode 13 (apply): read dec=FILE (lines "keyhex R|P"); on an R cell run the restricted recursion FOR REAL (stream emitted), else the production subtree.
static FAM_ACTIVE: AtomicU64 = AtomicU64::new(0); static FAM_CAPN: AtomicU64 = AtomicU64::new(u64::MAX); static FAM_FAILED: AtomicU64 = AtomicU64::new(0); static FAM_GROW: AtomicU64 = AtomicU64::new(0);
static FAM_DBG: AtomicU64 = AtomicU64::new(0); static FAM_W2: AtomicU64 = AtomicU64::new(64); thread_local! { static DPACC: std::cell::RefCell<Vec<[u64; 3]>> = std::cell::RefCell::new(Vec::new()); }
static TAMPER: AtomicU64 = AtomicU64::new(0); static TAMPER_N: AtomicU64 = AtomicU64::new(0); static TAMPER_HIT: AtomicU64 = AtomicU64::new(0);
static NOCUT: AtomicU64 = AtomicU64::new(0); static MINPN: AtomicU64 = AtomicU64::new(2); static SEEDREC: AtomicU64 = AtomicU64::new(0); static REUSE: AtomicU64 = AtomicU64::new(0); static DMAX: AtomicU64 = AtomicU64::new(64);
thread_local! { static LEAFL: std::cell::RefCell<Vec<(usize, usize, [i64; NM])>> = std::cell::RefCell::new(Vec::new()); static FAMW: std::cell::RefCell<Vec<(usize, [i64; NM])>> = std::cell::RefCell::new(Vec::new()); }
static CUT_INSIDE: AtomicU64 = AtomicU64::new(0);
thread_local! { static FAMS: std::cell::RefCell<(usize, Vec<(usize, [i64; 8], PSig)>)> = std::cell::RefCell::new((0, Vec::new())); static FAM_MISS: std::cell::Cell<u64> = std::cell::Cell::new(0); static FAM_KEPT: std::cell::Cell<[u64; 3]> = std::cell::Cell::new([0; 3]);
}
static DECG: std::sync::OnceLock<std::collections::HashMap<u64, u8>> = std::sync::OnceLock::new();
fn feq(a: &Form, b: &Form) -> bool { (0..=MV).all(|i| (a[i] - b[i]).abs() < 1e-9) }
fn cut_key(c: &[f64; K], nv: usize) -> u64 { let mut h = FNV0; for v in 0..=nv { h = fnv(h, &c[v].to_bits().to_le_bytes()); } h }
impl Eng {
    fn fam_match(&self, cd: &(f64, usize, usize, [i64; NM]), e: usize, sigs: &[(usize, [i64; 8], PSig)]) -> Option<usize> {
        let n = self.n; let (_, w, _k, mi) = cd; if mi[0] < 0 { return None; }
        let full = (1i64 << (n - 1)) - 1; let casc = (1i64 << (n - 2)) - 1; let mask = mi[1];
        let last = if mask == full { n } else if e == n && mask == casc { n - 1 } else { return None };
        sigs.iter().position(|(sw, l, _)| *sw == *w && (2..=last).all(|i| i == e || mi[i] == l[i]))
    }
    fn fam_filter(&mut self, cands: Vec<(f64, usize, usize, [i64; NM])>, c: &[f64; K]) -> Vec<(f64, usize, usize, [i64; NM])> {
        if REUSE.load(RX) > 0 { let v: Vec<_> = FAMW.with(|f| { let f = f.borrow(); cands.iter().filter(|cd| f.iter().any(|(w, mi)| *w == cd.1 && *mi == cd.3)).cloned().collect() }); return if v.is_empty() { cands } else { v }; }
        let (e, mut sigs) = FAMS.with(|f| f.borrow().clone());
        loop {
            let v: Vec<_> = cands.iter().filter(|cd| self.fam_match(cd, e, &sigs).is_some()).cloned().collect();
            if !v.is_empty() || FAM_GROW.load(RX) >= 2000 { FAMS.with(|f| f.borrow_mut().1 = sigs); return v; }
            let ns = self.pc_sigs_k(c, e); let k0 = sigs.len();
            for (w, l, s) in ns { if !sigs.iter().any(|(sw, sl, _)| *sw == w && *sl == l) { sigs.push((w, l, s)); } }
            if sigs.len() == k0 { FAMS.with(|f| f.borrow_mut().1 = sigs); return v; }
            FAM_GROW.fetch_add(1, RX);
        }
    }
    // kept facets (non-dominated pair rows of the family witness, = pc_rows) of a candidate, or None if the candidate is not a family witness / some kept row is not a production facet
    fn fam_kept(&self, fs: &[Form], cd: &(f64, usize, usize, [i64; NM])) -> Option<Vec<Form>> {
        if REUSE.load(RX) > 0 { return Some(fs.to_vec()); }
        let (e, idx, s) = FAMS.with(|f| { let f = f.borrow(); let e = f.0; let i = self.fam_match(cd, e, &f.1)?; Some((e, i, f.1[i].2.clone())) })?;
        let mi = &cd.3; let n = self.n; let casc = (1i64 << (n - 2)) - 1;
        let m = if e == n && mi[1] == casc { CASC } else { mi[e] };
        let _ = idx; let kr = self.pc_rows(&s, e, m);
        let mut ok = true; for g in &kr { if !fs.iter().any(|x| feq(x, g)) { ok = false; break; } }
        FAM_KEPT.with(|z| { let mut a = z.get(); if ok { a[0] += 1; a[1] += kr.len() as u64; a[2] += fs.len() as u64; } else { FAM_MISS.with(|q| q.set(q.get() + 1)); } z.set(a); });
        if !ok { if FAM_DBG.load(RX) > 0 { FAM_DBG.fetch_sub(1, RX); let cas = e == n && mi[1] == casc; println!("FAMMISS e={} casc={} m={} nfs={} nkr={}", e, cas, m, fs.len(), kr.len()); for g in &kr { if !fs.iter().any(|x| x == g) { println!("  kr-not-in-fs {:?}", g); } } for x in fs { println!("  fs {:?}", x); } } return None; }
        Some(fs.iter().filter(|x| kr.iter().any(|g| feq(g, *x))).cloned().collect())
    }
    fn fam_init(&mut self, c: &[f64; K], e: usize) { let sg = self.pc_sigs_k(c, e); FAMS.with(|f| *f.borrow_mut() = (e, sg)); FAM_GROW.store(0, RX); FAM_FAILED.store(0, RX); }
    fn solve2(&mut self, lp: Lp, depth: usize, ppts: &[[f64; K]], prow: usize) {
        let mode = R1MODE.load(RX);
        if FAM_ACTIVE.load(RX) > 0 { let k0 = FAMS.with(|f| f.borrow().1.len()); let w0 = FAMW.with(|f| f.borrow().len()); self.solve2_base(lp, depth, ppts, prow); FAMS.with(|f| f.borrow_mut().1.truncate(k0)); FAMW.with(|f| f.borrow_mut().truncate(w0)); return; }
        if (mode == 14 || mode == 15) && !self.trunc && FAM_ACTIVE.load(RX) == 0 {
            let c = lp.y; let nv = self.nv; let key = cut_key(&c, nv);
            if mode == 15 {
                let dv = DECG.get().and_then(|m| m.get(&key).cloned());
                if dv == Some(1) {
                    let pass = self.r1p_try(&c); let e = PE.with(|z| z.get());
                    if pass { self.fam_init(&c, e); FAM_CAPN.store(u64::MAX, RX); FAM_ACTIVE.store(1, RX); self.solve2_base(lp, depth, ppts, prow); FAM_ACTIVE.store(0, RX); return; }
                }
                if dv == Some(2) {
                    let sv = (self.nodes, self.leaves, self.pieces, self.ncert, self.ncert0, self.bad, self.unres, self.residual, self.forced, self.hardfail, self.anomalies, self.first_bad.clone(), self.first_unres.clone(), self.qmode, self.lps);
                    let swv = self.sw.take(); self.qmode = false; let m0 = self.rows.len();
                    SEEDREC.store(1, RX); let s0 = LEAFL.with(|v| v.borrow().len());
                    self.solve2_base(lp.clone(), depth, ppts, prow);
                    SEEDREC.store(0, RX);
                    let seeds: Vec<(usize, [i64; NM])> = LEAFL.with(|v| { let mut v = v.borrow_mut(); let mut o: Vec<(usize, [i64; NM])> = Vec::new(); for (w, _k, mi) in v[s0..].iter() { if !o.iter().any(|(w2, m2)| w2 == w && m2 == mi) { o.push((*w, *mi)); } } v.truncate(s0); o });
                    self.nodes = sv.0; self.leaves = sv.1; self.pieces = sv.2; self.ncert = sv.3; self.ncert0 = sv.4; self.bad = sv.5; self.unres = sv.6; self.residual = sv.7; self.forced = sv.8; self.hardfail = sv.9; self.anomalies = sv.10; self.first_bad = sv.11; self.first_unres = sv.12; self.qmode = sv.13; self.lps = sv.14;
                    self.sw = swv; self.rows.truncate(m0);
                    FAMW.with(|f| *f.borrow_mut() = seeds); REUSE.store(1, RX); FAM_CAPN.store(u64::MAX, RX); FAM_ACTIVE.store(1, RX);
                    self.solve2_base(lp, depth, ppts, prow);
                    FAM_ACTIVE.store(0, RX); REUSE.store(0, RX); FAMW.with(|f| f.borrow_mut().clear());
                    return;
                }
                return self.solve2_base(lp, depth, ppts, prow);
            }
            // mode 14: DP over production nodes; acc stack
            println!("DPIN {:016x}", key);
            let attempt = if NOCUT.load(RX) > 0 { false } else { self.r1p_try(&c) }; let e = PE.with(|z| z.get());
            DPACC.with(|a| a.borrow_mut().push([0; 3]));
            let n0 = self.nodes; let s0 = LEAFL.with(|v| v.borrow().len());
            self.solve2_base(lp.clone(), depth, ppts, prow);
            let pn = self.nodes - n0; let acc = DPACC.with(|a| a.borrow_mut().pop().unwrap());
            let keep3 = [1 + acc[0], 1 + acc[1], 1 + acc[2]]; let keep = keep3[0]; let mut best = keep; let mut rn = 0u64; let mut rok = 0u8;
            if attempt && pn >= 2 && pn >= MINPN.load(RX) {
                let sv = (self.nodes, self.leaves, self.pieces, self.ncert, self.ncert0, self.bad, self.unres, self.residual, self.forced, self.hardfail, self.anomalies, self.first_bad.clone(), self.first_unres.clone(), self.qmode, self.lps);
                let swv = self.sw.take(); self.qmode = false; let m0 = self.rows.len();
                self.fam_init(&c, e); FAM_CAPN.store(self.nodes + 3 * pn + 20, RX); FAM_ACTIVE.store(1, RX);
                let rn0 = self.nodes; self.solve2_base(lp.clone(), depth, ppts, prow); FAM_ACTIVE.store(0, RX);
                rn = self.nodes - rn0;
                let ok = FAM_FAILED.load(RX) == 0 && self.bad == sv.5 && self.unres == sv.6 && self.residual == sv.7 && !self.trunc; rok = ok as u8;
                self.nodes = sv.0; self.leaves = sv.1; self.pieces = sv.2; self.ncert = sv.3; self.ncert0 = sv.4; self.bad = sv.5; self.unres = sv.6; self.residual = sv.7; self.forced = sv.8; self.hardfail = sv.9; self.anomalies = sv.10; self.first_bad = sv.11; self.first_unres = sv.12; self.qmode = sv.13; self.lps = sv.14;
                self.sw = swv; self.rows.truncate(m0); FAM_FAILED.store(0, RX);
                if ok && rn < keep { best = rn; }
            }
            // scheme 2 (realisable witness reuse): restricted run preferring the D distinct witnesses of the production subtree (family grows by production's own choice when none is valid)
            let mut r2 = 0u64; let mut r2ok = 0u8; let mut dd = 0usize; let mut best2 = best;
            if pn >= 2 && pn >= MINPN.load(RX) && DMAX.load(RX) > 0 {
                let seeds: Vec<(usize, [i64; NM])> = LEAFL.with(|v| { let v = v.borrow(); let mut o: Vec<(usize, [i64; NM])> = Vec::new(); for (w, _k, mi) in v[s0..].iter() { if !o.iter().any(|(w2, m2)| w2 == w && m2 == mi) { o.push((*w, *mi)); } } o });
                dd = seeds.len();
                if dd as u64 <= DMAX.load(RX) {
                    let sv = (self.nodes, self.leaves, self.pieces, self.ncert, self.ncert0, self.bad, self.unres, self.residual, self.forced, self.hardfail, self.anomalies, self.first_bad.clone(), self.first_unres.clone(), self.qmode, self.lps);
                    let swv = self.sw.take(); self.qmode = false; let m0 = self.rows.len();
                    FAMW.with(|f| *f.borrow_mut() = seeds); REUSE.store(1, RX); FAM_FAILED.store(0, RX); FAM_CAPN.store(self.nodes + 3 * pn + 20, RX); FAM_ACTIVE.store(1, RX);
                    let rn0 = self.nodes; self.solve2_base(lp, depth, ppts, prow); FAM_ACTIVE.store(0, RX); REUSE.store(0, RX);
                    r2 = self.nodes - rn0;
                    let ok = FAM_FAILED.load(RX) == 0 && self.bad == sv.5 && self.unres == sv.6 && self.residual == sv.7 && !self.trunc; r2ok = ok as u8;
                    self.nodes = sv.0; self.leaves = sv.1; self.pieces = sv.2; self.ncert = sv.3; self.ncert0 = sv.4; self.bad = sv.5; self.unres = sv.6; self.residual = sv.7; self.forced = sv.8; self.hardfail = sv.9; self.anomalies = sv.10; self.first_bad = sv.11; self.first_unres = sv.12; self.qmode = sv.13; self.lps = sv.14;
                    self.sw = swv; self.rows.truncate(m0); FAM_FAILED.store(0, RX); FAMW.with(|f| f.borrow_mut().clear());
                    if ok && r2 < best2 { best2 = r2; }
                }
            }
            let b0 = if rok == 1 && rn < keep3[0] { rn } else { keep3[0] };
            let b1 = if r2ok == 1 && r2 < keep3[1] { r2 } else { keep3[1] };
            let mut b2 = keep3[2]; if rok == 1 && rn < b2 { b2 = rn; } if r2ok == 1 && r2 < b2 { b2 = r2; }
            let _ = (best, best2);
            let top = DPACC.with(|a| { let mut a = a.borrow_mut(); if let Some(t) = a.last_mut() { t[0] += b0; t[1] += b1; t[2] += b2; false } else { true } });
            println!("DPNODE key={:016x} depth={} pn={} keep={} rn={} rok={} best={} att={} r2={} r2ok={} dd={} keep1={} keep2={} b1={} b2={}", key, depth, pn, keep3[0], rn, rok, b0, attempt as u8, r2, r2ok, dd, keep3[1], keep3[2], b1, b2);
            if top { println!("DPTOTAL prod={} best={} best1={} best2={}", pn, b0, b1, b2); }
            return;
        }
        if (mode == 12 || mode == 13) && !self.trunc && FAM_ACTIVE.load(RX) == 0 && CUT_INSIDE.load(RX) == 0 {
            let c = lp.y; let nv = self.nv;
            if self.r1p_try(&c) {
                let e = PE.with(|z| z.get()); let key = cut_key(&c, nv);
                if mode == 12 {
                    let (n0, k0, k00) = (self.nodes, self.ncert, self.ncert0);
                    CUT_INSIDE.store(1, RX); self.solve2_base(lp.clone(), depth, ppts, prow); CUT_INSIDE.store(0, RX);
                    let (pn, pk, pk0) = (self.nodes - n0, self.ncert - k0, self.ncert0 - k00);
                    // shadow restricted run
                    let sv = (self.nodes, self.leaves, self.pieces, self.ncert, self.ncert0, self.bad, self.unres, self.residual, self.forced, self.hardfail, self.anomalies, self.first_bad.clone(), self.first_unres.clone(), self.qmode, self.lps);
                    let swv = self.sw.take(); self.qmode = false; let m0 = self.rows.len();
                    self.fam_init(&c, e); FAM_CAPN.store(self.nodes + 3 * pn + 20, RX); FAM_ACTIVE.store(1, RX);
                    let (rn0, rk0, rk00) = (self.nodes, self.ncert, self.ncert0);
                    self.solve2_base(lp, depth, ppts, prow);
                    FAM_ACTIVE.store(0, RX);
                    let (rn, rk, rk00d) = (self.nodes - rn0, self.ncert - rk0, self.ncert0 - rk00);
                    let ok = FAM_FAILED.load(RX) == 0 && self.bad == sv.5 && self.unres == sv.6 && self.residual == sv.7 && !self.trunc;
                    let sigs = FAMS.with(|f| f.borrow().1.len()); let gr = FAM_GROW.load(RX);
                    self.nodes = sv.0; self.leaves = sv.1; self.pieces = sv.2; self.ncert = sv.3; self.ncert0 = sv.4; self.bad = sv.5; self.unres = sv.6; self.residual = sv.7; self.forced = sv.8; self.hardfail = sv.9; self.anomalies = sv.10; self.first_bad = sv.11; self.first_unres = sv.12; self.qmode = sv.13; self.lps = sv.14;
                    self.sw = swv; self.rows.truncate(m0); self.ban.truncate(self.ban.len()); FAM_FAILED.store(0, RX);
                    let (fk, fm) = (FAM_KEPT.with(|z| z.get()), FAM_MISS.with(|q| q.get())); println!("CUTCELL kept={:?} miss={} key={:016x} e={} depth={} pn={} pk={} pk0={} rn={} rk={} rk0={} rok={} sigs={} grow={}", fk, fm, key, e, depth, pn, pk, pk0, rn, rk, rk00d, ok as u8, sigs, gr);
                    return;
                } else {
                    let d = DECG.get().and_then(|m| m.get(&key).cloned());
                    match d {
                        Some(1) => { self.fam_init(&c, e); FAM_CAPN.store(u64::MAX, RX); FAM_ACTIVE.store(1, RX); self.solve2_base(lp, depth, ppts, prow); FAM_ACTIVE.store(0, RX); return; }
                        Some(0) => { CUT_INSIDE.store(1, RX); self.solve2_base(lp, depth, ppts, prow); CUT_INSIDE.store(0, RX); return; }
                        _ => {}
                    }
                }
            }
        }
        self.solve2_base(lp, depth, ppts, prow)
    }
}
