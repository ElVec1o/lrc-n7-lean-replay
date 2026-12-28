mod xlp;
// n6check.rs -- INDEPENDENT checker for N_6 certificates (FORMAT.md).  Written from FORMAT.md only; shares no code with n6c.rs.
// Trust base after PASS: this file's i128 identity checks, the tree logic, the facet formulas of FORMAT.md section 2 (Lemma P, Lemma M, cascade, Lemma ICW).
// usage: n6check DIR [table=FILE] [append=NAME] [thr=N] [trust_lists=1] [refute=1]
use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::{Arc, Mutex};

const NVMAX: usize = 12;
type F = [i128; NVMAX + 1];
fn zero() -> F { [0; NVMAX + 1] }
fn neg(a: &F) -> F { let mut c = zero(); for i in 0..=NVMAX { c[i] = -a[i]; } c }
fn lin_zero(a: &F) -> bool { a[1..].iter().all(|&x| x == 0) }

// ---------------- statement ----------------
#[derive(Clone)]
struct St { sc: i128, id: String, unit: bool, n: usize, nv: usize, wins: Vec<(i64, i128, i128)>, root: Vec<F>, lists: Vec<(usize, Vec<(i64, i64)>)> }
impl St {
    fn rho(&self, i: usize) -> usize { 1 + i - 2 }           // index into F
    fn yv(&self, i: usize) -> usize { 1 + (self.n - 1) + (i - 2) }
}

fn parse_hdr(path: &str) -> Result<St, String> {
    let t = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path, e))?;
    let mut st = St { sc: 8, id: String::new(), unit: false, n: 0, nv: 0, wins: vec![], root: vec![], lists: vec![] };
    for l in t.lines() {
        let f: Vec<&str> = l.split_whitespace().collect(); if f.is_empty() { continue; }
        match f[0] {
            "id" => st.id = f[1].to_string(),
            "mode" => st.unit = f[1] == "unit",
            "n" => st.n = f[1].parse().unwrap(),
            "nv" => st.nv = f[1].parse().unwrap(),
            "scale" => { st.sc = f[1].parse().map_err(|_| "scale".to_string())?; if st.sc < 4 || st.sc > 64 { return Err("scale out of range".into()); } },
            "win" => st.wins.push((f[1].parse().unwrap(), f[2].parse().unwrap(), f[3].parse().unwrap())),
            "root" => { let mut r = zero(); for (i, x) in f[1..].iter().enumerate() { r[i] = x.parse().unwrap(); } st.root.push(r); }
            "list" => { let lid: usize = f[1].parse().unwrap(); if lid != st.lists.len() { return Err("list numbering".into()); } let sz: usize = f[2].parse().unwrap(); let es = f[3..].iter().map(|e| { let mut q = e.split(':'); (q.next().unwrap().parse().unwrap(), q.next().unwrap().parse().unwrap()) }).collect(); st.lists.push((sz, es)); }
            _ => {}
        }
    }
    if st.n == 0 || st.nv != (if st.unit { st.n - 1 } else { 2 * (st.n - 1) }) { return Err("header n/nv/mode inconsistent".into()); }
    Ok(st)
}

// ---------------- own statement table (production statements) ----------------
fn wl(js: &[(i64, i64)], sc: i128) -> Vec<(i64, i128, i128)> { js.iter().map(|&(j, k)| (j, sc * k as i128 + 1, sc * k as i128 + sc - 1)).collect() }
fn base_root(unit: bool, n: usize, sc: i128) -> Vec<F> {
    let nv = if unit { n - 1 } else { 2 * (n - 1) }; let mut rows = Vec::new();
    for v in 0..nv { let mut a = zero(); a[1 + v] = sc; rows.push(a); let mut b = zero(); b[0] = sc; b[1 + v] = -sc; rows.push(b); }
    for i in 3..=n { let mut a = zero(); a[1 + (i - 3)] = sc; a[1 + (i - 2)] = -sc; rows.push(a); }
    if !unit { for i in 2..=n { let mut a = zero(); a[1 + (i - 2)] = sc; a[1 + (n - 1) + (i - 2)] = -sc; rows.push(a); } }
    rows
}
fn spec(id: &str, sc: i128) -> Option<St> {
    if sc != 8 && !id.starts_with("LS_") { return None; }
    let q = |ds: &[i64]| -> Vec<(i64, i64)> { ds.iter().map(|&d| (d, 0)).collect() };
    let w3: Vec<(i64, i64)> = vec![(1,0),(2,0),(3,0),(4,0),(5,-1),(1,1),(2,1),(3,1),(4,1),(2,-1),(3,-1),(4,-1)];
    let w2: Vec<(i64, i64)> = vec![(1,0),(2,0),(3,0),(4,-1),(7,0),(8,0),(1,1),(2,1),(3,1),(6,1),(7,1),(5,3),(5,4),(2,-1),(3,-1),(7,-1),(8,-1)];
    let wa: Vec<(i64, i64)> = vec![(1,0),(2,0),(3,0),(4,0),(5,0),(1,1),(2,1),(3,1),(4,1),(5,1)];
    let (n, unit, wins, extra): (usize, bool, Vec<(i64, i128, i128)>, Vec<F>) = match id {
        "L1a" => (4, false, wl(&q(&[1, 2]), sc), vec![]), "L1b" => (4, false, wl(&q(&[1, 3]), sc), vec![]), "L1c" => (4, false, wl(&q(&[2, 3]), sc), vec![]), "L1d" => (4, false, wl(&q(&[1, 2, 3]), sc), vec![]),
        "L2_1" => (5, false, wl(&q(&[1, 2, 3, 5]), sc), vec![]), "L2_2" => (5, false, wl(&q(&[1, 2, 4, 5]), sc), vec![]), "L2_3" => (5, false, wl(&q(&[2, 3, 4, 5]), sc), vec![]), "L2_0" => (5, false, wl(&q(&[1, 2, 3, 4, 5]), sc), vec![]),
        "U" => (7, true, vec![(0, 1, 7), (0, 9, 15)], vec![{ let mut a = zero(); a[0] = -56; a[1] = 376; a }]),               // 47 rho_2 - 7 >= 0 (x8)
        "P1" => (6, false, wl(&w3, sc), vec![{ let mut a = zero(); a[0] = -72; a[1] = 712; a }]),                                   // 89 rho_2 - 9 >= 0
        "P2a" => (6, false, wl(&w2, sc), vec![{ let mut a = zero(); a[0] = -72; a[1] = 712; a }]),
        "P2b" => (7, true, vec![(0, 1, 7), (0, 9, 15)], vec![{ let mut a = zero(); a[0] = -56; a[1] = 632; a }, { let mut a = zero(); a[0] = 8; a[1] = -72; a }, { let mut a = zero(); a[2] = 712; a[1] = -72; a }]), // 79 rho_2 >= 7; 1 >= 9 rho_2; 89 rho_3 >= 9 rho_2
        "FB" => (6, false, wl(&wa, sc), vec![]),
        g if g.starts_with("LS_") => { // generic list statement St(f; l): LS_<f>_<j>:<k>_<j>:<k>... (phase frame, windows [k+1/8, k+7/8] at dilation j, no extra rows)
            let p: Vec<&str> = g.split('_').collect(); let f: usize = p.get(1)?.parse().ok()?; let mut es = Vec::new();
            for e in &p[2..] { let mut q = e.split(':'); es.push((q.next()?.parse::<i64>().ok()?, q.next()?.parse::<i64>().ok()?)); }
            if es.is_empty() || f < 2 { return None; } (f, false, wl(&es, sc), vec![]) }
        _ => return None,
    };
    let mut root = base_root(unit, n, sc); root.extend(extra);
    let nv = if unit { n - 1 } else { 2 * (n - 1) };
    Some(St { sc, id: id.to_string(), unit, n, nv, wins, root, lists: vec![] })
}

// ---------------- facets (FORMAT.md section 2) ----------------
struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn u8(&mut self) -> Result<u8, String> { if self.p >= self.b.len() { return Err("truncated stream".into()); } let c = self.b[self.p]; self.p += 1; Ok(c) }
    fn u(&mut self) -> Result<u64, String> { let mut x = 0u64; let mut s = 0; loop { let c = self.u8()?; if s > 63 { return Err("varint".into()); } x |= ((c & 127) as u64) << s; if c < 128 { return Ok(x); } s += 7; } }
    fn i(&mut self) -> Result<i64, String> { let u = self.u()?; Ok(((u >> 1) as i64) ^ -((u & 1) as i64)) }
}

fn facets(st: &St, rd: &mut Rd, lists_ok: &dyn Fn(usize, &Vec<(i64, i64)>) -> bool) -> Result<Vec<F>, String> {
    let n = st.n;
    let kind = rd.u8()?;
    let nw = st.wins.len();
    if kind == 0 {
        let bid = rd.u()?; let mask = rd.u()?; let w = rd.u()? as usize;
        if w >= nw { return Err("window index".into()); }
        let k = mask.count_ones() as usize; if k > n - 1 || mask != (1u64 << k) - 1 { return Err("mask is not the k slowest".into()); }
        let tr: Vec<usize> = (2..=k + 1).collect(); let g: Vec<usize> = (k + 2..=n).collect();
        let (j, a8, b8) = st.wins[w]; let j = j as i128;
        let mut jf = zero(); let mut val: Vec<F> = Vec::new();
        if bid > 0 {
            if (bid >> (2 * g.len())) != 0 { return Err("jump id too long".into()); }
            let mut nq = Vec::new(); for q in 0..g.len() { let d = ((bid >> (2 * q)) & 3) as i128; if d == 0 { return Err("jump digit 0".into()); } nq.push(d); jf[st.rho(g[q])] += d * 2; }
            for q in 0..g.len() { let mut v = neg(&jf); v[st.rho(g[q])] += nq[q] * st.sc; val.push(v); }
        } else {
            let mut l = zero();
            for q in (0..g.len()).rev() { if q + 1 < g.len() { let mut v = neg(&l); v[st.rho(g[q])] += st.sc - 2; val.push(v); } let mut nl = zero(); for t in 0..=NVMAX { nl[t] = 2 * l[t]; } nl[st.rho(g[q])] += 2; l = nl; }
            jf = l;
        }
        let mut lows: Vec<F> = Vec::new(); let mut ups: Vec<F> = Vec::new();
        let mut a = zero(); a[0] = a8; lows.push(a); let mut b = zero(); b[0] = b8; ups.push(b);
        for &i in &tr {
            let m = rd.i()? as i128;
            let mut lo = zero(); lo[st.rho(i)] = st.sc * m + 1; let mut up = zero(); up[st.rho(i)] = st.sc * m + st.sc - 1;
            if !st.unit { lo[st.yv(i)] = -st.sc * j; up[st.yv(i)] = -st.sc * j; }
            lows.push(lo); ups.push(up);
        }
        let jz = lin_zero(&jf) && jf[0] == 0;
        let mut out = val;
        for ia in 0..lows.len() { for ib in 0..ups.len() { if ia == ib && jz { continue; } let mut f = zero(); for t in 0..=NVMAX { f[t] = ups[ib][t] - lows[ia][t] - jf[t]; } out.push(f); } }
        Ok(out)
    } else if kind == 2 {
        let lid = rd.u()? as usize; let mask = rd.u()?; let pw = rd.u()?;
        if lid >= st.lists.len() { return Err("list id".into()); }
        let (f, ent) = &st.lists[lid];
        if !lists_ok(*f, ent) { return Err(format!("list {} (f={}) is not in the certified table", lid, f)); }
        if *f + 1 > n { return Err("list too large".into()); }
        let k = n - 1 - *f; if mask != (1u64 << k) - 1 { return Err("cluster mask".into()); }
        let c = k + 2; let tr: Vec<usize> = (2..=k + 1).collect();
        let mut los: Vec<(i128, F)> = Vec::new(); let mut ups: Vec<(i128, F)> = Vec::new();
        for (e, &(je, kap)) in ent.iter().enumerate() {
            let w = ((pw >> (6 * e)) & 63) as usize; if w >= nw { return Err("window index (cluster)".into()); }
            let (jw, a8, b8) = st.wins[w]; if !st.unit && jw != je { return Err("cluster entry window has the wrong dilation".into()); }
            let je = je as i128; let kap = kap as i128;
            let mut lo = zero(); lo[0] = a8; lo[st.rho(c)] -= st.sc * kap + 1; los.push((je, lo));
            let mut up = zero(); up[0] = b8; up[st.rho(c)] -= st.sc * kap + st.sc - 1; ups.push((je, up));
            for &i in &tr {
                let m = rd.i()? as i128;
                let mut lo = zero(); lo[st.rho(i)] = st.sc * m + 1; if !st.unit { lo[st.yv(i)] = -st.sc * je; } lo[st.rho(c)] -= st.sc * kap + 1; los.push((je, lo));
                let mut up = zero(); up[st.rho(i)] = st.sc * m + st.sc - 1; if !st.unit { up[st.yv(i)] = -st.sc * je; } up[st.rho(c)] -= st.sc * kap + st.sc - 1; ups.push((je, up));
            }
        }
        let mut out = Vec::new();
        for (ju, up) in &ups { for (jl, lo) in &los { let mut f = zero(); for t in 0..=NVMAX { f[t] = jl * up[t] - ju * lo[t]; } f[st.rho(c)] -= st.sc * ju * jl; out.push(f); } }
        Ok(out)
    } else if kind == 3 {
        // Lemma CW (integer form of the cluster witness, FABLE_SHRINK 2.1). Record: lid mask pw N(i), then m_{e,t+2}(i) for e in list order, t < k.
        // Facets (scale 8), canonical order: for e: lo_e - A_e ; B_e - hi_e ; for i in T ascending: lo_e - L_{e,i} ; U_{e,i} - hi_e,
        // lo_e = (M_e + 1/8) rho_c - j_e y_c, hi_e = (M_e + 7/8) rho_c - j_e y_c, M_e = j_e N + kappa_e, L/U = (m + 1/8 | 7/8) rho_i - j_e y_i.
        let lid = rd.u()? as usize; let mask = rd.u()?; let pw = rd.u()?; let nn = rd.i()? as i128;
        if lid >= st.lists.len() { return Err("list id (CW)".into()); }
        let (f, ent) = &st.lists[lid];
        if !lists_ok(*f, ent) { return Err(format!("CW list {} (f={}) is not in the certified table", lid, f)); }
        if *f + 1 > n { return Err("CW list too large".into()); }
        let k = n - 1 - *f; if mask != (1u64 << k) - 1 { return Err("CW mask".into()); }
        if (pw >> (6 * ent.len())) != 0 { return Err("CW window word too long".into()); }
        let c = k + 2;
        let mut out = Vec::new();
        for (e, &(je, kap)) in ent.iter().enumerate() {
            let w = ((pw >> (6 * e)) & 63) as usize; if w >= nw { return Err("window index (CW)".into()); }
            let (jw, a8, b8) = st.wins[w]; if !st.unit && jw != je { return Err("CW entry window has the wrong dilation".into()); }
            let je = je as i128; let me = je * nn + kap as i128;
            let mut lo = zero(); lo[st.rho(c)] = st.sc * me + 1; let mut hi = zero(); hi[st.rho(c)] = st.sc * me + st.sc - 1;
            if !st.unit { lo[st.yv(c)] = -st.sc * je; hi[st.yv(c)] = -st.sc * je; }
            let mut g = lo; g[0] -= a8; out.push(g);
            let mut g = neg(&hi); g[0] += b8; out.push(g);
            for i in 2..=k + 1 {
                let m = rd.i()? as i128;
                let mut gl = zero(); gl[st.rho(i)] = st.sc * m + 1; let mut gh = zero(); gh[st.rho(i)] = st.sc * m + st.sc - 1;
                if !st.unit { gl[st.yv(i)] = -st.sc * je; gh[st.yv(i)] = -st.sc * je; }
                let mut f1 = zero(); let mut f2 = zero(); for t in 0..=NVMAX { f1[t] = lo[t] - gl[t]; f2[t] = gh[t] - hi[t]; }
                out.push(f1); out.push(f2);
            }
        }
        Ok(out)
    } else { Err("unknown witness kind".into()) }
}

// ---------------- Farkas prover ----------------
// Claim "g >= 0 on {x in [0,1]^nv : rows >= 0}".  Search: LP  max  g0 - sum b_i lam_i - sum u_v   s.t.  u_v - sum_i a_iv lam_i - s_v = -g_v, lam,u,s >= 0
// (f64 dense tableau, nv rows).  Certificate: integer mu_i with  D*g - sum mu_i row_i  having  e0 + sum min(e_v,0) >= 0  (checked exactly in i128).
#[derive(Default, Clone)]
struct Stats { lc: LpCtx, gen: u64, n_cold: u64, sum_m: u64, n_warm: u64, n_warmfb: u64, piv_cold: u64, piv_warm: u64, noprove: bool, st_x: u64, st_empty: u64, shifted: u64, facts: u64, st_round: u64, st_small: u64, st_exact: u64, fail: u64, nodes: u64, leaves: u64, dead: u64, items: u64, children: u64, close1: u64, close2: u64, maxden: u64, refs: Vec<(u64, u64, u64)>, pst: Vec<(u64, u64)>, cur: u64 }

struct Lp { nv: usize, m: usize, t: Vec<Vec<f64>>, basis: Vec<usize>, flip: Vec<bool>, phi: f64, x: Vec<f64> }

fn solve_lp(rows: &[F], g: &F, nv: usize) -> Option<Lp> {
    let m = rows.len(); let nc = m + 2 * nv; // columns: lam_0..lam_m-1, u_0.., s_0..
    let mut t = vec![vec![0.0f64; nc + 1]; nv]; let mut flip = vec![false; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv {
        let rhs = -fl(g[1 + v]);
        let flp = rhs < 0.0; flip[v] = flp; let sg = if flp { -1.0 } else { 1.0 };
        for i in 0..m { t[v][i] = sg * (-fl(rows[i][1 + v])); }
        t[v][m + v] = sg; t[v][m + nv + v] = -sg; t[v][nc] = sg * rhs;
        basis[v] = if flp { m + nv + v } else { m + v };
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
fn rows_g0(g: &F) -> f64 { g[0] as f64 }

static XALL: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ONLY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static FROMITEMS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ONLYSET: std::sync::OnceLock<HashSet<u64>> = std::sync::OnceLock::new();
static REFUTE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
// exact counterexample: a dyadic point p (denominator 2^50) with every cell row >= 0 and g(p) < 0, built from LP vertices (centroid pulled towards the minimiser of g)
fn refute(rows: &[F], g: &F, nv: usize) -> Option<String> {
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

static ST_ON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static ST_N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static ST_REJ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static ST_DIS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
// C2 control: for a zero-margin certificate (mu, d) of g on rows, bump one multiplier by +1 and check that (i) the identity check and (ii) an independent
// vertex enumeration of the box agree on the mutated certificate; count how many mutated certificates are rejected.
fn selftest(rows: &[F], g: &F, nv: usize, d: i128, mu: &[i128]) {
    use std::sync::atomic::Ordering::Relaxed;
    if !ST_ON.load(Relaxed) { return; }
    let mut done = 0;
    for i in 0..mu.len() { if mu[i] == 0 { continue; } if done >= 3 { break; } done += 1;
        let mut m2 = mu.to_vec(); m2[i] += 1; ST_N.fetch_add(1, Relaxed);
        let a = check_identity(rows, g, nv, d, &m2);
        // vertex enumeration
        let mut e = [0i128; NVMAX + 1]; for t in 0..=nv { e[t] = d * g[t]; } for (k, &m) in m2.iter().enumerate() { for t in 0..=nv { e[t] -= m * rows[k][t]; } }
        let mut mn = i128::MAX; for mask in 0..(1u32 << nv) { let mut s = e[0]; for v in 0..nv { if (mask >> v) & 1 == 1 { s += e[1 + v]; } } if s < mn { mn = s; } }
        let b = mn >= 0;
        if a != b { ST_DIS.fetch_add(1, Relaxed); }
        if !a { ST_REJ.fetch_add(1, Relaxed); }
    }
}

// exact emptiness certificate: mu >= 0 (integers) with  -1*d - sum mu_i row_i >= 0 on the box, i.e. sum mu_i row_i <= -d < 0 on [0,1]^nv,
// so the cell {row_i >= 0} has no point.  Found from the unbounded ray of the dual tableau with g = 0, then rationalised and checked exactly.
fn prove_empty2(rows: &[F], nv: usize) -> Option<(i128, Vec<i128>)> {
    let m = rows.len(); let nc = m + 2 * nv;
    let mut t = vec![vec![0.0f64; nc + 1]; nv]; let mut basis = vec![0usize; nv];
    for v in 0..nv { for i in 0..m { t[v][i] = -fl(rows[i][1 + v]); } t[v][m + v] = 1.0; t[v][m + nv + v] = -1.0; basis[v] = m + v; }
    let mut cost = vec![0.0f64; nc]; for i in 0..m { cost[i] = -(rows[i][0] as f64); } for v in 0..nv { cost[m + v] = -1.0; }
    let mut d = vec![0.0f64; nc + 1];
    for j in 0..nc { let mut s = cost[j]; for r in 0..nv { s -= cost[basis[r]] * t[r][j]; } d[j] = s; }
    let mut it = 0usize;
    let ray: Vec<f64>;
    loop {
        it += 1; if it > 20000 { return None; }
        let mut q = usize::MAX; let mut best = 1e-9;
        for j in 0..nc { if d[j] > best { q = j; best = d[j]; if it > 300 { break; } } }
        if q == usize::MAX { return None; } // bounded: no certificate from this LP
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
    let mx = ray.iter().cloned().fold(0.0f64, f64::max); if mx <= 0.0 { return None; }
    for &sc in &[1e3f64, 1e6, 1e9, 1e12, 1.7592186044416e13] {
        let mu: Vec<i128> = ray.iter().map(|&l| (l / mx * sc).round() as i128).collect();
        for dd in [1i128, 1 << 10, 1 << 20] { if check_identity(rows, &g, nv, dd, &mu) { return Some((dd, mu.clone())); } }
    }
    for den in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = ray[i] / mx * den as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok { for dd in [1i128, 1 << 10] { if check_identity(rows, &g, nv, dd, &mu) { return Some((dd, mu.clone())); } } }
    }
    None
}

fn check_identity(rows: &[F], g: &F, nv: usize, d: i128, mu: &[i128]) -> bool {
    // e = d*g - sum mu_i row_i ; need e0 + sum_v min(e_v,0) >= 0   (all arithmetic checked)
    let mut e = [0i128; NVMAX + 1];
    for t in 0..=nv { match d.checked_mul(g[t]) { Some(x) => e[t] = x, None => return false } }
    for (i, &m) in mu.iter().enumerate() { if m == 0 { continue; } for t in 0..=nv { let p = match m.checked_mul(rows[i][t]) { Some(x) => x, None => return false }; e[t] = match e[t].checked_sub(p) { Some(x) => x, None => return false }; } }
    let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo = match lo.checked_add(e[1 + v]) { Some(x) => x, None => return false }; } }
    lo >= 0
}

// exact solve of B z = rhs (nv x nv, i128, Bareiss).  returns (numerators z_k, common denominator det>0)
fn exact_solve(a: &Vec<Vec<i128>>, rhs: &Vec<i128>) -> Option<(Vec<i128>, i128)> {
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

fn exact_rung(rows: &[F], g: &F, nv: usize, stats: &mut Stats) -> Result<(), String> {
    let rv: Vec<Vec<i128>> = rows.iter().map(|r| r[..=nv].to_vec()).collect(); let gv: Vec<i128> = g[..=nv].to_vec();
    match xlp::decide(&rv, &gv, nv) {
        xlp::Verdict::Proved(..) => { stats.st_x += 1; Ok(()) }
        xlp::Verdict::ProvedEmpty(..) => { stats.st_x += 1; stats.st_empty += 1; Ok(()) }
        xlp::Verdict::False(x) => { stats.fail += 1; Err(format!("FALSE (exact LP): exact point x = [{}] satisfies all {} cell rows and g(x) < 0", x.iter().map(|q| q.to_string()).collect::<Vec<_>>().join(", "), rows.len())) }
        xlp::Verdict::Unverified(m) => { stats.fail += 1; Err(format!("exact rung could not verify: {}", m)) }
    }
}
fn prove_old(rows: &[F], g: &F, nv: usize, stats: &mut Stats) -> Result<(), String> {
    if stats.noprove { return Ok(()); }
    stats.facts += 1;
    // trivial: constant facet
    if lin_zero(g) { return if g[0] >= 0 { Ok(()) } else { Err("constant facet is negative".into()) }; }
    if XALL.load(std::sync::atomic::Ordering::Relaxed) { return exact_rung(rows, g, nv, stats); }
    // skip box rows (they are implied by the form of the check)
    let lp = match solve_lp(rows, g, nv) { Some(l) => l, None => { if prove_empty(rows, nv) { stats.st_empty += 1; return Ok(()); } return exact_rung(rows, g, nv, stats); } };
    let m = lp.m;
    let mut lam = vec![0.0f64; m];
    let nc = m + 2 * nv; for r in 0..nv { let c = lp.basis[r]; if c < m { lam[c] = lp.t[r][nc].max(0.0); } }
    if lp.phi < -1e-6 * (1.0 + (g[0] as f64).abs()) { return exact_rung(rows, g, nv, stats); }
    // stage a: rounding at 2^44
    let dd: i128 = 1i128 << 44;
    let mu: Vec<i128> = lam.iter().map(|&l| ri((l * 17592186044416.0).round())).collect();
    if check_identity(rows, g, nv, dd, &mu) { stats.st_round += 1; return Ok(()); }
    // stage b: small common denominator
    for d in 1..=5040i128 {
        let mut ok = true; let mut mu = vec![0i128; m];
        for i in 0..m { let x = lam[i] * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[i] = r as i128; }
        if ok && check_identity(rows, g, nv, d, &mu) { selftest(rows, g, nv, d, &mu); stats.st_small += 1; if d as u64 > stats.maxden { stats.maxden = d as u64; } return Ok(()); }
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
                if check_identity(rows, g, nv, det, &mu) { selftest(rows, g, nv, det, &mu); stats.st_exact += 1; return Ok(()); }
            }
        }
    }
    if prove_empty(rows, nv) { stats.st_empty += 1; return Ok(()); }
    return exact_rung(rows, g, nv, stats);
    #[allow(unreachable_code)] { stats.fail += 1; }
    let ev = if REFUTE.load(std::sync::atomic::Ordering::Relaxed) { refute(rows, g, nv).unwrap_or("no exact counterexample found".to_string()) } else { String::new() };
    Err(format!("not proved by rounding, small denominator or exact basis solve; LP optimum {:.3e}; {}", lp.phi, ev))
}

// ---------------- warm-started prover (n7check9) ----------------
// Same mathematics as prove_old: find multipliers mu_i >= 0 with  d*g - sum mu_i row_i  having  e0 + sum min(e_v,0) >= 0, verified by exact i128 identity
// (check_sparse); nothing the float tableau says is trusted.  What changes: all facts of one cell share the rows, hence the dual tableau B^-1 [A | I | -I]
// and the reduced-cost row d.  After the first (cold) solve only the right-hand side -g changes, so the next fact starts from the previous optimal basis:
// rhs' = B^-1 (-g) is read off the u-columns, then a few dual-simplex pivots restore rhs >= 0.  Any failure (float drift, cap) falls back to a cold solve,
// and then to the old exact rungs.  No heap allocation per fact once the buffers have grown.
#[derive(Default, Clone)]
struct LpCtx { gen: u64, valid: bool, m: usize, nv: usize, nc: usize, w: usize, t: Vec<f64>, d: Vec<f64>, basis: Vec<usize>, cost: Vec<f64>, egen: u64, ecert: Option<(i128, Vec<i128>)> }

impl LpCtx {
    #[inline]
    fn pivot(&mut self, r: usize, q: usize) {
        let (nv, w, nc) = (self.nv, self.w, self.nc);
        let piv = self.t[r * w + q]; let inv = 1.0 / piv;
        for j in 0..=nc { self.t[r * w + j] *= inv; }
        self.t[r * w + q] = 1.0;
        let (before, rest) = self.t.split_at_mut(r * w); let (rowr, after) = rest.split_at_mut(w);
        for i in 0..nv { if i == r { continue; }
            let rw: &mut [f64] = if i < r { &mut before[i * w..(i + 1) * w] } else { &mut after[(i - r - 1) * w..(i - r) * w] };
            let f = rw[q]; if f != 0.0 { for j in 0..=nc { rw[j] -= f * rowr[j]; } rw[q] = 0.0; } }
        let f = self.d[q]; if f != 0.0 { for j in 0..=nc { self.d[j] -= f * rowr[j]; } self.d[q] = 0.0; }
        self.basis[r] = q;
    }
    /// cold two-column-block solve (identical pivot rules to solve_lp); false = unbounded/iteration cap (cell empty or degenerate)
    fn cold(&mut self, rows: &[F], g: &F, nv: usize, piv: &mut u64) -> bool {
        let m = rows.len(); let nc = m + 2 * nv; let w = nc + 1;
        self.m = m; self.nv = nv; self.nc = nc; self.w = w; self.valid = false;
        self.t.clear(); self.t.resize(nv * w, 0.0); self.basis.clear(); self.basis.resize(nv, 0);
        for v in 0..nv {
            let rhs = -fl(g[1 + v]); let flp = rhs < 0.0; let sg = if flp { -1.0 } else { 1.0 };
            for i in 0..m { self.t[v * w + i] = sg * (-fl(rows[i][1 + v])); }
            self.t[v * w + m + v] = sg; self.t[v * w + m + nv + v] = -sg; self.t[v * w + nc] = sg * rhs;
            self.basis[v] = if flp { m + nv + v } else { m + v };
        }
        self.cost.clear(); self.cost.resize(nc, 0.0); for i in 0..m { self.cost[i] = -fl(rows[i][0]); } for v in 0..nv { self.cost[m + v] = -1.0; }
        self.d.clear(); self.d.resize(w, 0.0);
        for j in 0..nc { let mut s = self.cost[j]; for r in 0..nv { s -= self.cost[self.basis[r]] * self.t[r * w + j]; } self.d[j] = s; }
        let mut it = 0usize;
        loop {
            it += 1; if it > 20000 { return false; }
            let mut q = usize::MAX; let mut best = 1e-9;
            for j in 0..nc { if self.d[j] > best { q = j; best = self.d[j]; if it > 300 { break; } } }
            if q == usize::MAX { break; }
            let mut r = usize::MAX; let mut th = f64::INFINITY;
            for i in 0..nv { let a = self.t[i * w + q]; if a > 1e-9 { let x = self.t[i * w + nc] / a; if r == usize::MAX || x < th - 1e-13 || (x <= th + 1e-13 && self.basis[i] < self.basis[r]) { th = x; r = i; } } }
            if r == usize::MAX { return false; }
            self.pivot(r, q); *piv += 1;
        }
        self.valid = true; true
    }
    /// new objective g on the same cell: rhs' = B^-1 (-g) from the u-columns, then dual simplex.  false = give up (caller goes cold).
    fn warm(&mut self, g: &F, piv: &mut u64) -> bool {
        let (m, nv, nc, w) = (self.m, self.nv, self.nc, self.w);
        for r in 0..nv { let mut s = 0.0; for v in 0..nv { s -= self.t[r * w + m + v] * fl(g[1 + v]); } self.t[r * w + nc] = s; }
        let mut it = 0usize;
        loop {
            it += 1; if it > 60 { self.valid = false; return false; }
            let mut r = usize::MAX; let mut worst = -1e-9;
            for i in 0..nv { let x = self.t[i * w + nc]; if x < worst { worst = x; r = i; } }
            if r == usize::MAX { return true; }
            let mut q = usize::MAX; let mut bestr = f64::INFINITY; let mut besta = 0.0f64;
            for j in 0..nc { let a = self.t[r * w + j]; if a < -1e-9 { let ratio = self.d[j].min(0.0) / a; if ratio < bestr - 1e-12 || (ratio <= bestr + 1e-12 && -a > besta) { bestr = ratio; q = j; besta = -a; } } }
            if q == usize::MAX { self.valid = false; return false; }
            self.pivot(r, q); *piv += 1;
        }
    }
    fn phi(&self, g: &F) -> f64 { let mut s = fl(g[0]); for r in 0..self.nv { s += self.cost[self.basis[r]] * self.t[r * self.w + self.nc]; } s }
}

fn check_sparse(rows: &[F], g: &F, nv: usize, d: i128, mu: &[(usize, i128)]) -> bool {
    let mut e = [0i128; NVMAX + 1];
    for t in 0..=nv { match d.checked_mul(g[t]) { Some(x) => e[t] = x, None => return false } }
    for &(i, m) in mu { if m == 0 { continue; } for t in 0..=nv { let p = match m.checked_mul(rows[i][t]) { Some(x) => x, None => return false }; e[t] = match e[t].checked_sub(p) { Some(x) => x, None => return false }; } }
    let mut lo = e[0]; for v in 0..nv { if e[1 + v] < 0 { lo = match lo.checked_add(e[1 + v]) { Some(x) => x, None => return false }; } }
    lo >= 0
}

/// 0 = not certified; 1 = rounding at 2^44; 2 = small denominator; 3 = exact basis solve.  Uses the ctx's current optimal basis.
fn certify(rows: &[F], g: &F, nv: usize, lc: &LpCtx, stats: &mut Stats) -> u8 {
    let (m, w, nc) = (lc.m, lc.w, lc.nc);
    let mut lam: [(usize, f64); NVMAX] = [(0, 0.0); NVMAX]; let mut nl = 0;
    for r in 0..nv { let c = lc.basis[r]; if c < m { lam[nl] = (c, lc.t[r * w + nc].max(0.0)); nl += 1; } }
    let lam = &lam[..nl];
    let mut mu: [(usize, i128); NVMAX] = [(0, 0); NVMAX];
    for (k, &(c, l)) in lam.iter().enumerate() { mu[k] = (c, ri((l * 17592186044416.0).round())); }
    if check_sparse(rows, g, nv, 1i128 << 44, &mu[..nl]) { stats.st_round += 1; return 1; }
    for d in 1..=5040i128 {
        let mut ok = true;
        for (k, &(c, l)) in lam.iter().enumerate() { let x = l * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[k] = (c, ri(r)); }
        if ok && check_sparse(rows, g, nv, d, &mu[..nl]) {
            if ST_ON.load(std::sync::atomic::Ordering::Relaxed) { let mut dm = vec![0i128; m]; for &(c, x) in &mu[..nl] { dm[c] = x; } selftest(rows, g, nv, d, &dm); }
            stats.st_small += 1; if d as u64 > stats.maxden { stats.maxden = d as u64; } return 2; }
    }
    // exact solve of the final basis (unflipped system: sum_i (-a_iv) lam_i + u_v - s_v = -g_v)
    let mut a = vec![vec![0i128; nv]; nv]; let mut rhs = vec![0i128; nv];
    for v in 0..nv { rhs[v] = -g[1 + v]; }
    for (k, &c) in lc.basis.iter().enumerate() { for v in 0..nv { a[v][k] = if c < m { -rows[c][1 + v] } else if c < m + nv { if c - m == v { 1 } else { 0 } } else { if c - m - nv == v { -1 } else { 0 } }; } }
    if let Some((z, det)) = exact_solve(&a, &rhs) {
        if z.iter().all(|&x| x >= 0) {
            let mut mu2: Vec<(usize, i128)> = Vec::new(); for (k, &c) in lc.basis.iter().enumerate() { if c < m { mu2.push((c, z[k])); } }
            if check_sparse(rows, g, nv, det, &mu2) { if ST_ON.load(std::sync::atomic::Ordering::Relaxed) { let mut dm = vec![0i128; m]; for &(c, x) in &mu2 { dm[c] = x; } selftest(rows, g, nv, det, &dm); } stats.st_exact += 1; return 3; }
        }
    }
    0
}

static SORTF: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static LEGACY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static NOWARM: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

fn prove(rows: &[F], g: &F, nv: usize, stats: &mut Stats) -> Result<(), String> {
    use std::sync::atomic::Ordering::Relaxed;
    if LEGACY.load(Relaxed) { return prove_old(rows, g, nv, stats); }
    if stats.noprove { return Ok(()); }
    stats.facts += 1;
    if lin_zero(g) { return if g[0] >= 0 { Ok(()) } else { Err("constant facet is negative".into()) }; }
    if XALL.load(Relaxed) { return exact_rung(rows, g, nv, stats); }
    let gen = stats.gen; let m = rows.len();
    // cached emptiness certificate of this very cell (re-verified exactly against the current rows for every fact)
    if stats.lc.egen == gen { if let Some((dd, mu)) = &stats.lc.ecert { if mu.len() == m { let mut gm = zero(); gm[0] = -1; if check_identity(rows, &gm, nv, *dd, mu) { stats.st_empty += 1; return Ok(()); } } } }
    let mut warm_used = false;
    if stats.lc.valid && stats.lc.gen == gen && stats.lc.m == m && stats.lc.nv == nv && !NOWARM.load(Relaxed) {
        let mut pv = 0u64; let ok = stats.lc.warm(g, &mut pv); stats.piv_warm += pv;
        if ok { warm_used = true; stats.n_warm += 1;
            if stats.lc.phi(g) >= -1e-6 * (1.0 + (g[0] as f64).abs()) { let lc = std::mem::take(&mut stats.lc); let k = certify(rows, g, nv, &lc, stats); stats.lc = lc; if k != 0 { return Ok(()); } } }
        else { stats.n_warmfb += 1; }
    }
    if warm_used { stats.n_warmfb += 1; }
    // cold solve
    let mut pv = 0u64; let okc = stats.lc.cold(rows, g, nv, &mut pv); stats.piv_cold += pv; stats.n_cold += 1; stats.sum_m += m as u64; stats.lc.gen = gen;
    if !okc {
        stats.lc.valid = false;
        if let Some(c) = prove_empty2(rows, nv) { stats.lc.egen = gen; stats.lc.ecert = Some(c); stats.st_empty += 1; return Ok(()); }
        return exact_rung(rows, g, nv, stats);
    }
    if stats.lc.phi(g) < -1e-6 * (1.0 + (g[0] as f64).abs()) { return exact_rung(rows, g, nv, stats); }
    let lc = std::mem::take(&mut stats.lc); let k = certify(rows, g, nv, &lc, stats); stats.lc = lc; if k != 0 { return Ok(()); }
    if let Some(c) = prove_empty2(rows, nv) { stats.lc.egen = gen; stats.lc.ecert = Some(c); stats.st_empty += 1; return Ok(()); }
    exact_rung(rows, g, nv, stats)
}

fn prove_empty(rows: &[F], nv: usize) -> bool { prove_empty2(rows, nv).is_some() }

// i128 <-> f64 conversions are software calls; the float stage is only a hint (everything is re-verified exactly), so go through i64 where it fits.
#[inline] fn fl(x: i128) -> f64 { if x >= i64::MIN as i128 && x <= i64::MAX as i128 { x as i64 as f64 } else { x as f64 } }
#[inline] fn ri(x: f64) -> i128 { if x.abs() < 9.0e18 { x as i64 as i128 } else { x as i128 } }
// streaming mode (fromitems=1): rebuild an item's cell from its path file items/<id>.item (fnv(path) must equal id).
// Used only for early checks during a run; the full verification still walks the tree from the seed.
fn rows_from_path(st: &St, dir: &str, id: u64, lists_ok: &dyn Fn(usize, &Vec<(i64, i64)>) -> bool) -> Result<Vec<F>, String> {
    let b = std::fs::read(format!("{}/items/{:016x}.item", dir, id)).map_err(|e| format!("item path: {}", e))?;
    if fnv(&b) != id { return Err("item path hash differs from its id".into()); }
    let mut rd = Rd { b: &b, p: 0 }; let mut rows = st.root.clone();
    let n = rd.u()? as usize;
    for _ in 0..n {
        let l = rd.u()? as usize; let enter = b[rd.p..rd.p + l].to_vec(); rd.p += l;
        let mut er = Rd { b: &enter, p: 0 }; let fs = facets(st, &mut er, lists_ok)?;
        let nc = rd.u()? as usize;
        for _ in 0..nc { let c = rd.u()? as usize; if c >= 256 { let e = rd.u()? as i128; let i = c - 256; if i >= fs.len() { return Err("path cut index".into()); } let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[i][t]; } h[0] -= e; rows.push(h); } else { if c >= fs.len() { return Err("path cut index".into()); } rows.push(fs[c]); } }
        let fin = rd.u()? as usize;
        if fin >= 1000 { let e = rd.u()? as i128; let i = fin - 1000; if i >= fs.len() { return Err("path fin index".into()); } let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[i][t]; } h[0] -= e; rows.push(neg(&h)); }
        else if fin > 0 { if fin - 1 >= fs.len() { return Err("path fin index".into()); } rows.push(neg(&fs[fin - 1])); }
    }
    Ok(rows)
}

fn fnv(b: &[u8]) -> u64 { let mut h: u64 = 0xcbf29ce484222325; for &c in b { h ^= c as u64; h = h.wrapping_mul(0x100000001b3); } h }
fn rd_uleb(rd: &mut Rd) -> Result<u64, String> { let mut x = 0u64; let mut sh = 0; loop { let c = rd.u8()?; if sh > 56 { return Err("LEB128 too long".into()); } x |= ((c & 127) as u64) << sh; if c < 128 { return Ok(x); } sh += 7; } }
