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

// =====================================================================================================
// wconv: converter from an n7check10 certificate tree (phase frame, kinds 0 and 2) to compact chunked ℕ-tokens for WLeaf.lean.
// Semantics of every token: WLeaf.lean (walk/loop).  Everything above this line is copied from K7_CLOSE/chk10/src/main.rs
// (statement, facets, float simplex, warm start, check_sparse); `prove_cert` is `prove` returning the multipliers instead of Ok(()).
// usage: wconv DIR OUT [pieces=a,b,..|all|seed] [budget=N] [sw=1] [emit=K] [count=1]
// =====================================================================================================

#[derive(Clone, Debug)]
struct Cert { c: u8, d: i128, mu: Vec<(usize, i128)> }

fn certify_c(rows: &[F], g: &F, nv: usize, lc: &LpCtx, stats: &mut Stats) -> Option<(i128, Vec<(usize, i128)>)> {
    let (m, w, nc) = (lc.m, lc.w, lc.nc);
    let mut lam: [(usize, f64); NVMAX] = [(0, 0.0); NVMAX]; let mut nl = 0;
    for r in 0..nv { let c = lc.basis[r]; if c < m { lam[nl] = (c, lc.t[r * w + nc].max(0.0)); nl += 1; } }
    let lam = &lam[..nl];
    let mut mu: [(usize, i128); NVMAX] = [(0, 0); NVMAX];
    for (k, &(c, l)) in lam.iter().enumerate() { mu[k] = (c, ri((l * 17592186044416.0).round())); }
    for d in 1..=5040i128 {
        let mut ok = true;
        for (k, &(c, l)) in lam.iter().enumerate() { let x = l * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[k] = (c, ri(r)); }
        if ok && check_sparse(rows, g, nv, d, &mu[..nl]) { stats.st_small += 1; if d as u64 > stats.maxden { stats.maxden = d as u64; } return Some((d, mu[..nl].iter().cloned().filter(|p| p.1 != 0).collect())); }
    }
    for (k, &(c, l)) in lam.iter().enumerate() { mu[k] = (c, ri((l * 17592186044416.0).round())); }
    if check_sparse(rows, g, nv, 1i128 << 44, &mu[..nl]) { stats.st_round += 1; return Some((1i128 << 44, mu[..nl].iter().cloned().filter(|p| p.1 != 0).collect())); }
    let mut a = vec![vec![0i128; nv]; nv]; let mut rhs = vec![0i128; nv];
    for v in 0..nv { rhs[v] = -g[1 + v]; }
    for (k, &c) in lc.basis.iter().enumerate() { for v in 0..nv { a[v][k] = if c < m { -rows[c][1 + v] } else if c < m + nv { if c - m == v { 1 } else { 0 } } else { if c - m - nv == v { -1 } else { 0 } }; } }
    if let Some((z, det)) = exact_solve(&a, &rhs) {
        if z.iter().all(|&x| x >= 0) {
            let mut mu2: Vec<(usize, i128)> = Vec::new(); for (k, &c) in lc.basis.iter().enumerate() { if c < m && z[k] != 0 { mu2.push((c, z[k])); } }
            if check_sparse(rows, g, nv, det, &mu2) { stats.st_exact += 1; return Some((det, mu2)); }
        }
    }
    None
}


fn big_i128(b: &num_bigint::BigInt) -> Option<i128> { use num_traits::ToPrimitive; b.to_i128() }
/// exact rational LP (xlp) with the multipliers returned as a certificate
fn exact_cert(rows: &[F], g: &F, nv: usize) -> Result<Cert, String> {
    let rv: Vec<Vec<i128>> = rows.iter().map(|r| r[..=nv].to_vec()).collect(); let gv: Vec<i128> = g[..=nv].to_vec();
    match xlp::decide(&rv, &gv, nv) {
        xlp::Verdict::Proved(d, mu) => { let d = big_i128(&d).ok_or("exact d overflows i128")?; let mut v = vec![]; for (i, m) in mu.iter().enumerate() { let m = big_i128(m).ok_or("exact mu overflows i128")?; if m != 0 { v.push((i, m)); } } Ok(Cert { c: 1, d, mu: v }) }
        xlp::Verdict::ProvedEmpty(mu) => { let mut v = vec![]; for (i, m) in mu.iter().enumerate() { let m = big_i128(m).ok_or("exact mu overflows i128")?; if m != 0 { v.push((i, m)); } } Ok(Cert { c: 2, d: 1, mu: v }) }
        xlp::Verdict::False(_) => Err("FALSE (exact LP): the claim is false on the cell".into()),
        xlp::Verdict::Unverified(m) => Err(format!("exact rung could not verify: {}", m)),
    }
}

static NOEXACT_FAILS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn sparse_of(mu: &Vec<i128>) -> Vec<(usize, i128)> { mu.iter().enumerate().filter(|p| *p.1 != 0).map(|p| (p.0, *p.1)).collect() }

/// returns the certificate of  g >= 0 on the cell (c = 1) or of emptiness of the cell (c = 2); `allow_exact = false` -> None instead of the exact rung
static MBLIM: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(60);
static BIGFIX: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static BIGLEFT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn cert_bits(c: &Cert) -> u32 { let mx = c.mu.iter().map(|p| p.1.unsigned_abs()).max().unwrap_or(0).max(c.d.unsigned_abs()); 128 - mx.leading_zeros() }
/// K2: a certificate whose numbers do not fit the lane bound (MBLIM bits) is replaced by the exact rational LP certificate when that one fits
fn prove_cert(rows: &[F], g: &F, nv: usize, stats: &mut Stats, allow_exact: bool) -> Result<Cert, String> {
    let c = prove_cert0(rows, g, nv, stats, allow_exact)?;
    let lim = MBLIM.load(std::sync::atomic::Ordering::Relaxed) as u32;
    if cert_bits(&c) <= lim || !allow_exact || c.c == 2 { return Ok(c); }
    if let Ok(c2) = exact_cert(rows, g, nv) { if cert_bits(&c2) <= lim { BIGFIX.fetch_add(1, std::sync::atomic::Ordering::Relaxed); return Ok(c2); } }
    BIGLEFT.fetch_add(1, std::sync::atomic::Ordering::Relaxed); Ok(c)
}
fn prove_cert0(rows: &[F], g: &F, nv: usize, stats: &mut Stats, allow_exact: bool) -> Result<Cert, String> {
    use std::sync::atomic::Ordering::Relaxed;
    stats.facts += 1;
    if lin_zero(g) { return if g[0] >= 0 { Ok(Cert { c: 1, d: 1, mu: vec![] }) } else { Err("constant facet is negative".into()) }; }
    let gen = stats.gen; let m = rows.len();
    if stats.lc.egen == gen { if let Some((dd, mu)) = &stats.lc.ecert { if mu.len() == m { let mut gm = zero(); gm[0] = -1; if check_identity(rows, &gm, nv, *dd, mu) { stats.st_empty += 1; return Ok(Cert { c: 2, d: *dd, mu: sparse_of(mu) }); } } } }
    let mut warm_used = false;
    if stats.lc.valid && stats.lc.gen == gen && stats.lc.m == m && stats.lc.nv == nv {
        let mut pv = 0u64; let ok = stats.lc.warm(g, &mut pv); stats.piv_warm += pv;
        if ok { warm_used = true; stats.n_warm += 1;
            if stats.lc.phi(g) >= -1e-6 * (1.0 + (g[0] as f64).abs()) { let lc = std::mem::take(&mut stats.lc); let k = certify_c(rows, g, nv, &lc, stats); stats.lc = lc; if let Some((d, mu)) = k { return Ok(Cert { c: 1, d, mu }); } } }
        else { stats.n_warmfb += 1; }
    }
    if warm_used { stats.n_warmfb += 1; }
    let mut pv = 0u64; let okc = stats.lc.cold(rows, g, nv, &mut pv); stats.piv_cold += pv; stats.n_cold += 1; stats.sum_m += m as u64; stats.lc.gen = gen;
    if !okc {
        stats.lc.valid = false;
        if let Some((dd, mu)) = prove_empty2(rows, nv) { stats.lc.egen = gen; stats.lc.ecert = Some((dd, mu.clone())); stats.st_empty += 1; return Ok(Cert { c: 2, d: dd, mu: sparse_of(&mu) }); }
        if !allow_exact { return Err("noexact".into()); }
        NOEXACT_FAILS.fetch_add(1, Relaxed); return exact_cert(rows, g, nv);
    }
    if stats.lc.phi(g) < -1e-6 * (1.0 + (g[0] as f64).abs()) { if !allow_exact { return Err("noexact".into()); } NOEXACT_FAILS.fetch_add(1, Relaxed); return exact_cert(rows, g, nv); }
    let lc = std::mem::take(&mut stats.lc); let k = certify_c(rows, g, nv, &lc, stats); stats.lc = lc;
    if let Some((d, mu)) = k { return Ok(Cert { c: 1, d, mu }); }
    if let Some((dd, mu)) = prove_empty2(rows, nv) { stats.lc.egen = gen; stats.lc.ecert = Some((dd, mu.clone())); stats.st_empty += 1; return Ok(Cert { c: 2, d: dd, mu: sparse_of(&mu) }); }
    if !allow_exact { return Err("noexact".into()); }
    NOEXACT_FAILS.fetch_add(1, Relaxed); exact_cert(rows, g, nv)
}

// ---------------- kind-0 parts (copy of the kind 0 branch of `facets`, returning the pieces) ----------------
struct Parts0 { val: Vec<F>, lows: Vec<F>, ups: Vec<F>, jf: F }
fn zz_enc(i: i128) -> i128 { if i >= 0 { 2 * i } else { -2 * i - 1 } }

/// parse witness bytes; returns (facets, tokens, parts for kind 0)
fn read_wit(st: &St, rd: &mut Rd) -> Result<(Vec<F>, Vec<i128>, Option<Parts0>), String> {
    let p0 = rd.p;
    let mut rd2 = Rd { b: rd.b, p: p0 };
    let fs = facets(st, rd, &|_f, _e| true)?;
    let n = st.n;
    let kind = rd2.u8()?;
    let mut toks: Vec<i128> = vec![kind as i128];
    let mut parts = None;
    if kind == 0 {
        let bid = rd2.u()?; let mask = rd2.u()?; let w = rd2.u()? as usize;
        let k = mask.count_ones() as usize;
        toks.push(bid as i128); toks.push(k as i128); toks.push(w as i128);
        let mut ms = vec![]; for _ in 0..k { let m = rd2.i()? as i128; toks.push(zz_enc(m)); ms.push(m); }
        // recompute parts
        let tr: Vec<usize> = (2..=k + 1).collect(); let g: Vec<usize> = (k + 2..=n).collect();
        let (j, a8, b8) = st.wins[w]; let j = j as i128;
        let mut jf = zero(); let mut val: Vec<F> = Vec::new();
        if bid > 0 {
            let mut nq = Vec::new(); for q in 0..g.len() { let d = ((bid >> (2 * q)) & 3) as i128; nq.push(d); jf[st.rho(g[q])] += d * 2; }
            for q in 0..g.len() { let mut v = neg(&jf); v[st.rho(g[q])] += nq[q] * st.sc; val.push(v); }
        } else {
            let mut l = zero();
            for q in (0..g.len()).rev() { if q + 1 < g.len() { let mut v = neg(&l); v[st.rho(g[q])] += st.sc - 2; val.push(v); } let mut nl = zero(); for t in 0..=NVMAX { nl[t] = 2 * l[t]; } nl[st.rho(g[q])] += 2; l = nl; }
            jf = l;
        }
        let mut lows: Vec<F> = Vec::new(); let mut ups: Vec<F> = Vec::new();
        let mut a = zero(); a[0] = a8; lows.push(a); let mut b = zero(); b[0] = b8; ups.push(b);
        for (ti, &i) in tr.iter().enumerate() {
            let m = ms[ti];
            let mut lo = zero(); lo[st.rho(i)] = st.sc * m + 1; let mut up = zero(); up[st.rho(i)] = st.sc * m + st.sc - 1;
            if !st.unit { lo[st.yv(i)] = -st.sc * j; up[st.yv(i)] = -st.sc * j; }
            lows.push(lo); ups.push(up);
        }
        let jz = lin_zero(&jf) && jf[0] == 0;
        let mut out = val.clone();
        for ia in 0..lows.len() { for ib in 0..ups.len() { if ia == ib && jz { continue; } let mut f = zero(); for t in 0..=NVMAX { f[t] = ups[ib][t] - lows[ia][t] - jf[t]; } out.push(f); } }
        if out != fs { return Err("internal: kind-0 recomputation differs from facets()".into()); }
        parts = Some(Parts0 { val, lows, ups, jf });
    } else if kind == 2 {
        let lid = rd2.u()? as usize; let _mask = rd2.u()?; let pw = rd2.u()?;
        let (f, ent) = &st.lists[lid]; let k = n - 1 - *f;
        toks.push(lid as i128);
        for e in 0..ent.len() { toks.push(((pw >> (6 * e)) & 63) as i128); }
        for _ in 0..ent.len() * k { let m = rd2.i()? as i128; toks.push(zz_enc(m)); }
    } else { return Err("witness kind not supported by the Lean checker".into()); }
    if rd2.p != rd.p { return Err("internal: witness parse length differs".into()); }
    Ok((fs, toks, parts))
}

fn skip_walk(st: &St, rd: &mut Rd) -> Result<(), String> {
    let tag = rd.u8()?;
    match tag {
        4 => { for _ in 0..8 { rd.u8()?; } Ok(()) }
        6 => { rd.u8()?; Ok(()) }
        1 => {
            let _ = facets(st, rd, &|_f, _e| true)?;
            loop {
                let t2 = rd.u8()?;
                match t2 {
                    2 | 8 | 11 | 5 => { rd.u8()?; if t2 == 11 { rd_uleb(rd)?; } if t2 != 5 { skip_walk(st, rd)?; } }
                    3 => { let f = rd.u8()?; if f == 2 { skip_walk(st, rd)?; } return Ok(()); }
                    _ => return Err("skip: bad tag".into()),
                }
            }
        }
        _ => Err(format!("skip: unexpected tag {} at offset {}", tag, rd.p)),
    }
}

fn split(h: &F) -> (F, F) { (neg(h), *h) }
// ---- fact-per-Nat tokens: a certificate becomes ONE placeholder token (1<<100)+index into PCERTS; write_chunk packs the Nat ----
#[derive(Clone)]
struct PCert { c: u8, d: i128, mu: Vec<(usize, i128)>, nvec: Vec<i128> }
static PCERTS: Mutex<Vec<PCert>> = Mutex::new(Vec::new());
static MAXC: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static MAXM: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
// SPLIT_FAST: the packed readers RV/RD require, for every inline kind-0 witness token u, 4*(sc*(u+1)+sc+1+sc*j) < beta = 2^BE (WLeafRV2 tokOK), and the header conditions of hdrOKV;
// WITNEED = the largest such value seen (rd=1 only); write_chunk raises BE to bitsof(WITNEED).  Without it a Par whose BE comes from the row coefficients alone can reject a kind-0 witness at the reader.
static WITNEED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
fn track(f: &F) { let mut m = 0u64; for t in 0..=NVMAX { let a = f[t].unsigned_abs(); m = m.max(a.min(u64::MAX as u128) as u64); } MAXC.fetch_max(m, std::sync::atomic::Ordering::Relaxed); }
fn certify_n(rows: &[F], g: &F, nv: usize, lc: &LpCtx) -> Option<usize> {
    let (m, w, nc) = (lc.m, lc.w, lc.nc);
    let mut lam: [(usize, f64); NVMAX] = [(0, 0.0); NVMAX]; let mut nl = 0;
    for r in 0..nv { let c = lc.basis[r]; if c < m { lam[nl] = (c, lc.t[r * w + nc].max(0.0)); nl += 1; } }
    let lam = &lam[..nl];
    let mut mu: [(usize, i128); NVMAX] = [(0, 0); NVMAX];
    for d in 1..=5040i128 {
        let mut ok = true;
        for (k, &(c, l)) in lam.iter().enumerate() { let x = l * d as f64; let r = x.round(); if (x - r).abs() > 1e-6 * (1.0 + x.abs()) { ok = false; break; } mu[k] = (c, ri(r)); }
        if ok && check_sparse(rows, g, nv, d, &mu[..nl]) { return Some(mu[..nl].iter().filter(|p| p.1 != 0).count()); }
    }
    for (k, &(c, l)) in lam.iter().enumerate() { mu[k] = (c, ri((l * 17592186044416.0).round())); }
    if check_sparse(rows, g, nv, 1i128 << 44, &mu[..nl]) { return Some(mu[..nl].iter().filter(|p| p.1 != 0).count()); }
    let mut a = vec![vec![0i128; nv]; nv]; let mut rhs = vec![0i128; nv];
    for v in 0..nv { rhs[v] = -g[1 + v]; }
    for (k, &c) in lc.basis.iter().enumerate() { for v in 0..nv { a[v][k] = if c < m { -rows[c][1 + v] } else if c < m + nv { if c - m == v { 1 } else { 0 } } else { if c - m - nv == v { -1 } else { 0 } }; } }
    if let Some((z, det)) = exact_solve(&a, &rhs) {
        if z.iter().all(|&x| x >= 0) {
            let mut mu2: Vec<(usize, i128)> = Vec::new(); for (k, &c) in lc.basis.iter().enumerate() { if c < m && z[k] != 0 { mu2.push((c, z[k])); } }
            if check_sparse(rows, g, nv, det, &mu2) { return Some(mu2.len()); }
        }
    }
    None
}

/// Some(nnz) if g >= 0 on {rows >= 0} n box is certified exactly (nnz = number of row multipliers; 99 = cell proved empty); None otherwise.
/// `lc` is a private LP context; warm start is used only when `warm` (same rows as the previous call on this context).
fn try_prove(rows: &[F], g: &F, nv: usize, lc: &mut LpCtx, warm: bool, piv: &mut u64) -> Option<usize> {
    if lin_zero(g) { return if g[0] >= 0 { Some(0) } else { None }; }
    let m = rows.len();
    let tol = -1e-6 * (1.0 + (g[0] as f64).abs());
    if warm && lc.valid && lc.m == m && lc.nv == nv {
        if lc.warm(g, piv) { if lc.phi(g) >= tol { if let Some(n) = certify_n(rows, g, nv, lc) { return Some(n); } } }
    }
    let okc = lc.cold(rows, g, nv, piv);
    if !okc { lc.valid = false; if prove_empty2(rows, nv).is_some() { return Some(99); } return None; }
    if lc.phi(g) < tol { return None; }
    certify_n(rows, g, nv, lc)
}

fn nh(f: &F) -> u64 { let mut g = 0i128; for t in 0..=NVMAX { let (mut a, mut b) = (g.abs(), f[t].abs()); while b != 0 { let t2 = a % b; a = b; b = t2; } g = a; } if g == 0 { g = 1; }
    let mut h: u64 = 0xcbf29ce484222325; for t in 0..=NVMAX { let x = f[t] / g; for b in (x as i64).to_le_bytes() { h ^= b as u64; h = h.wrapping_mul(0x100000001b3); } } h }
fn sub(a: &F, b: &F) -> F { let mut c = zero(); for t in 0..=NVMAX { c[t] = a[t] - b[t]; } c }

// =====================================================================================================
// K7_GATE: two-pass converter for the lemma leaf (FABLE_K7B/LEAN_SKETCH.md, simplified to row-sum lemmas).
// Pass 1 (mode 1) walks one chunk and plans every leaf: dominance leaf (Lemma DOM), every needed linear form (a "lemma row") placed at its
//   minimal prefix of the row stack (chunk-local).  Pass 2 (mode 2) walks again with the same push-event ids and emits tokens:
//   LEM tokens (6 H) right after the push event that carries the lemma, and the leaf `3 4 SLOTS` (each non-cut facet is the sum of
//   at most three lemma rows, addressed by slot number in the lemma stack K) or `3 5 F` (cell proved empty).
// Round trip in Rust: every lemma has an exact Farkas identity (check_sparse), every facet is re-summed from the K rows (exact i128).
// =====================================================================================================
use std::collections::VecDeque;

struct Job { id: u64, buf: usize, off: usize, rows: Vec<F>, piece: u64 }
#[derive(Clone)]
struct PLem { g: F, cert: usize }
static PLEMS: Mutex<Vec<PLem>> = Mutex::new(Vec::new());
static PSLOTS: Mutex<Vec<Vec<u32>>> = Mutex::new(Vec::new());
static PTL: Mutex<Vec<Vec<F>>> = Mutex::new(Vec::new());
static TLIT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
// ---- RH_DICT additions (2026-12-27): renonce (rule S), witness dictionary, scope-uniform Par, audit ----
static ITEMHOLES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
// K2: item holes carry the cell (rows) they stand for, so the hole can become a hypothesis statement; HOLESEQ = hole emission order ((0, item id) | (1, chunk id))
static IHCELLS: Mutex<Vec<(String, Vec<F>)>> = Mutex::new(Vec::new());
static UNRESSEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static HOLESEQ: Mutex<Vec<(u8, u64)>> = Mutex::new(Vec::new());
static RENONCE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
static DICTON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
// CHUNK_COST: dictk2=1 (with dict=): only kind-2 witnesses (wt[0] != 0) go through the dictionary, emitted as token j+1; kind-0 witnesses stay inline (first token 0)
static DICTK2: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static SALTSEEN: Mutex<Option<HashSet<u64>>> = Mutex::new(None);
static SALTDUPDONE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static MBX: Mutex<Option<String>> = Mutex::new(None);
static PLANMODE: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);   // 0 off, 1 collect occurrences, 2 use the plan
static PLANPOS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static SALTPLANCLASH: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static SALTPLAN: Mutex<Vec<Option<(usize, i128)>>> = Mutex::new(Vec::new());
struct SaltRec { c: u8, d: i128, len: usize, kcap: i128, mb: u32, ok: bool }
static SALTREC: Mutex<Vec<SaltRec>> = Mutex::new(Vec::new());
/// low 64 bits of the F token of variant (pad, k) of a certificate with (c, d, len): exact for 54 <= MB <= 100 (layout c | d | len | lane-0 nonce ...)
fn salt_lo(c: u8, d: i128, len: usize, mb: u32, pad: usize, k: i128) -> u64 { (((c as u128) | (((d * k) as u128) << 2) | (((len + pad) as u128) << (2 + mb as usize))) & 0xffff_ffff_ffff_ffffu128) as u64 }
/// Global assignment of distinct low words: certificates are processed in ascending order of their scaling room kcap (ties: packing order) and each takes the first free
/// variant in the order (k ascending, pad ascending).  For certificates of one (c, d) the allowed variants are a prefix of that order, so this is the earliest-deadline
/// first rule: it finds a complete assignment whenever one exists (Hall), which first-come first-served in packing order does not.
fn plan_assign(recs: &[SaltRec]) -> Vec<Option<(usize, i128)>> {
    let mut order: Vec<usize> = (0..recs.len()).filter(|&i| recs[i].ok).collect();
    order.sort_by_key(|&i| (recs[i].kcap, i));
    let mut plan: Vec<Option<(usize, i128)>> = vec![None; recs.len()];
    let mut occ: HashSet<u64> = HashSet::new(); let mut cur: HashMap<(u8, i128, usize, u32), i128> = HashMap::new();
    for &i in &order {
        let r = &recs[i];
        let classes: usize = if 2 + r.mb >= 64 { 1 } else { 1usize << (64 - 2 - r.mb) };
        let padmax = (classes - 1).min(255usize.saturating_sub(r.len)).min(24);
        let key = (r.c, r.d, r.len, r.mb);
        let mut k = *cur.get(&key).unwrap_or(&1);
        let mut advancing = true;
        while k <= r.kcap {
            let mut free_pad: Option<usize> = None; let mut all_occ = true;
            for pad in 0..=padmax { let lo = salt_lo(r.c, r.d, r.len, r.mb, pad, k); if !occ.contains(&lo) { if free_pad.is_none() { free_pad = Some(pad); } all_occ = false; } }
            if all_occ { if advancing { cur.insert(key, k + 1); } k += 1; continue; }
            advancing = false;
            if let Some(pad) = free_pad { occ.insert(salt_lo(r.c, r.d, r.len, r.mb, pad, k)); plan[i] = Some((pad, k)); break; }
        }
    }
    plan
}
static SALTPLANON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static SALTOLD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static SALTVAR: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static SALTNS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static SALTCUR: Mutex<Option<HashMap<(u8, i128, usize, usize), i128>>> = Mutex::new(None);
static SALTMISS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static STUBMODE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static NOWRITE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static AUDIT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
struct DictSt { map: HashMap<Vec<i128>, usize>, order: Vec<Vec<i128>>, uses: u64, nodes_at: Vec<(u64, usize)> }
static DICT: Mutex<Option<DictSt>> = Mutex::new(None);
static PARFIX: Mutex<Option<[u64; 5]>> = Mutex::new(None);
static PARMAX: Mutex<[u64; 5]> = Mutex::new([0; 5]);

// ---- FUSED (2026-12-31): one walk; chunk packing deferred until PARMAX is known.  Snapshots are spilled to a temp file (bounded memory) and read back at the end. ----
static FUSED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static NEEDONLY: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
struct Deferred { out: String, name: String, id: u64, rows: Vec<F>, nv: usize, toks: Vec<i128>, nodes: u64, pc: Vec<PCert>, pl: Vec<PLem>, ps: Vec<Vec<u32>>, ptl: Vec<Vec<F>>, maxc: u64, maxm: u64, ih: u64, ihc: Vec<(String, Vec<F>)>, hs: Vec<(u8, u64)>, stub: bool }
struct Meta { off: u64, len: u64 }
struct Spill { f: std::fs::File, path: String, end: u64, metas: Vec<Meta> }
static SPILL: Mutex<Option<Spill>> = Mutex::new(None);
struct Wb(Vec<u8>);
impl Wb { fn u(&mut self, x: u64) { self.0.extend_from_slice(&x.to_le_bytes()); } fn i(&mut self, x: i128) { self.0.extend_from_slice(&x.to_le_bytes()); }
    fn s(&mut self, x: &str) { self.u(x.len() as u64); self.0.extend_from_slice(x.as_bytes()); } fn f(&mut self, x: &F) { for v in x.iter() { self.i(*v); } }
    fn vf(&mut self, x: &[F]) { self.u(x.len() as u64); for r in x { self.f(r); } } }
struct Rb<'a>(&'a [u8], usize);
impl<'a> Rb<'a> { fn u(&mut self) -> u64 { let v = u64::from_le_bytes(self.0[self.1..self.1 + 8].try_into().unwrap()); self.1 += 8; v } fn i(&mut self) -> i128 { let v = i128::from_le_bytes(self.0[self.1..self.1 + 16].try_into().unwrap()); self.1 += 16; v }
    fn s(&mut self) -> String { let n = self.u() as usize; let v = String::from_utf8(self.0[self.1..self.1 + n].to_vec()).unwrap(); self.1 += n; v }
    fn f(&mut self) -> F { let mut a = [0i128; NVMAX + 1]; for k in 0..=NVMAX { a[k] = self.i(); } a } fn vf(&mut self) -> Vec<F> { let n = self.u() as usize; (0..n).map(|_| self.f()).collect() } }
fn ser(d: &Deferred) -> Vec<u8> {
    let mut w = Wb(Vec::new());
    w.s(&d.out); w.s(&d.name); w.u(d.id); w.vf(&d.rows); w.u(d.nv as u64); w.u(d.toks.len() as u64); for t in &d.toks { w.i(*t); } w.u(d.nodes);
    w.u(d.pc.len() as u64); for c in &d.pc { w.u(c.c as u64); w.i(c.d); w.u(c.mu.len() as u64); for &(a, b) in &c.mu { w.u(a as u64); w.i(b); } w.u(c.nvec.len() as u64); for &x in &c.nvec { w.i(x); } }
    w.u(d.pl.len() as u64); for l in &d.pl { w.f(&l.g); w.u(l.cert as u64); }
    w.u(d.ps.len() as u64); for p in &d.ps { w.u(p.len() as u64); for &x in p { w.u(x as u64); } }
    w.u(d.ptl.len() as u64); for p in &d.ptl { w.vf(p); }
    w.u(d.maxc); w.u(d.maxm); w.u(d.ih);
    w.u(d.ihc.len() as u64); for (k, v) in &d.ihc { w.s(k); w.vf(v); } w.u(d.hs.len() as u64); for &(a, b) in &d.hs { w.u(a as u64); w.u(b); } w.u(d.stub as u64);
    w.0
}
fn de(b: &[u8]) -> Deferred {
    let mut r = Rb(b, 0);
    let out = r.s(); let name = r.s(); let id = r.u(); let rows = r.vf(); let nv = r.u() as usize; let nt = r.u() as usize; let toks: Vec<i128> = (0..nt).map(|_| r.i()).collect(); let nodes = r.u();
    let npc = r.u() as usize; let pc: Vec<PCert> = (0..npc).map(|_| { let c = r.u() as u8; let d = r.i(); let nm = r.u() as usize; let mu: Vec<(usize, i128)> = (0..nm).map(|_| { let a = r.u() as usize; (a, r.i()) }).collect(); let nn = r.u() as usize; let nvec: Vec<i128> = (0..nn).map(|_| r.i()).collect(); PCert { c, d, mu, nvec } }).collect();
    let npl = r.u() as usize; let pl: Vec<PLem> = (0..npl).map(|_| { let g = r.f(); PLem { g, cert: r.u() as usize } }).collect();
    let nps = r.u() as usize; let ps: Vec<Vec<u32>> = (0..nps).map(|_| { let n = r.u() as usize; (0..n).map(|_| r.u() as u32).collect() }).collect();
    let nptl = r.u() as usize; let ptl: Vec<Vec<F>> = (0..nptl).map(|_| r.vf()).collect();
    let maxc = r.u(); let maxm = r.u(); let ih = r.u();
    let nih = r.u() as usize; let ihc: Vec<(String, Vec<F>)> = (0..nih).map(|_| { let k = r.s(); (k, r.vf()) }).collect(); let nhs = r.u() as usize; let hs: Vec<(u8, u64)> = (0..nhs).map(|_| { let a = r.u() as u8; (a, r.u()) }).collect(); let stub = r.u() != 0;
    Deferred { out, name, id, rows, nv, toks, nodes, pc, pl, ps, ptl, maxc, maxm, ih, ihc, hs, stub }
}
fn emit_chunk(out: &str, name: &str, id: u64, rows: &Vec<F>, nv: usize, toks: &Vec<i128>, nodes: u64) -> (u32, usize) {
    if !FUSED.load(std::sync::atomic::Ordering::Relaxed) { return write_chunk(out, name, id, rows, nv, toks, nodes); }
    NEEDONLY.store(true, std::sync::atomic::Ordering::Relaxed);
    let r = write_chunk(out, name, id, rows, nv, toks, nodes);   // updates PARMAX, returns before packing
    NEEDONLY.store(false, std::sync::atomic::Ordering::Relaxed);
    let d = Deferred { out: out.to_string(), name: name.to_string(), id, rows: rows.clone(), nv, toks: toks.clone(), nodes,
        pc: PCERTS.lock().unwrap().clone(), pl: PLEMS.lock().unwrap().clone(), ps: PSLOTS.lock().unwrap().clone(), ptl: PTL.lock().unwrap().clone(),
        maxc: MAXC.load(std::sync::atomic::Ordering::Relaxed), maxm: MAXM.load(std::sync::atomic::Ordering::Relaxed), ih: ITEMHOLES.load(std::sync::atomic::Ordering::Relaxed), ihc: IHCELLS.lock().unwrap().clone(), hs: HOLESEQ.lock().unwrap().clone(), stub: STUBMODE.load(std::sync::atomic::Ordering::Relaxed) };
    let blob = ser(&d);
    let mut g = SPILL.lock().unwrap();
    if g.is_none() { let path = format!("{}/.fused_spill.tmp", out); *g = Some(Spill { f: std::fs::File::create(&path).unwrap(), path, end: 0, metas: vec![] }); }
    let sp = g.as_mut().unwrap(); sp.f.write_all(&blob).unwrap(); sp.metas.push(Meta { off: sp.end, len: blob.len() as u64 }); sp.end += blob.len() as u64;
    r
}
fn flush_deferred() -> (u64, u64, usize) {
    let sp = match SPILL.lock().unwrap().take() { Some(s) => s, None => return (0, 0, 0) };
    let mut sp = sp; sp.f.flush().unwrap(); drop(sp.f);
    let data = std::fs::File::open(&sp.path).unwrap();
    let pm = *PARMAX.lock().unwrap();
    let w_min = ((pm[3] + pm[2] + 16) + 7) / 8 * 8;   // D2: lane width must satisfy W >= roundup8(MB+BE+16) (parOK) even when MB and BE maxima come from different chunks
    let mut pf = pm; if pf[0] < w_min { pf[0] = w_min; }
    // D3 (optional): mbx=E widens MB by E bits; mbx=auto widens MB to fill the free headroom of the lane width W (no change of W).  The extra MB bits are
    // the room the salt scaling needs for certificates whose multipliers fill all MB bits; the Lean reader reads MB from the par line, so nothing else changes.
    match MBX.lock().unwrap().as_deref() {
        Some("auto") => { let fill = pf[0].saturating_sub(pf[2] + 16); if fill > pf[3] { pf[3] = fill; } }
        Some(e) => { pf[3] += e.parse::<u64>().unwrap(); let wm = ((pf[3] + pf[2] + 16) + 7) / 8 * 8; if pf[0] < wm { pf[0] = wm; } }
        None => {}
    }
    eprintln!("FUSED PARMAX {:?} -> PARFIX {:?} (D2 width fix {})", pm, pf, if pf[0] != pm[0] { "APPLIED" } else { "not needed" });
    { let mut g = PARFIX.lock().unwrap(); if g.is_none() { *g = Some(pf); } }
    let n = sp.metas.len() as u64; let mut tt = 0u64; let mut mt = 0usize;
    use std::os::unix::fs::FileExt;
    if SALTPLANON.load(std::sync::atomic::Ordering::Relaxed) {
        // pass 1: collect the certificate occurrences in packing order, then assign distinct low words globally
        PLANMODE.store(1, std::sync::atomic::Ordering::Relaxed);
        for m in &sp.metas {
            let mut buf = vec![0u8; m.len as usize]; data.read_exact_at(&mut buf, m.off).unwrap();
            let d = de(&buf);
            *PCERTS.lock().unwrap() = d.pc; *PLEMS.lock().unwrap() = d.pl; *PSLOTS.lock().unwrap() = d.ps; *PTL.lock().unwrap() = d.ptl;
            MAXC.store(d.maxc, std::sync::atomic::Ordering::Relaxed); MAXM.store(d.maxm, std::sync::atomic::Ordering::Relaxed);
            write_chunk(&d.out, &d.name, d.id, &d.rows, d.nv, &d.toks, d.nodes);
        }
        let t0 = std::time::Instant::now();
        let plan = plan_assign(&SALTREC.lock().unwrap());
        let (np, nn) = (plan.iter().filter(|x| x.is_some()).count(), plan.len());
        eprintln!("SALTPLAN occurrences {} planned {} unplanned {} (plan time {:.2} s)", nn, np, nn - np, t0.elapsed().as_secs_f64());
        *SALTPLAN.lock().unwrap() = plan; PLANPOS.store(0, std::sync::atomic::Ordering::Relaxed);
        PLANMODE.store(2, std::sync::atomic::Ordering::Relaxed);
    }
    for m in &sp.metas {
        let mut buf = vec![0u8; m.len as usize]; data.read_exact_at(&mut buf, m.off).unwrap();
        let d = de(&buf);
        *PCERTS.lock().unwrap() = d.pc; *PLEMS.lock().unwrap() = d.pl; *PSLOTS.lock().unwrap() = d.ps; *PTL.lock().unwrap() = d.ptl;
        MAXC.store(d.maxc, std::sync::atomic::Ordering::Relaxed); MAXM.store(d.maxm, std::sync::atomic::Ordering::Relaxed); ITEMHOLES.store(d.ih, std::sync::atomic::Ordering::Relaxed);
        *IHCELLS.lock().unwrap() = d.ihc; *HOLESEQ.lock().unwrap() = d.hs; STUBMODE.store(d.stub, std::sync::atomic::Ordering::Relaxed);
        let (_, nt) = write_chunk(&d.out, &d.name, d.id, &d.rows, d.nv, &d.toks, d.nodes); tt += nt as u64; mt = mt.max(nt);
    }
    std::fs::remove_file(&sp.path).ok();
    (n, tt, mt)
}
static PARSEEN: Mutex<Option<std::collections::BTreeMap<[u64; 5], u64>>> = Mutex::new(None);
static LOWSEEN: Mutex<Option<(HashSet<u64>, u64, u64)>> = Mutex::new(None); // (distinct low64 of big tokens, big tokens, distinct low32 of renonced tokens)
fn next_nonce() -> u64 { let n = NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed); assert!(n < (1u64 << 32), "renonce counter exhausted (2^32 tokens)"); n }
fn dict_index(wt: &Vec<i128>) -> usize {
    let mut g = DICT.lock().unwrap(); let d = g.as_mut().unwrap(); d.uses += 1;
    if let Some(&j) = d.map.get(wt) { return j; }
    let j = d.order.len(); d.map.insert(wt.clone(), j); d.order.push(wt.clone()); j
}
fn push_tl(toks: &mut Vec<i128>, rows: &Vec<F>) { if TLIT.load(std::sync::atomic::Ordering::Relaxed) { let mut p = PTL.lock().unwrap(); p.push(rows.clone()); toks.push((1i128 << 103) + (p.len() - 1) as i128); } }

fn push_cert_v(t: &mut Vec<i128>, c: &Cert, rows: &[F], g: &F, nv: usize, rt: &mut (u64, u64)) -> Result<(), String> {
    let target = if c.c == 2 { let mut e = zero(); e[0] = -1; e } else { *g };
    if !check_sparse(rows, &target, nv, c.d, &c.mu) { return Err("round-trip: certificate fails the exact identity".into()); }
    rt.0 += 1;
    let n = rows.len();
    let mut e = vec![0i128; nv + 1];
    for l in 0..=nv { e[l] = c.d * target[l]; }
    for &(i, m) in &c.mu { for l in 0..=nv { e[l] -= m * rows[i][l]; } }
    let mut nvec = vec![0i128; nv + 1]; let mut sn = 0i128;
    for l in 1..=nv { if e[l] < 0 { nvec[l] = -e[l]; sn += -e[l]; } }
    if e[0] < sn { return Err("round-trip: e_0 < sum of slacks".into()); }
    let mu: Vec<(usize, i128)> = c.mu.iter().filter(|p| p.1 != 0).map(|&(i, m)| (n - 1 - i, m)).collect();
    track(&target); for r in rows { track(r); }
    let mut mm = c.d.unsigned_abs(); for p in &mu { mm = mm.max(p.1.unsigned_abs()); }
    MAXM.fetch_max(mm.min(u64::MAX as u128) as u64, std::sync::atomic::Ordering::Relaxed);
    if mm >= (1u128 << 60) { rt.1 += 1; eprintln!("BIGCERT bits {} d bits {} nmu {}", 128 - mm.leading_zeros(), 128 - c.d.unsigned_abs().leading_zeros(), mu.len()); }
    let mut pc = PCERTS.lock().unwrap(); pc.push(PCert { c: c.c, d: c.d, mu, nvec });
    t.push((1i128 << 100) + (pc.len() - 1) as i128);
    Ok(())
}

struct DomPlan { astar: Vec<usize>, bstar: Vec<usize>, ia: Vec<usize>, ib: Vec<usize>, p1: Vec<Option<F>>, p2: Vec<Option<F>>, cores: Vec<Vec<F>> }
struct Plan { empty: bool, k2: bool, facets: Vec<(usize, [Option<F>; 3])>, dom: Option<DomPlan> }
static DOMON: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

#[derive(Default)]
struct Cnt { nodes: u64, leaves: u64, empty_leaves: u64, lem: u64, lem_cheap: u64, facets: u64, slot_uses: u64, holes: u64, cuts: u64, dead: u64,
    dom_leaves: u64, asz: [u64; 8], bsz: [u64; 8], dom_fail: u64, close1: u64, close2: u64, k2_leaves: u64, k2_facets: u64, k_hist: [u64; 8], lem_by_k: [u64; 8], leaves_by_k: [u64; 8], kmax: usize, kalive_sum: u64, lemma_forms_leaf: u64, rd_leaves: u64, rd_fallback: u64 }

struct Gx<'a> {
    st: &'a St, bufs: Vec<Vec<u8>>, jobs: VecDeque<Job>, next_id: u64, maxnodes: usize,
    mode: u8, nodes_in_chunk: usize, idc: u64, n0: usize,
    place: HashMap<u64, Vec<F>>, placed: HashSet<(F, u64)>, plans: Vec<Plan>, leafctr: usize, kst: Vec<F>,
    stats: Stats, lc: LpCtx, lc2: LpCtx, piv: u64, rt: (u64, u64), c: Cnt,
}

fn new_id(gx: &mut Gx) -> u64 { gx.idc += 1; gx.idc }

fn min_prefix(gx: &mut Gx, rows: &[F], g: &F) -> usize {
    let nv = gx.st.nv; let mut piv = 0u64;
    let (mut lo, mut hi) = (0usize, rows.len());
    if try_prove(&rows[..0], g, nv, &mut gx.lc2, false, &mut piv).map_or(false, |n| n != 99) { gx.piv += piv; return 0; }
    lo = 1;
    while lo < hi { let mid = (lo + hi) / 2; if try_prove(&rows[..mid], g, nv, &mut gx.lc2, false, &mut piv).is_some() { hi = mid; } else { lo = mid + 1; } }
    gx.piv += piv; hi
}

fn emit_lemmas(gx: &mut Gx, id: u64, rows: &Vec<F>, toks: &mut Vec<i128>) -> Result<(), String> {
    let nv = gx.st.nv;
    let gs: Vec<F> = match gx.place.get(&id) { Some(v) => v.clone(), None => return Ok(()) };
    for g in gs {
        let c = prove_cert(rows, &g, nv, &mut gx.stats, true)?;
        if c.c != 1 { return Err("lemma placed on an empty prefix cell".into()); }
        let mut tmp: Vec<i128> = vec![];
        push_cert_v(&mut tmp, &c, rows, &g, nv, &mut gx.rt)?;
        track(&g);
        let cert_idx = (tmp[0] - (1i128 << 100)) as usize;
        let mut pl = PLEMS.lock().unwrap(); pl.push(PLem { g, cert: cert_idx });
        toks.push(6); toks.push((1i128 << 101) + (pl.len() - 1) as i128);
        gx.kst.push(g); gx.c.lem += 1;
        if c.mu.len() <= 1 { gx.c.lem_cheap += 1; }
    }
    Ok(())
}

fn analyze_leaf(gx: &mut Gx, rows: &Vec<F>, ids: &Vec<u64>, fs: &Vec<F>, cuts: &Vec<usize>, pa: &Parts0) -> Result<Plan, String> {
    let nv = gx.st.nv; let nval = pa.val.len(); let n1 = pa.lows.len(); let k = n1 - 1;
    let jz = lin_zero(&pa.jf) && pa.jf[0] == 0;
    let lows = pa.lows.clone();
    let ups: Vec<F> = pa.ups.iter().map(|u| sub(u, &pa.jf)).collect();
    let mut piv = 0u64; gx.lc.valid = false;
    // fidx matrix
    let mut fi = vec![vec![None; n1]; n1]; { let mut c = nval; for a in 0..n1 { for b in 0..n1 { if a == b && jz { continue; } fi[a][b] = Some(c); c += 1; } } if c != fs.len() { return Err("facet count mismatch".into()); } }
    // empty cell?
    for i in 0..fs.len() { if cuts.contains(&i) || lin_zero(&fs[i]) { continue; }
        match try_prove(rows, &fs[i], nv, &mut gx.lc, true, &mut piv) { Some(99) => { gx.piv += piv; return Ok(Plan { empty: true, k2: false, facets: vec![], dom: None }); } _ => {} }
        break; }
    let mut dl = vec![vec![false; n1]; n1]; let mut du = vec![vec![false; n1]; n1];
    for a in 0..n1 { for b in 0..n1 { if a == b { continue; }
        dl[a][b] = try_prove(rows, &sub(&lows[b], &lows[a]), nv, &mut gx.lc, true, &mut piv).is_some();
        du[a][b] = try_prove(rows, &sub(&ups[a], &ups[b]), nv, &mut gx.lc, true, &mut piv).is_some();
    } }
    let pick = |d: &Vec<Vec<bool>>| -> (Vec<usize>, Vec<usize>) {
        let mut alive = vec![true; n1];
        for a in 0..n1 { if (0..n1).any(|b| b != a && alive[b] && d[a][b]) { alive[a] = false; } }
        let mut map: Vec<usize> = (0..n1).collect();
        for a in 0..n1 { if !alive[a] { match (0..n1).find(|&b| alive[b] && d[a][b]) { Some(b) => map[a] = b, None => alive[a] = true } } }
        ((0..n1).filter(|&a| alive[a]).collect(), map)
    };
    let (astar, ra) = pick(&dl); let (bstar, rb) = pick(&du);
    gx.c.dom_leaves += 1; gx.c.asz[astar.len().min(7)] += 1; gx.c.bsz[bstar.len().min(7)] += 1;
    // plan: facet i = p1(a) + p2(b) + core(x, y)
    if DOMON.load(std::sync::atomic::Ordering::Relaxed) {
        // direct dominance leaf (flag 6): needs EVERY core (A*[i], B*[j]) provable on the leaf cell
        // SPLIT_FAST: the LP context and the pivot counter are restored when the attempt fails, so that the classic path below sees exactly the state it would have seen without rd=1
        // (certify_n depends on the warm-start basis; without the restore a later form could fail to certify: 'lemma form not provable on the leaf cell', chunk 172 of dd718387)
        let lc_save = gx.lc.clone(); let piv_save = piv;
        let mut cores = vec![vec![zero(); bstar.len()]; astar.len()]; let mut ok = true;
        'oc: for (ii, &x) in astar.iter().enumerate() { for (jj, &y) in bstar.iter().enumerate() {
            let g = sub(&ups[y], &lows[x]);
            if try_prove(rows, &g, nv, &mut gx.lc, true, &mut piv).is_none() { ok = false; break 'oc; }
            cores[ii][jj] = g; } }
        if ok {
            let ia: Vec<usize> = (0..n1).map(|a| astar.iter().position(|&x| x == ra[a]).unwrap()).collect();
            let ib: Vec<usize> = (0..n1).map(|b| bstar.iter().position(|&y| y == rb[b]).unwrap()).collect();
            let p1: Vec<Option<F>> = (0..n1).map(|a| if ra[a] != a { Some(sub(&lows[ra[a]], &lows[a])) } else { None }).collect();
            let p2: Vec<Option<F>> = (0..n1).map(|b| if rb[b] != b { Some(sub(&ups[b], &ups[rb[b]])) } else { None }).collect();
            let mut vf: Vec<(usize, [Option<F>; 3])> = vec![];
            for i in 0..nval { if cuts.contains(&i) { continue; } vf.push((i, [Some(fs[i]), None, None])); }
            let mut forms: Vec<F> = vec![];
            let mut add = |g: &F, forms: &mut Vec<F>| { if !forms.contains(g) { forms.push(*g); } };
            for g in p1.iter().flatten() { add(g, &mut forms); } for g in p2.iter().flatten() { add(g, &mut forms); }
            for r in &cores { for g in r { add(g, &mut forms); } } for (_, fr) in &vf { for g in fr.iter().flatten() { add(g, &mut forms); } }
            let mut okv = true;
            for g in &forms { if try_prove(rows, g, nv, &mut gx.lc, true, &mut piv).is_none() { okv = false; break; } }
            if okv {
                gx.c.lemma_forms_leaf += forms.len() as u64; gx.c.rd_leaves += 1;
                for g in forms { let r = min_prefix(gx, rows, &g).max(gx.n0); let id = if r == 0 { 0 } else { ids[r - 1] }; if gx.placed.insert((g, id)) { gx.place.entry(id).or_default().push(g); } }
                gx.piv += piv;
                return Ok(Plan { empty: false, k2: false, facets: vf, dom: Some(DomPlan { astar: astar.clone(), bstar: bstar.clone(), ia, ib, p1, p2, cores }) });
            }
        }
        gx.lc = lc_save; piv = piv_save;
        gx.c.rd_fallback += 1;
    }
    let mut plan = Plan { empty: false, k2: false, facets: vec![], dom: None };
    let mut where_ab: Vec<Option<(usize, usize)>> = vec![None; fs.len()];
    for a in 0..n1 { for b in 0..n1 { if let Some(i) = fi[a][b] { where_ab[i] = Some((a, b)); } } }
    for i in 0..fs.len() { if cuts.contains(&i) { continue; }
        if i < nval { plan.facets.push((i, [Some(fs[i]), None, None])); continue; }
        let (a, b) = where_ab[i].unwrap();
        let (x, y) = (ra[a], rb[b]);
        if !(astar.contains(&x) && bstar.contains(&y) && (x == a || dl[a][x]) && (y == b || du[b][y])) { return Err("dominance bookkeeping broken".into()); }
        let p1 = if x != a { Some(sub(&lows[x], &lows[a])) } else { None };
        let p2 = if y != b { Some(sub(&ups[b], &ups[y])) } else { None };
        let p3 = sub(&ups[y], &lows[x]);
        // exact identity of the decomposition
        let mut s = p3; if let Some(p) = &p1 { for t in 0..=NVMAX { s[t] += p[t]; } } if let Some(p) = &p2 { for t in 0..=NVMAX { s[t] += p[t]; } }
        if s != fs[i] { return Err("facet decomposition identity fails".into()); }
        plan.facets.push((i, [p1, p2, Some(p3)]));
    }
    // placement of every distinct form
    let mut forms: Vec<F> = vec![];
    for (_, fr) in &plan.facets { for f in fr.iter().flatten() { if !forms.contains(f) { forms.push(*f); } } }
    gx.c.lemma_forms_leaf += forms.len() as u64;
    for g in forms {
        // the form must be provable on the leaf cell
        if try_prove(rows, &g, nv, &mut gx.lc, true, &mut piv).is_none() { gx.c.dom_fail += 1; return Err("lemma form not provable on the leaf cell".into()); }
        let r = min_prefix(gx, rows, &g).max(gx.n0);
        let id = if r == 0 { 0 } else { ids[r - 1] };
        if gx.placed.insert((g, id)) { gx.place.entry(id).or_default().push(g); }
    }
    gx.piv += piv;
    Ok(plan)
}

fn walk(gx: &mut Gx, bufi: usize, rd: &mut Rd, rows: &mut Vec<F>, ids: &mut Vec<u64>, toks: &mut Vec<i128>) -> Result<(), String> {
    let nv = gx.st.nv; let emit = gx.mode == 2;
    let tag = rd.u8()?;
    match tag {
        4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); } if emit { toks.push(4); toks.push(id as i128); ITEMHOLES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); IHCELLS.lock().unwrap().push((format!("i{:016x}", id), rows.clone())); HOLESEQ.lock().unwrap().push((0, id)); } Ok(()) }
        // K2: an UNRES record (tag 6, kind byte) is a cell the engine left open: it becomes an external hole whose hypothesis nobody discharges (listed in the ledger as UNRES)
        6 => { let _k = rd.u8()?; if emit { let q = UNRESSEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed); toks.push(4); toks.push(0); ITEMHOLES.fetch_add(1, std::sync::atomic::Ordering::Relaxed); IHCELLS.lock().unwrap().push((format!("u{:08}", q), rows.clone())); HOLESEQ.lock().unwrap().push((2, q)); } Ok(()) }
        1 => {
            gx.nodes_in_chunk += 1;
            if emit { gx.c.nodes += 1; }
            let (fs, wt, parts) = read_wit(gx.st, rd)?;
            let pa_o: Option<Parts0> = parts; // K2: kind 2 (cluster witness) has no kind-0 parts: its leaf is the flag-0 leaf (leafQ), exactly as GEN_M23/wconv
            for f in &fs { track(f); }
            if emit && DOMON.load(std::sync::atomic::Ordering::Relaxed) && wt[0] == 0 {
                let sc = gx.st.sc; let wi = wt[3] as usize; let j = gx.st.wins[wi].0 as i128; let mut need: i128 = 0;
                for &u in &wt[4..] { let v = 4 * (sc * (u + 1) + sc + 1 + sc * j); if v > need { need = v; } }
                WITNEED.fetch_max(need.min(u64::MAX as i128) as u64, std::sync::atomic::Ordering::Relaxed);
            }
            if emit { toks.push(1); if DICTON.load(std::sync::atomic::Ordering::Relaxed) && (!DICTK2.load(std::sync::atomic::Ordering::Relaxed) || wt[0] != 0) { let j = dict_index(&wt); toks.push(j as i128 + if DICTK2.load(std::sync::atomic::Ordering::Relaxed) { 1 } else { 0 }); } else { toks.extend(wt.iter()); } }
            let base = rows.len(); let mut cuts: Vec<usize> = Vec::new(); let mut lastrow: Option<F> = None;
            loop {
                let tag2 = rd.u8()?;
                match tag2 {
                    2 | 8 | 11 => {
                        let idx = rd.u8()? as usize; if idx >= fs.len() { return Err("facet index out of range".into()); }
                        let (e, tk): (i128, i128) = if tag2 == 2 { (0, 2) } else { (if tag2 == 8 { 1 } else { rd_uleb(rd)? as i128 }, 11) };
                        let h: F = if tag2 == 2 { fs[idx] } else { let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        if emit { toks.push(tk); toks.push(idx as i128); if tk == 11 { toks.push(e); } gx.c.cuts += 1; }
                        track(&h); let (child, cont) = split(&h);
                        rows.push(child); gx.stats.gen += 1; let cid = new_id(gx); ids.push(cid);
                        if emit { push_tl(toks, rows); }
                        if gx.nodes_in_chunk >= gx.maxnodes {
                            if emit {
                                let id = gx.next_id; gx.next_id += 1; gx.jobs.push_back(Job { id, buf: bufi, off: rd.p, rows: rows.clone(), piece: 0 });
                                toks.push(4); toks.push((1i128 << 70) + id as i128); gx.c.holes += 1; HOLESEQ.lock().unwrap().push((1, id));
                            }
                            skip_walk(gx.st, rd)?;
                        } else {
                            let klen = gx.kst.len();
                            if emit { emit_lemmas(gx, cid, rows, toks)?; }
                            walk(gx, bufi, rd, rows, ids, toks)?;
                            gx.kst.truncate(klen);
                        }
                        rows.pop(); ids.pop(); rows.push(cont); gx.stats.gen += 1; let nid = new_id(gx); ids.push(nid); cuts.push(idx); lastrow = Some(cont);
                        if emit { push_tl(toks, rows); emit_lemmas(gx, nid, rows, toks)?; } }
                    5 => {
                        let idx = rd.u8()? as usize; if idx >= fs.len() { return Err("facet index out of range".into()); }
                        if emit {
                            gx.c.dead += 1;
                            let c = prove_cert(rows, &fs[idx], nv, &mut gx.stats, true)?;
                            toks.push(5); toks.push(idx as i128); push_cert_v(toks, &c, rows, &fs[idx], nv, &mut gx.rt)?;
                        }
                        rows.push(fs[idx]); gx.stats.gen += 1; let nid = new_id(gx); ids.push(nid); cuts.push(idx); lastrow = Some(fs[idx]);
                        if emit { push_tl(toks, rows); emit_lemmas(gx, nid, rows, toks)?; } }
                    3 => {
                        let flag = rd.u8()?;
                        if flag == 1 {
                            // degenerate close: -last >= 0 on the rows before the last cut (existing flag 1 of the walker)
                            let lr = lastrow.ok_or("CLOSE 1 without a peeled facet")?;
                            if emit { gx.c.close1 += 1; rows.pop(); gx.stats.gen += 1;
                                let c = prove_cert(rows, &neg(&lr), nv, &mut gx.stats, true)?; toks.push(3); toks.push(1); let ng = neg(&lr); push_cert_v(toks, &c, rows, &ng, nv, &mut gx.rt)?;
                                rows.push(lr); gx.stats.gen += 1; }
                            rows.truncate(base); ids.truncate(base); gx.stats.gen += 1;
                            return Ok(());
                        }
                        if flag == 2 {
                            if emit { toks.push(3); toks.push(2); gx.c.close2 += 1; }
                            walk(gx, bufi, rd, rows, ids, toks)?;
                            rows.truncate(base); ids.truncate(base); gx.stats.gen += 1;
                            return Ok(());
                        }
                        if flag != 0 { return Err("bad close flag".into()); }
                        if gx.mode == 1 {
                            let plan = match &pa_o { Some(pa) => analyze_leaf(gx, rows, ids, &fs, &cuts, pa)?, None => Plan { empty: false, k2: true, facets: vec![], dom: None } };
                            gx.plans.push(plan);
                        } else {
                            gx.c.leaves += 1;
                            let (pempty, pk2, pfac, pdom) = { let p = &gx.plans[gx.leafctr]; (p.empty, p.k2, p.facets.clone(), p.dom.as_ref().map(|d| (d.astar.clone(), d.bstar.clone(), d.ia.clone(), d.ib.clone(), d.p1.clone(), d.p2.clone(), d.cores.clone()))) }; gx.leafctr += 1;
                            if pk2 {
                                // flag-0 leaf: one certificate token per facet that was not cut (leafQ / fkQ), against the current rows
                                gx.c.k2_leaves += 1;
                                toks.push(3); toks.push(0);
                                for i in 0..fs.len() { if cuts.contains(&i) { continue; }
                                    let c = prove_cert(rows, &fs[i], nv, &mut gx.stats, true)?;
                                    push_cert_v(toks, &c, rows, &fs[i], nv, &mut gx.rt)?; gx.c.k2_facets += 1; }
                            } else {
                            let pa = pa_o.as_ref().unwrap();
                            gx.c.leaves_by_k[(pa.lows.len() - 1).min(7)] += 1;
                            if pempty {
                                gx.c.empty_leaves += 1;
                                let (dd, mu) = prove_empty2(rows, nv).ok_or("empty leaf: no emptiness certificate")?;
                                let c = Cert { c: 2, d: dd, mu: sparse_of(&mu) };
                                toks.push(3); toks.push(5); push_cert_v(toks, &c, rows, &zero(), nv, &mut gx.rt)?;
                            } else {
                                let klen = gx.kst.len(); let mut digits: Vec<u32> = vec![];
                                if let Some((astar, bstar, ia, ib, p1, p2, cores)) = &pdom {
                                    let slot = |gx: &Gx, g: &Option<F>| -> Result<u32, String> { match g { None => Ok(0), Some(g) => { let pos = gx.kst.iter().rposition(|x| x == g).ok_or("lemma form not in K at the leaf")?; let s = (klen - pos) as u32; if s > 65535 { return Err("slot too large".into()); } Ok(s) } } };
                                    let m = pa.lows.len();
                                    if m > 65535 { return Err("too many lows".into()); }
                                    digits.push(astar.len() as u32); digits.push(bstar.len() as u32);
                                    for &x in astar { digits.push(x as u32); } for &y in bstar { digits.push(y as u32); }
                                    for a in 0..m { digits.push(ia[a] as u32); digits.push(slot(gx, &p1[a])?); }
                                    for b in 0..m { digits.push(ib[b] as u32); digits.push(slot(gx, &p2[b])?); }
                                    for r in cores { for g in r { digits.push(slot(gx, &Some(*g))?); } }
                                    for (i, fr) in &pfac {
                                        let mut sum = [0i128; NVMAX + 1]; let mut sl = [0u32; 3];
                                        for (q, f) in fr.iter().enumerate() { sl[q] = slot(gx, f)?; if let Some(g) = f { for t in 0..=NVMAX { sum[t] += g[t]; } gx.c.slot_uses += 1; } }
                                        if sum != fs[*i] { return Err("round trip: val facet is not the sum of its K rows".into()); }
                                        for q in 0..3 { digits.push(sl[q]); } gx.c.facets += 1;
                                    }
                                    gx.c.kalive_sum += klen as u64;
                                    let mut ps = PSLOTS.lock().unwrap(); ps.push(digits);
                                    toks.push(3); toks.push(6); toks.push((1i128 << 102) + (ps.len() - 1) as i128);
                                } else {
                                for (i, fr) in &pfac {
                                    let mut sum = [0i128; NVMAX + 1]; let mut sl = [0u32; 3];
                                    for (q, f) in fr.iter().enumerate() {
                                        if let Some(g) = f {
                                            let pos = gx.kst.iter().rposition(|x| x == g).ok_or("lemma form not in K at the leaf")?;
                                            sl[q] = (klen - pos) as u32; for t in 0..=NVMAX { sum[t] += gx.kst[pos][t]; } gx.c.slot_uses += 1;
                                        }
                                    }
                                    if sum != fs[*i] { return Err("round trip: facet is not the sum of its K rows".into()); }
                                    for q in 0..3 { if sl[q] > 65535 { return Err("slot too large".into()); } digits.push(sl[q]); }
                                    gx.c.facets += 1;
                                }
                                gx.c.kalive_sum += klen as u64;
                                let mut ps = PSLOTS.lock().unwrap(); ps.push(digits);
                                toks.push(3); toks.push(4); toks.push((1i128 << 102) + (ps.len() - 1) as i128);
                                }
                            }
                            }
                        }
                        rows.truncate(base); ids.truncate(base); gx.stats.gen += 1;
                        return Ok(()); }
                    _ => return Err("unexpected tag inside node".into()),
                }
            }
        }
        _ => Err(format!("unexpected tag {}", tag)),
    }
}

// ---- K2 scan: subtree sizes without LP (cheap), to pick a small closed subtree with item holes and kind-2 witnesses ----
struct ScanCand { off: usize, rows: Vec<F>, nodes: u64, ih: u64, k2: u64, unres: u64 }
fn scan_walk(st: &St, rd: &mut Rd, rows: &mut Vec<F>, cands: &mut Vec<ScanCand>, minn: u64, maxn: u64) -> Result<(u64, u64, u64, u64), String> {
    let tag = rd.u8()?;
    match tag {
        4 => { for _ in 0..8 { rd.u8()?; } Ok((0, 1, 0, 0)) }
        6 => { rd.u8()?; Ok((0, 0, 0, 1)) }
        1 => {
            let (fs, wt, _p) = read_wit(st, rd)?;
            let mut acc = (1u64, 0u64, if wt[0] == 2 { 1u64 } else { 0 }, 0u64);
            let base = rows.len();
            loop {
                let t2 = rd.u8()?;
                match t2 {
                    2 | 8 | 11 => {
                        let idx = rd.u8()? as usize; let e: i128 = if t2 == 2 { 0 } else if t2 == 8 { 1 } else { rd_uleb(rd)? as i128 };
                        let h: F = if t2 == 2 { fs[idx] } else { let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        let (child, cont) = split(&h);
                        rows.push(child);
                        let off = rd.p; let rcopy = rows.clone();
                        let r = scan_walk(st, rd, rows, cands, minn, maxn)?;
                        if r.0 >= minn && r.0 <= maxn { cands.push(ScanCand { off, rows: rcopy, nodes: r.0, ih: r.1, k2: r.2, unres: r.3 }); }
                        acc.0 += r.0; acc.1 += r.1; acc.2 += r.2; acc.3 += r.3;
                        rows.pop(); rows.push(cont); }
                    5 => { let idx = rd.u8()? as usize; rows.push(fs[idx]); }
                    3 => { let f = rd.u8()?; if f == 2 { let r = scan_walk(st, rd, rows, cands, minn, maxn)?; acc.0 += r.0; acc.1 += r.1; acc.2 += r.2; acc.3 += r.3; } rows.truncate(base); return Ok(acc); }
                    _ => return Err("scan: bad tag".into()),
                }
            }
        }
        _ => Err(format!("scan: unexpected tag {}", tag)),
    }
}

fn bitsof(x: u128) -> u32 { 128 - x.leading_zeros() }
fn fnv64(xs: &[i128]) -> u64 { let mut h: u64 = 0xcbf29ce484222325; for x in xs { for b in x.to_le_bytes() { h ^= b as u64; h = h.wrapping_mul(0x100000001b3); } } h }

fn write_chunk(out: &str, name: &str, id: u64, rows: &Vec<F>, nv: usize, toks: &Vec<i128>, nodes: u64) -> (u32, usize) {
    use num_bigint::BigUint;
    let pc = PCERTS.lock().unwrap(); let pl = PLEMS.lock().unwrap(); let ps = PSLOTS.lock().unwrap(); let ptl = PTL.lock().unwrap();
    for r in rows { track(r); }
    let maxc = MAXC.load(std::sync::atomic::Ordering::Relaxed); let maxm = MAXM.load(std::sync::atomic::Ordering::Relaxed);
    let be = (bitsof(maxc as u128) + 2).max(bitsof(WITNEED.load(std::sync::atomic::Ordering::Relaxed) as u128)); let mb = bitsof(maxm as u128).max(1);
    let maxj = pc.iter().flat_map(|c| c.mu.iter().map(|p| p.0)).max().unwrap_or(0).max(rows.len());
    let ib = bitsof(maxj as u128).max(1);
    let mut w = (mb + be + 16).max(be + 18).max(16); w = (w + 7) / 8 * 8;
    let l = nv + 1;
    { let mut pm = PARMAX.lock().unwrap(); let need = [w as u64, l as u64, be as u64, mb as u64, ib as u64]; for i in 0..5 { if need[i] > pm[i] { pm[i] = need[i]; } } }
    if NEEDONLY.load(std::sync::atomic::Ordering::Relaxed) { return (w, 0); }
    let (be, mb, ib) = if let Some(pf) = *PARFIX.lock().unwrap() {
        if (w as u64) > pf[0] || (l as u64) != pf[1] || (be as u64) > pf[2] || (mb as u64) > pf[3] || (ib as u64) > pf[4] { eprintln!("LANE OVERFLOW chunk {}: need w {} l {} be {} mb {} ib {} > fixed {:?}", name, w, l, be, mb, ib, pf); println!("ERROR lane overflow {}", name); std::process::exit(3); }
        w = pf[0] as u32; (pf[2] as u32, pf[3] as u32, pf[4] as u32)
    } else { (be, mb, ib) };
    if PLANMODE.load(std::sync::atomic::Ordering::Relaxed) != 1 { let mut g = PARSEEN.lock().unwrap(); *g.get_or_insert_with(Default::default).entry([w as u64, l as u64, be as u64, mb as u64, ib as u64]).or_insert(0) += 1; }
    // K2 guard (silent-under-reporting fix): every multiplier and denominator must fit the MB bits of the fixed Par (MAXM is clamped at 2^64 and the packing wraps silently)
    for c in pc.iter() { let mx = c.mu.iter().map(|p| p.1.unsigned_abs()).max().unwrap_or(0).max(c.d.unsigned_abs()); if bitsof(mx) > mb { eprintln!("CERT OVERFLOW chunk {}: |value| has {} bits > MB {}", name, bitsof(mx), mb); println!("ERROR cert overflow {}", name); std::process::exit(4); } }
    let pb = ib + mb;
    let mut s = String::new();
    s.push_str(&format!("id {}\nnodes {}\npar {} {} {} {} {}\nrows {}\n", id, nodes, w, l, be, mb, ib, rows.len()));
    for r in rows { for t in 0..=nv { s.push_str(&format!("{}{}", r[t], if t == nv { "\n" } else { " " })); } }
    let mut t0 = BigUint::from(0u32);
    for r in rows { let mut rn = BigUint::from(0u32); for l2 in 0..l { let v = (r[l2] + (1i128 << be)) as u128; rn += BigUint::from(v) << (w as usize * l2); } rn += BigUint::from(1u32) << (w as usize * l); t0 = (t0 << (w as usize * (l + 1))) + rn; }
    s.push_str(&format!("T0 0x{:x}\n", t0));
    let nonce_bits = (w - 7).min(32);
    let fnat = |c: &PCert| -> BigUint {
        let h = fnv64(&[c.d, c.mu.len() as i128]) ^ fnv64(&c.mu.iter().flat_map(|p| [p.0 as i128, p.1]).collect::<Vec<_>>()) ^ fnv64(&c.nvec);
        let nonce = (h >> (64 - nonce_bits)) as u64;
        let mut nn = BigUint::from(0u32);
        for l2 in 0..l { let v = if l2 == 0 { nonce as i128 } else { c.nvec[l2] }; nn += BigUint::from(v as u128) << (w as usize * l2); }
        let mut pairs = BigUint::from(0u32);
        for (k, &(j, m)) in c.mu.iter().enumerate() { let pr = BigUint::from(j as u128) + (BigUint::from(m as u128) << ib as usize); pairs += pr << (pb as usize * k); }
        assert!(c.mu.len() < 256);
        let mut f = pairs; f = (f << (w as usize * l)) + nn; f = (f << 8usize) + BigUint::from(c.mu.len()); f = (f << mb as usize) + BigUint::from(c.d as u128); f = (f << 2usize) + BigUint::from(c.c as u32);
        f
    };
    // scaling room: d and every multiplier must stay below 2^MB (the reader's fields), and every slack lane nvec[l], l >= 1, below 2^(W-6) (hiN of the reader)
    let kcap_of = |c: &PCert, mx: i128| -> i128 {
        let hr = if mx == 0 { 1i128 << 40 } else { ((1i128 << mb) - 1) / mx };
        let nmax: i128 = c.nvec.iter().skip(1).map(|x| x.abs()).max().unwrap_or(0);
        let hn = if nmax == 0 { 1i128 << 40 } else { ((1i128 << (w - 6).min(120)) - 1) / nmax };
        hr.min(hn).max(1).min(1 << 20)
    };
    let mut tk: Vec<String> = Vec::new();
    let pmode = PLANMODE.load(std::sync::atomic::Ordering::Relaxed);
    for &t in toks {
        if pmode == 1 {
            // salt plan, pass 1: record every flag-0 certificate occurrence (in packing order); no other side effect (no nonce drawn, nothing inserted)
            if t >= (1i128 << 100) && t < (1i128 << 101) {
                let c = &pc[(t - (1i128 << 100)) as usize];
                let mx: i128 = c.mu.iter().map(|p| p.1.abs()).max().unwrap_or(0).max(c.d.abs());
                let kcap: i128 = kcap_of(c, mx);
                let ok = RENONCE.load(std::sync::atomic::Ordering::Relaxed) && mb >= 54 && mb <= 100 && c.d > 0 && mx > 0 && fnat(c).bits() >= 72;
                SALTREC.lock().unwrap().push(SaltRec { c: c.c, d: c.d, len: c.mu.len(), kcap, mb, ok });
            }
            continue;
        }
        if t >= (1i128 << 103) {
            let snap = &ptl[(t - (1i128 << 103)) as usize];
            let mut tt = BigUint::from(0u32);
            for r in snap.iter() { let mut rn = BigUint::from(0u32); for l2 in 0..l { let v = (r[l2] + (1i128 << be)) as u128; rn += BigUint::from(v) << (w as usize * l2); } rn += BigUint::from(1u32) << (w as usize * l); tt = (tt << (w as usize * (l + 1))) + rn; }
            tk.push(format!("0x{:x}", tt));
        } else if t >= (1i128 << 102) {
            let d = &ps[(t - (1i128 << 102)) as usize];
            let mut v = BigUint::from(0u32);
            for (j, &x) in d.iter().enumerate() { v += BigUint::from(x) << (16 * j); }
            let nonce = if RENONCE.load(std::sync::atomic::Ordering::Relaxed) { next_nonce() } else { (fnv64(&d.iter().map(|&x| x as i128).collect::<Vec<_>>()) >> 32) as u64 & 0xffff_ffff };
            v = (v << 32usize) + BigUint::from(nonce);
            { let mut g = SALTSEEN.lock().unwrap(); g.get_or_insert_with(HashSet::new).insert(v.iter_u64_digits().next().unwrap_or(0)); }
            tk.push(format!("0x{:x}", v));
        } else if t >= (1i128 << 101) {
            let lem = &pl[(t - (1i128 << 101)) as usize];
            let c = &pc[lem.cert];
            let mut g = BigUint::from(0u32);
            for l2 in 0..l { let v = (lem.g[l2] + (1i128 << be)) as u128; g += BigUint::from(v) << (w as usize * l2); }
            let f = fnat(c);
            let nonce = if RENONCE.load(std::sync::atomic::Ordering::Relaxed) { next_nonce() } else { (fnv64(&[c.d, lem.g[0], lem.g[1]]) >> 32) as u64 & 0xffff_ffff };
            let h = (((f << (w as usize * l)) + g) << 32usize) + BigUint::from(nonce);
            { let mut gg = SALTSEEN.lock().unwrap(); gg.get_or_insert_with(HashSet::new).insert(h.iter_u64_digits().next().unwrap_or(0)); }
            tk.push(format!("0x{:x}", h));
        } else if t >= (1i128 << 100) {
            let c = &pc[(t - (1i128 << 100)) as usize];
            // K2 (rule S for facet certificates, flag-0 leaves): the low 64 bits of an F token are (c, d, number of pairs) when MB >= 54, so equal-looking
            // certificates share a low word. Scale the certificate by the smallest k >= 1 giving an unused low word (the Lean fkQ check is linear: d, mu and the slack all scale).
            let mx: i128 = c.mu.iter().map(|p| p.1.abs()).max().unwrap_or(0).max(c.d.abs());
            let mut chosen: Option<BigUint> = None;
            let kcap: i128 = kcap_of(c, mx);
            let t_srch = std::time::Instant::now();
            if pmode == 2 {
                // salt plan, pass 2: use the variant assigned by plan_assign (ascending-kcap first fit); it is still checked against SALTSEEN and
                // inserted, so a clash with a lemma or slot token (drawn here, in write order) falls through to the scan below
                let idx = PLANPOS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let pl = SALTPLAN.lock().unwrap()[idx];
                if let Some((pad, k)) = pl {
                    let mut mu2: Vec<(usize, i128)> = c.mu.iter().map(|&(j, m)| (j, m * k)).collect(); for _ in 0..pad { mu2.push((0, 0)); }
                    let cs = PCert { c: c.c, d: c.d * k, mu: mu2, nvec: c.nvec.iter().map(|&x| x * k).collect() };
                    let f = fnat(&cs); let lo = f.iter_u64_digits().next().unwrap_or(0);
                    let mut g = SALTSEEN.lock().unwrap(); let seen = g.get_or_insert_with(HashSet::new);
                    if !seen.contains(&lo) { seen.insert(lo); drop(g); SALTNS.fetch_add(t_srch.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed); tk.push(format!("0x{:x}", f)); continue; }
                    SALTPLANCLASH.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                }
            }
            if std::env::var("SALTDIAG").map(|v| v == "all").unwrap_or(false) { eprintln!("SALTTOK c {} d {} len {} kcap {} mb {}", c.c, c.d, c.mu.len(), kcap, mb); }
            // D3 fix (2027-01-01): fast path.  For MB >= 54 (and MB <= 100) the low 64 bits of the F token are exactly
            // c | (d << 2) | (len << (2 + MB)) (mod 2^64): the layout is c (2 bits), d (MB bits), pair count (8 bits), then the lane-0 nonce etc. above bit 64.
            // So the low word of a variant (pad, k) is computed in u128 without building the big number, and a per-(c, d, len, pad) cursor records the
            // smallest k whose variants below it are all known occupied (SALTSEEN only grows, so that stays true).  The visit order (pad outer, k inner)
            // and the chosen variant are identical to the plain scan below; only the occupied prefix is skipped.
            let fast_ok = !SALTOLD.load(std::sync::atomic::Ordering::Relaxed) && RENONCE.load(std::sync::atomic::Ordering::Relaxed) && mb >= 54 && mb <= 100 && c.d > 0 && mx > 0
                && fnat(c).bits() >= 72;
            if fast_ok {
                let lo_of = |k: i128, pad: usize| -> u64 { (((c.c as u128) | (((c.d * k) as u128) << 2) | (((c.mu.len() + pad) as u128) << (2 + mb as usize))) & 0xffff_ffff_ffff_ffffu128) as u64 };
                let mut g = SALTSEEN.lock().unwrap(); let seen = g.get_or_insert_with(HashSet::new);
                let mut cur = SALTCUR.lock().unwrap(); let cur = cur.get_or_insert_with(HashMap::new);
                let mut found: Option<(usize, i128)> = None;
                'fs: for pad in 0..=(255usize.saturating_sub(c.mu.len())).min(24) {
                    let key = (c.c, c.d, c.mu.len(), pad);
                    let start = *cur.get(&key).unwrap_or(&1);
                    let mut k = start;
                    while k <= kcap {
                        SALTVAR.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let lo = lo_of(k, pad);
                        if !seen.contains(&lo) { found = Some((pad, k)); seen.insert(lo); cur.insert(key, k + 1); break 'fs; }
                        cur.insert(key, k + 1);
                        k += 1;
                    }
                }
                if let Some((pad, k)) = found {
                    let mut mu2: Vec<(usize, i128)> = c.mu.iter().map(|&(j, m)| (j, m * k)).collect(); for _ in 0..pad { mu2.push((0, 0)); }
                    let cs = PCert { c: c.c, d: c.d * k, mu: mu2, nvec: c.nvec.iter().map(|&x| x * k).collect() };
                    let f = fnat(&cs);
                    assert!(f.iter_u64_digits().next().unwrap_or(0) == lo_of(k, pad), "salt fast path: low word mismatch");
                    chosen = Some(f);
                }
                SALTNS.fetch_add(t_srch.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
                if chosen.is_none() { SALTMISS.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if std::env::var("SALTDIAG").is_ok() { eprintln!("SALTMISS c {} d {} len {} mx {} kcap {} mb {}", c.c, c.d, c.mu.len(), mx, kcap, mb); } chosen = Some(fnat(c)); }
                tk.push(format!("0x{:x}", chosen.unwrap()));
                continue;
            }
            'srch: for pad in 0..=(255usize.saturating_sub(c.mu.len())).min(24) {
                for k in 1..=kcap {
                    let mut mu2: Vec<(usize, i128)> = c.mu.iter().map(|&(j, m)| (j, m * k)).collect(); for _ in 0..pad { mu2.push((0, 0)); }
                    let cs = PCert { c: c.c, d: c.d * k, mu: mu2, nvec: c.nvec.iter().map(|&x| x * k).collect() };
                    let f = fnat(&cs); let lo = f.iter_u64_digits().next().unwrap_or(0);
                    let mut g = SALTSEEN.lock().unwrap(); let seen = g.get_or_insert_with(HashSet::new);
                    if !RENONCE.load(std::sync::atomic::Ordering::Relaxed) || f.bits() < 65 { chosen = Some(f); break 'srch; }
                    if !seen.contains(&lo) { seen.insert(lo); chosen = Some(f); break 'srch; }
                }
            }
            SALTNS.fetch_add(t_srch.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
            if chosen.is_none() { SALTMISS.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if std::env::var("SALTDIAG").is_ok() { eprintln!("SALTMISS c {} d {} len {} mx {} kcap {} mb {}", c.c, c.d, c.mu.len(), mx, kcap, mb); } chosen = Some(fnat(c)); }
            tk.push(format!("0x{:x}", chosen.unwrap()));
        } else { tk.push(t.to_string()); }
    }
    // TEST HOOK (negative control only): SALTDUP=1 in the environment overwrites the second big token of the first chunk that has two by a
    // copy of its first big token, so the audit must report shared >= 1 and the job gate (grep 'shared 0') must stop.
    if pmode != 1 && std::env::var("SALTDUP").is_ok() && !SALTDUPDONE.load(std::sync::atomic::Ordering::Relaxed) {
        let idx: Vec<usize> = tk.iter().enumerate().filter(|(_, t)| t.len() > 18).map(|(i, _)| i).collect();
        if idx.len() >= 2 { let a = tk[idx[0]].clone(); tk[idx[1]] = a; SALTDUPDONE.store(true, std::sync::atomic::Ordering::Relaxed); eprintln!("SALTDUP: duplicated a big token in chunk {}", name); }
    }
    if pmode == 1 { return (w, 0); }
    if AUDIT.load(std::sync::atomic::Ordering::Relaxed) {
        let mut g = LOWSEEN.lock().unwrap(); let e = g.get_or_insert_with(|| (HashSet::new(), 0, 0));
        for t in &tk { if t.len() > 18 { let hex = &t[2..]; let lowhex = if hex.len() > 16 { &hex[hex.len() - 16..] } else { hex }; let v = u64::from_str_radix(lowhex, 16).unwrap(); e.1 += 1; e.0.insert(v); } }
    }
    if NOWRITE.load(std::sync::atomic::Ordering::Relaxed) { return (w, tk.len()); }
    s.push_str(&format!("toks {}\n", tk.len()));
    s.push_str(&tk.join(" ")); s.push('\n');
    { let hs: Vec<String> = toks.iter().filter(|&&t| t >= (1i128 << 70) && t < (1i128 << 71)).map(|&t| format!("{}", t - (1i128 << 70))).collect();
      s.push_str(&format!("holes {} {}\niholes {}\n", hs.len(), hs.join(" "), ITEMHOLES.load(std::sync::atomic::Ordering::Relaxed)));
      let hq: Vec<String> = HOLESEQ.lock().unwrap().iter().map(|&(k, id)| if k == 0 { format!("i{:016x}", id) } else if k == 2 { format!("u{:08}", id) } else { format!("c{}", id) }).collect();
      if HOLESEQ.lock().unwrap().iter().any(|h| h.0 != 1) { s.push_str(&format!("holeseq {} {}\n", hq.len(), hq.join(" "))); }
      for (id, rws) in IHCELLS.lock().unwrap().iter() {
          let mut tt = BigUint::from(0u32);
          for r in rws.iter() { let mut rn = BigUint::from(0u32); for l2 in 0..l { let v = (r[l2] + (1i128 << be)) as u128; rn += BigUint::from(v) << (w as usize * l2); } rn += BigUint::from(1u32) << (w as usize * l); tt = (tt << (w as usize * (l + 1))) + rn; }
          s.push_str(&format!("icell {} 0x{:x}\n", id, tt)); }
      if STUBMODE.load(std::sync::atomic::Ordering::Relaxed) { s.push_str("stub 1\n"); } }
    std::fs::write(format!("{}/{}.qchunk", out, name), s).unwrap();
    (w, tk.len())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = args[1].clone(); let out = args[2].clone();
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    let maxnodes: usize = get("maxnodes").map(|x| x.parse().unwrap()).unwrap_or(300);
    let maxtotal: u64 = get("maxtotal").map(|x| x.parse().unwrap()).unwrap_or(u64::MAX);
    if get("tlit").is_some() { TLIT.store(true, std::sync::atomic::Ordering::Relaxed); }
    let hdr = parse_hdr(&format!("{}/hdr.txt", dir)).unwrap();
    let sel = get("pieces").unwrap_or("seed".to_string());
    if let Some(v) = get("renonce") { RENONCE.store(true, std::sync::atomic::Ordering::Relaxed); NONCE.store(v.parse::<u64>().unwrap().max(1), std::sync::atomic::Ordering::Relaxed); }
    if get("fused").is_some() && get("saltplan").map(|v| v != "0").unwrap_or(true) && get("saltold").is_none() { SALTPLANON.store(true, std::sync::atomic::Ordering::Relaxed); }
    if let Some(v) = get("mbx") { *MBX.lock().unwrap() = Some(v); }
    if get("saltold").is_some() { SALTOLD.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("rd").is_some() { DOMON.store(true, std::sync::atomic::Ordering::Relaxed);
        // hdrOKV: 4 * (2^(n+1) + 3 sc + 6 n) < beta and 4 |a8|, 4 |b8| < beta for every window
        let mut v: i128 = 4 * ((1i128 << (hdr.n + 1)) + 3 * hdr.sc + 6 * hdr.n as i128);
        for w in &hdr.wins { v = v.max(4 * w.1.abs()).max(4 * w.2.abs()); }
        WITNEED.fetch_max(v.min(u64::MAX as i128) as u64, std::sync::atomic::Ordering::Relaxed); }
    if get("audit").is_some() { AUDIT.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("fused").is_some() { FUSED.store(true, std::sync::atomic::Ordering::Relaxed); }
    if get("nowrite").is_some() { NOWRITE.store(true, std::sync::atomic::Ordering::Relaxed); }
    if let Some(v) = get("mbmax") { MBLIM.store(v.parse().unwrap(), std::sync::atomic::Ordering::Relaxed); }
    if let Some(pp) = get("par") { let v: Vec<u64> = pp.split(',').map(|x| x.parse().unwrap()).collect(); assert!(v.len() == 5); *PARFIX.lock().unwrap() = Some([v[0], v[1], v[2], v[3], v[4]]); }
    let dictdir = get("dict");
    if dictdir.is_some() {
        if PARFIX.lock().unwrap().is_none() && get("fused").is_none() { eprintln!("dict= requires par=W,L,BE,MB,IB (one Par per dictionary scope); run once with nowrite=1 to get PARMAX"); std::process::exit(2); }
        if get("dictk2").is_some() { DICTK2.store(true, std::sync::atomic::Ordering::Relaxed); }
        DICTON.store(true, std::sync::atomic::Ordering::Relaxed); *DICT.lock().unwrap() = Some(DictSt { map: HashMap::new(), order: vec![], uses: 0, nodes_at: vec![] });
    }
    if let Some(ids) = get("cellof") {
        // K2 ledger check: the start cell (T0 literal under the fixed Par) of items given by id, computed from items/<id>.item without any stream
        use num_bigint::BigUint;
        let pf = PARFIX.lock().unwrap().expect("cellof needs par=");
        let (w, l, be) = (pf[0] as usize, pf[1] as usize, pf[2] as usize);
        for idh in ids.split(',') {
            let pid = u64::from_str_radix(idh, 16).unwrap();
            let rows = rows_from_path(&hdr, &dir, pid, &|_f, _e| true).unwrap();
            let mut t0 = BigUint::from(0u32);
            for r in &rows { let mut rn = BigUint::from(0u32); for l2 in 0..l { let v = (r[l2] + (1i128 << be)) as u128; rn += BigUint::from(v) << (w * l2); } rn += BigUint::from(1u32) << (w * l); t0 = (t0 << (w * (l + 1))) + rn; }
            println!("CELLOF i{:016x} 0x{:x}", pid, t0);
        }
        return;
    }
    if get("statonly").is_some() { stat_main(&hdr, &dir, &get("pieces").unwrap_or("seed".to_string()), &get("scopes").unwrap_or("100,1000,10000".to_string()), get("wdump")); return; }
    let sel = get("pieces").unwrap_or("seed".to_string());
    std::fs::create_dir_all(&out).unwrap();
    let mut gx = Gx { st: &hdr, bufs: vec![], jobs: VecDeque::new(), next_id: 1, maxnodes, mode: 1, nodes_in_chunk: 0, idc: 0, n0: 0, place: HashMap::new(), placed: HashSet::new(),
        plans: vec![], leafctr: 0, kst: vec![], stats: Stats::default(), lc: LpCtx::default(), lc2: LpCtx::default(), piv: 0, rt: (0, 0), c: Cnt::default() };
    let t_start = std::time::Instant::now();
    let mut nstubs = 0u64; let mut nchunks = 0u64; let mut tot_toks = 0u64; let mut errs = 0u64; let mut max_toks = 0usize; let mut emitted = 0u64;
    for p in sel.split(',') {
        let pid = if p == "seed" { 0 } else { u64::from_str_radix(p, 16).unwrap() };
        let path = if pid == 0 { format!("{}/seed.bin", dir) } else { format!("{}/pieces/{:016x}.bin", dir, pid) };
        let b = std::fs::read(&path).unwrap(); gx.bufs.clear(); gx.bufs.push(b);
        let rows0 = if pid == 0 { hdr.root.clone() } else { rows_from_path(&hdr, &dir, pid, &|_f, _e| true).unwrap() };
        if let Some(sp) = get("sub") {
            // sub=MINN,MAXN,MINH,MINK2: convert the first child-subtree with nodes in [MINN,MAXN], at least MINH item holes and MINK2 kind-2 nodes (scan without LP)
            let v: Vec<u64> = sp.split(',').map(|x| x.parse().unwrap()).collect();
            let mut cands: Vec<ScanCand> = vec![]; let mut rows = rows0.clone(); let mut rd = Rd { b: &gx.bufs[0], p: 0 };
            let tot = scan_walk(&hdr, &mut rd, &mut rows, &mut cands, v[0], v[1]).unwrap();
            println!("SCAN piece {:016x}: nodes {} item holes {} kind2 {} unres {}; candidates {}", pid, tot.0, tot.1, tot.2, tot.3, cands.len());
            let pick = cands.iter().filter(|c| c.ih >= v[2] && c.k2 >= v[3] && (v.len() < 5 || c.unres <= v[4])).min_by_key(|c| (std::cmp::Reverse(c.ih.min(8)), c.nodes));
            match pick { Some(c) => { println!("SUB off {} nodes {} item holes {} kind2 {} unres {}", c.off, c.nodes, c.ih, c.k2, c.unres); gx.jobs.push_back(Job { id: 0, buf: 0, off: c.off, rows: c.rows.clone(), piece: pid }); }
                None => { println!("SUB none"); if get("scanonly").is_some() { let mut cs: Vec<&ScanCand> = cands.iter().collect(); cs.sort_by_key(|c| (std::cmp::Reverse(c.ih), c.nodes)); for c in cs.iter().take(15) { println!("  cand off {} nodes {} ih {} k2 {} unres {}", c.off, c.nodes, c.ih, c.k2, c.unres); } } } }
            if get("scanonly").is_some() { let mut cs: Vec<&ScanCand> = cands.iter().filter(|c| c.ih > 0).collect(); cs.sort_by_key(|c| (std::cmp::Reverse(c.ih.min(6)), c.nodes)); for c in cs.iter().take(15) { println!("  cand off {} nodes {} ih {} k2 {} unres {}", c.off, c.nodes, c.ih, c.k2, c.unres); } return; }
        } else {
        gx.jobs.push_back(Job { id: 0, buf: 0, off: 0, rows: rows0, piece: pid }); }
        while let Some(job) = gx.jobs.pop_front() {
            if gx.c.nodes >= maxtotal {
                // K2 reduction: the unexpanded child cells become stub chunks (external hypotheses in mkmod)
                gx.jobs.push_front(job);
                STUBMODE.store(true, std::sync::atomic::Ordering::Relaxed);
                while let Some(j) = gx.jobs.pop_front() {
                    IHCELLS.lock().unwrap().clear(); HOLESEQ.lock().unwrap().clear(); ITEMHOLES.store(0, std::sync::atomic::Ordering::Relaxed);
                    emit_chunk(&out, &format!("s{}_{:016x}_{}", emitted, pid, j.id), j.id, &j.rows, hdr.nv, &vec![], 0); emitted += 1; nstubs += 1; }
                STUBMODE.store(false, std::sync::atomic::Ordering::Relaxed);
                break; }
            let bufcopy = gx.bufs[job.buf].clone();
            PCERTS.lock().unwrap().clear(); PLEMS.lock().unwrap().clear(); PSLOTS.lock().unwrap().clear(); PTL.lock().unwrap().clear();
            MAXC.store(0, std::sync::atomic::Ordering::Relaxed); MAXM.store(0, std::sync::atomic::Ordering::Relaxed);
            // ---- pass 1 ----
            gx.mode = 1; gx.nodes_in_chunk = 0; gx.idc = 0; gx.n0 = job.rows.len(); gx.place.clear(); gx.placed.clear(); gx.plans.clear(); gx.leafctr = 0; gx.kst.clear(); gx.stats.gen += 1;
            { let mut rows = job.rows.clone(); let mut ids: Vec<u64> = vec![0; rows.len()]; let mut rd = Rd { b: &bufcopy, p: job.off }; let mut toks = vec![];
              if let Err(e) = walk(&mut gx, job.buf, &mut rd, &mut rows, &mut ids, &mut toks) { println!("ERROR pass1 piece {:016x} chunk {}: {}", pid, job.id, e); errs += 1; continue; } }
            // ---- pass 2 ----
            gx.mode = 2; gx.nodes_in_chunk = 0; gx.idc = 0; gx.leafctr = 0; gx.kst.clear(); gx.stats.gen += 1; ITEMHOLES.store(0, std::sync::atomic::Ordering::Relaxed); IHCELLS.lock().unwrap().clear(); HOLESEQ.lock().unwrap().clear();
            let nodes0 = gx.c.nodes;
            let mut rows = job.rows.clone(); let mut ids: Vec<u64> = vec![0; rows.len()]; let mut rd = Rd { b: &bufcopy, p: job.off }; let mut toks: Vec<i128> = vec![];
            let r0 = emit_lemmas(&mut gx, 0, &rows, &mut toks);
            let r = r0.and_then(|_| walk(&mut gx, job.buf, &mut rd, &mut rows, &mut ids, &mut toks));
            if let Err(e) = r { println!("ERROR pass2 piece {:016x} chunk {}: {}", pid, job.id, e); errs += 1; continue; }
            if gx.leafctr != gx.plans.len() { println!("ERROR leaf count differs between passes"); errs += 1; continue; }
            nchunks += 1;
            let (_, nt) = emit_chunk(&out, &format!("c{}_{:016x}_{}", emitted, pid, job.id), job.id, &job.rows, hdr.nv, &toks, gx.c.nodes - nodes0);
            emitted += 1; tot_toks += nt as u64; max_toks = max_toks.max(nt);
        }
    }
    if FUSED.load(std::sync::atomic::Ordering::Relaxed) { let t_f = std::time::Instant::now(); let (n, tt, mt) = flush_deferred(); tot_toks += tt; max_toks = max_toks.max(mt); eprintln!("FUSED packed {} chunks in {:.1} s", n, t_f.elapsed().as_secs_f64()); }
    let secs = t_start.elapsed().as_secs_f64(); let c = &gx.c;
    println!("chunks {} maxnodes {} total_tokens {} max_chunk_tokens {} errors {} secs {:.1}", nchunks, maxnodes, tot_toks, max_toks, errs, secs);
    eprintln!("SALT search: {:.2} s, {} variants examined (fast path only)", SALTNS.load(std::sync::atomic::Ordering::Relaxed) as f64 / 1e9, SALTVAR.load(std::sync::atomic::Ordering::Relaxed));
    println!("K2 leaves {} facets {} stubs {} plan-clashes {} salt-misses {} bigcert-fixed {} bigcert-left {}", c.k2_leaves, c.k2_facets, nstubs, SALTPLANCLASH.load(std::sync::atomic::Ordering::Relaxed), SALTMISS.load(std::sync::atomic::Ordering::Relaxed), BIGFIX.load(std::sync::atomic::Ordering::Relaxed), BIGLEFT.load(std::sync::atomic::Ordering::Relaxed));
    println!("close1 {} close2 {} rd_leaves {} rd_fallback {}", c.close1, c.close2, c.rd_leaves, c.rd_fallback); println!("nodes {} leaves {} empty_leaves {} cuts {} dead {} holes {} | lemma tokens {} ({:.2}/leaf, cheap(<=1 mult) {}) | facets {} (slot uses {}) | dom_leaves {} |A*| {:?} |B*| {:?} dom_fail {} | leaves_by_k {:?} | mean K len at leaf {:.1}",
        c.nodes, c.leaves, c.empty_leaves, c.cuts, c.dead, c.holes, c.lem, c.lem as f64 / c.leaves.max(1) as f64, c.lem_cheap, c.facets, c.slot_uses, c.dom_leaves, c.asz, c.bsz, c.dom_fail, c.leaves_by_k, c.kalive_sum as f64 / (c.leaves - c.empty_leaves).max(1) as f64);
    println!("round-trip: certificates decoded and re-verified {} ; outside the lane bounds {} ; pass-1 lp pivots {}", gx.rt.0, gx.rt.1, gx.piv);
    println!("PARMAX {:?}", *PARMAX.lock().unwrap());
    println!("PARSEEN {:?}", PARSEEN.lock().unwrap());
    if let Some(e) = LOWSEEN.lock().unwrap().as_ref() { println!("AUDIT big tokens (>= 2^64) {} distinct low64 words {} (shared {})", e.1, e.0.len(), e.1 as usize - e.0.len()); }
    if let Some(dd) = dictdir {
        let g = DICT.lock().unwrap(); let d = g.as_ref().unwrap();
        std::fs::create_dir_all(&dd).unwrap();
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{}/entries.txt", dd)).unwrap());
        for (j, wt) in d.order.iter().enumerate() { write!(f, "{}", j).unwrap(); for t in wt { write!(f, " {}", t).unwrap(); } writeln!(f).unwrap(); }
        f.flush().unwrap();
        let pf = PARFIX.lock().unwrap().unwrap();
        std::fs::write(format!("{}/par.txt", dd), format!("{} {} {} {} {}\n", pf[0], pf[1], pf[2], pf[3], pf[4])).unwrap();
        println!("DICT entries {} uses {} nodes {} reuse {:.2}", d.order.len(), d.uses, c.nodes, d.uses as f64 / d.order.len().max(1) as f64);
    }
}

// ---- statonly: witness reuse over piece streams, no LP (RH_DICT task 1) ----
struct StatSt { nodes: u64, cum: HashSet<Vec<i128>>, scopes: Vec<u64>, win: Vec<(u64, HashSet<Vec<i128>>)>, lines: Vec<String>, holes: u64, k0: u64, k2: u64, use_hist: HashMap<Vec<i128>, u64> }
fn stat_node(ss: &mut StatSt, wt: Vec<i128>) {
    ss.nodes += 1; if wt[0] == 0 { ss.k0 += 1; } else { ss.k2 += 1; }
    ss.cum.insert(wt.clone());
    if ss.scopes.contains(&ss.nodes) { ss.lines.push(format!("PREFIX nodes {} distinct {} reuse {:.2}", ss.nodes, ss.cum.len(), ss.nodes as f64 / ss.cum.len() as f64)); }
    let n = ss.nodes;
    for (w, set) in ss.win.iter_mut() {
        set.insert(wt.clone());
        if n % *w == 0 { ss.lines.push(format!("WINDOW size {} ending {} distinct {} reuse {:.2}", w, n, set.len(), *w as f64 / set.len() as f64)); set.clear(); }
    }
    if ss.nodes % 100000 == 0 { *ss.use_hist.entry(wt).or_insert(0) += 0; }
}
fn stat_walk(st: &St, rd: &mut Rd, ss: &mut StatSt) -> Result<(), String> {
    let tag = rd.u8()?;
    match tag {
        4 => { for _ in 0..8 { rd.u8()?; } ss.holes += 1; Ok(()) }
        7 => { for _ in 0..8 * st.nv { rd.u8()?; } ss.holes += 1; Ok(()) }
        6 => { rd.u8()?; ss.holes += 1; Ok(()) }
        1 => {
            let (_fs, wt, _p) = read_wit(st, rd)?; stat_node(ss, wt);
            loop {
                let t2 = rd.u8()?;
                match t2 {
                    2 | 8 | 11 | 5 => { rd.u8()?; if t2 == 11 { rd_uleb(rd)?; } if t2 != 5 { stat_walk(st, rd, ss)?; } }
                    3 => { let f = rd.u8()?; if f == 2 { stat_walk(st, rd, ss)?; } return Ok(()); }
                    _ => return Err("stat: bad tag".into()),
                }
            }
        }
        _ => Err("stat: unexpected tag".into()),
    }
}
fn stat_main(hdr: &St, dir: &str, sel: &str, scopes: &str, wdump: Option<String>) {
    let sc: Vec<u64> = scopes.split(',').map(|x| x.parse().unwrap()).collect();
    let mut ss = StatSt { nodes: 0, cum: HashSet::new(), scopes: sc.clone(), win: sc.iter().map(|&w| (w, HashSet::new())).collect(), lines: vec![], holes: 0, k0: 0, k2: 0, use_hist: HashMap::new() };
    for p in sel.split(',') {
        let pid = if p == "seed" { 0 } else { u64::from_str_radix(p, 16).unwrap() };
        let path = if pid == 0 { format!("{}/seed.bin", dir) } else { format!("{}/pieces/{:016x}.bin", dir, pid) };
        let b = std::fs::read(&path).unwrap(); let mut rd = Rd { b: &b, p: 0 };
        let n0 = ss.nodes;
        while rd.p < b.len() { if let Err(e) = stat_walk(hdr, &mut rd, &mut ss) { println!("ERROR piece {:016x}: {}", pid, e); break; } }
        println!("PIECE {:016x} nodes {} cumulative nodes {} cumulative distinct {}", pid, ss.nodes - n0, ss.nodes, ss.cum.len());
    }
    if let Some(f) = wdump { let mut v: Vec<String> = ss.cum.iter().map(|w| w.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")).collect(); v.sort(); std::fs::write(f, v.join("\n") + "\n").unwrap(); }
    for l in &ss.lines { println!("{}", l); }
    println!("TOTAL nodes {} distinct {} reuse {:.2} k0 {} k2 {} item_holes {}", ss.nodes, ss.cum.len(), ss.nodes as f64 / ss.cum.len().max(1) as f64, ss.k0, ss.k2, ss.holes);
}
