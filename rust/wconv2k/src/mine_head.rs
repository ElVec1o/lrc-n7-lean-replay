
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
fn prove_cert(rows: &[F], g: &F, nv: usize, stats: &mut Stats, allow_exact: bool) -> Result<Cert, String> {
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
        _ => Err("skip: unexpected tag".into()),
    }
}

fn split(h: &F) -> (F, F) { (neg(h), *h) }
// ---- fact-per-Nat tokens: a certificate becomes ONE placeholder token (1<<100)+index into PCERTS; write_chunk packs the Nat ----
struct PCert { c: u8, d: i128, mu: Vec<(usize, i128)>, nvec: Vec<i128> }
static PCERTS: Mutex<Vec<PCert>> = Mutex::new(Vec::new());
static MAXC: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static MAXM: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
