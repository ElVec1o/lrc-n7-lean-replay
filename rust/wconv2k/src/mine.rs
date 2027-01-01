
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
fn track(f: &F) { let mut m = 0u64; for t in 0..=NVMAX { let a = f[t].unsigned_abs(); m = m.max(a.min(u64::MAX as u128) as u64); } MAXC.fetch_max(m, std::sync::atomic::Ordering::Relaxed); }
fn push_cert(_t: &mut Vec<i128>, _c: &Cert) { panic!("push_cert unused in the Q converter"); }
fn push_cert_v(t: &mut Vec<i128>, c: &Cert, rows: &[F], g: &F, nv: usize, rt: &mut (u64, u64)) -> Result<(), String> {
    let target = if c.c == 2 { let mut e = zero(); e[0] = -1; e } else { *g };
    if !check_sparse(rows, &target, nv, c.d, &c.mu) { return Err("round-trip: certificate fails the exact identity".into()); }
    rt.0 += 1;
    let n = rows.len();
    // slack lanes n_l = max(-e_l, 0), l >= 1, e = d g - sum mu r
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
    if mm >= (1u128 << 60) { rt.1 += 1; }
    let mut pc = PCERTS.lock().unwrap(); pc.push(PCert { c: c.c, d: c.d, mu, nvec });
    t.push((1i128 << 100) + (pc.len() - 1) as i128);
    Ok(())
}

#[derive(Default, Clone)]
struct CStat { nodes: u64, toks: u64, wit_toks: u64, cut_toks: u64, leaf_toks: u64, cert_toks: u64, certs: u64, nnz: u64, sw_nodes: u64, sw_fail: u64, k0: u64, k2: u64, cuts: u64, dead: u64, close1: u64, close2: u64, holes_item: u64, holes_chunk: u64, rows_sum: u64, d_max: i128, d_big: u64 }

struct Job { id: u64, buf: usize, off: usize, rows: Vec<F>, piece: u64 }
#[derive(Default)]
struct Inh { on: bool, leaves: u64, facts: u64, a_row: u64, b_par: u64, b_par_notrow: u64, c_any: u64, c_sub: u64, ab_union: u64, any_inh: u64, nnz_hist: [u64; 16], toks_base: u64, toks_inh: u64, single_row_cert: u64,
  fstack: Vec<Vec<u64>>, leafrows: Vec<Vec<u64>>, factmap: std::collections::HashMap<u64, Vec<u32>>, nodes_with_parent: u64 }
struct Gx<'a> { st: &'a St, bufs: Vec<Vec<u8>>, jobs: Vec<Job>, next_id: u64, budget: usize, sw: bool, cs: CStat, errs: u64, stats: Stats, inh: Inh, rt: (u64, u64) }
fn gcd128(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn norm_hash(f: &F) -> u64 { let mut g = 0i128; for t in 0..=NVMAX { g = gcd128(g, f[t]); } if g == 0 { g = 1; }
    let mut h: u64 = 0xcbf29ce484222325; for t in 0..=NVMAX { let x = f[t] / g; for b in (x as i64).to_le_bytes() { h ^= b as u64; h = h.wrapping_mul(0x100000001b3); } } h }
fn is_subset(a: &Vec<u64>, b: &Vec<u64>) -> bool { let (mut i, mut j) = (0, 0); while i < a.len() { while j < b.len() && b[j] < a[i] { j += 1; } if j >= b.len() || b[j] != a[i] { return false; } i += 1; j += 1; } true }

fn walk_emit(gx: &mut Gx, bufi: usize, rd: &mut Rd, rows: &mut Vec<F>, toks: &mut Vec<i128>) -> Result<(), String> {
    let nv = gx.st.nv;
    let tag = rd.u8()?;
    match tag {
        4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); } toks.push(4); toks.push(id as i128); gx.cs.holes_item += 1; Ok(()) }
        1 => {
            gx.cs.nodes += 1;
            let t0 = toks.len();
            let (fs, wt, parts) = read_wit(gx.st, rd)?;
            for f in &fs { track(f); } if let Some(pa) = &parts { for f in pa.lows.iter().chain(pa.ups.iter()) { track(f); track(&{ let mut x = *f; for t in 0..=NVMAX { x[t] += pa.jf[t].abs() ; } x }); } track(&pa.jf); }
            if gx.inh.on { let hs: Vec<u64> = fs.iter().map(|f| norm_hash(f)).collect(); gx.inh.fstack.push(hs); }
            if wt[0] == 0 { gx.cs.k0 += 1; } else { gx.cs.k2 += 1; }
            toks.push(1); toks.extend(wt.iter()); gx.cs.wit_toks += 1 + wt.len() as u64;
            let base = rows.len(); let mut cuts: Vec<usize> = Vec::new(); let mut lastrow: Option<F> = None;
            loop {
                let tag2 = rd.u8()?;
                match tag2 {
                    2 | 8 | 11 => {
                        let idx = rd.u8()? as usize; if idx >= fs.len() { return Err("facet index out of range".into()); }
                        let (e, tk): (i128, i128) = if tag2 == 2 { (0, 2) } else { (if tag2 == 8 { 1 } else { rd_uleb(rd)? as i128 }, 11) };
                        let h: F = if tag2 == 2 { fs[idx] } else { let mut h = zero(); for t in 0..=NVMAX { h[t] = 65536 * fs[idx][t]; } h[0] -= e; h };
                        toks.push(tk); toks.push(idx as i128); if tk == 11 { toks.push(e); } gx.cs.cuts += 1; gx.cs.cut_toks += if tk == 11 { 3 } else { 2 };
                        track(&h); let (child, cont) = split(&h);
                        rows.push(child); gx.stats.gen += 1;
                        if toks.len() > gx.budget {
                            // chunk boundary: the child subtree becomes its own chunk
                            let id = gx.next_id; gx.next_id += 1;
                            let off = rd.p; gx.jobs.push(Job { id, buf: bufi, off, rows: rows.clone(), piece: 0 });
                            toks.push(4); toks.push((1i128 << 70) + id as i128); gx.cs.holes_chunk += 1;
                            skip_walk(gx.st, rd)?;
                        } else {
                            walk_emit(gx, bufi, rd, rows, toks)?;
                        }
                        rows.pop(); rows.push(cont); gx.stats.gen += 1; cuts.push(idx); lastrow = Some(cont); }
                    5 => {
                        let idx = rd.u8()? as usize; if idx >= fs.len() { return Err("facet index out of range".into()); } gx.cs.dead += 1;
                        let c = prove_cert(rows, &fs[idx], nv, &mut gx.stats, true)?;
                        toks.push(5); toks.push(idx as i128); let l0 = toks.len(); push_cert_v(toks, &c, rows, &fs[idx], nv, &mut gx.rt)?; gx.cs.cert_toks += (toks.len() - l0) as u64;
                        rows.push(fs[idx]); gx.stats.gen += 1; cuts.push(idx); lastrow = Some(fs[idx]); }
                    3 => {
                        let flag = rd.u8()?;
                        match flag {
                            0 => {
                                let lt0 = toks.len();
                                let mut done_sw = false;
                                if gx.sw {
                                    if let Some(pa) = &parts {
                                        // sandwich candidates: T = low_c or T = up_c - jf; every low_a <= T <= up_b - jf must be provable (no exact rung)
                                        let ups_j: Vec<F> = pa.ups.iter().map(|u| { let mut f = *u; for t in 0..=NVMAX { f[t] -= pa.jf[t]; } f }).collect();
                                        let mut cands: Vec<F> = pa.lows.clone(); cands.extend(ups_j.iter().cloned());
                                        'cand: for tcand in cands {
                                            let mut tk: Vec<i128> = vec![3, 3]; for t in 0..=nv { tk.push(zz_enc(tcand[t])); }
                                            let mut cs: Vec<Cert> = Vec::new();
                                            let saved_lc_gen = gx.stats.gen;
                                            for a in &pa.lows { let mut g = tcand; for t in 0..=NVMAX { g[t] -= a[t]; }
                                                match prove_cert(rows, &g, nv, &mut gx.stats, false) { Ok(c) => cs.push(c), Err(_) => { gx.stats.gen += 1; continue 'cand; } } }
                                            for u in &ups_j { let mut g = *u; for t in 0..=NVMAX { g[t] -= tcand[t]; }
                                                match prove_cert(rows, &g, nv, &mut gx.stats, false) { Ok(c) => cs.push(c), Err(_) => { gx.stats.gen += 1; continue 'cand; } } }
                                            let _ = saved_lc_gen;
                                            // validity facets (index < nval) not cut
                                            let mut vc: Vec<Cert> = Vec::new();
                                            for i in 0..pa.val.len() { if cuts.contains(&i) { continue; } vc.push(prove_cert(rows, &fs[i], nv, &mut gx.stats, true)?); }
                                            for c in cs.iter().chain(vc.iter()) { push_cert(&mut tk, c); gx.cs.certs += 1; gx.cs.nnz += c.mu.len() as u64; }
                                            toks.extend(tk); done_sw = true; gx.cs.sw_nodes += 1; break;
                                        }
                                        if !done_sw { gx.cs.sw_fail += 1; gx.stats.gen += 1; }
                                    }
                                }
                                if !done_sw {
                                    toks.push(3); toks.push(0);
                                    // ---- inheritance statistics (inh=1) ----
                                    let mut rowh: Vec<u64> = Vec::new(); let mut cur_leaf: u32 = 0;
                                    if gx.inh.on { rowh = rows.iter().map(|r| norm_hash(r)).collect(); rowh.sort(); rowh.dedup(); gx.inh.leaves += 1;
                                        gx.inh.leafrows.push(rowh.clone()); cur_leaf = (gx.inh.leafrows.len() - 1) as u32; }
                                    let nfs = gx.inh.fstack.len();
                                    for i in 0..fs.len() { if cuts.contains(&i) { continue; }
                                        let c = prove_cert(rows, &fs[i], nv, &mut gx.stats, true)?;
                                        if gx.inh.on {
                                            let h = norm_hash(&fs[i]); let nt = 3 + 2 * c.mu.len() as u64;
                                            gx.inh.facts += 1; gx.inh.nnz_hist[c.mu.len().min(15)] += 1; gx.inh.toks_base += nt;
                                            let a = rowh.binary_search(&h).is_ok();
                                            let mut b = false; let mut bnr = false;
                                            if nfs >= 2 { gx.inh.nodes_with_parent += 0; let ph = &gx.inh.fstack[nfs - 2]; if ph.contains(&h) { b = true; bnr = !a; } }
                                            let mut c_any = false; let mut c_sub = false;
                                            if let Some(v) = gx.inh.factmap.get(&h) { c_any = true; for &li in v { if is_subset(&gx.inh.leafrows[li as usize], &rowh) { c_sub = true; break; } } }
                                            if a { gx.inh.a_row += 1; } if b { gx.inh.b_par += 1; } if bnr { gx.inh.b_par_notrow += 1; } if c_any { gx.inh.c_any += 1; } if c_sub { gx.inh.c_sub += 1; }
                                            if a || c_sub { gx.inh.any_inh += 1; gx.inh.toks_inh += 2; } else { gx.inh.toks_inh += nt; }
                                            if a || b { gx.inh.ab_union += 1; }
                                            if c.mu.len() == 1 { gx.inh.single_row_cert += 1; }
                                            let e = gx.inh.factmap.entry(h).or_insert_with(Vec::new); if e.len() >= 4 { e.remove(0); } e.push(cur_leaf);
                                        }
                                        push_cert_v(toks, &c, rows, &fs[i], nv, &mut gx.rt)?; gx.cs.certs += 1; gx.cs.nnz += c.mu.len() as u64; if c.d > gx.cs.d_max { gx.cs.d_max = c.d; } if c.d > (1i128 << 62) { gx.cs.d_big += 1; } }
                                }
                                gx.cs.leaf_toks += (toks.len() - lt0) as u64;
                            }
                            1 => { gx.cs.close1 += 1; let lr = lastrow.ok_or("CLOSE 1 without a peeled facet")?; rows.pop(); gx.stats.gen += 1;
                                let c = prove_cert(rows, &neg(&lr), nv, &mut gx.stats, true)?; toks.push(3); toks.push(1); { let ng = neg(&lr); push_cert_v(toks, &c, rows, &ng, nv, &mut gx.rt)?; }
                                rows.push(lr); gx.stats.gen += 1; }
                            2 => { gx.cs.close2 += 1; toks.push(3); toks.push(2); walk_emit(gx, bufi, rd, rows, toks)?; }
                            _ => return Err("bad CLOSE flag".into()),
                        }
                        if gx.inh.on { gx.inh.fstack.pop(); }
                        rows.truncate(base); gx.stats.gen += 1;
                        gx.cs.toks += (toks.len() - t0) as u64; // (nested counts are included in outer; per-chunk totals are taken from toks.len())
                        gx.cs.rows_sum += base as u64;
                        return Ok(()); }
                    _ => return Err("unexpected tag inside node".into()),
                }
            }
        }
        _ => Err(format!("unexpected tag {}", tag)),
    }
}

fn bitsof(x: u128) -> u32 { 128 - x.leading_zeros() }
fn fnv64(xs: &[i128]) -> u64 { let mut h: u64 = 0xcbf29ce484222325; for x in xs { for b in x.to_le_bytes() { h ^= b as u64; h = h.wrapping_mul(0x100000001b3); } } h }
fn write_chunk(out: &str, name: &str, id: u64, rows: &Vec<F>, nv: usize, toks: &Vec<i128>, nodes: u64) {
    use num_bigint::BigUint;
    let pc = PCERTS.lock().unwrap();
    for r in rows { track(r); }
    let maxc = MAXC.load(std::sync::atomic::Ordering::Relaxed); let maxm = MAXM.load(std::sync::atomic::Ordering::Relaxed);
    let be = bitsof(maxc as u128) + 2; let mb = bitsof(maxm as u128).max(1);
    let maxj = pc.iter().flat_map(|c| c.mu.iter().map(|p| p.0)).max().unwrap_or(0).max(rows.len());
    let ib = bitsof(maxj as u128).max(1);
    let mut w = (mb + be + 16).max(be + 18).max(16); w = (w + 7) / 8 * 8;
    let l = nv + 1; let pb = ib + mb;
    let mut s = String::new();
    s.push_str(&format!("id {}\nnodes {}\npar {} {} {} {} {}\nrows {}\n", id, nodes, w, l, be, mb, ib, rows.len()));
    for r in rows { for t in 0..=nv { s.push_str(&format!("{}{}", r[t], if t == nv { "\n" } else { " " })); } }
    // table literal: newest row at the bottom, row = biased lanes + extra lane 1
    let mut t0 = BigUint::from(0u32);
    for r in rows { let mut rn = BigUint::from(0u32); for l2 in 0..l { let v = (r[l2] + (1i128 << be)) as u128; rn += BigUint::from(v) << (w as usize * l2); } rn += BigUint::from(1u32) << (w as usize * l); t0 = (t0 << (w as usize * (l + 1))) + rn; }
    s.push_str(&format!("T0 0x{:x}\n", t0));
    let nonce_bits = (w - 7).min(32);
    let mut tk: Vec<String> = Vec::new();
    for &t in toks {
        if t >= (1i128 << 100) {
            let c = &pc[(t - (1i128 << 100)) as usize];
            let h = fnv64(&[c.d, c.mu.len() as i128]) ^ fnv64(&c.mu.iter().flat_map(|p| [p.0 as i128, p.1]).collect::<Vec<_>>()) ^ fnv64(&c.nvec);
            let nonce = (h >> (64 - nonce_bits)) as u64;
            // F = c + 4 (d + 2^MB (nn + 256 (N + 2^(W L) pairs)))
            let mut nn = BigUint::from(0u32);
            for l2 in 0..l { let v = if l2 == 0 { nonce as i128 } else { c.nvec[l2] }; nn += BigUint::from(v as u128) << (w as usize * l2); }
            let mut pairs = BigUint::from(0u32);
            for (k, &(j, m)) in c.mu.iter().enumerate() { let pr = BigUint::from(j as u128) + (BigUint::from(m as u128) << ib as usize); pairs += pr << (pb as usize * k); }
            assert!(c.mu.len() < 256);
            let mut f = pairs; f = (f << (w as usize * l)) + nn; f = (f << 8usize) + BigUint::from(c.mu.len()); f = (f << mb as usize) + BigUint::from(c.d as u128); f = (f << 2usize) + BigUint::from(c.c as u32);
            tk.push(format!("0x{:x}", f));
        } else { tk.push(t.to_string()); }
    }
    s.push_str(&format!("toks {}\n", tk.len()));
    s.push_str(&tk.join(" ")); s.push('\n');
    std::fs::write(format!("{}/{}.qchunk", out, name), s).unwrap();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = args[1].clone(); let out = args[2].clone();
    let get = |k: &str| -> Option<String> { let p = format!("{}=", k); args.iter().find(|a| a.starts_with(&p)).map(|a| a[p.len()..].to_string()) };
    let budget: usize = get("budget").map(|x| x.parse().unwrap()).unwrap_or(300);
    let sw = get("sw").is_some();
    let emit: usize = get("emit").map(|x| x.parse().unwrap()).unwrap_or(0);
    let hdr = parse_hdr(&format!("{}/hdr.txt", dir)).unwrap();
    let sel = get("pieces").unwrap_or("seed".to_string());
    let mut ids: Vec<u64> = vec![];
    if sel == "all" { ids.push(0); let mut v: Vec<u64> = std::fs::read_dir(format!("{}/pieces", dir)).unwrap().filter_map(|e| u64::from_str_radix(e.unwrap().file_name().to_string_lossy().trim_end_matches(".bin"), 16).ok()).collect(); v.sort(); ids.extend(v); }
    else { for p in sel.split(',') { if p == "seed" { ids.push(0); } else if !p.is_empty() { ids.push(u64::from_str_radix(p, 16).unwrap()); } } }
    std::fs::create_dir_all(&out).unwrap();
    let inh_on = get("inh").is_some();
    
    let mut gx = Gx { st: &hdr, bufs: vec![], jobs: vec![], next_id: 1, budget, sw, cs: CStat::default(), errs: 0, stats: Stats::default(), inh: Inh::default(), rt: (0, 0) };
    gx.inh.on = inh_on;
    let mut tot_chunks = 0u64; let mut tot_toks = 0u64; let mut max_toks = 0usize; let mut emitted = 0usize; let mut tot_rows_lit = 0u64; let mut hist: std::collections::BTreeMap<usize, u64> = Default::default();
    let t_start = std::time::Instant::now();
    for &pid in &ids {
        let path = if pid == 0 { format!("{}/seed.bin", dir) } else { format!("{}/pieces/{:016x}.bin", dir, pid) };
        let b = std::fs::read(&path).unwrap(); gx.bufs.clear(); gx.bufs.push(b);
        let rows0 = if pid == 0 { hdr.root.clone() } else { rows_from_path(&hdr, &dir, pid, &|_f, _e| true).unwrap() };
        gx.jobs.push(Job { id: 0, buf: 0, off: 0, rows: rows0, piece: pid });
        let mut first = true;
        while let Some(job) = gx.jobs.pop() {
            let mut rows = job.rows.clone(); let mut toks: Vec<i128> = vec![]; PCERTS.lock().unwrap().clear(); MAXC.store(0, std::sync::atomic::Ordering::Relaxed); MAXM.store(0, std::sync::atomic::Ordering::Relaxed);
            gx.stats.gen += 1; let nodes0 = gx.cs.nodes; let k20 = gx.cs.k2;
            let bufcopy = gx.bufs[job.buf].clone(); // pieces are small (<= 7 MB); keeps the borrow checker simple
            let mut rd = Rd { b: &bufcopy, p: job.off };
            if let Err(e) = walk_emit(&mut gx, job.buf, &mut rd, &mut rows, &mut toks) { println!("ERROR piece {:016x} chunk {}: {}", pid, job.id, e); gx.errs += 1; continue; }
            if job.id == 0 && first { first = false; if job.off == 0 && rd.p != bufcopy.len() { println!("ERROR trailing bytes in {}", path); gx.errs += 1; } }
            tot_chunks += 1; tot_toks += toks.len() as u64; max_toks = max_toks.max(toks.len()); tot_rows_lit += job.rows.len() as u64 * (hdr.nv as u64 + 1);
            *hist.entry(toks.len() / 100 * 100).or_insert(0) += 1;
            if emitted < emit { write_chunk(&out, &format!("c{}_{:016x}_{}_k{}", emitted, pid, job.id, gx.cs.k2 - k20), job.id, &job.rows, hdr.nv, &toks, gx.cs.nodes - nodes0); emitted += 1; }
        }
    }
    let secs = t_start.elapsed().as_secs_f64();
    let c = &gx.cs;
    println!("pieces {} budget {} sw {} chunks {} total_tokens {} max_chunk_tokens {} literal_row_ints {} errors {} secs {:.1} noexact_fails {}", ids.len(), budget, sw, tot_chunks, tot_toks, max_toks, tot_rows_lit, gx.errs, secs, NOEXACT_FAILS.load(std::sync::atomic::Ordering::Relaxed));
    println!("nodes {} k0 {} k2 {} cuts {} dead {} close1 {} close2 {} holes_item {} holes_chunk {} avg_rows_at_node {:.1}", c.nodes, c.k0, c.k2, c.cuts, c.dead, c.close1, c.close2, c.holes_item, c.holes_chunk, c.rows_sum as f64 / c.nodes.max(1) as f64);
    println!("wit_toks {} cut_toks {} leaf_toks {} cert_toks(dead) {} leaf_certs {} leaf_cert_nnz {} sw_nodes {} sw_fail {} dmax {} d_gt_2^62 {}", c.wit_toks, c.cut_toks, c.leaf_toks, c.cert_toks, c.certs, c.nnz, c.sw_nodes, c.sw_fail, c.d_max, c.d_big);
    println!("lp: cold {} warm {} pivots_cold {} pivots_warm {} facts {}", gx.stats.n_cold, gx.stats.n_warm, gx.stats.piv_cold, gx.stats.piv_warm, gx.stats.facts);
    if gx.inh.on { let i = &gx.inh; println!("INH leaves {} facts {} per_leaf {:.2} | a_row {} ({:.1}%) b_parent_facet {} ({:.1}%) b_not_row {} c_any_earlier {} ({:.1}%) c_subset {} ({:.1}%) | any_inherited(a or c_sub) {} ({:.1}%) a_or_b {} | single_row_cert {} | toks_base {} ({:.1}/leaf) toks_inh {} ({:.1}/leaf) | nnz_hist {:?}",
        i.leaves, i.facts, i.facts as f64 / i.leaves.max(1) as f64, i.a_row, 100.0 * i.a_row as f64 / i.facts.max(1) as f64, i.b_par, 100.0 * i.b_par as f64 / i.facts.max(1) as f64, i.b_par_notrow, i.c_any, 100.0 * i.c_any as f64 / i.facts.max(1) as f64, i.c_sub, 100.0 * i.c_sub as f64 / i.facts.max(1) as f64, i.any_inh, 100.0 * i.any_inh as f64 / i.facts.max(1) as f64, i.ab_union, i.single_row_cert, i.toks_base, i.toks_base as f64 / i.leaves.max(1) as f64, i.toks_inh, i.toks_inh as f64 / i.leaves.max(1) as f64, i.nnz_hist); }
    println!("round-trip: certificates decoded and re-verified {} ; outside the lane bounds (d, mu < 2^58, sum < 2^62): {}", gx.rt.0, gx.rt.1);
    println!("chunk-size histogram (tokens/100: count): {:?}", hist);
}
