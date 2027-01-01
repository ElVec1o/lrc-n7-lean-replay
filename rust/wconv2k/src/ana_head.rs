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
