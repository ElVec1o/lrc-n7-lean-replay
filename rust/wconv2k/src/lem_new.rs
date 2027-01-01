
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
struct PLem { g: F, cert: usize }
static PLEMS: Mutex<Vec<PLem>> = Mutex::new(Vec::new());
static PSLOTS: Mutex<Vec<Vec<u32>>> = Mutex::new(Vec::new());
static PTL: Mutex<Vec<Vec<F>>> = Mutex::new(Vec::new());
static TLIT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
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
    if mm >= (1u128 << 60) { rt.1 += 1; }
    let mut pc = PCERTS.lock().unwrap(); pc.push(PCert { c: c.c, d: c.d, mu, nvec });
    t.push((1i128 << 100) + (pc.len() - 1) as i128);
    Ok(())
}

struct Plan { empty: bool, facets: Vec<(usize, [Option<F>; 3])> }

#[derive(Default)]
struct Cnt { nodes: u64, leaves: u64, empty_leaves: u64, lem: u64, lem_cheap: u64, facets: u64, slot_uses: u64, holes: u64, cuts: u64, dead: u64,
    dom_leaves: u64, asz: [u64; 8], bsz: [u64; 8], dom_fail: u64, close1: u64, close2: u64, k_hist: [u64; 8], lem_by_k: [u64; 8], leaves_by_k: [u64; 8], kmax: usize, kalive_sum: u64, lemma_forms_leaf: u64 }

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
        match try_prove(rows, &fs[i], nv, &mut gx.lc, true, &mut piv) { Some(99) => { gx.piv += piv; return Ok(Plan { empty: true, facets: vec![] }); } _ => {} }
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
    let mut plan = Plan { empty: false, facets: vec![] };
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
        4 => { let mut id = 0u64; for i in 0..8 { id |= (rd.u8()? as u64) << (8 * i); } if emit { toks.push(4); toks.push(id as i128); } Ok(()) }
        1 => {
            gx.nodes_in_chunk += 1;
            if emit { gx.c.nodes += 1; }
            let (fs, wt, parts) = read_wit(gx.st, rd)?;
            let pa = match parts { Some(p) => p, None => return Err("kind != 0 witness: not supported by the lemma leaf".into()) };
            for f in &fs { track(f); }
            if emit { toks.push(1); toks.extend(wt.iter()); }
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
                                toks.push(4); toks.push((1i128 << 70) + id as i128); gx.c.holes += 1;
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
                            let plan = analyze_leaf(gx, rows, ids, &fs, &cuts, &pa)?;
                            gx.plans.push(plan);
                        } else {
                            gx.c.leaves += 1; gx.c.leaves_by_k[(pa.lows.len() - 1).min(7)] += 1;
                            let (pempty, pfac) = { let p = &gx.plans[gx.leafctr]; (p.empty, p.facets.clone()) }; gx.leafctr += 1;
                            if pempty {
                                gx.c.empty_leaves += 1;
                                let (dd, mu) = prove_empty2(rows, nv).ok_or("empty leaf: no emptiness certificate")?;
                                let c = Cert { c: 2, d: dd, mu: sparse_of(&mu) };
                                toks.push(3); toks.push(5); push_cert_v(toks, &c, rows, &zero(), nv, &mut gx.rt)?;
                            } else {
                                let klen = gx.kst.len(); let mut digits: Vec<u32> = vec![];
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
                        rows.truncate(base); ids.truncate(base); gx.stats.gen += 1;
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

fn write_chunk(out: &str, name: &str, id: u64, rows: &Vec<F>, nv: usize, toks: &Vec<i128>, nodes: u64) -> (u32, usize) {
    use num_bigint::BigUint;
    let pc = PCERTS.lock().unwrap(); let pl = PLEMS.lock().unwrap(); let ps = PSLOTS.lock().unwrap(); let ptl = PTL.lock().unwrap();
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
    let mut tk: Vec<String> = Vec::new();
    for &t in toks {
        if t >= (1i128 << 103) {
            let snap = &ptl[(t - (1i128 << 103)) as usize];
            let mut tt = BigUint::from(0u32);
            for r in snap.iter() { let mut rn = BigUint::from(0u32); for l2 in 0..l { let v = (r[l2] + (1i128 << be)) as u128; rn += BigUint::from(v) << (w as usize * l2); } rn += BigUint::from(1u32) << (w as usize * l); tt = (tt << (w as usize * (l + 1))) + rn; }
            tk.push(format!("0x{:x}", tt));
        } else if t >= (1i128 << 102) {
            let d = &ps[(t - (1i128 << 102)) as usize];
            let mut v = BigUint::from(0u32);
            for (j, &x) in d.iter().enumerate() { v += BigUint::from(x) << (16 * j); }
            let nonce = (fnv64(&d.iter().map(|&x| x as i128).collect::<Vec<_>>()) >> 32) as u64 & 0xffff_ffff;
            v = (v << 32usize) + BigUint::from(nonce);
            tk.push(format!("0x{:x}", v));
        } else if t >= (1i128 << 101) {
            let lem = &pl[(t - (1i128 << 101)) as usize];
            let c = &pc[lem.cert];
            let mut g = BigUint::from(0u32);
            for l2 in 0..l { let v = (lem.g[l2] + (1i128 << be)) as u128; g += BigUint::from(v) << (w as usize * l2); }
            let f = fnat(c);
            let nonce = (fnv64(&[c.d, lem.g[0], lem.g[1]]) >> 32) as u64 & 0xffff_ffff;
            let h = (((f << (w as usize * l)) + g) << 32usize) + BigUint::from(nonce);
            tk.push(format!("0x{:x}", h));
        } else if t >= (1i128 << 100) {
            let c = &pc[(t - (1i128 << 100)) as usize];
            tk.push(format!("0x{:x}", fnat(c)));
        } else { tk.push(t.to_string()); }
    }
    s.push_str(&format!("toks {}\n", tk.len()));
    s.push_str(&tk.join(" ")); s.push('\n');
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
    std::fs::create_dir_all(&out).unwrap();
    let mut gx = Gx { st: &hdr, bufs: vec![], jobs: VecDeque::new(), next_id: 1, maxnodes, mode: 1, nodes_in_chunk: 0, idc: 0, n0: 0, place: HashMap::new(), placed: HashSet::new(),
        plans: vec![], leafctr: 0, kst: vec![], stats: Stats::default(), lc: LpCtx::default(), lc2: LpCtx::default(), piv: 0, rt: (0, 0), c: Cnt::default() };
    let t_start = std::time::Instant::now();
    let mut nchunks = 0u64; let mut tot_toks = 0u64; let mut errs = 0u64; let mut max_toks = 0usize; let mut emitted = 0u64;
    for p in sel.split(',') {
        let pid = if p == "seed" { 0 } else { u64::from_str_radix(p, 16).unwrap() };
        let path = if pid == 0 { format!("{}/seed.bin", dir) } else { format!("{}/pieces/{:016x}.bin", dir, pid) };
        let b = std::fs::read(&path).unwrap(); gx.bufs.clear(); gx.bufs.push(b);
        let rows0 = if pid == 0 { hdr.root.clone() } else { rows_from_path(&hdr, &dir, pid, &|_f, _e| true).unwrap() };
        gx.jobs.push_back(Job { id: 0, buf: 0, off: 0, rows: rows0, piece: pid });
        while let Some(job) = gx.jobs.pop_front() {
            if gx.c.nodes >= maxtotal { gx.jobs.clear(); break; }
            let bufcopy = gx.bufs[job.buf].clone();
            PCERTS.lock().unwrap().clear(); PLEMS.lock().unwrap().clear(); PSLOTS.lock().unwrap().clear(); PTL.lock().unwrap().clear();
            MAXC.store(0, std::sync::atomic::Ordering::Relaxed); MAXM.store(0, std::sync::atomic::Ordering::Relaxed);
            // ---- pass 1 ----
            gx.mode = 1; gx.nodes_in_chunk = 0; gx.idc = 0; gx.n0 = job.rows.len(); gx.place.clear(); gx.placed.clear(); gx.plans.clear(); gx.leafctr = 0; gx.kst.clear(); gx.stats.gen += 1;
            { let mut rows = job.rows.clone(); let mut ids: Vec<u64> = vec![0; rows.len()]; let mut rd = Rd { b: &bufcopy, p: job.off }; let mut toks = vec![];
              if let Err(e) = walk(&mut gx, job.buf, &mut rd, &mut rows, &mut ids, &mut toks) { println!("ERROR pass1 piece {:016x} chunk {}: {}", pid, job.id, e); errs += 1; continue; } }
            // ---- pass 2 ----
            gx.mode = 2; gx.nodes_in_chunk = 0; gx.idc = 0; gx.leafctr = 0; gx.kst.clear(); gx.stats.gen += 1;
            let nodes0 = gx.c.nodes;
            let mut rows = job.rows.clone(); let mut ids: Vec<u64> = vec![0; rows.len()]; let mut rd = Rd { b: &bufcopy, p: job.off }; let mut toks: Vec<i128> = vec![];
            let r0 = emit_lemmas(&mut gx, 0, &rows, &mut toks);
            let r = r0.and_then(|_| walk(&mut gx, job.buf, &mut rd, &mut rows, &mut ids, &mut toks));
            if let Err(e) = r { println!("ERROR pass2 piece {:016x} chunk {}: {}", pid, job.id, e); errs += 1; continue; }
            if gx.leafctr != gx.plans.len() { println!("ERROR leaf count differs between passes"); errs += 1; continue; }
            nchunks += 1;
            let (_, nt) = write_chunk(&out, &format!("c{}_{:016x}_{}", emitted, pid, job.id), job.id, &job.rows, hdr.nv, &toks, gx.c.nodes - nodes0);
            emitted += 1; tot_toks += nt as u64; max_toks = max_toks.max(nt);
        }
    }
    let secs = t_start.elapsed().as_secs_f64(); let c = &gx.c;
    println!("chunks {} maxnodes {} total_tokens {} max_chunk_tokens {} errors {} secs {:.1}", nchunks, maxnodes, tot_toks, max_toks, errs, secs);
    println!("close1 {} close2 {}", c.close1, c.close2); println!("nodes {} leaves {} empty_leaves {} cuts {} dead {} holes {} | lemma tokens {} ({:.2}/leaf, cheap(<=1 mult) {}) | facets {} (slot uses {}) | dom_leaves {} |A*| {:?} |B*| {:?} dom_fail {} | leaves_by_k {:?} | mean K len at leaf {:.1}",
        c.nodes, c.leaves, c.empty_leaves, c.cuts, c.dead, c.holes, c.lem, c.lem as f64 / c.leaves.max(1) as f64, c.lem_cheap, c.facets, c.slot_uses, c.dom_leaves, c.asz, c.bsz, c.dom_fail, c.leaves_by_k, c.kalive_sum as f64 / (c.leaves - c.empty_leaves).max(1) as f64);
    println!("round-trip: certificates decoded and re-verified {} ; outside the lane bounds {} ; pass-1 lp pivots {}", gx.rt.0, gx.rt.1, gx.piv);
}
