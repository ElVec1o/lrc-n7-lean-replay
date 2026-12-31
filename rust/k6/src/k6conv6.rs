// k6conv6.rs (TILE_HEAVY, 2026-12-27): k6conv5 plus M/N leaves with 64-bit pool lanes (tags 16/17, Lean N7/P3/MN64.lean: chunkChk8/chunk8_sound, Gen8 modules; a lane >= 2^64 aborts with exit 9; MN64=0 gives the old tag 2/3 fallback for count mode; FORCE64 test hook), plus env MICROSKIP/MICROANY.
// k6conv5.rs (TILE_SPLIT, 2026-12-27): k6conv4 plus FILECH = max chunks per module (arg 5 or env), final imports all modules.
// k6conv4.rs (TILE_FIX, 2026-12-27): k6conv3 plus V leaves with 64-bit pool lanes (tag 15, Lean N7/P3/V64.lean: chunkChk8/chunk8_sound), Gen8 modules, a V lane >= 2^64 aborts with exit 9, STRICT=1 exits 3 if any unsupported leaf/hypothesis hole remains.
// k6conv3.rs (LEAN_K6PQ, 2026-12-26): k6conv2 plus leaves P (tag 13) and Q (tag 14); env L5LIST = path of l5_ext.txt (table order = line order); Gen6 modules; chunkChk6/chunk6_sound tblL5.
// k6conv2.rs (LEAN_K6LEAVES2, 2026-12-26; extends LEAN_K6PROD/src/k6conv.rs with T, V, C, R, sharp F incl. a=3)
// k6conv.rs (LEAN_K6PROD, 2026-12-26): K6_P1P2 certificate STREAM (stdin, hk6v output) -> Fast3 pooled index-lane chunk files.
// usage: k6conv OUTDIR PREFIX [LIMIT=100] [FILEMIN=20000]      env: BADCUT (default 16), TOPMAX (default 400), PREFIXONLY unused
// Streaming: one DFS over the certificate, post-order chunk emission (a chunk theorem refers only to earlier chunks), memory = O(depth * limit)
// plus one small record per chunk.  Output goes to OUTDIR.tmp and is renamed to OUTDIR at the very end (atomic per piece).
// Lean side: Fast3/L4.lean (chunkChk6, chunk5_sound, leavesI).  Leaf kinds the Lean walker handles: S U G (tag 0 splits, tag 5 end of G),
// E (6), B (4), F (7, level a in 4..6, OLD constants only), M (8, or 2 fallback), N (9, or 3 fallback).
// NOT supported (such a leaf makes its chunk and every ancestor chunk "bad"; bad chunks are counted, never silently dropped):
//   C, V, T (unary node), R, P, Q, X, F at a=3, F that needs the sharp constants 44/63, 102/63, M/N without a sweep chain.
// All exact arithmetic on i128 fractions; any panic is caught by main and reported as FAILED (no output directory is created).
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt::Write as FW;
use std::io::{BufRead, Write};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Q { n: i128, d: i128 }
fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } a }
fn q(n: i128, d: i128) -> Q { assert!(d != 0); let g = gcd(n, d).max(1); let s = if d < 0 { -1 } else { 1 }; Q { n: s * n / g, d: s * d / g } }
fn qi(n: i128) -> Q { Q { n, d: 1 } }
impl Q {
    fn add(self, o: Q) -> Q { q(self.n.checked_mul(o.d).unwrap().checked_add(o.n.checked_mul(self.d).unwrap()).unwrap(), self.d.checked_mul(o.d).unwrap()) }
    fn sub(self, o: Q) -> Q { self.add(Q { n: -o.n, d: o.d }) }
    fn mul(self, o: Q) -> Q { q(self.n.checked_mul(o.n).unwrap(), self.d.checked_mul(o.d).unwrap()) }
    fn div(self, o: Q) -> Q { q(self.n.checked_mul(o.d).unwrap(), self.d.checked_mul(o.n).unwrap()) }
    fn floor(self) -> i128 { self.n.div_euclid(self.d) }
    fn ceil(self) -> i128 { -((-self.n).div_euclid(self.d)) }
}
impl PartialOrd for Q { fn partial_cmp(&self, o: &Q) -> Option<Ordering> { Some(self.cmp(o)) } }
impl Ord for Q { fn cmp(&self, o: &Q) -> Ordering { (self.n.checked_mul(o.d).unwrap()).cmp(&(o.n.checked_mul(self.d).unwrap())) } }
fn pq(s: &str) -> Q { let mut it = s.split('/'); let a: i128 = it.next().unwrap().parse().unwrap(); let b: i128 = it.next().map_or(1, |x| x.parse().unwrap()); q(a, b) }

#[derive(Clone, Copy)]
enum Base { Bd(Q, Q), Ub(Q), No }

// ---------------- bit vector ----------------
#[derive(Clone)]
struct BitW { w: Vec<u64>, n: usize }
impl BitW {
    fn new() -> BitW { BitW { w: Vec::new(), n: 0 } }
    fn push(&mut self, v: u64, k: usize) {
        if k == 0 { return; }
        let v = if k == 64 { v } else { v & ((1u64 << k) - 1) };
        let off = self.n % 64; if off == 0 { self.w.push(0); }
        let last = self.w.len() - 1; self.w[last] |= v << off;
        if off + k > 64 { self.w.push(v >> (64 - off)); }
        self.n += k;
    }
    fn push128(&mut self, v: u128, k: usize) { if k <= 64 { self.push(v as u64, k); } else { self.push(v as u64, 64); self.push((v >> 64) as u64, k - 64); } }
    fn append(&mut self, o: &BitW) { let mut rem = o.n; for &x in &o.w { let k = rem.min(64); self.push(x, k); rem -= k; } }
    fn trim(&mut self) { // drop leading (high) zero bits
        while let Some(&l) = self.w.last() { if l == 0 { self.w.pop(); } else { break; } }
        self.n = match self.w.last() { None => 0, Some(&l) => 64 * (self.w.len() - 1) + (64 - l.leading_zeros() as usize) };
    }
    fn hex(&self) -> String {
        let mut s = String::from("0x"); let mut first = true;
        for &x in self.w.iter().rev() { if first { if x == 0 { continue; } write!(s, "{:x}", x).unwrap(); first = false; } else { write!(s, "{:016x}", x).unwrap(); } }
        if first { s.push('0'); } s
    }
}
fn small_bits(v: u128) -> BitW { let mut b = BitW::new(); b.push128(v, 128); b.trim(); b }
// enc_list: entries LSB-first: 7-bit field (bitlen+1), then bitlen bits  (payload of the integer leaves tags 2..7)
fn enc_list(vals: &[u128]) -> Option<BitW> {
    let mut b = BitW::new();
    for &v in vals { let bl = (128 - v.leading_zeros()) as usize; if bl > 126 { return None; } b.push((bl + 1) as u64, 7); b.push128(v, bl); }
    b.trim(); Some(b)
}

// ---------------- tokens ----------------
enum Pl { Small(u128), Bits(BitW), Lanes(Vec<u32>), Lanes64(Vec<u64>), Hole(usize), Hyp(String) } // Hyp: hole whose state is an UNSUPPORTED leaf (hypothesis, not proved)
struct Tok { tag: i32, pl: Pl } // tag -1 = unsupported leaf

struct Res { toks: Vec<Tok>, bad: bool, badsub: bool, deep: usize, nodes: u64, cut: bool, bs: Vec<(Q, Q)>, base: Base }
enum Seg { Own(Tok), Child(Res), Detached(Res) } // Detached: T child, emitted as its own chunk root with NO hole token in the parent stream (the T node itself is a hypothesis hole)

struct CRec { tags: String, full: bool, st: String, nst: String, file: usize, parent: Option<usize>, ntok: usize, nodes: u64 }
struct COut { id: usize, text: String, atext: String, holes: Vec<usize> }
struct FOut { idx: usize, chunks: Vec<COut>, ntok: usize }

struct Ctx {
    it: Box<dyn Iterator<Item = String>>, nlines: u64, limit: usize, filemin: usize, filech: usize,
    recs: Vec<CRec>, cur: Vec<COut>, cur_tok: usize, pending: Option<FOut>, fcount: usize, outdir: String, prefix: String,
    micro: String, micro_n: usize, micro_tag: i32, micro_max: usize, unsup: BTreeMap<String, u64>, v_leaves: u64, v_lanes: u64, fallback_mn: u64, mn64_leaves: u64, mn_leaves: u64, maxchunk: usize,
    hist: BTreeMap<i32, u64>, tok_total: u64, nodes_total: u64, full_tok: u64, full_nodes: u64, nfull: u64, nchunks_hyp: u64,
    files_written: Vec<(usize, usize, usize)>, // idx, tokens, chunks
    split: bool, asm: Vec<(usize, String, std::collections::BTreeSet<usize>)>, // SPLIT=1 layout: (file idx, a_ theorems, child files)
    lines: Vec<Vec<(i128, i128)>>, dsets: Vec<Vec<i128>>, p_leaves: u64, q_leaves: u64, v64_leaves: u64,
}

fn fneed(k: usize) -> Q { [qi(0), q(2, 9), q(4, 9), q(10, 9)][k] }

fn sweep(w: &[(Q, Q)], cp: Q, lo: Q, hi: Q) -> Option<Vec<(usize, i128)>> {
    if hi < lo { return Some(vec![]); }
    let mut ivs: Vec<(Q, Q, usize, i128)> = Vec::new();
    for (j, &(p, qq)) in w.iter().enumerate() {
        if cp > qi(0) && !(p < qq) { continue; }
        let n0 = (lo.mul(p).floor() - 2).max(0); let n1 = hi.mul(qq).ceil() + 2;
        let mut n = n0;
        while n <= n1 {
            let mut l = qi(n).add(q(1, 9)).add(cp).div(qq);
            if cp > qi(0) { let c = cp.div(qq.sub(p)); if c > l { l = c; } }
            let r = qi(n).add(q(8, 9)).sub(cp).div(p);
            if l <= r { ivs.push((l, r, j, n)); }
            n += 1;
        }
    }
    ivs.sort();
    let mut chain = Vec::new(); let mut reach = lo; let mut i = 0; let mut best: Option<(Q, Q, usize, i128)> = None;
    loop {
        while i < ivs.len() && ivs[i].0 <= reach { if best.is_none() || ivs[i].1 > best.unwrap().1 { best = Some(ivs[i]); } i += 1; }
        match best { None => return None, Some(b) => {
            if b.1 <= reach && !(hi <= b.1) { return None; }
            chain.push((b.2, b.3));
            if hi <= b.1 { return Some(chain); }
            reach = b.1; } }
    }
}

// V leaf plan (FABLE_K6 Lemma V, Lean Fast3/NV.lean): all admissible (window, lap) pairs, a covering chain over the virtual windows
// [U, W] of the pairs (laps m of y: [(9m+1)/(9W), (9m+8)/(9U)]), the tail pair.  Lanes: [k, wins(4k), nv, (j,n)*nv, tj, tN, cm, (i,m)*cm].
fn vplan(wn: &[u128], wl: &[(Q, Q)], al: Q, be: Q) -> Result<Vec<u128>, &'static str> {
    if !(al > qi(0)) || be < al { return Err("Vpiece"); }
    let mut vps: Vec<(usize, i128, Q, Q)> = Vec::new();
    for (j, &(p, qq)) in wl.iter().enumerate() {
        let nlo = p.mul(be).sub(q(8, 9)).ceil().max(0); let nhi = qq.mul(al).sub(q(1, 9)).floor();
        if nhi - nlo > 100000 { return Err("Vrange"); }
        let mut n = nlo;
        while n <= nhi {
            let u0 = q(9 * n + 1, 9).div(al); let w0 = q(9 * n + 8, 9).div(be);
            let u = if u0 > p { u0 } else { p }; let w = if w0 < qq { w0 } else { qq };
            if !(u > qi(0) && w > qi(0)) { return Err("Vnonpos"); }
            vps.push((j, n, u, w)); n += 1;
        }
    }
    // tail: best proper pair
    let mut best: Option<(Q, usize, i128)> = None;
    for (i, &(_, _, u, w)) in vps.iter().enumerate() {
        if !(u < w) { continue; }
        let nn = (qi(10).mul(u).sub(qi(8).mul(w))).div(qi(9).mul(w.sub(u))).ceil().max(0);
        let ht = q(9 * nn + 1, 9).div(w);
        if best.is_none() || ht < best.unwrap().0 { best = Some((ht, i, nn)); }
    }
    let (ht, ti, tn) = match best { Some(b) => b, None => return Err("Vnoproper") };
    let uw: Vec<(Q, Q)> = vps.iter().map(|x| (x.2, x.3)).collect();
    let chain = match sweep(&uw, qi(0), al, ht) { Some(c) => c, None => return Err("Vnochain") };
    // used pairs
    let mut used: Vec<usize> = chain.iter().map(|x| x.0).collect(); used.push(ti); used.sort(); used.dedup();
    let newi = |i: usize| used.iter().position(|&x| x == i).unwrap();
    let mut wused: Vec<usize> = used.iter().map(|&i| vps[i].0).collect(); wused.sort(); wused.dedup();
    let neww = |j: usize| wused.iter().position(|&x| x == j).unwrap();
    let mut lanes: Vec<u128> = vec![wused.len() as u128];
    for &j in &wused { for k in 0..4 { lanes.push(wn[4 * j + k]); } }
    lanes.push(used.len() as u128);
    for &i in &used { lanes.push(neww(vps[i].0) as u128); lanes.push(vps[i].1 as u128); }
    lanes.push(newi(ti) as u128); lanes.push(tn as u128); lanes.push(chain.len() as u128);
    for &(i, m) in &chain { lanes.push(newi(i) as u128); lanes.push(m as u128); }
    if lanes.iter().any(|&x| x >= (1u128 << 64)) { eprintln!("FATAL Vhuge: V lane >= 2^64 ({} bits)", 128 - lanes.iter().max().unwrap().leading_zeros()); std::process::exit(9); }
    Ok(lanes)
}

fn scaled_u(x: Q) -> Option<u128> {
    let sc: i128 = 1i128 << 100; if x.d <= 0 || sc % x.d != 0 || x.n < 0 { return None; }
    (x.n as u128).checked_mul((sc / x.d) as u128)
}
fn st_hex(bs: &[(Q, Q)], b: Base) -> Option<String> {
    let mut f: Vec<u128> = vec![0; 5]; f[1] = bs.len() as u128;
    match b { Base::Bd(a, bb) => { f[0] = 0; f[2] = scaled_u(a)?; f[3] = scaled_u(bb)?; } Base::Ub(a) => { f[0] = 1; f[2] = scaled_u(a)?; } Base::No => { f[0] = 2; } }
    for &(l, h) in bs { f.push(scaled_u(l)?); f.push(scaled_u(h)?); }
    let mut w = BitW::new(); for v in &f { w.push128(*v, 128); } w.trim(); Some(w.hex())
}
fn nst_lit(bs: &[(Q, Q)], b: Base) -> Option<String> {
    let mut v: Vec<String> = vec![]; for &(l, h) in bs { v.push(format!("({}, {})", scaled_u(l)?, scaled_u(h)?)); }
    let bl = match b { Base::Bd(a, bb) => format!("(.bd {} {})", scaled_u(a)?, scaled_u(bb)?), Base::Ub(a) => format!("(.ub {})", scaled_u(a)?), Base::No => ".no".into() };
    Some(format!("NSt.node [{}] {}", v.join(", "), bl))
}

fn read_line(c: &mut Ctx) -> Vec<String> { c.nlines += 1; c.it.next().expect("truncated certificate").split_whitespace().map(String::from).collect() }
fn bump(c: &mut Ctx, k: &str) { *c.unsup.entry(k.to_string()).or_insert(0) += 1; }
fn hyp(c: &mut Ctx, kind: &str, bs: &[(Q, Q)], b: Base) -> Seg { bump(c, kind); Seg::Own(Tok { tag: 1, pl: Pl::Hyp(st_hex(bs, b).expect("coordinate not representable")) }) }

fn walk(c: &mut Ctx, y: Vec<(Q, Q, usize)>, b: Base) -> Res {
    let a: usize = y.iter().map(|x| x.2).sum(); let nb = y.len();
    let mut yc: Vec<(Q, Q)> = y.iter().map(|x| (x.0, x.1)).collect();
    for i in 1..nb { if yc[i].0 < yc[i - 1].0 { yc[i].0 = yc[i - 1].0; } }
    let lo_last = yc[nb - 1].0;
    let cc0 = match b { Base::Bd(p, _) | Base::Ub(p) => Some(if p > lo_last { p } else { lo_last }), Base::No => None };
    let bs: Vec<(Q, Q)> = y.iter().flat_map(|&(lo, hi, m)| std::iter::repeat((lo, hi)).take(m)).collect();
    let t = read_line(c);
    let mut segs: Vec<Seg> = vec![]; let mut own_bad = false;
    let own = |tag: i32, pl: Pl| Seg::Own(Tok { tag, pl });
    match t[0].as_str() {
        "S" => {
            let i: usize = t[1].parse().unwrap();
            if i == 0 {
                let (p, qq) = match b { Base::Bd(p, qq) => (p, qq), _ => panic!("S0") };
                let md = p.add(qq).div(qi(2)); segs.push(own(0, Pl::Small(1)));
                let k1 = walk(c, y.clone(), Base::Bd(p, md)); let k2 = walk(c, y, Base::Bd(md, qq)); segs.push(Seg::Child(k1)); segs.push(Seg::Child(k2));
            } else {
                let kk: usize = y[..i - 1].iter().map(|x| x.2).sum(); segs.push(own(0, Pl::Small((kk + 3) as u128)));
                let (lo, hi, m) = y[i - 1]; assert!(m == 1); let md = lo.add(hi).div(qi(2));
                let mut y1 = y.clone(); y1[i - 1] = (lo, md, m); let mut y2 = y.clone(); y2[i - 1] = (md, hi, m);
                let k1 = walk(c, y1, b); let k2 = walk(c, y2, b); segs.push(Seg::Child(k1)); segs.push(Seg::Child(k2));
            }
        }
        "U" => {
            let p = match b { Base::Ub(p) => p, _ => panic!("U") }; let c2 = cc0.unwrap().mul(qi(2));
            segs.push(own(0, Pl::Small(0)));
            let k1 = walk(c, y.clone(), Base::Bd(p, c2)); let k2 = walk(c, y, Base::Ub(c2)); segs.push(Seg::Child(k1)); segs.push(Seg::Child(k2));
        }
        "G" => {
            let (p, qq) = match b { Base::Bd(p, qq) => (p, qq), _ => panic!("G") };
            segs.push(own(0, Pl::Small(2)));
            for r in 1..(8 - a) {
                if r >= 2 { segs.push(own(0, Pl::Small(0))); }
                let mut ny = y.clone(); ny.push((p, qq, r));
                let k = walk(c, ny, if a + r == 7 { Base::No } else { Base::Ub(qq) }); segs.push(Seg::Child(k));
            }
            segs.push(own(5, Pl::Small(0)));
        }
        "T" => { // unary node: split code 15, left child = boxes + (p,q) with base [p, inf), right child = empty state closed by E (tag 6)
            let (p, qq) = match b { Base::Bd(p, qq) => (p, qq), _ => panic!("T") };
            segs.push(own(0, Pl::Small(15)));
            let mut ny = y.clone(); ny.push((p, qq, 1));
            let k = walk(c, ny, Base::Ub(p)); segs.push(Seg::Child(k));
            segs.push(own(6, Pl::Small(0)));
        }
        "E" => segs.push(own(6, Pl::Small(0))),
        "B" => {
            match enc_list(&[t[1].parse().unwrap(), t[2].parse().unwrap()]) {
                Some(bits) => segs.push(own(4, Pl::Bits(bits))),
                None => { segs.push(hyp(c, "Bbig", &bs, b)); own_bad = true; } }
        }
        "F" => {
            let (n1, d1, n2, d2): (u128, u128, u128, u128) = (t[1].parse().unwrap(), t[2].parse().unwrap(), t[3].parse().unwrap(), t[4].parse().unwrap());
            let mut supported = false;
            let mut why = "Fsharp";
            if a < 3 || a > 6 { why = "Flevel"; }
            else if let Some(c0) = cc0 {
                let l = q(n2 as i128, d2 as i128).sub(q(n1 as i128, d1 as i128)); let r = qi(1).div(c0); let m = 7 - a;
                let need = [qi(0), q(2, 9), q(4, 9), q(44, 63), q(102, 63)][m];
                if need.mul(r) <= l { match enc_list(&[n1, d1, n2, d2]) { Some(bits) => { segs.push(own(7, Pl::Bits(bits))); supported = true; } None => why = "Fbig" } }
                else { why = "Flen"; }
            } else { why = "Fnobase"; }
            if !supported { segs.push(hyp(c, why, &bs, b)); own_bad = true; }
        }
        "C" => {
            let mm: u128 = t[1].parse().unwrap();
            match (a >= 3 && a <= 6, matches!(b, Base::Bd(_, _)), enc_list(&[mm])) {
                (true, true, Some(bits)) => segs.push(own(10, Pl::Bits(bits))),
                _ => { segs.push(hyp(c, "Cbad", &bs, b)); own_bad = true; } }
        }
        "R" => {
            let (tn, td): (u128, u128) = (t[1].parse().unwrap(), t[2].parse().unwrap());
            match (a >= 3 && a <= 6, matches!(b, Base::Ub(_)), enc_list(&[tn, td])) {
                (true, true, Some(bits)) => segs.push(own(11, Pl::Bits(bits))),
                _ => { segs.push(hyp(c, "Rbad", &bs, b)); own_bad = true; } }
        }
        "V" => {
            let kw: usize = t[1].parse().unwrap(); let wn: Vec<u128> = t[2..2 + 4 * kw].iter().map(|x| x.parse().unwrap()).collect();
            let wl: Vec<(Q, Q)> = (0..kw).map(|j| (q(wn[4 * j] as i128, wn[4 * j + 1] as i128), q(wn[4 * j + 2] as i128, wn[4 * j + 3] as i128))).collect();
            c.v_leaves += 1;
            let plan = match (a == 5, b) { (true, Base::Bd(_, be)) => vplan(&wn, &wl, cc0.unwrap(), be), _ => Err("Vbad") };
            match plan {
                Ok(lanes) => { c.v_lanes += lanes.len() as u64; if lanes.iter().all(|&x| x < (1u128 << 32)) { segs.push(own(12, Pl::Lanes(lanes.iter().map(|&x| x as u32).collect()))); } else { c.v64_leaves += 1; segs.push(own(15, Pl::Lanes64(lanes.iter().map(|&x| x as u64).collect()))); } }
                Err(why) => { segs.push(hyp(c, why, &bs, b)); own_bad = true; } }
        }
        "M" | "N" => {
            let kw: usize = t[1].parse().unwrap(); let wn: Vec<u128> = t[2..2 + 4 * kw].iter().map(|x| x.parse().unwrap()).collect();
            let wl: Vec<(Q, Q)> = (0..kw).map(|j| (q(wn[4 * j] as i128, wn[4 * j + 1] as i128), q(wn[4 * j + 2] as i128, wn[4 * j + 3] as i128))).collect();
            let (mut tj, mut tn) = (0u128, 0u128);
            let ch = match b {
                Base::Bd(_, c1) => sweep(&wl, fneed(6 - a), cc0.unwrap(), c1),
                _ => {
                    let mut best: Option<(Q, usize, i128)> = None;
                    for (j, &(p, qq)) in wl.iter().enumerate() {
                        if !(p < qq) { continue; }
                        let nn = (qi(10).mul(p).sub(qi(8).mul(qq))).div(qi(9).mul(qq.sub(p))).ceil().max(0);
                        let ht = q(9 * nn + 1, 9).div(qq);
                        if best.is_none() || ht < best.unwrap().0 { best = Some((ht, j, nn)); }
                    }
                    match best { None => None, Some(bb) => { tj = bb.1 as u128; tn = bb.2 as u128; sweep(&wl, qi(0), cc0.unwrap(), bb.0) } }
                }
            };
            c.mn_leaves += 1;
            match ch {
                None => { segs.push(hyp(c, "MNnochain", &bs, b)); own_bad = true; }
                Some(ch) => {
                    let isn = t[0] == "N";
                    // WINPRUNE (default on; WINPRUNE=0 = old behaviour): keep only the windows the chain uses (plus tj for a non-Bd base), re-index (vplan pattern)
                    let (kw, wn, tj, ch) = if std::env::var("WINPRUNE").map(|x| x != "0").unwrap_or(true) {
                        let isbd = matches!(b, Base::Bd(_, _));
                        let mut used: Vec<usize> = ch.iter().map(|x| x.0).collect(); if !isbd { used.push(tj as usize); } used.sort(); used.dedup();
                        let newi = |j: usize| used.iter().position(|&x| x == j).unwrap();
                        let mut wn2: Vec<u128> = Vec::new(); for &j in &used { for k in 0..4 { wn2.push(wn[4 * j + k]); } }
                        let ch2: Vec<(usize, i128)> = ch.iter().map(|&(j, n)| (newi(j), n)).collect();
                        (used.len(), wn2, if isbd { 0u128 } else { newi(tj as usize) as u128 }, ch2)
                    } else { (kw, wn.clone(), tj, ch) };
                    let mut v: Vec<u128> = vec![kw as u128]; v.extend(&wn); v.push(tj); v.push(tn);
                    let mut lanes: Vec<u128> = v.clone(); lanes.push(ch.len() as u128);
                    for &(j, n) in &ch { lanes.push(j as u128); lanes.push(n as u128); }
                    let mut pairs = v.clone(); for &(j, n) in &ch { pairs.push(j as u128); pairs.push(n as u128); }
                    let mn64: bool = std::env::var("MN64").map(|x| x != "0").unwrap_or(true); // MN64=0: old behaviour (inline fallback tags 2/3), for count mode / controls
                    let force64: bool = std::env::var("FORCE64").is_ok(); // test hook: always use the 64-bit reader (tags 16/17)
                    if !force64 && lanes.iter().all(|&x| x < (1u128 << 32)) {
                        segs.push(own(if isn { 9 } else { 8 }, Pl::Lanes(lanes.iter().map(|&x| x as u32).collect())));
                    } else if mn64 {
                        if lanes.iter().any(|&x| x >= (1u128 << 64)) { eprintln!("FATAL MNhuge: M/N lane >= 2^64 ({} bits)", 128 - lanes.iter().max().unwrap().leading_zeros()); std::process::exit(9); }
                        c.mn64_leaves += 1;
                        segs.push(own(if isn { 17 } else { 16 }, Pl::Lanes64(lanes.iter().map(|&x| x as u64).collect())));
                    } else {
                        c.fallback_mn += 1;
                        match enc_list(&pairs) { Some(bits) => segs.push(own(if isn { 3 } else { 2 }, Pl::Bits(bits))), None => { segs.push(hyp(c, "MNbig", &bs, b)); own_bad = true; } }
                    }
                }
            }
        }
        "P" => {
            let di: usize = t[1].parse().unwrap(); let ms: Vec<i128> = t[2..].iter().map(|x| x.parse().unwrap()).collect();
            c.p_leaves += 1;
            let d = c.dsets[di].clone();
            let mut found: Option<(usize, i128, i128)> = None;
            if ms.len() == d.len() && a == 2 && bs.len() == 2 && matches!(b, Base::Bd(_, _)) {
                'outer: for (li, ln) in c.lines.iter().enumerate() {
                    if ln.iter().map(|e| e.0).collect::<Vec<_>>() != d { continue; }
                    let pk: Vec<i128> = ln.iter().map(|e| e.1).collect();
                    let s0 = (ms[0] - pk[0]).div_euclid(d[0]);
                    if (0..d.len()).all(|i| ms[i] - pk[i] == s0 * d[i]) { found = Some((li, 0, s0)); break 'outer; }
                    let s1 = (ms[0] + pk[0] + 1).div_euclid(d[0]);
                    if (0..d.len()).all(|i| ms[i] + pk[i] + 1 == s1 * d[i]) { found = Some((li, 1, s1)); break 'outer; }
                }
            }
            match found {
                Some((li, r, sh)) if sh + 4096 >= 0 && sh + 4096 < (1i128 << 32) => { let tam: i128 = std::env::var("TAMPER_P").ok().and_then(|x| x.parse().ok()).unwrap_or(0); segs.push(own(13, Pl::Lanes(vec![li as u32, r as u32, (sh + 4096 + tam) as u32]))); }
                _ => { segs.push(hyp(c, "Pbad", &bs, b)); own_bad = true; }
            }
        }
        "Q" => {
            let di: usize = t[1].parse().unwrap(); let (tn, td): (i128, i128) = (t[2].parse().unwrap(), t[3].parse().unwrap());
            c.q_leaves += 1;
            let d = c.dsets[di].clone();
            let mut found: Option<usize> = None;
            if a == 2 && bs.len() == 2 && matches!(b, Base::Ub(_)) {
                for (li, ln) in c.lines.iter().enumerate() { if ln.iter().map(|e| e.0).collect::<Vec<_>>() == d && ln.iter().all(|e| e.1 == 0) { found = Some(li); break; } }
            }
            match found {
                Some(li) if tn >= 0 && td > 0 && tn < (1i128 << 32) && td < (1i128 << 32) => { let tq: i128 = std::env::var("TAMPER_Q").ok().and_then(|x| x.parse().ok()).unwrap_or(0); segs.push(own(14, Pl::Lanes(vec![li as u32, (tn + tq * td) as u32, td as u32]))); }
                _ => { segs.push(hyp(c, "Qbad", &bs, b)); own_bad = true; }
            }
        }
        other => { let k: &str = match other { "C" => "C", "V" => "V", "R" => "R", "P" => "P", "Q" => "Q", "X" => "X", _ => "unknown" }; segs.push(hyp(c, k, &bs, b)); own_bad = true; }
    }
    let micro_any = std::env::var("MICROANY").is_ok();
    if (c.micro_tag >= 0 || micro_any) && c.micro_n < c.micro_max && !own_bad && segs.len() == 1 {
        if let Seg::Own(t0) = &segs[0] { if micro_any || t0.tag == c.micro_tag { static SEEN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0); let sk: usize = std::env::var("MICROSKIP").ok().and_then(|x| x.parse().ok()).unwrap_or(0); let sn = SEEN.fetch_add(1, std::sync::atomic::Ordering::Relaxed); if sn >= sk { micro_leaf(c, &bs, b, t0); } } }
    }
    finish(c, segs, own_bad, bs, b)
}

// MICRO mode: a one-token chunk for a leaf (timing of one leaf kind: whole-file CPU of N such chunks minus the same number of E chunks)
fn micro_leaf(c: &mut Ctx, bs: &[(Q, Q)], b: Base, t: &Tok) {
    let rootx = match st_hex(bs, b) { Some(x) => x, None => return };
    let mut pool = BitW::new();
    let pb: BitW = match &t.pl { Pl::Small(v) => small_bits(*v), Pl::Bits(b) => b.clone(),
        Pl::Lanes(l) => { let off = pool.n; let len = 32 * l.len(); for &x in l { pool.push(x as u64, 32); } small_bits(((len as u128) << 24) | off as u128) }
        Pl::Lanes64(l) => { let off = pool.n; let len = 64 * l.len(); for &x in l { pool.push(x, 64); } small_bits(((len as u128) << 24) | off as u128) }
        _ => return };
    let mut tb = BitW::new(); tb.push(t.tag as u64, 8); tb.push(pb.n as u64, 24); tb.append(&pb); tb.push(1, 1);
    write!(c.micro, "theorem mk_{} : chunkChk8 tblL5 \u{27e8}{}, [], {}, {}\u{27e9} = true := by decide +kernel\n\n", c.micro_n, rootx, tb.hex(), pool.hex()).unwrap();
    c.micro_n += 1;
}

fn finish(c: &mut Ctx, mut segs: Vec<Seg>, own_hyp: bool, bs: Vec<(Q, Q)>, base: Base) -> Res {
    let nown = segs.iter().filter(|s| matches!(s, Seg::Own(_))).count();
    let size = |s: &Seg| match s { Seg::Child(r) => if r.cut { 1 } else { r.toks.len() }, Seg::Own(_) => 1, Seg::Detached(_) => 0 };
    let mut total: usize = segs.iter().map(|s| size(s)).sum();
    while total > c.limit {
        let mut bi: Option<usize> = None; let mut bv = 1usize;
        for (i, s) in segs.iter().enumerate() { if let Seg::Child(r) = s { if !r.cut && r.toks.len() > bv { bv = r.toks.len(); bi = Some(i); } } }
        match bi { Some(i) => { if let Seg::Child(r) = &mut segs[i] { r.cut = true; total -= bv - 1; } } None => break }
    }
    let mut toks: Vec<Tok> = Vec::with_capacity(total); let mut deep = nown; let mut nodes = 1u64; let mut hyp = own_hyp;
    for s in segs {
        match s {
            Seg::Own(t) => toks.push(t),
            Seg::Detached(r) => { deep += r.deep; let st = (r.bs.clone(), r.base); let _ = emit_chunk(c, r, st); }
            Seg::Child(r) => {
                deep += r.deep;
                if r.cut { let st = (r.bs.clone(), r.base); let id = emit_chunk(c, r, st); toks.push(Tok { tag: 1, pl: Pl::Hole(id) }); }
                else { nodes += r.nodes; hyp |= r.bad; toks.extend(r.toks); }
            }
        }
    }
    let cut = total >= c.limit / 2;
    Res { toks, bad: hyp, badsub: hyp, deep, nodes, cut, bs, base }
}

// every chunk is emitted with its `ck_` check (the kernel work); `a_` (soundness) only for chunks whose whole subtree is supported ("full")
fn emit_chunk(c: &mut Ctx, r: Res, st: (Vec<(Q, Q)>, Base)) -> usize {
    let id = c.recs.len();
    let ntok = r.toks.len(); c.maxchunk = c.maxchunk.max(ntok);
    let mut holes: Vec<(Option<usize>, String)> = vec![]; // (chunk id, state hex)
    for t in &r.toks { match &t.pl { Pl::Hole(g) => holes.push((Some(*g), c.recs[*g].st.clone())), Pl::Hyp(h) => holes.push((None, h.clone())), _ => {} } }
    let full = !r.bad && holes.iter().all(|(g, _)| g.map_or(false, |g| c.recs[g].full));
    let rootx = st_hex(&st.0, st.1).expect("coordinate not representable");
    for (g, _) in &holes { if let Some(g) = g { c.recs[*g].parent = Some(id); } }
    let mut tb = BitW::new(); let mut pool = BitW::new(); let mut hi = 0usize;
    for t in &r.toks {
        let pb: BitW = match &t.pl {
            Pl::Small(v) => small_bits(*v),
            Pl::Bits(b) => b.clone(),
            Pl::Hole(_) | Pl::Hyp(_) => { let li = hi; hi += 1; small_bits(li as u128) }
            Pl::Lanes(l) => {
                let off = pool.n; let len = 32 * l.len();
                assert!(off < (1 << 24) && len < (1 << 24), "pool too large");
                for &x in l { pool.push(x as u64, 32); }
                small_bits(((len as u128) << 24) | off as u128)
            }
            Pl::Lanes64(l) => {
                let off = pool.n; let len = 64 * l.len();
                assert!(off < (1 << 24) && len < (1 << 24), "pool too large");
                for &x in l { pool.push(x, 64); }
                small_bits(((len as u128) << 24) | off as u128)
            }
        };
        assert!(pb.n < (1 << 24));
        tb.push(t.tag as u64, 8); tb.push(pb.n as u64, 24); tb.append(&pb);
        *c.hist.entry(t.tag).or_insert(0) += 1;
    }
    tb.push(1, 1);
    let holes_hex: Vec<String> = holes.iter().map(|(_, h)| h.clone()).collect();
    let mut text = format!("theorem ck_{id} : chunkChk8 tblL5 \u{27e8}{root}, [{h}], {t}, {p}\u{27e9} = true := by decide +kernel\n\n",
        id = id, root = rootx, h = holes_hex.join(", "), t = tb.hex(), p = pool.hex());
    let mut nst = String::new(); let mut atext = String::new();
    if full {
        let tup = if holes.is_empty() { "trivial".to_string() } else { format!("\u{27e8}{}, trivial\u{27e9}", holes.iter().map(|(g, _)| format!("a_{}", g.unwrap())).collect::<Vec<_>>().join(", ")) };
        if c.split { write!(atext, "theorem a_{id} : PSem6 tblL5 ({root}) := chunk8_sound tblL5 _ ck_{id} {tup}\n\n", id = id, root = rootx, tup = tup).unwrap(); }
        else { write!(text, "theorem a_{id} : PSem6 tblL5 ({root}) := chunk8_sound tblL5 _ ck_{id} {tup}\n\n", id = id, root = rootx, tup = tup).unwrap(); }
        nst = nst_lit(&st.0, st.1).expect("coordinate not representable");
        c.nfull += 1; c.full_tok += ntok as u64; c.full_nodes += r.nodes;
    }
    c.nchunks_hyp += holes.iter().filter(|(g, _)| g.is_none()).count() as u64;
    c.tok_total += ntok as u64; c.nodes_total += r.nodes;
    let mut th: BTreeMap<i32, u32> = BTreeMap::new(); for t in &r.toks { *th.entry(t.tag).or_insert(0) += 1; }
    let tags = th.iter().map(|(k, v)| format!("{}:{}", k, v)).collect::<Vec<_>>().join(",");
    c.recs.push(CRec { tags, full, st: rootx, nst, file: c.fcount, parent: None, ntok, nodes: r.nodes });
    c.cur.push(COut { id, text, atext, holes: if full { holes.iter().filter_map(|(g, _)| *g).collect() } else { vec![] } }); c.cur_tok += ntok;
    if (c.filech > 0 && c.cur.len() >= c.filech) || (c.filech == 0 && c.cur_tok >= c.filemin) { close_file(c); }
    id
}

fn write_file(c: &Ctx, f: &FOut) { if std::env::var("COUNTONLY").is_ok() { return; }
    let mut imps: std::collections::BTreeSet<usize> = Default::default();
    if !c.split { for ch in &f.chunks { for &h in &ch.holes { let hf = c.recs[h].file; if hf != f.idx { imps.insert(hf); } } } }
    let mut s = String::new();
    s += "import LRSpectrumFull.Delta5.N7.P3.MN64\n";
    for i in &imps { writeln!(s, "import LRSpectrumFull.Delta5.K6.Fast3.Gen8.{}_{}", c.prefix, i).unwrap(); }
    write!(s, "\nset_option Elab.async false\nset_option linter.all false\nset_option maxRecDepth 100000\n\nopen Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2 Delta5.K6.Fast3\n\nnamespace Delta5.K6.Fast3.Gen8.{}\n\n", c.prefix).unwrap();
    for ch in &f.chunks { s += &ch.text; }
    writeln!(s, "end Delta5.K6.Fast3.Gen8.{}", c.prefix).unwrap();
    std::fs::write(format!("{}.tmp/{}_{}.lean", c.outdir, c.prefix, f.idx), s).unwrap();
}
fn stash_asm(c: &mut Ctx, f: &FOut) {
    if !c.split { return; }
    let mut deps: std::collections::BTreeSet<usize> = Default::default(); let mut t = String::new();
    for ch in &f.chunks { t += &ch.atext; for &h in &ch.holes { let hf = c.recs[h].file; if hf != f.idx { deps.insert(hf); } } }
    c.asm.push((f.idx, t, deps));
}
fn close_file(c: &mut Ctx) {
    let ch = std::mem::take(&mut c.cur); let f = FOut { idx: c.fcount, chunks: ch, ntok: c.cur_tok };
    c.fcount += 1; c.cur_tok = 0;
    if let Some(p) = c.pending.take() { stash_asm(c, &p); write_file(c, &p); c.files_written.push((p.idx, p.ntok, p.chunks.len())); }
    c.pending = Some(f);
}
fn finalize_files(c: &mut Ctx) {
    if !c.cur.is_empty() {
        if c.filech == 0 && c.cur_tok < c.filemin && c.pending.is_some() { // merge the runt into the previous file
            let mut p = c.pending.take().unwrap();
            for ch in &c.cur { c.recs[ch.id].file = p.idx; }
            p.ntok += c.cur_tok; p.chunks.extend(std::mem::take(&mut c.cur)); c.cur_tok = 0; c.pending = Some(p);
        } else { close_file(c); }
    }
    if let Some(p) = c.pending.take() { stash_asm(c, &p); write_file(c, &p); c.files_written.push((p.idx, p.ntok, p.chunks.len())); }
}

fn run(outdir: &str, prefix: &str, limit: usize, filemin: usize, filech: usize) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(format!("{}.tmp", outdir)); std::fs::create_dir_all(format!("{}.tmp", outdir)).map_err(|e| e.to_string())?;
    let it: Box<dyn Iterator<Item = String>> = Box::new(std::io::BufReader::with_capacity(1 << 20, std::io::stdin()).lines().map(|l| l.unwrap()).filter(|l| !l.trim().is_empty()));
    let mut c = Ctx { it, nlines: 0, limit, filemin, filech, recs: vec![], cur: vec![], cur_tok: 0, pending: None, fcount: 0, outdir: outdir.to_string(), prefix: prefix.to_string(),
        micro: String::new(), micro_n: 0, micro_tag: std::env::var("MICRO").ok().and_then(|x| x.split(':').next().and_then(|y| y.parse().ok())).unwrap_or(-1), micro_max: std::env::var("MICRO").ok().and_then(|x| x.split(':').nth(1).and_then(|y| y.parse().ok())).unwrap_or(0), unsup: Default::default(), v_leaves: 0, v_lanes: 0, fallback_mn: 0, mn64_leaves: 0, mn_leaves: 0, maxchunk: 0, hist: Default::default(), tok_total: 0, nodes_total: 0, full_tok: 0, full_nodes: 0, nfull: 0, nchunks_hyp: 0, files_written: vec![], split: std::env::var("SPLIT").map_or(false, |x| x == "1"), asm: vec![], lines: vec![], dsets: vec![], p_leaves: 0, q_leaves: 0, v64_leaves: 0 };
    { let lp = std::env::var("L5LIST").unwrap_or_default();
      if !lp.is_empty() { for line in std::fs::read_to_string(&lp).map_err(|e| e.to_string())?.lines() {
          let w = line.split_whitespace().next().unwrap_or(""); if w.is_empty() || w.starts_with('#') { continue; }
          let es: Vec<(i128, i128)> = w.split(',').map(|e| { let mut t = e.split(':'); (t.next().unwrap().parse().unwrap(), t.next().unwrap().parse().unwrap()) }).collect();
          let d: Vec<i128> = es.iter().map(|e| e.0).collect();
          if !c.dsets.contains(&d) { c.dsets.push(d); }
          c.lines.push(es); } } }
    let h = read_line(&mut c); if h[0] != "H" || (h.len() != 6 && h.len() != 7) { return Err("header".into()); }
    let (z1lo, z1hi, z2lo, z2hi, c0) = (pq(&h[1]), pq(&h[2]), pq(&h[3]), pq(&h[4]), pq(&h[5]));
    let (y, b0) = if h.len() == 6 { (vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1)], Base::Ub(c0)) } else { (vec![(z1lo, z1hi, 1), (z2lo, z2hi, 1), (c0, pq(&h[6]), 1)], Base::Ub(c0)) };
    let root = walk(&mut c, y, b0);
    if c.it.next().is_some() { return Err("trailing tokens".into()); }
    let rst = (root.bs.clone(), root.base); let rnodes = root.nodes; let _ = rnodes;
    let root_id = emit_chunk(&mut c, root, rst);
    finalize_files(&mut c);
    if c.split {
        assert!(c.filech > 0, "SPLIT=1 needs FILECH>0");
        for (idx, t, deps) in &c.asm {
            let mut s = String::from("import LRSpectrumFull.Delta5.N7.P3.MN64\n");
            writeln!(s, "import LRSpectrumFull.Delta5.K6.Fast3.Gen8.{}_{}", prefix, idx).unwrap();
            for d in deps { writeln!(s, "import LRSpectrumFull.Delta5.K6.Fast3.Gen8.{}_A{}", prefix, d).unwrap(); }
            write!(s, "\nset_option Elab.async false\nset_option linter.all false\nset_option maxRecDepth 100000\n\nopen Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2 Delta5.K6.Fast3\n\nnamespace Delta5.K6.Fast3.Gen8.{}\n\n", prefix).unwrap();
            s += t; writeln!(s, "end Delta5.K6.Fast3.Gen8.{}", prefix).unwrap();
            std::fs::write(format!("{}.tmp/{}_A{}.lean", outdir, prefix, idx), s).unwrap();
        }
    }
    // tops: good chunks whose parent chunk is bad (or the root)
    let topmax: usize = std::env::var("TOPMAX").ok().and_then(|x| x.parse().ok()).unwrap_or(400);
    let mut tops: Vec<usize> = vec![];
    for (i, r) in c.recs.iter().enumerate() { if r.full { match r.parent { None => tops.push(i), Some(p) => if !c.recs[p].full { tops.push(i); } } } }
    let ntops = tops.len(); let top_tok: usize = tops.iter().map(|&i| c.recs[i].ntok).sum();
    if !tops.is_empty() {
        let used: Vec<&usize> = tops.iter().take(topmax).collect();
        let mut fs: std::collections::BTreeSet<usize> = Default::default(); for &&i in &used { fs.insert(c.recs[i].file); }
        if c.filech > 0 { for (fi, _, _) in &c.files_written { fs.insert(*fi); } } // chain: the final module imports every chunk module (build order check)
        let mut s = String::from("import LRSpectrumFull.Delta5.N7.P3.MN64\n");
        for f in &fs { if c.split { writeln!(s, "import LRSpectrumFull.Delta5.K6.Fast3.Gen8.{}_A{}", c.prefix, f).unwrap(); } else { writeln!(s, "import LRSpectrumFull.Delta5.K6.Fast3.Gen8.{}_{}", c.prefix, f).unwrap(); } }
        write!(s, "\nset_option Elab.async false\nset_option linter.all false\nset_option maxRecDepth 100000\n\nopen Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2 Delta5.K6.Fast3\n\nnamespace Delta5.K6.Fast3.Gen8.{}\n\n", c.prefix).unwrap();
        for &&i in &used { let r = &c.recs[i];
            write!(s, "theorem fh_{i} : decSt {h} = {n} := by decide +kernel\n\ntheorem final_{i} : TblOK tblL5 → KSem (toK ({n})) := fun hT => Eq.mp (congrArg (fun s => KSem (toK s)) fh_{i}) (a_{i} hT)\n\n", i = i, h = r.st, n = r.nst).unwrap(); }
        writeln!(s, "#print axioms final_{}\n\nend Delta5.K6.Fast3.Gen8.{}", used[used.len() - 1], c.prefix).unwrap();
        std::fs::write(format!("{}.tmp/{}_final.lean", outdir, prefix), s).unwrap();
    }
    if c.micro_n > 0 {
        let hd = format!("import LRSpectrumFull.Delta5.N7.P3.MN64\n\nset_option Elab.async false\nset_option linter.all false\nset_option maxRecDepth 100000\n\nopen Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2 Delta5.K6.Fast3\n\nnamespace Delta5.K6.Fast3.Gen8.M{}_{}\n\n", prefix, c.micro_tag);
        std::fs::write(format!("{}.tmp/{}_micro{}.lean", outdir, prefix, c.micro_tag), format!("{}{}end Delta5.K6.Fast3.Gen8.M{}_{}\n", hd, c.micro, prefix, c.micro_tag)).unwrap();
    }
    let mut man = String::new();
    for (i, r) in c.recs.iter().enumerate() { writeln!(man, "{}\t{}\t{}\t{}\t{}\t{}", i, r.ntok, r.nodes, if r.full { "full" } else { "cond" }, r.file, r.tags).unwrap(); }
    std::fs::write(format!("{}.tmp/{}_manifest.tsv", outdir, prefix), man).unwrap();
    let mut sm = String::new();
    writeln!(sm, "prefix {}\nlines {}\nchunks {} full {} conditional {}\nroot_chunk {} root_full {}", prefix, c.nlines, c.recs.len(), c.nfull, c.recs.len() as u64 - c.nfull, root_id, c.recs[root_id].full).unwrap();
    writeln!(sm, "lean_tokens_total {} lean_tokens_in_full_chunks {} nodes_total {} nodes_in_full_chunks {}", c.tok_total, c.full_tok, c.nodes_total, c.full_nodes).unwrap();
    writeln!(sm, "max_chunk_tokens {} mn_leaves {} mn_fallback_tags23 {} mn64_tags1617 {} hypothesis_holes {}", c.maxchunk, c.mn_leaves, c.fallback_mn, c.mn64_leaves, c.nchunks_hyp).unwrap();
    writeln!(sm, "unsupported_leaf_kinds {:?}\nv_leaves {} v_lanes {} p_leaves {} q_leaves {} table_lines {} v64_leaves {}", c.unsup, c.v_leaves, c.v_lanes, c.p_leaves, c.q_leaves, c.lines.len(), c.v64_leaves).unwrap();
    writeln!(sm, "tag_hist(1=hole incl. hypotheses) {:?}", c.hist).unwrap();
    writeln!(sm, "tops {} top_tokens {} topmax {}", ntops, top_tok, topmax).unwrap();
    writeln!(sm, "files {:?}", c.files_written).unwrap();
    std::fs::write(format!("{}.tmp/{}_summary.txt", outdir, prefix), &sm).unwrap();
    eprint!("{}", sm);
    let _ = std::fs::remove_dir_all(outdir);
    std::fs::rename(format!("{}.tmp", outdir), outdir).map_err(|e| e.to_string())?;
    if std::env::var("STRICT").map_or(false, |x| x == "1") && (!c.unsup.is_empty() || c.nchunks_hyp > 0 || !c.recs[root_id].full) { return Err(format!("STRICT: unsupported {:?}, hypothesis holes {}, root_full {}", c.unsup, c.nchunks_hyp, c.recs[root_id].full)); }
    Ok(())
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 { eprintln!("usage: k6conv5 OUTDIR PREFIX [LIMIT] [FILEMIN] [FILECH]  (FILECH>0: exactly that many chunks per module, FILEMIN ignored; env FILECH is the default)"); std::process::exit(2); }
    let limit: usize = a.get(3).map_or(100, |x| x.parse().unwrap()); let filemin: usize = a.get(4).map_or(20000, |x| x.parse().unwrap());
    let filech: usize = a.get(5).map_or_else(|| std::env::var("FILECH").ok().and_then(|x| x.parse().ok()).unwrap_or(0), |x| x.parse().unwrap());
    let (o, p) = (a[1].clone(), a[2].clone());
    let h = std::thread::Builder::new().stack_size(512 << 20).spawn(move || {
        match std::panic::catch_unwind(|| run(&o, &p, limit, filemin, filech)) {
            Ok(Ok(())) => 0,
            Ok(Err(e)) => { eprintln!("FAILED {}", e); 3 }
            Err(_) => { eprintln!("FAILED panic (overflow or malformed certificate); no output directory written"); 3 }
        }
    }).unwrap();
    let rc = h.join().unwrap(); std::io::stdout().flush().unwrap();
    std::process::exit(rc);
}
