// SPDX-License-Identifier: CC-BY-4.0
// kc2.rs : reader mode KC2 of the St7R converter (ROUND7/KC2_PIPE).  Port of FABLE_KC2/kc2.py (`convert`, and the exact reference checker `run2`/`fkBad`/`leafBad`) to Rust.
// Input: the RD token stream of ONE chunk (as written by write_chunk: tags 6 lemma, 4 hole, 1 witness, 2 cut, 3 leaf, 5/11 unsupported, flag 6 = dominance leaf, flag 2 = chain)
// Output: the KC2 token stream (tag in bits 0..2, nonce = running token index in bits 3..34, payload from bit 35), EVERY token carries a nonce.
//   tag 0 LEMMA  payload G + XL*F  (= the RD lemma word without its nonce)
//   tag 1 CUT    payload = the cut row f (facet row of the current witness, marker lane included)
//   tag 2 LEAF   payload = 16-bit fields [k, w, nA, nB, bid, A*(nA), B*(nB), ms reversed(k), (ia,Kdigit)*m reversed, (ib,Kdigit)*m reversed, core Kdigits reversed, val triples reversed]
//   tag 3 HOLE
// Only St7R is supported: Par (88,13,12,54,7), header windows baked into KC2.PAR (WJ/WA/WB).  Everything unsupported (kind != 0 witness, tag 5/11, flags 0/4/5) is an Err starting with "kc2 unsupported".
use num_bigint::BigUint;
use num_traits::{One, Zero};
use std::cell::OnceCell;
use std::rc::Rc;

// Par (W L BE MB IB): runtime selectable among the Pars that have a Lean soundness instance (ROUND7/KC2_PIPE): NARROW = KC2.PAR (88 13 12 54 7, ParFinal), WIDE = KC2.PAR2 (ParWide.lean).  Default NARROW.
pub const NARROW: [usize; 5] = [88, 13, 12, 54, 7];
pub const WIDE: [usize; 5] = [88, 13, 13, 59, 7];
static PARV: std::sync::OnceLock<[usize; 5]> = std::sync::OnceLock::new();
pub fn set_par(p: [usize; 5]) -> Result<(), String> { if p != NARROW && p != WIDE && std::env::var("KC2_PARANY").is_err() { return Err(format!("kc2: Par {:?} has no Lean soundness instance (supported: {:?}, {:?})", p, NARROW, WIDE)); } PARV.set(p).ok(); if *PARV.get().unwrap() != p { return Err("kc2: Par already fixed differently".into()); } Ok(()) }
pub fn par() -> [usize; 5] { *PARV.get_or_init(|| NARROW) }
fn pw() -> usize { par()[0] } fn pl() -> usize { par()[1] } fn pbe() -> usize { par()[2] } fn pmb() -> usize { par()[3] } fn pib() -> usize { par()[4] }
const HN: usize = 7; const HSC: u64 = 9;
pub const WINS: [(i64, i64, i64); 13] = [(1,1,8),(2,1,8),(3,1,8),(4,1,8),(5,-17,-10),(6,-35,-28),(1,10,17),(2,10,17),(3,10,17),(2,-8,-1),(3,-8,-1),(4,-8,-1),(7,-53,-46)];

fn sub(a: &BigUint, b: &BigUint) -> BigUint { if a >= b { a - b } else { BigUint::zero() } }
fn shl(a: &BigUint, s: usize) -> BigUint { a << s }
fn low(a: &BigUint, bits: usize) -> BigUint { a & ((BigUint::one() << bits) - 1u32) }
fn digit(t: &BigUint, rs: usize, i: usize) -> BigUint { low(&(t >> (rs * i)), rs) }
fn u(x: u64) -> BigUint { BigUint::from(x) }
fn to64(x: &BigUint) -> Result<u64, String> { use num_traits::ToPrimitive; x.to_u64().ok_or_else(|| "kc2 unsupported: field does not fit 64 bits".to_string()) }
fn fields16(x: &BigUint) -> Vec<u16> { let mut b = x.to_bytes_le(); if b.len() % 2 == 1 { b.push(0); } b.chunks(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect() }
fn fld(v: &[u16], i: usize) -> u64 { *v.get(i).unwrap_or(&0) as u64 }
fn from_fields(v: &[u64]) -> BigUint { let mut b = Vec::with_capacity(v.len() * 2); for &x in v { b.push((x & 255) as u8); b.push((x >> 8) as u8); } BigUint::from_bytes_le(&b) }

pub struct C {
    pub b: BigUint, pub wl: usize, pub xl: BigUint, pub rs: usize, pub x: BigUint, pub ones: BigUint, pub beta: BigUint, pub bones: BigUint, pub b2ones: BigUint,
    pub hi_g: BigUint, pub hi_n: BigUint, pub hh: BigUint, pub hones: BigUint, pub bm1: BigUint, pub dm: BigUint, pub pb: usize, pub pm: BigUint, pub im: BigUint, pub z: BigUint, pub qlim: BigUint,
}
impl C {
    pub fn new() -> C {
        let (W, L, BE, MB, IB) = (pw(), pl(), pbe(), pmb(), pib()); let b = BigUint::one() << W; let wl = W * L; let xl = BigUint::one() << wl; let rs = W * (L + 1); let x = BigUint::one() << rs;
        let ones = (&xl - 1u32) / (&b - 1u32); let beta = BigUint::one() << BE; let bones = &beta * &ones; let b2ones = &bones * 2u32;
        let hi_g = &ones * (&b - (BigUint::one() << (BE + 1))); let hi_n = &ones * (&b - (BigUint::one() << (W - 6)));
        let hh = BigUint::one() << (W - 1); let hones = &hh * &ones; let bm1 = &b - 1u32; let dm = BigUint::one() << MB; let pb = IB + MB; let pm = BigUint::one() << pb; let im = BigUint::one() << IB;
        let z = &bones + &xl; let qlim = (&beta - 1u32) / 4u32;
        C { b, wl, xl, rs, x, ones, beta, bones, b2ones, hi_g, hi_n, hh, hones, bm1, dm, pb, pm, im, z, qlim }
    }
    fn unit(&self, t: usize) -> BigUint { BigUint::one() << (pw() * t) }
    fn add_i(&self, acc: &BigUint, c: i64, un: &BigUint) -> BigUint { if c >= 0 { acc + un * (c as u64) } else { sub(acc, &(un * ((-c) as u64))) } }
}

// ---------------- RD walk -> events ----------------
pub enum Ev { Lem(BigUint), Wit { bid: u64, k: usize, w: usize, ms: Vec<u64> }, Cut(usize), Ret, Chain, Hole, Leaf6 { s: BigUint } }
fn tag(ts: &[BigUint], i: usize) -> Result<u64, String> { match ts.get(i) { Some(t) => to64(t), None => Err("kc2: token stream ends inside a token".into()) } }
fn walk(ts: &[BigUint], mut i: usize, ev: &mut Vec<Ev>) -> Result<usize, String> {
    loop {
        match tag(ts, i)? {
            6 => { ev.push(Ev::Lem(ts.get(i + 1).ok_or("kc2: lemma word missing")?.clone())); i += 2; }
            4 => { ev.push(Ev::Hole); return Ok(i + 2); }
            1 => {
                let kind = tag(ts, i + 1)?; if kind != 0 { return Err("kc2 unsupported: kind != 0 witness".into()); }
                let bid = tag(ts, i + 2)?; let k = tag(ts, i + 3)? as usize; let w = tag(ts, i + 4)? as usize;
                let mut ms = vec![]; for q in 0..k { ms.push(tag(ts, i + 5 + q)?); }
                ev.push(Ev::Wit { bid, k, w, ms }); return walk_loop(ts, i + 5 + k, ev);
            }
            t => return Err(format!("kc2: walk sees tag {}", t)),
        }
    }
}
fn walk_loop(ts: &[BigUint], mut i: usize, ev: &mut Vec<Ev>) -> Result<usize, String> {
    loop {
        match tag(ts, i)? {
            6 => { ev.push(Ev::Lem(ts.get(i + 1).ok_or("kc2: lemma word missing")?.clone())); i += 2; }
            2 => { let idx = tag(ts, i + 1)? as usize; ev.push(Ev::Cut(idx)); i = walk(ts, i + 2, ev)?; ev.push(Ev::Ret); }
            11 => return Err("kc2 unsupported: tag 11".into()),
            5 => return Err("kc2 unsupported: tag 5 (Farkas cut)".into()),
            3 => {
                let flag = tag(ts, i + 1)?;
                match flag {
                    6 => { ev.push(Ev::Leaf6 { s: ts.get(i + 2).ok_or("kc2: leaf word missing")?.clone() }); return Ok(i + 3); }
                    2 => { ev.push(Ev::Chain); return walk(ts, i + 2, ev); }
                    f => return Err(format!("kc2 unsupported: leaf flag {} (only the dominance leaf, flag 6, and chains)", f)),
                }
            }
            t => return Err(format!("kc2: loop sees tag {}", t)),
        }
    }
}

// ---------------- witness facet rows (port of k0D/jvP/lowQ/upQ) ----------------
struct WitD { bid: u64, k: usize, w: usize, ms: Vec<u64>, nv: usize, digs: OnceCell<Vec<BigUint>> }
fn low_q(c: &C, jj: u64, t: usize, uu: u64) -> BigUint {
    let a = (uu + 1) >> 1; let rho = c.unit(t + 1); let sca = HSC * a;
    let v = if uu % 2 == 1 { sub(&c.bones, &(&rho * sub(&u(sca), &u(1)))) } else { &c.bones + &rho * (sca + 1) };
    sub(&v, &(c.unit(HN + t) * jj))
}
fn up_q(c: &C, jj: u64, t: usize, uu: u64) -> BigUint {
    let a = (uu + 1) >> 1; let rho = c.unit(t + 1);
    let v = if uu % 2 == 1 { sub(&c.bones, &(&rho * (HSC * a.saturating_sub(1) + 1))) } else { &c.bones + &rho * (HSC * a + HSC).saturating_sub(1) };
    sub(&v, &(c.unit(HN + t) * jj))
}
// (jf, vt rows, nv)
fn jv_p(c: &C, bid: u64, k: usize) -> (BigUint, Vec<BigUint>) {
    let cnt = HN - 1 - k;
    if bid > 0 {
        let mut jf = BigUint::zero();
        for q in 0..cnt { let d = (bid >> (2 * q)) & 3; jf += c.unit(k + 1 + q) * (2 * d); }
        let mut rows = vec![];
        for q in 0..cnt { let d = (bid >> (2 * q)) & 3; rows.push(sub(&(&c.bones + c.unit(k + 1 + q) * (HSC * d)), &jf) + &c.xl); }
        (jf, rows)
    } else {
        let mut l = BigUint::zero(); let mut rows = vec![];
        for s in 0..cnt {
            let e = c.unit(HN - s - 1); let l2 = &l * 2u32 + &e * 2u32;
            if s > 0 { rows.push(sub(&(&c.bones + &e * (HSC - 2)), &l) + &c.xl); }
            l = l2;
        }
        (l, rows)
    }
}
fn build_digs(c: &C, wd: &WitD) -> Result<Vec<BigUint>, String> {
    if wd.w >= WINS.len() { return Err("kc2: window index".into()); }
    let (j, a8, b8) = WINS[wd.w]; let jj = HSC * j as u64;
    let (jf, vt) = jv_p(c, wd.bid, wd.k);
    let mut lows = vec![c.add_i(&c.bones, a8, &BigUint::one())]; let mut ups = vec![c.add_i(&c.bones, b8, &BigUint::one())];
    for (t, &m) in wd.ms.iter().enumerate() { lows.push(low_q(c, jj, t, m)); ups.push(up_q(c, jj, t, m)); }
    let jf_p = &c.bones + &jf; let jz = jf.is_zero();
    let mut digs = vt;
    for ia in 0..lows.len() { for ib in 0..ups.len() { if jz && ia == ib { continue; }
        digs.push(sub(&sub(&(&ups[ib] + &c.b2ones), &lows[ia]), &jf_p) + &c.xl); } }
    for d in &digs { if d >= &c.x { return Err("kc2: facet row does not fit a digit".into()); } }
    Ok(digs)
}

pub struct Stats { pub lem: u64, pub cut: u64, pub leaf: u64, pub hole: u64, pub chain: u64, pub valcut: u64, pub pair: u64, pub id: u64, pub vid: u64 }
impl Stats { pub fn new() -> Stats { Stats { lem: 0, cut: 0, leaf: 0, hole: 0, chain: 0, valcut: 0, pair: 0, id: 0, vid: 0 } } }

#[derive(Clone, PartialEq)]
enum Ke { Lem, Cut(usize) }

/// Convert the RD tokens of one chunk to KC2 tokens (no checking).
pub fn convert(c: &C, ts: &[BigUint], st: &mut Stats) -> Result<Vec<BigUint>, String> {
    let mut ev = vec![]; let end = walk(ts, 0, &mut ev)?; if end != ts.len() { return Err(format!("kc2: RD stream has {} tokens, walk consumed {}", ts.len(), end)); }
    let mut out: Vec<BigUint> = vec![];
    let mut kst: Vec<Ke> = vec![];
    let mut wit: Option<Rc<WitD>> = None; let mut cm: u64 = 0;
    let mut frames: Vec<(Vec<Ke>, Option<Rc<WitD>>, u64)> = vec![];
    let push = |out: &mut Vec<BigUint>, tg: u64, payload: &BigUint| { let n = out.len() as u64; out.push(u(tg + 8 * n) + (payload << 35usize)); };
    for e in ev {
        match e {
            Ev::Lem(h) => { let h1 = &h >> 32usize; push(&mut out, 0, &h1); kst.push(Ke::Lem); st.lem += 1; }
            Ev::Wit { bid, k, w, ms } => {
                let cnt = HN - 1 - k; let nv = if bid > 0 { cnt } else { cnt.saturating_sub(1) };
                wit = Some(Rc::new(WitD { bid, k, w, ms, nv, digs: OnceCell::new() })); cm = 0;
            }
            Ev::Cut(idx) => {
                let wd = wit.as_ref().ok_or("kc2: cut without witness")?;
                if wd.digs.get().is_none() { let d = build_digs(c, wd)?; let _ = wd.digs.set(d); }
                let f = wd.digs.get().unwrap().get(idx).ok_or("kc2: cut index beyond the facet table")?.clone();
                push(&mut out, 1, &f);
                let mut k2 = kst.clone(); k2.push(Ke::Cut(idx));
                frames.push((k2, wit.clone(), cm | (1u64 << idx)));   // the f-branch resumes with the witness of the cut; the nf-branch continues with kst/wit/cm unchanged
                st.cut += 1;
            }
            Ev::Ret => { let (a, b, d) = frames.pop().ok_or("kc2: ret without frame")?; kst = a; wit = b; cm = d; }
            Ev::Chain => { st.chain += 1; }
            Ev::Hole => { push(&mut out, 3, &BigUint::zero()); st.hole += 1; }
            Ev::Leaf6 { s } => {
                let wd = wit.as_ref().ok_or("kc2: leaf without witness")?;
                let (bid, k, w) = (wd.bid, wd.k, wd.w); let m = k + 1;
                let sf = fields16(&(&s >> 32usize));          // S = word >> 32 (drop the RD nonce)
                let na = fld(&sf, 0) as usize; let nb = fld(&sf, 1) as usize;
                let a0 = 2usize; let b0 = a0 + na; let mut sa = b0 + nb;        // field cursors
                let lemidx: Vec<usize> = kst.iter().enumerate().filter(|(_, x)| **x == Ke::Lem).map(|(i, _)| i).collect();
                let slot = |s: u64| -> Result<u64, String> { if s == 0 { return Ok(0); } let s = s as usize; if s > lemidx.len() { return Err("kc2: RD slot beyond the lemma stack".into()); } Ok((kst.len() - lemidx[lemidx.len() - s]) as u64) };
                let mut f: Vec<u64> = vec![k as u64, w as u64, na as u64, nb as u64, bid];
                for i in 0..na { f.push(fld(&sf, a0 + i)); } for i in 0..nb { f.push(fld(&sf, b0 + i)); }
                for &x in wd.ms.iter().rev() { f.push(x); }
                let mut ea = vec![]; for _ in 0..m { ea.push((fld(&sf, sa), slot(fld(&sf, sa + 1))?)); sa += 2; }
                let mut eb = vec![]; for _ in 0..m { eb.push((fld(&sf, sa), slot(fld(&sf, sa + 1))?)); sa += 2; }
                let mut ec = vec![]; for _ in 0..(na * nb) { ec.push(slot(fld(&sf, sa))?); sa += 1; }
                let mut ev3: Vec<(u64, u64, u64)> = vec![];
                for i in 0..wd.nv {
                    if (cm >> i) & 1 == 1 {
                        let pos = kst.iter().rposition(|x| *x == Ke::Cut(i)).ok_or("kc2: cut bit without cut entry")?;
                        ev3.push(((kst.len() - pos) as u64, 0, 0)); st.valcut += 1;
                    } else { ev3.push((slot(fld(&sf, sa))?, slot(fld(&sf, sa + 1))?, slot(fld(&sf, sa + 2))?)); sa += 3; }
                }
                for &(x, y) in ea.iter().rev() { f.push(x); f.push(y); }
                for &(x, y) in eb.iter().rev() { f.push(x); f.push(y); }
                for &x in ec.iter().rev() { f.push(x); }
                for &(x, y, z) in ev3.iter().rev() { f.push(x); f.push(y); f.push(z); }
                if f.iter().any(|&v| v >= 65536) { return Err("kc2 unsupported: leaf field does not fit 16 bits".into()); }
                let pay = from_fields(&f); push(&mut out, 2, &pay); st.leaf += 1;
            }
        }
    }
    Ok(out)
}

// ---------------- reference checker (exact port of kc2.py run2 / fkBad / leafBad) ----------------
fn fk_bad(c: &C, st: &mut Stats, t: &BigUint, g: &BigUint, f: &BigUint) -> BigUint {
    let f1 = f >> 2usize; let d = low(&f1, pmb()); let f2 = &f1 >> pmb(); let nn = to64(&low(&f2, 8)).unwrap_or(0) as usize; let f3 = &f2 >> 8usize; let n = low(&f3, c.wl); let mut fp = &f3 >> c.wl;
    let mut q = BigUint::zero();
    for _ in 0..nn { let p = low(&fp, c.pb); q += (&p >> pib()) * digit(t, c.rs, to64(&low(&p, pib())).unwrap() as usize); fp >>= c.pb; }
    st.pair += nn as u64;
    let qt = low(&q, c.wl); let s = low(&(&q >> c.wl), pw()); let sg = &n % &c.bm1; let a1 = &c.beta * &s + &c.hh; let a2 = &c.beta * &d;
    let v = sub(&sub(&(&d * g + sub(&a1, &a2) * &c.ones + &n), &qt), &sg);
    (g & &c.hi_g) | (&n & &c.hi_n) | ((&v & &c.hones) ^ &c.hones) | (&v >> c.wl) | sub(&a2, &a1) | sub(&BigUint::one(), &d) | (low(f, 2) ^ BigUint::one())
}
fn leaf_bad(c: &C, st: &mut Stats, k0: &BigUint, s: &BigUint) -> Result<BigUint, String> {
    let sf = fields16(s);
    let k = fld(&sf, 0) as usize; let w = fld(&sf, 1) as usize; let na = fld(&sf, 2) as usize; let nb = fld(&sf, 3) as usize; let bid = fld(&sf, 4);
    let kk = (k0 << c.rs) + &c.z;
    let a_s = 5usize; let b_s = a_s + na; let mut cur = b_s + nb;
    let m = k + 1; let cnt = (HN - 1).saturating_sub(k);
    let mut bad = u((k + 1).saturating_sub(HN) as u64) | u((w + 1).saturating_sub(WINS.len()) as u64);
    if w >= WINS.len() { return Ok(bad | BigUint::one()); }
    let (j, a8, b8) = WINS[w]; let jj = HSC * j as u64; let c0 = 2 * HSC + 1 + jj;
    let mut jf; let vt_rows: Vec<BigUint>; let nval;
    if bid != 0 {
        jf = BigUint::zero(); let mut rows = vec![BigUint::zero(); cnt];
        for q in (0..cnt).rev() { let d = (bid >> (2 * q)) & 3; jf += (2 * d) * c.unit(k + 1 + q); bad |= u(1u64.saturating_sub(d)); }
        for q in (0..cnt).rev() { let d = (bid >> (2 * q)) & 3; rows[q] = sub(&(&c.z + c.unit(k + 1 + q) * (HSC * d)), &jf); }
        vt_rows = rows; nval = cnt;
    } else {
        let mut l = if cnt == 0 { BigUint::zero() } else { c.unit(HN - 1) * 2u32 }; let mut rows = vec![];
        for s2 in 1..cnt { let e = c.unit(HN - s2 - 1); rows.push(sub(&(&c.z + &e * (HSC - 2)), &l)); l = &l * 2u32 + &e * 2u32; }
        jf = l; vt_rows = rows; nval = cnt.saturating_sub(1);
    }
    let vt: BigUint = vt_rows.iter().enumerate().fold(BigUint::zero(), |a, (q, r)| a + (r << (c.rs * q)));
    let wa = c.add_i(&c.z, a8, &BigUint::one()); let wb = sub(&c.add_i(&c.z, b8, &BigUint::one()), &jf);
    let mut wt = wa + (wb << (c.rs * m));
    for t in (0..k).rev() {
        let uu = fld(&sf, cur); cur += 1; let sa = HSC * ((uu + 1) >> 1);
        let cc = sub(&u((1u64 << pbe()) + 1 + sa), &u(2 * (uu % 2) * sa)); let sh = pw() * (t + 1);
        let lt = sub(&sub(&c.z, &(&c.beta << sh)), &(c.unit(HN + t) * jj)) + (&cc << sh);
        let ut = sub(&(&lt + (u(HSC - 2) << sh)), &jf);
        wt += (&lt << (c.rs * (t + 1))) + (&ut << (c.rs * (m + t + 1)));
        bad |= sub(&u(HSC * uu + c0), &c.qlim);
    }
    let wd = |i: usize| digit(&wt, c.rs, i); let kd = |i: u64| digit(&kk, c.rs, i as usize);
    let asv = |i: usize| fld(&sf, a_s + i) as usize; let bsv = |i: usize| fld(&sf, b_s + i) as usize;
    for a in (0..m).rev() {
        let ia = fld(&sf, cur); let r = kd(fld(&sf, cur + 1)); cur += 2;
        bad |= u((ia as usize + 1).saturating_sub(na) as u64) | ((&r + wd(a)) ^ (wd(asv(ia as usize)) + &c.z)); st.id += 1;
    }
    for b in (0..m).rev() {
        let ib = fld(&sf, cur); let r = kd(fld(&sf, cur + 1)); cur += 2;
        bad |= u((ib as usize + 1).saturating_sub(nb) as u64) | ((&r + wd(m + bsv(ib as usize))) ^ (wd(m + b) + &c.z)); st.id += 1;
    }
    if na * nb > 0 { for q in (0..na * nb).rev() {
        let xa = asv(q / nb); let yb = bsv(q % nb); let r = kd(fld(&sf, cur)); cur += 1;
        bad |= u((xa + 1).saturating_sub(m) as u64) | u((yb + 1).saturating_sub(m) as u64) | ((&r + wd(xa)) ^ (wd(m + yb) + &c.z)); st.id += 1;
    } }
    let z2 = &c.z * 2u32;
    for i in (0..nval).rev() {
        let r1 = kd(fld(&sf, cur)); let r2 = kd(fld(&sf, cur + 1)); let r3 = kd(fld(&sf, cur + 2)); cur += 3;
        bad |= (&r1 + &r2 + &r3) ^ (digit(&vt, c.rs, i) + &z2); st.vid += 1;
    }
    Ok(bad)
}

/// exact reference run of the KC2 machine on one chunk: Ok(Some(hole tables in order)) iff accepted (the caller compares the hole tables with the child T0), Ok(None) if rejected.
pub fn run(c: &C, st: &mut Stats, toks: &[BigUint], t0: &BigUint) -> Result<Option<Vec<BigUint>>, String> {
    let mut t = t0.clone(); let mut k = BigUint::zero(); let mut stk: Vec<(BigUint, BigUint)> = vec![]; let mut hs: Vec<BigUint> = vec![];
    for (n, tok) in toks.iter().enumerate() {
        let tg = to64(&low(tok, 3))?; let s = tok >> 35usize;
        match tg {
            0 => { let g = low(&s, c.wl); if !fk_bad(c, st, &t, &g, &(&s >> c.wl)).is_zero() { return Ok(None); } k = (&k << c.rs) + &g + &c.xl; continue; }
            1 => {
                let f = s.clone(); let fl = low(&f, c.wl);
                let bad = ((&f >> c.wl) ^ BigUint::one()) | (&fl & &c.hi_g) | (sub(&c.b2ones, &fl) & &c.hi_g);
                if !bad.is_zero() { return Ok(None); }
                let tx = &t << c.rs; stk.push((&tx + &f, (&k << c.rs) + &f)); t = tx + sub(&c.b2ones, &fl) + &c.xl; continue;
            }
            2 => { if !leaf_bad(c, st, &k, &s)?.is_zero() { return Ok(None); } }
            3 => { hs.push(t.clone()); }
            _ => return Ok(None),
        }
        match stk.pop() { Some((a, b)) => { t = a; k = b; } None => return Ok(if n == toks.len() - 1 { Some(hs) } else { None }) }
    }
    Ok(None)
}
