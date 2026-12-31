// m23gen (GEN_M23, 2026-12-27): .qchunk files (wconv with par=... and the hole/n11/close1 lines) -> Lean modules proving, per chunk,
//   run_i : runChunkH (readWitQ3V H U pG) pG fuel toks_i T0_i n = some [T0_child, ...]   (decide +kernel)
//   a_i   : CascOKOn H U -> Good pG (GoalW H) T0_i                                      (chunk_closed, children by name)
// Fails loudly (exit 2) on: a hole without a matching child, a flag-1 close, a lane parameter differing from the global one, an unknown
// hole kind, a malformed token, a hole whose (token) pair is absent from the token stream, a target outside the cover, a module import cycle.
// Nothing here is trusted: every claim is re-checked by the Lean kernel.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

fn die(msg: &str) -> ! { eprintln!("M23GEN FAIL: {}", msg); println!("M23GEN FAIL: {}", msg); std::process::exit(2) }

#[derive(Clone)]
struct Seg { pid: String, from: usize, to: usize }

struct Chunk { cidx: usize, id: u64, nodes: u64, rows: usize, t0: String, toks: Vec<String>, holes: Vec<(char, String)>, n11: u64 }

fn parse_chunk(path: &Path, par: &[u64; 5], pid: &str) -> Chunk {
    let txt = fs::read_to_string(path).unwrap_or_else(|e| die(&format!("read {:?}: {}", path, e)));
    let fname = path.file_name().unwrap().to_string_lossy().to_string();
    let l: Vec<&str> = txt.split('\n').collect();
    let mut it = fname.trim_end_matches(".qchunk").split('_');
    let c = it.next().unwrap(); let fp = it.next().unwrap(); let fid = it.next().unwrap();
    if !c.starts_with('c') { die(&format!("bad chunk file name {}", fname)); }
    let cidx: usize = c[1..].parse().unwrap_or_else(|_| die(&format!("bad index in {}", fname)));
    if fp != pid { die(&format!("chunk file {} belongs to piece {}, expected {}", fname, fp, pid)); }
    let id: u64 = fid.parse().unwrap_or_else(|_| die(&format!("bad id in {}", fname)));
    if !l[0].starts_with("id ") || l[0][3..].trim() != id.to_string() { die(&format!("{}: id line", fname)); }
    if !l[1].starts_with("nodes ") { die(&format!("{}: nodes line", fname)); }
    let nodes: u64 = l[1][6..].trim().parse().unwrap();
    if !l[2].starts_with("par ") { die(&format!("{}: par line", fname)); }
    let pv: Vec<u64> = l[2][4..].split_whitespace().map(|x| x.parse().unwrap_or_else(|_| die("par"))).collect();
    if pv.len() != 5 || pv[..] != par[..] { die(&format!("{}: lane parameters {:?} differ from the global {:?}", fname, pv, par)); }
    if !l[3].starts_with("rows ") { die(&format!("{}: rows line", fname)); }
    let nr: usize = l[3][5..].trim().parse().unwrap();
    if !l[4 + nr].starts_with("T0 0x") || !l[5 + nr].starts_with("toks ") { die(&format!("{}: T0/toks lines", fname)); }
    let t0 = l[4 + nr][3..].trim().to_string();
    let nt: usize = l[5 + nr][5..].trim().parse().unwrap();
    let toks: Vec<String> = l[6 + nr].split_whitespace().map(|x| x.to_string()).collect();
    if toks.len() != nt { die(&format!("{}: token count {} vs header {}", fname, toks.len(), nt)); }
    for t in &toks {
        let ok = if let Some(h) = t.strip_prefix("0x") { !h.is_empty() && h.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) } else { !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) };
        if !ok { die(&format!("{}: malformed token {:?}", fname, t)); }
    }
    let hl = l[7 + nr]; let n11l = l[8 + nr]; let c1l = l[9 + nr];
    if !hl.starts_with("holes ") || !n11l.starts_with("n11 ") || !c1l.starts_with("close1 ") { die(&format!("{}: holes/n11/close1 lines missing (converter without GEN_M23 patch?)", fname)); }
    let mut hp = hl[6..].split_whitespace();
    let nh: usize = hp.next().unwrap().parse().unwrap();
    let mut holes = vec![];
    for h in hp {
        let (k, v) = h.split_at(2);
        match k { "i:" => holes.push(('i', v.to_string())), "c:" => holes.push(('c', v.to_string())), _ => die(&format!("{}: unknown hole kind {:?}", fname, h)) }
    }
    if holes.len() != nh { die(&format!("{}: hole count", fname)); }
    let n11: u64 = n11l[4..].trim().parse().unwrap();
    let c1: u64 = c1l[7..].trim().parse().unwrap();
    if c1 != 0 { die(&format!("{}: {} flag-1 (degenerate) closes; the guarded walker rejects them", fname, c1)); }
    // every listed hole must appear as the token pair `4 <value>` in order (the Lean run re-checks that nothing else is a hole)
    let mut pos = 0usize;
    for (k, v) in &holes {
        let val: String = if *k == 'i' { u128::from_str_radix(v, 16).unwrap().to_string() } else { ((1u128 << 70) + v.parse::<u128>().unwrap()).to_string() };
        let mut found = false;
        while pos + 1 < toks.len() { if toks[pos] == "4" && toks[pos + 1] == val { found = true; pos += 2; break; } pos += 1; }
        if !found { die(&format!("{}: hole {}:{} not found in the token stream", fname, k, v)); }
    }
    Chunk { cidx, id, nodes, rows: nr, t0, toks, holes, n11 }
}

/// self-delimiting packing of the token list into one natural number: per token a 12-bit length then the bits (least significant first); Lean's `unpackToks` decodes.
/// Soundness does not depend on this (the kernel evaluates `runChunkH ... (unpackToks cnt N)`; any list it produces is the list that was checked).
fn pack_tokens(toks: &Vec<String>, fname: &str) -> String {
    let mut bits: Vec<u8> = Vec::new();
    for t in toks {
        let mut tb: Vec<u8> = Vec::new();   // little-endian bits of the token
        if let Some(h) = t.strip_prefix("0x") { for c in h.bytes().rev() { let v = (c as char).to_digit(16).unwrap(); for k in 0..4 { tb.push(((v >> k) & 1) as u8); } } }
        else { let v: u128 = t.parse().unwrap_or_else(|_| die(&format!("{}: decimal token too long for u128: {}", fname, t))); let mut x = v; while x > 0 { tb.push((x & 1) as u8); x >>= 1; } }
        while tb.last() == Some(&0) { tb.pop(); }
        if tb.len() > 4095 { die(&format!("{}: token of {} bits exceeds the 12-bit length field", fname, tb.len())); }
        let l = tb.len(); for k in 0..12 { bits.push(((l >> k) & 1) as u8); }
        bits.extend(tb);
    }
    while bits.len() % 4 != 0 { bits.push(0); }
    let mut hex = String::new();
    for ch in bits.chunks(4).rev() { let v = ch[0] | (ch[1] << 1) | (ch[2] << 2) | (ch[3] << 3); hex.push(std::char::from_digit(v as u32, 16).unwrap()); }
    let h = hex.trim_start_matches('0'); if h.is_empty() { "0x0".to_string() } else { format!("0x{}", h) }
}


/// --asm-profile NAME|LISTTERM|HYPS|CASC|IMPORT (assembly only; default = L26 profile): theorem name, the St list term, hypothesis binders, the cascade proof term, extra import
static ASMP: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();
static HDRMOD: std::sync::OnceLock<String> = std::sync::OnceLock::new();   // --hdrmod MODULE: extra import of the module that defines the header `hdr` (and `hdrok`) when it is not hdrSt6
fn lane_text(par: &[u64; 5], hdr: &str, uu: &str, ns: &str, tag: &str) -> String {
    let hm = HDRMOD.get().map(|m| if m.is_empty() { String::new() } else { format!("import {}\n", m) }).unwrap_or_default();
    format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Core\n{}\n/-! Generated by m23gen: lane parameters {:?} (one set per statement, `{}`), used ids {}. -/\n\nnamespace {}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1\n\ndef pG : Par := mkPar {} {} {} {} {}\ntheorem pfG : PF pG := pf_mk {} {} {} {} {} (by decide +kernel)\ntheorem hLG : pG.L = {}.nv + 1 := by decide +kernel\ndef UL : List ℕ := [{}]\n\nend {}\n", hm, par, tag, uu, ns, par[0], par[1], par[2], par[3], par[4], par[0], par[1], par[2], par[3], par[4], hdr, uu, ns)
}

/// roots file: pid TAB cidx TAB rows TAB T0 (0x...)  -> (pid,cidx) -> (rows, T0)
fn read_roots(path: &str) -> BTreeMap<(String, usize), (usize, String)> {
    let mut m = BTreeMap::new();
    if path.is_empty() { return m; }
    for line in fs::read_to_string(path).unwrap_or_else(|e| die(&format!("roots {}: {}", path, e))).lines() {
        let f: Vec<&str> = line.split('\t').collect(); if f.len() < 4 { continue; }
        m.insert((f[0].to_string(), f[1].parse().unwrap()), (f[2].parse().unwrap(), f[3].to_string()));
    }
    m
}

/// the one-line statement of a cluster theorem (literals inline, so that the job and the assembly state exactly the same proposition)
fn stmt_text(tag: &str, hdr: &str, ext: &Vec<String>, root: &str) -> String {
    let mut conj = String::new();
    for l in ext { conj.push_str(&format!("Good pG (GoalW {}) (nat_lit {}) ∧ ", hdr, l)); }
    conj.push_str("True");
    format!("abbrev Stmt_{} : Prop := CascOKOn {} UL → ({}) → Good pG (GoalW {}) (nat_lit {})", tag, hdr, conj, hdr, root)
}

/// assembly of the statement `St 6 L26` from the cluster statements.  stmt files: stmt-<tag>.tsv = tag TAB rootpid TAB rootcidx TAB rows TAB rootT0 TAB ext (pid:cidx,..) TAB stmt text.
fn assemble_main(out: &str, roots_file: &str, stmt_dir: &str, par: &[u64; 5], hdr: &str, hdrok: &str, uu: &str) {
    let _ = roots_file;
    let ns = "Delta5.N7acc.M1.Gen";
    struct St { tag: String, rp: String, rc: usize, rows: usize, t0: String, ext: Vec<(String, usize)>, text: String }
    let mut v: Vec<St> = vec![];
    let mut files: Vec<_> = fs::read_dir(stmt_dir).unwrap_or_else(|e| die(&format!("stmts {}: {}", stmt_dir, e))).filter_map(|e| e.ok()).map(|e| e.path()).filter(|p| p.file_name().unwrap().to_string_lossy().starts_with("stmt-")).collect();
    files.sort();
    for f in files {
        let t = fs::read_to_string(&f).unwrap(); let l = t.trim_end_matches('\n');
        let c: Vec<&str> = l.splitn(7, '\t').collect(); if c.len() != 7 { die(&format!("{:?}: malformed stmt file", f)); }
        let ext: Vec<(String, usize)> = c[5].split(',').filter(|x| !x.is_empty() && *x != "-").map(|x| { let q: Vec<&str> = x.split(':').collect(); (q[0].to_string(), q[1].parse().unwrap()) }).collect();
        v.push(St { tag: c[0].to_string(), rp: c[1].to_string(), rc: c[2].parse().unwrap(), rows: c[3].parse().unwrap(), t0: c[4].to_string(), ext, text: c[6].to_string() });
    }
    if v.is_empty() { die("no stmt files"); }
    // every external target must be the root of exactly one cluster; exactly one root (the seed) is nobody's child
    let mut by_root: BTreeMap<(String, usize), usize> = BTreeMap::new();
    for (i, s) in v.iter().enumerate() { if by_root.insert((s.rp.clone(), s.rc), i).is_some() { die("two clusters with the same root"); } }
    let mut used: BTreeSet<(String, usize)> = BTreeSet::new();
    for s in &v { for e in &s.ext { if !by_root.contains_key(e) { die(&format!("cluster {}: external target {}:{} is no cluster root", s.tag, e.0, e.1)); } if !used.insert(e.clone()) { die(&format!("target {}:{} is the child of two clusters", e.0, e.1)); } } }
    let top: Vec<usize> = (0..v.len()).filter(|i| !used.contains(&(v[*i].rp.clone(), v[*i].rc))).collect();
    if top.len() != 1 || v[top[0]].rp != "0000000000000000" || v[top[0]].rc != 0 { die(&format!("the unique parentless cluster must be the seed root, found {}", top.len())); }
    // topological order (children first)
    let mut order: Vec<usize> = vec![]; let mut done = vec![false; v.len()];
    fn visit(i: usize, v: &Vec<St>, by_root: &BTreeMap<(String, usize), usize>, done: &mut Vec<bool>, order: &mut Vec<usize>, depth: usize) {
        if done[i] { return; } if depth > 1000 { die("cluster cycle"); }
        for e in &v[i].ext { visit(by_root[e], v, by_root, done, order, depth + 1); }
        done[i] = true; order.push(i);
    }
    for i in 0..v.len() { visit(i, &v, &by_root, &mut done, &mut order, 0); }
    let mut t = String::new();
    let ai = ASMP.get().map(|x| if x[4].is_empty() { String::new() } else { format!("import {}\n", x[4]) }).unwrap_or_default();
    writeln!(t, "import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Casc\n{}import LRSpectrumFull.Delta5.N7.M1.Gen.Lane\n\nset_option Elab.async false\n\nnamespace {}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 Delta5.N7acc.M1.Casc\n", ai, ns).unwrap();
    writeln!(t, "/-! ASSEMBLY (CI, conditional): `{}` cluster statements, each proved by its own CI job (kernel-checked chunk theorems below it); the statements below are copied verbatim from the job files. -/\n", v.len()).unwrap();
    for s in &v { writeln!(t, "{}", s.text).unwrap(); }
    let ap: Vec<String> = ASMP.get().cloned().unwrap_or_else(|| vec!["St6_L26_of_clusters".into(), "Delta5.K7.L26".into(), "(h208 : Ln208) (h5 : Ln5) (h527 : Ln527)".into(), "cascOK_L26 h208 h5 h527".into(), "".into()]);
    let (a_name, a_list, a_hyps, a_casc) = (&ap[0], &ap[1], &ap[2], &ap[3]);
    writeln!(t, "\ntheorem root_ok : rootOKB {hdr} [] pG (nat_lit {t0}) {rows} = true := by decide +kernel\ntheorem wins_ok : {hdr}.wins = winsOf {al} := by decide +kernel", hdr = hdr, t0 = v[top[0]].t0, rows = v[top[0]].rows, al = a_list).unwrap();
    let hyps: Vec<String> = order.iter().map(|&i| format!("(h_{} : Stmt_{})", v[i].tag, v[i].tag)).collect();
    writeln!(t, "\nset_option maxRecDepth 100000 in\ntheorem {} {}\n    {} : Delta5.K7.St 6 {} := by\n  have hC := {}", a_name, a_hyps, hyps.join("\n    "), a_list, a_casc).unwrap();
    for &i in &order {
        let s = &v[i];
        let mut conj = String::from("trivial");
        for e in s.ext.iter().rev() { conj = format!("g_{}, {}", v[by_root[e]].tag, conj); }
        if s.ext.is_empty() { writeln!(t, "  have g_{} := h_{} hC trivial", s.tag, s.tag).unwrap(); } else { writeln!(t, "  have g_{} := h_{} hC ⟨{}⟩", s.tag, s.tag, conj).unwrap(); }
    }
    let rt = &v[top[0]];
    let _ = hdrok;
    writeln!(t, "  have hgood : Good pG (GoalW {hdr}) (nat_lit {t0}) := g_{tag}\n  exact st_of_root {hdr} (by decide +kernel) pG pfG hLG (nat_lit {t0}) {rows} root_ok hgood {al} wins_ok\n\nend {ns}\n\n#print axioms {ns}.{nm}", hdr = hdr, t0 = rt.t0, tag = rt.tag, rows = rt.rows, ns = ns, al = a_list, nm = a_name).unwrap();
    let base = format!("{}/LRSpectrumFull/Delta5/N7/M1/Gen", out);
    fs::create_dir_all(&base).unwrap();
    fs::write(format!("{}/Lane.lean", base), lane_text(par, hdr, uu, ns, "ASSEMBLY")).unwrap();
    fs::write(format!("{}/Assembly.lean", base), t).unwrap();
    println!("M23GEN ASSEMBLY OK: {} clusters, root {}", v.len(), rt.tag);
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut out = String::new(); let mut par: Option<[u64; 5]> = None; let mut cover: Vec<(String, usize, usize, usize)> = vec![];
    let mut segs: Vec<(Seg, String)> = vec![]; let mut hdr = "hdrSt6".to_string(); let mut hdrok = "hdrOK_St6".to_string(); let mut uu = "2,5,7,8,9".to_string();
    let mut blk = 100usize; let mut closed = false; let mut final_root: Option<String> = None; let mut fuel = 100000u64; let mut tag = "L26".to_string(); let mut pack = true; let mut roots_file = String::new(); let mut cluster_root: Option<String> = None; let mut assemble: Option<String> = None; let mut stmt_dir = String::new();
    let mut i = 1;
    while i < a.len() {
        let k = a[i].as_str();
        let nx = |i: usize| -> String { if i + 1 >= a.len() { die(&format!("missing value for {}", k)) } a[i + 1].clone() };
        match k {
            "--out" => { out = nx(i); i += 2 }
            "--par" => { let v: Vec<u64> = nx(i).split(',').map(|x| x.parse().unwrap()).collect(); if v.len() != 5 { die("--par needs 5 numbers") } par = Some([v[0], v[1], v[2], v[3], v[4]]); i += 2 }
            "--cover" => { for line in fs::read_to_string(nx(i)).unwrap().lines() { let f: Vec<&str> = line.split('\t').collect(); if f.len() >= 4 { cover.push((f[0].to_string(), f[1].parse().unwrap(), f[2].parse().unwrap(), f[3].parse().unwrap())); } } i += 2 }
            "--seg" => { let v = nx(i); let f: Vec<&str> = v.splitn(4, ':').collect(); if f.len() != 4 { die("--seg pid:from:to:dir") } segs.push((Seg { pid: f[0].to_string(), from: f[1].parse().unwrap(), to: f[2].parse().unwrap() }, f[3].to_string())); i += 2 }
            "--hdr" => { hdr = nx(i); i += 2 }
            "--hdrok" => { hdrok = nx(i); i += 2 }
            "--asm-profile" => { let v: Vec<String> = nx(i).split('|').map(|x| x.to_string()).collect(); if v.len() != 5 { die("--asm-profile NAME|LIST|HYPS|CASC|IMPORT") } let _ = ASMP.set(v); i += 2 }
            "--hdrmod" => { let _ = HDRMOD.set(nx(i)); i += 2 }
            "--u" => { uu = nx(i); i += 2 }
            "--block" => { blk = nx(i).parse().unwrap(); i += 2 }
            "--closed" => { closed = true; i += 1 }
            "--nopack" => { pack = false; i += 1 }
            "--final" => { final_root = Some(nx(i)); i += 2 }
            "--fuel" => { fuel = nx(i).parse().unwrap(); i += 2 }
            "--tag" => { tag = nx(i); i += 2 }
            "--roots" => { roots_file = nx(i); i += 2 }
            "--cluster-root" => { cluster_root = Some(nx(i)); i += 2 }
            "--assemble" => { assemble = Some(nx(i)); i += 2 }
            "--stmts" => { stmt_dir = nx(i); i += 2 }
            _ => die(&format!("unknown argument {}", k)),
        }
    }
    let par = par.unwrap_or_else(|| die("--par required"));
    if assemble.is_some() { if out.is_empty() || stmt_dir.is_empty() { die("--assemble needs --out and --stmts"); } assemble_main(&out, &roots_file, &stmt_dir, &par, &hdr, &hdrok, &uu); return; }
    let roots = read_roots(&roots_file);
    if out.is_empty() || segs.is_empty() { die("--out and at least one --seg required"); }
    // cover: the full list of segments of the forest (default: exactly the generated ones). Every piece's segments must tile [0, nch).
    if cover.is_empty() { for (s, _) in &segs { cover.push((s.pid.clone(), s.from, s.to, s.to)); } }
    let mut bypid: BTreeMap<String, Vec<(usize, usize, usize)>> = BTreeMap::new();
    for (p, f, t, n) in &cover { bypid.entry(p.clone()).or_default().push((*f, *t, *n)); }
    for (p, v) in bypid.iter_mut() { v.sort(); let mut e = 0; for (f, t, _n) in v.iter() { if *f != e { die(&format!("cover of piece {} has a gap/overlap at {}", p, e)) } e = *t; } }
    // generated segments must be among the cover
    for (s, _) in &segs { if !cover.iter().any(|(p, f, t, _)| *p == s.pid && *f == s.from && *t == s.to) { die(&format!("segment {}:{}:{} is not in the cover", s.pid, s.from, s.to)); } }
    let seg_of = |pid: &str, cidx: usize| -> Option<(usize, usize)> { bypid.get(pid).and_then(|v| v.iter().find(|(f, t, _)| cidx >= *f && cidx < *t).map(|(f, t, _)| (*f, *t))) };
    let modname = |pid: &str, cidx: usize| -> String { let (f, _t) = seg_of(pid, cidx).unwrap_or_else(|| die(&format!("target piece {} chunk {} is outside the cover", pid, cidx))); format!("P{}.S{}B{}", pid, f, (cidx - f) / blk) };
    let ns = "Delta5.N7acc.M1.Gen";
    // read all chunks
    let mut gen: BTreeMap<(String, usize), Chunk> = BTreeMap::new();
    let mut idmaps: HashMap<String, HashMap<u64, usize>> = HashMap::new();
    for (s, dir) in &segs {
        let im = format!("{}/idmap-{}.tsv", dir, s.pid);
        let txt = fs::read_to_string(&im).unwrap_or_else(|e| die(&format!("idmap {}: {}", im, e)));
        let mut m = HashMap::new(); let mut nlines = 0usize;
        for line in txt.lines() { let f: Vec<&str> = line.split('\t').collect(); let ci: usize = f[0].parse().unwrap(); let id: u64 = f[1].parse().unwrap(); if m.insert(id, ci).is_some() { die(&format!("duplicate chunk id {} in {}", id, im)) } nlines += 1; }
        let want_n = cover.iter().filter(|(p, _, _, _)| *p == s.pid).map(|c| c.3).max().unwrap();
        if nlines != want_n && cover.len() > segs.len() { die(&format!("idmap of {} has {} chunks, the plan says {}", s.pid, nlines, want_n)); }
        idmaps.insert(s.pid.clone(), m);
        let mut files: Vec<_> = fs::read_dir(dir).unwrap().filter_map(|e| e.ok()).map(|e| e.path()).filter(|p| p.extension().map(|x| x == "qchunk").unwrap_or(false)).collect();
        files.sort();
        let mut cnt = 0usize;
        for f in files {
            let c = parse_chunk(&f, &par, &s.pid);
            if c.cidx < s.from || c.cidx >= s.to { die(&format!("chunk {} outside segment {}:{}:{}", c.cidx, s.pid, s.from, s.to)); }
            if let Some(&ci) = idmaps[&s.pid].get(&c.id) { if ci != c.cidx { die(&format!("idmap says id {} is chunk {}, file says {}", c.id, ci, c.cidx)); } } else { die(&format!("chunk id {} missing from idmap", c.id)); }
            if gen.insert((s.pid.clone(), c.cidx), c).is_some() { die("duplicate chunk"); }
            cnt += 1;
        }
        if cnt != s.to - s.from { die(&format!("segment {}:{}:{} has {} chunk files, expected {}", s.pid, s.from, s.to, cnt, s.to - s.from)); }
    }
    // resolve holes
    let resolve = |pid: &str, h: &(char, String)| -> (String, usize) {
        match h.0 {
            'c' => { let id: u64 = h.1.parse().unwrap(); let m = idmaps.get(pid).unwrap_or_else(|| die("no idmap")); let ci = *m.get(&id).unwrap_or_else(|| die(&format!("hole of piece {} to chunk id {} has no child", pid, id))); (pid.to_string(), ci) }
            _ => { if !bypid.contains_key(&h.1) { die(&format!("item hole {} of piece {}: no such piece in the cover", h.1, pid)); } (h.1.clone(), 0) }
        }
    };
    // external targets (holes whose target chunk is not generated by this job): must be declared cluster roots, their T0 literal comes from the roots file
    let mut ext_set: BTreeSet<(String, usize)> = BTreeSet::new();
    for ((p, _ci), c) in &gen { for h in &c.holes { let t = resolve(p, h); if !gen.contains_key(&t) { ext_set.insert(t); } } }
    if closed && !ext_set.is_empty() { die("--closed: external targets exist"); }
    let ext_list: Vec<(String, usize)> = ext_set.iter().cloned().collect();
    let ext_idx: BTreeMap<(String, usize), usize> = ext_list.iter().cloned().enumerate().map(|(i, k)| (k, i)).collect();
    for k in &ext_list { if !roots.contains_key(k) { die(&format!("external target {}:{} is not in the roots file", k.0, k.1)); } }
    // module assembly
    let base = format!("{}/LRSpectrumFull/Delta5/N7/M1/Gen", out);
    let mut mods: BTreeMap<String, Vec<(String, usize)>> = BTreeMap::new();
    for ((p, ci), _c) in &gen { mods.entry(modname(p, *ci)).or_default().push((p.clone(), *ci)); }
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let split = std::env::var("SPLIT").map_or(false, |x| x == "1"); let mut t0all: BTreeMap<String, String> = BTreeMap::new();
    let mut manifest = String::from("module\tpiece\tcidx\tid\tnodes\ttokens\tholes\tn11\n");
    let mut nholes_tot = 0usize; let mut n11_tot = 0u64; let mut item_tot = 0usize; let mut ext_tot = 0usize;
    for (m, list) in &mods {
        let mut text = String::new();
        let mut imports: BTreeSet<String> = BTreeSet::new();
        let mut body = String::new(); let mut body_a = String::new();
        let mut lst = list.clone(); lst.sort_by(|x, y| y.1.cmp(&x.1)); // children (larger index) first
        for (p, ci) in &lst {
            let c = &gen[&(p.clone(), *ci)];
            let mut hs_names: Vec<String> = vec![]; let mut a_names: Vec<String> = vec![];
            for h in &c.holes {
                let (tp, tc) = resolve(p, h);
                if gen.contains_key(&(tp.clone(), tc)) {
                    let tm = modname(&tp, tc);
                    if tp == *p && tm == *m { if tc <= *ci { die(&format!("child {} of chunk {} has a smaller index", tc, ci)); } hs_names.push(format!("T0_{}", tc)); a_names.push(format!("a_{} hC hX", tc)); }
                    else { imports.insert(tm.clone()); hs_names.push(format!("{}.P{}.T0_{}", ns, tp, tc)); a_names.push(format!("{}.P{}.a_{} hC hX", ns, tp, tc)); }
                } else {
                    let n = ext_idx[&(tp.clone(), tc)]; ext_tot += 1;
                    hs_names.push(format!("E_{}_{}", tp, tc)); a_names.push(format!("ex_{} hX", n));
                }
                if h.0 == 'i' { item_tot += 1; }
            }
            nholes_tot += c.holes.len(); n11_tot += c.n11;
            let hsl = hs_names.join(", ");
            writeln!(body, "/-- chunk {} of piece {} (id {}), {} rows, {} tokens, {} nodes, {} holes, {} shifted cuts -/", ci, p, c.id, c.rows, c.toks.len(), c.nodes, c.holes.len(), c.n11).unwrap();
            if split { writeln!(t0all.entry(p.clone()).or_default(), "noncomputable def T0_{} : ℕ := nat_lit {}", ci, c.t0).unwrap(); } else { writeln!(body, "noncomputable def T0_{} : ℕ := nat_lit {}", ci, c.t0).unwrap(); }
            if pack { writeln!(body, "noncomputable def toks_{} : List ℕ := unpackToks {} (nat_lit {})", ci, c.toks.len(), pack_tokens(&c.toks, &format!("chunk {}", ci))).unwrap(); }
            else { let tl: Vec<String> = c.toks.iter().map(|t| format!("nat_lit {}", t)).collect();
            writeln!(body, "noncomputable def toks_{} : List ℕ := [{}]", ci, tl.join(", ")).unwrap(); }
            writeln!(body, "theorem run_{} : runChunkH (readWitQ3V {} UL pG) pG {} toks_{} T0_{} {} = some [{}] := by", ci, hdr, fuel, ci, ci, c.rows, hsl).unwrap();
            writeln!(body, "  decide +kernel").unwrap();
            let mut pr = String::from("goodAll_nil");
            for an in a_names.iter().rev() { pr = format!("goodAll_cons ({}) ({})", an, pr); }
            writeln!(if split { &mut body_a } else { &mut body }, "theorem a_{} (hC : CascOKOn {} UL) (hX : ExtAll) : Good pG (GoalW {}) T0_{} :=\n  chunk_closed {} {} UL hC pG pfG hLG {} toks_{} T0_{} {} _ run_{} ({})\n", ci, hdr, hdr, ci, hdr, hdrok, fuel, ci, ci, c.rows, ci, pr).unwrap();
            writeln!(manifest, "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}", m, p, ci, c.id, c.nodes, c.toks.len(), c.holes.len(), c.n11).unwrap();
        }
        let pid0 = &list[0].0;
        let hdr_txt = format!("\n/-! Generated by m23gen (GEN_M23): module {}, chunks of piece {}. Nothing here is trusted: the kernel re-checks every `decide +kernel`. -/\n\nset_option Elab.async false\n\nnamespace {}.P{}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 {}\n", m, pid0, ns, pid0, ns);
        if !split {
            writeln!(text, "import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Ext").unwrap();
            for im in &imports { writeln!(text, "import LRSpectrumFull.Delta5.N7.M1.Gen.{}", im).unwrap(); }
            writeln!(text, "{}", hdr_txt).unwrap();
            text.push_str(&body);
            writeln!(text, "end {}.P{}", ns, pid0).unwrap();
            let fpath = format!("{}/{}.lean", base, m.replace('.', "/"));
            fs::create_dir_all(Path::new(&fpath).parent().unwrap()).unwrap();
            fs::write(&fpath, text).unwrap();
            deps.insert(m.clone(), imports);
        } else {
            // SPLIT=1 layout (LAYOUT_ROLLOUT): T0_ defs in one module T0All; the kernel-check theorems run_/toks_ in module <m>R (imports Ext, T0All only: no chain between heavy modules);
            // the cheap a_ theorems in module <m> (the name every consumer imports), which imports <m>R, T0All and the children's modules.
            let mr = format!("{}R", m);
            let mut rt = String::from("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Ext\nimport LRSpectrumFull.Delta5.N7.M1.Gen.T0All\n");
            writeln!(rt, "{}", hdr_txt).unwrap(); rt.push_str(&body); writeln!(rt, "end {}.P{}", ns, pid0).unwrap();
            let rpath = format!("{}/{}.lean", base, mr.replace('.', "/"));
            fs::create_dir_all(Path::new(&rpath).parent().unwrap()).unwrap(); fs::write(&rpath, rt).unwrap();
            writeln!(text, "import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Ext\nimport LRSpectrumFull.Delta5.N7.M1.Gen.T0All\nimport LRSpectrumFull.Delta5.N7.M1.Gen.{}", mr).unwrap();
            for im in &imports { writeln!(text, "import LRSpectrumFull.Delta5.N7.M1.Gen.{}", im).unwrap(); }
            writeln!(text, "{}", hdr_txt).unwrap(); text.push_str(&body_a); writeln!(text, "end {}.P{}", ns, pid0).unwrap();
            let fpath = format!("{}/{}.lean", base, m.replace('.', "/"));
            fs::create_dir_all(Path::new(&fpath).parent().unwrap()).unwrap(); fs::write(&fpath, text).unwrap();
            let mut da = imports.clone(); da.insert(mr.clone()); da.insert("T0All".to_string());
            deps.insert(m.clone(), da);
            deps.insert(mr, ["T0All".to_string()].into_iter().collect());
        }
    }
    if split {
        let mut t = String::from("import Mathlib\n\nset_option Elab.async false\n\n/-! Generated by m23gen (SPLIT=1): the T0 table literals of every chunk of the job. -/\n\n");
        for (p, d) in &t0all { writeln!(t, "namespace {}.P{}\n{}\nend {}.P{}\n", ns, p, d, ns, p).unwrap(); }
        fs::write(format!("{}/T0All.lean", base), t).unwrap(); deps.insert("T0All".to_string(), BTreeSet::new());
    }
    // module order: dependency (Kahn), loud on a cycle
    let mut indeg: BTreeMap<String, usize> = BTreeMap::new();
    let mut rev: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (m, d) in &deps { let internal: Vec<&String> = d.iter().filter(|x| deps.contains_key(*x)).collect(); indeg.insert(m.clone(), internal.len()); for x in internal { rev.entry(x.clone()).or_default().push(m.clone()); } }
    let mut ready: Vec<String> = indeg.iter().filter(|(_, v)| **v == 0).map(|(k, _)| k.clone()).collect(); let mut order = vec![];
    while let Some(m) = ready.pop() { order.push(m.clone()); if let Some(rs) = rev.get(&m) { for r in rs { let e = indeg.get_mut(r).unwrap(); *e -= 1; if *e == 0 { ready.push(r.clone()); } } } }
    if order.len() != deps.len() { die("import cycle between generated modules"); }
    let mut ml = String::new(); for m in &order { writeln!(ml, "LRSpectrumFull.Delta5.N7.M1.Gen.{}", m).unwrap(); }
    fs::write(format!("{}/modules.list", out), ml).unwrap();
    fs::write(format!("{}/manifest.tsv", out), manifest).unwrap();
    // external segment dependencies (job DAG)
    let mut ext = String::new();
    for (m, d) in &deps { for x in d { if !deps.contains_key(x) { writeln!(ext, "{}\t{}", m, x).unwrap(); } } }
    fs::write(format!("{}/external_imports.tsv", out), ext).unwrap();
    // JobCover: one theorem whose proof mentions every chunk theorem with no incoming hole from this job (so every generated chunk theorem lies below one of them);
    // a single `#print axioms` on it covers the job.
    {
        let mut incoming: BTreeSet<(String, usize)> = BTreeSet::new();
        for ((p, ci), c) in &gen { for h in &c.holes { let (tp, tc) = resolve(p, h); if gen.contains_key(&(tp.clone(), tc)) { incoming.insert((tp, tc)); } } }
        let tops: Vec<(String, usize)> = gen.keys().filter(|k| !incoming.contains(*k)).cloned().collect();
        let mut imp = BTreeSet::new(); let mut names = vec![]; let mut tn = vec![];
        for (p, ci) in &tops { imp.insert(modname(p, *ci)); names.push(format!("{}.P{}.a_{}", ns, p, ci)); tn.push(format!("{}.P{}.T0_{}", ns, p, ci)); }
        let mut t = String::from("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Ext\n");
        for m in &imp { writeln!(t, "import LRSpectrumFull.Delta5.N7.M1.Gen.{}", m).unwrap(); }
        writeln!(t, "\nset_option Elab.async false\n\nnamespace {}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1\n", ns).unwrap();
        let mut pr = String::from("goodAll_nil"); for an in names.iter().rev() { pr = format!("goodAll_cons ({} hC hX) ({})", an, pr); }
        writeln!(t, "/-- every top chunk of the job {} is good ({} tops) -/\ntheorem jobcover_{} (hC : CascOKOn {} UL) (hX : ExtAll) : GoodAll pG (GoalW {}) [{}] :=\n  {}\n\nend {}\n\n#print axioms {}.jobcover_{}", tag, tops.len(), tag, hdr, hdr, tn.join(", "), pr, ns, ns, tag).unwrap();
        fs::write(format!("{}/JobCover_{}.lean", base, tag), t).unwrap();
        println!("M23GEN tops {} of {} chunks", tops.len(), gen.len());
    }
    // Lane module (statement-level constants), Ext module (external cluster roots as hypotheses), cluster theorem
    fs::create_dir_all(&base).unwrap();
    fs::write(format!("{}/Lane.lean", base), lane_text(&par, &hdr, &uu, ns, &tag)).unwrap();
    {
        let mut e = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Lane\n\n/-! Generated by m23gen: the {} external cluster roots of job {} (hypotheses `ExtAll`; discharged by the CI statements of the child clusters). -/\n\nnamespace {}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1\n\n", ext_list.len(), tag, ns);
        for k in &ext_list { writeln!(e, "noncomputable def E_{}_{} : ℕ := nat_lit {}", k.0, k.1, roots[k].1).unwrap(); }
        let mut conj = String::from("True");
        for k in ext_list.iter().rev() { conj = format!("Good pG (GoalW {}) E_{}_{} ∧ {}", hdr, k.0, k.1, conj); }
        writeln!(e, "\ndef ExtAll : Prop := {}\n", conj).unwrap();
        for (n, k) in ext_list.iter().enumerate() { writeln!(e, "theorem ex_{} (h : ExtAll) : Good pG (GoalW {}) E_{}_{} := h{}.1", n, hdr, k.0, k.1, ".2".repeat(n)).unwrap(); }
        writeln!(e, "\nend {}", ns).unwrap();
        fs::write(format!("{}/Ext.lean", base), e).unwrap();
    }
    if let Some(cr) = cluster_root.clone() {
        let f: Vec<&str> = cr.split(':').collect(); let rp = f[0]; let rc: usize = f[1].parse().unwrap();
        let c = gen.get(&(rp.to_string(), rc)).unwrap_or_else(|| die("--cluster-root chunk not generated"));
        if let Some(r) = roots.get(&(rp.to_string(), rc)) { if r.1 != c.t0 || r.0 != c.rows { die(&format!("cluster root {}:{}: T0/rows differ from the roots file", rp, rc)); } }
        let rm = modname(rp, rc);
        let ext_lits: Vec<String> = ext_list.iter().map(|k| roots[k].1.clone()).collect();
        let st = stmt_text(&tag, &hdr, &ext_lits, &c.t0);
        let t = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Gen.{rm}\n\nset_option Elab.async false\n\nnamespace {ns}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1\n\n{st}\n\n/-- the cluster theorem of job {tag}: root chunk {rp}:{rc} is good, modulo the external cluster roots -/\ntheorem cluster_{tag} : Stmt_{tag} := fun hC hX => {ns}.P{rp}.a_{rc} hC hX\n\nend {ns}\n\n#print axioms {ns}.cluster_{tag}\n", rm = rm, ns = ns, st = st, tag = tag, rp = rp, rc = rc);
        fs::write(format!("{}/Cluster_{}.lean", base, tag), t).unwrap();
        let extstr = if ext_list.is_empty() { "-".to_string() } else { ext_list.iter().map(|k| format!("{}:{}", k.0, k.1)).collect::<Vec<_>>().join(",") };
        fs::write(format!("{}/stmt-{}.tsv", out, tag), format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\n", tag, rp, rc, c.rows, c.t0, extstr, st)).unwrap();
    }
    if let Some(root) = final_root.clone().filter(|r| r.starts_with("hyp:")) {
        // test form: the root chunk theorem is a HYPOTHESIS `hgood`; the root table literal is read from the given qchunk file (its lane parameters are checked)
        let path = &root[4..];
        let fname = Path::new(path).file_name().unwrap().to_string_lossy().to_string();
        let pid = fname.split('_').nth(1).unwrap().to_string();
        let c = parse_chunk(Path::new(path), &par, &pid);
        let t = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Casc\nimport LRSpectrumFull.Delta5.N7.M1.Gen.Lane\n\nset_option Elab.async false\n\nnamespace {ns}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 Delta5.N7acc.M1.Casc\n\ndef T0root : ℕ := nat_lit {t0}\n\ntheorem root_ok : rootOKB {hdr} [] pG T0root {n} = true := by decide +kernel\ntheorem wins_ok : {hdr}.wins = winsOf Delta5.K7.L26 := by decide +kernel\n\n/-- the statement `St 6 L26` from the goodness of the root cell (test form: the tree is a hypothesis) -/\ntheorem St6_L26_of_good (hgood : Good pG (GoalW {hdr}) T0root) : Delta5.K7.St 6 Delta5.K7.L26 :=\n  st_of_root {hdr} (by decide +kernel) pG pfG hLG T0root {n} root_ok hgood Delta5.K7.L26 wins_ok\n\n/-- same, with the cascade hypothesis `CascOKOn` discharged from the three St(5) lines (CI theorems `stL_line208`, `stL_line5`, `stL_line527`) -/\ntheorem St6_L26_of_lines_hyp (h208 : Ln208) (h5 : Ln5) (h527 : Ln527)\n    (hg : CascOKOn {hdr} UL → Good pG (GoalW {hdr}) T0root) : Delta5.K7.St 6 Delta5.K7.L26 :=\n  St6_L26_of_good (hg (cascOK_L26 h208 h5 h527))\n\nend {ns}\n\n#print axioms {ns}.St6_L26_of_good\n#print axioms {ns}.St6_L26_of_lines_hyp\n", ns = ns, hdr = hdr, t0 = c.t0, n = c.rows);
        fs::write(format!("{}/FinalHyp.lean", base), t).unwrap();
    }
    if let Some(root) = final_root.filter(|r| !r.starts_with("hyp:")) {
        // root = piece:cidx whose start table is the root table of the statement
        let f: Vec<&str> = root.split(':').collect(); let rp = f[0]; let rc: usize = f[1].parse().unwrap();
        let c = gen.get(&(rp.to_string(), rc)).unwrap_or_else(|| die("--final root chunk not generated"));
        let rm = modname(rp, rc);
        let t = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.Casc\nimport LRSpectrumFull.Delta5.N7.M1.Gen.{}\n\nset_option Elab.async false\n\nnamespace {}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 Delta5.N7acc.M1.Casc\n\ntheorem root_ok : rootOKB {} [] pG {}.T0_{} {} = true := by decide +kernel\ntheorem wins_ok : {}.wins = winsOf Delta5.K7.L26 := by decide +kernel\n\n/-- the statement `St 6 L26`, modulo the three St(5) lines (CI theorems `stL_line208`, `stL_line5`, `stL_line527`) -/\ntheorem St6_L26_of_lines (h208 : Ln208) (h5 : Ln5) (h527 : Ln527) : Delta5.K7.St 6 Delta5.K7.L26 :=\n  st_of_root {} (by decide +kernel) pG pfG hLG {}.T0_{} {} root_ok ({}.a_{} (cascOK_L26 h208 h5 h527)) Delta5.K7.L26 wins_ok\n\nend {}\n\n#print axioms {}.St6_L26_of_lines\n", rm, ns, hdr, format!("{}.P{}", ns, rp), rc, c.rows, hdr, hdr, format!("{}.P{}", ns, rp), rc, c.rows, format!("{}.P{}", ns, rp), rc, ns, ns);
        fs::write(format!("{}/Final.lean", base), t).unwrap();
    }
    println!("M23GEN OK: {} chunks, {} modules, {} holes ({} item holes, {} external targets), {} shifted cuts, {} external module imports", gen.len(), mods.len(), nholes_tot, item_tot, ext_tot, n11_tot, deps.values().map(|d| d.iter().filter(|x| !deps.contains_key(*x)).count()).sum::<usize>());
}
