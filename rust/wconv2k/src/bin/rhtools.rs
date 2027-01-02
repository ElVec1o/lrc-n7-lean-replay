// rhtools: RH_DICT glue in Rust (no Python at scale).
//   rhtools evalmk DIR                       : DIR/entries.txt + DIR/par.txt -> DIR/DictEval.lean (reads entries.txt at runtime; prints "j FT n")
//   rhtools mkdict DIR MOD SEED SH           : DIR/entries.txt + DIR/FT.txt + DIR/par.txt -> DIR/MOD.lean  (module RHDict.MOD; one Par per scope, salted literals, shards)
//   rhtools mkmod  MODNAME DICTMOD OUT.lean file.qchunk ...   (env TOKDEF=1 -> tokdef, LINT0=1 -> linter.all false, EXPECT_ROOT=ID)
//        : one Lean module, one theorem per chunk, children first; the root chunk gives `item_good`.
use num_bigint::BigUint;
use num_traits::Num;
use std::collections::HashMap;
use std::fmt::Write as FW;

fn ul_lit() -> String { std::env::var("UL").map(|u| u.split(',').map(|x| x.trim().to_string()).collect::<Vec<_>>().join(", ")).unwrap_or("0, 1, 2, 3, 4, 5, 6".to_string()) } // K2: UL=3,4,5,6 restricts kind-2 witnesses to the lists named
fn read_par(dir: &str) -> Vec<u64> { std::fs::read_to_string(format!("{}/par.txt", dir)).unwrap().split_whitespace().map(|x| x.parse().unwrap()).collect() }

fn evalmk(dir: &str) {
    let p = read_par(dir);
    let s = format!(r#"import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRHdr
import LRSpectrumFull.Delta5.N7.M1.M1A
/-! RH_DICT: prints "j FT nfs" for each dictionary entry with the VERIFIED reader (compiled #eval; no kernel).  Entries are read from entries.txt at run time. -/
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1
def PAR : Par := mkPar {} {} {} {} {}
def UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]
#eval show IO Unit from do
  let txt ← IO.FS.readFile "{}/entries.txt"
  for line in txt.splitOn "\n" do
    let ws := (line.splitOn " ").filter (fun w => !w.isEmpty)
    match ws with
    | [] => pure ()
    | j :: rest =>
      let wt := rest.map String.toNat!
      match readWitQ3V hdrSt7R UL PAR wt with
      | some (FT, n, _) => IO.println s!"{{j}} {{FT}} {{n}}"
      | none => IO.println s!"{{j}} FAIL 0"
"#, p[0], p[1], p[2], p[3], p[4], dir);
    std::fs::write(format!("{}/DictEval.lean", dir), s.replace("def UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]", &format!("def UL : List ℕ := [{}]", ul_lit()))).unwrap();
}

fn mkdict(dir: &str, md: &str, seed: u64, sh: usize) {
    let p = read_par(dir);
    let mut ent: HashMap<usize, Vec<String>> = HashMap::new();
    for l in std::fs::read_to_string(format!("{}/entries.txt", dir)).unwrap().lines() { let f: Vec<&str> = l.split_whitespace().collect(); if f.is_empty() { continue; } ent.insert(f[0].parse().unwrap(), f[1..].iter().map(|s| s.to_string()).collect()); }
    let mut ft: HashMap<usize, (BigUint, u64)> = HashMap::new();
    for l in std::fs::read_to_string(format!("{}/FT.txt", dir)).unwrap().lines() {
        let f: Vec<&str> = l.split_whitespace().collect();
        if f.len() == 3 { if f[1] == "FAIL" { eprintln!("FT FAIL for entry {}", f[0]); std::process::exit(4); } ft.insert(f[0].parse().unwrap(), (BigUint::from_str_radix(f[1], 10).unwrap(), f[2].parse().unwrap())); }
    }
    let nent = ent.len();
    for j in 0..nent { if !ft.contains_key(&j) { eprintln!("missing FT for entry {}", j); std::process::exit(4); } }
    let lit = |j: usize| -> (String, String) {
        let (f, n) = &ft[&j]; let s: BigUint = (f << 64usize) | BigUint::from((seed << 32) | j as u64);
        (format!("[{}] (nat_lit 0x{:x}) {}", ent[&j].join(", "), s, n), format!("[{}] (nat_lit 0x{:x}) {}", ent[&j].join(", "), s, n)) };
    let mut defs = String::new(); let mut thms = String::new(); let mut cnt = 0usize;
    // subtree = set of (relative index -> global j), relative Braun indexing
    fn inline(js: &Vec<(usize, usize)>, lit: &dyn Fn(usize) -> (String, String)) -> String {
        if js.is_empty() { return "DTW.lf".into(); }
        let l: Vec<(usize, usize)> = js.iter().filter(|(r, _)| r % 2 == 1).map(|&(r, g)| ((r - 1) / 2, g)).collect();
        let r: Vec<(usize, usize)> = js.iter().filter(|(r, _)| *r > 0 && r % 2 == 0).map(|&(r, g)| ((r - 2) / 2, g)).collect();
        let g0 = js.iter().find(|(r, _)| *r == 0).unwrap().1;
        format!("(DTW.nd {} {} {})", inline(&l, lit), lit(g0).0, inline(&r, lit)) }
    fn build(js: &Vec<(usize, usize)>, sh: usize, cnt: &mut usize, defs: &mut String, thms: &mut String, lit: &dyn Fn(usize) -> (String, String)) -> String {
        if js.is_empty() { return "DTW.lf".into(); }
        let i = *cnt; *cnt += 1;
        if js.len() <= sh {
            writeln!(defs, "def Dsh{} : DTW := {}", i, inline(js, lit)).unwrap();
            writeln!(thms, "theorem Dsh{i}_chk : DTW.chk hdrSt7R UL PAR Dsh{i} = true := by decide +kernel").unwrap();
            return format!("Dsh{}", i);
        }
        let l: Vec<(usize, usize)> = js.iter().filter(|(r, _)| r % 2 == 1).map(|&(r, g)| ((r - 1) / 2, g)).collect();
        let r: Vec<(usize, usize)> = js.iter().filter(|(r, _)| *r > 0 && r % 2 == 0).map(|&(r, g)| ((r - 2) / 2, g)).collect();
        let g0 = js.iter().find(|(r, _)| *r == 0).unwrap().1;
        let ln = build(&l, sh, cnt, defs, thms, lit); let rn = build(&r, sh, cnt, defs, thms, lit);
        writeln!(defs, "def Dn{} : DTW := DTW.nd {} {} {}", i, ln, lit(g0).0, rn).unwrap();
        writeln!(thms, "theorem Dn{i}_ent : entChk hdrSt7R UL PAR {} = true := by decide +kernel", lit(g0).0).unwrap();
        writeln!(thms, "theorem Dn{i}_chk : DTW.chk hdrSt7R UL PAR Dn{i} = true := DTW.chk_nd _ _ _ _ _ _ _ _ Dn{i}_ent {} {}", chk_of(&ln), chk_of(&rn)).unwrap();
        format!("Dn{}", i)
    }
    fn chk_of(n: &str) -> String { if n == "DTW.lf" { "(DTW.chk_lf _ _ _)".into() } else { format!("{}_chk", n) } }
    let all: Vec<(usize, usize)> = (0..nent).map(|j| (j, j)).collect();
    let top = build(&all, sh, &mut cnt, &mut defs, &mut thms, &lit);
    let s = format!(r#"import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRHdr
import LRSpectrumFull.Delta5.N7.M1.RH.RH2
/-! RH_DICT: witness dictionary {md}: {nent} entries, ONE Par per scope, salted literals (rule S), Braun tree, shards of <= {sh}. Generated by rhtools mkdict. -/
set_option Elab.async false
set_option linter.all false
namespace RHDict.{md}
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1
def PAR : Par := mkPar {w} {l} {be} {mb} {ib}
def UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]
theorem PAR_pf : PF PAR := pf_mk {w} {l} {be} {mb} {ib} (by decide +kernel)
theorem PAR_L : PAR.L = hdrSt7R.nv + 1 := by decide +kernel
{defs}
def DICT : DTW := {top}
{thms}
theorem DICT_chk : DTW.chk hdrSt7R UL PAR DICT = true := {chk}
end RHDict.{md}
"#, md = md, nent = nent, sh = sh, w = p[0], l = p[1], be = p[2], mb = p[3], ib = p[4], defs = defs, top = top, thms = thms, chk = chk_of(&top).replace("DTW.chk_lf _ _ _", "DTW.chk_lf _ _ _"));
    let s = if top == "DTW.lf" { s } else { s.replace(&format!("{}_chk\n", top), &format!("{}_chk\n", top)) };
    std::fs::write(format!("{}/{}.lean", dir, md), s.replace("def UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]", &format!("def UL : List ℕ := [{}]", ul_lit()))).unwrap();
    println!("entries {} defs {} top {}", nent, cnt, top);
}

struct Chunk { file: String, id: u64, nodes: u64, par: Vec<u64>, nr: usize, t0: String, toks: Vec<String>, holes: Vec<u64>, iholes: u64, hseq: Vec<String>, icells: HashMap<String, String>, stub: bool }
fn parse_chunk(path: &str) -> Chunk {
    let t = std::fs::read_to_string(path).unwrap(); let l: Vec<&str> = t.split('\n').collect();
    let id: u64 = l[0].split_whitespace().nth(1).unwrap().parse().unwrap(); let nodes: u64 = l[1].split_whitespace().nth(1).unwrap().parse().unwrap();
    let par: Vec<u64> = l[2].split_whitespace().skip(1).map(|x| x.parse().unwrap()).collect();
    let nr: usize = l[3].split_whitespace().nth(1).unwrap().parse().unwrap();
    let t0 = l[4 + nr].split_whitespace().nth(1).unwrap().to_string();
    let nt: usize = l[5 + nr].split_whitespace().nth(1).unwrap().parse().unwrap();
    let toks: Vec<String> = l[6 + nr].split_whitespace().map(|x| x.to_string()).collect(); assert_eq!(toks.len(), nt);
    let hl: Vec<&str> = l[7 + nr].split_whitespace().collect(); assert_eq!(hl[0], "holes", "{}: no holes line (old converter?)", path);
    let holes: Vec<u64> = hl[2..].iter().map(|x| x.parse().unwrap()).collect(); assert_eq!(holes.len(), hl[1].parse::<usize>().unwrap());
    let iholes: u64 = l[8 + nr].split_whitespace().nth(1).unwrap().parse().unwrap();
    // K2 lines (optional, after `iholes`): `holeseq n k1 .. kn` (i<item hex> | c<chunk id> | u<unres seq>), `icell key 0xT`, `stub 1`
    let mut hseq: Vec<String> = holes.iter().map(|h| format!("c{}", h)).collect(); let mut icells: HashMap<String, String> = HashMap::new(); let mut stub = false;
    for ln in l.iter().skip(9 + nr) { let w: Vec<&str> = ln.split_whitespace().collect(); if w.is_empty() { continue; }
        match w[0] { "holeseq" => { hseq = w[2..].iter().map(|x| x.to_string()).collect(); assert_eq!(hseq.len(), w[1].parse::<usize>().unwrap()); }
                     "icell" => { icells.insert(w[1].to_string(), w[2].to_string()); }
                     "stub" => { stub = true; } _ => {} } }
    Chunk { file: path.to_string(), id, nodes, par, nr, t0, toks, holes, iholes, hseq, icells, stub }
}

fn fnv64s(x: &str) -> u64 { let mut h: u64 = 0xcbf29ce484222325; for b in x.bytes() { h ^= b as u64; h = h.wrapping_mul(0x100000001b3); } h }
#[derive(Clone)]
enum Hole { Local(u64), Ext(usize) }
struct ExtH { key: String, kind: &'static str, cell: String, parent: u64 }

fn mkmod(args: &[String]) {
    let (md, dm, out) = (&args[0], &args[1], &args[2]); let files = &args[3..];
    let tokdef = std::env::var("TOKDEF").is_ok(); let lint0 = std::env::var("LINT0").is_ok();
    let all: Vec<Chunk> = files.iter().map(|f| parse_chunk(f)).collect();
    let par0 = all[0].par.clone();
    for c in &all { if c.par != par0 { eprintln!("PAR MISMATCH {} {:?} vs {:?}", c.file, c.par, par0); std::process::exit(5); } if c.iholes > 0 && !c.hseq.iter().any(|k| k.starts_with('i') || k.starts_with('u')) { eprintln!("{}: {} item holes without K2 cell lines (old converter): not supported", c.file, c.iholes); std::process::exit(6); } }
    let dpar: Vec<u64> = std::fs::read_to_string(format!("{}/par.txt", std::env::var("DICTDIR").unwrap_or(".".into()))).map(|s| s.split_whitespace().map(|x| x.parse().unwrap()).collect()).unwrap_or(par0.clone());
    if dpar != par0 { eprintln!("PAR MISMATCH dictionary {:?} vs chunks {:?}", dpar, par0); std::process::exit(5); }
    // K2: stub chunks (unexpanded subtrees of a reduced piece) are external holes, like item holes and UNRES cells
    let stubs: HashMap<u64, usize> = all.iter().enumerate().filter(|(_, c)| c.stub).map(|(i, c)| (c.id, i)).collect();
    let cs: Vec<&Chunk> = all.iter().filter(|c| !c.stub).collect();
    let mut by_id: HashMap<u64, usize> = HashMap::new();
    for (i, c) in cs.iter().enumerate() { if by_id.insert(c.id, i).is_some() { eprintln!("duplicate chunk id {} (several pieces in one module?)", c.id); std::process::exit(7); } }
    let mut exts: Vec<ExtH> = vec![]; let mut ext_ix: HashMap<String, usize> = HashMap::new();
    let mut holes_of: Vec<Vec<Hole>> = vec![];
    let mut referenced: HashMap<u64, bool> = HashMap::new();
    for c in &cs {
        let mut hv: Vec<Hole> = vec![];
        for k in &c.hseq {
            let kind = k.as_bytes()[0];
            if kind == b'c' {
                let h: u64 = k[1..].parse().unwrap();
                if by_id.contains_key(&h) { referenced.insert(h, true); hv.push(Hole::Local(h)); }
                else if let Some(&si) = stubs.get(&h) {
                    let key = format!("s{}", h);
                    let ix = *ext_ix.entry(key.clone()).or_insert_with(|| { exts.push(ExtH { key: key.clone(), kind: "stub", cell: all[si].t0.clone(), parent: c.id }); exts.len() - 1 });
                    hv.push(Hole::Ext(ix));
                } else { eprintln!("chunk {} has hole to missing child {}: set not closed", c.id, h); std::process::exit(8); }
            } else {
                let cell = match c.icells.get(k) { Some(x) => x.clone(), None => { eprintln!("chunk {}: no cell for hole {}", c.id, k); std::process::exit(8); } };
                if ext_ix.contains_key(k) { eprintln!("external hole {} occurs twice", k); std::process::exit(8); }
                ext_ix.insert(k.clone(), exts.len()); exts.push(ExtH { key: k.clone(), kind: if kind == b'i' { "item" } else { "unres" }, cell, parent: c.id });
                hv.push(Hole::Ext(exts.len() - 1));
            }
        }
        holes_of.push(hv);
    }
    let ext_mode = !exts.is_empty();
    // READER MODE `RK:<parmod>` (SPLIT_FAST): mixed reader (WLeafRK0 `chunk_closedRK`): kind-0 witnesses inline with the extension digits and the dominance leaf,
    // kind-2 witnesses inline with the verified kind-2 reader; no dictionary. Par/UL live in the module RHE.<parmod>; external holes as in the dictionary mode.
    let rk2 = dm.starts_with("RK2:"); let rk = dm.starts_with("RK:") || rk2;
    // CHUNK_COST: reader mode `RK2:<parmod>:<dictmod>`: as RK, but kind-2 witnesses come from the verified dictionary RHDict.<dictmod> (token j+1), ExtAll projections are one lemma `extAll_mem` instead of one theorem per external cell
    let (parmod, dictmod) = if rk2 { let v: Vec<&str> = dm[4..].split(':').collect(); (v[0].to_string(), v[1].to_string()) } else if rk { (dm[3..].to_string(), String::new()) } else { (String::new(), String::new()) };
    if rk {
        let ps = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.M1D\nimport LRSpectrumFull.Delta5.N7.M1.RH.RH2\nimport LRSpectrumFull.Delta5.N7.{wl}\n/-! RK reader: Par of the item ({nr} chunks), header check hdrOKV. -/\nset_option Elab.async false\nset_option linter.all false\nnamespace RHE.{pm}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1\ndef PAR : Par := mkPar {a} {b} {c} {d} {e}\ndef UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]\ntheorem PAR_pf : PF PAR := pf_mk {a} {b} {c} {d} {e} (by decide +kernel)\ntheorem PAR_L : PAR.L = hdrSt7R.nv + 1 := by decide +kernel\ntheorem HDRV : hdrOKV hdrSt7R PAR = true := by decide +kernel\nend RHE.{pm}\n", nr = cs.len(), pm = parmod, wl = if rk2 { "WLeafRK1" } else { "WLeafRK0" }, a = par0[0], b = par0[1], c = par0[2], d = par0[3], e = par0[4]);
        std::fs::write(format!("{}/{}.lean", std::path::Path::new(out).parent().unwrap().display(), parmod), ps).unwrap();
    }
    if ext_mode && dm == "-" { eprintln!("external holes need the dictionary reader (dm != -)"); std::process::exit(10); }
    let roots: Vec<usize> = (0..cs.len()).filter(|&i| !referenced.contains_key(&cs[i].id)).collect();
    if roots.len() != 1 { eprintln!("expected exactly one root chunk, found {}", roots.len()); std::process::exit(9); }
    let loc = |i: usize| -> Vec<u64> { holes_of[i].iter().filter_map(|h| if let Hole::Local(x) = h { Some(*x) } else { None }).collect() };
    // children first: post-order
    let mut order: Vec<usize> = vec![]; let mut st: Vec<(usize, usize)> = vec![(roots[0], 0)];
    while let Some((i, k)) = st.pop() { let l = loc(i); if k < l.len() { st.push((i, k + 1)); st.push((by_id[&l[k]], 0)); } else { order.push(i); } }
    let nodes: u64 = cs.iter().map(|c| c.nodes).sum(); let totk: usize = cs.iter().map(|c| c.toks.len()).sum();
    let split: usize = std::env::var("SPLIT").ok().map(|x| x.parse().unwrap()).unwrap_or(usize::MAX);
    let ngroups = if split == usize::MAX { 1 } else { (order.len() + split - 1) / split.max(1) }; // (old formula gave 40 modules for a single chunk)
    let mut group_of: HashMap<u64, usize> = HashMap::new();
    for (pos, &i) in order.iter().enumerate() { group_of.insert(cs[i].id, if split == usize::MAX { 0 } else { pos / split }); }
    let rid = cs[roots[0]].id;
    let outdir = std::path::Path::new(out).parent().unwrap().to_path_buf();
    let nmods = if split == usize::MAX { 1 } else { ngroups };
    let mname = |k: usize| -> String { if split == usize::MAX { md.to_string() } else { format!("{}_{}", md, k) } };
    let xname = format!("{}X", md);
    let nm = |k: &str| -> String { k.to_string() };
    let mut mods: Vec<String> = vec![];
    // K2: the external-hypotheses module (cells, ExtAll, projections) and the ledger
    if ext_mode {
        let n = exts.len(); let mut defs = String::new(); let mut projs = String::new();
        for e in &exts { writeln!(defs, "/-- external cell `{}` ({}), parent chunk {} -/\nnoncomputable def EXT_{} : ℕ := nat_lit {}", e.key, e.kind, e.parent, nm(&e.key), e.cell).unwrap(); }
        let conj: Vec<String> = exts.iter().map(|e| format!("Good PAR (GoalW hdrSt7R) EXT_{}", nm(&e.key))).collect();
        let big = n > 64;   // D3 CI: a right-nested conjunction of ~2800 cells fails to elaborate (ExtAll undefined); above 64 cells ExtAll is indexed over the list EXTS (same content: Good of every cell)
        let mut ea = String::new();
        if big { let l: Vec<String> = exts.iter().map(|e| format!("EXT_{}", nm(&e.key))).collect(); writeln!(defs, "noncomputable def EXTS : List ℕ := [{}]", l.join(", ")).unwrap(); ea = String::from("∀ i, i < EXTS.length → Good PAR (GoalW hdrSt7R) (EXTS.getD i 0)"); }
        else { for (i, c) in conj.iter().enumerate() { if i + 1 < n { ea.push_str(&format!("{} ∧ ", c)); } else { ea.push_str(c); } } }
        if big && rk2 { writeln!(projs, "theorem extAll_mem (h : ExtAll) {{T : ℕ}} (hT : T ∈ EXTS) : Good PAR (GoalW hdrSt7R) T := by\n  obtain ⟨i, hi, hiT⟩ := List.getElem_of_mem hT\n  have h2 := h i hi\n  rw [List.getD_eq_getElem _ _ hi, hiT] at h2\n  exact h2").unwrap(); }
        for (i, e) in exts.iter().enumerate() {
            if big && rk2 { break; }
            if big { writeln!(projs, "theorem ext_{} (h : ExtAll) : Good PAR (GoalW hdrSt7R) EXT_{} := h {} (by decide +kernel)", nm(&e.key), nm(&e.key), i).unwrap(); continue; }
            let mut pr = String::from("h"); for _ in 0..i { pr.push_str(".2"); } if i + 1 < n { pr.push_str(".1"); }
            writeln!(projs, "theorem ext_{} (h : ExtAll) : Good PAR (GoalW hdrSt7R) EXT_{} := by\n  unfold ExtAll at h\n  exact {}", nm(&e.key), nm(&e.key), pr).unwrap(); }
        let xs = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.M1D\nimport LRSpectrumFull.Delta5.N7.M1.RH.RH2\n{xim}/-! K2 external hypotheses of {md}: {n} cells ({} item, {} stub, {} UNRES). `ExtAll` is the conjunction of their `Good` statements; every chunk theorem of the module takes `hX : ExtAll`.\n   Item and stub hypotheses are discharged by the closed theorem of the child item/subtree (same Par, same cell literal: see the ledger); UNRES hypotheses are open cells of the stream and are NOT discharged anywhere. -/\nset_option Elab.async false\nset_option linter.all false\nset_option maxRecDepth 100000\nnamespace RHE.{xname}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 {xop}\n\n{defs}\ndef ExtAll : Prop := {ea}\n\n{projs}\nend RHE.{xname}\n",
            exts.iter().filter(|e| e.kind == "item").count(), exts.iter().filter(|e| e.kind == "stub").count(), exts.iter().filter(|e| e.kind == "unres").count(), md = md, n = n, xim = if rk { format!("import RHE.{}\nimport LRSpectrumFull.Delta5.N7.WLeafRK0\n", parmod) } else { format!("import RHDict.{}\n", dm) }, xop = if rk { format!("RHE.{}", parmod) } else { format!("RHDict.{}", dm) }, xname = xname, defs = defs, ea = ea, projs = projs);
        std::fs::write(format!("{}/{}.lean", outdir.display(), xname), xs).unwrap(); mods.push(xname.clone());
        let mut lg = String::from("key\tkind\tcell_fnv64\tcell_hexdigits\tparent_chunk\tdischarged_by\n"); let mut cl = String::new();
        for e in &exts { let by = match e.kind { "item" => format!("closed theorem item_good of item {} (same Par, T0 literal equal)", &e.key[1..]), "stub" => format!("closed theorem of the unexpanded subtree rooted at chunk {}", &e.key[1..]), _ => "NOTHING: open UNRES cell of the stream".to_string() };
            writeln!(lg, "{}\t{}\t{:016x}\t{}\t{}\t{}", e.key, e.kind, fnv64s(&e.cell), e.cell.len() - 2, e.parent, by).unwrap(); writeln!(cl, "{}\t{}", e.key, e.cell).unwrap(); }
        std::fs::write(format!("{}/{}.ledger.tsv", outdir.display(), md), lg).unwrap(); std::fs::write(format!("{}/{}.cells.tsv", outdir.display(), md), cl).unwrap();
    }
    let hxd = if ext_mode { " (hX : ExtAll)" } else { "" }; let hxa = if ext_mode { " hX" } else { "" };
    for k in 0..nmods {
        let mut body = String::new(); let mut deps: Vec<usize> = vec![]; let mut tot = 0usize; let mut nd = 0u64; let mut nch = 0usize;
        for &i in order.iter().filter(|&&i| group_of[&cs[i].id] == k) {
            let c = cs[i]; let n = c.id; tot += c.toks.len(); nd += c.nodes; nch += 1;
            let q = |h: u64| -> String { let g = group_of[&h]; if g == k { String::new() } else { format!("RHE.{}.", mname(g)) } };
            for h in loc(i) { let g = group_of[&h]; if g != k && !deps.contains(&g) { deps.push(g); } }
            let td = if tokdef { format!("tokdef toks{} \"{}\"", n, c.toks.join(" ")) } else { format!("noncomputable def toks{} : List ℕ := [{}]", n, c.toks.iter().map(|t| format!("nat_lit {}", t)).collect::<Vec<_>>().join(", ")) };
            let hs = holes_of[i].iter().map(|h| match h { Hole::Local(h) => format!("{}T0_{}", q(*h), h), Hole::Ext(e) => format!("EXT_{}", nm(&exts[*e].key)) }).collect::<Vec<_>>().join(", ");
            let mut hch = String::from("(fun T hT => by simp at hT)");
            for h in holes_of[i].iter().rev() { hch = match h { Hole::Local(h) => format!("(List.forall_mem_cons.2 ⟨{}good_{} hC{}, {}⟩)", q(*h), h, hxa, hch), Hole::Ext(e) => if rk2 && exts.len() > 64 { format!("(List.forall_mem_cons.2 ⟨extAll_mem hX (T := EXT_{}) (by decide +kernel), {}⟩)", nm(&exts[*e].key), hch) } else { format!("(List.forall_mem_cons.2 ⟨ext_{} hX, {}⟩)", nm(&exts[*e].key), hch) } }; }
            if rk {
                writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL){hxd} : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  chunk_closedRK{v} hdrSt7R hdrOK_St7R UL hC PAR PAR_pf PAR_L {dd}100000 toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr, hxd = hxd, v = if rk2 { "2" } else { "" }, dd = if rk2 { format!("RHDict.{dm}.DICT RHDict.{dm}.DICT_chk ", dm = dictmod) } else { String::new() }).unwrap();
            } else if dm == "-" {
                writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL) : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  chunk_closedRH4 hdrSt7R hdrOK_St7R UL hC PAR PAR_pf PAR_L 100000 toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr).unwrap();
            } else {
                writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL){hxd} : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  chunk_closedRHD hdrSt7R hdrOK_St7R UL hC PAR PAR_pf PAR_L DICT DICT_chk 100000 toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr, hxd = hxd).unwrap(); }
        }
        let last = k + 1 == nmods;
        let imps: String = deps.iter().map(|g| format!("import RHE.{}\n", mname(*g))).collect::<String>() + &(if ext_mode { format!("import RHE.{}\n", xname) } else { String::new() });
        let tail = if last { format!("\n/-- the closed item: `hC` is the named hypothesis{} -/\ntheorem item_good (hC : CascOKOn hdrSt7R UL){hxd} : Good PAR (GoalW hdrSt7R) T0_{rid} := good_{rid} hC{hxa}\n", if ext_mode { ", `hX` the external cells (ledger)" } else { "" }, hxd = hxd, hxa = hxa) } else { String::new() };
        let pa = if last { format!("#print axioms RHE.{}.item_good\n", mname(k)) } else { String::new() };
        let s = format!(r#"import Mathlib
{tk}import LRSpectrumFull.Delta5.N7.M1.M1D
import LRSpectrumFull.Delta5.N7.M1.RH.RH2
{imp}{imps}/-! RH_DICT end-to-end module {mn}: {nch} chunks, {tot} tokens, {nd} nodes (of {nch_all} chunks, {nodes} nodes); reader {dm}. -/
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
{lint}
namespace RHE.{mn}
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 {opn}
{pre}{body}{tail}end RHE.{mn}
{pa}"#, tk = if tokdef { "import LRSpectrumFull.Delta5.N7.M1.RH.TokDef\n" } else { "" }, dm = dm, mn = mname(k), nch = nch, tot = tot, nd = nd, nch_all = cs.len(), nodes = nodes, lint = if lint0 { "set_option linter.all false" } else { "" }, body = body, tail = tail, pa = pa, imps = imps,
          imp = if rk2 { format!("import RHE.{}\nimport LRSpectrumFull.Delta5.N7.WLeafRK1\nimport RHDict.{}\n", parmod, dictmod) } else if rk { format!("import RHE.{}\nimport LRSpectrumFull.Delta5.N7.WLeafRK0\n", parmod) } else if dm == "-" { String::new() } else { format!("import RHDict.{}\n", dm) }, opn = if rk { if ext_mode { format!("RHE.{} RHE.{}", parmod, xname) } else { format!("RHE.{}", parmod) } } else if dm == "-" { String::new() } else if ext_mode { format!("RHDict.{} RHE.{}", dm, xname) } else { format!("RHDict.{}", dm) },
          pre = if rk { String::new() } else if dm == "-" { format!("def PAR : Par := mkPar {} {} {} {} {}\ndef UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]\ntheorem PAR_pf : PF PAR := pf_mk {} {} {} {} {} (by decide +kernel)\ntheorem PAR_L : PAR.L = hdrSt7R.nv + 1 := by decide +kernel\n\n", par0[0], par0[1], par0[2], par0[3], par0[4], par0[0], par0[1], par0[2], par0[3], par0[4]) } else { String::new() });
        let path = if split == usize::MAX { out.to_string() } else { format!("{}/{}.lean", outdir.display(), mname(k)) };
        std::fs::write(&path, s).unwrap(); mods.push(mname(k));
    }
    if ext_mode { println!("chunks {} tokens {} nodes {} root id {} ext {} modules {}", cs.len(), totk, nodes, rid, exts.len(), mods.join(",")); }
    else { println!("chunks {} tokens {} nodes {} root id {} modules {}", cs.len(), totk, nodes, rid, mods.join(",")); }
}


// qstat DIR scopes : reuse of witness groups and Par values over the .qchunk files of DIR in chunk order (cNNN_...), nested prefix scopes by nodes
fn qstat(dir: &str, scopes: &str) {
    use std::collections::{HashSet, BTreeMap};
    let sc: Vec<u64> = scopes.split(',').map(|x| x.parse().unwrap()).collect();
    let mut fs: Vec<(u64, String)> = std::fs::read_dir(dir).unwrap().filter_map(|e| { let n = e.unwrap().file_name().to_string_lossy().to_string(); if !n.ends_with(".qchunk") { return None; } let i: u64 = n[1..].split('_').next().unwrap().parse().unwrap(); Some((i, n)) }).collect();
    fs.sort();
    let mut cum: HashSet<Vec<String>> = HashSet::new(); let mut pars: BTreeMap<String, u64> = BTreeMap::new(); let mut nodes = 0u64; let mut nsc = 0usize;
    let mut wins: Vec<(u64, HashSet<Vec<String>>, BTreeMap<String, u64>)> = sc.iter().map(|&w| (w, HashSet::new(), BTreeMap::new())).collect();
    let mut lems = 0u64; let mut bigtoks = 0u64; let mut lows: HashSet<u64> = HashSet::new(); let mut used = 0u64; let mut stash: Vec<(u64, String)> = vec![];
    let mut prefix_pars: BTreeMap<String, u64> = BTreeMap::new();
    for (_, n) in &fs {
        let t = std::fs::read_to_string(format!("{}/{}", dir, n)).unwrap(); let l: Vec<&str> = t.split('\n').collect();
        let nd: u64 = l[1].split_whitespace().nth(1).unwrap().parse().unwrap(); let par = l[2].to_string();
        let nr: usize = l[3].split_whitespace().nth(1).unwrap().parse().unwrap();
        let toks: Vec<&str> = l[6 + nr].split_whitespace().collect();
        // grammar walk (kind-0 witnesses only; lemma tag 6; leaf flags 0/4/5; tags 2,5,11,4)
        let mut i = 0usize; let mut wits: Vec<Vec<String>> = vec![];
        let nx = |i: &mut usize| -> &str { let v = toks[*i]; *i += 1; v };
        // iterative with explicit stack: state 0 = walk, 1 = loop
        let mut st: Vec<u8> = vec![0];
        while let Some(m) = st.pop() {
            if m == 0 { let tg = nx(&mut i); match tg { "6" => { nx(&mut i); lems += 1; st.push(0); } "4" => { nx(&mut i); } "1" => { let a = i; let kind = nx(&mut i); assert_eq!(kind, "0", "kind != 0"); nx(&mut i); let k: usize = nx(&mut i).parse().unwrap(); nx(&mut i); for _ in 0..k { nx(&mut i); } wits.push(toks[a..i].iter().map(|x| x.to_string()).collect()); st.push(1); } x => panic!("walk tag {} in {}", x, n) } }
            else { let tg = nx(&mut i); match tg { "6" => { nx(&mut i); lems += 1; st.push(1); } "2" => { nx(&mut i); st.push(1); st.push(0); } "5" | "11" => { nx(&mut i); nx(&mut i); st.push(1); } "3" => { let fl = nx(&mut i); match fl { "4" => { nx(&mut i); } "5" | "1" => { nx(&mut i); } "2" => { st.push(0); } x => panic!("flag {}", x) } } x => panic!("loop tag {} in {}", x, n) } }
        }
        assert_eq!(i, toks.len(), "{}: trailing tokens", n);
        for t in &toks { if t.len() > 18 { bigtoks += 1; let h = &t[2..]; let lo = if h.len() > 16 { &h[h.len() - 16..] } else { h }; lows.insert(u64::from_str_radix(lo, 16).unwrap()); } }
        used += wits.len() as u64;
        for w in wits { cum.insert(w.clone()); for x in wins.iter_mut() { x.1.insert(w.clone()); } }
        *pars.entry(par.clone()).or_insert(0) += 1; *prefix_pars.entry(par.clone()).or_insert(0) += 1;
        for x in wins.iter_mut() { *x.2.entry(par.clone()).or_insert(0) += 1; }
        nodes += nd;
        while nsc < sc.len() && nodes >= sc[nsc] { println!("PREFIX nodes {} distinct_witness {} reuse {:.2} distinct_par {}", nodes, cum.len(), used as f64 / cum.len() as f64, prefix_pars.len()); nsc += 1; }
        for x in wins.iter_mut() { if nodes % x.0 < nd && nodes >= x.0 && (nodes - nd) / x.0 != nodes / x.0 { println!("WINDOW size {} ending~{} distinct_witness {} distinct_par {}", x.0, nodes, x.1.len(), x.2.len()); x.1.clear(); x.2.clear(); } }
    }
    println!("TOTAL files {} nodes {} witness uses {} distinct {} reuse {:.2} distinct_par {} lemma tokens {} big tokens {} distinct low64 {}", fs.len(), nodes, used, cum.len(), used as f64 / cum.len().max(1) as f64, pars.len(), lems, bigtoks, lows.len());
    let mut pv: Vec<(&String, &u64)> = pars.iter().collect(); pv.sort_by(|a, b| b.1.cmp(a.1)); for (k, v) in pv.iter().take(8) { println!("  par {} chunks {}", k, v); }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    match a[1].as_str() {
        "evalmk" => evalmk(&a[2]),
        "mkdict" => mkdict(&a[2], &a[3], a[4].parse().unwrap(), a.get(5).map(|x| x.parse().unwrap()).unwrap_or(32)),
        "mkmod" => mkmod(&a[2..]),
        "qstat" => qstat(&a[2], &a[3]),
        _ => { eprintln!("unknown subcommand"); std::process::exit(1); }
    }
}
