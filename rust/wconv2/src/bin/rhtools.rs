// rhtools: RH_DICT glue in Rust (no Python at scale).
//   rhtools evalmk DIR                       : DIR/entries.txt + DIR/par.txt -> DIR/DictEval.lean (reads entries.txt at runtime; prints "j FT n")
//   rhtools mkdict DIR MOD SEED SH           : DIR/entries.txt + DIR/FT.txt + DIR/par.txt -> DIR/MOD.lean  (module RHDict.MOD; one Par per scope, salted literals, shards)
//   rhtools mkmod  MODNAME DICTMOD OUT.lean file.qchunk ...   (env TOKDEF=1 -> tokdef, LINT0=1 -> linter.all false, EXPECT_ROOT=ID, NOPROF=1 -> no profiler options, ASYNC=1 -> keep Lean's default async elaboration (no `set_option Elab.async false` in the chunk modules), HCHNIL=expr -> proof term for the empty hole list)
//        : one Lean module, one theorem per chunk, children first; the root chunk gives `item_good`.
use num_bigint::BigUint;
use num_traits::Num;
use std::collections::HashMap;
use std::fmt::Write as FW;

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
    std::fs::write(format!("{}/DictEval.lean", dir), s).unwrap();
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
    std::fs::write(format!("{}/{}.lean", dir, md), s).unwrap();
    println!("entries {} defs {} top {}", nent, cnt, top);
}

struct Chunk { file: String, id: u64, nodes: u64, par: Vec<u64>, nr: usize, t0: String, toks: Vec<String>, holes: Vec<u64>, iholes: u64, k2: u64, kc2: bool }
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
    // optional trailing line `kind2 N` (number of kind-2 witnesses in the chunk; absent = 0: the converter rejects kind-2 today)
    let k2: u64 = l.get(9 + nr).and_then(|x| { let w: Vec<&str> = x.split_whitespace().collect(); if w.len() == 2 && w[0] == "kind2" { w[1].parse().ok() } else { None } }).unwrap_or(0);
    // optional trailing line `kc2 1` (KC2_PIPE): the token stream is the KC2 stream (converter kc2=1), not the RD stream
    let kc2 = l.iter().skip(9 + nr).any(|x| x.trim() == "kc2 1");
    Chunk { file: path.to_string(), id, nodes, par, nr, t0, toks, holes, iholes, k2, kc2 }
}

fn mkmod(args: &[String]) {
    let (md, dm, out) = (&args[0], &args[1], &args[2]); let files = &args[3..];
    let tokdef = std::env::var("TOKDEF").is_ok(); let lint0 = std::env::var("LINT0").is_ok();
    let cs: Vec<Chunk> = files.iter().map(|f| parse_chunk(f)).collect();
    let par0 = cs[0].par.clone();
    for c in &cs { if c.par != par0 { eprintln!("PAR MISMATCH {} {:?} vs {:?}", c.file, c.par, par0); std::process::exit(5); } if c.iholes > 0 { eprintln!("{}: {} item holes (open subtree): not a closed item", c.file, c.iholes); std::process::exit(6); } }
    let dpar: Vec<u64> = std::fs::read_to_string(format!("{}/par.txt", std::env::var("DICTDIR").unwrap_or(".".into()))).map(|s| s.split_whitespace().map(|x| x.parse().unwrap()).collect()).unwrap_or(par0.clone());
    if dpar != par0 { eprintln!("PAR MISMATCH dictionary {:?} vs chunks {:?}", dpar, par0); std::process::exit(5); }
    let mut by_id: HashMap<u64, usize> = HashMap::new();
    for (i, c) in cs.iter().enumerate() { if by_id.insert(c.id, i).is_some() { eprintln!("duplicate chunk id {} (several pieces in one module?)", c.id); std::process::exit(7); } }
    let mut referenced: HashMap<u64, bool> = HashMap::new();
    for c in &cs { for h in &c.holes { if !by_id.contains_key(h) { eprintln!("chunk {} has hole to missing child {}: set not closed", c.id, h); std::process::exit(8); } referenced.insert(*h, true); } }
    let roots: Vec<usize> = (0..cs.len()).filter(|&i| !referenced.contains_key(&cs[i].id)).collect();
    if roots.len() != 1 { eprintln!("expected exactly one root chunk, found {}", roots.len()); std::process::exit(9); }
    // children first: post-order
    let mut order: Vec<usize> = vec![]; let mut st: Vec<(usize, usize)> = vec![(roots[0], 0)];
    while let Some((i, k)) = st.pop() { if k < cs[i].holes.len() { st.push((i, k + 1)); st.push((by_id[&cs[i].holes[k]], 0)); } else { order.push(i); } }
    let nodes: u64 = cs.iter().map(|c| c.nodes).sum(); let totk: usize = cs.iter().map(|c| c.toks.len()).sum();
    let split: usize = std::env::var("SPLIT").ok().map(|x| x.parse().unwrap()).unwrap_or(usize::MAX);
    let ngroups = order.len().div_ceil(split.max(1)).max(1);   // was (len+split-1)/min(split,len): one EMPTY extra module when split > len (found by the St7R recipe test, adc8 at SPLIT 200)
    let mut group_of: HashMap<u64, usize> = HashMap::new();
    for (pos, &i) in order.iter().enumerate() { group_of.insert(cs[i].id, if split == usize::MAX { 0 } else { pos / split }); }
    let rid = cs[roots[0]].id;
    let outdir = std::path::Path::new(out).parent().unwrap().to_path_buf();
    let nmods = if split == usize::MAX { 1 } else { ngroups };
    let mname = |k: usize| -> String { if split == usize::MAX { md.to_string() } else { format!("{}_{}", md, k) } };
    let mut mods: Vec<String> = vec![];
    // READER MODE `RV:<parmod>` (dm argument): the packed verified reader (WLeafRV12 `chunk_closedRV`, no dictionary); the Par definitions live in the
    // separate module RHE.<parmod> (written here); a chunk with kind-2 witnesses (field k2 > 0) falls back to the R4 reader (`chunk_closedRH4`), sound.
    let rd = dm.starts_with("RD:"); let kc = dm.starts_with("KC:"); let rv = dm.starts_with("RV:") || rd || kc; let kcwide = kc && par0 == vec![88, 13, 13, 59, 7]; let kcthm = if kcwide { "KC2.chunk_closedKC_PAR2'" } else { "KC2.chunk_closedKC_PAR'" }; let rdmod = if kc { if kcwide { "KC2.ParWide" } else { "KC2.ParFinal" } } else if rd { "WLeafRD2" } else { "WLeafRV12" };
    // KC:<parmod> (KC2_PIPE): the lean kernel checker, theorem KC2.chunk_closedKC_PAR' (St7R only: Par 88 13 12 54 7, H = hdrSt7R by rfl); every chunk must carry the KC2 stream
    if kc { if par0 != vec![88, 13, 12, 54, 7] && par0 != vec![88, 13, 13, 59, 7] { eprintln!("KC: Par {:?} is neither 88 13 12 54 7 (KC2.PAR) nor 88 13 13 59 7 (KC2.PAR2)", par0); std::process::exit(10); } }
    for c in &cs { if kc != c.kc2 { eprintln!("{}: reader {} but the chunk file says kc2 {}", c.file, dm, c.kc2); std::process::exit(11); } if kc && c.k2 > 0 { eprintln!("KC: kind-2 chunk {}", c.file); std::process::exit(12); } } let parmod = if rv { dm[3..].to_string() } else { String::new() };
    let mut nk2 = 0usize; let mut nrv = 0usize;
    if rv {
        let ps = format!("import Mathlib\nimport LRSpectrumFull.Delta5.N7.M1.M1D\nimport LRSpectrumFull.Delta5.N7.M1.RH.RH2\nimport LRSpectrumFull.Delta5.N7.{rdm}\n/-! RV/RD reader: Par of the item ({nr} chunks), header check hdrOKV. -/\nset_option Elab.async false\nset_option linter.all false\nnamespace RHE.{pm}\nopen Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1\ndef PAR : Par := mkPar {a} {b} {c} {d} {e}\ndef UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]\ntheorem PAR_pf : PF PAR := pf_mk {a} {b} {c} {d} {e} (by decide +kernel)\ntheorem PAR_L : PAR.L = hdrSt7R.nv + 1 := by decide +kernel\ntheorem HDRV : hdrOKV hdrSt7R PAR = true := by decide +kernel\nend RHE.{pm}\n", nr = cs.len(), pm = parmod, rdm = rdmod, a = par0[0], b = par0[1], c = par0[2], d = par0[3], e = par0[4]);
        std::fs::write(format!("{}/{}.lean", outdir.display(), parmod), ps).unwrap();
    }
    for k in 0..nmods {
        let mut body = String::new(); let mut deps: Vec<usize> = vec![]; let mut tot = 0usize; let mut nd = 0u64; let mut nch = 0usize;
        for &i in order.iter().filter(|&&i| group_of[&cs[i].id] == k) {
            let c = &cs[i]; let n = c.id; tot += c.toks.len(); nd += c.nodes; nch += 1;
            let q = |h: u64| -> String { let g = group_of[&h]; if g == k { String::new() } else { format!("RHE.{}.", mname(g)) } };
            for h in &c.holes { let g = group_of[h]; if g != k && !deps.contains(&g) { deps.push(g); } }
            let td = if tokdef { format!("tokdef toks{} \"{}\"", n, c.toks.join(" ")) } else { format!("noncomputable def toks{} : List ℕ := [{}]", n, c.toks.iter().map(|t| format!("nat_lit {}", t)).collect::<Vec<_>>().join(", ")) };
            let hs = c.holes.iter().map(|h| format!("{}T0_{}", q(*h), h)).collect::<Vec<_>>().join(", ");
            let mut hch = std::env::var("HCHNIL").unwrap_or_else(|_| String::from("(fun T hT => by simp at hT)"));
            for h in c.holes.iter().rev() { hch = format!("(List.forall_mem_cons.2 ⟨{}good_{} hC, {}⟩)", q(*h), h, hch); }
            if rv {
                if kc {
                    nrv += 1;
                    writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL) : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  {kcthm} hdrSt7R hdrOK_St7R rfl UL hC PAR_L toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr, kcthm = kcthm).unwrap();
                    continue;
                }
                let thm = if c.k2 > 0 { nk2 += 1; "chunk_closedRH4" } else { nrv += 1; if rd { "chunk_closedRD" } else { "chunk_closedRV" } };
                writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL) : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  {thm} hdrSt7R hdrOK_St7R UL hC PAR PAR_pf PAR_L 100000 toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr).unwrap();
            } else if dm == "-" {
                writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL) : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  chunk_closedRH4 hdrSt7R hdrOK_St7R UL hC PAR PAR_pf PAR_L 100000 toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr).unwrap();
            } else {
                writeln!(body, "noncomputable def T0_{n} : ℕ := nat_lit {}\n{td}\ntheorem good_{n} (hC : CascOKOn hdrSt7R UL) : Good PAR (GoalW hdrSt7R) T0_{n} :=\n  chunk_closedRHD hdrSt7R hdrOK_St7R UL hC PAR PAR_pf PAR_L DICT DICT_chk 100000 toks{n} T0_{n} {} [{hs}]\n    (by decide +kernel) {hch}\n", c.t0, c.nr).unwrap(); }
        }
        let last = k + 1 == nmods;
        let imps: String = deps.iter().map(|g| format!("import RHE.{}\n", mname(*g))).collect();
        let tail = if last { format!("\n/-- the closed item: `hC` is the named hypothesis -/\ntheorem item_good (hC : CascOKOn hdrSt7R UL) : Good PAR (GoalW hdrSt7R) T0_{rid} := good_{rid} hC\n") } else { String::new() };
        let pa = if last { format!("#print axioms RHE.{}.item_good\n", mname(k)) } else { String::new() };
        let s = format!(r#"import Mathlib
{tk}import LRSpectrumFull.Delta5.N7.M1.M1D
import LRSpectrumFull.Delta5.N7.M1.RH.RH2
{imp}{imps}/-! RH_DICT end-to-end module {mn}: {nch} chunks, {tot} tokens, {nd} nodes (of {nch_all} chunks, {nodes} nodes); reader {dm}. -/
{asy}{prof}{lint}
namespace RHE.{mn}
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1 {opn}
{pre}{body}{tail}end RHE.{mn}
{pa}"#, tk = if tokdef { "import LRSpectrumFull.Delta5.N7.M1.RH.TokDef\n" } else { "" }, asy = if std::env::var("ASYNC").is_ok() { "" } else { "set_option Elab.async false\n" }, dm = dm, mn = mname(k), nch = nch, tot = tot, nd = nd, nch_all = cs.len(), nodes = nodes, prof = if std::env::var("NOPROF").is_ok() { "" } else { "set_option profiler true\nset_option profiler.threshold 1\n" }, lint = if lint0 { "set_option linter.all false" } else { "" }, body = body, tail = tail, pa = pa, imps = imps,
          imp = if rv { format!("import RHE.{}\nimport LRSpectrumFull.Delta5.N7.{}\n", parmod, rdmod) } else if dm == "-" { String::new() } else { format!("import RHDict.{}\n", dm) }, opn = if rv { format!("RHE.{}", parmod) } else if dm == "-" { String::new() } else { format!("RHDict.{}", dm) },
          pre = if rv { String::new() } else if dm == "-" { format!("def PAR : Par := mkPar {} {} {} {} {}\ndef UL : List ℕ := [0, 1, 2, 3, 4, 5, 6]\ntheorem PAR_pf : PF PAR := pf_mk {} {} {} {} {} (by decide +kernel)\ntheorem PAR_L : PAR.L = hdrSt7R.nv + 1 := by decide +kernel\n\n", par0[0], par0[1], par0[2], par0[3], par0[4], par0[0], par0[1], par0[2], par0[3], par0[4]) } else { String::new() });
        let path = if split == usize::MAX { out.to_string() } else { format!("{}/{}.lean", outdir.display(), mname(k)) };
        std::fs::write(&path, s).unwrap(); mods.push(mname(k));
    }
    println!("chunks {} tokens {} nodes {} root id {} modules {}", cs.len(), totk, nodes, rid, mods.join(","));
    if rv { eprintln!("RVMODE chunks_rv {} chunks_kind2_fallback_r4 {}", nrv, nk2); }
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
