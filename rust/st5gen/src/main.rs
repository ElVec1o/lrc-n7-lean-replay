// st5gen: n6gen bundle (seed.bin) -> Lean modules for ONE St(5) table line, in a per-line namespace (ST5_PIPE, 2026-12-26).
// Derived from stfast `tree` (LEAN_STLOAD); differences: every declaration lives in `Delta5.K6.Fast3.ST5L<IDX>` (no global theorem names, so the
// modules of different lines can be imported together), modules go under LRSpectrumFull.Delta5.K6.Fast3.GenST5, plus a `top` module giving
// `Delta5.K6.Fast3.stL_line<IDX> : StL [..]` from `st` and `pins10_proved`.  Only std; no dependencies.
// usage: st5gen line BUNDLE GCELLS LEANDIR SFBDIR SFBREL IDX ENTRIES GROUPSLICES     (ENTRIES like 1:0,2:0,5:0)
//        st5gen stats BUNDLE
use std::fmt::Write as FW;
use std::io::Write;

struct Bundle { nv: usize, cells: Vec<Vec<Vec<u128>>>, slices: Vec<Vec<u128>> }

fn leb(b: &[u8], p: &mut usize) -> u128 {
    let mut acc: u128 = 0; let mut sh = 0u32;
    loop { let c = b[*p]; *p += 1; assert!(sh < 126, "token exceeds 126 bits"); acc |= ((c & 127) as u128) << sh; if c < 128 { return acc; } sh += 7; }
}

fn parse_cells(b: &[u8], p: &mut usize, nv: usize) -> Vec<Vec<Vec<u128>>> {
    let nc = leb(b, p) as usize; let mut cells = Vec::with_capacity(nc);
    for _ in 0..nc { let nr = leb(b, p) as usize; let mut rows = Vec::with_capacity(nr);
        for _ in 0..nr { let mut r = Vec::with_capacity(nv + 1); for _ in 0..nv + 1 { r.push(leb(b, p)); } rows.push(r); }
        cells.push(rows); }
    cells
}

fn parse_bundle(b: &[u8]) -> Bundle {
    let mut p = 0; assert_eq!(leb(b, &mut p), 0x4e36, "bad magic");
    let nv = leb(b, &mut p) as usize; let cells = parse_cells(b, &mut p, nv);
    let ns = leb(b, &mut p) as usize; let mut slices = Vec::with_capacity(ns);
    for _ in 0..ns { let len = leb(b, &mut p) as usize; let ntok = leb(b, &mut p) as usize; let stop = p + len;
        let mut t = Vec::with_capacity(ntok); while p < stop { t.push(leb(b, &mut p)); } assert_eq!(t.len(), ntok); slices.push(t); }
    assert_eq!(p, b.len()); Bundle { nv, cells, slices }
}
fn parse_gcells(b: &[u8]) -> (usize, Vec<Vec<Vec<u128>>>) {
    let mut p = 0; let _m = leb(b, &mut p); let nv = leb(b, &mut p) as usize; let c = parse_cells(b, &mut p, nv); (nv, c)
}
fn bits(x: u128) -> usize { (128 - x.leading_zeros()) as usize }
fn width(max: u128) -> usize { let b = bits(max).max(1); (b + 3) / 4 * 4 }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 3 { eprintln!("usage"); std::process::exit(2); }
    match a[1].as_str() {
        "stats" => {
            let bd = parse_bundle(&std::fs::read(&a[2]).unwrap());
            let ntok: usize = bd.slices.iter().map(|s| s.len()).sum();
            println!("nv={} cells={} slices={} tokens={}", bd.nv, bd.cells.len(), bd.slices.len(), ntok);
        }
        "line" => {
            let bd = parse_bundle(&std::fs::read(&a[2]).unwrap());
            let (_g, gc) = parse_gcells(&std::fs::read(&a[3]).unwrap()); assert!(gc.is_empty(), "global cells unsupported");
            let (ld, sd, rel, idx) = (&a[4], &a[5], &a[6], &a[7]);
            let ents = &a[8]; let gsz: usize = a[9].parse().unwrap(); let f: usize = 5;
            let name = format!("ST5L{}", idx);
            let ns = format!("Delta5.K6.Fast3.{}", name);
            let ents_lean: Vec<String> = ents.split(',').map(|e| { let (j, k) = e.split_once(':').unwrap(); format!("({}, ({} : Int))", j, k) }).collect();
            let ents_top: Vec<String> = ents.split(',').map(|e| { let (j, k) = e.split_once(':').unwrap(); format!("({}, ({} : ℤ))", j, k) }).collect();
            let uv = |o: &mut Vec<u8>, mut x: u64| { loop { let b = (x & 127) as u8; x >>= 7; if x == 0 { o.push(b); break; } else { o.push(b | 128); } } };
            let bytes_of = |mx: u128| -> usize { ((bits(mx).max(1)) + 7) / 8 };
            let cmax = bd.cells.iter().flat_map(|c| c.iter().flat_map(|r| r.iter())).cloned().max().unwrap_or(0); let cb = bytes_of(cmax);
            let nsl = bd.slices.len(); let ng = (nsl + gsz - 1) / gsz;
            let mut o: Vec<u8> = Vec::new(); uv(&mut o, 0x53464231); uv(&mut o, (bd.nv + 1) as u64); uv(&mut o, cb as u64); uv(&mut o, bd.cells.len() as u64);
            for c in &bd.cells { uv(&mut o, c.len() as u64); for r in c { for t in r { o.extend_from_slice(&t.to_le_bytes()[..cb]); } } }
            uv(&mut o, 0); uv(&mut o, 0); std::fs::write(format!("{}/{}_cells.sfb", sd, name), &o).unwrap();
            let modp = "LRSpectrumFull.Delta5.K6.Fast3.GenST5";
            let mut cl = String::new();
            writeln!(cl, "import LRSpectrumFull.Delta5.K5.StFast.Load\n\nopen RiffordN6D9.Ck Delta5.K5.StFast.Load\n").unwrap();
            writeln!(cl, "namespace {}\ndef Stm : Stmt := stList {} [{}]\nend {}\n", ns, f, ents_lean.join(", "), ns).unwrap();
            writeln!(cl, "stf_cells {}.Cel \"{}/{}_cells.sfb\"", ns, rel, name).unwrap();
            std::fs::write(format!("{}/{}_cells.lean", ld, name), cl).unwrap();
            let mut tot_bytes = 0usize;
            for g in 0..ng {
                let lo = g * gsz; let hi = ((g + 1) * gsz).min(nsl);
                let mut o: Vec<u8> = Vec::new(); uv(&mut o, 0x53464231); uv(&mut o, (bd.nv + 1) as u64); uv(&mut o, cb as u64); uv(&mut o, 0);
                uv(&mut o, (hi - lo) as u64); uv(&mut o, lo as u64);
                for k in lo..hi { let t = &bd.slices[k]; let wb = bytes_of(t.iter().cloned().max().unwrap_or(0)); uv(&mut o, wb as u64); uv(&mut o, t.len() as u64);
                    for x in t { o.extend_from_slice(&x.to_le_bytes()[..wb]); } }
                tot_bytes += o.len(); std::fs::write(format!("{}/{}_g{}.sfb", sd, name, g), &o).unwrap();
                let mut gl = String::new();
                writeln!(gl, "import {}.{}_cells\n\nopen RiffordN6D9.Ck Delta5.K5.StFast.Load\n", modp, name).unwrap();
                writeln!(gl, "stf_group {ns}.Grp{g} \"{rel}/{nm}_g{g}.sfb\" {ns}.Stm noCells 0 {ns}.Cel", ns = ns, g = g, rel = rel, nm = name).unwrap();
                std::fs::write(format!("{}/{}_g{}.lean", ld, name, g), gl).unwrap();
            }
            let mut fl = String::new();
            writeln!(fl, "import LRSpectrumFull.Delta5.K5.StFast.Glue").unwrap();
            for g in 0..ng { writeln!(fl, "import {}.{}_g{}", modp, name, g).unwrap(); }
            writeln!(fl, "\nset_option maxRecDepth 100000\n\nopen RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5\n\nnamespace {}\n", ns).unwrap();
            let lens: Vec<usize> = (0..ng).map(|g| ((g + 1) * gsz).min(nsl) - g * gsz).collect();
            let gd = |g: usize| format!("Grp{}", g);
            // linear chain (no simp over growing terms): DS<k> = DS<k-1> ++ Grp<k>.ds, Len<k> : DS<k>.length = acc<k>, J<k> by allB_join
            let mut acc = lens[0];
            writeln!(fl, "noncomputable def DS0 : List (List Nat) := Grp0.ds\ntheorem Len0 : DS0.length = {a} := Grp0.len\ntheorem J0 : allB Stm noCells 0 Cel 0 DS0 = true := Grp0.ok\n", a = acc).unwrap();
            for g in 1..ng {
                let na = acc + lens[g];
                writeln!(fl, "noncomputable def DS{g} : List (List Nat) := DS{p} ++ Grp{g}.ds\ntheorem Len{g} : DS{g}.length = {na} := by\n  show (DS{p} ++ Grp{g}.ds).length = {na}\n  rw [List.length_append, Len{p}, Grp{g}.len]\ntheorem J{g} : allB Stm noCells 0 Cel 0 DS{g} = true :=\n  allB_join Stm noCells 0 Cel DS{p} Grp{g}.ds 0 {acc} {acc} J{p} Grp{g}.ok Len{p} (by omega)\n",
                    g = g, p = g - 1, acc = acc, na = na).unwrap();
                acc = na;
            }
            let last = ng - 1;
            writeln!(fl, "theorem allok : allB Stm noCells 0 Cel 0 DS{l} = true := J{l}", l = last).unwrap();
            writeln!(fl, "theorem lenEq : DS{l}.length = Cel.length := Len{l}.trans Cel.len.symm", l = last).unwrap();
            writeln!(fl, "theorem rootEq : rootB Stm Cel = true := by decide +kernel").unwrap();
            writeln!(fl, "\ntheorem st (hp : Delta5.Plan.K5.Pins10) : Delta5.Plan.K5.StD 9 {m} [{e}] :=\n  st_of_fast (f := {f}) (by decide) (tabOK_five hp _) allok lenEq rootEq\n\nend {ns}\n\n#print axioms {ns}.st",
                m = f - 1, e = ents_lean.join(", "), f = f, ns = ns).unwrap();
            std::fs::write(format!("{}/{}_final.lean", ld, name), fl).unwrap();
            let mut tl = String::new();
            writeln!(tl, "import LRSpectrumFull.Delta5.K6.Fast3.ST5Bridge\nimport {}.{}_final\nimport LRSpectrumFull.Delta5.K5.Data.PF16DischSt\n", modp, name).unwrap();
            writeln!(tl, "/-!\n# {} (ST5_PIPE, generated): table line {} of `tblL5`, pattern `{}`.\n`StL` from the StFast route (`{}.st`) with `Pins10` discharged by `pins10_proved`.\n-/\nnamespace Delta5.K6.Fast3\n", name, idx, ents, ns).unwrap();
            writeln!(tl, "theorem stL_line{} : StL [{}] :=\n  stL_of_stD ({}.st Delta5.Plan.K5.pins10_proved)\n\nend Delta5.K6.Fast3\n\n#print axioms Delta5.K6.Fast3.stL_line{}", idx, ents_top.join(", "), ns, idx).unwrap();
            std::fs::write(format!("{}/{}_top.lean", ld, name), tl).unwrap();
            println!("line {}: {} slices, {} groups, {} bytes of group data, cells {} (cb {})", idx, nsl, ng, tot_bytes, bd.cells.len(), cb);
        }
        _ => { eprintln!("usage"); std::process::exit(2); }
    }
}
