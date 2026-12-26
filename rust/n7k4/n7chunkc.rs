// n7chunk.rs : splits a converted slice (pieces.txt, 4 lines per piece, ids descending, children first) into chunk files and
// writes the Lean chunk modules + a manifest.
// usage: n7chunk NAME PIECES_TXT REGION_TXT DATA_OUTDIR(rel to lean-mathlib, e.g. data/n7k4/NAME) LEAN_ROOT(abs path of lean-mathlib) MAXLEAVES
//   DATA_OUTDIR/ck_0000.txt ...   (verbatim piece groups)
//   DATA_OUTDIR/manifest.txt      (one line per chunk: k file npieces ntok leaves idhi idlo deps...)
//   DATA_OUTDIR/region.txt        (copy)
//   LEAN_ROOT/LRSpectrumFull/Delta5/N7K4/ck/NAME_KKKK.lean   (module per chunk; the last one also proves root_ and hit_)
use std::collections::HashMap;
use std::io::Write;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (name, pieces, region, dout, root, maxleaves) = (&a[1], &a[2], &a[3], &a[4], &a[5], a[6].parse::<u64>().unwrap());
    let base = root.to_string();
    let txt = std::fs::read_to_string(pieces).expect("pieces");
    let lines: Vec<&str> = txt.split('\n').collect();
    // trailing empty line(s)
    let nl = if lines.last() == Some(&"") { lines.len() - 1 } else { lines.len() };
    assert!(nl % 4 == 0, "pieces.txt: line count {} not a multiple of 4", nl);
    let np = nl / 4;
    // region
    let rtxt = std::fs::read_to_string(region).expect("region");
    let rl: Vec<&str> = rtxt.split('\n').collect();
    let dn: Vec<u64> = rl[0].split_whitespace().map(|x| x.parse().unwrap()).collect();
    let (dd, ncons) = (dn[0], dn[1] as usize);
    let mut cons: Vec<(usize, usize, u64, u64, Vec<usize>)> = vec![];
    for l in &rl[1..1 + ncons] {
        let v: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let c = v[4] as usize; assert!(v.len() == 5 + c);
        cons.push((v[0] as usize, v[1] as usize, v[2], v[3], v[5..].iter().map(|&x| x as usize).collect()));
    }
    // per piece: id, ntok, holes, leaves, max token
    struct P { id: usize, ntok: usize, holes: Vec<usize>, leaves: u64 }
    let mut ps: Vec<P> = Vec::with_capacity(np);
    let mut maxtok: u64 = 0;
    for p in 0..np {
        let h: Vec<usize> = lines[4 * p].split_whitespace().map(|x| x.parse().unwrap()).collect();
        let holes: Vec<usize> = lines[4 * p + 2].split_whitespace().map(|x| x.parse().unwrap()).collect();
        assert!(h[2] == holes.len());
        let s: Vec<u64> = lines[4 * p + 3].split_whitespace().map(|x| x.parse().unwrap()).collect();
        assert!(s.len() == h[1], "token count mismatch in piece {}", h[0]);
        let mut i = 0; let mut leaves = 0u64;
        while i < s.len() {
            maxtok = maxtok.max(s[i]);
            match s[i] {
                1 => { let c1 = s[i + 5] as usize; let c2 = s[i + 6 + c1] as usize; for k in 0..(7 + c1 + c2) { maxtok = maxtok.max(s[i + k]); } i += 7 + c1 + c2; }
                2 => { let f = s[i + 1] as usize; for k in 0..(3 + 8 - f) { maxtok = maxtok.max(s[i + k]); } leaves += 1; i += 3 + 8 - f; }
                3 => { i += 1; }
                4 => { let f = s[i + 1] as usize; let g = s[i + 2] as usize; let n = 3 + (8 - f) + (f - g); for k in 0..n { maxtok = maxtok.max(s[i + k]); } leaves += 1; i += n; }
                t => panic!("bad tag {}", t),
            }
        }
        assert!(i == s.len());
        ps.push(P { id: h[0], ntok: h[1], holes, leaves });
    }
    assert!(maxtok < (1u64 << 32), "token >= 2^32");
    for w in ps.windows(2) { assert!(w[0].id > w[1].id, "ids must descend"); }
    assert!(ps.last().unwrap().id == 0, "last piece must be 0");
    // chunking by leaves
    let mut bounds: Vec<(usize, usize)> = vec![]; let mut st = 0; let mut acc = 0u64;
    for (k, p) in ps.iter().enumerate() { acc += p.leaves; if acc >= maxleaves { bounds.push((st, k + 1)); st = k + 1; acc = 0; } }
    if st < np { bounds.push((st, np)); }
    let chunk_of: HashMap<usize, usize> = bounds.iter().enumerate().flat_map(|(c, &(s, e))| (s..e).map(move |k| (k, c))).collect::<Vec<_>>()
        .into_iter().map(|(k, c)| (ps[k].id, c)).collect();
    std::fs::create_dir_all(format!("{}/{}", base, dout)).unwrap();
    let ckdir = format!("{}/LRSpectrumFull/Delta5/N7K4/ck", base); std::fs::create_dir_all(&ckdir).unwrap();
    std::fs::write(format!("{}/{}/region.txt", base, dout), &rtxt).unwrap();
    let mut man = String::new();
    for (c, &(s, e)) in bounds.iter().enumerate() {
        let mut deps: Vec<usize> = vec![];
        for k in s..e { for h in &ps[k].holes { let hc = chunk_of[h]; assert!(hc <= c); if hc != c && !deps.contains(&hc) { deps.push(hc); } } }
        deps.sort();
        let mut w = std::io::BufWriter::new(std::fs::File::create(format!("{}/{}/ck_{:04}.txt", base, dout, c)).unwrap());
        for k in s..e { for l in 0..4 { writeln!(w, "{}", lines[4 * k + l]).unwrap(); } }
        w.flush().unwrap();
        let ntok: usize = ps[s..e].iter().map(|p| p.ntok).sum(); let lv: u64 = ps[s..e].iter().map(|p| p.leaves).sum();
        man.push_str(&format!("{} ck_{:04}.txt {} {} {} {} {} {}\n", c, c, e - s, ntok, lv, ps[s].id, ps[e - 1].id,
            deps.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")));
        // Lean module
        let mut m = String::new();
        m.push_str("import LRSpectrumFull.Delta5.N7K4.FastSem\nimport LRSpectrumFull.Delta5.N7K4.Load2\n");
        for d in &deps { m.push_str(&format!("import LRSpectrumFull.Delta5.N7K4.ck.{}_{:04}\n", name, d)); }
        m.push_str(&format!("\n/-! chunk {} of slice `{}`: pieces {}..{} (ids descending), {} leaves; every `.chk` is accepted by the kernel (`Eq.refl true`). -/\n\nopen CoveringAtInfinity\n\nset_option Elab.async false\nn7_chunk Delta5.N7K4.S{} \"{}/ck_{:04}.txt\" {}\n",
            c, name, ps[s].id, ps[e - 1].id, lv, name, dout, c, dd));
        if c + 1 == bounds.len() {
            let ns = format!("S{}", name);
            let mut extra: Vec<(usize, usize, u64, u64)> = vec![]; 
            for &(i, j, p, q, _) in &cons { let std = (p == 1 && q == 1 && j == i + 1 && i <= 6) || (i, j, p, q) == (3, 0, 8, 1); if !std { extra.push((i, j, p, q)); } }
            let cs = cons.iter().map(|(i, j, p, q, idx)| format!("({}, {}, {}, {}, [{}])", i, j, p, q, idx.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(", ");
            let hyps: String = extra.iter().enumerate().map(|(k, (i, j, p, q))| format!(" (hx{} : z {} * {} ≤ {} * z {})", k, i, q, p, j)).collect();
            let rf = vec!["rfl"; cons.len()].join(" | ");
            m.push_str(&format!(r#"
namespace Delta5.N7K4

def cons{ns} : Cons := [{cs}]

theorem root_{ns} : regionMat cons{ns} = {ns}.p0.mat :=
  Nat.eq_of_beq_eq_true (by decide +kernel)

theorem hit_{ns} (z : ℕ → ℝ) (hz0 : z 0 = 1) (h0 : 1 ≤ z 1) (h1 : z 1 ≤ z 2) (h2 : z 2 ≤ z 3) (h3 : z 3 ≤ z 4)
    (h4 : z 4 ≤ z 5) (h5 : z 5 ≤ z 6) (h6 : z 6 ≤ z 7) (h8 : z 3 ≤ 8){hyps} :
    Hit {dd} z := by
  have hpos : ∀ k, k ≤ 7 → 0 < z k := by
    intro k hk
    interval_cases k <;> linarith
  have hc : ConsOK z cons{ns} := by
    intro c hc
    simp only [cons{ns}, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with {rf} <;> simp <;> linarith
  have hV := regionMat_valid hc
  rw [root_{ns}] at hV
  exact {ns}.p0.sem z hz0 hpos hV

end Delta5.N7K4
"#));
        }
        std::fs::write(format!("{}/{}_{:04}.lean", ckdir, name, c), m).unwrap();
    }
    std::fs::write(format!("{}/{}/manifest.txt", base, dout), &man).unwrap();
    let leaves: u64 = ps.iter().map(|p| p.leaves).sum(); let ntok: usize = ps.iter().map(|p| p.ntok).sum();
    println!("N7CHUNK name={} pieces={} chunks={} leaves={} tokens={} maxtok={}", name, np, bounds.len(), leaves, ntok, maxtok);
}
