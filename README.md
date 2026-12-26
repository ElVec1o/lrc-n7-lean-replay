# lrc-n7-lean-replay

Continuous-integration repository for Lean 4 replays and clean rebuilds of the N_7 = 2 development (Rifford's covering
form of the lonely runner problem, N_d and delta_d = 1/(d+2)). It contains only the Lean sources needed to build the
target modules, the build scripts and the GitHub Actions workflows. Author: Vico Bonfioli (GitHub: ElVec1o).
Licence: CC-BY-4.0 (`LICENSE.md`). Not peer reviewed. No release, no DOI.

## Status

Work in progress. Nothing in this repository is a claim that N_7 = 2 is proved: the point of the repository is to
find out, on neutral machines, which modules compile from the shipped sources and with which axioms. See the workflow
runs under the Actions tab for the actual results; the README does not record results that no run has produced.
Known open items of the development (not in this repository): the K = 5 slab data for [8,16) and [16,32] beyond the
modules listed below, the St(7) certificate, `LemmaU`, `St 6 L26`.

## Contents

- `LRSpectrumFull/Delta5/...`: 330 Lean modules, the import closure (computed from the `import` lines) of the target
  groups below. Sources are copied byte for byte from the development tree. Mathlib (`v4.30.0`) is the only
  dependency and comes from the official cache.
- `data/zone`, `data/phase4`: 40 generated text files (27 MB) read by `zone_parts` data macros of the WorstTime modules (hashes in `SOURCES.sha256`).
- `scripts/ci/`: `plan.py` (groups and dependency order), `build.sh` (one `lean` process per module, ledger with hashes,
  wall time and peak memory), `axioms.sh` (sweep of every constant of the target modules; fails on `sorryAx` or any
  axiom besides `propext`, `Classical.choice`, `Quot.sound`), `scan.py` (no `sorry`, `native_decide`, `axiom` after
  comments and strings are removed), `setup.sh`, `fetch_assets.sh`.
- Target groups (`python3 scripts/ci/plan.py groups`): `plan-all` (Plan.All.Frame/Route/Final), `new-a`, `new-c`,
  `new-d`, `new-fp`, `new-t2`, `new-tlb`, `k5-core` (K5.Assembly, CLeaf, PFSound*, PFTable), `k5-st9` (St9 files),
  `k5-pf32` (K5.Data.PF32), `data-b9s` (Packed.Data.B9S, a 5,244-leaf kernel box on the packed checker), `k6`,
  `k7-tiles`, `n7-small` (N7 modules except `Main` and `LRC7`), `worst-time`.
- Not included on purpose: `New.B` (its `FAT56` imports the 4,387-module RiffordN5 development, which lives in
  <https://github.com/ElVec1o/rifford-n5-lean>), `N7.Main` and `N7.LRC7` (28,000 data modules).

## Workflows (all `workflow_dispatch` only)

- `build-targets`: input `set` = `all`, `clean`, `replay` or one group name. One job per group; each job compiles the closure of its group
  and sweeps the axioms.
- `replay-data`: the generated data modules (`Packed/Data/*`, PF layer, St trees, tiles), one job each. A new generated
  data module dropped into `LRSpectrumFull/Delta5/Packed/Data/` becomes a job automatically (`data-<name>`). Files over 50 MB
  do not go into git: list them in `assets.txt` (name, sha256, destination) and attach them to a pre-release `data-assets`
  of this repository (no Zenodo integration).
- `clean-rebuild`: the six owed clean rebuilds (WorstTime, New/T2, New/TLB, New/A, New/C, K7/Tiles), one target at a time (`max-parallel: 1`).
- `replay-k6-p1`: kernel replay of the K = 6 "P1" certificate pieces (224 one-line records in `data/k6/p1`, 60 kB in all). Per piece: `hk6v`
  (`rust/k6`) regenerates the certificate stream, `k6conv2` converts it into Lean chunk modules (generated inside the job, not stored), every
  module is compiled by one `lean` process (anonymous-memory gate 12 GB), and the axioms of the final theorem are collected (only `propext`,
  `Classical.choice`, `Quot.sound`). The walker sources are the group `k6-fast3` (`K6/Fast`, `Fast2`, `Fast3`, `Bridge`), compiled once per run.
  Inputs: `pieces` (explicit ids or `all`) or `start`/`count`. Per-piece ledger lines are merged by a final summary job. Results are only what a run produced.
- `replay-st5`: kernel replay of St(5) table lines (the `tblL5` lines the K = 6 P2 leaves and the K = 5 pins use). Per line (or small group of lines): the
  stored certificate-tree seed (`data/st5/seeds/L<i>`) or, if absent or listed in `regen`, a tree regenerated with the engine `rust/n6c9d`; `rust/n6gen`
  expands it, `rust/st5gen` writes the Lean modules (one namespace `Delta5.K6.Fast3.ST5L<i>` per line, generated inside the job, not stored), every module
  is compiled by one `lean` process (anonymous-memory gate 12 GB) and the axioms of `Delta5.K6.Fast3.stL_line<i>` are collected (only `propext`,
  `Classical.choice`, `Quot.sound`). The base (`st5-base`: St loader, Glue, `K6.Fast3.PQ`, `ST5Bridge`, `pins10_proved` and the St(4) data modules) is compiled
  once per run. Inputs: `lines` (indices, or `all`, `k6`, `k5`, `seeded`), `jobnodes`, `regen`. `data/st5/lines.tsv` lists the 491 lines (K6 P2 use and K5 use).
  The St(4)/St(5) data modules under `K5/StFast/Data` differ from the development tree only in the prefix of the `.sfb` data paths (now `data/st5base/sfb`).

## AI disclosure

The Lean sources, the certificates they check, the scripts and this repository were produced with heavy assistance of
AI systems (Anthropic Claude models) under the direction of the author, who is responsible for the content. The Lean
kernel, not the AI, is the arbiter of correctness; the workflows exist so that anyone can check what compiles.

## Credits

Rifford's covering formulation of the lonely runner problem and the notation N_d; the tight-8 classification and
finiteness work of other authors on which parts of the N_7 reduction rest (see the author's papers); Lean 4 and
Mathlib, whose cache supplies the dependency builds. Prior work is cited in the accompanying papers, not here.
