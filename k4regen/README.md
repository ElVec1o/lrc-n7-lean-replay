# k4regen: regeneration of the 159 generated K4 chunk modules

The Lean modules `Delta5.N7K4S.F.kle3_NNNN` (45, L route) and `Delta5.N7K4S.FC.<slice>_NNNN` (114, counted-leaf C route) are produced from certificates and
were deleted from the development tree after their kernel check (ledger of that run: `ledger_ck.tsv`, column 5 = first 12 hex of sha256 of the ck chunk file).
Pipeline (workflow `n7-k4-regen`): certificate (`cert/`, hashes in `cert/SHA256SUMS` and `data/n7k4s/<s>/cert.sha256`) -> `rust/n7k4/n7conv{2,c}.rs` -> pieces
-> `rust/n7k4/n7chunk{,c}.rs` -> `data/n7k4s/<s>/ck_NNNN.txt` (untracked) -> `gen_chunk.py` (CI copy; only the ROOT argument differs from N7K4_FAST/gen_chunk.py)
-> Lean module -> one `lean` process, `decide +kernel` on every `.chk`.

Shipped per slice in `data/n7k4s/<s>/`: manifest, region, chunk.txt, tail.lean, pieces.sha256, cert.sha256, sem_NNNN.txt (everything but ck and mats; mats.txt is regenerated).
`prep_slice.sh` compares every regenerated side file with the shipped copy byte for byte; `chunk_job.sh` compares the ck hash with the ledger and the regenerated sem file with the shipped one.
Labels: nothing here is a proof by itself; the claim is "regenerated chunk modules from pinned certificates are accepted by the Lean kernel".
Local dry run: `k4regen/build_rust.sh; k4regen/base_build.sh; k4regen/run_items.sh s064_96:0-0` (needs `lean` of the repo toolchain on PATH, ~1 GB).
