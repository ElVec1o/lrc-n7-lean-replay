# wconv2k: D3 salt-assignment fix (kind-2 converter)

Source of the kind-2 (K2) converter with the D3 fix (distinct low 64-bit words on flag-0 certificate tokens).
`D3_SALT.patch` is the diff against the K2 converter source it was made from (ST7R_FUSED k2src, 2026-12-31).
Flags: `saltplan=0` (default is on with `fused=1`), `saltold=1` (original scan, for comparison), `mbx=auto|E` (optional MB widening).
The Lean reader is unchanged.  The audit line `AUDIT ... (shared N)` and the job gate `grep 'shared 0'` are unchanged.
