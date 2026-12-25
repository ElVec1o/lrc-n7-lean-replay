import LRSpectrumFull.Delta5.N7.Reduction
import LRSpectrumFull.Delta5.N7.L1Height
import LRSpectrumFull.NineSound.Plan9Glue

/-!
# Seven speeds, part 4: `X9` from the thirty-six nine-runner certificates

`X9` (no primitive tight set of eight speeds contains a multiple of `9`) follows from `PrimeData p` for the
thirty-six primes `NineSound.Plan9.S36L` (53..241 without 59, 73), the certificates of the released nine-runner
proof.  No further certificate is used.

* `uncovered_time`  : the certificate `lemma7Check 8 p` gives a grid time `j/(9p)` with all distances `≥ 1/9`;
* `tight_prime_dvd` : in a tight set containing a multiple of `9`, that time is an equality case only if
  `p` divides a speed;
* `tight_sum_bound` : the speeds of a tight primitive 8-set sum to at most `36^7` (strict L1 height,
  `Sext6.l1HeightBound_gen`), so by AM-GM `8^8 · ∏ S ≤ (36^7)^8`;
* `X9_of_checks`    : `8, 9, 5, 7` and the thirty-six primes are pairwise coprime moduli, each divides some
  speed, and `(36^7)^8 < 8^8 · ∏ moduli`.

Credit.  The count `36^56 < 8^8 · 2520 · ∏ S36` and the sum (zonotope) bound behind it are the
Malikiosis-Santos-Schymura bound as used in M. Rosenfeld's Corollary 3 for nine runners (already in
`NineSound.Plan9`, non-strict form); the per-prime sieve (residues mod `9p`, gcd side condition) is Rosenfeld's
lemma; the `p, 3p, 9p` certificate chain is due to T. Trakulthongchai.  Added here: the reading at the
equality level (a multiple of `9` forces a strict inequality) and the strict form of the sum bound, which tight
sets need.  No novelty is claimed for the inequality itself.

No `sorry`, no `native_decide`, no axiom.
-/

namespace Delta5.N7

open LRSpectrumFull LRSpectrumFull.NineSound LRSpectrumFull.NineSound.Plan9 CoveringAtInfinity


/-- The fibre of the nine-runner sieve: with the certificate `lemma7Check 8 p`, speeds prime to `p` and at most
six multiples of `3`, some time `j/(9p)` has all distances `≥ 1/9`.  (Argument of `NineSound.e2_prime_dvd9`.) -/
theorem uncovered_time (p : ℕ) (h11 : 11 < p) (hchk : lemma7Check 8 p = true)
    (v : Fin 8 → ℤ) (hv : ∀ i, 0 < v i) (hpar : threeCount v ≤ 6) (hno : ∀ i, ¬ (p : ℤ) ∣ v i) :
    ∃ j : ℕ, ∀ i, (1 : ℝ) / 9 ≤ nearestIntDist (((j : ℤ) : ℝ) * (v i : ℝ) / ((9 * p : ℕ) : ℝ)) := by
  classical
  have hp0 : 0 < p := by omega
  choose f hf1 hf4 hfp hf3 hfc using fun i => fold_facts9 p hp0 (v i) (hv i) (hno i)
  set O : Finset ℕ := {1, 2, 4, 5, 7, 8, 10, 11} with hOdef
  have hO := padding9 p h11
  set T0 : Finset ℕ := Finset.univ.image f with hT0def
  have hT0 : T0.card ≤ 8 := Finset.card_image_le.trans (by simp)
  have hOc : O.card = 8 := by rw [hOdef]; rfl
  obtain ⟨T, hT0T, hTU, hTc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left : T0 ⊆ T0 ∪ O) hT0
    (hOc ▸ Finset.card_le_card Finset.subset_union_right)
  have hTadm : ∀ x ∈ T, x ∈ LRSpectrumFull.admissible 8 p := by
    intro x hx
    rw [admissible_mem9]
    rcases Finset.mem_union.mp (hTU hx) with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hf1 i, hf4 i, hfp i⟩
    · exact ⟨(hO x h).1, (hO x h).2.1, (hO x h).2.2.1⟩
  have hTthree : (T.filter (fun x => x % 3 = 0)).card ≤ 6 := by
    have hsub : T.filter (fun x => x % 3 = 0) ⊆
        (Finset.univ.filter (fun i => (3 : ℤ) ∣ v i)).image f := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases Finset.mem_union.mp (hTU hx.1) with h | h
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf3 i hx.2⟩, rfl⟩
      · have := (hO x h).2.2.2; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hpar)
  have hLnd : (LRSpectrumFull.admissible 8 p).Nodup := List.nodup_range.filter _
  set V := (LRSpectrumFull.admissible 8 p).filter (fun x => decide (x ∈ T)) with hVdef
  have hVnd : V.Nodup := hLnd.filter _
  have hVtf : V.toFinset = T := by
    ext x
    simp only [hVdef, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hTadm x h, h⟩⟩
  have hVlen : V.length = 8 := by
    rw [← List.toFinset_card_of_nodup hVnd, hVtf, hTc]
  have hVmem : V ∈ tuples 8 p := List.mem_sublistsLen.mpr ⟨List.filter_sublist, hVlen⟩
  have hside : sideOK 8 V = true := by
    rw [sideOK_eight, decide_eq_true_eq]
    have hnd3 : (V.filter (fun v => v % 3 == 0)).Nodup := hVnd.filter _
    rw [← List.toFinset_card_of_nodup hnd3]
    have hE : (V.filter (fun v => v % 3 == 0)).toFinset = T.filter (fun x => x % 3 = 0) := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, beq_iff_eq]
      rw [← List.mem_toFinset, hVtf]
    rw [hE]
    exact hTthree
  have hall := List.all_eq_true.mp hchk V hVmem
  rw [hside, Bool.true_and] at hall
  have hcw : coversWindow 8 p V = false := by simpa using hall
  rw [← Bool.not_eq_true, coversWindow, List.all_eq_true] at hcw
  push Not at hcw
  obtain ⟨j, -, hj⟩ := hcw
  have hunc : ∀ i, 9 * p ≤ 9 * min (j * f i % (9 * p)) (9 * p - j * f i % (9 * p)) := by
    intro i
    have hfi : f i ∈ V := by
      rw [hVdef, List.mem_filter, decide_eq_true_eq]
      have hT : f i ∈ T := hT0T (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      exact ⟨hTadm _ hT, hT⟩
    have hnc : ¬ coversAt 8 p j (f i) = true := fun hc =>
      hj (List.any_eq_true.mpr ⟨f i, hfi, hc⟩)
    simp only [coversAt, decide_eq_true_eq, show (8 : ℕ) + 1 = 9 from rfl] at hnc
    omega
  refine ⟨j, fun i => ?_⟩
  rcases hfc i with h | h
  · rw [nid_congr_mod (v i) (f i) (9 * p) (by omega) j h]
    exact nid_ge_of_uncovered9 p j (f i) hp0 (hunc i)
  · have h' : ((9 * p : ℕ) : ℤ) ∣ v i - (-(f i : ℤ)) := by rw [sub_neg_eq_add]; exact h
    rw [nid_congr_mod (v i) (-(f i : ℤ)) (9 * p) (by omega) j h']
    rw [show ((j : ℤ) : ℝ) * (((-(f i : ℤ)) : ℤ) : ℝ) / ((9 * p : ℕ) : ℝ)
        = -(((j : ℤ) : ℝ) * ((f i : ℤ) : ℝ) / ((9 * p : ℕ) : ℝ)) by push_cast; ring,
      nearestIntDist_neg]
    exact nid_ge_of_uncovered9 p j (f i) hp0 (hunc i)

/-- the certificate of one prime gives the check (`check9SoundGb`) -/
theorem check_of_primeData (p : ℕ) (hp : p.Prime) (h11 : 11 < p) (hlt : p < 7000) (hd : PrimeData p) :
    lemma7Check 8 p = true := by
  obtain ⟨X0, X1, X2, C0, H, nx1, nx2, nT, n1, n2, Ct, C1, C2, h0, h1, h2, a1, a2, a3, a4, a5, a6, a7⟩ := hd
  exact check9SoundGb p hp h11 hlt X0 X1 X2 h0 h1 h2 C0 H nx1 nx2 nT n1 n2 Ct C1 C2 a1 a2 a3 a4 a5 a6 a7

/-- **The equality-level lemma.** A primitive tight 8-set with a multiple of `9` has a speed divisible by `p`. -/
theorem tight_prime_dvd (h7 : Sext6.LRC 7) (p : ℕ) (hp : p.Prime) (h11 : 11 < p) (hchk : lemma7Check 8 p = true)
    {S : Finset ℕ} (hS : PrimSet 7 S) (ht : Tight S) {w0 : ℕ} (hw0 : w0 ∈ S) (h9 : 9 ∣ w0) :
    ∃ x ∈ S, p ∣ x := by
  by_contra hno
  push Not at hno
  have hp0 : 0 < p := by omega
  set v : Fin 8 → ℤ := vec S hS.1 with hv
  have hmem : ∀ i, ∃ x ∈ S, v i = (x : ℤ) := vec_mem hS
  have hpar : threeCount v ≤ 6 := by
    have h3 := three_prime_to_three h7 hS ht
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun w => 3 ∣ w)
    rw [hS.1] at hsum
    have hinj : Function.Injective v := fun a b h =>
      (S.orderEmbOfFin hS.1).injective (by
        have h' : (S.orderEmbOfFin hS.1 a : ℤ) = (S.orderEmbOfFin hS.1 b : ℤ) := h
        exact_mod_cast h')
    have hle : threeCount v ≤ (S.filter (fun w => 3 ∣ w)).card := by
      unfold threeCount
      refine Finset.card_le_card_of_injOn (fun i => (v i).toNat) (fun i hi => ?_) (fun a _ b _ h => ?_)
      · obtain ⟨x, hx, e⟩ := hmem i
        have hi3 : (3 : ℤ) ∣ v i := (Finset.mem_filter.1 hi).2
        have e' : (v i).toNat = x := by rw [e]; simp
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, ?_⟩)
        · show (v i).toNat ∈ S
          rw [e']; exact hx
        · show 3 ∣ (v i).toNat
          rw [e']; rw [e] at hi3; exact_mod_cast hi3
      · obtain ⟨x, _, ea⟩ := hmem a
        obtain ⟨y, _, eb⟩ := hmem b
        apply hinj
        simp only [ea, eb, Int.toNat_natCast] at h
        rw [ea, eb, h]
    omega
  obtain ⟨j, hj⟩ := uncovered_time p h11 hchk v (vec_pos hS) hpar (fun i h => by
    obtain ⟨x, hx, e⟩ := hmem i
    rw [e] at h
    exact hno x hx (by exact_mod_cast h))
  -- all speeds of `S` are at distance `≥ 1/9` at `j/(9p)`
  have hge : ∀ x ∈ S, (1 : ℝ) / 9 ≤ CoveringAtInfinity.nd (((j : ℝ) / (9 * p)) * (x : ℝ)) := by
    intro x hx
    obtain ⟨i, hi⟩ := vec_surj hS x hx
    have := hj i
    rw [show v i = (x : ℤ) from hi] at this
    rw [nd_eq_nearest]
    have e : ((j : ℝ) / (9 * p)) * (x : ℝ) = ((j : ℤ) : ℝ) * ((x : ℤ) : ℝ) / ((9 * p : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]; exact this
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  refine ht ⟨(j : ℝ) / (9 * p), fun x hx => ?_⟩
  rw [delta_seven]
  refine lt_of_le_of_ne (hge x hx) (fun heq => ?_)
  -- equality forces `p ∣ j`, and then the multiple of `9` is at distance `0`
  unfold CoveringAtInfinity.nd at heq
  set r := round (((j : ℝ) / (9 * p)) * (x : ℝ)) with hr
  have hz : |(j : ℤ) * x - 9 * p * r| = (p : ℤ) := by
    have h1 : (((j : ℤ) * x - 9 * p * r : ℤ) : ℝ) = (9 * p) * (((j : ℝ) / (9 * p)) * (x : ℝ) - r) := by
      push_cast; field_simp
    have h2 : |(((j : ℤ) * x - 9 * p * r : ℤ) : ℝ)| = (p : ℝ) := by
      rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 * p), ← heq]; ring
    exact_mod_cast h2
  have hpjx : (p : ℤ) ∣ (j : ℤ) * x := by
    have h1 : (p : ℤ) ∣ (j : ℤ) * x - 9 * p * r := (dvd_abs _ _).1 (by rw [hz])
    have h2 : (p : ℤ) ∣ 9 * p * r := Dvd.dvd.mul_right (dvd_mul_left _ _) _
    simpa using dvd_add h1 h2
  have hpj : p ∣ j := by
    have : p ∣ j * x := by exact_mod_cast hpjx
    rcases hp.dvd_mul.1 this with h | h
    · exact h
    · exact absurd h (hno x hx)
  obtain ⟨j', rfl⟩ := hpj
  obtain ⟨m, rfl⟩ := h9
  have h0 := hge _ hw0
  have e : (((p * j' : ℕ) : ℝ) / (9 * p)) * ((9 * m : ℕ) : ℝ) = (((j' * m : ℕ) : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [e] at h0
  unfold CoveringAtInfinity.nd at h0
  rw [round_intCast, sub_self, abs_zero] at h0
  linarith

/-! ## Counting -/

/-- a `d` with `2 ≤ d ≤ 8` divides some speed of a tight set -/
lemma tight_small_dvd {S : Finset ℕ} (ht : Tight S) (d : ℕ) (hd0 : 0 < d) (hd : d ≤ 8) : ∃ x ∈ S, d ∣ x := by
  by_contra hno
  push Not at hno
  refine ht ⟨1 / (d : ℝ), fun x hx => ?_⟩
  rw [delta_seven]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hge : (1 : ℝ) / d ≤ CoveringAtInfinity.nd (1 / (d : ℝ) * (x : ℝ)) := by
    unfold CoveringAtInfinity.nd
    set r := round (1 / (d : ℝ) * (x : ℝ)) with hr
    have hz : (x : ℤ) - r * d ≠ 0 := by
      intro h
      have : (d : ℤ) ∣ (x : ℤ) := ⟨r, by rw [mul_comm]; omega⟩
      exact hno x hx (by exact_mod_cast this)
    have h1 : (1 : ℝ) ≤ |(((x : ℤ) - r * d : ℤ) : ℝ)| := by
      have : 1 ≤ |(x : ℤ) - r * d| := Int.one_le_abs hz
      exact_mod_cast this
    have e : 1 / (d : ℝ) * (x : ℝ) - r = (((x : ℤ) - r * d : ℤ) : ℝ) / d := by
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos hdr]
    exact (div_le_div_iff_of_pos_right hdr).2 h1
  have h9 : (1 : ℝ) / 9 < 1 / d := by
    apply one_div_lt_one_div_of_lt hdr
    have : (d : ℝ) ≤ 8 := by exact_mod_cast hd
    linarith
  exact lt_of_lt_of_le h9 hge

/-! ## Sum bound for tight sets (strict L1 height + AM-GM) -/

section Speeds
variable {S : Finset ℕ} (hS : PrimSet 7 S)
include hS

/-- the vector of speeds has the same sum as `S` -/
lemma vec_sum : ∑ i, vec S hS.1 i = ((∑ x ∈ S, x : ℕ) : ℤ) := by
  have h := Finset.sum_map Finset.univ (S.orderEmbOfFin hS.1).toEmbedding (fun x : ℕ => x)
  rw [Finset.map_orderEmbOfFin_univ] at h
  rw [h, Nat.cast_sum]
  rfl

/-- the vector of speeds has the same product as `S` -/
lemma vec_prod : ∏ i, vec S hS.1 i = ((S.prod id : ℕ) : ℤ) := by
  have h := Finset.prod_map Finset.univ (S.orderEmbOfFin hS.1).toEmbedding (fun x : ℕ => x)
  rw [Finset.map_orderEmbOfFin_univ] at h
  rw [show S.prod id = ∏ x ∈ S, x from rfl, h, Nat.cast_prod]
  rfl

/-- AM-GM for the eight speeds, natural-number form (`NineSound.Plan9.amgm8`). -/
lemma amgm8S : 8 ^ 8 * S.prod id ≤ (∑ x ∈ S, x) ^ 8 := by
  have h := NineSound.Plan9.amgm8 (vec S hS.1) (vec_pos hS)
  rw [vec_sum hS, vec_prod hS] at h
  exact_mod_cast h

/-- **Strict L1 height at the tight level**: the speeds of a tight primitive 8-set sum to at most `36^7`. -/
lemma tight_sum_bound (h7 : Sext6.LRC 7) (ht : Tight S) : ∑ x ∈ S, x ≤ 36 ^ 7 := by
  by_contra hbig
  push Not at hbig
  have hML : 1 / 9 < ML (vec S hS.1) := by
    by_contra hle
    push Not at hle
    have := Sext6.l1HeightBound_gen 7 36 (by norm_num) (by norm_num) h7 (1 / 9) (by norm_num)
      (vec S hS.1) (vec_pos hS) (vec_primitive hS) hle
    rw [vec_sum hS] at this
    have : ∑ x ∈ S, x ≤ 36 ^ 7 := by exact_mod_cast this
    omega
  obtain ⟨t, h⟩ := time_of_lt_ML hS hML
  exact ht ⟨t, fun v hv => by rw [delta_seven]; exact h v hv⟩

end Speeds

/-! ## Counting -/

/-- the moduli of the count: `8, 9, 5, 7` and the thirty-six primes of the nine-runner proof -/
def moduli : List ℕ := [8, 9, 5, 7] ++ S36L

theorem moduli_coprime : moduli.Pairwise Nat.Coprime := by decide +kernel

/-- the arithmetic: `(36^7)^8 < 8^8 · ∏ moduli` (equivalently `Plan9.numeric9`; ratio about 2.87) -/
theorem moduli_large : (36 ^ 7) ^ 8 < 8 ^ 8 * moduli.prod := by decide +kernel

/-- negative control: every one of the forty moduli is needed (each of `8, 9, 5, 7` and each prime) -/
theorem control_each_modulus_needed : ∀ q ∈ moduli, ¬ (36 ^ 7) ^ 8 < 8 ^ 8 * (moduli.erase q).prod := by
  decide +kernel

/-- negative control: without the sum bound (old count, product `≤ (36^7)^8` only) the moduli do not suffice -/
theorem control_sum_bound_needed : ¬ (36 ^ 7) ^ 8 < moduli.prod := by decide +kernel

/-- negative control: the AM-GM factor is nearly sharp: `7^8` in place of `8^8` already fails -/
theorem control_amgm_factor_needed : ¬ (36 ^ 7) ^ 8 < 7 ^ 8 * moduli.prod := by decide +kernel

/-- pairwise coprime divisors of `n` have product dividing `n` -/
lemma list_prod_dvd {n : ℕ} : ∀ {L : List ℕ}, L.Pairwise Nat.Coprime → (∀ q ∈ L, q ∣ n) → L.prod ∣ n
  | [], _, _ => one_dvd n
  | q :: L, hp, hd => by
    rw [List.pairwise_cons] at hp
    rw [List.prod_cons]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_list_prod_right_iff.2 hp.1)
      (hd q (by simp)) (list_prod_dvd hp.2 fun r hr => hd r (by simp [hr]))

/-- **X9 from the thirty-six certificates** (and `LRC 7`). -/
theorem X9_of_checks (h7 : Sext6.LRC 7) (hd : ∀ p ∈ S36L, lemma7Check 8 p = true) : X9 := by
  intro S hS ht w0 hw0 h9
  have hdiv : ∀ q ∈ moduli, ∃ x ∈ S, q ∣ x := by
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact tight_small_dvd ht 8 (by norm_num) le_rfl
      · exact ⟨w0, hw0, h9⟩
      · exact tight_small_dvd ht 5 (by norm_num) (by norm_num)
      · exact tight_small_dvd ht 7 (by norm_num) (by norm_num)
    · have ok := S36_ok q (mem_S36.2 h)
      exact tight_prime_dvd h7 q ok.1 ok.2.1 (hd q h) hS ht hw0 h9
  have hQ : moduli.prod ∣ S.prod id := list_prod_dvd moduli_coprime fun q hq => by
    obtain ⟨x, hx, h⟩ := hdiv q hq
    exact h.trans (Finset.dvd_prod_of_mem id hx)
  have hpos : 0 < S.prod id := Finset.prod_pos fun x hx => hS.2.1 x hx
  have hle : 8 ^ 8 * S.prod id ≤ (36 ^ 7) ^ 8 :=
    (amgm8S hS).trans (Nat.pow_le_pow_left (tight_sum_bound hS h7 ht) 8)
  exact absurd ((Nat.mul_le_mul_left (8 ^ 8) (Nat.le_of_dvd hpos hQ)).trans hle) (not_le.2 moduli_large)

theorem X9_of_data (h7 : Sext6.LRC 7) (hd : ∀ p ∈ S36L, PrimeData p) : X9 :=
  X9_of_checks h7 fun p hp =>
    check_of_primeData p (S36_ok p (mem_S36.2 hp)).1 (S36_ok p (mem_S36.2 hp)).2.1
      (S36_ok p (mem_S36.2 hp)).2.2 (hd p hp)

end Delta5.N7

#print axioms Delta5.N7.uncovered_time
#print axioms Delta5.N7.tight_prime_dvd
#print axioms Delta5.N7.tight_sum_bound
#print axioms Delta5.N7.X9_of_data
#print axioms Delta5.N7.moduli_large
#print axioms Delta5.N7.control_each_modulus_needed
#print axioms Delta5.N7.control_sum_bound_needed
#print axioms Delta5.N7.control_amgm_factor_needed
