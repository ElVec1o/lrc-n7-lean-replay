import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV7

/-!
# N7.WLeafRV8: `jv_ok`, the packed `(jf, validity table)` equals the semantic one (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma jv_ok (H : Hdr) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1) (sN : ℕ) (hsc : H.sc = (sN : ℤ)) (hs2 : 2 ≤ sN)
    (hn : H.n ≤ p.L) (k : ℕ) (hk : k < H.n) (bid : ℕ)
    (hB : 4 * (2 ^ (H.n + 1) + 3 * (sN : ℤ) + 6 * (H.n : ℤ)) < (p.beta : ℤ)) :
    JvOK p H.nv (jvP H p sN bid k) (jvSem H bid k) := by
  have hcn : H.n - 1 - k < H.n := by omega
  have hkc : k + (H.n - 1 - k) < p.L := by omega
  have hcle : ((H.n - 1 - k : ℕ) : ℤ) ≤ (H.n : ℤ) := by exact_mod_cast hcn.le
  have hp2 : (2 : ℤ) ^ (H.n - 1 - k + 1) ≤ 2 ^ (H.n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp0 : (0 : ℤ) < 2 ^ (H.n + 1) := by positivity
  have hp1 : (0 : ℤ) < 2 ^ (H.n - 1 - k + 1) := by positivity
  have hsz : (2 : ℤ) ≤ (sN : ℤ) := by exact_mod_cast hs2
  have hc0 : (0 : ℤ) ≤ ((H.n - 1 - k : ℕ) : ℤ) := Nat.cast_nonneg _
  by_cases hb : 0 < bid
  · unfold jvP
    rw [if_pos hb, jvSem_pos H bid k hb, hsc]
    have hB1 : 4 * (3 * (sN : ℤ) + 6 * ((H.n - 1 - k : ℕ) : ℤ)) < (p.beta : ℤ) := by linarith
    have hjf := jfEs_abs bid k (H.n - 1 - k)
    have hfit4 : 4 * (((jfEs bid k (H.n - 1 - k)).map fun e => |e.2|).sum) < (p.beta : ℤ) := by linarith
    have hef := ent_fit p H.nv hL _ hfit4
    refine ⟨(jf_lz p H.nv hL bid k _ hkc).symm, ?_, hef, ?_, ?_⟩
    · intro l hl
      rw [cf_ent H.nv _ l (by omega)]
      apply Sf_nonneg
      intro e he
      simp only [jfEs, List.mem_map, List.mem_range] at he
      obtain ⟨q, _, rfl⟩ := he
      have : (0 : ℤ) ≤ ((dN bid q : ℕ) : ℤ) := Nat.cast_nonneg _
      simp only []; linarith
    · have := valPos_tab p hp H.nv hL sN bid k (H.n - 1 - k) hkc hB1 (H.n - 1 - k) le_rfl
      simpa [List.map_map, Function.comp, hsc] using this
    · intro r hr
      simp only [List.mem_map, List.mem_range] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      exact (valRow_pack p hp H.nv hL sN bid k (H.n - 1 - k) q hq hkc hB1).1
  · unfold jvP
    rw [if_neg hb, jvSem_zero H bid k hb hk, hsc]
    have hB2 : 4 * (2 ^ (H.n - 1 - k + 1) + (sN : ℤ)) < (p.beta : ℤ) := by linarith
    have hZ := zinv_all p hp H.nv hL sN H.n (H.n - 1 - k) hs2 hn hcn hB2 (H.n - 1 - k) le_rfl
    obtain ⟨hlz, hbnd, htab, hfit, hflag, hlen⟩ := hZ
    refine ⟨hlz, fun l hl => (hbnd l hl).1, ⟨⟨by rw [hlen]; omega, fun l hl => ?_⟩, fun l hl => ?_⟩, htab, hfit⟩
    · have := hbnd l hl
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]
    · have := hbnd l hl
      rw [abs_of_nonneg this.1]; linarith [this.2]

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.jv_ok
