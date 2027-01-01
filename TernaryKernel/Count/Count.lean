/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import TernaryKernel.Count.Asymp
public import TernaryKernel.Core.Defs

/-!
# Counting good members of the family (Proposition 10)
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open Finset Real Filter CoreLib PlaneLib.Conic
open scoped Classical

namespace Cnt

lemma E_dvd (F : Fam) {q : ℕ} (hq : q.Prime)
    (h : q ∣ 2 ∨ q ∣ F.δ ∨ q ∣ F.p ∨ q ∣ F.v ∨ q ∣ F.mod ∨ q ∣ F.D₀) : q ∣ F.E := by
  refine F.E_dvd q hq ?_
  simp only [hq.dvd_mul, or_assoc]; exact h

lemma D0_split (F : Fam) : F.v ^ F.D₀.factorization F.v * (F.D₀ / F.v ^ F.D₀.factorization F.v)
    = F.D₀ := Nat.ordProj_mul_ordCompl_eq_self _ _

/-- The configuration attached to a family. -/
noncomputable def cfg (F : Fam) : Cfg where
  D := F.δ
  v := F.v
  c := F.D₀.factorization F.v
  D1 := F.D₀ / F.v ^ F.D₀.factorization F.v
  E := F.E
  hv := F.v_prime
  hv2 := F.v_ne.1
  hvD := fun h => F.v_ne.2.2 (Int.natCast_dvd_natCast.1 h)
  hc := F.v_prime.factorization_pos_of_dvd F.pos.2.1 F.v_dvd
  hD1 := Nat.ordCompl_pos _ F.pos.2.1
  hE := Nat.pos_of_ne_zero F.pos.2.2
  hvE := E_dvd F F.v_prime (by simp)
  hDE := fun l hl h => E_dvd F hl (Or.inr (Or.inl (Int.natCast_dvd_natCast.1 h)))
  hD1E := fun l hl h => E_dvd F hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (h.trans (Nat.ordCompl_dvd _ _)))))))

lemma cfg_D0 (F : Fam) : (cfg F).D0 = F.D₀ := D0_split F

lemma eq_p (F : Fam) (J : ℕ) {l : ℕ} (hl : l.Prime) (h : (l : ℤ) ∣ (F.A J : ℤ) ^ 2) :
    l = F.p := by
  have : l ∣ (F.p ^ J) ^ 2 := by exact_mod_cast h
  exact (Nat.prime_dvd_prime_iff_eq hl F.p_prime).1 (hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow this))

lemma okT (F : Fam) (J : ℕ) : (cfg F).OkT ((F.A J : ℤ) ^ 2) :=
  ⟨fun h => F.v_ne.2.1 (eq_p F J F.v_prime h), fun l hl h => by
    rw [eq_p F J hl h]; exact E_dvd F F.p_prime (by simp)⟩

/-- Side of the square inside the disc. -/
def side (F : Fam) (J : ℕ) : ℕ := F.A J / (4 * (F.δ + 1))

lemma side_le (F : Fam) (J : ℕ) : side F J ≤ F.A J := Nat.div_le_self _ _

lemma nm_le (F : Fam) (J : ℕ) {z : ℤ × ℤ} (hz : z ∈ box (0, 0) (side F J)) :
    0 ≤ nm F.δ z ∧ 4 * nm F.δ z ≤ (F.A J : ℤ) ^ 2 := by
  rw [mem_box] at hz
  simp only [zero_add] at hz
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hz
  have hs : ((4 * (F.δ + 1) * side F J : ℕ) : ℤ) ≤ F.A J := by
    exact_mod_cast Nat.mul_div_le (F.A J) (4 * (F.δ + 1))
  push_cast at hs
  set s : ℤ := (side F J : ℤ)
  have hδ : (0 : ℤ) ≤ F.δ := by positivity
  have c1 : z.1 ^ 2 ≤ s ^ 2 := by gcongr
  have c2 : z.2 ^ 2 ≤ s ^ 2 := by gcongr
  have c3 : (4 * ((F.δ : ℤ) + 1) * s) ^ 2 ≤ (F.A J : ℤ) ^ 2 := by gcongr
  have c4 : 4 * ((F.δ : ℤ) + 1) ≤ (4 * ((F.δ : ℤ) + 1)) ^ 2 := by nlinarith
  have c5 := mul_le_mul_of_nonneg_right c4 (sq_nonneg s)
  have c6 := mul_le_mul_of_nonneg_left c2 hδ
  unfold nm
  constructor
  · positivity
  · nlinarith

lemma cong_dvd {F : Fam} {r z : ℤ × ℤ} (hp : F.p ∣ F.mod) (h1 : (F.p : ℤ) ∣ r.1 - 1)
    (h2 : (F.p : ℤ) ∣ r.2) (hz : F.Cong r z) : (F.p : ℤ) ∣ z.1 - 1 ∧ (F.p : ℤ) ∣ z.2 := by
  have hp' : (F.p : ℤ) ∣ F.mod := Int.natCast_dvd_natCast.2 hp
  exact ⟨by simpa using dvd_add (hp'.trans hz.1) h1, by simpa using dvd_add (hp'.trans hz.2) h2⟩

lemma mem_of (F : Fam) {J : ℕ} (hJ : 1 ≤ J) {r z : ℤ × ℤ} (hr : F.Ok J r)
    (hz : z ∈ box (0, 0) (side F J)) (hc : F.Cong r z) :
    Mem (cfg F) ((F.A J : ℤ) ^ 2) (F.A J ^ 2) z (F.M J z) := by
  obtain ⟨m, hm, hcop⟩ := hr.2.2.2 z hc
  obtain ⟨n0, n1⟩ := nm_le F J hz
  have hA : (0 : ℤ) < F.A J := by exact_mod_cast pow_pos F.p_prime.pos J
  have hD0 : (0 : ℤ) < F.D₀ := by exact_mod_cast Nat.pos_of_ne_zero F.pos.2.1
  have hA2 : (0 : ℤ) < (F.A J : ℤ) ^ 2 := by positivity
  have hm0 : 0 < m := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hD0.le (not_lt.1 h)
    linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hM : F.M J z = m := by
    unfold Fam.M; rw [hm, Int.mul_ediv_cancel_left _ hD0.ne']; rfl
  rw [hM]
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hcop' : m.Coprime F.E := Nat.isCoprime_iff_coprime.1 hcop
  have hnd : ∀ l, l.Prime → l ∣ m → ¬ l ∣ F.E := fun l hl hd he =>
    hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop' hd he)
  refine ⟨?_, hm0', ?_, ⟨hm0', fun l hl hd => ?_⟩, fun h => hnd _ F.v_prime h (cfg F).hvE⟩
  · rw [cfg_D0]; exact hm
  · have : (m : ℤ) ≤ (F.A J : ℤ) ^ 2 := by nlinarith
    exact_mod_cast this
  · refine Cfg.good_of_not_dvd (okT F J) hl ?_ (hnd l hl hd)
    rintro rfl
    exact hnd 2 hl hd (E_dvd F hl (Or.inl dvd_rfl))

lemma badP_iff {v j q : ℕ} : BadP (v ^ j) q ↔ BadPrime v j q := by
  simp [BadP, Sv.InCls, BadPrime]

/-- The points of the class of `r` in the square. -/
noncomputable def pts (F : Fam) (J : ℕ) (r : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (box (0, 0) (side F J)).filter fun z => red F.mod z ∈ ({red F.mod r} : Finset (ℤ × ℤ))

lemma mem_pts {F : Fam} {J : ℕ} {r z : ℤ × ℤ} :
    z ∈ pts F J r ↔ z ∈ box (0, 0) (side F J) ∧ F.Cong r z := by
  rw [pts, mem_filter, mem_singleton, red_eq_iff]; rfl

lemma card_pts (F : Fam) (J : ℕ) (r : ℤ × ℤ)
    (h : 4 * (4 * (F.δ + 1)) * F.mod ≤ F.A J) :
    (F.A J : ℝ) ^ 2 / (16 * (4 * (F.δ + 1)) * F.mod) ^ 2 ≤ (pts F J r).card := by
  have hmod : 0 < F.mod := Nat.pos_of_ne_zero F.pos.1
  have := (abs_le.1 (card_box_classes (0, 0) (side F J) hmod {red F.mod r}
    (singleton_subset_iff.2 (red_mem hmod r)))).1
  rw [card_singleton, Nat.cast_one, one_mul, one_mul] at this
  set k := 4 * (F.δ + 1) with hk
  have hk0 : 0 < k := by positivity
  have hs : 4 * F.mod ≤ side F J := (Nat.le_div_iff_mul_le hk0).2 (by
    calc 4 * F.mod * k = 4 * k * F.mod := by ring
      _ ≤ _ := h)
  have hs2 : F.A J ≤ 2 * k * side F J := by
    have h1 := Nat.lt_mul_div_succ (F.A J) hk0
    change F.A J < k * (side F J + 1) at h1
    have : k * (side F J + 1) ≤ k * (2 * side F J) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  set x : ℝ := (side F J : ℝ) / F.mod with hx
  have hmod' : (0 : ℝ) < F.mod := by exact_mod_cast hmod
  have hx4 : 4 ≤ x := by rw [hx, le_div_iff₀ hmod']; exact_mod_cast hs
  have hlow : (x / 2) ^ 2 ≤ (pts F J r).card := by
    unfold pts; nlinarith
  refine le_trans ?_ hlow
  rw [← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have hkk : (4 * ((F.δ : ℝ) + 1)) = k := by rw [hk]; push_cast; ring
  rw [hkk, div_le_iff₀ (by positivity)]
  have : (F.A J : ℝ) ≤ 2 * k * side F J := by exact_mod_cast hs2
  calc (F.A J : ℝ) ≤ 2 * k * side F J := this
    _ ≤ 8 * k * side F J := by gcongr; norm_num
    _ = _ := by rw [hx]; field_simp; ring

/-- The count for every exponent `κ > 0`. -/
theorem count_rpow (F : Fam) {κ : ℝ} (hκ : 0 < κ) : ∃ (c C : ℝ), 0 < c ∧
    ∀ᶠ J : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ (F.v : ℝ) ^ j ≤ C * (J : ℝ) ^ κ ∧ ∀ r, F.Ok J r →
      ∃ S : Finset (ℤ × ℤ), c * (F.A J : ℝ) ^ 2 ≤ S.card ∧ ∀ z ∈ S, F.Member J j r z := by
  set c : ℝ := 1 / (16 * (4 * (F.δ + 1)) * F.mod) ^ 2 with hc
  have hmod : (0 : ℝ) < F.mod := by exact_mod_cast Nat.pos_of_ne_zero F.pos.1
  have hc0 : 0 < c := by positivity
  set η := min κ 1 with hη
  have hη0 : 0 < η := lt_min hκ one_pos
  obtain ⟨C, hC0, hC⟩ := bad_small (cfg F) (ε := c / 2) (by positivity) hη0 (min_le_right _ _)
  have hlp : 0 < log F.p := log_pos (by exact_mod_cast F.p_prime.one_lt)
  refine ⟨c / 2, C * log F.p ^ η, by positivity, ?_⟩
  have htend : Tendsto (fun J : ℕ => F.A J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt F.p_prime.one_lt
  filter_upwards [htend.eventually hC, eventually_ge_atTop 1,
    htend.eventually_ge_atTop (4 * (4 * (F.δ + 1)) * F.mod)] with J ⟨j, hj, hjC, hbad⟩ hJ hA
  refine ⟨j, hj, ?_, fun r hr => ?_⟩
  · rw [Fam.A, Nat.cast_pow, log_pow, mul_rpow (by positivity) hlp.le] at hjC
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    calc (F.v : ℝ) ^ j ≤ C * ((J : ℝ) ^ η * log F.p ^ η) := hjC
      _ ≤ C * ((J : ℝ) ^ κ * log F.p ^ η) := by
        gcongr
        exact min_le_left _ _
      _ = _ := by ring
  set B := (pts F J r).filter fun z => IsBad (F.v ^ j) (F.M J z) with hB
  have h1 := hbad _ (okT F J) (F.A J ^ 2) (0, 0) (side F J) B (F.M J) (side_le F J) le_rfl
    (fun z hz => (mem_pts.1 (mem_filter.1 hz).1).1) fun z hz => by
      obtain ⟨hz, hb⟩ := mem_filter.1 hz
      exact ⟨mem_of F hJ hr (mem_pts.1 hz).1 (mem_pts.1 hz).2, hb⟩
  have h2 := card_pts F J r hA
  rw [div_eq_inv_mul, ← one_div] at h2
  have h3 : ((pts F J r).card : ℝ) = B.card +
      ((pts F J r).filter fun z => ¬ IsBad (F.v ^ j) (F.M J z)).card := by
    exact_mod_cast (card_filter_add_card_filter_not _).symm
  refine ⟨(pts F J r).filter fun z => ¬ IsBad (F.v ^ j) (F.M J z), ?_, fun z hz => ?_⟩
  · rw [← hc] at h2; linarith
  · obtain ⟨hz, hb⟩ := mem_filter.1 hz
    obtain ⟨hbox, hcong⟩ := mem_pts.1 hz
    obtain ⟨d1, d2⟩ := cong_dvd hr.2.2.1 hr.1 hr.2.1 hcong
    refine ⟨hcong, ⟨d1, d2, (nm_le F J hbox).2⟩, fun q hq hbq => hb ⟨q, ?_⟩⟩
    exact ⟨Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, badP_iff.2 hbq⟩

end Cnt

open Cnt

theorem count : CoreLib.Contract.Count := fun F _ hκ => count_rpow F hκ

end PlaneLib
