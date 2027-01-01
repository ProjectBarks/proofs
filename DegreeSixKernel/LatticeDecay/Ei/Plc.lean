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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Deep
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Places of the centre above a rational prime. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open WithZero

variable {Z : Setup} {I : Invol Z} {v : Place} {V : Finset Place}

theorem gq_int_iff' (z : ℤ) (n : ℕ) : GQ v n z ↔ (v.prime : ℤ) ^ n ∣ z := by
  unfold GQ; rw [Rat.cast_intCast]; exact vdeep_intCast_iff z n

theorem memQ' (v : Place) (n : ℤ) : (n : 𝓞 ℚ) ∈ v.asIdeal ↔ (v.prime : ℤ) ∣ n := by
  rw [Ord.asIdeal_eq, Ideal.mem_span_singleton]
  have := map_dvd_iff Rat.ringOfIntegersEquiv (a := (v.prime : 𝓞 ℚ)) (b := (n : 𝓞 ℚ))
  simpa using this.symm

theorem abvQ' {m : ℕ} {v : Place} : Abv m v ↔ v.prime ∣ m := by
  rw [abv_iff, ← Int.natCast_dvd_natCast, ← memQ', Int.cast_natCast]

theorem vlQ_prime' (v : Place) : vl v (v.prime : ℚ) = exp (-1) := by
  rw [← Ord.valued_ratCast (v := v), Rat.cast_natCast, Ord.valued_prime]

theorem modV_single (v : Place) : modV {v} = v.prime := Finset.prod_singleton _ _

theorem dvd_modV_of_sub {W : Finset Place} (h : V ⊆ W) : modV V ∣ modV W :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

section K
variable {K : Type} [Field K] [NumberField K]

/-- The place of `ℚ` below `w`. -/
abbrev und (w : Pl K) : Place := w.under (𝓞 ℚ)

theorem abvW' {m : ℕ} {w : Pl K} : Abv m w ↔ (und w).prime ∣ m :=
  (abv_under (K := ℚ) w).symm.trans abvQ'

theorem abv_modV' {w : Pl K} : Abv (modV V) w ↔ und w ∈ V := abvW'.trans dvd_modV

theorem abv_one' {w : Pl K} : Abv (modV {v}) w ↔ und w = v := abv_modV'.trans Finset.mem_singleton

theorem exists_und (K : Type) [Field K] [NumberField K] (v : Place) : ∃ w : Pl K, und w = v :=
  IsDedekindDomain.HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 K) v

theorem memW' (w : Pl K) (n : ℤ) : (n : 𝓞 K) ∈ w.asIdeal ↔ ((und w).prime : ℤ) ∣ n := by
  rw [← memQ', IsDedekindDomain.HeightOneSpectrum.under_asIdeal, Ideal.under_def,
    Ideal.mem_comap, map_intCast]

theorem vlz_lt' {w : Pl K} {n : ℤ} : vl w (n : K) < 1 ↔ ((und w).prime : ℤ) ∣ n := by
  have := w.valuation_lt_one_iff_mem (K := K) (n : 𝓞 K)
  rw [memW'] at this; simpa using this

theorem vlz_one' {w : Pl K} {n : ℤ} (h : ¬ ((und w).prime : ℤ) ∣ n) : vl w (n : K) = 1 :=
  le_antisymm (vl_intCast_le w n) (not_lt.1 (mt vlz_lt'.1 h))

theorem vl_exact' {w : Pl K} {n : ℤ} (h1 : ((und w).prime : ℤ) ∣ n)
    (h2 : ¬ ((und w).prime : ℤ) ^ 2 ∣ n) : vl w (n : K) = vl w ((und w).prime : K) := by
  obtain ⟨k, rfl⟩ := h1
  have hk : ¬ ((und w).prime : ℤ) ∣ k := fun h ↦ h2 (by rw [pow_two]; exact mul_dvd_mul_left _ h)
  rw [Int.cast_mul, map_mul, vlz_one' hk, mul_one, Int.cast_natCast]

theorem vlW_rat' (w : Pl K) (q : ℚ) :
    vl w (q : K) = vl (und w) q ^ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
  rw [← vl_algebraMap]; rfl

theorem vl_rat_one {w w' : Pl K} (h : und w = und w') (q : ℚ) :
    vl w (q : K) = 1 ↔ vl w' (q : K) = 1 := by
  rw [vlW_rat', vlW_rat', h, pow_eq_one_iff_of_nonneg zero_le (ram_ne_zero (und w) w),
    pow_eq_one_iff_of_nonneg zero_le (ram_ne_zero (und w') w')]

theorem vl_prime_unr {w : Pl K} [Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal] :
    vl w ((und w).prime : K) = exp (-1) := by
  have := vlW_rat' w (und w).prime
  rwa [Rat.cast_natCast, vlQ_prime', Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 ℚ), pow_one] at this

theorem sm_rat {m k : ℕ} {q : ℚ} : Sm m k (q : K) ↔ Sm m k q := sm_algebraMap_iff (K := ℚ) (L := K)

theorem sm_zero_iff {m : ℕ} {x : K} : Sm m 0 x ↔ ∀ w : Pl K, Abv m w → vl w x ≤ 1 := by
  simp [Sm]

theorem gq_iff_sm {k : ℕ} {q : ℚ} : GQ v k q ↔ Sm (modV {v}) k q := by
  rw [show Sm (modV {v}) k q ↔ ∀ w ∈ ({v} : Finset Place), GQ w k q from AM.sm_modV]; simp

/-- `x` is a unit at every place above `v`. -/
def Un1 (v : Place) (x : K) : Prop := ∀ w : Pl K, und w = v → vl w x = 1

theorem un1_one : Un1 v (1 : K) := fun w _ ↦ map_one _
theorem Un1.mul {x y : K} (hx : Un1 v x) (hy : Un1 v y) : Un1 v (x * y) := fun w hw ↦ by
  rw [map_mul, hx w hw, hy w hw, one_mul]
theorem Un1.inv {x : K} (hx : Un1 v x) : Un1 v x⁻¹ := fun w hw ↦ by rw [map_inv₀, hx w hw, inv_one]
theorem Un1.div {x y : K} (hx : Un1 v x) (hy : Un1 v y) : Un1 v (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv
theorem Un1.pow {x : K} (hx : Un1 v x) (n : ℕ) : Un1 v (x ^ n) := fun w hw ↦ by
  rw [map_pow, hx w hw, one_pow]
theorem Un1.zpow {x : K} (hx : Un1 v x) (n : ℤ) : Un1 v (x ^ n) := fun w hw ↦ by
  rw [map_zpow₀, hx w hw, one_zpow]

theorem Un1.sm {x : K} (hx : Un1 v x) : Sm (modV {v}) 0 x :=
  sm_zero_iff.2 fun w hw ↦ (hx w (abv_one'.1 hw)).le

theorem vl_eq_one_of_le {w : Pl K} {x : K} (hx : x ≠ 0) (h : vl w x ≤ 1) (h' : vl w x⁻¹ ≤ 1) :
    vl w x = 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (vl_ne_zero w hx))] at h'
  exact le_antisymm h h'

theorem un1_of_sm {x : K} (hx : x ≠ 0) (h : Sm (modV {v}) 0 x) (h' : Sm (modV {v}) 0 x⁻¹) :
    Un1 v x := fun w hw ↦ vl_eq_one_of_le hx (h.le_one (abv_one'.2 hw)) (h'.le_one (abv_one'.2 hw))

theorem un1_of_nr {k : ℕ} {x : K} (h : Nr (modV V) (k + 1) x) (hv : v ∈ V) : Un1 v x :=
  fun w hw ↦ h.unit k.succ_ne_zero (abv_modV'.2 (hw ▸ hv))

theorem finite_not_un1 {x : K} (hx : x ≠ 0) : {v : Place | ¬ Un1 v x}.Finite :=
  ((finite_not_unit hx).image und).subset fun v hv ↦ by
    simp only [Un1, Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨w, rfl, h⟩ := hv
    exact ⟨w, h, rfl⟩

theorem vl_eq_of_sub_lt {w : Pl K} {x a : K} (h : vl w (x - a) < vl w a) : vl w x = vl w a := by
  have := Valuation.map_add_eq_of_lt_left (vl w) h
  rwa [add_sub_cancel] at this

/-- An element with prescribed valuations on a finite set. -/
theorem exists_vl_eq (S : Finset (Pl K)) (a : Pl K → K) (ha : ∀ w ∈ S, a w ≠ 0) :
    ∃ x : K, ∀ w ∈ S, vl w x = vl w (a w) :=
  (BN.exists_approx S a (fun w ↦ vl w (a w)) fun w hw ↦ vl_ne_zero w (ha w hw)).imp
    fun x hx w hw ↦ vl_eq_of_sub_lt (hx w hw)

theorem exists_zpow_eq {w : Pl K} {π x : K} (hπ : vl w π = exp (-1)) (hx : x ≠ 0) :
    ∃ n : ℤ, vl w (π ^ n) = vl w x := by
  refine ⟨-log (vl w x), ?_⟩
  rw [map_zpow₀, hπ, ← exp_zsmul]
  simp [exp_log (vl_ne_zero w hx)]

/-- The places above `V`. -/
def plV (K : Type) [Field K] [NumberField K] (V : Finset Place) : Finset (Pl K) :=
  abvSet K (modV V)

theorem mem_plV {w : Pl K} : w ∈ plV K V ↔ und w ∈ V := (mem_abvSet (modV_ne V)).trans abv_modV'

end K

namespace Cen
variable (E : Cen I)

/-- The conjugation of `F` as a `ℚ`-automorphism. -/
def cjA : E.F ≃ₐ[ℚ] E.F := AlgEquiv.ofRingEquiv (f := E.cjF) fun q ↦ by simp

theorem exists_cjpl (w : Pl E.F) : ∃ w' : Pl E.F, und w' = und w ∧ ∀ x, vl w (E.cjF x) = vl w' x := by
  obtain ⟨w', h⟩ := MN.exists_pull E.cjA w
  refine ⟨w', ?_, h⟩
  have h1 : Abv (modV {und w}) w := abv_one'.2 rfl
  have h2 := h (modV {und w} : E.F)
  rw [map_natCast] at h2
  exact abv_one'.1 (show Abv _ w' by rw [Abv, ← h2]; exact h1)

theorem sm_cjF {m k : ℕ} {c : E.F} (h : Sm m k c) : Sm m k (E.cjF c) := Sm.aut E.cjA h
theorem nr_cjF {m k : ℕ} {c : E.F} (h : Nr m k c) : Nr m k (E.cjF c) := Nr.aut E.cjA h

theorem un1_cjF {c : E.F} (h : Un1 v c) : Un1 v (E.cjF c) := fun w hw ↦ by
  obtain ⟨w', e, h'⟩ := E.exists_cjpl w
  rw [h']; exact h w' (e.trans hw)

theorem sm_norm {m : ℕ} {c : E.F} (h : Sm m 0 c) : Sm m 0 (Algebra.norm ℚ c) := by
  rw [← sm_rat (K := E.F), norm_eq_aux]; exact h.mul (E.sm_cjF h)

theorem vl_norm (w : Pl E.F) (c : E.F) :
    vl w (Algebra.norm ℚ c : E.F) = vl w c * vl w (E.cjF c) := by rw [norm_eq_aux, map_mul]

theorem cjF_ne {c : E.F} (h : c ≠ 0) : E.cjF c ≠ 0 := (map_ne_zero E.cjF).2 h

/-- Every place above `und w` is `w` or its conjugate. -/
theorem eq_or_eq_cj {w w' u : Pl E.F} (hw' : und w' = und w)
    (h : ∀ x, vl w (E.cjF x) = vl w' x) (hu : und u = und w) : u = w ∨ u = w' := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨x, hx⟩ := exists_vl_eq (plV E.F {und w})
    (fun t ↦ if t = u then ((und w).prime : E.F) else 1) fun t _ ↦ by
      split_ifs
      · exact Nat.cast_ne_zero.2 (prime_prime _).ne_zero
      · exact one_ne_zero
  have hm : ∀ t : Pl E.F, und t = und w → t ∈ plV E.F {und w} := fun t ht ↦ by
    rw [mem_plV, Finset.mem_singleton]; exact ht
  have h5 : ∀ t : Pl E.F, und t = und w → vl t ((und w).prime : E.F) < 1 := fun t ht ↦ by
    rw [← ht]; exact abvW'.2 dvd_rfl
  have h1 := hx u (hm u hu)
  have h2 := hx w (hm w rfl)
  have h3 := hx w' (hm w' hw')
  rw [if_pos rfl] at h1
  rw [if_neg hn.1.symm, map_one] at h2
  rw [if_neg hn.2.symm, map_one] at h3
  have h4 : vl w (Algebra.norm ℚ x : E.F) = 1 := by rw [vl_norm, h, h2, h3, one_mul]
  rw [vl_rat_one hu.symm, vl_norm, h1] at h4
  obtain ⟨u', eu, hu'⟩ := E.exists_cjpl u
  rw [hu'] at h4
  have h6 := hx u' (hm u' (eu.trans hu))
  refine (mul_lt_one_of_lt_of_le (h5 u hu) (?_ : vl u' x ≤ 1)).ne h4
  rw [h6]; split_ifs
  · exact (h5 u' (eu.trans hu)).le
  · exact (map_one _).le

/-- A pair of conjugate places above `v`. -/
theorem exists_pair (v : Place) : ∃ w w' : Pl E.F, und w = v ∧ und w' = v ∧
    (∀ x, vl w (E.cjF x) = vl w' x) ∧ (∀ x, vl w' (E.cjF x) = vl w x) ∧
    ∀ u : Pl E.F, und u = v → u = w ∨ u = w' := by
  obtain ⟨w, rfl⟩ := exists_und E.F v
  obtain ⟨w', e, h⟩ := E.exists_cjpl w
  exact ⟨w, w', rfl, e, h, fun x ↦ by rw [← h, cjF_cjF], fun u hu ↦ E.eq_or_eq_cj e h hu⟩

theorem un1_pair {w w' : Pl E.F} (h : ∀ u : Pl E.F, und u = v → u = w ∨ u = w') {x : E.F}
    (h1 : vl w x = 1) (h2 : vl w' x = 1) : Un1 v x := fun u hu ↦ by
  rcases h u hu with rfl | rfl <;> assumption

theorem vl_norm_one {w : Pl E.F} {c : E.F} (h : Un1 (und w) (Algebra.norm ℚ c)) :
    vl w c * vl w (E.cjF c) = 1 := by
  rw [← vl_norm, vlW_rat', h (und w) rfl, one_pow]

/-- Hilbert 90 up to units. -/
theorem exists_h90_un1 {d : E.F} (hd : d ≠ 0) (h : Un1 v (Algebra.norm ℚ d)) :
    ∃ f : E.F, f ≠ 0 ∧ Un1 v (d / (f / E.cjF f)) := by
  classical
  obtain ⟨w, w', rfl, e, h1, h2, hall⟩ := E.exists_pair v
  have hn := E.vl_norm_one h
  rw [h1] at hn
  by_cases hw : w' = w
  · subst hw
    rw [← sq] at hn
    have hn1 : vl w' d = 1 := (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 hn
    exact ⟨1, one_ne_zero, by simpa using E.un1_pair hall hn1 hn1⟩
  obtain ⟨f, hf⟩ := exists_vl_eq ({w, w'} : Finset (Pl E.F)) (fun t ↦ if t = w then d else 1)
    fun t _ ↦ by split_ifs <;> simp [hd]
  have f1 := hf w (by simp)
  have f2 := hf w' (by simp)
  rw [if_pos rfl] at f1
  rw [if_neg hw, map_one] at f2
  have hf0 : f ≠ 0 := by rintro rfl; simp at f2
  refine ⟨f, hf0, E.un1_pair hall ?_ ?_⟩
  · rw [map_div₀, map_div₀, h1, f1, f2, div_one, div_self (vl_ne_zero w hd)]
  · rw [map_div₀, map_div₀, h2, f1, f2, one_div, div_inv_eq_mul, mul_comm, hn]

/-- Exact Hilbert 90. -/
theorem exists_h90 {d : E.F} (hd : d * E.cjF d = 1) : ∃ f : E.F, f ≠ 0 ∧ f / E.cjF f = d := by
  by_cases h : d = -1
  · refine ⟨E.ω, fun e ↦ s_ne I (by rw [← E.ιF_ω, e, map_zero]), ?_⟩
    have : E.ω ≠ 0 := fun e ↦ s_ne I (by rw [← E.ιF_ω, e, map_zero])
    rw [cjF_ω, h]; field_simp
  · have h0 : d + 1 ≠ 0 := fun e ↦ h (eq_neg_of_add_eq_zero_left e)
    exact ⟨d + 1, h0, by rw [div_eq_iff (E.cjF_ne h0), map_add, map_one]; linear_combination -hd⟩

end Cen

end

end LatticeDecay.Ei
end
