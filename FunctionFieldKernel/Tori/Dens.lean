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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Tori.Ray
public import FunctionFieldKernel.Quadratic.Cheb

/-! A lower bound for the density of the places of a quadratic extension above a Frobenius class. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Tori

open ClassField Inputs.Quadratic Filter
open scoped Topology

noncomputable section

open Classical

/-- Character expansion: if every nontrivial signed sum is bounded, the set cut out by
consistent sign conditions has lower density at least `2^{-|κ|}`. -/
theorem dense_of_expansion {ι κ : Type} [Fintype κ] (Z : ZSys ι)
    (hZ : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |Z.zs Set.univ s - lam s| ≤ M)
    (A : κ → Set ι) (ε : κ → Prop) (P : Finset κ → Set ι) (Tr : Finset κ → Prop) (B : Set ι)
    (hB : B.Finite) (h0 : Tr ∅)
    (hP : ∀ T i, i ∉ B → (i ∈ P T ↔ Even (T.filter fun j => i ∉ A j).card))
    (hT : ∀ T, Tr T → P T = Set.univ ∧ Even (T.filter fun j => ¬ ε j).card)
    (hN : ∀ T, ¬ Tr T → ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |sg Z (P T) s| ≤ M) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), lam s ≤ 2 ^ Fintype.card κ * Z.zs {i | i ∉ B ∧ ∀ j, i ∈ A j ↔ ε j} s + M := by
  set c : Finset κ → ℝ := fun T => ∏ j ∈ T, pm (ε j) with hc
  obtain ⟨M, hM⟩ := hZ
  have hlow : LowB fun s => ∑ T ∈ Finset.univ.erase (∅ : Finset κ), c T * sg Z (P T) s := by
    refine LowB.sum _ (fun T s => c T * sg Z (P T) s) fun T _ => ?_
    by_cases h : Tr T
    · refine ⟨M, ?_⟩
      filter_upwards [hM, tendsto_lam.eventually_ge_atTop 0] with s hs _
      simp only [hc, prod_pm, pm_pos (hT T h).2, one_mul, (hT T h).1, sg]
      linarith [(abs_le.1 hs).1]
    · obtain ⟨N, hN⟩ := hN T h
      refine ⟨N, ?_⟩
      filter_upwards [hN] with s hs
      obtain ⟨h1, h2⟩ := abs_le.1 hs
      simp only [hc, prod_pm]
      unfold pm; split_ifs <;> linarith
  obtain ⟨N, hN'⟩ := hlow
  set R : Set ι := {i | i ∉ B ∧ ∀ j, i ∈ A j ↔ ε j}
  have hup : ∀ s, 1 < s → ∑ T, c T * sg Z (P T) s ≤ 2 ^ Fintype.card κ * Z.zs (R ∪ B) s := by
    intro s hs
    refine hasSum_le (fun i => ?_) (hasSum_sum fun T _ => (hasSum_sg Z (P T) hs).mul_left (c T))
      ((Z.hasSum_zs (R ∪ B) hs).mul_left _)
    simp only [← mul_assoc, ← Finset.sum_mul]
    have w0 := Z.wt_nonneg s i
    by_cases hi : i ∈ B
    · rw [Set.indicator_of_mem (Set.mem_union_right _ hi)]
      gcongr
      calc ∑ T, c T * pm (i ∈ P T) ≤ ∑ _T : Finset κ, (1 : ℝ) := Finset.sum_le_sum fun T _ => by
            simp only [hc, prod_pm]; unfold pm; split_ifs <;> norm_num
        _ = _ := by simp
    · have e : ∑ T, c T * pm (i ∈ P T) = ∏ j, (1 + pm (ε j) * pm (i ∈ A j)) := by
        rw [Finset.prod_one_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_mul_distrib, prod_pm T fun j => i ∈ A j, hP T i hi]
      rw [e]
      by_cases hR : ∀ j, i ∈ A j ↔ ε j
      · rw [Set.indicator_of_mem (show i ∈ R ∪ B from Or.inl ⟨hi, hR⟩)]
        refine mul_le_mul_of_nonneg_right (le_of_eq ?_) w0
        rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)) fun j _ => by
          rw [hR j]; unfold pm; split_ifs <;> norm_num]
        simp
      · rw [Set.indicator_of_notMem (show i ∉ R ∪ B from fun h => h.elim (fun h => hR h.2) hi)]
        obtain ⟨j, hj⟩ := not_forall.1 hR
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by unfold pm; split_ifs <;> simp_all)]
        simp
  obtain ⟨M', hM'⟩ := Z.zs_le_add_finite (A := R ∪ B) (B := R) hB le_rfl
  have h2 : (0 : ℝ) < 2 ^ Fintype.card κ := by positivity
  refine ⟨M + N + 2 ^ Fintype.card κ * M', ?_⟩
  filter_upwards [hM, hN', self_mem_nhdsWithin] with s h3 h4 (hs : 1 < s)
  have h5 := hup s hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset κ))] at h5
  have e0 : c ∅ * sg Z (P ∅) s = Z.zs Set.univ s := by
    rw [(hT ∅ h0).1]; simp only [hc, Finset.prod_empty, sg]; ring
  rw [e0] at h5
  have h6 := mul_le_mul_of_nonneg_left (hM' s hs) h2.le
  linarith [(abs_le.1 h3).1]

variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K] [FF F K] [Finite F]
  [NeZero (2 : K)]

/-- The places at which the `b j` are units with the prescribed square classes. -/
def Pat {κ : Type} (b : κ → Kˣ) (ε : κ → Prop) : Set (Pl F K) :=
  {v | ∀ j, v.ord (b j) = 0 ∧ (b j ∈ lsq v ↔ ε j)}

theorem dense_pattern {κ : Type} [Fintype κ] (b : κ → Kˣ) (ε : κ → Prop)
    (hc : ∀ T : Finset κ, (∏ j ∈ T, b j) ∈ pws 2 Kˣ → Even (T.filter fun j => ¬ ε j).card) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      lam s ≤ 2 ^ Fintype.card κ * (zsys F K).zs (Pat b ε) s + M := by
  obtain ⟨M, hM⟩ := dense_of_expansion (zsys F K) (abs_zall_sub_lam F K)
    (fun j => {v | b j ∈ lsq v}) ε
    (fun T => {v | (∏ j ∈ T, b j) ∈ lsq v}) (fun T => (∏ j ∈ T, b j) ∈ pws 2 Kˣ)
    {v | ∃ j, v.ord (b j) ≠ 0} ((Set.finite_iUnion fun j => finite_ord_ne (F := F) (b j)).subset
      fun v ⟨j, hj⟩ => Set.mem_iUnion.2 ⟨j, hj⟩) (by simp) (fun T v hv => by
        have hv' : ∀ j, v.ord (b j) = 0 := fun j => not_not.1 fun h => hv ⟨j, h⟩
        simpa using (prod_unit T b fun j _ => hv' j).2)
    (fun T hT => ⟨Set.eq_univ_of_forall fun v => pws_le_lpow hT, hc T hT⟩)
    fun T hT => abs_sg_le hT
  refine ⟨M, ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with s h (hs : 1 < s)
  convert h using 4
  ext v
  exact ⟨fun h => ⟨fun ⟨j, hj⟩ => hj (h j).1, fun j => (h j).2⟩,
    fun ⟨h1, h2⟩ j => ⟨not_not.1 fun h => h1 ⟨j, h⟩, h2 j⟩⟩

theorem prod_option {κ M : Type} [CommMonoid M] (d : M) (b : κ → M) (T : Finset (Option κ)) :
    ∏ o ∈ T, o.elim d b = (if none ∈ T then d else 1) * ∏ i ∈ T.eraseNone, b i := by
  rw [show ∏ i ∈ T.eraseNone, b i = ∏ o ∈ T.erase none, o.elim d b by
    rw [← Finset.map_some_eraseNone, Finset.prod_map]; rfl]
  split_ifs with h
  · exact (Finset.mul_prod_erase T (fun o => o.elim d b) h).symm
  · rw [Finset.erase_eq_of_notMem h, one_mul]

/-- The places of `K(√d)` above a consistent pattern have density at least `2^{-|κ|}`. -/
theorem dense_above {κ : Type} [Fintype κ] (b : κ → Kˣ) (ε : κ → Prop)
    (hc : ∀ T : Finset κ, (∏ j ∈ T, b j) ∈ pws 2 Kˣ → Even (T.filter fun j => ¬ ε j).card)
    (d : Kˣ) [Fact (¬ IsSquare (d : K))] (hind : ∀ T : Finset κ, d * ∏ j ∈ T, b j ∉ pws 2 Kˣ)
    (A : Finset (Pl F K)) :
    Dense' (2 ^ Fintype.card κ) {w : Pl F (QE (d : K)) | dn K w ∈ Pat b ε ∧ dn K w ∉ A} := by
  obtain ⟨M, hM⟩ := dense_pattern (F := F) (fun o : Option κ => o.elim d b)
    (fun o => o.elim True ε) fun T hT => by
      rw [prod_option] at hT
      split_ifs at hT
      · exact absurd hT (hind _)
      · rw [one_mul] at hT
        have e : (T.filter fun o => ¬ o.elim True ε).card =
            (T.eraseNone.filter fun i => ¬ ε i).card := by
          rw [← Finset.card_map (s := T.eraseNone.filter _) Function.Embedding.some]
          apply congrArg; ext o; cases o <;> simp
        convert hc _ hT using 1
  set R : Set (Pl F K) := Pat (fun o : Option κ => o.elim d b) (fun o => o.elim True ε)
  obtain ⟨M', hM'⟩ := (zsys F K).zs_le_add_finite (A := R) (B := R \ A) A.finite_toSet
    fun v hv => by by_cases h : v ∈ A; exacts [Or.inr h, Or.inl ⟨hv, h⟩]
  refine ⟨M + 2 ^ Fintype.card (Option κ) * M', ?_⟩
  filter_upwards [hM, self_mem_nhdsWithin] with s h (hs : 1 < s)
  have h1 := le_zs_deg1 (L := QE (d : K))
    (A := {w : Pl F (QE (d : K)) | dn K w ∈ Pat b ε ∧ dn K w ∉ A}) (B := R \ A) 2
    (fun v hv => by
      have hsp : Split (QE (d : K)) v := split_QE.2 ((hv.1 none).2.2 trivial)
      refine ⟨fib _ v, by rw [card_fib_of_split hsp, rank_QE], fun w hw => ?_⟩
      have hw' := mem_fib.1 hw
      subst hw'
      exact ⟨rfl, ⟨fun j => hv.1 (some j), hv.2⟩, ine_of_split hsp rfl⟩) hs
  have h2 := mul_le_mul_of_nonneg_left (hM' s hs)
    (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card (Option κ))
  rw [Fintype.card_option] at h h2 ⊢
  push_cast at h h1 h2 ⊢
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card κ)
  rw [pow_succ] at h h2 ⊢
  linarith

end

end Tori
