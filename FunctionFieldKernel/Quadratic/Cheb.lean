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

public import FunctionFieldKernel.Quadratic.Crit

/-! Chebotarev for multiquadratic extensions, by character expansion. -/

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

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open Filter
open scoped Topology
set_option linter.style.openClassical false
open Classical

/-! ### Expansion over an abstract zeta system -/

/-- `±1`. -/
def pm (P : Prop) : ℝ := if P then 1 else -1

theorem pm_pos {P : Prop} (h : P) : pm P = 1 := ite_eq_left h
theorem pm_neg {P : Prop} (h : ¬ P) : pm P = -1 := ite_eq_right h

/-- The signed sum `∑_{i ∈ A} w_i - ∑_{i ∉ A} w_i`. -/
def sg {ι : Type} (Z : ZSys ι) (A : Set ι) (s : ℝ) : ℝ := 2 * Z.zs A s - Z.zs Set.univ s

theorem hasSum_sg {ι : Type} (Z : ZSys ι) (A : Set ι) {s : ℝ} (hs : 1 < s) :
    HasSum (fun i => pm (i ∈ A) * Z.wt s i) (sg Z A s) := by
  have := ((Z.hasSum_zs A hs).mul_left 2).sub (Z.hasSum_zs Set.univ hs)
  convert this using 1
  swap; · rfl
  funext i
  rw [Set.indicator_univ]
  by_cases h : i ∈ A
  · rw [pm_pos h, Set.indicator_of_mem h]; ring
  · rw [pm_neg h, Set.indicator_of_notMem h]; ring

/-- `f` is bounded below near `1`. -/
def LowB (f : ℝ → ℝ) : Prop := ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), -M ≤ f s

theorem LowB.sum {κ : Type} (I : Finset κ) (f : κ → ℝ → ℝ) (h : ∀ j ∈ I, LowB (f j)) :
    LowB fun s => ∑ j ∈ I, f j s := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun _ => by simp⟩
  | insert j I hj ih =>
    obtain ⟨M, hM⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨M + N, ?_⟩
    filter_upwards [hM, hN] with s h1 h2
    rw [Finset.sum_insert hj]; linarith

theorem prod_pm {κ : Type} (T : Finset κ) (P : κ → Prop) :
    ∏ i ∈ T, pm (P i) = pm (Even (T.filter fun i => ¬ P i).card) := by
  induction T using Finset.induction_on with
  | empty => simp [pm]
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.filter_insert]
    by_cases h : P i
    · rw [pm_pos h, one_mul, ite_eq_right (not_not.2 h)]
    · rw [pm_neg h, ite_eq_left h, Finset.card_insert_of_notMem
        (fun h => hi (Finset.mem_filter.1 h).1)]
      unfold pm; simp only [Nat.even_add_one]; split_ifs <;> norm_num

/-- Character expansion: if every nontrivial signed sum is bounded, the set cut out by
consistent sign conditions is infinite. -/
theorem infinite_of_expansion {ι κ : Type} [Fintype κ] (Z : ZSys ι)
    (hZ : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |Z.zs Set.univ s - lam s| ≤ M)
    (A : κ → Set ι) (ε : κ → Prop) (P : Finset κ → Set ι) (Tr : Finset κ → Prop) (B : Set ι)
    (hB : B.Finite) (h0 : Tr ∅)
    (hP : ∀ T i, i ∉ B → (i ∈ P T ↔ Even (T.filter fun j => i ∉ A j).card))
    (hT : ∀ T, Tr T → P T = Set.univ ∧ Even (T.filter fun j => ¬ ε j).card)
    (hN : ∀ T, ¬ Tr T → ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |sg Z (P T) s| ≤ M) :
    {i | i ∉ B ∧ ∀ j, i ∈ A j ↔ ε j}.Infinite := by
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
  refine Z.infinite_of_lam_le (c := 1 / 2 ^ Fintype.card κ) (M := (M + N) / 2 ^ Fintype.card κ + M')
    (by positivity) ?_
  filter_upwards [hM, hN', self_mem_nhdsWithin] with s h3 h4 (hs : 1 < s)
  have h5 := hup s hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset κ))] at h5
  have e0 : c ∅ * sg Z (P ∅) s = Z.zs Set.univ s := by
    rw [(hT ∅ h0).1]; simp only [hc, Finset.prod_empty, sg]; ring
  rw [e0] at h5
  have h6 : lam s - (M + N) ≤ 2 ^ Fintype.card κ * Z.zs (R ∪ B) s := by
    linarith [(abs_le.1 h3).1]
  have h7 : (lam s - (M + N)) / 2 ^ Fintype.card κ ≤ Z.zs (R ∪ B) s := by
    rw [div_le_iff₀' h2]; exact h6
  rw [sub_div] at h7
  rw [one_div_mul_eq_div]
  linarith [hM' s hs]

/-! ### Places of a function field -/

variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K] [FF F K] [Finite F]
  [NeZero (2 : K)]

theorem abs_sg_le {b : Kˣ} (hb : b ∉ pws 2 Kˣ) : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
    |sg (zsys F K) {v | b ∈ lsq v} s| ≤ M := by
  have : Fact (¬ IsSquare (b : K)) := ⟨fun h => hb (mem_pws_two.2 h)⟩
  obtain ⟨M1, h1⟩ := zs_split_le (F := F) (K := K) (L := QE (b : K))
  obtain ⟨M2, h2⟩ := zs_split_ge (F := F) (K := K) (L := QE (b : K))
  obtain ⟨M3, h3⟩ := abs_zall_sub_lam F K
  have e : {v : Pl F K | Split (QE (b : K)) v} = {v | b ∈ lsq v} := Set.ext fun _ => split_QE
  rw [e, rank_QE] at h1 h2
  refine ⟨max M1 M2 + M3, ?_⟩
  filter_upwards [h1, h2, h3] with s h1 h2 h3
  push_cast at h1 h2
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  rw [sg, abs_le]
  constructor <;> linarith [le_max_left M1 M2, le_max_right M1 M2]

theorem prod_unit {κ : Type} {v : Pl F K} (T : Finset κ) (b : κ → Kˣ)
    (hb : ∀ j ∈ T, v.ord (b j) = 0) :
    v.ord ((∏ j ∈ T, b j : Kˣ) : K) = 0 ∧
      ((∏ j ∈ T, b j) ∈ lsq v ↔ Even (T.filter fun j => b j ∉ lsq v).card) := by
  induction T using Finset.induction_on with
  | empty => simp [ord_oneU]
  | insert j T hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have h3 := hb j (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hj, ord_mulU, h1, h3, Finset.filter_insert, add_zero]
    refine ⟨rfl, ?_⟩
    by_cases h : b j ∈ lsq v
    · rw [ite_eq_right (not_not.2 h), Subgroup.mul_mem_cancel_left _ h, h2]
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.1 h).1),
        Nat.even_add_one, ← h2]
      exact ⟨fun h' h'' => h ((Subgroup.mul_mem_cancel_right _ h'').1 h'),
        fun h'' => lsq_mul_of_unit h3 h1 h h''⟩

theorem finite_ord_ne (b : Kˣ) : {v : Pl F K | v.ord b ≠ 0}.Finite :=
  (pdiv F b).support.finite_toSet.subset fun v hv => by simpa using hv

/-- Every consistent pattern of local squares occurs at infinitely many places. -/
theorem infinite_pattern {κ : Type} [Fintype κ] (b : κ → Kˣ) (ε : κ → Prop)
    (hc : ∀ T : Finset κ, (∏ j ∈ T, b j) ∈ pws 2 Kˣ → Even (T.filter fun j => ¬ ε j).card) :
    {v : Pl F K | ∀ j, v.ord (b j) = 0 ∧ (b j ∈ lsq v ↔ ε j)}.Infinite := by
  have h : {v : Pl F K | v ∉ {v : Pl F K | ∃ j, v.ord (b j) ≠ 0} ∧
      ∀ j, v ∈ {v : Pl F K | b j ∈ lsq v} ↔ ε j}.Infinite := by
    refine infinite_of_expansion (zsys F K) (abs_zall_sub_lam F K) (fun j => {v | b j ∈ lsq v}) ε
      (fun T => {v | (∏ j ∈ T, b j) ∈ lsq v}) (fun T => (∏ j ∈ T, b j) ∈ pws 2 Kˣ)
      {v | ∃ j, v.ord (b j) ≠ 0} ((Set.finite_iUnion fun j => finite_ord_ne (F := F) (b j)).subset
        fun v ⟨j, hj⟩ => Set.mem_iUnion.2 ⟨j, hj⟩) (by simp) (fun T v hv => ?_)
      (fun T hT => ⟨Set.eq_univ_of_forall fun v => pws_le_lpow hT, hc T hT⟩)
      fun T hT => abs_sg_le hT
    have hv' : ∀ j, v.ord (b j) = 0 := fun j => not_not.1 fun h => hv ⟨j, h⟩
    simpa using (prod_unit T b fun j _ => hv' j).2
  refine Set.Infinite.mono ?_ h
  rintro v ⟨h1, h2⟩ j
  exact ⟨not_not.1 fun h => h1 ⟨j, h⟩, h2 j⟩

/-! ### The contract -/

open KernelCore (FFld Fq OInt RatF Place ResSq)
variable {k : Type} [Field k] [FFld k] [RatF k]

theorem coe_prod_iu {κ : Type} (T : Finset κ) (b : κ → OInt k) (hb : ∀ j, b j ≠ 0) :
    ((∏ j ∈ T, iu (b j) (hb j) : kˣ) : k) = ((∏ j ∈ T, b j : OInt k) : k) := by
  simp [Units.coe_prod]

theorem infinite_pl {A : Set (PK k)} {B : Set (Place k)} (hA : A.Infinite)
    (h : ∀ v, pl v ∈ A → v ∈ B) : B.Infinite := by
  intro hB
  refine hA (((hB.image pl).insert (pinf k)).subset fun P hP => ?_)
  rcases pl_cases P with rfl | ⟨v, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨v, h v hP, rfl⟩

theorem infinite_pattern' {κ : Type} [Fintype κ] (b : κ → OInt k) (hb : ∀ j, b j ≠ 0)
    (ε : κ → Prop) (hc : ∀ T : Finset κ, IsSquare ((∏ j ∈ T, b j : OInt k) : k) →
      Even (T.filter fun j => ¬ ε j).card) :
    {v : Place k | ∀ j, b j ∉ v.asIdeal ∧ (ResSq v (b j) ↔ ε j)}.Infinite := by
  refine infinite_pl (infinite_pattern (F := Fq k) (fun j => iu (b j) (hb j)) ε fun T hT => ?_)
    fun v hv j => ?_
  · have := hc T (by rw [← coe_prod_iu T b hb]; exact mem_pws_two.1 hT)
    convert this
  · have h := notMem_iff.2 ⟨(iu (b j) (hb j)).ne_zero, (hv j).1⟩
    exact ⟨h, (resSq_iff h).trans (hv j).2⟩

theorem manyNonsq : KernelCore.ManyNonsq k := fun b hb => by
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  refine (infinite_pattern' (fun _ : Unit => b) (fun _ => hb0) (fun _ => False) fun T hT => ?_).mono
    fun v hv => ⟨oddRes v, (hv ()).1, fun h => (hv ()).2.1 h⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain rfl : T = {()} := Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun _ _ => rfl⟩
    exact absurd (by simpa using hT) hb

theorem frobInfinite : KernelCore.FrobInfinite k := fun G =>
  (infinite_pattern' G.b G.ne_zero (fun j => G.sq j = true) fun T hT => by
    simpa using G.consistent T (Or.inl hT)).mono fun v hv => ⟨oddRes v, resSq_neg_one v, hv⟩

theorem density : Inputs.Contract.Density := fun _ _ _ _ => ⟨manyNonsq, frobInfinite, sqCriteria⟩

end

end Inputs.Quadratic
