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

public import ThinPart.OrbitGeom.PlacesC

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith Shared
open scoped Classical ENNReal

noncomputable section

/-! # The contract `TupleVolC` -/

open Real MeasureTheory

variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

theorem opLen_nonneg (g : AdjointGroup c) : 0 ≤ (opLen c).len g :=
  log_nonneg (one_le_opSize _)

/-- The displacement of `x` by `g` for the operator length. -/
def displ (g x : AdjointGroup c) : ℝ := (opLen c).len (x⁻¹ * (g * x))

theorem displ_mul_le (g h x : AdjointGroup c) : displ (g * h) x ≤ displ g x + displ h x := by
  unfold displ
  rw [show x⁻¹ * (g * h * x) = x⁻¹ * (g * x) * (x⁻¹ * (h * x)) by group]
  exact (opLen c).len_mul _ _

/-- The profile of trace bounds at displacement `R`. -/
def trProf (P : Proj ck c φ) (R : ℝ) (σ : k →+* ℂ) : ℝ := n + (if σ ∈ plSet P then 1 else 0) * R

theorem trProf_nonneg (P : Proj ck c φ) {R : ℝ} (hR : 0 ≤ R) (σ : k →+* ℂ) :
    0 ≤ trProf P R σ := by unfold trProf; split_ifs <;> positivity

theorem sum_trProf_le {P : Proj ck c φ} (h : MultFree P) {R : ℝ} (hR : 0 ≤ R) :
    ∑ σ, trProf P R σ ≤ n * finrank ℚ k + n * R := by
  simp only [trProf, sum_add_distrib, sum_const, card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul, ← sum_mul, sum_boole]
  have : ((plSet P).card : ℝ) ≤ n := by exact_mod_cast card_plSet_le h
  rw [filter_mem_eq_inter, univ_inter]
  nlinarith

theorem Compl.tr_le {P : Proj ck c φ} (Q : Compl P) (hn : 0 < n) {a : Mat D k}
    {g x : AdjointGroup c} (ha : PreservesBracket ck a) (hg : P.real a = mat g) {R : ℝ}
    (hR : displ g x ≤ R) (σ : k →+* ℂ) : ‖σ a.trace‖ ≤ exp (trProf P R σ) := by
  refine (Q.norm_trace_le hn ha hg σ x).trans (exp_le_exp.2 ?_)
  unfold trProf
  unfold displ at hR
  split_ifs <;> linarith

/-- Bound for the sum of the negative parts of `log ‖σ (disc a)‖`. -/
theorem Compl.sum_negLog_disc_le {P : Proj ck c φ} (Q : Compl P) (hn : 0 < n)
    {a : Fin D × Fin D → Mat D k} {g : Fin D × Fin D → AdjointGroup c}
    (ha : ∀ i, PreservesBracket ck (a i) ∧ P.real (a i) = mat (g i))
    (hint : ∀ i j, IsIntegral ℤ (a i * a j).trace) (hd : disc a ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {x : AdjointGroup c} (hx : ∀ i, displ (g i) x ≤ R) :
    ∑ σ : k →+* ℂ, max (-log ‖σ (disc a)‖) 0 ≤
      dim2 (Fin D) * (dim2 (Fin D) * finrank ℚ k + (n * finrank ℚ k + n * (R + R))) := by
  have hR2 : 0 ≤ R + R := by positivity
  have h := (sum_negLog_le (isIntegral_disc hint) hd
    (fun σ => dim2 (Fin D) * (dim2 (Fin D) + trProf P (R + R) σ))
    (fun σ => by have := trProf_nonneg P hR2 σ; positivity)
    fun σ => log_norm_disc_le hd σ fun i j => Q.tr_le hn (x := x)
      (preserves_mul (ha i).1 (ha j).1) (by rw [map_mul, (ha i).2, (ha j).2, mat_mul])
      ((displ_mul_le _ _ _).trans (add_le_add (hx i) (hx j))) σ).2
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, NumberField.Embeddings.card,
    nsmul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left (sum_trProf_le Q.free hR2)
    (Nat.cast_nonneg (α := ℝ) (dim2 (Fin D)))
  linarith

/-- Comparison on one block. -/
theorem blkL_le_of_displ (hc : IsSemisimple c) {P : Proj ck c φ} (h : MultFree P) (σ : Pl P)
    {a : Fin D × Fin D → Mat D k} {g : Fin D × Fin D → AdjointGroup c}
    (ha : ∀ i, P.real (a i) = mat (g i)) (hd : disc a ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {x y : AdjointGroup c} (hx : ∀ i, displ (g i) x ≤ R) (hy : ∀ i, displ (g i) y ≤ R)
    (u : Vec D ℂ) : ‖blkL h σ (locRep h σ (x⁻¹ * y) *ᵥ u)‖ ≤
      exp (logConst (Fin D) 1 + logSlope (Fin D) * R +
        max (-log ‖(σ : k →+* ℂ) (disc a)‖) 0) * ‖blkL h σ u‖ := by
  have hinv : ∀ z, locRep h σ z * locRep h σ z⁻¹ = 1 := fun z => by rw [← map_mul]; simp
  let L' : Vec D ℂ →ₗ[ℂ] Vec n ℂ := blkL h σ ∘ₗ toLin' (locRep h σ y⁻¹)
  have hL' : Function.Injective L' := (blkL_injective h σ).comp fun a b hab => by
    have := congrArg (locRep h σ y *ᵥ ·) hab
    simpa [mulVec_mulVec, hinv] using this
  have bdd : ∀ z i, displ (g i) z ≤ R → ∀ u,
      ‖blkL h σ (locRep h σ z⁻¹ *ᵥ ((a i).map σ *ᵥ u))‖ ≤
        exp R * ‖blkL h σ (locRep h σ z⁻¹ *ᵥ u)‖ := fun z i hz u => by
    have := norm_blkL_le h σ (z⁻¹ * (g i * z)) (locRep h σ z⁻¹ *ᵥ u)
    rw [mulVec_mulVec, ← map_mul, show z⁻¹ * (g i * z) * z⁻¹ = z⁻¹ * g i by group, map_mul,
      ← mulVec_mulVec, locRep_eq h σ (ha i)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 hz) (norm_nonneg _))
  have := ind_le_exp (b := fun i => (a i).map σ) (by rw [disc_map]; simpa using hd)
    hR hL' (blkForm_ne hc h σ) (locRep_pres h σ (y * x⁻¹)) (hinv _)
    (fun i u => bdd y i (hy i) u)
    (fun i u => by
      simpa only [L', LinearMap.comp_apply, toLin'_apply, mulVec_mulVec _ (locRep h σ y⁻¹),
        ← map_mul, inv_mul_cancel_left] using bdd x i (hx i) u) (locRep h σ y *ᵥ u)
  simpa only [L', LinearMap.comp_apply, toLin'_apply, mulVec_mulVec, ← map_mul,
    show y⁻¹ * (y * x⁻¹ * y) = x⁻¹ * y by group, inv_mul_cancel, map_one, one_mulVec,
    disc_map] using this

/-- The exponent bounding the diameter of the set moved by one family. -/
def diamExp (n D : ℕ) (M d R : ℝ) : ℝ :=
  n * (logConst (Fin D) 1 + logSlope (Fin D) * R) +
    dim2 (Fin D) * (dim2 (Fin D) * d + (n * d + n * (R + R))) + n * M

theorem diamExp_nonneg (n D : ℕ) {M d R : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    0 ≤ diamExp n D M d R := by
  have := logConst_nonneg (n := Fin D) le_rfl
  have := logSlope_nonneg (n := Fin D)
  unfold diamExp; positivity

/-- An affine function with nonnegative coefficients is bounded linearly in `R + d`. -/
theorem affine_le {f : ℝ → ℝ → ℝ} (hf : ∀ d R, f d R = f 0 0 + d * (f 1 0 - f 0 0) +
    R * (f 0 1 - f 0 0)) (h0 : 0 ≤ f 0 0) (h1 : f 0 0 ≤ f 1 0) (h2 : f 0 0 ≤ f 0 1)
    {d R : ℝ} (hd : 1 ≤ d) (hR : 0 ≤ R) : f d R ≤ (f 1 0 + f 0 1) * (R + d) := by
  rw [hf d R]
  nlinarith [mul_nonneg hR (h0.trans h1), mul_nonneg (zero_le_one.trans hd) (h0.trans h2),
    mul_nonneg hR h0, mul_nonneg (sub_nonneg.2 hd) h0]

theorem diamExp_le (n D : ℕ) {M d R : ℝ} (hM : 0 ≤ M) (hd : 1 ≤ d) (hR : 0 ≤ R) :
    diamExp n D M d R ≤ (diamExp n D M 1 0 + diamExp n D M 0 1) * (R + d) := by
  have := logSlope_nonneg (n := Fin D)
  refine affine_le (f := diamExp n D M) (fun d R => by unfold diamExp; ring)
    (diamExp_nonneg n D hM le_rfl le_rfl) ?_ ?_ hd hR <;> unfold diamExp <;> gcongr <;> norm_num

/-- A constant valid for all dimensions `D ≤ n`. -/
theorem exists_forall_le (n : ℕ) (f : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D ≤ n, f D ≤ C :=
  ⟨∑ D ∈ range (n + 1), max (f D) 0, sum_nonneg fun _ _ => le_max_right _ _, fun D hD =>
    (le_max_left _ _).trans (single_le_sum (f := fun D => max (f D) 0)
      (fun _ _ => le_max_right _ _) (mem_range.2 (Nat.lt_succ_of_le hD)))⟩

theorem one_le_deg (k : Type) [Field k] [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := by
  exact_mod_cast finrank_pos (R := ℚ) (M := k)

theorem Compl.opLen_le_diamExp {P : Proj ck c φ} (Q : Compl P) (hn : 0 < n) (hc : IsSemisimple c)
    {M : ℝ} (hM : 0 ≤ M) (hMe : ∀ e ∈ centIdem c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖)
    {a : Fin D × Fin D → Mat D k} {g : Fin D × Fin D → AdjointGroup c}
    (ha : ∀ i, PreservesBracket ck (a i) ∧ P.real (a i) = mat (g i))
    (hint : ∀ i j, IsIntegral ℤ (a i * a j).trace) (hd : disc a ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    {x y : AdjointGroup c} (hx : ∀ i, displ (g i) x ≤ R) (hy : ∀ i, displ (g i) y ≤ R) :
    (opLen c).len (x⁻¹ * y) ≤ diamExp n D M (finrank ℚ k) R := by
  have h0 := logConst_nonneg (n := Fin D) le_rfl
  have h1 := logSlope_nonneg (n := Fin D)
  let t : Pl P → ℝ := fun σ => logConst (Fin D) 1 + logSlope (Fin D) * R +
    max (-log ‖(σ : k →+* ℂ) (disc a)‖) 0
  have ht : ∀ σ, 0 ≤ t σ := fun σ => by simp only [t]; positivity
  have hle : ∀ σ, t σ ≤ ∑ σ, t σ := fun σ => single_le_sum (fun σ _ => ht σ) (mem_univ σ)
  have := opLen_le_of_blocks Q.free hM hMe (g := x⁻¹ * y) (sum_nonneg fun σ _ => ht σ)
    (fun σ u => (blkL_le_of_displ hc Q.free σ (fun i => (ha i).2) hd hR hx hy u).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.2 (hle σ)) (norm_nonneg _)))
    fun σ u => by
      rw [_root_.mul_inv_rev, inv_inv]
      exact (blkL_le_of_displ hc Q.free σ (fun i => (ha i).2) hd hR hy hx u).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.2 (hle σ)) (norm_nonneg _))
  refine this.trans ?_
  have h2 := (link_of_injective (fun σ : Pl P => (σ : k →+* ℂ)) Subtype.val
    Subtype.val_injective (fun _ _ => rfl) (disc a)).trans
    (Q.sum_negLog_disc_le hn ha hint hd hR hx)
  have h3 : (Fintype.card (Pl P) : ℝ) ≤ n := by
    rw [Fintype.card_subtype]; exact_mod_cast card_plSet_le Q.free
  have h4 := mul_le_mul_of_nonneg_right h3
    (show 0 ≤ logConst (Fin D) 1 + logSlope (Fin D) * R by positivity)
  simp only [t, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, diamExp]
  linarith

theorem tupleVol (A : Amb) : TupleVolC A := by
  have := A.haar.1
  obtain ⟨M, hM, hMe⟩ := exists_centIdem_le A.c
  obtain ⟨V, hV, hvol⟩ := exists_measure_opLen_le A.adm.2.1 A.μ
  obtain ⟨C, hC, hCD⟩ := exists_forall_le A.n fun D => diamExp A.n D M 1 0 + diamExp A.n D M 0 1
  refine ⟨C + V * (C + 1), by positivity, fun P a g ha hint hd R hR => ?_⟩
  obtain ⟨Q⟩ := nonempty_compl P.simple P.proj
  have hdeg : 1 ≤ P.deg := one_le_deg P.k
  have hpos : 0 ≤ R + P.deg := by linarith
  have hdiam : ∀ x ∈ Shared.moved id g R, ∀ y ∈ Shared.moved id g R,
      A.dst x y ≤ C * (R + P.deg) := fun x hx y hy =>
    (Q.opLen_le_diamExp A.adm.1 A.adm.2.1 hM hMe ha hint hd hR hx hy).trans
      ((diamExp_le _ _ hM hdeg hR).trans
        (mul_le_mul_of_nonneg_right (hCD _ (dim_le Q.free A.adm.1)) hpos))
  refine ⟨fun x hx y hy => (hdiam x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpos), ?_⟩
  rcases (Shared.moved id g R).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, measure_empty]; exact zero_le
  refine (measure_mono fun y hy => hdiam x hx y hy).trans
    ((hvol x _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)))
  nlinarith [mul_nonneg hC hpos, mul_le_mul_of_nonneg_left hdeg hV.le,
    mul_nonneg hV.le hR]

end

end OrbitGeom
