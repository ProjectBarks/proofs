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

public import ThinPart.OrbitGeom.BlockGeom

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

/-! # The contract `PlacesC` -/

open scoped ComplexOrder

variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

/-! ### Unitarizing a positive definite Hermitian form -/

open scoped MatrixOrder in
theorem exists_conjTranspose_mul_self {H : Mat D ℂ} (hH : H.PosDef) :
    ∃ X : Mat D ℂ, Xᴴ * X = H := by
  refine ⟨CFC.sqrt H, ?_⟩
  have h0 : (0 : Mat D ℂ) ≤ H := hH.posSemidef.nonneg
  have : (CFC.sqrt H)ᴴ = CFC.sqrt H := (CFC.sqrt_nonneg H).isSelfAdjoint.star_eq
  rw [this, CFC.sqrt_mul_sqrt_self H h0]

/-- A fixed change of basis making every isometry of a positive definite Hermitian form
unitary. -/
theorem exists_unitarize {H : Mat D ℂ} (hH : H.PosDef) :
    ∃ b : (Mat D ℂ)ˣ, ∀ M : Mat D ℂ, Mᴴ * H * M = H →
      ((b : Mat D ℂ) * M * (b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  obtain ⟨X, rfl⟩ := exists_conjTranspose_mul_self hH
  have hX : IsUnit X := by
    have := hH.isUnit
    rw [isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right this)
  refine ⟨hX.unit, fun M hM => ?_⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  set Y : Mat D ℂ := ((hX.unit⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ)
  have hXY : X * Y = 1 := hX.unit.mul_inv
  change (X * M * Y)ᴴ * (X * M * Y) = 1
  calc _ = Yᴴ * (Mᴴ * (Xᴴ * X) * M) * Y := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (X * Y)ᴴ * (X * Y) := by rw [hM]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hXY]; simp

theorem norm_trace_le_of_unitary {b : (Mat D ℂ)ˣ} {M : Mat D ℂ}
    (h : ((b : Mat D ℂ) * M * (b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    ‖M.trace‖ ≤ D := by
  rw [← trace_units_conj b M]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum fun i (_ : i ∈ univ) => entry_norm_bound_of_unitary h i i

/-! ### The Hermitian form of a compact complement -/

theorem star_dot_cplx {B : Mat n ℝ} (hB : Bᵀ = B) (z : Vec n ℂ) :
    star z ⬝ᵥ cplx n B *ᵥ z =
      ((form B (fun i => (z i).re) (fun i => (z i).re) +
        form B (fun i => (z i).im) (fun i => (z i).im) : ℝ) : ℂ) := by
  have hs : ∀ i j, B j i = B i j := fun i j => congrFun (congrFun hB i) j
  apply Complex.ext
  · simp only [form_eq_sum, dotProduct, mulVec, mul_sum, Complex.re_sum, ← sum_add_distrib,
      Complex.ofReal_re, Pi.star_apply, cplx_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp; ring
  · simp only [dotProduct, mulVec, mul_sum, Complex.im_sum, Complex.ofReal_im, Pi.star_apply,
      cplx_apply]
    rw [← Fintype.sum_prod_type']
    refine sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp he => hp ?_)
      (fun _ _ => mem_univ _) (fun _ _ => rfl)
    · simp [hs p.1 p.2]; ring
    · obtain ⟨i, j⟩ := p
      obtain rfl : j = i := congrArg Prod.fst he
      simp; ring

theorem transpose_killingMat : (killingMat c)ᵀ = killingMat c :=
  Matrix.ext fun i j => killing_comm c _ _

theorem conjTranspose_cplx (A : Mat n ℝ) : (cplx n A)ᴴ = cplx n Aᵀ := by
  ext i j; simp [cplx_apply]

theorem posDef_neg_killing (hc : IsCompactType c) {E : Matrix (Fin n) (Fin D) ℂ}
    (hE : Function.Injective E.mulVec) : (Eᴴ * cplx n (-killingMat c) * E).PosDef := by
  have hs : (-killingMat c)ᵀ = -killingMat c := by rw [transpose_neg, transpose_killingMat]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_mul _
    (by rw [IsHermitian, conjTranspose_cplx, hs])) fun u hu => ?_
  have hz : E *ᵥ u ≠ 0 := fun h => hu (hE (by rw [h, mulVec_zero]))
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, star_dot_cplx hs,
    Complex.zero_lt_real]
  set z := E *ᵥ u
  have hneg : ∀ x : Vec n ℝ, form (-killingMat c) x x = -killing c x x := fun x => by
    rw [← form_killingMat]; simp [form, neg_mulVec]
  have hle : ∀ x : Vec n ℝ, killing c x x ≤ 0 := fun x => by
    by_cases hx : x = 0
    · rw [← form_killingMat, hx, form_zero_left]
    · exact (hc x hx).le
  rw [hneg, hneg]
  by_cases hx : (fun i => (z i).re) = 0
  · have hy : (fun i => (z i).im) ≠ 0 := fun hy => hz (funext fun i =>
      Complex.ext (congrFun hx i) (congrFun hy i))
    linarith [hle fun i => (z i).re, hc _ hy]
  · linarith [hle fun i => (z i).im, hc _ hx]

/-- A matrix with invertible realization is invertible. -/
theorem isUnit_of_real (P : Proj ck c φ) (hn : 0 < n) {a : Mat D k} {g : AdjointGroup c}
    (hg : P.real a = mat g) : IsUnit a := by
  refine mulVec_injective_iff_isUnit.1 fun x y h => P.injective hn ?_
  have : mat g *ᵥ φ x = mat g *ᵥ φ y := by rw [← hg, P.real_mulVec, P.real_mulVec, h]
  simpa [mulVec_mulVec, mat_inv_mul] using congrArg (mat g⁻¹).mulVec this

theorem real_preserves (P : Proj ck c φ) {a : (Mat D k)ˣ} (ha : PreservesBracket ck (a : Mat D k)) :
    (P.real a)ᵀ * killingMat c * P.real a = killingMat c := by
  refine mat_ext_form fun u v => ?_
  rw [form_mul, form_transpose_mul]
  refine P.induction (p := fun u => form (killingMat c) (P.real a *ᵥ u) (P.real a *ᵥ v) =
    form (killingMat c) u v)
    (fun x => ?_) (by simp [form_zero_left])
    (fun a b ha hb => by simp only [mulVec_add, form_add_left, ha, hb])
    (fun s a ha => by simp only [mulVec_smul, form_smul_left, ha]) u
  refine P.induction (p := fun v => form (killingMat c) (P.real a *ᵥ φ x) (P.real a *ᵥ v) =
    form (killingMat c) (φ x) v) (fun y => ?_) (by simp [form_zero_right])
    (fun a b ha hb => by simp only [mulVec_add, form_add_right, ha, hb])
    (fun s a ha => by simp only [mulVec_smul, form_smul_right, ha]) v
  simp only [form_killingMat, P.real_mulVec, killing_real P]
  have had : ∀ z, ad ck ((a : Mat D k) *ᵥ z) = a * ad ck z * (a⁻¹ : (Mat D k)ˣ) := fun z => by
    rw [← ad_mulVec_of_preserves ha, Units.mul_inv_cancel_right]
  rw [had, had, ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, mul_assoc (a : Mat D k),
    map_mul, map_mul, trace_mul_cycle, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem herm_pull_invariant {E : Matrix (Fin n) (Fin D) ℂ} {K X : Mat n ℂ} {M : Mat D ℂ}
    (e : E * M = X * E) (hK : Xᴴ * K * X = K) : Mᴴ * (Eᴴ * K * E) * M = Eᴴ * K * E :=
  calc _ = (E * M)ᴴ * K * (E * M) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Eᴴ * (Xᴴ * K * X) * E := by rw [e]; simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hK]

/-- At each place of a compact complement, automorphisms are unitary in a fixed basis. -/
theorem exists_unitary_of_compact (P : Proj ck c φ) (hc : IsCompactType c) (h : MultFree P)
    (σ : Pl P) : ∃ b : (Mat D ℂ)ˣ, ∀ a : (Mat D k)ˣ, PreservesBracket ck (a : Mat D k) →
      ((b : Mat D ℂ) * ((a : Mat D k).map (σ : k →+* ℂ)) * ((b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) : Mat D ℂ) ∈
        Matrix.unitaryGroup (Fin D) ℂ := by
  obtain ⟨b, hb⟩ := exists_unitarize (posDef_neg_killing hc (blk h σ).emb_injective)
  refine ⟨b, fun a ha => hb _ ?_⟩
  have e : (blk h σ).emb * ((a : Mat D k).map (σ : k →+* ℂ)) = cplx n (P.real a) * (blk h σ).emb :=
    ((blk h σ).ρ_emb a).symm
  have hK : (cplx n (P.real a))ᴴ * cplx n (-killingMat c) * cplx n (P.real a) =
      cplx n (-killingMat c) := by
    rw [conjTranspose_cplx, ← map_mul, ← map_mul, Matrix.mul_neg, Matrix.neg_mul,
      real_preserves P ha]
  exact herm_pull_invariant e hK

/-! ### The contract -/

theorem Compl.exists_unitary {P : Proj ck c φ} (Q : Compl P) (hn : 0 < n) {σ : k →+* ℂ}
    (hσ : σ ∉ plSet P) : ∃ b : (Mat D ℂ)ˣ, ∀ (a : Mat D k) (g : AdjointGroup c),
      PreservesBracket ck a → P.real a = mat g →
      ((b : Mat D ℂ) * a.map σ * ((b⁻¹ : (Mat D ℂ)ˣ) : Mat D ℂ) : Mat D ℂ) ∈
        Matrix.unitaryGroup (Fin D) ℂ := by
  have h0 : mult (realC P) (idx0 P) σ = 0 := not_not.1 (mt mem_plSet.2 hσ)
  have h1 : mult (realC Q.pr) (idx0 P) σ ≠ 0 := by have := Q.one σ; omega
  obtain ⟨b, hb⟩ := exists_unitary_of_compact Q.pr Q.cpt Q.free' ⟨σ, h1⟩
  exact ⟨b, fun a g ha hg => hb (isUnit_of_real P hn hg).unit ha⟩

/-- The trace bound at every embedding. -/
theorem Compl.norm_trace_le {P : Proj ck c φ} (Q : Compl P) (hn : 0 < n) {a : Mat D k}
    {g : AdjointGroup c} (ha : PreservesBracket ck a) (hg : P.real a = mat g) (σ : k →+* ℂ)
    (x : AdjointGroup c) : ‖σ a.trace‖ ≤
      Real.exp (n + (if σ ∈ plSet P then 1 else 0) * (opLen c).len (x⁻¹ * (g * x))) := by
  have hD : (D : ℝ) ≤ Real.exp n := by
    have : (D : ℝ) ≤ n := by exact_mod_cast dim_le Q.free hn
    linarith [Real.add_one_le_exp (n : ℝ)]
  rw [Real.exp_add]
  split_ifs with hσ
  · rw [one_mul]
    exact (norm_trace_le_of_pl Q.free ⟨σ, mem_plSet.1 hσ⟩ hg x).trans (by gcongr)
  · obtain ⟨b, hb⟩ := Q.exists_unitary hn hσ
    have := norm_trace_le_of_unitary (hb a g ha hg)
    rw [trace_map'] at this
    simpa using this.trans hD

theorem places (A : Amb) : PlacesC A := by
  refine ⟨A.n + 1, A.n, by positivity, by positivity, fun P => ?_⟩
  obtain ⟨Q⟩ := nonempty_compl P.simple P.proj
  have hn := A.adm.1
  refine ⟨plSet P.pr, fun e => if h : e ∈ plSet P.pr then 1 else (Q.exists_unitary hn h).choose,
    by exact_mod_cast card_plSet_le Q.free, fun a g ⟨ha, hg⟩ => ⟨fun e he => ?_, fun e x => ?_⟩⟩
  · simp only [he, dite_false]
    exact (Q.exists_unitary hn he).choose_spec a g ha hg
  · refine (Q.norm_trace_le hn ha hg e x).trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ A.disp g x := Real.log_nonneg (one_le_opSize _)
    unfold Amb.disp Amb.dst at *
    split_ifs <;> nlinarith

end

end OrbitGeom
