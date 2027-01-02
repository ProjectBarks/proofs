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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Decomposition of a complex representation of `M_D(k)` over the embeddings of `k`

Let `k` be a number field and `ρ : M_D(k) → M_n(ℂ)` a ring homomorphism. For each embedding
`σ : k → ℂ` there is a central idempotent `idem ρ σ` on whose image `k` acts through `σ`. These
idempotents are orthogonal and sum to one. The trace of `idem ρ σ * ρ a` is
`mult ρ σ * σ (tr a)`. When `mult ρ σ = 1`, the image of `idem ρ σ` is identified with `ℂ^D`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Finset Matrix Module
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [NumberField k]

/-! ### Trace-dual bases -/

theorem sum_emb_eq_trace (x : k) : ∑ σ : k →+* ℂ, σ x = (Algebra.trace ℚ k x : ℂ) := by
  have := trace_eq_sum_embeddings (K := ℚ) (L := k) ℂ (x := x)
  rw [eq_ratCast] at this
  rw [this]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom k ℂ) _ _ fun _ => rfl

variable (k) in
/-- A basis of `k` over `ℚ`, indexed by the complex embeddings. -/
def qbas : Basis (k →+* ℂ) ℚ k :=
  (finBasis ℚ k).reindex (Fintype.equivFinOfCardEq (NumberField.Embeddings.card k ℂ)).symm

variable (k) in
/-- The trace-dual basis. -/
def qdual : Basis (k →+* ℂ) ℚ k := (Algebra.traceForm ℚ k).dualBasis (traceForm_nondegenerate ℚ k)
  (qbas k)

theorem trace_qdual_mul (i j : k →+* ℂ) :
    Algebra.trace ℚ k (qdual k i * qbas k j) = if j = i then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left (B := Algebra.traceForm ℚ k)
    (traceForm_nondegenerate ℚ k) (qbas k) i j

theorem expand_dual (x : k) : ∑ i, Algebra.trace ℚ k (x * qbas k i) • qdual k i = x :=
  by simpa [qdual] using (qdual k).sum_repr x

theorem expand_bas (x : k) : ∑ i, Algebra.trace ℚ k (qdual k i * x) • qbas k i = x := by
  conv_rhs => rw [← (qbas k).sum_repr x]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  conv_lhs => rw [← (qbas k).sum_repr x]
  simp only [mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  simp [trace_qdual_mul]

theorem sum_emb_mul_emb (σ τ : k →+* ℂ) :
    ∑ i, τ (qbas k i) * σ (qdual k i) = if τ = σ then 1 else 0 := by
  let P : Matrix (k →+* ℂ) (k →+* ℂ) ℂ := Matrix.of fun τ i => τ (qbas k i)
  let Q : Matrix (k →+* ℂ) (k →+* ℂ) ℂ := Matrix.of fun i σ => σ (qdual k i)
  have h : Q * P = 1 := by
    ext i j
    simp only [Matrix.mul_apply, P, Q, of_apply, ← map_mul, sum_emb_eq_trace, trace_qdual_mul,
      Matrix.one_apply, eq_comm (a := j)]
    split_ifs <;> simp
  have := congrFun (congrFun (mul_eq_one_comm.1 h : P * Q = 1) τ) σ
  simpa [Matrix.mul_apply, P, Q, Matrix.one_apply] using this

/-! ### Idempotents -/

variable {D n : ℕ} (ρ : Matrix (Fin D) (Fin D) k →+* Matrix (Fin n) (Fin n) ℂ)

/-- The action of `k`. -/
def scalC : k →+* Matrix (Fin n) (Fin n) ℂ := ρ.comp (algebraMap k _)

theorem scalC_apply (r : k) : scalC ρ r = ρ (r • 1) := by
  rw [scalC, RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]

theorem map_qsmul (q : ℚ) (x : k) : scalC ρ (q • x) = (q : ℂ) • scalC ρ x := by
  rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

theorem ρ_smul (r : k) (a : Matrix (Fin D) (Fin D) k) : ρ (r • a) = scalC ρ r * ρ a := by
  rw [scalC_apply, ← map_mul, smul_mul_assoc, one_mul]

theorem commute_scalC (r : k) (a : Matrix (Fin D) (Fin D) k) : Commute (scalC ρ r) (ρ a) := by
  rw [scalC_apply]; exact Commute.map (by simp [Commute, SemiconjBy]) ρ

/-- The idempotent attached to the embedding `σ`. -/
def idem (σ : k →+* ℂ) : Matrix (Fin n) (Fin n) ℂ := ∑ i, σ (qdual k i) • scalC ρ (qbas k i)

theorem sum_idem : ∑ σ, idem ρ σ = 1 := by
  simp only [idem]
  rw [sum_comm]
  simp only [← sum_smul, sum_emb_eq_trace, ← map_qsmul, ← map_sum]
  simpa using congrArg (scalC ρ) (expand_bas (1 : k))

theorem commute_idem (σ : k →+* ℂ) (a : Matrix (Fin D) (Fin D) k) : Commute (idem ρ σ) (ρ a) :=
  Commute.sum_left _ _ _ fun i _ => (commute_scalC ρ _ a).smul_left _

theorem commute_idem_of {X : Matrix (Fin n) (Fin n) ℂ} (h : ∀ r, Commute X (scalC ρ r))
    (σ : k →+* ℂ) : Commute X (idem ρ σ) :=
  Commute.sum_right _ _ _ fun i _ => (h _).smul_right _

theorem scalC_mul_idem (r : k) (σ : k →+* ℂ) : scalC ρ r * idem ρ σ = σ r • idem ρ σ := by
  have h : ∀ i, scalC ρ (r * qbas k i) =
      ∑ j, (Algebra.trace ℚ k (qdual k j * (r * qbas k i)) : ℂ) • scalC ρ (qbas k j) :=
    fun i => by
      conv_lhs => rw [← expand_bas (r * qbas k i)]
      simp only [map_sum, map_qsmul]
  simp only [idem, mul_sum, mul_smul_comm, ← map_mul, h, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_smul, ← expand_dual (r * qdual k j), map_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Rat.smul_def, map_mul σ, map_ratCast, mul_comm (σ (qdual k i))]
  congr 3; ring

theorem idem_mul_scalC (r : k) (σ : k →+* ℂ) : idem ρ σ * scalC ρ r = σ r • idem ρ σ := by
  rw [scalC_apply, (commute_idem ρ σ _).eq, ← scalC_apply, scalC_mul_idem]

theorem idem_mul_idem (σ τ : k →+* ℂ) : idem ρ σ * idem ρ τ = if τ = σ then idem ρ τ else 0 := by
  conv_lhs => rw [idem]
  simp only [sum_mul, smul_mul_assoc, scalC_mul_idem, smul_smul, ← sum_smul]
  simp only [mul_comm (σ _), sum_emb_mul_emb]
  split_ifs <;> simp

@[simp] theorem idem_mul_self (σ : k →+* ℂ) : idem ρ σ * idem ρ σ = idem ρ σ := by
  rw [idem_mul_idem, ite_eq_left rfl]

theorem idem_mul_ρ_smul (σ : k →+* ℂ) (r : k) (a : Matrix (Fin D) (Fin D) k) :
    idem ρ σ * ρ (r • a) = σ r • (idem ρ σ * ρ a) := by
  rw [ρ_smul, ← mul_assoc, idem_mul_scalC, smul_mul_assoc]

/-! ### Multiplicities -/

/-- The image of a matrix unit. -/
def unitC (i j : Fin D) : Matrix (Fin n) (Fin n) ℂ := ρ (single i j 1)

theorem commute_idem_unitC (σ : k →+* ℂ) (i j : Fin D) : Commute (idem ρ σ) (unitC ρ i j) :=
  commute_idem ρ σ _

theorem unitC_mul_same (i j l : Fin D) : unitC ρ i j * unitC ρ j l = unitC ρ i l := by
  simp [unitC, ← map_mul]

theorem unitC_mul_ne (i : Fin D) {j j' : Fin D} (h : j ≠ j') (l : Fin D) :
    unitC ρ i j * unitC ρ j' l = 0 := by
  rw [unitC, unitC, ← map_mul, single_mul_single_of_ne _ _ _ _ h, map_zero]

theorem sum_unitC : ∑ i, unitC ρ i i = 1 := by
  simp only [unitC, ← map_sum, sum_single_one, map_one]

theorem idem_mul_ρ (σ : k →+* ℂ) (a : Matrix (Fin D) (Fin D) k) :
    idem ρ σ * ρ a = ∑ i, ∑ j, σ (a i j) • (idem ρ σ * unitC ρ i j) := by
  conv_lhs => rw [matrix_eq_sum_single a]
  simp only [map_sum, mul_sum, unitC, ← idem_mul_ρ_smul, smul_single, smul_eq_mul, mul_one]

/-- The trace of an idempotent matrix is a natural number. -/
theorem exists_trace_eq_nat {p : Matrix (Fin n) (Fin n) ℂ} (hp : p * p = p) :
    ∃ r : ℕ, p.trace = r ∧ finrank ℂ (LinearMap.range (toLin' p)) = r := by
  have hid : IsIdempotentElem (toLin' p) := by
    change toLin' p * toLin' p = toLin' p
    rw [Module.End.mul_eq_comp, ← toLin'_mul, hp]
  exact ⟨_, by rw [← trace_toLin'_eq, (LinearMap.isProj_range_iff_isIdempotentElem _ |>.2 hid).trace], rfl⟩

theorem trace_unitC (σ : k →+* ℂ) (i₀ i j : Fin D) :
    (idem ρ σ * unitC ρ i j).trace = if i = j then (idem ρ σ * unitC ρ i₀ i₀).trace else 0 := by
  rw [← unitC_mul_same ρ i i₀ j, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← (commute_idem_unitC ρ σ i₀ j).eq, mul_assoc]
  split_ifs with h
  · rw [h, unitC_mul_same]
  · rw [unitC_mul_ne ρ _ (Ne.symm h)]; simp

theorem corner_idem (σ : k →+* ℂ) (i₀ : Fin D) :
    idem ρ σ * unitC ρ i₀ i₀ * (idem ρ σ * unitC ρ i₀ i₀) = idem ρ σ * unitC ρ i₀ i₀ := by
  rw [mul_assoc, ← mul_assoc (unitC ρ i₀ i₀), ← (commute_idem_unitC ρ σ _ _).eq, mul_assoc,
    ← mul_assoc, idem_mul_self, unitC_mul_same]

/-- The multiplicity of the embedding `σ` in `ρ`. -/
def mult (i₀ : Fin D) (σ : k →+* ℂ) : ℕ :=
  finrank ℂ (LinearMap.range (toLin' (idem ρ σ * unitC ρ i₀ i₀)))

theorem trace_corner (i₀ : Fin D) (σ : k →+* ℂ) :
    (idem ρ σ * unitC ρ i₀ i₀).trace = mult ρ i₀ σ := by
  obtain ⟨r, h, h'⟩ := exists_trace_eq_nat (corner_idem ρ σ i₀)
  rw [h, mult, h']

theorem trace_idem_mul (i₀ : Fin D) (σ : k →+* ℂ) (a : Matrix (Fin D) (Fin D) k) :
    (idem ρ σ * ρ a).trace = mult ρ i₀ σ * σ a.trace := by
  rw [idem_mul_ρ]
  simp only [trace_sum, trace_smul, smul_eq_mul]
  simp only [fun i j => (trace_unitC ρ σ i₀ i j).trans (by rw [trace_corner] :
    _ = if i = j then (mult ρ i₀ σ : ℂ) else 0), mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true, ← sum_mul]
  simp only [trace, Matrix.diag, map_sum]
  ring

theorem trace_ρ (i₀ : Fin D) (a : Matrix (Fin D) (Fin D) k) :
    (ρ a).trace = ∑ σ, (mult ρ i₀ σ : ℂ) * σ a.trace := by
  conv_lhs => rw [← one_mul (ρ a), ← sum_idem ρ, sum_mul, Matrix.trace_sum]
  exact sum_congr rfl fun σ _ => trace_idem_mul ρ i₀ σ a

theorem idem_eq_sum (σ : k →+* ℂ) : idem ρ σ = ∑ i, idem ρ σ * unitC ρ i i := by
  rw [← mul_sum, sum_unitC, mul_one]

theorem idem_eq_zero (i₀ : Fin D) {σ : k →+* ℂ} (h : mult ρ i₀ σ = 0) : idem ρ σ = 0 := by
  have h0 : idem ρ σ * unitC ρ i₀ i₀ = 0 := by
    rw [mult, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    exact toLin'.injective (by rw [h, map_zero])
  rw [idem_eq_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [← unitC_mul_same ρ i i₀ i, ← unitC_mul_same ρ i i₀ i₀, ← mul_assoc, ← mul_assoc,
    (commute_idem_unitC ρ σ _ _).eq, mul_assoc (unitC ρ i i₀), h0, mul_zero, zero_mul]

/-! ### Coordinates on a block of multiplicity one -/

theorem exists_rankOne {p : Matrix (Fin n) (Fin n) ℂ} (hp : p * p = p)
    (h1 : finrank ℂ (LinearMap.range (toLin' p)) = 1) :
    ∃ w l : Fin n → ℂ, p = vecMulVec w l ∧ l ⬝ᵥ w = 1 := by
  obtain ⟨⟨w, hw⟩, hw0, hgen⟩ := finrank_eq_one_iff'.1 h1
  have hw0' : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hfix : ∀ v, p *ᵥ (p *ᵥ v) = p *ᵥ v := fun v => by rw [mulVec_mulVec, hp]
  obtain ⟨v₀, rfl⟩ := hw
  rw [toLin'_apply] at *
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hw0'
  set w := p *ᵥ v₀
  have ha' : w a ≠ 0 := ha
  have key : ∀ v, p *ᵥ v = ((w a)⁻¹ * (p *ᵥ v) a) • w := fun v => by
    obtain ⟨c, hc⟩ := hgen ⟨p *ᵥ v, v, rfl⟩
    have hc' : c • w = p *ᵥ v := congrArg Subtype.val hc
    rw [← hc', Pi.smul_apply, smul_eq_mul, mul_comm c, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
  refine ⟨w, (w a)⁻¹ • p a, ?_, ?_⟩
  · refine ext_of_mulVec_single fun j => ?_
    rw [vecMulVec_mulVec, smul_dotProduct, key]
    ext i
    simp [mul_comm]
  · rw [smul_dotProduct, show p a ⬝ᵥ w = (p *ᵥ w) a from rfl, hfix]
    exact inv_mul_cancel₀ ha'

/-- Coordinates identifying the image of `e` with `ℂ^D`, compatibly with `ρ` through `σ`. -/
structure Block (e : Matrix (Fin n) (Fin n) ℂ) (σ : k →+* ℂ) where
  emb : Matrix (Fin n) (Fin D) ℂ
  pr : Matrix (Fin D) (Fin n) ℂ
  pr_emb : pr * emb = 1
  emb_pr : emb * pr = e
  ρ_emb : ∀ a, ρ a * emb = emb * a.map σ
  ρ_comm : ∀ a, e * ρ a = ρ a * e

theorem nonempty_block (i₀ : Fin D) {σ : k →+* ℂ} (h : mult ρ i₀ σ = 1) :
    Nonempty (Block ρ (idem ρ σ) σ) := by
  obtain ⟨w, l, hp, hlw⟩ := exists_rankOne (corner_idem ρ σ i₀) h
  -- `F i j = idem * unit`
  let F : Fin D → Fin D → Matrix (Fin n) (Fin n) ℂ := fun i j => idem ρ σ * unitC ρ i j
  have hF : ∀ i j l, F i j * F j l = F i l := fun i j l => by
    simp only [F]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (unitC ρ i j), ← (commute_idem_unitC ρ σ _ _).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc, idem_mul_self, unitC_mul_same]
  have hF' : ∀ i j j' l, j ≠ j' → F i j * F j' l = 0 := fun i j j' l hne => by
    simp only [F]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (unitC ρ i j), ← (commute_idem_unitC ρ σ _ _).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc, idem_mul_self, unitC_mul_ne ρ _ hne, mul_zero]
  have hF0 : F i₀ i₀ = vecMulVec w l := hp
  let W : Fin D → Fin n → ℂ := fun i => F i i₀ *ᵥ w
  let V : Fin D → Fin n → ℂ := fun j => l ᵥ* F i₀ j
  have hVW : ∀ i j, V i ⬝ᵥ W j = if i = j then 1 else 0 := fun i j => by
    simp only [V, W]
    rw [← dotProduct_mulVec, mulVec_mulVec]
    split_ifs with hij
    · subst hij
      rw [hF, hF0, vecMulVec_mulVec, hlw, MulOpposite.op_one, one_smul, hlw]
    · rw [hF' _ _ _ _ hij]; simp
  have hWV : ∀ i j, vecMulVec (W i) (V j) = F i j := fun i j => by
    simp only [V, W]
    rw [← mul_vecMulVec, ← vecMulVec_mul, ← hF0, ← Matrix.mul_assoc, hF, hF]
  let emb : Matrix (Fin n) (Fin D) ℂ := (Matrix.of W)ᵀ
  let pr : Matrix (Fin D) (Fin n) ℂ := Matrix.of V
  have h1 : pr * emb = 1 := by
    ext i j; rw [Matrix.one_apply, ← hVW]; rfl
  have h2 : emb * pr = idem ρ σ := by
    rw [idem_eq_sum]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    change _ = F i i a b
    rw [← hWV]; rfl
  have h3 : ∀ a, pr * ρ a * emb = a.map σ := fun a => by
    have hpe : pr * idem ρ σ = pr := by rw [← h2, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [← hpe, Matrix.mul_assoc pr, idem_mul_ρ, Matrix.mul_sum, Matrix.sum_mul]
    ext i j
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_apply]
    have : ∀ i' j', (pr * F i' j' * emb) i j = if i = i' ∧ j' = j then 1 else 0 := fun i' j' => by
      rw [← hWV, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]
      change (V i ⬝ᵥ W i') * (V j' ⬝ᵥ W j) = _
      rw [hVW, hVW]
      split_ifs <;> simp_all
    change ∑ i', ∑ j', σ (a i' j') * (pr * F i' j' * emb) i j = _
    simp [this, ite_and]
  have h4 : ∀ a, idem ρ σ * (ρ a * emb) = ρ a * emb := fun a => by
    rw [← Matrix.mul_assoc, (commute_idem ρ σ a).eq, Matrix.mul_assoc, ← h2, Matrix.mul_assoc emb, h1, Matrix.mul_one]
  refine ⟨⟨emb, pr, h1, h2, fun a => ?_, fun a => (commute_idem ρ σ a).eq⟩⟩
  rw [← h3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, h4]

namespace Block

variable {ρ} {e : Matrix (Fin n) (Fin n) ℂ} {σ : k →+* ℂ} (b : Block ρ e σ)

theorem e_emb : e * b.emb = b.emb := by
  have := congrArg (· * b.emb) b.emb_pr
  simpa [Matrix.mul_assoc, b.pr_emb] using this.symm

theorem pr_e : b.pr * e = b.pr := by
  have := congrArg (b.pr * ·) b.emb_pr
  simpa [← Matrix.mul_assoc, b.pr_emb] using this.symm

/-- The restriction of `X` to the block. -/
def loc (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin D) (Fin D) ℂ := b.pr * X * b.emb

theorem loc_one : b.loc 1 = 1 := by rw [loc, Matrix.mul_one, b.pr_emb]

theorem loc_ρ (a : Matrix (Fin D) (Fin D) k) : b.loc (ρ a) = a.map σ := by
  rw [loc, Matrix.mul_assoc, b.ρ_emb, ← Matrix.mul_assoc, b.pr_emb, Matrix.one_mul]

theorem emb_loc {X : Matrix (Fin n) (Fin n) ℂ} (hX : Commute X e) : b.emb * b.loc X = X * b.emb := by
  rw [loc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.emb_pr, ← hX.eq, Matrix.mul_assoc, b.e_emb]

theorem loc_mul (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Commute Y e) : b.loc (X * Y) = b.loc X * b.loc Y := by
  conv_rhs => rw [loc, Matrix.mul_assoc, b.emb_loc hY]
  simp only [loc, Matrix.mul_assoc]

theorem trace_loc (X : Matrix (Fin n) (Fin n) ℂ) : (b.loc X).trace = (e * X).trace := by
  rw [loc, trace_mul_comm, ← Matrix.mul_assoc, b.emb_pr]

theorem loc_ρ_mul (a : Matrix (Fin D) (Fin D) k) (X : Matrix (Fin n) (Fin n) ℂ) :
    b.loc (ρ a * X) = a.map σ * b.loc X := by
  rw [← b.loc_ρ, loc, loc, loc]
  have : b.pr * ρ a * b.emb * b.pr = b.pr * ρ a := by
    rw [Matrix.mul_assoc, b.emb_pr, Matrix.mul_assoc, ← b.ρ_comm a, ← Matrix.mul_assoc, b.pr_e]
  simp only [← Matrix.mul_assoc, this]

theorem loc_mul_ρ (a : Matrix (Fin D) (Fin D) k) (X : Matrix (Fin n) (Fin n) ℂ) :
    b.loc (X * ρ a) = b.loc X * a.map σ := by
  rw [loc, loc, Matrix.mul_assoc, Matrix.mul_assoc, b.ρ_emb]; simp only [Matrix.mul_assoc]

/-- A matrix commuting with `ρ` acts on the block by a scalar. -/
theorem exists_loc_eq_smul {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : ∀ a, Commute X (ρ a)) : ∃ z : ℂ, b.loc X = z • 1 := by
  obtain ⟨z, hz⟩ := mem_range_scalar_of_commute_single (M := b.loc X) fun i j _ => by
    have : (single i j (1 : k)).map σ = single i j 1 := by simp
    dsimp only
    rw [← this, Commute, SemiconjBy, ← b.loc_ρ_mul, ← b.loc_mul_ρ, (hX _).eq]
  exact ⟨z, by rw [← hz, smul_one_eq_diagonal]; rfl⟩

end Block

end

end OrbitGeom
