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

public import ThinPart.GapTheory.Cartan

@[expose] public section

set_option linter.all false

/-!
# Tensor powers in coordinates and Plücker vectors

`tpow M` is the tensor product of a family of matrices `M : κ → Matrix n n ℝ`, acting on
functions `(κ → n) → ℝ`.  `tpowHom` is the diagonal action and `tder` its derivative.
`plk e` is the alternating tensor attached to a family of vectors `e`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix NormedSpace Submodule Finset

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

/-- The tensor product of a family of matrices. -/
def tpow (M : κ → Matrix n n ℝ) : Matrix (κ → n) (κ → n) ℝ :=
  of fun f g => ∏ i, M i (f i) (g i)

theorem tpow_apply (M : κ → Matrix n n ℝ) (f g : κ → n) :
    tpow M f g = ∏ i, M i (f i) (g i) := rfl

theorem tpow_mul (M N : κ → Matrix n n ℝ) : tpow (fun i => M i * N i) = tpow M * tpow N := by
  ext f g
  simp only [tpow_apply, Matrix.mul_apply, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]

theorem tpow_one : tpow (fun _ : κ => (1 : Matrix n n ℝ)) = 1 := by
  ext f g
  rw [tpow_apply]
  by_cases h : f = g
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact prod_eq_zero (mem_univ i) (one_apply_ne hi)

theorem tpow_transpose (M : κ → Matrix n n ℝ) : (tpow M)ᵀ = tpow fun i => (M i)ᵀ := rfl

variable (κ) in
/-- The diagonal action on the tensor power. -/
def tpowHom : Matrix n n ℝ →* Matrix (κ → n) (κ → n) ℝ where
  toFun M := tpow fun _ => M
  map_one' := tpow_one
  map_mul' M N := tpow_mul _ _

theorem tpowHom_apply (M : Matrix n n ℝ) : tpowHom κ M = tpow fun _ => M := rfl

/-- The tensor product over a finite set of slots. -/
def tpowOn (s : Finset κ) (X : Matrix n n ℝ) : Matrix (κ → n) (κ → n) ℝ :=
  tpow fun i => if i ∈ s then X else 1

theorem tpowOn_empty (X : Matrix n n ℝ) : tpowOn (∅ : Finset κ) X = 1 := by
  simp [tpowOn, tpow_one]

theorem tpowOn_univ (X : Matrix n n ℝ) : tpowOn (univ : Finset κ) X = tpowHom κ X := by
  simp [tpowOn, tpowHom_apply]

theorem tpowOn_insert {s : Finset κ} {i : κ} (hi : i ∉ s) (X : Matrix n n ℝ) :
    tpowOn (insert i s) X = tpowOn {i} X * tpowOn s X := by
  rw [tpowOn, tpowOn, tpowOn, ← tpow_mul]
  congr 1; funext j
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h]

theorem tpow_single_apply (i : κ) (X : Matrix n n ℝ) (f g : κ → n) :
    tpowOn {i} X f g = if ∀ j, j ≠ i → f j = g j then X (f i) (g i) else 0 := by
  rw [tpowOn, tpow_apply, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [mem_singleton, ite_true]
  split_ifs with h
  · rw [prod_eq_one, mul_one]
    intro j hj
    have hj := ne_of_mem_erase hj
    simp [hj, h j hj, Matrix.one_apply]
  · push Not at h
    obtain ⟨j, hj, hfg⟩ := h
    rw [prod_eq_zero (i := j) (mem_erase.2 ⟨hj, mem_univ j⟩) (by simp [hj, hfg]), mul_zero]

/-- The action in one slot. -/
def tslot (i : κ) : Matrix n n ℝ →ₐ[ℝ] Matrix (κ → n) (κ → n) ℝ where
  toFun X := tpowOn {i} X
  map_one' := by simp [tpowOn, tpow_one]
  map_mul' X Y := by
    rw [tpowOn, tpowOn, tpowOn, ← tpow_mul]
    congr 1; funext j; split_ifs <;> simp
  map_zero' := by ext f g; simp [tpow_single_apply]
  map_add' X Y := by ext f g; simp only [tpow_single_apply, Matrix.add_apply]; split_ifs <;> simp
  commutes' c := by
    ext f g
    have h1 : (algebraMap ℝ (Matrix (κ → n) (κ → n) ℝ) c) f g = c * tpowOn {i} (1 : Matrix n n ℝ) f g := by
      simp [tpowOn, tpow_one, Algebra.algebraMap_eq_smul_one]
    rw [h1, tpow_single_apply, tpow_single_apply]
    split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

theorem tslot_apply (i : κ) (X : Matrix n n ℝ) : tslot i X = tpowOn {i} X := rfl

theorem commute_tpowOn {s : Finset κ} {i : κ} (hi : i ∉ s) (X Y : Matrix n n ℝ) :
    Commute (tpowOn {i} X) (tpowOn s Y) := by
  rw [Commute, SemiconjBy, tpowOn, tpowOn, ← tpow_mul, ← tpow_mul]
  congr 1; funext j
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h]

variable (κ) in
/-- The derivative of the diagonal action. -/
def tder : Matrix n n ℝ →ₗ[ℝ] Matrix (κ → n) (κ → n) ℝ := ∑ i : κ, (tslot i).toLinearMap

theorem tder_apply (X : Matrix n n ℝ) : tder κ X = ∑ i : κ, tslot i X := by
  simp [tder, LinearMap.sum_apply]

theorem tder_transpose (X : Matrix n n ℝ) : (tder κ X)ᵀ = tder κ Xᵀ := by
  rw [tder_apply, tder_apply, transpose_sum]
  refine sum_congr rfl fun i _ => ?_
  ext f g
  simp only [transpose_apply, tslot_apply, tpow_single_apply]
  congr 1
  exact propext (forall₂_congr fun j _ => eq_comm)

theorem tder_brk (X Y : Matrix n n ℝ) : tder κ (brk X Y) = brk (tder κ X) (tder κ Y) := by
  rw [tder_apply, tder_apply, tder_apply, brk, brk, sum_mul_sum, sum_mul_sum]
  conv_rhs => rw [sum_comm (f := fun i j => tslot i Y * tslot j X)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_eq_single i, map_sub, map_mul, map_mul]
  · intro j _ hj
    rw [tslot_apply, tslot_apply, (commute_tpowOn (s := {j}) (by simpa using hj.symm) X Y).eq,
      sub_self]
  · simp

theorem tpowHom_mexp (X : Matrix n n ℝ) : tpowHom κ (exp X) = exp (tder κ X) := by
  rw [← tpowOn_univ, tder_apply]
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simp [tpowOn_empty]
  | insert i s hi ih =>
    rw [sum_insert hi, tpowOn_insert hi, ih, Matrix.exp_add_of_commute, ← map_mexp]; rfl
    exact Commute.sum_right _ _ _ fun j hj =>
      commute_tpowOn (s := {j}) (by simpa using (ne_of_mem_of_not_mem hj hi).symm) X X

theorem tpowHom_mul_tslot (M X : Matrix n n ℝ) (i : κ) :
    tpowHom κ M * tslot i X = tpow fun j => if j = i then M * X else M := by
  rw [tpowHom_apply, tslot_apply, tpowOn, ← tpow_mul]
  congr 1; funext j; by_cases h : j = i <;> simp [h]

theorem tslot_mul_tpowHom (M X : Matrix n n ℝ) (i : κ) :
    tslot i X * tpowHom κ M = tpow fun j => if j = i then X * M else M := by
  rw [tpowHom_apply, tslot_apply, tpowOn, ← tpow_mul]
  congr 1; funext j; by_cases h : j = i <;> simp [h]

/-- Intertwining passes to tensor powers. -/
theorem tpowHom_mul_tder {M X Y : Matrix n n ℝ} (h : M * X = Y * M) :
    tpowHom κ M * tder κ X = tder κ Y * tpowHom κ M := by
  simp only [tder_apply, mul_sum, sum_mul, tpowHom_mul_tslot, tslot_mul_tpowHom, h]

/-! ### Plücker vectors -/

/-- The pairing matrix of two families. -/
def pairM (e b : κ → n → ℝ) : Matrix κ κ ℝ := of fun i j => b j ⬝ᵥ e i

/-- The Plücker vector of a family. -/
def plk (e : κ → n → ℝ) : (κ → n) → ℝ := fun f => (of fun i j => e i (f j) : Matrix κ κ ℝ).det

/-- The pure tensor of a family. -/
def pure' (b : κ → n → ℝ) : (κ → n) → ℝ := fun f => ∏ j, b j (f j)

theorem pure_dot_plk (b e : κ → n → ℝ) : pure' b ⬝ᵥ plk e = (pairM e b).det := by
  simp only [dotProduct, pure', plk, pairM, det_apply', of_apply, prod_univ_sum,
    Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun f _ => by ring

theorem tpowHom_mulVec_plk (M : Matrix n n ℝ) (e : κ → n → ℝ) :
    tpowHom κ M *ᵥ plk e = plk fun i => M *ᵥ e i := by
  funext f
  exact pure_dot_plk (fun j => M (f j)) e

theorem pairM_comb (C : Matrix κ κ ℝ) (e b : κ → n → ℝ) :
    pairM (fun i => ∑ l, C i l • e l) b = C * pairM e b := by
  ext i j
  simp [pairM, Matrix.mul_apply, dotProduct_sum, dotProduct_smul]

theorem plk_comb (C : Matrix κ κ ℝ) (e : κ → n → ℝ) :
    plk (fun i => ∑ l, C i l • e l) = C.det • plk e := by
  funext f
  change _ = C.det * (of fun i j => e i (f j) : Matrix κ κ ℝ).det
  rw [← det_mul, plk]
  congr 1; ext i j
  simp [Matrix.mul_apply, Finset.sum_apply]

theorem comb_dot (x : κ → ℝ) (e : κ → n → ℝ) (w : n → ℝ) :
    (∑ l, x l • e l) ⬝ᵥ w = ∑ l, x l * (e l ⬝ᵥ w) := by
  simp [sum_dotProduct, smul_dotProduct]

theorem pairM_mulVec (e b : κ → n → ℝ) (x : κ → ℝ) (i : κ) :
    (pairM e b *ᵥ x) i = (∑ l, x l • b l) ⬝ᵥ e i := by
  rw [comb_dot]; simp [mulVec, dotProduct, pairM, mul_comm]

theorem det_pairM_self_ne_zero {e : κ → n → ℝ} (he : LinearIndependent ℝ e) :
    (pairM e e).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  apply hx
  have : nsq (∑ l, x l • e l) = 0 := by
    rw [nsq, comb_dot]
    refine sum_eq_zero fun l _ => ?_
    rw [dotProduct_comm, ← pairM_mulVec, h0]; simp
  exact funext (Fintype.linearIndependent_iff.1 he x (nsq_eq_zero.1 this))

theorem plk_ne_zero {e : κ → n → ℝ} (he : LinearIndependent ℝ e) : plk e ≠ 0 := fun h => by
  have := pure_dot_plk e e
  rw [h, dotProduct_zero] at this
  exact det_pairM_self_ne_zero he this.symm

theorem exists_sep {e : κ → n → ℝ} (he : LinearIndependent ℝ e) {w : n → ℝ}
    (hw : w ∉ span ℝ (Set.range e)) : ∃ ℓ : n → ℝ, (∀ i, ℓ ⬝ᵥ e i = 0) ∧ ℓ ⬝ᵥ w ≠ 0 := by
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (det_pairM_self_ne_zero he).isUnit) fun i => w ⬝ᵥ e i
  set p := ∑ l, x l • e l
  have hp : p ∈ span ℝ (Set.range e) :=
    sum_mem fun l _ => smul_mem _ _ (subset_span ⟨l, rfl⟩)
  have h0 : ∀ i, (w - p) ⬝ᵥ e i = 0 := fun i => by
    rw [sub_dotProduct, ← pairM_mulVec, hx, sub_self]
  refine ⟨w - p, h0, fun h => hw ?_⟩
  have : nsq (w - p) = 0 := by
    rw [nsq, dotProduct_sub, h, dotProduct_comm, comb_dot]
    simp [dotProduct_comm _ (w - p), h0]
  rwa [sub_eq_zero.1 (nsq_eq_zero.1 this)]

theorem pairM_update (e b : κ → n → ℝ) (j : κ) (ℓ : n → ℝ) :
    pairM e (Function.update b j ℓ) = (pairM e b).updateCol j fun i => ℓ ⬝ᵥ e i := by
  ext i l
  by_cases h : l = j
  · subst h; simp [pairM]
  · simp [pairM, h]

/-- A family whose Plücker vector is a nonzero multiple of that of `e` lies in the span of
`e`. -/
theorem mem_span_of_plk {e e' : κ → n → ℝ} (he : LinearIndependent ℝ e) {c : ℝ} (hc : c ≠ 0)
    (h : plk e' = c • plk e) (i : κ) : e' i ∈ span ℝ (Set.range e) := by
  by_contra hi
  obtain ⟨ℓ, hℓ, hℓ'⟩ := exists_sep he hi
  have key : ∀ b, (pairM e' b).det = c * (pairM e b).det := fun b => by
    rw [← pure_dot_plk, ← pure_dot_plk, h, dotProduct_smul, smul_eq_mul]
  have hcr : cramer (pairM e' e) (fun i => ℓ ⬝ᵥ e' i) = 0 := by
    funext j
    rw [cramer_apply, ← pairM_update, key, pairM_update,
      det_eq_zero_of_column_eq_zero j (fun i => by simp [hℓ]), mul_zero]; rfl
  have := mulVec_cramer (pairM e' e) fun i => ℓ ⬝ᵥ e' i
  rw [hcr, mulVec_zero, key] at this
  exact hℓ' ((smul_eq_zero.1 this.symm).resolve_left
    (mul_ne_zero hc (det_pairM_self_ne_zero he)) |> fun h => congrFun h i)

theorem exists_comb {e e' : κ → n → ℝ} (h : ∀ i, e' i ∈ span ℝ (Set.range e)) :
    ∃ C : Matrix κ κ ℝ, e' = fun i => ∑ l, C i l • e l := by
  choose C hC using fun i => (mem_span_range_iff_exists_fun ℝ).1 (h i)
  exact ⟨of C, funext fun i => (hC i).symm⟩

/-! ### The Plücker line of a subspace -/

/-- A basis of a subspace, as vectors of the ambient space. -/
noncomputable def frame (W : Submodule ℝ (n → ℝ)) : Fin (Module.finrank ℝ W) → n → ℝ :=
  fun i => Module.finBasis ℝ W i

theorem frame_indep (W : Submodule ℝ (n → ℝ)) : LinearIndependent ℝ (frame W) :=
  (Module.finBasis ℝ W).linearIndependent.map' W.subtype W.ker_subtype

theorem span_frame (W : Submodule ℝ (n → ℝ)) : span ℝ (Set.range (frame W)) = W := by
  have := congrArg (Submodule.map W.subtype) (Module.finBasis ℝ W).span_eq
  rw [Submodule.map_span, ← Set.range_comp, map_subtype_top] at this
  exact this

end GapTheory
