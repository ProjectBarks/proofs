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

public import HomologyGrowth.FormTheory.Ops
public import HomologyGrowth.FormTheory.Local

@[expose] public section

/-!
# Infinite-order elements for hermitian forms, from orthogonal pairs
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField MulOpposite

noncomputable section

variable {X : Sp} [Eps X]

/-- The conclusion of `InfC` for fixed data. -/
def HasInf (Γ : Subgroup X.Grp) (U : X.Sub) : Prop := ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g

variable (X) in
/-- The value `h(x, x)` as an element of `F`. -/
def val (x : X.V) : X.F := Function.invFun (algebraMap X.F X.D) (X.h.h x x)

theorem alg_op (k : X.F) : algebraMap X.F X.Dᵐᵒᵖ k = op (algebraMap X.F X.D k) := rfl

theorem val_eq {x : X.V} {k : X.F} (hk : algebraMap X.F X.D k = X.h.h x x) : val X x = k := by
  rw [val, ← hk, Function.leftInverse_invFun (algebraMap X.F X.D).injective k]

theorem alg_val (hε : X.ε = 1) (hc : IsCanonical X.ι) (x : X.V) :
    algebraMap X.F X.Dᵐᵒᵖ (val X x) = (fm X).h x x := by
  have hfix : X.ι.toFun (X.h.h x x) = X.h.h x x := by
    have key : ∀ k : ℤ, k = 1 → ∀ y z : X.D, y = k • z → z = y := by
      rintro k rfl y z h; rw [h, one_smul]
    exact key _ hε _ _ (X.h.symm x x)
  exact congrArg op (Function.invFun_eq (mem_range_of_fixed hc hfix))

theorem exists_orth_vecs (ha : (fm X).Aniso) {W : X.Sub} {n : ℕ} (hn : n ≤ X.dim W) :
    ∃ v : Fin n → X.V, (∀ i, v i ∈ W) ∧ (∀ i, v i ≠ 0) ∧
      ∀ i j, i ≠ j → (fm X).h (v i) (v j) = 0 := by
  obtain ⟨v, hv, h0, ho, -⟩ := ha.exists_orth_basis W
  exact ⟨fun i ↦ v (Fin.castLE hn i), fun i ↦ hv _, fun i ↦ ne_of_h (h0 _),
    fun i j hij ↦ ho _ _ fun h ↦ hij (Fin.castLE_injective hn h)⟩

theorem le_of_wUnif {s l : ℕ} (h : 1 ≤ wUnif s l) : s ≤ l := by
  unfold wUnif at h
  have := (Nat.one_le_div_iff (Nat.succ_pos s)).mp h
  omega

section Herm

variable (hε : X.ε = 1) (ha : X.h.Aniso) (hc : IsCanonical X.ι)
include hε ha hc

theorem val_ne {x : X.V} (hx : x ≠ 0) : val X x ≠ 0 := fun h ↦ hx (by
  have := alg_val hε hc x
  rw [h, map_zero] at this
  exact toForm_aniso X.h _ ha x this.symm)

theorem hasInf_pair {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp} (hΓ : X.Arith S Γ)
    {v : Place X.F} (hv : InS S v) {U : X.Sub} {x y : X.V} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : (fm X).h x y = 0) (hx0 : val X x ≠ 0) (hy0 : val X y ≠ 0)
    (hsq : LocSq (-(val X x * val X y)) v) : HasInf Γ U :=
  (skewPair hε hx hy hxy (alg_val hε hc x) (alg_val hε hc y) hx0 hy0).exists_inU ha hΓ hv hsq

theorem val_sum {n : ℕ} (w : Fin n → X.V)
    (hw : ∀ i j, i ≠ j → (fm X).h (w i) (w j) + (fm X).h (w j) (w i) = 0) (s : Fin n → X.F) :
    val X (∑ i, s i • w i) = ∑ i, val X (w i) * (s i * s i) := by
  apply (algebraMap X.F X.Dᵐᵒᵖ).injective
  rw [alg_val hε hc, Form.sum_left]
  simp only [Form.sum_right, h_f_left, h_f_right, map_sum, map_mul, alg_val hε hc]
  let M : Fin n → Fin n → X.Dᵐᵒᵖ := fun i j ↦ (s i * s j) • (fm X).h (w i) (w j)
  simp only [smul_smul]
  have key : ∀ i j, M i j + M j i = (2 : X.F) • (if i = j then M i i else 0) := by
    intro i j
    split_ifs with h
    · subst h; rw [two_smul]
    · simp only [M]; rw [mul_comm (s j), ← smul_add, hw i j h, smul_zero, smul_zero]
  let T := ∑ i, ∑ j, M i j
  have hT : T + ∑ i, ∑ j, M j i =
      (2 : X.F) • ∑ i, (fm X).h (w i) (w i) *
        (algebraMap X.F X.Dᵐᵒᵖ (s i) * algebraMap X.F X.Dᵐᵒᵖ (s i)) := by
    simp only [T, ← Finset.sum_add_distrib, key, ← Finset.smul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [M]; rw [Algebra.smul_def, ← map_mul, Algebra.commutes]
  rw [Finset.sum_comm (f := fun i j ↦ M j i)] at hT
  change T + T = _ at hT
  rw [← two_smul X.F] at hT
  refine Eq.trans ?_ (smul_right_injective _ two_ne_zero hT)
  simp only [T, M, mul_comm]

/-- The signature rows. -/
theorem hasInf_sig {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp} (hΓ : X.Arith S Γ)
    {v : InfinitePlace X.F} (hv : v.IsReal)
    (hs : (∀ c : X.D, c ∈ Set.range (algebraMap X.F X.D)) ∨ ¬ Splits X.D (.inl v : Place X.F))
    {U : X.Sub} (hU : 1 ≤ wSig (X.rhoIn U hv)) : HasInf Γ U := by
  obtain ⟨s, hs⟩ := exists_sign hε ha hc hv hs
  rw [rhoIn_eq hv hs] at hU
  have hq : ∀ x, s.q x = InfinitePlace.embedding_of_isReal hv (val X x) := fun x ↦ by
    obtain ⟨a, ha, h⟩ := hs x; rw [h, val_eq ha]
  have hr : s.rho U ≠ 0 := fun h ↦ by rw [h] at hU; simp [wSig] at hU
  have hp : 0 < s.pos U := lt_of_lt_of_le (Nat.pos_of_ne_zero hr) (min_le_left _ _)
  have hn : 0 < s.negIdx U := lt_of_lt_of_le (Nat.pos_of_ne_zero hr) (min_le_right _ _)
  obtain ⟨x, hx, hxq⟩ := s.exists_pos_vec hp
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, s.q_zero] at hxq; exact lt_irrefl _ hxq
  have hle : X.Dᵐᵒᵖ ∙ x ≤ U := (span_singleton_le_iff_mem x U).mpr hx
  have h1 := s.negIdx_block hle
  have h2 : s.negIdx (X.Dᵐᵒᵖ ∙ x) = 0 := by
    have := s.pos_add_negIdx (X.Dᵐᵒᵖ ∙ x)
    rw [s.pos_span hxq, finrank_span_singleton hx0] at this; omega
  obtain ⟨z, hz, hzq⟩ := s.neg.exists_pos_vec (W := (fm X).block (X.Dᵐᵒᵖ ∙ x) U)
    (by change 0 < s.negIdx _; omega)
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, s.neg.q_zero] at hzq; exact lt_irrefl _ hzq
  rw [Sign.neg_q, neg_pos, hq] at hzq
  rw [hq] at hxq
  refine hasInf_pair hε ha hc hΓ (v := .inl v) trivial hx hz.1
    ((fm X).comm_zero.mp ((fm X).mem_perp_span_singleton.mp hz.2)) (val_ne hε ha hc hx0)
    (val_ne hε ha hc hz0) (locSq_real hv ?_)
  rw [map_neg, map_mul]
  nlinarith

/-- The complex row of type (O). -/
theorem hasInf_complex {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp} (hΓ : X.Arith S Γ)
    {v : InfinitePlace X.F} (hv : ¬ v.IsReal) {U : X.Sub} (hU : 2 ≤ X.dim U) : HasInf Γ U := by
  obtain ⟨w, hw, h0, ho⟩ := exists_orth_vecs (toForm_aniso X.h Eps.cases ha) hU
  exact hasInf_pair hε ha hc hΓ (v := .inl v) trivial (hw 0) (hw 1) (ho 0 1 (by decide))
    (val_ne hε ha hc (h0 0)) (val_ne hε ha hc (h0 1)) (locSq_complex hv _)

/-- Finite places. -/
theorem hasInf_fin {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp} (hΓ : X.Arith S Γ)
    {v : FinPlace X.F} (hv : v ∈ S) {U : X.Sub} {x : X.V} (hx : x ∈ U) (hx0 : x ≠ 0)
    (w : Fin 4 → X.V) (hw : ∀ i, w i ∈ U) (hw0 : ∀ i, w i ≠ 0)
    (hxw : ∀ i, (fm X).h x (w i) = 0)
    (hww : ∀ i j, i ≠ j → (fm X).h (w i) (w j) + (fm X).h (w j) (w i) = 0) : HasInf Γ U := by
  obtain ⟨s, hs0, hs⟩ := exists_locSq_of_iso v (val_ne hε ha hc hx0) (fun i ↦ val X (w i))
    (fun i ↦ val_ne hε ha hc (hw0 i))
    (iso_five v (val_ne hε ha hc hx0) _ fun i ↦ val_ne hε ha hc (hw0 i))
  rw [← val_sum hε ha hc w hww] at hs0 hs
  refine hasInf_pair hε ha hc hΓ (v := .inr v) hv hx
    (sum_mem fun i _ ↦ U.smul_of_tower_mem _ (hw i)) ?_ (val_ne hε ha hc hx0)
    (right_ne_zero_of_mul (neg_ne_zero.mp hs0)) hs
  rw [Form.sum_right]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h_f_right, hxw, smul_zero]

end Herm

end

end FormTheory
