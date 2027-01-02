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

public import HomologyGrowth.FormTheory.Space

@[expose] public section

/-!
# Signatures of subspaces at a real place
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField MulOpposite
open scoped TensorProduct

noncomputable section

section Alg

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D]

/-- If `u ∉ F` squares to an element of `F` that is positive at the real place `v`, then
`v.Completion ⊗ D` has a zero divisor. -/
theorem splits_of_sq_pos {v : InfinitePlace F} (hv : v.IsReal) {u : D} {a : F}
    (hu : u ∉ Set.range (algebraMap F D)) (hsq : u * u = algebraMap F D a)
    (ha : 0 < InfinitePlace.embedding_of_isReal hv a) : Splits D (.inl v : Place F) := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have he : e (algebraMap F v.Completion a) = InfinitePlace.embedding_of_isReal hv a := by
    simp only [e, InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      AbsoluteValue.Completion.algebraMap_def, InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    rfl
  let r : v.Completion := e.symm (Real.sqrt (InfinitePlace.embedding_of_isReal hv a))
  have hr : r * r = algebraMap F v.Completion a := by
    apply e.injective
    rw [map_mul, he, RingEquiv.apply_symm_apply, Real.mul_self_sqrt ha.le]
  have hu' : u ∉ (F ∙ (1 : D)) := by
    rw [mem_span_singleton]
    rintro ⟨c, rfl⟩; exact hu ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  obtain ⟨f, hf, hf1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  have hf1' : f 1 = 0 := by
    have : f 1 ∈ (F ∙ (1 : D)).map f := mem_map_of_mem (mem_span_singleton_self _)
    rwa [hf1, mem_bot] at this
  let L : v.Completion ⊗[F] D →ₗ[F] v.Completion :=
    (TensorProduct.rid F v.Completion).toLinearMap ∘ₗ f.lTensor v.Completion
  have hL : ∀ (s : v.Completion) (c : D), L (s ⊗ₜ c) = f c • s := fun s c ↦ by simp [L]
  have hne : ∀ s : v.Completion, (s ⊗ₜ[F] (1 : D) + (1 : v.Completion) ⊗ₜ[F] u) ≠ 0 := by
    intro s h
    have := congrArg L h
    rw [map_add, hL, hL, hf1', zero_smul, zero_add, map_zero] at this
    exact hf ((smul_eq_zero.mp this).resolve_right one_ne_zero)
  have hmul : (r ⊗ₜ[F] (1 : D) + (1 : v.Completion) ⊗ₜ[F] u) *
      ((-r) ⊗ₜ[F] (1 : D) + (1 : v.Completion) ⊗ₜ[F] u) = 0 := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hsq,
      mul_neg, hr, Algebra.algebraMap_eq_smul_one (A := D), ← TensorProduct.smul_tmul,
      TensorProduct.neg_tmul]
    rw [← Algebra.algebraMap_eq_smul_one]; abel
  refine ⟨_, hne r, fun hunit ↦ hne (-r) ?_⟩
  exact (hunit.mul_right_eq_zero).mp hmul

theorem mem_range_of_fixed {ι : Involution F D} (hc : IsCanonical ι) {x : D}
    (hx : ι.toFun x = x) : x ∈ Set.range (algebraMap F D) := by
  obtain ⟨t, ht⟩ := (hc x).1
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  refine ⟨t / 2, ?_⟩
  rw [hx, ← two_mul] at ht
  rw [div_eq_inv_mul, map_mul, map_inv₀, ht, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]

theorem norm_pos {ι : Involution F D} (hc : IsCanonical ι) {v : InfinitePlace F}
    (hv : v.IsReal) (hs : (∀ c : D, c ∈ Set.range (algebraMap F D)) ∨
      ¬ Splits D (.inl v : Place F)) {c : D} (hc0 : c ≠ 0) :
    ∃ n : F, algebraMap F D n = ι.toFun c * c ∧ 0 < InfinitePlace.embedding_of_isReal hv n := by
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := hc c
  refine ⟨n, hn, ?_⟩
  have hι0 : ι.toFun c ≠ 0 := fun h ↦ hc0 (by rw [← ι.involutive c, h, inv_zero])
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact mul_ne_zero hι0 hc0 hn.symm
  rcases lt_or_gt_of_ne ((map_ne_zero (InfinitePlace.embedding_of_isReal hv)).mpr hn0) with
    hneg | hpos
  swap; · exact hpos
  exfalso
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  have hcomm : c * ι.toFun c = ι.toFun c * c := by
    have : c * (ι.toFun c + c) = (ι.toFun c + c) * c := by rw [← ht, Algebra.commutes]
    rw [mul_add, add_mul] at this
    exact add_right_cancel this
  have hsq : (c - ι.toFun c) * (c - ι.toFun c) = algebraMap F D (t * t - 4 * n) := by
    rw [map_sub, map_mul, map_mul, ht, hn, map_ofNat]
    have h4 : (4 : D) * (ι.toFun c * c) = ι.toFun c * c + ι.toFun c * c + ι.toFun c * c +
        ι.toFun c * c := by noncomm_ring
    rw [h4]
    simp only [sub_mul, mul_sub, add_mul, mul_add, hcomm]
    abel
  have hpos : 0 < InfinitePlace.embedding_of_isReal hv (t * t - 4 * n) := by
    rw [map_sub, map_mul, map_mul, map_ofNat]
    nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv t)]
  have hfix : (c - ι.toFun c) ∉ Set.range (algebraMap F D) := by
    rintro ⟨b, hb⟩
    have := ι.map_algebraMap b
    rw [hb, sub_eq_add_neg, ι.map_add, inv_neg, ι.involutive] at this
    have h0 : c - ι.toFun c = 0 := by
      have : (2 : D) * (c - ι.toFun c) = 0 := by
        rw [two_mul, sub_eq_add_neg]; nth_rewrite 1 [← this]; abel
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    rw [h0, mul_zero] at hsq
    have : t * t - 4 * n = 0 := (algebraMap F D).injective (by rw [← hsq, map_zero])
    rw [this, map_zero] at hpos
    exact lt_irrefl _ hpos
  rcases hs with hs | hs
  · exact hfix (hs _)
  · exact hs (splits_of_sq_pos hv hfix hsq hpos)

end Alg

variable (X : Sp)

theorem surj_of_finrank_one {K L : Type} [Field K] [DivisionRing L] [Algebra K L]
    (h : finrank K L = 1) (x : L) : x ∈ Set.range (algebraMap K L) := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 x

theorem surj_O (hO : X.IsO) (c : X.D) : c ∈ Set.range (algebraMap X.F X.D) := by
  obtain ⟨e, rfl⟩ := surj_of_finrank_one hO.2.2.1 c
  obtain ⟨a, rfl⟩ := surj_of_finrank_one hO.1 e
  exact ⟨a, IsScalarTower.algebraMap_apply _ _ _ _⟩

theorem canon_O (hO : X.IsO) : IsCanonical X.ι := fun _ ↦ ⟨surj_O X hO _, surj_O X hO _⟩

/-- The involution as an `F`-linear map. -/
def invLin : X.D →ₗ[X.F] X.D where
  toFun := X.ι.toFun
  map_add' := X.ι.map_add
  map_smul' a x := by
    rw [Algebra.smul_def, X.ι.map_mul, X.ι.map_algebraMap, RingHom.id_apply, Algebra.smul_def,
      Algebra.commutes]

theorem fixed_U (hU : X.IsU) {x : X.D} (hx : X.ι.toFun x = x) :
    x ∈ Set.range (algebraMap X.F X.D) := by
  have : Module.Finite X.F X.E := Module.finite_of_finrank_pos (by rw [hU.1]; omega)
  have : Module.Finite X.E X.D := Module.finite_of_finrank_pos (by rw [hU.2.2.1]; omega)
  have h2 : finrank X.F X.D = 2 := by
    rw [← finrank_mul_finrank X.F X.E X.D, hU.1, hU.2.2.1]
  have : Module.Finite X.F X.D := Module.finite_of_finrank_pos (by omega)
  let Fix := LinearMap.ker (invLin X - LinearMap.id)
  have hmem : ∀ y, y ∈ Fix ↔ X.ι.toFun y = y := fun y ↦ by
    simp [Fix, invLin, sub_eq_zero]
  have hle : X.F ∙ (1 : X.D) ≤ Fix := by
    rw [span_singleton_le_iff_mem, hmem, inv_one]
  have htop : Fix < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    obtain ⟨e, he⟩ := hU.2.2.2.1
    exact he ((hmem _).mp (h ▸ mem_top))
  have h3 := finrank_lt_finrank_of_lt htop
  rw [finrank_top, h2] at h3
  have h4 : X.F ∙ (1 : X.D) = Fix :=
    eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton one_ne_zero]; omega)
  have := (hmem x).mpr hx
  rw [← h4, mem_span_singleton] at this
  obtain ⟨a, rfl⟩ := this
  exact ⟨a, Algebra.algebraMap_eq_smul_one a⟩

theorem canon_U (hU : X.IsU) : IsCanonical X.ι := by
  intro c
  obtain ⟨e, rfl⟩ := surj_of_finrank_one hU.2.2.1 c
  refine ⟨fixed_U X hU (by rw [X.ι.map_add, X.ι.involutive, add_comm]), fixed_U X hU ?_⟩
  rw [X.ι.map_mul, X.ι.involutive]

variable {X} [Eps X]

theorem exists_sign (hε : X.ε = 1) (ha : X.h.Aniso) (hc : IsCanonical X.ι)
    {v : InfinitePlace X.F} (hv : v.IsReal)
    (hs : (∀ c : X.D, c ∈ Set.range (algebraMap X.F X.D)) ∨ ¬ Splits X.D (.inl v : Place X.F)) :
    ∃ s : Sign (fm X), ∀ x, ∃ a : X.F, algebraMap X.F X.D a = X.h.h x x ∧
      s.q x = InfinitePlace.embedding_of_isReal hv a := by
  have hval : ∀ x, ∃ k : X.F, algebraMap X.F X.Dᵐᵒᵖ k = (fm X).h x x := by
    intro x
    have hfix : X.ι.toFun (X.h.h x x) = X.h.h x x := by
      have := X.h.symm x x
      have key : ∀ k : ℤ, k = 1 → ∀ y z : X.D, y = k • z → z = y := by
        rintro k rfl y z h; rw [h, one_smul]
      exact key _ hε _ _ this
    obtain ⟨k, hk⟩ := mem_range_of_fixed hc hfix
    exact ⟨k, congrArg op hk⟩
  have hnorm : ∀ c : X.Dᵐᵒᵖ, c ≠ 0 → ∃ k : X.F, algebraMap X.F X.Dᵐᵒᵖ k = c * (fm X).σ c ∧
      0 < InfinitePlace.embedding_of_isReal hv k := by
    intro c hc0
    obtain ⟨n, hn, hp⟩ := norm_pos hc hv hs (c := c.unop) (fun h ↦ hc0 (unop_injective h))
    exact ⟨n, congrArg op hn, hp⟩
  refine ⟨Sign.ofEmb _ (toForm_aniso X.h _ ha) hval hnorm, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := hval x
  exact ⟨k, congrArg unop hk, Sign.ofEmb_q _ _ _ _ hk⟩

theorem posIn_eq {s : Sign (fm X)} {σ : X.F → ℝ}
    (hs : ∀ x, ∃ a : X.F, algebraMap X.F X.D a = X.h.h x x ∧ s.q x = σ a) (U : X.Sub) :
    X.posIn U σ = s.pos U := by
  unfold Sp.posIn Sign.pos
  congr 1
  ext k
  constructor
  · rintro ⟨W, hW, rfl, h⟩
    refine ⟨W, hW, fun x hx hx0 ↦ ?_, rfl⟩
    obtain ⟨a, ha, hq⟩ := hs x
    obtain ⟨b, hb, hp⟩ := h x hx hx0
    rw [hq, (algebraMap X.F X.D).injective (ha.trans hb.symm)]; exact hp
  · rintro ⟨W, hW, h, rfl⟩
    refine ⟨W, hW, rfl, fun x hx hx0 ↦ ?_⟩
    obtain ⟨a, ha, hq⟩ := hs x
    exact ⟨a, ha, hq ▸ h x hx hx0⟩

theorem rhoIn_eq {s : Sign (fm X)} {v : InfinitePlace X.F} (hv : v.IsReal)
    (hs : ∀ x, ∃ a : X.F, algebraMap X.F X.D a = X.h.h x x ∧
      s.q x = InfinitePlace.embedding_of_isReal hv a) (U : X.Sub) :
    X.rhoIn U hv = s.rho U := by
  unfold Sp.rhoIn Sign.rho Sign.negIdx
  rw [posIn_eq hs, posIn_eq (s := s.neg) (fun x ↦ ?_)]
  obtain ⟨a, ha, hq⟩ := hs x
  exact ⟨a, ha, by rw [Sign.neg_q, hq]⟩

variable (X) in
theorem posIn_top (σ : X.F → ℝ) : X.posIn ⊤ σ = posIndex X.h σ := by
  simp only [Sp.posIn, posIndex, le_top, true_and]; rfl

variable (X) in
theorem rhoIn_top {v : InfinitePlace X.F} (hv : v.IsReal) : X.rhoIn ⊤ hv = rho X.h hv := by
  rw [Sp.rhoIn, rho, posIn_top, posIn_top]

end

end FormTheory
