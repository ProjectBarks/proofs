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

public import HomologyGrowth.FormTheory.Herm

@[expose] public section

/-!
# Quaternion division algebras with canonical involution
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField
open scoped TensorProduct

noncomputable section

section Quat

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [Algebra F D]
  (ι : Involution F D)

/-- The trace. -/
def tr (c : D) : F := Function.invFun (algebraMap F D) (ι.toFun c + c)

/-- The norm. -/
def nr (c : D) : F := Function.invFun (algebraMap F D) (ι.toFun c * c)

include ι in
theorem two_ne_zero_D : (2 : D) ≠ 0 := by
  have : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
  exact two_ne_zero

theorem inv_sub (a b : D) : ι.toFun (a - b) = ι.toFun a - ι.toFun b := by
  rw [sub_eq_add_neg, ι.map_add, inv_neg, ← sub_eq_add_neg]

theorem pure_sub (c : D) : ι.toFun (c - ι.toFun c) = -(c - ι.toFun c) := by
  rw [inv_sub, ι.involutive, neg_sub]

theorem eq_zero_of_pure_fixed {c : D} (hc : ι.toFun c = -c)
    (hf : c ∈ Set.range (algebraMap F D)) : c = 0 := by
  obtain ⟨k, rfl⟩ := hf
  rw [ι.map_algebraMap] at hc
  have : (2 : D) * algebraMap F D k = 0 := by
    rw [two_mul]; nth_rw 1 [hc]; exact neg_add_cancel _
  exact (mul_eq_zero.mp this).resolve_left (two_ne_zero_D ι)

theorem exists_pure (h : ∃ c : D, ι.toFun c ≠ c) : ∃ u : D, u ≠ 0 ∧ ι.toFun u = -u := by
  obtain ⟨c, hc⟩ := h
  exact ⟨_, sub_ne_zero.mpr hc.symm, pure_sub ι c⟩

variable (hc : IsCanonical ι)
include hc

theorem alg_tr (c : D) : algebraMap F D (tr ι c) = ι.toFun c + c := Function.invFun_eq (hc c).1

theorem alg_nr (c : D) : algebraMap F D (nr ι c) = ι.toFun c * c := Function.invFun_eq (hc c).2

theorem nr_ne {c : D} (h : c ≠ 0) : nr ι c ≠ 0 := fun h0 ↦ by
  have := alg_nr ι hc c
  rw [h0, map_zero] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · exact h (by rw [← ι.involutive c, h1, inv_zero])
  · exact h h1

theorem mul_inv_comm (c : D) : c * ι.toFun c = ι.toFun c * c := by
  have : c * (ι.toFun c + c) = (ι.toFun c + c) * c := by rw [← alg_tr ι hc, Algebra.commutes]
  rw [mul_add, add_mul] at this
  exact add_right_cancel this

theorem quad_eq (c : D) :
    c * c = algebraMap F D (tr ι c) * c - algebraMap F D (nr ι c) := by
  rw [alg_tr ι hc, alg_nr ι hc, add_mul, add_sub_cancel_left]

theorem pure_sq {u : D} (hu : ι.toFun u = -u) : u * u = algebraMap F D (-nr ι u) := by
  rw [map_neg, alg_nr ι hc, hu, neg_mul, neg_neg]

theorem nr_mul (c d : D) : nr ι (c * d) = nr ι c * nr ι d := by
  apply (algebraMap F D).injective
  rw [map_mul, alg_nr ι hc, alg_nr ι hc, alg_nr ι hc, ι.map_mul, mul_assoc (ι.toFun d),
    ← mul_assoc (ι.toFun c), ← alg_nr ι hc c, ← mul_assoc, ← Algebra.commutes, mul_assoc]

/-- A nonzero pure element anticommuting with a given nonzero pure element. -/
theorem exists_anti (hcen : ∀ c : D, (∀ d, c * d = d * c) → c ∈ Set.range (algebraMap F D))
    {u : D} (hu0 : u ≠ 0) (hu : ι.toFun u = -u) :
    ∃ w : D, w ≠ 0 ∧ ι.toFun w = -w ∧ w * u = -(u * w) := by
  obtain ⟨c, hc'⟩ : ∃ c, u * c ≠ c * u := by
    by_contra! h
    exact hu0 (eq_zero_of_pure_fixed ι hu (hcen u h))
  refine ⟨u * c - c * u, sub_ne_zero.mpr hc', ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (hc c).1
    have hιc : ι.toFun c = algebraMap F D t - c := by rw [ht, add_sub_cancel_right]
    rw [inv_sub, ι.map_mul, ι.map_mul, hu, hιc]
    simp only [mul_neg, neg_mul, sub_mul, mul_sub, Algebra.commutes t u]
    abel
  · rw [sub_mul, mul_sub, mul_assoc c, pure_sq ι hc hu, ← mul_assoc u u, pure_sq ι hc hu,
      Algebra.commutes, mul_assoc]
    abel

omit hc in
theorem pure_mul {u w : D} (hu : ι.toFun u = -u) (hw : ι.toFun w = -w)
    (huw : w * u = -(u * w)) : ι.toFun (u * w) = -(u * w) := by
  rw [ι.map_mul, hu, hw, neg_mul_neg, huw]

/-! ### A quaternion basis -/

omit hc in
/-- A quaternion basis `1, i, j, ij`. -/
structure QB where
  i : D
  j : D
  i0 : i ≠ 0
  j0 : j ≠ 0
  hi : ι.toFun i = -i
  hj : ι.toFun j = -j
  hij : j * i = -(i * j)

theorem nonempty_QB (hcen : ∀ c : D, (∀ d, c * d = d * c) → c ∈ Set.range (algebraMap F D))
    (h : ∃ c : D, ι.toFun c ≠ c) : Nonempty (QB ι) := by
  obtain ⟨i, i0, hi⟩ := exists_pure ι h
  obtain ⟨j, j0, hj, hij⟩ := exists_anti ι hc hcen i0 hi
  exact ⟨⟨i, j, i0, j0, hi, hj, hij⟩⟩

namespace QB

variable {ι} (Q : QB ι)

def b : Fin 4 → D := ![1, Q.i, Q.j, Q.i * Q.j]

def w : Fin 4 → F := ![1, nr ι Q.i, nr ι Q.j, nr ι (Q.i * Q.j)]

/-- The pure element with coordinates `s`. -/
def pure (s : Fin 3 → F) : D :=
  algebraMap F D (s 0) * Q.i + algebraMap F D (s 1) * Q.j + algebraMap F D (s 2) * (Q.i * Q.j)

def pw : Fin 3 → F := ![-nr ι Q.i, -nr ι Q.j, -nr ι (Q.i * Q.j)]

theorem hk : ι.toFun (Q.i * Q.j) = -(Q.i * Q.j) := pure_mul ι Q.hi Q.hj Q.hij

theorem pw_ne (k : Fin 3) : Q.pw k ≠ 0 := by
  fin_cases k
  · exact neg_ne_zero.mpr (nr_ne ι hc Q.i0)
  · exact neg_ne_zero.mpr (nr_ne ι hc Q.j0)
  · exact neg_ne_zero.mpr (nr_ne ι hc (mul_ne_zero Q.i0 Q.j0))

theorem pure_pure (s : Fin 3 → F) : ι.toFun (Q.pure s) = -Q.pure s := by
  rw [pure, ι.map_add, ι.map_add, ι.map_mul, ι.map_mul, ι.map_mul, ι.map_algebraMap,
    ι.map_algebraMap, ι.map_algebraMap, Q.hk hc, Q.hi, Q.hj]
  simp only [neg_add, ← Algebra.commutes, mul_neg]

theorem anti_ik : Q.i * Q.j * Q.i = -(Q.i * (Q.i * Q.j)) := by
  rw [mul_assoc, Q.hij, mul_neg]

theorem anti_jk : Q.i * Q.j * Q.j = -(Q.j * (Q.i * Q.j)) := by
  rw [← mul_assoc Q.j, Q.hij, neg_mul, neg_neg, mul_assoc]

theorem sym_eq (k l : Fin 4) :
    ι.toFun (Q.b k) * Q.b l + ι.toFun (Q.b l) * Q.b k =
      algebraMap F D (if k = l then 2 * Q.w k else 0) := by
  have diag : ∀ c : D, ι.toFun c * c + ι.toFun c * c = algebraMap F D (2 * nr ι c) := fun c ↦ by
    rw [map_mul, alg_nr ι hc, map_ofNat, two_mul]
  have h1 : nr ι (1 : D) = 1 := (algebraMap F D).injective (by
    rw [alg_nr ι hc, inv_one, one_mul, map_one])
  have off : ∀ {u v : D}, ι.toFun u = -u → ι.toFun v = -v → v * u = -(u * v) →
      ι.toFun u * v + ι.toFun v * u = 0 := fun hu hv huv ↦ by
    rw [hu, hv, neg_mul, neg_mul, huv, neg_neg, neg_add_cancel]
  have off1 : ∀ {u : D}, ι.toFun u = -u → ι.toFun 1 * u + ι.toFun u * 1 = 0 := fun hu ↦ by
    rw [inv_one, hu, one_mul, mul_one, add_neg_cancel]
  have a1 := off Q.hi Q.hj Q.hij
  have a2 := off Q.hi (Q.hk hc) (Q.anti_ik hc)
  have a3 := off Q.hj (Q.hk hc) (Q.anti_jk hc)
  have b1 := off1 Q.hi
  have b2 := off1 Q.hj
  have b3 := off1 (Q.hk hc)
  fin_cases k <;> fin_cases l <;> simp only [b, w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Fin.isValue, Fin.reduceEq, ite_true, ite_false, map_zero]
  · rw [← h1]; exact diag 1
  · exact b1
  · exact b2
  · exact b3
  · rw [add_comm]; exact b1
  · exact diag _
  · exact a1
  · exact a2
  · rw [add_comm]; exact b2
  · rw [add_comm]; exact a1
  · exact diag _
  · exact a3
  · rw [add_comm]; exact b3
  · rw [add_comm]; exact a2
  · rw [add_comm]; exact a3
  · exact diag _

/-- The norm identity after base change. -/
theorem norm_tensor {L : Type} [Field L] [Algebra F L] (t : Fin 4 → L) :
    (∑ k, t k ⊗ₜ[F] ι.toFun (Q.b k)) * (∑ l, t l ⊗ₜ[F] Q.b l) =
      (∑ k, algebraMap F L (Q.w k) * (t k * t k)) ⊗ₜ[F] (1 : D) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let M : Fin 4 → Fin 4 → L ⊗[F] D := fun k l ↦ (t k * t l) ⊗ₜ[F] (ι.toFun (Q.b k) * Q.b l)
  have hM : (∑ k, t k ⊗ₜ[F] ι.toFun (Q.b k)) * (∑ l, t l ⊗ₜ[F] Q.b l) = ∑ k, ∑ l, M k l := by
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, M]
    exact Finset.sum_comm
  rw [hM]
  apply smul_right_injective (L ⊗[F] D) (two_ne_zero (α := L))
  have key : ∀ k l, M k l + M l k =
      if k = l then (2 : L) • ((algebraMap F L (Q.w k) * (t k * t k)) ⊗ₜ[F] (1 : D)) else 0 := by
    intro k l
    simp only [M]
    rw [mul_comm (t l), ← TensorProduct.tmul_add, Q.sym_eq hc, Algebra.algebraMap_eq_smul_one,
      ← TensorProduct.smul_tmul]
    split_ifs with h
    · subst h
      rw [TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, map_mul, map_ofNat]
      congr 1; ring
    · rw [zero_smul, TensorProduct.zero_tmul]
  change (2 : L) • _ = (2 : L) • _
  rw [two_smul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, key, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    TensorProduct.sum_tmul, Finset.smul_sum]

/-- The norm identity over `F`. -/
theorem nr_comb (t : Fin 4 → F) :
    nr ι (∑ k, algebraMap F D (t k) * Q.b k) = ∑ k, Q.w k * (t k * t k) := by
  have h := Q.norm_tensor hc t
  have h2 := congrArg (Algebra.TensorProduct.lid F D) h
  simp only [map_mul, map_sum, Algebra.TensorProduct.lid_tmul, Algebra.algebraMap_self,
    RingHom.id_apply, Algebra.smul_def, mul_one] at h2
  apply (algebraMap F D).injective
  rw [alg_nr ι hc]
  simp only [map_sum, map_mul]
  rw [← h2]
  congr 1
  have := map_sum (AddMonoidHom.mk' ι.toFun ι.map_add)
    (fun k ↦ algebraMap F D (t k) * Q.b k) Finset.univ
  refine this.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  change ι.toFun _ = _
  rw [ι.map_mul, ι.map_algebraMap, Algebra.commutes]

theorem pure_eq (s : Fin 3 → F) :
    Q.pure s = ∑ k, algebraMap F D ((![0, s 0, s 1, s 2] : Fin 4 → F) k) * Q.b k := by
  simp [pure, b, Fin.sum_univ_four]

theorem pure_sq' (s : Fin 3 → F) :
    Q.pure s * Q.pure s = algebraMap F D (∑ k, Q.pw k * (s k * s k)) := by
  rw [pure_sq ι hc (Q.pure_pure hc s), Q.pure_eq hc, Q.nr_comb hc]
  congr 1
  simp [w, pw, Fin.sum_univ_four, Fin.sum_univ_three]; ring

/-- Coordinates. -/
def comb : (Fin 4 → F) →ₗ[F] D := Fintype.linearCombination F Q.b

theorem comb_apply (t : Fin 4 → F) : Q.comb t = ∑ k, algebraMap F D (t k) * Q.b k := by
  simp only [comb, Fintype.linearCombination_apply, Algebra.smul_def]

theorem comb_inj : Function.Injective (Q.comb) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  rw [comb_apply hc] at ht
  -- extract coordinates with the trace form
  have key : ∀ l, ∑ k, algebraMap F D (t k) *
      (ι.toFun (Q.b l) * Q.b k + ι.toFun (Q.b k) * Q.b l) = 0 := by
    intro l
    have h1 : ∑ k, algebraMap F D (t k) * ι.toFun (Q.b k) = 0 := by
      have := congrArg ι.toFun ht
      rw [inv_zero] at this
      refine Eq.trans ?_ this
      refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' ι.toFun ι.map_add) _ _).symm
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = ι.toFun _
      rw [ι.map_mul, ι.map_algebraMap, Algebra.commutes]
    have h2 := congrArg (ι.toFun (Q.b l) * ·) ht
    have h3 := congrArg (· * Q.b l) h1
    simp only [Finset.mul_sum, Finset.sum_mul, mul_zero, zero_mul] at h2 h3
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    rw [h3, add_zero, ← h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.commutes, mul_assoc]
  funext l
  have := key l
  simp only [Q.sym_eq hc, ← map_mul, ← map_sum, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at this
  have h0 := (map_eq_zero_iff _ (algebraMap F D).injective).mp this
  have hw : Q.w l ≠ 0 := by
    fin_cases l
    · exact one_ne_zero
    · exact nr_ne ι hc Q.i0
    · exact nr_ne ι hc Q.j0
    · exact nr_ne ι hc (mul_ne_zero Q.i0 Q.j0)
  exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero two_ne_zero hw)

/-- If `L ⊗ D` is not a division algebra, the norm form is isotropic over `L`. -/
theorem iso_of_zeroDiv (h4 : finrank F D = 4) {L : Type} [Field L] [Algebra F L]
    (h : ∃ x : L ⊗[F] D, x ≠ 0 ∧ ¬ IsUnit x) :
    ∃ t : Fin 4 → L, t ≠ 0 ∧ ∑ k, algebraMap F L (Q.w k) * (t k * t k) = 0 := by
  have : Module.Finite F D := Module.finite_of_finrank_pos (by omega)
  have hbij : Function.Bijective (Q.comb) :=
    ⟨Q.comb_inj hc, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h4]; simp)).mp (Q.comb_inj hc)⟩
  let B : Basis (Fin 4) F D := (Pi.basisFun F (Fin 4)).map (LinearEquiv.ofBijective _ hbij)
  have hB : ∀ k, B k = Q.b k := fun k ↦ by simp [B, comb]
  obtain ⟨x, hx0, hx⟩ := h
  let BL := Algebra.TensorProduct.basis L B
  let t : Fin 4 → L := fun k ↦ BL.repr x k
  have hxt : ∑ k, t k ⊗ₜ[F] Q.b k = x := by
    conv_rhs => rw [← BL.sum_repr x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.TensorProduct.basis_repr_symm_apply', hB]
  refine ⟨t, fun h0 ↦ hx0 ?_, ?_⟩
  · rw [← hxt, h0]; simp
  by_contra hn
  apply hx
  have h1 := Q.norm_tensor hc t
  rw [hxt] at h1
  have hu : IsUnit ((∑ k, t k ⊗ₜ[F] ι.toFun (Q.b k)) * x) := by
    rw [h1]
    exact (IsUnit.mk0 _ hn).map (Algebra.TensorProduct.includeLeft (R := F) (S := F) (B := D))
  have : Module.Finite L (L ⊗[F] D) := Module.Finite.of_basis BL
  -- a left-invertible element of a finite-dimensional algebra is a unit
  obtain ⟨u, hu⟩ := hu
  have hl : (↑u⁻¹ * ∑ k, t k ⊗ₜ[F] ι.toFun (Q.b k)) * x = 1 := by
    rw [mul_assoc, ← hu, Units.inv_mul]
  set y := (↑u⁻¹ * ∑ k, t k ⊗ₜ[F] ι.toFun (Q.b k))
  have hinj : Function.Injective (LinearMap.mulLeft L x) := fun a b hab ↦ by
    have := congrArg (y * ·) hab
    simpa only [LinearMap.mulLeft_apply, ← mul_assoc, hl, one_mul] using this
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  have hz' : x * z = 1 := hz
  have : z = y := by rw [← one_mul z, ← hl, mul_assoc, hz', mul_one]
  exact ⟨⟨x, y, this ▸ hz', hl⟩, rfl⟩

end QB

end Quat

end

end FormTheory
