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

public import FunctionFieldKernel.Algebra.Basic

/-!
# Every four-dimensional central division algebra is a quaternion algebra
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open Module Submodule

variable {k B : Type} [Field k] [DivisionRing B] [_root_.Algebra k B]

/-- `u + v x`. -/
def lin (u v : k) (x : B) : B := algebraMap k B u + v • x

/-- The commutator with `x`. -/
def commWith (x : B) : B →ₗ[k] B := LinearMap.mulLeft k x - LinearMap.mulRight k x

theorem commWith_apply (x y : B) : commWith (k := k) x y = x * y - y * x := rfl

variable [_root_.Algebra.IsCentral k B]

theorem exists_scalar {x : B} (h : ∀ y : B, y * x = x * y) : ∃ c : k, algebraMap k B c = x :=
  _root_.Algebra.mem_bot.1 (_root_.Algebra.IsCentral.out (K := k)
    (Subalgebra.mem_center_iff.2 h))

theorem exists_noncomm {x : B} (hx : ∀ c : k, algebraMap k B c ≠ x) : ∃ y : B, x * y ≠ y * x := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := exists_scalar (k := k) fun y => (h y).symm
  exact hx c hc

variable [FiniteDimensional k B]

/-- The centralizer of a nonscalar element is spanned by `1` and that element. -/
theorem exists_lin_of_comm (h4 : finrank k B = 4) {x : B}
    (hx : ∀ c : k, algebraMap k B c ≠ x) {z : B} (hz : x * z = z * x) :
    ∃ u v : k, lin u v x = z := by
  obtain ⟨y, hy⟩ := exists_noncomm hx
  set f : B →ₗ[k] B := commWith x
  have hf : ∀ w, f w = x * w - w * x := fun _ => rfl
  have hc : f y ≠ 0 := sub_ne_zero.2 hy
  have hsum := f.finrank_range_add_finrank_ker
  have hR : 1 < finrank k (LinearMap.range f) := by
    rw [← finrank_span_singleton (K := k) hc]
    refine finrank_lt_finrank_of_lt (lt_of_le_of_ne ((span_singleton_le_iff_mem _ _).2 ⟨y, rfl⟩)
      fun e => ?_)
    have : x * f y ∈ k ∙ f y := by
      rw [e]; refine ⟨x * y, ?_⟩
      simp only [hf, mul_sub, mul_assoc]
    obtain ⟨r, hr⟩ := mem_span_singleton.1 this
    exact hx r (mul_right_cancel₀ hc (by rw [← hr, _root_.Algebra.smul_def]))
  have h1 : k ∙ (1 : B) < span k {1, x} := by
    refine lt_of_le_of_ne ((span_singleton_le_iff_mem _ _).2 (subset_span (by simp))) fun e => ?_
    obtain ⟨r, hr⟩ := mem_span_singleton.1 (e ▸ subset_span (by simp) : x ∈ k ∙ (1 : B))
    exact hx r (by rw [← hr, _root_.Algebra.algebraMap_eq_smul_one])
  have h2 := finrank_lt_finrank_of_lt h1
  rw [finrank_span_singleton one_ne_zero] at h2
  have hle : span k {(1 : B), x} ≤ LinearMap.ker f := span_le.2 (by
    rintro w (rfl | rfl) <;> simp [hf])
  have e := eq_of_le_of_finrank_le hle (by omega)
  have : z ∈ span k {(1 : B), x} := by rw [e, LinearMap.mem_ker, hf, hz, sub_self]
  obtain ⟨u, v, h⟩ := mem_span_pair.1 this
  exact ⟨u, v, by rw [lin, _root_.Algebra.algebraMap_eq_smul_one, h]⟩

omit [_root_.Algebra.IsCentral k B] [FiniteDimensional k B] in
theorem lin_eq_zero {x : B} (hx : ∀ c : k, algebraMap k B c ≠ x) {u v : k}
    (h : lin u v x = 0) : u = 0 ∧ v = 0 := by
  rw [lin] at h
  by_cases hv : v = 0
  · subst hv
    rw [zero_smul, add_zero] at h
    exact ⟨(map_eq_zero _).1 h, rfl⟩
  · refine absurd ?_ (hx (-u / v))
    rw [div_eq_inv_mul, map_mul, map_neg, neg_eq_of_add_eq_zero_right h, ← _root_.Algebra.smul_def,
      inv_smul_smul₀ hv]

variable [NeZero (2 : k)]

/-- A nonscalar element whose square is scalar. -/
theorem exists_pure (h4 : finrank k B = 4) :
    ∃ (i : B) (a : k), (∀ c : k, algebraMap k B c ≠ i) ∧ i * i = algebraMap k B a := by
  obtain ⟨x, hx⟩ : ∃ x : B, ∀ c : k, algebraMap k B c ≠ x := by
    by_contra h
    push Not at h
    have : finrank k B = 1 := (finrank_eq_one_iff_of_ne_zero' (1 : B) one_ne_zero).2 fun w =>
      let ⟨c, hc⟩ := h w; ⟨c, by rw [← hc, _root_.Algebra.algebraMap_eq_smul_one]⟩
    omega
  obtain ⟨u, t, hut⟩ := exists_lin_of_comm h4 hx (mul_assoc x x x).symm
  obtain ⟨h, rfl⟩ : ∃ h : k, t = 2 * h := ⟨t / 2, by have : (2 : k) ≠ 0 := two_ne'; field_simp⟩
  refine ⟨x - h • (1 : B), u + h ^ 2, fun c hc => hx (c + h) ?_, ?_⟩
  · rw [map_add, hc, _root_.Algebra.algebraMap_eq_smul_one, sub_add_cancel]
  · rw [lin, _root_.Algebra.algebraMap_eq_smul_one] at hut
    simp only [_root_.Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, ← hut]
    module

/-- Every four-dimensional central division algebra over a field of characteristic not two is
a quaternion algebra. -/
theorem exists_presentation (h4 : finrank k B = 4) :
    ∃ a b : k, Aniso a b ∧ Nonempty (B ≃ₐ[k] Quat a b) := by
  obtain ⟨i, a, hi, ha⟩ := exists_pure (B := B) h4
  have hi0 : i ≠ 0 := fun e => hi 0 (by rw [map_zero, e])
  obtain ⟨y, hy⟩ := exists_noncomm hi
  set j := i * y - y * i with hjdef
  have hj0 : j ≠ 0 := sub_ne_zero.2 hy
  have hanti : j * i = -(i * j) := by
    rw [hjdef, ← sub_eq_zero, sub_neg_eq_add]
    have : (i * y - y * i) * i + i * (i * y - y * i) = i * i * y - y * (i * i) := by noncomm_ring
    rw [this, ha, _root_.Algebra.commutes, sub_self]
  have hanti' : ∀ u v : k, j * lin u v i = lin u (-v) i * j := fun u v => by
    simp only [lin, mul_add, add_mul, _root_.Algebra.commutes, mul_smul_comm, smul_mul_assoc,
      hanti, smul_neg, neg_smul, neg_mul]
  obtain ⟨b, w, hw⟩ := exists_lin_of_comm h4 hi (z := j * j) (by
    rw [← mul_assoc, ← neg_neg (i * j), ← hanti, neg_mul, mul_assoc, ← neg_neg (i * j), ← hanti,
      mul_neg, neg_neg, mul_assoc])
  have hsplit : ∀ u v : k, lin u (-v) i = lin u v i → v = 0 := fun u v h => by
    have : lin 0 (v + v) i = 0 := by
      rw [← sub_eq_zero.2 h.symm]; simp only [lin, map_zero, zero_add, add_smul, neg_smul]; abel
    exact eq_zero_of_add_self (lin_eq_zero hi this).2
  have hw0 : w = 0 := hsplit b w (mul_right_cancel₀ hj0 (by
    rw [← hanti', hw, mul_assoc]))
  subst hw0
  have hb : j * j = algebraMap k B b := by rw [← hw, lin, zero_smul, add_zero]
  let q : QuaternionAlgebra.Basis B a 0 b :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [ha, zero_smul, add_zero, _root_.Algebra.algebraMap_eq_smul_one]
      j_mul_j := by rw [hb, _root_.Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [hanti, zero_smul, zero_sub] }
  have hlift : ∀ z : Quat a b, q.liftHom z = lin z.re z.imI i + lin z.imJ z.imK i * j := fun z => by
    change q.lift z = _
    simp only [QuaternionAlgebra.Basis.lift, lin, q, add_mul, smul_mul_assoc,
      ← _root_.Algebra.smul_def, add_assoc]
  have hcomm : ∀ u v : k, i * lin u v i = lin u v i * i := fun u v => by
    simp only [lin, mul_add, add_mul, _root_.Algebra.commutes, mul_smul_comm, smul_mul_assoc]
  have hker : ∀ z : Quat a b, q.liftHom z = 0 → z = 0 := fun z hz => by
    rw [hlift] at hz
    have h2 : i * (lin z.re z.imI i + lin z.imJ z.imK i * j) -
        (lin z.re z.imI i + lin z.imJ z.imK i * j) * i =
        i * (lin z.imJ z.imK i * j) + i * (lin z.imJ z.imK i * j) := by
      rw [mul_add, add_mul, hcomm, mul_assoc (lin z.imJ z.imK i), hanti, mul_neg, ← mul_assoc (lin z.imJ z.imK i),
        ← hcomm z.imJ z.imK, mul_assoc i]
      abel
    rw [hz, mul_zero, zero_mul, sub_zero, eq_comm, ← two_smul k, smul_eq_zero] at h2
    have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 (h2.resolve_left two_ne_zero)).resolve_left
      hi0)).resolve_right hj0
    rw [h3, zero_mul, add_zero] at hz
    obtain ⟨e1, e2⟩ := lin_eq_zero hi hz
    obtain ⟨e3, e4⟩ := lin_eq_zero hi h3
    ext <;> assumption
  have hinj : Function.Injective q.liftHom := (injective_iff_map_eq_zero _).2 hker
  refine ⟨a, b, fun z hz => ?_, ⟨(AlgEquiv.ofBijective q.liftHom ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q.liftHom.toLinearMap)
      (by rw [h4, QuaternionAlgebra.finrank_eq_four])).1 hinj⟩).symm⟩⟩
  have : q.liftHom z * q.liftHom (star z) = 0 := by rw [← map_mul, mul_star_self, hz, sc_zero, map_zero]
  rcases mul_eq_zero.1 this with h | h
  · exact hker z h
  · simpa using hker _ h

end KernelCore.Algebra

end
