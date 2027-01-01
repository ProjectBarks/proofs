/-
Original code: https://github.com/constantterm/gln, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Adapted from GaussianModel/SteinbergRankThree/ArithmeticGroup/SimpleAlgebra.lean of
-- github.com/constantterm/gln (Apache-2.0). Changes: rewritten for the completion of an arbitrary
-- cubic division algebra over `ℚ`, with new names and a reduced set of lemmas.
-- This file was also given a `module` header and its declarations were made public.

public import CubicKernel.Base
public import CubicKernel.Algebra.Orders

@[expose] public section

/-! # Wang's theorem: elements of norm one in a cubic division algebra are commutators

Adapted from `GaussianModel/SteinbergRankThree/ArithmeticGroup/SimpleAlgebra.lean` of
https://github.com/constantterm/gln, licensed under Apache 2.0. -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## The trace as a sum of two-sided multiplications -/

theorem sum_dual (z : Z.D) : ∑ i, trd (z * ob Z i) • dual Z i = z :=
  sub_eq_zero.1 <| eq_zero_of_trd fun y ↦ by
    rw [sub_mul, map_sub, sub_eq_zero]
    conv_rhs => rw [← (ob Z).sum_repr y, Finset.mul_sum]
    simp [Finset.sum_mul, trd_dual, mul_comm]

/-- `∑ dual i * x * ob i` is a fixed multiple of the trace. -/
def trSum (x : Z.D) : Z.D := ∑ i, dual Z i * x * ob Z i

theorem trSum_comm (x y : Z.D) : trSum (x * y) = trSum (y * x) := by
  simp only [trSum, ← mul_assoc]
  conv_lhs => enter [2, i]; rw [mul_assoc, ← (ob Z).sum_repr (y * ob Z i), Finset.mul_sum]
  conv_rhs => enter [2, j]; rw [← sum_dual (dual Z j * y), Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; simp [trd_dual, mul_assoc]

theorem exists_trSum : ∃ a : Fin 9 → Z.D, ∀ x : Z.D, trd x • (1 : Z.D) = ∑ i, a i * x * ob Z i := by
  let T : Z.D →ₗ[ℚ] Z.D := ∑ i, LinearMap.mulLeftRight ℚ (dual Z i, ob Z i)
  have t (x) : T x = trSum x := by simp [T, trSum]
  have u := trd_unique T fun x y ↦ by rw [t, t, trSum_comm]
  have z : T 1 ≠ 0 := fun e ↦ by
    have := congrArg trd e
    simp [t, trSum, trd_dual] at this
  refine ⟨fun i ↦ (3 : ℚ) • ((T 1)⁻¹ * dual Z i), fun x ↦ ?_⟩
  have := congrArg ((T 1)⁻¹ * ·) (u x)
  simp only [mul_smul_comm, inv_mul_cancel₀ z] at this
  rw [← this, t x]
  simp [trSum, Finset.mul_sum, Finset.smul_sum, mul_assoc]

theorem exists_trSumB : ∃ a : Fin 9 → Z.D, ∀ x : Z.Dv v,
    trdB x • (1 : Z.Dv v) = ∑ i, Z.loc v (a i) * x * Z.loc v (ob Z i) := by
  obtain ⟨a, ha⟩ := exists_trSum (Z := Z)
  refine ⟨a, fun x ↦ ?_⟩
  rw [← sum_co x]
  simp only [map_sum, Finset.sum_smul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := congrArg (Z.loc v) (ha (ob Z j))
  rw [loc_smul, map_one, map_sum] at this
  simp only [map_mul] at this
  rw [map_smul, trdB_loc, smul_eq_mul, mul_smul, this, Finset.smul_sum]
  simp

theorem exists_eq_trdB (f : Z.Dv v →ₗ[Kv v] Kv v) : ∃ c, ∀ x, f x = trdB (c * x) := by
  refine ⟨∑ i, f (Z.loc v (ob Z i)) • Z.loc v (dual Z i), fun x ↦ ?_⟩
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, trdB_dual, smul_eq_mul]
  conv_lhs => rw [← sum_co x, map_sum]
  simp [mul_comm]

/-- Central elements of `D_v` are scalars. -/
theorem exists_scalar_of_comm {x : Z.Dv v} (h : ∀ d : Z.D, Z.loc v d * x = x * Z.loc v d) :
    ∃ r : Kv v, x = r • 1 := by
  obtain ⟨a, ha⟩ := exists_trSumB (Z := Z) (v := v)
  have h1 := ha 1
  simp only [mul_one, trdB_one] at h1
  refine ⟨trdB x / 3, ?_⟩
  have h2 : trdB x • (1 : Z.Dv v) = (3 : Kv v) • x := by
    rw [ha]
    simp only [mul_assoc, ← h]
    simp only [← mul_assoc, ← Finset.sum_mul, ← h1, smul_mul_assoc, one_mul]
  rw [div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ three_ne_zero]

theorem trdB_sq (x : Z.Dv v) : trdB (x ^ 2) = trdB x ^ 2 - 2 * midB x := by
  rw [midB]; linear_combination (trdB x ^ 2 - trdB (x ^ 2)) * inv_mul_ofNat (R := Kv v) 2

theorem trdB_adjB (x : Z.Dv v) : trdB (adjB x) = midB x := by
  simp only [adjB, map_add, map_sub, map_smul, trdB_sq, trdB_one, smul_eq_mul]; ring

theorem eq_zero_of_trdB' {x : Z.Dv v} (h : ∀ d : Z.D, trdB (x * Z.loc v d) = 0) : x = 0 :=
  eq_zero_of_trdB h

/-! ## The division case -/

section Div

variable (hv : Z.Ram v)
include hv

theorem nrdB_ne_zero {x : Z.Dv v} (hx : x ≠ 0) : nrdB x ≠ 0 := ((ram_div' hv hx).map nrdB).ne_zero

theorem ne_zero_mul {x y : Z.Dv v} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := fun e ↦
  mul_ne_zero (nrdB_ne_zero hv hx) (nrdB_ne_zero hv hy) (by rw [← map_mul, e, nrdB_zero])

theorem eq_zero_of_lin {x : Z.Dv v} (h : ∀ r : Kv v, x ≠ r • 1) {b c : Kv v}
    (e : b • x + c • (1 : Z.Dv v) = 0) : b = 0 ∧ c = 0 := by
  obtain rfl | z := eq_or_ne b 0
  · refine ⟨rfl, ?_⟩
    have := congrArg trdB e
    simpa using this
  · refine (h (-c / b) ?_).elim
    have : b • (x - (-c / b) • (1 : Z.Dv v)) = 0 := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ z, neg_smul, sub_neg_eq_add, e]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left z)

/-- A nonscalar element of a division algebra satisfies no quadratic equation. -/
theorem eq_zero_of_quad {x : Z.Dv v} (h : ∀ r : Kv v, x ≠ r • 1) {a b c : Kv v}
    (e : a • x ^ 2 + b • x + c • (1 : Z.Dv v) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain rfl | z := eq_or_ne a 0
  · exact ⟨rfl, eq_zero_of_lin hv h (by simpa using e)⟩
  exfalso
  have e' : a • x ^ 3 + b • x ^ 2 + c • x = 0 := by
    simpa [add_mul, ← pow_succ, ← sq x] using congrArg (· * x) e
  rw [cube_eq_B, Algebra.algebraMap_eq_smul_one] at e'
  set t := trdB x
  set s := midB x
  set n := nrdB x
  obtain ⟨p, q⟩ := eq_zero_of_lin hv h (b := a * c - a ^ 2 * s - (a * t + b) * b)
    (c := a ^ 2 * n - (a * t + b) * c)
    (by linear_combination (norm := module) a • e' - (a * t + b) • e)
  obtain ⟨y, hy, hy'⟩ := exists_nonunit (x := x) (r := t + b / a)
    (by rw [Algebra.algebraMap_eq_smul_one]; exact h _) (by
      change (t + b / a) ^ 3 - t * (t + b / a) ^ 2 + s * (t + b / a) - n = 0
      field_simp
      linear_combination -(a * t + b) * p - a * q)
  exact hy' (ram_div' hv hy)

/-- Two elements with the same characteristic polynomial, the first nonscalar, are
conjugate. -/
theorem exists_conjB {x y : Z.Dv v} (h : ∀ r : Kv v, x ≠ r • 1) (t : trdB x = trdB y)
    (s : midB x = midB y) (n : nrdB x = nrdB y) :
    ∃ u : (Z.Dv v)ˣ, (u : Z.Dv v) * x = y * u := by
  have cx := cube_eq_B x
  have cy := cube_eq_B y
  rw [← t, ← s, ← n] at cy
  rw [Algebra.algebraMap_eq_smul_one] at cx cy
  let S (u : Z.Dv v) := adjB y * u + (y - trdB x • 1) * (u * x) + u * x ^ 2
  obtain ⟨u, z⟩ : ∃ u, S u ≠ 0 := by
    by_contra! z
    obtain ⟨a, e⟩ := exists_trSumB (Z := Z) (v := v)
    refine three_ne_zero (eq_zero_of_quad hv (a := 3) (b := -2 * trdB x) (c := midB x) h
      (eq_zero_of_trdB' fun d ↦ ?_)).1
    have : adjB y * (trdB (Z.loc v d) • 1) + (y - trdB x • 1) * (trdB (x * Z.loc v d) • 1) +
        trdB (x ^ 2 * Z.loc v d) • 1 = ∑ i, S (Z.loc v (a i)) * Z.loc v d * Z.loc v (ob Z i) := by
      rw [e (Z.loc v d), e (x * _), e (x ^ 2 * _)]
      simp only [S, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have := congrArg trdB this
    simp [z, trdB_adjB, ← t, ← s, add_mul] at this ⊢
    linear_combination this
  refine ⟨(ram_div' hv z).unit, ?_⟩
  have a := congrArg (u * ·) cx
  have b := congrArg (· * u) cy
  simp only [IsUnit.unit_spec, S, adjB, ← t, ← s, pow_three, sq, sub_mul, mul_sub, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc] at a b ⊢
  linear_combination (norm := module) a - b

omit hv in
theorem midB_eq_zero_of_inv (u : (Z.Dv v)ˣ) (e : trdB (u⁻¹).1 = 0) : midB u.1 = 0 := by
  rw [← trdB_adjB, (Units.eq_mul_inv_iff_mul_eq u).2 (adjB_mul u.1), ← Algebra.smul_def,
    map_smul, e, smul_zero]

/-- Wang's lemma: some `c` has `c` and `c x` both pure. -/
theorem exists_pureB (x : (Z.Dv v)ˣ) (h : ∀ r : Kv v, x.1 ≠ r • 1) :
    ∃ c : (Z.Dv v)ˣ, trdB c.1 = 0 ∧ midB c.1 = 0 ∧ trdB (c * x).1 = 0 ∧ midB (c * x).1 = 0 := by
  obtain ⟨d, n⟩ := not_forall.1 (mt exists_scalar_of_comm (not_exists.2 h))
  obtain ⟨c, e⟩ := ram_div' hv (sub_ne_zero.2 n)
  let F := Fintype.linearCombination (Kv v) ![x.1 ^ 2, x.1, 1]
  obtain ⟨a, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (trdB ∘ₗ LinearMap.mulLeft (Kv v) (c⁻¹).1 ∘ₗ F).prod
      (trdB ∘ₗ LinearMap.mulLeft (Kv v) ((x⁻¹).1 * (c⁻¹).1) ∘ₗ F)) (by simp))
  have w : F a = a 0 • x.1 ^ 2 + a 1 • x.1 + a 2 • 1 := by
    simp [F, Fintype.linearCombination_apply, Fin.sum_univ_three]
  obtain ⟨f, hf⟩ := ram_div' hv (x := F a) fun k ↦ z (by
    have := eq_zero_of_quad hv h (w ▸ k); ext i; fin_cases i <;> simp [this])
  have k : Commute x.1 (f⁻¹).1 := .units_inv_right (by
    simp [Commute, SemiconjBy, hf, w, mul_add, add_mul, sq, mul_assoc])
  have T {g : Z.Dv v} (k : Commute x.1 g) : trdB (g * c.1) = 0 := by
    rw [e, mul_sub, map_sub, ← mul_assoc, trdB_comm, ← mul_assoc, k.eq, mul_assoc, sub_self]
  obtain ⟨m₁, m₂⟩ := Prod.ext_iff.1 m
  refine ⟨f⁻¹ * c, T k, midB_eq_zero_of_inv _ (by simpa [hf] using m₁), ?_,
    midB_eq_zero_of_inv _ (by simpa [hf, mul_assoc] using m₂)⟩
  rw [Units.val_mul, Units.val_mul, trdB_comm, ← mul_assoc]; exact T (.mul_right rfl k)

end Div

theorem nonscalar_of_trdB {c : (Z.Dv v)ˣ} (h : trdB c.1 = 0) (r : Kv v) : c.1 ≠ r • 1 := by
  rintro e
  rw [e] at h
  have : r = 0 := by simpa using h
  have h1 := congrArg nrdB e
  rw [this, zero_smul, nrdB_zero] at h1
  exact (c.isUnit.map nrdB).ne_zero h1

theorem exists_nonscalar : ∃ y : Z.Dv v, ∀ r : Kv v, y ≠ r • 1 := by
  by_contra! s
  have := LinearMap.finrank_le_finrank_of_surjective (f := Algebra.linearMap (Kv v) (Z.Dv v))
    fun y ↦ (s y).imp fun r hr ↦ by rw [hr, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  rw [Module.finrank_baseChange, Z.rank] at this
  simp at this

/-- **Wang's theorem.** In the division case every element of norm one is a commutator. -/
theorem exists_comm_of_ram (hv : Z.Ram v) (x : (Z.Dv v)ˣ) (h : nrdB x.1 = 1) :
    ∃ c u : (Z.Dv v)ˣ, x = c⁻¹ * u * c * u⁻¹ := by
  obtain ⟨c, t, s, t', s'⟩ : ∃ c : (Z.Dv v)ˣ, trdB c.1 = 0 ∧ midB c.1 = 0 ∧
      trdB (c * x).1 = 0 ∧ midB (c * x).1 = 0 := by
    by_cases n : ∀ r : Kv v, x.1 ≠ r • 1
    · exact exists_pureB hv x n
    push Not at n
    obtain ⟨r, e⟩ := n
    obtain ⟨y, hy⟩ := exists_nonscalar (Z := Z) (v := v)
    obtain ⟨y, rfl⟩ := ram_div' hv (x := y) (by simpa using hy 0)
    obtain ⟨c, t, s, -⟩ := exists_pureB hv y hy
    have k : (c * x).1 = r • c.1 := by rw [Units.val_mul, e, mul_smul_comm, mul_one]
    exact ⟨c, t, s, by simp [k, t], by rw [k, midB_smul, s, mul_zero]⟩
  obtain ⟨u, e⟩ := exists_conjB hv (y := (c * x).1) (nonscalar_of_trdB t) (t.trans t'.symm)
    (s.trans s'.symm) (by rw [Units.val_mul, map_mul, h, mul_one])
  have : u * c = c * x * u := Units.ext e
  exact ⟨c, u, by rw [mul_assoc c⁻¹, this]; group⟩

end

end CubicKernel.Arith
