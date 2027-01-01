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

public import QuaternionKernel.Ideals.Lattice

/-!
# Short elements of ideals
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The integer `d`-th root. -/
def iroot (d n : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ d ≤ n) n

lemma iroot_pow_le {d : ℕ} (hd : 0 < d) (n : ℕ) : iroot d n ^ d ≤ n :=
  Nat.findGreatest_spec (P := fun r => r ^ d ≤ n) (Nat.zero_le n) (by simp [hd.ne'])

lemma lt_iroot_succ_pow {d : ℕ} (hd : 0 < d) (n : ℕ) : n < (iroot d n + 1) ^ d := by
  by_contra h
  rw [not_lt] at h
  exact Nat.findGreatest_is_greatest (P := fun r => r ^ d ≤ n) (Nat.lt_succ_self _)
    ((Nat.le_self_pow hd.ne' _).trans h) h

lemma iroot_mono {d : ℕ} (hd : 0 < d) {m n : ℕ} (h : m ≤ n) : iroot d m ≤ iroot d n :=
  Nat.le_findGreatest ((Nat.findGreatest_le m).trans h) ((iroot_pow_le hd m).trans h)

lemma one_le_iroot (d : ℕ) {n : ℕ} (h : 1 ≤ n) : 1 ≤ iroot d n :=
  Nat.le_findGreatest h (by simpa using h)

/-- All coordinates of `a` are at most `R` in absolute value. -/
def Small (R : ℕ) (a : 𝓞 K) : Prop := ∀ i, |(bas K).equivFun a i| ≤ R

lemma equivFun_vec (x : Fin (deg K) → ℤ) : (bas K).equivFun (vec x) = x :=
  (bas K).equivFun.apply_symm_apply x

/-- Pigeonhole: every nonzero ideal contains a short nonzero element. -/
lemma exists_small {n : Ideal (𝓞 K)} (hn : n ≠ 0) :
    ∃ a ∈ n, a ≠ 0 ∧ Small (iroot (deg K) (absNorm n)) a := by
  set R := iroot (deg K) (absNorm n)
  have : Finite (𝓞 K ⧸ n) := Ring.HasFiniteQuotients.finiteQuotient hn
  have := Fintype.ofFinite (𝓞 K ⧸ n)
  have hlt : #(univ : Finset (𝓞 K ⧸ n)) < #(cube K (R + 1)) := by
    rw [card_cube, card_univ, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← absNorm_apply]
    exact lt_iroot_succ_pow (deg_pos K) _
  obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun x => Ideal.Quotient.mk n (pt 0 x)) fun _ _ => mem_coe.2 (mem_univ _)
  refine ⟨pt 0 x - pt 0 y, Ideal.Quotient.eq.1 h,
    sub_ne_zero.2 fun e => hxy (pt_injective 0 e), fun i => ?_⟩
  have := mem_cube.1 hx i
  have := mem_cube.1 hy i
  simp only [pt, ← vec_sub, equivFun_vec, Pi.sub_apply, Pi.add_apply, abs_le]
  omega

lemma vec_eq_sum (x : Fin (deg K) → ℤ) : vec x = ∑ k, x k • bas K k := by
  rw [vec, Module.Basis.equivFun_symm_apply]

variable (K) in
/-- The norm of a short element is controlled. -/
lemma nm_small_le : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (a : 𝓞 K), Small R a →
    nm (span {a}) ≤ C * (R : ℝ) ^ deg K := by
  set c : Fin (deg K) → Fin (deg K) → Fin (deg K) → ℤ := fun k i j =>
    _root_.Algebra.leftMulMatrix (bas K) (bas K k) i j
  set M : ℝ := ∑ k, ∑ i, ∑ j, |(c k i j : ℝ)|
  have hM : 0 ≤ M := by positivity
  have hc : ∀ k i j, |(c k i j : ℝ)| ≤ M := fun k i j => by
    refine le_trans ?_ (single_le_sum (f := fun k => ∑ i, ∑ j, |(c k i j : ℝ)|)
      (fun _ _ => by positivity) (mem_univ k))
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, |(c k i j : ℝ)|)
      (fun _ _ => by positivity) (mem_univ i))
    exact single_le_sum (f := fun j => |(c k i j : ℝ)|) (fun _ _ => by positivity) (mem_univ j)
  refine ⟨(deg K).factorial * (deg K * M) ^ deg K + 1, by positivity, fun R a ha => ?_⟩
  set x := (bas K).equivFun a
  have hax : a = ∑ k, x k • bas K k := ((bas K).sum_equivFun a).symm
  have hent : ∀ i j, |((_root_.Algebra.leftMulMatrix (bas K) a i j : ℤ) : ℝ)| ≤ deg K * M * R := by
    intro i j
    have : _root_.Algebra.leftMulMatrix (bas K) a i j = ∑ k, x k * c k i j := by
      conv_lhs => rw [hax]
      rw [map_sum, Matrix.sum_apply]
      exact sum_congr rfl fun k _ => by rw [map_zsmul, Matrix.smul_apply, smul_eq_mul]
    rw [this]
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k, |(x k : ℝ) * c k i j| ≤ ∑ _k : Fin (deg K), (R : ℝ) * M :=
          sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast ha k) (hc k i j) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hdet := Matrix.det_le (A := (_root_.Algebra.leftMulMatrix (bas K) a).map (Int.cast : ℤ → ℝ))
    (abv := AbsoluteValue.abs) hent
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.cast_det, ← _root_.Algebra.norm_eq_matrix_det] at hdet
  have : nm (span {a}) = |((_root_.Algebra.norm ℤ a : ℤ) : ℝ)| := by
    rw [nm, absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  rw [this]
  refine le_trans hdet ?_
  rw [mul_pow]
  have : (0 : ℝ) ≤ (R : ℝ) ^ deg K := by positivity
  linarith

end

end QuaternionKernel.Ideals
