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

public import Fried.Contracts
public import Fried.Core.Conjugates

/-! Shin–Strenner's obstruction (arXiv:1410.6974, §2) for general intersection matrices. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Core

open Polynomial Finset Matrix

/-! ### Penner matrices -/

section Penner

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The matrix `I + D_v Ω` of one twist about `v`. -/
def twist (Ω : Matrix V V ℕ) (v : V) : Matrix V V ℕ :=
  (1 : Matrix V V ℕ) + Matrix.of fun u t => if u = v then Ω v t else 0

theorem penner_nil (Ω : Matrix V V ℕ) : penner Ω [] = 1 := rfl

theorem penner_cons (Ω : Matrix V V ℕ) (v : V) (w : List V) :
    penner Ω (v :: w) = penner Ω w * twist Ω v := by
  simp [penner, twist]

theorem penner_append (Ω : Matrix V V ℕ) (w w' : List V) :
    penner Ω (w ++ w') = penner Ω w' * penner Ω w := by
  simp [penner]

/-- The cast of a natural matrix to a ring. -/
def castM (R : Type) [Semiring R] (M : Matrix V V ℕ) : Matrix V V R := M.map (Nat.cast : ℕ → R)

theorem castM_mul {R : Type} [Semiring R] (M N : Matrix V V ℕ) :
    castM R (M * N) = castM R M * castM R N :=
  Matrix.map_mul (f := Nat.castRingHom R)

theorem castM_one {R : Type} [Semiring R] : castM R (1 : Matrix V V ℕ) = 1 :=
  Matrix.map_one _ Nat.cast_zero Nat.cast_one

theorem twist_mulVec {R : Type} [Semiring R] (Ω : Matrix V V ℕ) (v : V) (y : V → R) :
    (castM R (twist Ω v)).mulVec y = y + Pi.single v ((castM R Ω).mulVec y v) := by
  funext u
  simp only [castM, twist, mulVec, dotProduct, map_apply, Matrix.add_apply, of_apply,
    Nat.cast_add, add_mul, sum_add_distrib, Pi.add_apply, Matrix.one_apply, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases hu : u = v
  · subst hu; simp
  · simp [hu]

theorem penner_cons_mulVec {R : Type} [Semiring R] (Ω : Matrix V V ℕ) (v : V) (w : List V)
    (y : V → R) :
    (castM R (penner Ω (v :: w))).mulVec y =
      (castM R (penner Ω w)).mulVec ((castM R (twist Ω v)).mulVec y) := by
  rw [penner_cons, castM_mul, mulVec_mulVec]

/-! ### The height function -/

/-- The Hermitian extension of Shin–Strenner's height function (doubled). -/
noncomputable def height (Ω : Matrix V V ℕ) (y : V → ℂ) : ℝ :=
  (∑ u, starRingEnd ℂ (y u) * (castM ℂ Ω).mulVec y u).re

theorem height_smul (Ω : Matrix V V ℕ) (z : ℂ) (y : V → ℂ) :
    height Ω (z • y) = ‖z‖ ^ 2 * height Ω y := by
  unfold height
  rw [mulVec_smul]
  have : ∀ u, starRingEnd ℂ ((z • y) u) * (z • (castM ℂ Ω).mulVec y) u =
      ((‖z‖ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (y u) * (castM ℂ Ω).mulVec y u) := fun u => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring
  simp only [this, ← mul_sum, Complex.re_ofReal_mul]

/-- Shin–Strenner, Proposition 2.1. -/
theorem height_twist {Ω : Matrix V V ℕ} (hs : ∀ u t, Ω u t = Ω t u) (hd : ∀ u, Ω u u = 0)
    (v : V) (y : V → ℂ) :
    height Ω ((castM ℂ (twist Ω v)).mulVec y) =
      height Ω y + 2 * ‖(castM ℂ Ω).mulVec y v‖ ^ 2 := by
  rw [twist_mulVec]
  set s := (castM ℂ Ω).mulVec y v with hsdef
  have hcol : ∑ u, starRingEnd ℂ (y u) * castM ℂ Ω u v = starRingEnd ℂ s := by
    rw [hsdef]
    simp only [mulVec, dotProduct, map_sum, map_mul, castM, map_apply, map_natCast]
    exact sum_congr rfl fun u _ => by rw [hs u v, mul_comm]
  have hss : starRingEnd ℂ s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  have hrow : ∀ u, (castM ℂ Ω).mulVec (y + Pi.single v s) u =
      (castM ℂ Ω).mulVec y u + castM ℂ Ω u v * s := fun u => by
    rw [mulVec_add, Pi.add_apply, mulVec_single]; simp [mul_comm]
  have key : ∑ u, starRingEnd ℂ ((y + Pi.single v s : V → ℂ) u) *
      (castM ℂ Ω).mulVec (y + Pi.single v s) u =
      (∑ u, starRingEnd ℂ (y u) * (castM ℂ Ω).mulVec y u) +
        (∑ u, starRingEnd ℂ (y u) * castM ℂ Ω u v) * s +
        starRingEnd ℂ s * (s + castM ℂ Ω v v * s) := by
    have e : ∀ u, starRingEnd ℂ ((y + Pi.single v s : V → ℂ) u) *
        (castM ℂ Ω).mulVec (y + Pi.single v s) u =
        starRingEnd ℂ (y u) * (castM ℂ Ω).mulVec y u + starRingEnd ℂ (y u) * castM ℂ Ω u v * s +
          (if u = v then starRingEnd ℂ s * (s + castM ℂ Ω v v * s) else 0) := fun u => by
      rw [hrow]
      by_cases hu : u = v
      · subst hu; simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte, map_add, ← hsdef]; ring_nf
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hu, hu, ↓reduceIte]; ring_nf
    simp only [e, sum_add_distrib, sum_mul, sum_ite_eq', mem_univ, ite_true]
  have h0 : castM ℂ Ω v v = 0 := by simp [castM, hd]
  unfold height
  rw [key, hcol, h0, zero_mul, add_zero, hss]
  simp only [Complex.add_re, Complex.ofReal_re]; ring

/-- Shin–Strenner, Corollary 2.2. -/
theorem height_penner {Ω : Matrix V V ℕ} (hs : ∀ u t, Ω u t = Ω t u) (hd : ∀ u, Ω u u = 0)
    (w : List V) (y : V → ℂ) :
    height Ω y ≤ height Ω ((castM ℂ (penner Ω w)).mulVec y) ∧
      (height Ω ((castM ℂ (penner Ω w)).mulVec y) ≤ height Ω y →
        (castM ℂ (penner Ω w)).mulVec y = y) := by
  induction w generalizing y with
  | nil => simp [penner_nil, castM_one]
  | cons v w ih =>
    rw [penner_cons_mulVec]
    obtain ⟨h1, h2⟩ := ih ((castM ℂ (twist Ω v)).mulVec y)
    have h3 := height_twist hs hd v y
    have h4 : 0 ≤ ‖(castM ℂ Ω).mulVec y v‖ ^ 2 := by positivity
    refine ⟨by linarith, fun h => ?_⟩
    have h5 : ‖(castM ℂ Ω).mulVec y v‖ ^ 2 = 0 := by linarith
    have h6 : (castM ℂ (twist Ω v)).mulVec y = y := by
      rw [twist_mulVec, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)]; simp
    rw [h2 (by linarith), h6]

/-- Shin–Strenner, Proposition 2.3: the only unimodular eigenvalue of a Penner matrix is `1`. -/
theorem penner_eigen_eq_one {Ω : Matrix V V ℕ} (hs : ∀ u t, Ω u t = Ω t u) (hd : ∀ u, Ω u u = 0)
    (w : List V) {z : ℂ} (hz : ‖z‖ = 1) {y : V → ℂ} (hy : y ≠ 0)
    (hM : (castM ℂ (penner Ω w)).mulVec y = z • y) : z = 1 := by
  have := (height_penner hs hd w y).2 (by rw [hM, height_smul, hz]; simp)
  rw [hM] at this
  obtain ⟨u, hu⟩ := Function.ne_iff.1 hy
  have := congrFun this u
  simpa [show y u ≠ 0 from hu] using this

/-! ### Eigenvalues and the characteristic polynomial -/

theorem exists_eigen_iff {K : Type} [Field K] (M : Matrix V V K) (z : K) :
    (∃ y : V → K, y ≠ 0 ∧ M.mulVec y = z • y) ↔ M.charpoly.eval z = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm]
  have : (scalar V z).mulVec y = z • y := by
    funext i; simp [mulVec_diagonal]
  rw [this]

/-- The characteristic polynomial of a natural matrix. -/
noncomputable def charpolyZ (M : Matrix V V ℕ) : ℤ[X] := (castM ℤ M).charpoly

theorem exists_eigen_castM_iff {K : Type} [Field K] (M : Matrix V V ℕ) (z : K) :
    (∃ y : V → K, y ≠ 0 ∧ (castM K M).mulVec y = z • y) ↔ aeval z (charpolyZ M) = 0 := by
  have : castM K M = (castM ℤ M).map (algebraMap ℤ K) := by
    ext i j; simp [castM]
  rw [exists_eigen_iff, this, charpoly_map, charpolyZ, eval_map_algebraMap]

theorem isIntegral_of_eigen (M : Matrix V V ℕ) {ρ : ℝ} {y : V → ℝ} (hy : y ≠ 0)
    (hM : (castM ℝ M).mulVec y = ρ • y) : IsIntegral ℤ ρ :=
  ⟨charpolyZ M, charpoly_monic _, (exists_eigen_castM_iff M ρ).1 ⟨y, hy, hM⟩⟩

/-- Conjugates of an eigenvalue of an integral matrix are eigenvalues. -/
theorem exists_eigen_of_isConj (M : Matrix V V ℕ) {ρ : ℝ} {y : V → ℝ} (hy : y ≠ 0)
    (hM : (castM ℝ M).mulVec y = ρ • y) {z : ℂ} (hz : IsConj ρ z) :
    ∃ y' : V → ℂ, y' ≠ 0 ∧ (castM ℂ M).mulVec y' = z • y' :=
  (exists_eigen_castM_iff M z).2
    (isConj_aeval_eq_zero_int hz ((exists_eigen_castM_iff M ρ).1 ⟨y, hy, hM⟩))

/-- Shin–Strenner, Corollary 2.5, for any symmetric intersection matrix with zero diagonal. -/
theorem offCircle_of_penner {Ω : Matrix V V ℕ} (hs : ∀ u t, Ω u t = Ω t u) (hd : ∀ u, Ω u u = 0)
    (w : List V) {ρ : ℝ} (hρ : 1 < ρ) {y : V → ℝ} (hy : y ≠ 0)
    (hM : (castM ℝ (penner Ω w)).mulVec y = ρ • y) : OffCircle ρ := by
  intro z hz h1
  obtain ⟨y', hy', h'⟩ := exists_eigen_of_isConj _ hy hM hz
  obtain rfl := penner_eigen_eq_one hs hd w h1 hy' h'
  have hint : IsIntegral ℚ ρ := (isIntegral_of_eigen _ hy hM).tower_top
  have e := (isConj_iff_minpoly_eq hint).1 hz
  have : aeval ρ (minpoly ℚ ρ) = 0 := minpoly.aeval ℚ ρ
  rw [e, minpoly.one] at this
  simp [sub_eq_zero] at this
  linarith

end Penner

theorem bipartiteAdj_symm {A B : Type} (Ω : Matrix A B ℕ) (u t : A ⊕ B) :
    bipartiteAdj Ω u t = bipartiteAdj Ω t u := by
  rcases u with u | u <;> rcases t with t | t <;> rfl

theorem bipartiteAdj_diag {A B : Type} (Ω : Matrix A B ℕ) (u : A ⊕ B) :
    bipartiteAdj Ω u u = 0 := by
  rcases u with u | u <;> rfl

/-- No eigenvalue `> 1` of a Penner matrix has a conjugate on the unit circle. -/
theorem offCircle_of_penner_bipartite {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) {ρ : ℝ} (hρ : 1 < ρ)
    (h : IsSpectralRadius ((penner (bipartiteAdj Ω) w).map (fun k : ℕ => (k : ℝ))) ρ) :
    OffCircle ρ := by
  obtain ⟨y, hy, hM⟩ := h.1
  exact offCircle_of_penner (bipartiteAdj_symm Ω) (bipartiteAdj_diag Ω) w hρ hy hM

theorem converse : Fried.Contract.Converse := by
  intro a b Ω w ρ _ _ _ _ h lam k hl hk e
  subst e
  exact (offCircle_pow_iff (IsBiPerron.isIntegral_rat hl) hk).1
    (offCircle_of_penner_bipartite Ω w (one_lt_pow₀ hl.1 (by omega)) h)

end Fried.Core
