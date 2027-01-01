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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Hq.Cx
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Eigenframes and matching over `ℝ` (Lemma 2) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion LatticeDecay.Sh
open scoped Quaternion

noncomputable section
/-- The triple attached to `(r, w) ∈ ℝ × ℂ`. -/
def tri (r : ℝ) (w : ℂ) : T3 := ![w, r, starRingEnd ℂ w]

@[simp] theorem tri_zero (r : ℝ) (w : ℂ) : tri r w 0 = w := rfl
@[simp] theorem tri_one (r : ℝ) (w : ℂ) : tri r w 1 = r := rfl
@[simp] theorem tri_two (r : ℝ) (w : ℂ) : tri r w 2 = starRingEnd ℂ w := rfl
@[simp] theorem sg_tri (r : ℝ) (w : ℂ) : sg (tri r w) = tri r w := t3_ext (by simp) (by simp) (by simp)
theorem tri_mul (r r' : ℝ) (w w' : ℂ) : tri r w * tri r' w' = tri (r * r') (w * w') :=
  t3_ext rfl (by simp) (by simp)
theorem tri_add (r r' : ℝ) (w w' : ℂ) : tri r w + tri r' w' = tri (r + r') (w + w') :=
  t3_ext rfl (by simp) (by simp)
theorem tri_sub (r r' : ℝ) (w w' : ℂ) : tri r w - tri r' w' = tri (r - r') (w - w') :=
  t3_ext rfl (by simp) (by simp)
theorem tri_smul (c r : ℝ) (w : ℂ) : (c : ℂ) • tri r w = tri (c * r) (c * w) :=
  t3_ext rfl (by simp) (by simp)
theorem tri_one_one : tri 1 1 = 1 := t3_ext rfl (by simp) (by simp)
theorem tri_nil : tri 0 0 = 0 := t3_ext rfl (by simp) (by simp)
theorem tri_inj {r r' : ℝ} {w w' : ℂ} (h : tri r w = tri r' w') : r = r' ∧ w = w' :=
  ⟨Complex.ofReal_injective (congrFun h 1), congrFun h 0⟩

theorem exists_tri {c : T3} (h : sg c = c) : ∃ r w, c = tri r w := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (congrFun h 1)
  exact ⟨r, c 0, t3_ext rfl hr (congrFun h 2).symm⟩

theorem tri_injective {r : ℝ} {w : ℂ} (hw : w.im ≠ 0) : Function.Injective (tri r w) := by
  have h1 : w ≠ r := fun e ↦ hw (by rw [e]; rfl)
  have h2 : starRingEnd ℂ w ≠ r := fun e ↦ hw (by simpa using congrArg Complex.im e)
  have h3 : w ≠ starRingEnd ℂ w := fun e ↦ hw (Complex.conj_eq_iff_im.1 e.symm)
  intro i j e
  fin_cases i <;> fin_cases j
  exacts [rfl, absurd e h1, absurd e h3, absurd e.symm h1, rfl, absurd e.symm h2,
    absurd e.symm h3, absurd e h2, rfl]

/-! ### The standard frame -/

/-- The eigenframe of the standard embedding. -/
def std : Fr where
  X := !![1, 0, 1; 0, 1, 0; -Complex.I, 0, Complex.I]
  Y := !![1 / 2, 0, Complex.I / 2; 0, 1, 0; 1 / 2, 0, -Complex.I / 2]
  xy := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      apply Complex.ext <;> simp <;> norm_num
  yx := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      apply Complex.ext <;> simp <;> norm_num

/-- The rotation matrix of `w` with `r` in the middle. -/
def rot (r : ℝ) (w : ℂ) : MC := !![w.re, 0, -w.im; 0, r, 0; w.im, 0, w.re]

theorem std_ca (r : ℝ) (w : ℂ) : std.ca (diagonal (tri r w)) = rot r w := by
  have : std.X * diagonal (tri r w) = rot r w * std.X := Matrix.ext fun i j ↦ by
    rw [mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [std, rot, Matrix.mul_apply, Fin.sum_univ_three] <;>
      apply Complex.ext <;> simp
  rw [Fr.ca, ← mul_assoc, this, mul_assoc, std.xy, mul_one]

theorem std_cb (r : ℝ) (w : ℂ) : std.cb (diagonal (tri r w)) = rot r w := by
  have : sw * cj std.Y = std.Y := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [std, sw, Matrix.mul_apply, Fin.sum_univ_three,
      map_ofNat]
  rw [Fr.cb, this, ← std_ca]; rfl

theorem std_rep (r r' : ℝ) (w w' : ℂ) : std.rep (tri r w) (tri r' w') = mdl ⟨r, 0, r', 0⟩ w w' := by
  rw [Fr.rep, std_ca, std_cb]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [pr, pq, rot, mdl, blk]

theorem std_emb (r : ℝ) (w : ℂ) : std.rep (tri r w) 0 = emb r w := by
  rw [← tri_nil, std_rep]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (try ext) <;> simp [emb, mdl, blk]

theorem mt_line (l : ℝ) : mt (line.at' l) = emb (Real.exp (-2 * l)) (Real.exp l) := by
  rw [isDg_line l]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [emb, blk, rdiag, lv, Matrix.diagonal_apply, -Complex.ofReal_exp]

/-! ### Existence of eigenframes -/

/-- The scalar matrix. -/
def sc (c : ℂ) : MC := c • (1 : MC)

theorem sc_mul (c : ℂ) (A : MC) : sc c * A = c • A := by simp [sc]
theorem mul_sc (c : ℂ) (A : MC) : A * sc c = c • A := by simp [sc]
@[simp] theorem cj_sc (c : ℂ) : cj (sc c) = sc (starRingEnd ℂ c) :=
  Matrix.ext fun i j ↦ by by_cases e : i = j <;> simp [sc, Matrix.one_apply, e]

/-- The combination `a + b P + c P²`. -/
def quad {R A : Type} [CommRing R] [Ring A] [Algebra R A] (P : A) (a b c : R) : A :=
  a • (1 : A) + b • P + c • (P * P)

theorem sub_mul_sub (P : MC) (u v : ℂ) : (P - sc u) * (P - sc v) = quad P (u * v) (-(u + v)) 1 := by
  simp only [quad, mul_sub, sub_mul, sc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem exists_eig {P N : MC} {u : ℂ} (h1 : (P - sc u) * N = 0)
    (h0 : N ≠ 0) : ∃ x : T3, x ≠ 0 ∧ P *ᵥ x = u • x := by
  obtain ⟨i, j, hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! H; exact h0 (Matrix.ext H)
  refine ⟨fun k ↦ N k j, fun e ↦ hij (congrFun e i), ?_⟩
  rw [sub_mul, sc_mul, sub_eq_zero] at h1
  exact funext fun k ↦ congrFun (congrFun h1 k) j

theorem comm_sub (P : MC) (u v : ℂ) : (P - sc u) * (P - sc v) = (P - sc v) * (P - sc u) := by
  rw [sub_mul_sub, sub_mul_sub, mul_comm, add_comm]

theorem quad_real (P : MC) (a b c : ℝ) : quad P (a : ℂ) b c = quad P a b c := rfl

/-- A complex matrix annihilated exactly by the cubic with roots `r, w, w̄` and similar to its
conjugate is diagonalizable. -/
theorem exists_fr {P Q Q' : MC} {r : ℝ} {w : ℂ} (hw : w.im ≠ 0)
    (hP : (P - sc r) * ((P - sc w) * (P - sc (starRingEnd ℂ w))) = 0)
    (hind : ∀ a b c : ℝ, quad P a b c = 0 → c = 0)
    (hQ : Q * Q' = 1) (hPQ : P * Q = Q * cj P) :
    ∃ F : Fr, pr P 0 = F.rep (tri r w) 0 := by
  set w' := starRingEnd ℂ w with hw'
  have hcw : starRingEnd ℂ w' = w := Complex.conj_conj w
  have hcr : starRingEnd ℂ (r : ℂ) = r := Complex.conj_ofReal r
  have hsum : w + w' = ((2 * w.re : ℝ) : ℂ) := by exact Complex.add_conj w
  have hprod : w * w' = ((Complex.normSq w : ℝ) : ℂ) := Complex.mul_conj w
  have tr : ∀ u v : ℂ, ((P - sc u) * (P - sc v)) * Q =
      Q * cj ((P - sc (starRingEnd ℂ u)) * (P - sc (starRingEnd ℂ v))) := fun u v ↦ by
    have t1 : ∀ u : ℂ, (P - sc u) * Q = Q * cj (P - sc (starRingEnd ℂ u)) := fun u ↦ by
      rw [cj_sub, cj_sc, Complex.conj_conj, sub_mul, mul_sub, hPQ, sc_mul, mul_sc]
    rw [cj_mul, mul_assoc, t1, ← mul_assoc, t1, mul_assoc]
  have nz : ∀ u v : ℂ, (P - sc u) * (P - sc v) = 0 →
      (P - sc (starRingEnd ℂ u)) * (P - sc (starRingEnd ℂ v)) = 0 := fun u v h ↦ by
    have := tr u v
    rw [h, zero_mul] at this
    have h2 := congrArg (fun M ↦ cj (Q' * M)) this
    have hQ' : Q' * Q = 1 := mul_eq_one_comm.1 hQ
    simpa [← mul_assoc, hQ'] using h2.symm
  have n1 : (P - sc w) * (P - sc w') ≠ 0 := fun h ↦ by
    rw [sub_mul_sub, hsum, hprod, ← Complex.ofReal_neg, ← Complex.ofReal_one, quad_real] at h
    exact one_ne_zero (hind _ _ _ h)
  have n2 : (P - sc r) * (P - sc w) = 0 → (P - sc r) * (P - sc w') = 0 → False := fun h h' ↦ by
    have := congrArg₂ (· + ·) h h'
    simp only [sub_mul_sub, quad, add_zero] at this
    have e : quad P ((r * (2 * w.re) : ℝ) : ℂ) ((-(2 * r + 2 * w.re) : ℝ) : ℂ) ((2 : ℝ) : ℂ) = 0 := by
      rw [← this]
      rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, hsum.symm]
      simp only [quad]; push_cast; module
    rw [quad_real] at e
    exact two_ne_zero (hind _ _ _ e)
  have n3 : (P - sc r) * (P - sc w) ≠ 0 := fun h ↦ n2 h (by simpa [hcr] using nz _ _ h)
  have n4 : (P - sc r) * (P - sc w') ≠ 0 := fun h ↦ n2 (by simpa [hcr, hcw] using nz _ _ h) h
  have hex : ∀ i, ∃ x : T3, x ≠ 0 ∧ P *ᵥ x = tri r w i • x := by
    intro i
    fin_cases i
    · exact exists_eig (u := w) (by rw [← mul_assoc, comm_sub P w, mul_assoc, hP]) n4
    · exact exists_eig hP n1
    · exact exists_eig (u := w') (by
        rw [← mul_assoc, comm_sub P w', mul_assoc, comm_sub P w', hP]) n3
  choose x hx0 hx using hex
  have hli : LinearIndependent ℂ x :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' P) _ (tri_injective hw) x fun i ↦
      ⟨Module.End.mem_eigenspace_iff.2 (hx i), hx0 i⟩
  obtain ⟨U, hU⟩ := Matrix.linearIndependent_col_iff_isUnit.1 hli
  have hUX : ∀ a i, (U : MC) a i = x i a := fun a i ↦ congrFun (congrFun hU a) i
  refine ⟨⟨U, ↑U⁻¹, U.mul_inv, U.inv_mul⟩, ?_⟩
  have e : P * (U : MC) = (U : MC) * diagonal (tri r w) := Matrix.ext fun a i ↦ by
    rw [mul_diagonal, hUX, mul_comm]
    refine Eq.trans ?_ (congrFun (hx i) a)
    simp only [Matrix.mul_apply, mulVec, dotProduct, hUX]
  rw [Fr.rep, Fr.dzero, Fr.cb_zero, Fr.ca]
  change pr P 0 = pr ((U : MC) * (diagonal _ * ((U⁻¹ : MCˣ) : MC))) 0
  rw [← mul_assoc, ← e, mul_assoc, U.mul_inv, mul_one]

end

end LatticeDecay.Hq
end
