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
public import DegreeSixKernel.LatticeDecay.Hq.Model
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Complex coordinates on `M₃(ℍ)` and eigenframes -/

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
/-- `3 × 3` complex matrices. -/
abbrev MC := Matrix (Fin 3) (Fin 3) ℂ

/-- Triples of complex numbers. -/
abbrev T3 := Fin 3 → ℂ

/-- Entrywise complex conjugation. -/
def cj (A : MC) : MC := A.map (starRingEnd ℂ)

@[simp] theorem cj_apply (A : MC) (i j : Fin 3) : cj A i j = starRingEnd ℂ (A i j) := rfl
@[simp] theorem cj_cj (A : MC) : cj (cj A) = A := Matrix.ext fun i j ↦ by simp
@[simp] theorem cj_mul (A B : MC) : cj (A * B) = cj A * cj B := Matrix.map_mul
@[simp] theorem cj_add (A B : MC) : cj (A + B) = cj A + cj B := Matrix.map_add _ (map_add _) _ _
@[simp] theorem cj_sub (A B : MC) : cj (A - B) = cj A - cj B := Matrix.map_sub _ (map_sub _) _ _
@[simp] theorem cj_one : cj 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)
@[simp] theorem cj_zero : cj 0 = 0 := Matrix.map_zero _ (map_zero _)
@[simp] theorem cj_neg (A : MC) : cj (-A) = -cj A := Matrix.map_neg _ (map_neg _) _
theorem cj_diag (d : T3) : cj (diagonal d) = diagonal fun i ↦ starRingEnd ℂ (d i) :=
  diagonal_map (map_zero _)

/-- The quaternion `a + b j`. -/
def pq (a b : ℂ) : ℍ := ⟨a.re, a.im, b.re, b.im⟩

theorem pq_mul (a b c d : ℂ) :
    pq a b * pq c d = pq (a * c - b * starRingEnd ℂ d) (a * d + b * starRingEnd ℂ c) := by
  ext <;> simp [pq] <;> ring

theorem pq_add (a b c d : ℂ) : pq a b + pq c d = pq (a + c) (b + d) := by ext <;> simp [pq]

/-- The matrix `A + B j`. -/
def pr (A B : MC) : MH := Matrix.of fun i j ↦ pq (A i j) (B i j)

/-- The part commuting with `i`. -/
def pa (M : MH) : MC := Matrix.of fun i j ↦ ⟨(M i j).re, (M i j).imI⟩
/-- The coefficient of `j`. -/
def pb (M : MH) : MC := Matrix.of fun i j ↦ ⟨(M i j).imJ, (M i j).imK⟩

@[simp] theorem pa_pr (A B : MC) : pa (pr A B) = A := rfl
@[simp] theorem pb_pr (A B : MC) : pb (pr A B) = B := rfl
@[simp] theorem pr_pa_pb (M : MH) : pr (pa M) (pb M) = M := rfl

theorem pr_inj {A B C D : MC} (h : pr A B = pr C D) : A = C ∧ B = D :=
  ⟨congrArg pa h, congrArg pb h⟩

theorem pr_mul (A B C D : MC) :
    pr A B * pr C D = pr (A * C - B * cj D) (A * D + B * cj C) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [pr, Matrix.mul_apply, Fin.sum_univ_three, of_apply, pq_mul, pq_add,
    Matrix.sub_apply, Matrix.add_apply, cj_apply]
  congr 1 <;> ring

theorem pr_add (A B C D : MC) : pr A B + pr C D = pr (A + C) (B + D) :=
  Matrix.ext fun _ _ ↦ pq_add ..

theorem pr_sub (A B C D : MC) : pr A B - pr C D = pr (A - C) (B - D) :=
  Matrix.ext fun _ _ ↦ by ext <;> simp [pr, pq]

theorem pr_neg (A B : MC) : -pr A B = pr (-A) (-B) :=
  Matrix.ext fun _ _ ↦ by ext <;> simp [pr, pq]

theorem pr_smul (r : ℝ) (A B : MC) : r • pr A B = pr ((r : ℂ) • A) ((r : ℂ) • B) :=
  Matrix.ext fun _ _ ↦ by ext <;> simp [pr, pq]

theorem pr_one : pr 1 0 = 1 :=
  Matrix.ext fun i j ↦ by
    by_cases h : i = j <;> ext <;> simp [pr, pq, Matrix.one_apply, h]

theorem sM_eq : sM = pr (Complex.I • 1) 0 :=
  Matrix.ext fun i j ↦ by
    by_cases h : i = j <;> ext <;> simp [pr, pq, sM, qi, Matrix.one_apply, Matrix.diagonal_apply, h]

theorem cj_I : cj (Complex.I • (1 : MC)) = (-Complex.I) • 1 :=
  Matrix.ext fun i j ↦ by by_cases e : i = j <;> simp [Matrix.one_apply, e]

/-- Conjugation by `i`. -/
theorem sM_mul_pr (A B : MC) : sM * pr A B = pr A (-B) * sM := by
  simp [sM_eq, pr_mul, cj_I]

theorem pb_eq_zero {A B : MC} (h : pr A B * sM = sM * pr A B) : B = 0 := by
  rw [sM_eq, pr_mul, pr_mul, cj_I] at h
  have h := (pr_inj h).2
  refine Matrix.ext fun i j ↦ ?_
  have := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, mul_zero, zero_mul, zero_add, add_zero] at this
  have h2 : (2 * Complex.I) * B i j = 0 := by linear_combination -this
  simpa using h2

/-! ### Frames -/

/-- The swap of indices `0` and `2`. -/
def sw : MC := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- The involution of `ℂ³` induced by `j`. -/
def sg (c : T3) : T3 := ![starRingEnd ℂ (c 2), starRingEnd ℂ (c 1), starRingEnd ℂ (c 0)]

@[simp] theorem sg_zero' (c : T3) : sg c 0 = starRingEnd ℂ (c 2) := rfl
@[simp] theorem sg_one' (c : T3) : sg c 1 = starRingEnd ℂ (c 1) := rfl
@[simp] theorem sg_two' (c : T3) : sg c 2 = starRingEnd ℂ (c 0) := rfl

theorem t3_ext {c d : T3} (h0 : c 0 = d 0) (h1 : c 1 = d 1) (h2 : c 2 = d 2) : c = d := by
  funext i; fin_cases i <;> assumption

@[simp] theorem sg_sg (c : T3) : sg (sg c) = c := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_mul (c d : T3) : sg (c * d) = sg c * sg d := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_add (c d : T3) : sg (c + d) = sg c + sg d := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_sub (c d : T3) : sg (c - d) = sg c - sg d := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_neg (c : T3) : sg (-c) = -sg c := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_div (c d : T3) : sg (c / d) = sg c / sg d := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_inv (c : T3) : sg c⁻¹ = (sg c)⁻¹ := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_one : sg 1 = 1 := t3_ext (by simp) (by simp) (by simp)
@[simp] theorem sg_nil : sg 0 = 0 := t3_ext (by simp) (by simp) (by simp)

@[simp] theorem cj_sw : cj sw = sw :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sw]

@[simp] theorem sw_mul_sw : sw * sw = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sw, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem sw_mul_sw' (A : MC) : sw * (sw * A) = A := by rw [← mul_assoc, sw_mul_sw, one_mul]

theorem sw_mul_cj (c : T3) : sw * cj (diagonal c) = diagonal (sg c) * sw := by
  rw [cj_diag]
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [sw]

theorem sw_mul_cj' (c : T3) (A : MC) : sw * (cj (diagonal c) * A) = diagonal (sg c) * (sw * A) := by
  rw [← mul_assoc, sw_mul_cj, mul_assoc]

/-- A change of basis of `ℂ³`. -/
structure Fr where
  X : MC
  Y : MC
  xy : X * Y = 1
  yx : Y * X = 1

namespace Fr
variable (F : Fr)

@[simp] theorem xy' (A : MC) : F.X * (F.Y * A) = A := by rw [← mul_assoc, F.xy, one_mul]
@[simp] theorem yx' (A : MC) : F.Y * (F.X * A) = A := by rw [← mul_assoc, F.yx, one_mul]
@[simp] theorem cxy : cj F.X * cj F.Y = 1 := by rw [← cj_mul, F.xy, cj_one]
@[simp] theorem cyx : cj F.Y * cj F.X = 1 := by rw [← cj_mul, F.yx, cj_one]
@[simp] theorem cxy' (A : MC) : cj F.X * (cj F.Y * A) = A := by rw [← mul_assoc, F.cxy, one_mul]
@[simp] theorem cyx' (A : MC) : cj F.Y * (cj F.X * A) = A := by rw [← mul_assoc, F.cyx, one_mul]

/-- Conjugation into the frame. -/
def ca (N : MC) : MC := F.X * (N * F.Y)
/-- The same for the coefficient of `j`. -/
def cb (N : MC) : MC := F.X * (N * (sw * cj F.Y))

theorem ca_mul_ca (N M : MC) : F.ca N * F.ca M = F.ca (N * M) := by simp [ca, mul_assoc]
theorem ca_mul_cb (N M : MC) : F.ca N * F.cb M = F.cb (N * M) := by simp [ca, cb, mul_assoc]
theorem cb_mul_ca (N M : MC) : F.cb N * cj (F.ca M) = F.cb (N * (sw * (cj M * sw))) := by
  simp [ca, cb, mul_assoc]
theorem cb_mul_cb (N M : MC) : F.cb N * cj (F.cb M) = F.ca (N * (sw * (cj M * sw))) := by
  simp [ca, cb, mul_assoc]

theorem sw_cj_diag (c : T3) : sw * (cj (diagonal c) * sw) = diagonal (sg c) := by
  rw [sw_mul_cj', sw_mul_sw, mul_one]

theorem ca_add (N M : MC) : F.ca N + F.ca M = F.ca (N + M) := by simp [ca, mul_add, add_mul]
theorem cb_add (N M : MC) : F.cb N + F.cb M = F.cb (N + M) := by simp [cb, mul_add, add_mul]
theorem ca_sub (N M : MC) : F.ca N - F.ca M = F.ca (N - M) := by simp [ca, mul_sub, sub_mul]
theorem cb_sub (N M : MC) : F.cb N - F.cb M = F.cb (N - M) := by simp [cb, mul_sub, sub_mul]
theorem ca_neg (N : MC) : -F.ca N = F.ca (-N) := by simp [ca]
theorem cb_neg (N : MC) : -F.cb N = F.cb (-N) := by simp [cb]
theorem ca_smul (r : ℂ) (N : MC) : r • F.ca N = F.ca (r • N) := by simp [ca]
theorem cb_smul (r : ℂ) (N : MC) : r • F.cb N = F.cb (r • N) := by simp [cb]
@[simp] theorem ca_one : F.ca 1 = 1 := by simp [ca, F.xy]
@[simp] theorem cb_zero : F.cb 0 = 0 := by simp [cb]

theorem ca_inj : Function.Injective F.ca := fun N M h ↦ by
  simpa [ca, mul_assoc, F.yx] using congrArg (fun M ↦ F.Y * (M * F.X)) h
theorem cb_inj : Function.Injective F.cb := fun N M h ↦ by
  simpa [cb, mul_assoc] using congrArg (fun M ↦ F.Y * (M * (cj F.X * sw))) h

/-- The element `a + b j` in the coordinates of the frame. -/
def rep (a b : T3) : MH := pr (F.ca (diagonal a)) (F.cb (diagonal b))

theorem dsub (a b : T3) : diagonal a - diagonal b = diagonal (a - b) := diagonal_sub a b
theorem dadd (a b : T3) : diagonal a + diagonal b = diagonal (a + b) := diagonal_add a b
theorem dmul (a b : T3) : diagonal a * diagonal b = diagonal (a * b) := diagonal_mul_diagonal a b
theorem dneg (a : T3) : -diagonal a = diagonal (-a) := diagonal_neg a

theorem rep_mul (a b c d : T3) :
    F.rep a b * F.rep c d = F.rep (a * c - b * sg d) (a * d + b * sg c) := by
  simp only [rep, pr_mul, ca_mul_ca, ca_mul_cb, cb_mul_ca, cb_mul_cb, sw_cj_diag, dmul, cb_add,
    ca_sub, dsub, dadd]

theorem rep_add (a b c d : T3) : F.rep a b + F.rep c d = F.rep (a + c) (b + d) := by
  simp only [rep, pr_add, ca_add, cb_add, dadd]

theorem rep_sub (a b c d : T3) : F.rep a b - F.rep c d = F.rep (a - c) (b - d) := by
  simp only [rep, pr_sub, ca_sub, cb_sub, dsub]

theorem sM_mul_rep (a b : T3) : sM * F.rep a b = F.rep a (-b) * sM := by
  simp only [rep, sM_mul_pr, cb_neg, dneg]

theorem rep_smul (r : ℝ) (a b : T3) :
    r • F.rep a b = F.rep ((r : ℂ) • a) ((r : ℂ) • b) := by
  simp only [rep, pr_smul, ca_smul, cb_smul, diagonal_smul]

theorem dzero : diagonal (0 : T3) = 0 := diagonal_zero

theorem rep_one : F.rep 1 0 = 1 := by
  rw [rep, dzero, cb_zero, show diagonal (1 : T3) = 1 from diagonal_one, ca_one, pr_one]

theorem rep_inj {a b c d : T3} (h : F.rep a b = F.rep c d) : a = c ∧ b = d :=
  ⟨diagonal_injective (F.ca_inj (pr_inj h).1), diagonal_injective (F.cb_inj (pr_inj h).2)⟩

theorem diag_comm {r : T3} (hr : Function.Injective r) {N : MC}
    (hN : N * diagonal r = diagonal r * N) : N = diagonal N.diag := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases e : i = j
  · subst e; simp
  · have := congrFun (congrFun hN i) j
    rw [mul_diagonal, diagonal_mul, mul_comm (r i)] at this
    rw [diagonal_apply_ne _ e]
    exact (mul_eq_mul_left_iff.1 this).resolve_left fun e' ↦ e (hr e').symm

/-- Elements commuting with a diagonal element with distinct entries. -/
theorem exists_rep {r : T3} (hr : Function.Injective r) (hs : sg r = r) {M : MH}
    (h : M * F.rep r 0 = F.rep r 0 * M) : ∃ a b, M = F.rep a b := by
  obtain ⟨N, N', rfl⟩ : ∃ N N', M = pr (F.ca N) (F.cb N') :=
    ⟨F.Y * (pa M * F.X), F.Y * (pb M * (cj F.X * sw)), by
      rw [ca, cb]; simp only [mul_assoc, xy', F.xy, cxy, cxy', sw_mul_sw', mul_one, pr_pa_pb]⟩
  simp only [rep, dzero, cb_zero, pr_mul, cj_zero, mul_zero, zero_mul, sub_zero, add_zero,
    zero_add, ca_mul_ca, ca_mul_cb, cb_mul_ca, sw_cj_diag, hs] at h
  obtain ⟨h1, h2⟩ := pr_inj h
  exact ⟨N.diag, N'.diag, by rw [rep, ← diag_comm hr (F.ca_inj h1), ← diag_comm hr (F.cb_inj h2)]⟩

end Fr

end

end LatticeDecay.Hq
end
