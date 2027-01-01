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

public import FunctionFieldKernel.TameCover.Lift

/-!
# The pairing on tori

A torus is the group of invertible elements `x + y J`, where `J` is a traceless matrix with
`J² = d ≠ 0`. If `d = z²` the pairing is the Steinberg cocycle evaluated at the ratio of the
eigenvalues of the first argument and the first eigenvalue of the second. If `J` is integral
and `d` is a unit that is not a square, the pairing vanishes.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace TameCover

open LocalGroup
open Matrix (det_mul det_one det_fin_two det_fin_two_of)

variable {F A E : Type} [Field F] [LField F] [Group A] [Group E] {n : ℕ}

/-! ### Quadratic subalgebras -/

/-- `J` is traceless with square `d`. -/
structure Gen (J : M2 F) (d : F) : Prop where
  tr : J 1 1 = -J 0 0
  sq : J 0 0 ^ 2 + J 0 1 * J 1 0 = d

/-- The element `x + y J`. -/
def qe (J : M2 F) (x y : F) : M2 F :=
  !![x + y * J 0 0, y * J 0 1; y * J 1 0, x - y * J 0 0]

@[simp] theorem qe_00 (J : M2 F) (x y : F) : qe J x y 0 0 = x + y * J 0 0 := rfl
@[simp] theorem qe_01 (J : M2 F) (x y : F) : qe J x y 0 1 = y * J 0 1 := rfl
@[simp] theorem qe_10 (J : M2 F) (x y : F) : qe J x y 1 0 = y * J 1 0 := rfl
@[simp] theorem qe_11 (J : M2 F) (x y : F) : qe J x y 1 1 = x - y * J 0 0 := rfl

theorem mext {M N : M2 F} (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0)
    (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem mapp (M N : M2 F) (i j : Fin 2) : (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The diagonal matrix `diag(a, b)`. -/
def dd (a b : F) : M2 F := !![a, 0; 0, b]

@[simp] theorem dd_00 (a b : F) : dd a b 0 0 = a := rfl
@[simp] theorem dd_01 (a b : F) : dd a b 0 1 = 0 := rfl
@[simp] theorem dd_10 (a b : F) : dd a b 1 0 = 0 := rfl
@[simp] theorem dd_11 (a b : F) : dd a b 1 1 = b := rfl

theorem qe_smul (J : M2 F) (s x y : F) : qe J (x * s) (y * s) = s • qe J x y := by
  apply mext <;> simp <;> ring

namespace Gen

variable {J : M2 F} {d : F} (h : Gen J d)
include h

theorem eq_qe : qe J 0 1 = J := by
  apply mext <;> simp [h.tr]

theorem det (x y : F) : (qe J x y).det = x ^ 2 - d * y ^ 2 := by
  rw [det_fin_two]; simp only [qe_00, qe_01, qe_10, qe_11]
  linear_combination -y ^ 2 * h.sq

theorem mul (x y x' y' : F) :
    qe J x y * qe J x' y' = qe J (x * x' + d * (y * y')) (x * y' + y * x') := by
  apply mext <;> simp only [mapp, qe_00, qe_01, qe_10, qe_11] <;>
    first | ring1 | linear_combination y * y' * h.sq

theorem comm (x y x' y' : F) : qe J x y * qe J x' y' = qe J x' y' * qe J x y := by
  rw [h.mul, h.mul]; congr 1 <;> ring

theorem cj_eq {x y x' y' : F} (hM : (qe J x y).det ≠ 0) {g : G F} (hg : mat g = qe J x' y') :
    cj (qe J x y) g = g := by
  rw [cj_eq_iff hM, hg, h.comm]

omit h in
theorem exists_diag_aux {a b c z p q r s : F}
    (h1 : a * p + b * q = z * p) (h2 : c * p - a * q = z * q)
    (h3 : a * r + b * s = -z * r) (h4 : c * r - a * s = -z * s) (hD : p * s - r * q ≠ 0) :
    ∃ k : G F, a * k 0 0 + b * k 1 0 = k 0 0 * z ∧ c * k 0 0 - a * k 1 0 = k 1 0 * z ∧
      a * k 0 1 + b * k 1 1 = -(k 0 1 * z) ∧ c * k 0 1 - a * k 1 1 = -(k 1 1 * z) := by
  obtain ⟨w, hw⟩ : ∃ w, (p * s - r * q) * w = 1 := ⟨_, mul_inv_cancel₀ hD⟩
  refine ⟨mk2 p (r * w) q (s * w) (by linear_combination hw), ?_, ?_, ?_, ?_⟩ <;>
    simp only [mk2_00, mk2_01, mk2_10, mk2_11]
  · linear_combination h1
  · linear_combination h2
  · linear_combination w * h3
  · linear_combination w * h4

/-- Diagonalization of a split torus. -/
theorem exists_diag (h2 : (2 : F) ≠ 0) {z : F} (hz : z ^ 2 = d) (hz0 : z ≠ 0) :
    ∃ k : G F, ∀ x y, qe J x y * mat k = mat k * dd (x + y * z) (x - y * z) := by
  have hsq := h.sq.trans hz.symm
  obtain ⟨k, e1, e2, e3, e4⟩ : ∃ k : G F,
      J 0 0 * k 0 0 + J 0 1 * k 1 0 = k 0 0 * z ∧ J 1 0 * k 0 0 - J 0 0 * k 1 0 = k 1 0 * z ∧
      J 0 0 * k 0 1 + J 0 1 * k 1 1 = -(k 0 1 * z) ∧
      J 1 0 * k 0 1 - J 0 0 * k 1 1 = -(k 1 1 * z) := by
    by_cases ha : J 0 0 + z = 0
    · have hb : z - J 0 0 ≠ 0 := fun hb => mul_ne_zero h2 hz0 (by linear_combination ha + hb)
      refine exists_diag_aux (p := J 0 1) (q := z - J 0 0) (r := J 0 0 - z) (s := J 1 0)
        (by ring) (by linear_combination hsq) (by linear_combination hsq) (by ring) ?_
      rw [show J 0 1 * J 1 0 - (J 0 0 - z) * (z - J 0 0) = (z - J 0 0) * (2 * z) by
        linear_combination hsq]
      exact mul_ne_zero hb (mul_ne_zero h2 hz0)
    · refine exists_diag_aux (p := J 0 0 + z) (q := J 1 0) (r := J 0 1) (s := -z - J 0 0)
        (by linear_combination hsq) (by ring) (by ring) (by linear_combination hsq) ?_
      rw [show (J 0 0 + z) * (-z - J 0 0) - J 0 1 * J 1 0 = -((J 0 0 + z) * (2 * z)) by
        linear_combination -hsq]
      exact neg_ne_zero.2 (mul_ne_zero ha (mul_ne_zero h2 hz0))
  refine ⟨k, fun x y => mext ?_ ?_ ?_ ?_⟩ <;>
    simp only [mapp, qe_00, qe_01, qe_10, qe_11, dd_00, dd_01, dd_10, dd_11]
  · linear_combination y * e1
  · linear_combination y * e3
  · linear_combination y * e2
  · linear_combination y * e4

/-! ### Unramified nonsplit tori -/

omit h in
theorem unit_nrm (hp : rc F ≠ 2) (hd : vl d = 1) (hns : ¬ ∃ z : F, z ^ 2 = d) {x y : F}
    (hx : Sm 0 x) (hy : Sm 0 y) (hxy : ¬ Sm 1 x ∨ ¬ Sm 1 y) : vl (x ^ 2 - d * y ^ 2) = 1 := by
  have hx2 : Sm 0 (x ^ 2) := by simpa using hx.pow 2
  have hy2 : Sm 0 (y ^ 2) := by simpa using hy.pow 2
  have hdy : Sm 0 (d * y ^ 2) := (sm_of_unit hd).mul' hy2 le_rfl
  refine vl_eq_one_of (hx2.sub hdy) fun H => ?_
  by_cases hy1 : Sm 1 y
  · have : Sm 1 (d * y ^ 2) := (sm_of_unit hd).mul' (hy1.pow 2) (by norm_num)
    have hx' : Sm 1 (x ^ 2) := (sm_congr H).2 this
    refine (hxy.resolve_right (not_not.2 hy1)) ?_
    by_contra hx'
    exact not_sm_of_unit (unit_pow (vl_eq_one_of hx ‹_›) 2) ‹_›
  · have hyu := vl_eq_one_of hy hy1
    have hy0 := ne_zero_of_unit hyu
    refine hns (exists_sqrt hp hd (a := x / y) ?_)
    rw [← sm_unit_mul_iff (unit_pow hyu 2), show ((x / y) ^ 2 - d) * y ^ 2 = x ^ 2 - d * y ^ 2 by
      field_simp]
    exact H

omit h in
theorem exists_scale (hp : rc F ≠ 2) (hd : vl d = 1) (hns : ¬ ∃ z : F, z ^ 2 = d) {x y : F}
    (h0 : x ^ 2 - d * y ^ 2 ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ Sm 0 (x * s) ∧ Sm 0 (y * s) ∧ vl ((x * s) ^ 2 - d * (y * s) ^ 2) = 1 := by
  rcases le_total (vl x) (vl y) with hle | hle
  · have hy : y ≠ 0 := by
      rintro rfl
      obtain rfl : x = 0 := vl_eq_zero.1 (le_zero_iff.1 (by simpa using hle))
      simp at h0
    have h1 : Sm 0 (x * y⁻¹) := by rw [← div_eq_mul_inv]; exact sm_div_of_vl_le hle
    have h2 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    exact ⟨_, inv_ne_zero hy, h1, h2 ▸ Sm.one,
      unit_nrm hp hd hns h1 (h2 ▸ Sm.one) (Or.inr (h2 ▸ not_sm_one_one))⟩
  · have hx : x ≠ 0 := by
      rintro rfl
      obtain rfl : y = 0 := vl_eq_zero.1 (le_zero_iff.1 (by simpa using hle))
      simp at h0
    have h1 : Sm 0 (y * x⁻¹) := by rw [← div_eq_mul_inv]; exact sm_div_of_vl_le hle
    have h2 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    exact ⟨_, inv_ne_zero hx, h2 ▸ Sm.one, h1,
      unit_nrm hp hd hns (h2 ▸ Sm.one) h1 (Or.inl (h2 ▸ not_sm_one_one))⟩

end Gen

theorem msm_qe {J : M2 F} (hJ : MSm 0 J) {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) :
    MSm 0 (qe J x y) :=
  forall2 (hx.add (hy.mul' (hJ 0 0) le_rfl)) (hy.mul' (hJ 0 1) le_rfl)
    (hy.mul' (hJ 1 0) le_rfl) (hx.sub (hy.mul' (hJ 0 0) le_rfl))

/-- Conjugation by an element of `GL₂(O)` preserves `SL₂(O)`. -/
theorem cj_mem_K {M : M2 F} (hM : MSm 0 M) (hd : vl M.det = 1) {g : G F} (hg : g ∈ K F) :
    cj M g ∈ K F := by
  have hd0 := ne_zero_of_unit hd
  let N : M2 F := !![M 1 1 / M.det, -M 0 1 / M.det; -M 1 0 / M.det, M 0 0 / M.det]
  have hdiv : ∀ x, Sm 0 x → Sm 0 (x / M.det) := fun x hx => by
    rwa [div_eq_mul_inv, sm_unit_mul_iff (unit_inv hd)]
  have hN : MSm 0 N := forall2 (hdiv _ (hM 1 1)) (hdiv _ (hM 0 1).neg) (hdiv _ (hM 1 0).neg)
    (hdiv _ (hM 0 0))
  have hMN : M * N = 1 := by
    have e := det_fin_two M
    apply mext <;> simp [N, mapp] <;> field_simp
    · linear_combination -e
    · ring
    · ring
    · linear_combination -e
  rw [mem_K]
  change MSm 0 (mat _)
  rw [mat_cj hd0, Matrix.inv_eq_right_inv hMN]
  exact (hM.mul' (msm_of_mem_cong hg) le_rfl).mul' hN le_rfl

namespace Cov

variable (C : Cov F A E n)

theorem tp_dd (a b t : Fˣ) : C.tp (dd a b) (dg t) = C.c (a / b) t := by
  rw [show dd (a : F) b = (b : F) • dm (a / b) by
    apply mext <;> simp [dm]; field_simp, C.tp_smul (by simp) b.ne_zero, tp_dm]

/-- The pairing on a split torus. -/
theorem tp_split {J : M2 F} {d z : F} (h : Gen J d) (hz : z ^ 2 = d) (hz0 : z ≠ 0)
    {x y x' y' : F} {g : G F} (hg : mat g = qe J x' y') {a b t : Fˣ}
    (ha : (a : F) = x + y * z) (hb : (b : F) = x - y * z) (ht : (t : F) = x' + y' * z) :
    C.tp (qe J x y) g = C.c (a / b) t := by
  obtain ⟨k, hk⟩ := h.exists_diag (two_ne_zero' C.odd) hz hz0
  have hdet : (x' + y' * z) * (x' - y' * z) = 1 := by
    have := h.det x' y'
    rw [← hg, g.2] at this
    linear_combination -this - y' ^ 2 * hz
  have hdd : (dd (a : F) b).det ≠ 0 := by simp [det_fin_two]
  have hM : qe J x y = mat k * dd (a : F) b * mat k⁻¹ := by
    rw [ha, hb, ← hk, mul_assoc, mat_mul_inv, mul_one]
  have hG : g = k * dg t * k⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    change mat g * mat k = mat k * mat (dg t)
    rw [hg, hk]
    congr 1
    apply mext <;> simp [ht]
    exact eq_inv_of_mul_eq_one_right hdet
  rw [hM, hG, C.tp_conj hdd k ((cj_eq_iff hdd).2 (by
    apply mext <;> simp [mapp, mul_comm])), tp_dd]

/-- The pairing vanishes on an unramified nonsplit torus. -/
theorem tp_nonsplit {J : M2 F} {d : F} (h : Gen J d) (hJ : MSm 0 J) (hd : vl d = 1)
    (hns : ¬ ∃ z : F, z ^ 2 = d) {x y x' y' : F} {g : G F} (hM : (qe J x y).det ≠ 0)
    (hg : mat g = qe J x' y') : C.tp (qe J x y) g = 0 := by
  have hg1 : x' ^ 2 - d * y' ^ 2 = 1 := by rw [← h.det, ← hg, g.2]
  obtain ⟨s', -, hx', hy', hu'⟩ := Gen.exists_scale C.odd hd hns (x := x') (y := y')
    (by rw [hg1]; exact one_ne_zero)
  have hs' : vl s' = 1 := unit_of_sq (by
    rwa [show (x' * s') ^ 2 - d * (y' * s') ^ 2 = (x' ^ 2 - d * y' ^ 2) * s' ^ 2 by ring, hg1,
      one_mul] at hu')
  have hgK : g ∈ K F := by
    rw [mem_K]
    change MSm 0 (mat g)
    rw [hg]
    exact msm_qe hJ ((sm_unit_mul_iff hs').1 hx') ((sm_unit_mul_iff hs').1 hy')
  obtain ⟨s, hs, hx, hy, hu⟩ := Gen.exists_scale C.odd hd hns (x := x) (y := y)
    (by rwa [← h.det])
  rw [← h.det] at hu
  rw [← C.tp_smul hM hs, ← qe_smul]
  exact C.tp_eq_zero_of_mem_K (fun _ => cj_mem_K (msm_qe hJ hx hy) hu) hgK
    (h.cj_eq (ne_zero_of_unit hu) hg)

end Cov

end TameCover

end
