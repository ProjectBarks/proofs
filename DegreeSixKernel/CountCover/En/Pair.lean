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
public import DegreeSixKernel.CountCover.En.Alg
public import DegreeSixKernel.CountCover.Cnt.Red
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Pairs of forms attached to an element of the cubic algebra

`Pr g s Y M` says that the coordinates `Y` carry the form `-λ(s z z')` to `J` and the form
`-λ(u s z z')` to `M`. `Dat g` stores such data with a common denominator.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace CountCover.En

open Matrix hiding J
open CountCover.Sg (pb pb_pb pb_apply pb_one J mat SL3)
open CountCover.Cnt (chi chi_eq)

abbrev zc (R : Type*) [CommRing R] : ℤ →+* R := Int.castRingHom R

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

theorem qf_pb' (E A : Mat3 R) (v : Vec3 R) : qf (pb E A) v = qf A (E *ᵥ v) := qf_congr A E v

theorem det_pb' (E A : Mat3 R) : (pb E A).det = E.det ^ 2 * A.det := by
  rw [pb, det_mul, det_mul, det_transpose]; ring

theorem mmap_pb (φ : R →+* S) (E A : Mat3 R) : mmap φ (pb E A) = pb (mmap φ E) (mmap φ A) := by
  rw [pb, mmap_mul, mmap_mul]; rfl

theorem mmap_J (φ : R →+* S) : mmap φ (J : Mat3 R) = J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J]

theorem mmap_smul (φ : R →+* S) (c : R) (A : Mat3 R) : mmap φ (c • A) = φ c • mmap φ A := by
  ext i j; simp

theorem vmap_smul (φ : R →+* S) (c : R) (x : Vec3 R) : vmap φ (c • x) = φ c • vmap φ x := by
  ext i; simp

theorem mmap_mmap {T : Type*} [CommRing T] (φ : R →+* S) (ψ : S →+* T) (A : Mat3 R) :
    mmap ψ (mmap φ A) = mmap (ψ.comp φ) A := rfl

theorem pb_smul_left (c : R) (E A : Mat3 R) : pb (c • E) A = c ^ 2 • pb E A := by
  simp only [pb, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

theorem pb_smul_right (c : R) (E A : Mat3 R) : pb E (c • A) = c • pb E A := by
  simp [pb]

theorem pb_sub' (E A B : Mat3 R) : pb E (A - B) = pb E A - pb E B := by
  simp [pb, Matrix.mul_sub, Matrix.sub_mul]

theorem qf_smul_v (A : Mat3 R) (c : R) (v : Vec3 R) : qf A (c • v) = c ^ 2 * qf A v := by
  simp [qf, mulVec_smul]; ring

theorem qf_smul_m (A : Mat3 R) (c : R) (v : Vec3 R) : qf (c • A) v = c * qf A v := by
  simp [qf, smul_mulVec]

theorem pb_mv (E A : Mat3 R) (v : Vec3 R) : pb E A *ᵥ v = Eᵀ *ᵥ (A *ᵥ (E *ᵥ v)) := by
  rw [pb, mulVec_mulVec, mulVec_mulVec]

theorem chi_mmap (φ : R →+* S) (M : Mat3 R) (z : R) : chi (mmap φ M) (φ z) = φ (chi M z) := by
  rw [chi_eq, chi_eq]; simp

theorem adj_mul' {X : Mat3 R} (h : X.det = 1) : X.adjugate * X = 1 := by
  rw [adjugate_mul, h, one_smul]

theorem mul_adj' {X : Mat3 R} (h : X.det = 1) : X * X.adjugate = 1 := by
  rw [mul_adjugate, h, one_smul]

theorem det_adj' {X : Mat3 R} (h : X.det = 1) : X.adjugate.det = 1 := by
  rw [det_adjugate, h, one_pow]

theorem qf_e0 (A : Mat3 R) : qf A ![1, 0, 0] = A 0 0 := by
  simp [qf, mulVec, dotProduct, Fin.sum_univ_three]

namespace Cb
variable (g : Cb R)

/-- The derivative of the cubic. -/
def der (r : R) : R := 3 * r ^ 2 + 2 * g.a * r + g.b

/-- The derivative as an element of the algebra. -/
def derV : Vec3 R := ![g.b, 2 * g.a, 3]

/-- The cofactor `g(z)/(z - r)`. -/
def cof (r : R) : Vec3 R := ![g.b + g.a * r + r ^ 2, g.a + r, 1]

theorem val_cof (r : R) : val r (g.cof r) = g.der r := by simp [val, cof, der]; ring

theorem val_derV (r : R) : val r g.derV = g.der r := by simp [val, derV, der]; ring

theorem der_map (φ : R →+* S) (r : R) : (g.map φ).der (φ r) = φ (g.der r) := by
  simp [der, map_ofNat]

theorem derV_map (φ : R →+* S) : (g.map φ).derV = vmap φ g.derV := by
  ext i; fin_cases i <;> simp [derV, map_ofNat]

theorem trace_mulM (x : Vec3 R) : (g.mulM x).trace = g.mul g.derV x 2 := by
  rw [mul_two_apply]; simp [trace, Fin.sum_univ_three, mulM, derV]; ring

theorem nrm_sub_gen (r : R) : g.nrm (r • one - gen) = g.ev r := by
  simp [nrm, one, gen, ev]; ring

theorem gram_gen (s : Vec3 R) : g.gram (g.mul gen s) = g.gram s * g.comp := by
  rw [gram_mul, mulM_gen]

theorem gram_inj {s : Vec3 R} (hs : g.nrm s = 1) {x y : Vec3 R}
    (h : g.gram s *ᵥ x = g.gram s *ᵥ y) : x = y := by
  have := congrArg ((g.gram s).adjugate *ᵥ ·) h
  simpa only [mulVec_mulVec, adj_mul' ((g.det_gram s).trans hs), one_mulVec] using this

variable {g}

theorem mul_cof {r : R} (hr : g.ev r = 0) (x : Vec3 R) : g.mul x (g.cof r) = val r x • g.cof r := by
  unfold ev at hr
  ext i; fin_cases i
  · simp [mul_zero_apply, cof, val]
    linear_combination (-(x 1 + x 2 * r)) * hr
  · simp [mul_one_apply, cof, val]
    linear_combination (-x 2) * hr
  · simp [mul_two_apply, cof, val]; ring

theorem comp_cof {r : R} (hr : g.ev r = 0) : g.comp *ᵥ g.cof r = r • g.cof r := by
  have := mul_cof hr gen
  rwa [mul, mulM_gen, val_gen] at this

theorem eq_cof {r : R} {x : Vec3 R} (h : g.comp *ᵥ x = r • x) : x = x 2 • g.cof r := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [comp, mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
  ext i; fin_cases i
  · simp [cof]; linear_combination h1 + r * h2
  · simp [cof]; linear_combination h2
  · simp [cof]

theorem qf_cof {r : R} (hr : g.ev r = 0) (s : Vec3 R) :
    qf (g.gram s) (g.cof r) = -(val r s * g.der r) := by
  rw [qf_gram, mul_cof hr, val_cof, mul_smul_right, mul_cof hr]; simp [cof]; ring

end Cb

/-- `Y` carries the pair of forms attached to `s` to `(J, M)`. -/
structure Pr (g : Cb R) (s : Vec3 R) (Y M : Mat3 R) : Prop where
  nrm : g.nrm s = 1
  det : Y.det = 1
  form : pb Y (g.gram s) = J
  op : pb Y (g.gram (g.mul Cb.gen s)) = M

namespace Pr
variable {g : Cb R} {s : Vec3 R} {Y M : Mat3 R} (h : Pr g s Y M)
include h

theorem chi_eq (z : R) : chi M z = g.ev z := by
  rw [chi, ← h.form, ← h.op, ← pb_smul_right, ← pb_sub', det_pb', h.det, Cb.det_pencil,
    Cb.nrm_sub_gen, h.nrm]; ring

theorem symm : Mᵀ = M := by rw [← h.op]; exact Sg.pb_tr (g.gram_transpose _) _

theorem qf_J (v : Vec3 R) : qf J v = qf (g.gram s) (Y *ᵥ v) := by rw [← h.form, qf_pb']

theorem pull {E : Mat3 R} (hE : E.det = 1) (hJ : pb E J = J) : Pr g s (Y * E) (pb E M) :=
  ⟨h.nrm, by rw [det_mul, h.det, hE, one_mul], by rw [← pb_pb, h.form, hJ], by rw [← pb_pb, h.op]⟩

theorem comp_of_eig {r : R} {v : Vec3 R} (hv : M *ᵥ v = r • J *ᵥ v) :
    g.comp *ᵥ (Y *ᵥ v) = r • Y *ᵥ v := by
  rw [← h.form, ← h.op, pb_mv, pb_mv, ← mulVec_smul, Cb.gram_gen, ← mulVec_mulVec,
    ← mulVec_smul] at hv
  apply g.gram_inj h.nrm
  have c : ∀ w, Y.adjugateᵀ *ᵥ (Yᵀ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← transpose_mul, mul_adj' h.det, transpose_one, one_mulVec]
  have := congrArg (Y.adjugateᵀ *ᵥ ·) hv
  simpa only [c] using this

theorem eig_of_comp {r : R} {x : Vec3 R} (hx : g.comp *ᵥ x = r • x) :
    M *ᵥ (Y.adjugate *ᵥ x) = r • J *ᵥ (Y.adjugate *ᵥ x) := by
  rw [← h.form, ← h.op, pb_mv, pb_mv, mulVec_mulVec x, mul_adj' h.det, one_mulVec, Cb.gram_gen,
    ← mulVec_mulVec, hx, mulVec_smul, mulVec_smul]

theorem qf_adj (x : Vec3 R) : qf J (Y.adjugate *ᵥ x) = qf (g.gram s) x := by
  rw [h.qf_J, mulVec_mulVec, mul_adj' h.det, one_mulVec]

/-- The class read off an eigenvector. -/
theorem cls {r : R} (hr : g.ev r = 0) {v : Vec3 R} (hv : M *ᵥ v = r • J *ᵥ v) :
    ∃ k : R, -(g.der r * qf J v) = Cb.val r s * k ^ 2 := by
  refine ⟨(Y *ᵥ v) 2 * g.der r, ?_⟩
  rw [h.qf_J]
  conv_lhs => rw [Cb.eq_cof (h.comp_of_eig hv)]
  rw [qf_smul_v, Cb.qf_cof hr]; ring

end Pr
end Ring

/-- Integral data for a pair, with common denominator `n`. -/
structure Dat (g : Cb ℤ) where
  n : ℕ
  n0 : n ≠ 0
  S : Vec3 ℤ
  N : Mat3 ℤ
  M : Mat3 ℤ
  nrm : g.nrm S = (n : ℤ) ^ 3
  det : N.det = (n : ℤ) ^ 3
  form : pb N (g.gram S) = ((n : ℤ) ^ 3) • J
  op : pb N (g.gram (g.mul Cb.gen S)) = ((n : ℤ) ^ 3) • M

namespace Dat
variable {g : Cb ℤ} (D : Dat g) {K : Type*} [Field K]

/-- The element over `K`. -/
def sK (K : Type*) [Field K] : Vec3 K := (D.n : K)⁻¹ • vmap (zc K) D.S

/-- The coordinates over `K`. -/
def yK (K : Type*) [Field K] : Mat3 K := (D.n : K)⁻¹ • mmap (zc K) D.N

theorem pr (hn : (D.n : K) ≠ 0) : Pr (g.map (zc K)) (D.sK K) (D.yK K) (mmap (zc K) D.M) := by
  have e : ((D.n : K)⁻¹) ^ 2 * (D.n : K)⁻¹ * (D.n : K) ^ 3 = 1 := by field_simp
  have e' : ∀ A : Mat3 K, ((D.n : K)⁻¹) ^ 2 • (D.n : K)⁻¹ • ((D.n : K) ^ 3) • A = A := fun A => by
    rw [smul_smul, smul_smul, e, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sK, Cb.nrm_smul, Cb.nrm_map, D.nrm]; simp; field_simp
  · rw [yK, det_smul, det_mmap, D.det]; simp; field_simp
  · rw [sK, yK, Cb.gram_smul, pb_smul_left, pb_smul_right, Cb.gram_map, ← mmap_pb, D.form,
      mmap_smul, mmap_J]
    simpa using e' J
  · rw [sK, yK, Cb.mul_smul_right, Cb.gram_smul, pb_smul_left, pb_smul_right, ← Cb.gen_map (zc K),
      Cb.mul_map, Cb.gram_map, ← mmap_pb, D.op, mmap_smul]
    simpa using e' (mmap (zc K) D.M)

theorem val_sK (r : K) : Cb.val r (D.sK K) = (D.n : K)⁻¹ * Cb.val r (vmap (zc K) D.S) :=
  Cb.val_smul _ _ _

end Dat

end CountCover.En
end
