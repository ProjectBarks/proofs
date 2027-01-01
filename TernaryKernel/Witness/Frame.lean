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

public import Mathlib

/-!
# The frame at `v` (Lemma 3)

The identities behind Lemma 3 hold in any commutative ring. Write `π` for `v ^ k0`, let
`z₁ z₂ - 1 = π ^ 2 r ^ 2` and `ρ ^ 2 = z₁ z₂`. The matrix `g = [[z₁, π, 0], [π r², z₂, 0],
[0, 0, 1]]` is framed by the diagonal matrix `m = diag(z₁, r ρ, (z₁ r ρ)⁻¹)`, with eigenvalue
`λ = (ρ + π r) ^ 2`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace OrbitLib

open Matrix

/-- `3 × 3` matrices. -/
abbrev Mat3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

section Alg

variable {R : Type*} [CommRing R]

/-- The half-turn `c = diag(1, -1, -1)`. -/
def halfT : Mat3 R := diagonal ![1, -1, -1]

/-- The matrix whose columns are the second basis `f₁ + f₂, f₁ - f₂, f₃`. -/
def second : Mat3 R := !![1, 1, 0; 1, -1, 0; 0, 0, 1]

/-- The matrix of Lemma 3. -/
def gMat (z₁ z₂ π r : R) : Mat3 R := !![z₁, π, 0; π * r ^ 2, z₂, 0; 0, 0, 1]

/-- Its inverse. -/
def gInv (z₁ z₂ π r : R) : Mat3 R := !![z₂, -π, 0; -(π * r ^ 2), z₁, 0; 0, 0, 1]

/-- The commutator `t = g c g⁻¹ c⁻¹`. -/
def tMat (z₁ z₂ π r : R) : Mat3 R :=
  !![1 + 2 * (π ^ 2 * r ^ 2), 2 * z₁ * π, 0;
     2 * z₂ * (π * r ^ 2), 1 + 2 * (π ^ 2 * r ^ 2), 0;
     0, 0, 1]

/-- The eigenvalue `λ`. -/
def lam (π r ρ : R) : R := (ρ + π * r) ^ 2

/-- The inverse eigenvalue. -/
def lam' (π r ρ : R) : R := (ρ - π * r) ^ 2

/-- The columns `u₁, c u₁, u₃`. -/
def eig (z₁ e w : R) : Mat3 R := !![z₁, z₁, 0; e, -e, 0; 0, 0, w]

variable {z₁ z₂ π r ρ : R}

theorem det_gMat (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) : (gMat z₁ z₂ π r).det = 1 := by
  rw [det_fin_three]; simp [gMat]; linear_combination h

theorem gMat_mul_gInv (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) :
    gMat z₁ z₂ π r * gInv z₁ z₂ π r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, gInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem gInv_mul_gMat (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) :
    gInv z₁ z₂ π r * gMat z₁ z₂ π r = 1 :=
  mul_eq_one_comm.1 (gMat_mul_gInv h)

theorem tMat_eq (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) :
    gMat z₁ z₂ π r * halfT * gInv z₁ z₂ π r * halfT = tMat z₁ z₂ π r := by
  have : halfT * gInv z₁ z₂ π r * halfT = gMat z₂ z₁ π r := by
    ext i j
    rw [halfT, mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [gMat, gInv]
  rw [mul_assoc _ halfT, mul_assoc, this]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gMat, tMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem lam_mul_lam' (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) (hρ : ρ ^ 2 = z₁ * z₂) :
    lam π r ρ * lam' π r ρ = 1 := by
  unfold lam lam'
  linear_combination (ρ ^ 2 - π ^ 2 * r ^ 2 + 1) * (hρ + h)

theorem lam_sub_one (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) (hρ : ρ ^ 2 = z₁ * z₂) :
    lam π r ρ - 1 = π * (2 * r * (ρ + π * r)) := by
  unfold lam; linear_combination hρ + h

theorem diag_mul_second (z₁ e w : R) : diagonal ![z₁, e, w] * second = eig z₁ e w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [second, eig, diagonal_mul]

/-- `t` is `diag(λ, λ⁻¹, 1)` in the eigenbasis. -/
theorem tMat_mul_eig (h : z₁ * z₂ - 1 = π ^ 2 * r ^ 2) (hρ : ρ ^ 2 = z₁ * z₂) (w : R) :
    tMat z₁ z₂ π r * eig z₁ (r * ρ) w = eig z₁ (r * ρ) w * diagonal ![lam π r ρ, lam' π r ρ, 1] := by
  ext i j
  rw [mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [tMat, eig, lam, lam', Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
    | linear_combination (-z₁) * (hρ + h)
    | linear_combination (-(r * ρ)) * (hρ + h) - 2 * π * r ^ 2 * hρ
    | linear_combination (r * ρ) * (hρ + h) - 2 * π * r ^ 2 * hρ

/-- `s_g(d)` for `g` of Lemma 3, written in the first component. -/
def sMat (d d' : R) : Mat3 R := diagonal ![d', d', d ^ 2]

theorem sMat_mul_eig (d d' e w : R) :
    sMat d d' * eig z₁ e w = eig z₁ e w * sMat d d' := by
  ext i j
  rw [sMat, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [eig] <;> ring

theorem halfTurn_mul_eig (e w : R) :
    halfT * eig z₁ e w = eig z₁ e w * !![0, 1, 0; 1, 0, 0; 0, 0, -1] := by
  ext i j
  rw [halfT, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [eig, Matrix.mul_apply, Fin.sum_univ_three]

theorem halfTurn_comm_diag (a e w : R) :
    diagonal ![a, e, w] * halfT = halfT * diagonal ![a, e, w] := by
  rw [halfT, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- `g ≡ 1` modulo `π`. -/
theorem dvd_gMat_sub_one (h₁ : π ∣ z₁ - 1) (h₂ : π ∣ z₂ - 1) (i j : Fin 3) :
    π ∣ (gMat z₁ z₂ π r - 1) i j := by
  fin_cases i <;> fin_cases j <;> simp [gMat, h₁, h₂]

end Alg

/-! ## The statement over `ℤ_[v]` -/

section Padic

open Polynomial

variable {v : ℕ} [hv : Fact v.Prime]

theorem isUnit_iff_not_dvd (x : ℤ_[v]) : IsUnit x ↔ ¬ (v : ℤ_[v]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not]

theorem isUnit_two (hv2 : v ≠ 2) : IsUnit (2 : ℤ_[v]) := by
  rw [PadicInt.isUnit_iff]
  have : ‖((2 : ℕ) : ℚ_[v])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes hv.out Nat.prime_two).2 hv2)
  exact_mod_cast this

theorem isUnit_of_dvd_sub_one {x : ℤ_[v]} (h : (v : ℤ_[v]) ∣ x - 1) : IsUnit x := by
  rw [isUnit_iff_not_dvd]
  intro h'
  exact PadicInt.prime_p.not_dvd_one (by simpa using dvd_sub h' h)

theorem isUnit_add_of_dvd {x y : ℤ_[v]} (hx : IsUnit x) (hy : (v : ℤ_[v]) ∣ y) :
    IsUnit (x + y) := by
  rw [isUnit_iff_not_dvd] at hx ⊢
  exact fun h => hx ((dvd_add_left hy).1 h)

/-- A `1`-unit of `ℤ_[v]`, `v` odd, has a square root that is again a `1`-unit. -/
theorem exists_sqrt_one_unit (hv2 : v ≠ 2) {d : ℤ_[v]} (hd : (v : ℤ_[v]) ∣ d - 1) :
    ∃ ρ : ℤ_[v], ρ ^ 2 = d ∧ (v : ℤ_[v]) ∣ ρ - 1 := by
  let f : ℤ_[v][X] := X ^ 2 - C d
  have e1 : f.aeval (1 : ℤ_[v]) = 1 - d := by simp [f]
  have e2 : f.derivative.aeval (1 : ℤ_[v]) = 2 := by simp [f]; norm_num
  have h2 : ‖f.derivative.aeval (1 : ℤ_[v])‖ = 1 := by
    rw [e2]; exact PadicInt.isUnit_iff.1 (isUnit_two hv2)
  have hn : ‖f.aeval (1 : ℤ_[v])‖ < ‖f.derivative.aeval (1 : ℤ_[v])‖ ^ 2 := by
    rw [e1, h2, one_pow, PadicInt.norm_lt_one_iff_dvd]
    exact dvd_sub_comm.1 hd
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma hn
  rw [h2, PadicInt.norm_lt_one_iff_dvd] at hz1
  exact ⟨z, by simpa [f, sub_eq_zero] using hz, hz1⟩

/-- The set `Zv` of Section 3. -/
def InZv (k : ℕ) (z₁ z₂ : ℤ_[v]) : Prop :=
  (v : ℤ_[v]) ^ k ∣ z₁ - 1 ∧ (v : ℤ_[v]) ^ k ∣ z₂ - 1 ∧
    ∃ r : ℤ_[v], IsUnit r ∧ z₁ * z₂ - 1 = ((v : ℤ_[v]) ^ k) ^ 2 * r ^ 2

/-- **Lemma 3.** For `(z₁, z₂) ∈ Zv` the matrix `g = gMat z₁ z₂ (v ^ k) r` lies in
`SL₃(ℤ_[v])`, is `≡ 1` mod `v ^ k`, and its commutator `t = g c g⁻¹ c` is diagonalized by
`m = diag(z₁, e, w) ∈ SL₃(ℤ_[v])`, which commutes with `c`: in the second basis moved by `m`,
`t` is `diag(λ, λ⁻¹, 1)` with `ord_v (λ - 1) = k`, and `s_g(d)` is `diag(d⁻¹, d⁻¹, d²)`. -/
theorem exists_frame (hv2 : v ≠ 2) {k : ℕ} (hk : 1 ≤ k) {z₁ z₂ : ℤ_[v]} (hz : InZv k z₁ z₂) :
    ∃ r e w l l' : ℤ_[v],
      let π : ℤ_[v] := (v : ℤ_[v]) ^ k
      let m : Mat3 ℤ_[v] := diagonal ![z₁, e, w]
      let F : Mat3 ℤ_[v] := m * second
      z₁ * z₂ - 1 = π ^ 2 * r ^ 2 ∧ (gMat z₁ z₂ π r).det = 1 ∧
      (∀ i j, π ∣ (gMat z₁ z₂ π r - 1) i j) ∧
      gMat z₁ z₂ π r * gInv z₁ z₂ π r = 1 ∧
      gMat z₁ z₂ π r * halfT * gInv z₁ z₂ π r * halfT = tMat z₁ z₂ π r ∧
      m.det = 1 ∧ m * halfT = halfT * m ∧
      l * l' = 1 ∧ π ∣ l - 1 ∧ ¬ (v : ℤ_[v]) ^ (k + 1) ∣ l - 1 ∧
      tMat z₁ z₂ π r * F = F * diagonal ![l, l', 1] ∧
      ∀ d d' : ℤ_[v], sMat d d' * F = F * sMat d d' := by
  obtain ⟨h₁, h₂, r, hr, h⟩ := hz
  set π : ℤ_[v] := (v : ℤ_[v]) ^ k with hπdef
  have hπ : (v : ℤ_[v]) ∣ π := dvd_pow_self _ (by omega)
  have hprod : (v : ℤ_[v]) ∣ z₁ * z₂ - 1 := by
    rw [h]; exact dvd_mul_of_dvd_left (dvd_pow hπ two_ne_zero) _
  obtain ⟨ρ, hρ, hρ1⟩ := exists_sqrt_one_unit hv2 hprod
  have hu1 : IsUnit z₁ := isUnit_of_dvd_sub_one (hπ.trans h₁)
  have huρ : IsUnit ρ := isUnit_of_dvd_sub_one hρ1
  obtain ⟨w, hw⟩ := (hu1.mul (hr.mul huρ)).exists_right_inv
  have hfac : IsUnit (2 * r * (ρ + π * r)) :=
    ((isUnit_two hv2).mul hr).mul (isUnit_add_of_dvd huρ (dvd_mul_of_dvd_left hπ _))
  refine ⟨r, r * ρ, w, lam π r ρ, lam' π r ρ, h, det_gMat h, dvd_gMat_sub_one h₁ h₂,
    gMat_mul_gInv h, tMat_eq h, ?_, halfTurn_comm_diag _ _ _, lam_mul_lam' h hρ, ?_, ?_, ?_, ?_⟩
  · rw [det_diagonal, Fin.prod_univ_three]; exact hw
  · rw [lam_sub_one h hρ]; exact dvd_mul_right _ _
  · rw [lam_sub_one h hρ, hfac.dvd_mul_right, hπdef, pow_dvd_pow_iff PadicInt.prime_p.ne_zero
      PadicInt.prime_p.not_isUnit]
    omega
  · rw [diag_mul_second]; exact tMat_mul_eig h hρ w
  · intro d d'; rw [diag_mul_second]; exact sMat_mul_eig _ _ _ _

end Padic

end OrbitLib
