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
public import TernaryKernel.Defs

/-!
# Imaginary quadratic fields and diagonalization of definite hermitian forms
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace OrbitLib

open TernaryKernel NumberField Matrix
open scoped ComplexConjugate

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem isQuad (hK : IsImagQuad K) : Algebra.IsQuadraticExtension ℚ K := ⟨hK.1⟩

theorem isCM (hK : IsImagQuad K) : IsCMField K :=
  have := isQuad hK
  have := hK.2
  IsCMField.ofCMExtension ℚ K

theorem existsUnique_conj (hK : IsImagQuad K) : ∃! σ : K ≃ₐ[ℚ] K, σ ≠ 1 := by
  have := isQuad hK
  have : Nat.card (K ≃ₐ[ℚ] K) = 2 := hK.1 ▸ IsGalois.card_aut_eq_finrank ℚ K
  rwa [Nat.card_eq_two_iff' 1] at this

theorem exists_conj (hK : IsImagQuad K) : ∃ σ : K ≃ₐ[ℚ] K, IsConj σ :=
  (existsUnique_conj hK).exists

variable {σ : K ≃ₐ[ℚ] K}

theorem aut_eq_or (hK : IsImagQuad K) (hσ : IsConj σ) (ρ : K ≃ₐ[ℚ] K) : ρ = 1 ∨ ρ = σ :=
  or_iff_not_imp_left.2 fun h => (existsUnique_conj hK).unique h hσ

theorem emb_conj (hK : IsImagQuad K) (hσ : IsConj σ) (φ : K →+* ℂ) (x : K) :
    φ (σ x) = conj (φ x) := by
  have := isCM hK
  let ρ : K ≃ₐ[ℚ] K := (IsCMField.complexConj K).restrictScalars ℚ
  have hρ : ρ ≠ 1 := fun h => IsCMField.complexConj_ne_one K
    (AlgEquiv.ext fun y => DFunLike.congr_fun h y)
  rw [← (aut_eq_or hK hσ ρ).resolve_left hρ]
  exact IsCMField.complexEmbedding_complexConj K φ x

theorem conj_conj (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) : σ (σ x) = x := by
  let φ : K →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [emb_conj hK hσ, emb_conj hK hσ, Complex.conj_conj]

theorem conj_eq_self_iff (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) :
    σ x = x ↔ ∃ r : ℚ, (r : K) = x := by
  have := isQuad hK
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (IsGalois.mem_bot_iff_fixed (F := ℚ) x).2 fun ρ => by
      rcases aut_eq_or hK hσ ρ with rfl | rfl
      exacts [rfl, h]
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩; simp

theorem exists_conj_ne (hσ : IsConj σ) : ∃ x, σ x ≠ x := by
  by_contra! h
  exact hσ (AlgEquiv.ext h)

theorem exists_trace (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) :
    ∃ r : ℚ, (r : K) = x + σ x :=
  (conj_eq_self_iff hK hσ _).1 (by rw [map_add, conj_conj hK hσ, add_comm])

theorem exists_norm (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) :
    ∃ r : ℚ, (r : K) = x * σ x :=
  (conj_eq_self_iff hK hσ _).1 (by rw [map_mul, conj_conj hK hσ, mul_comm])

theorem norm_pos (hK : IsImagQuad K) (hσ : IsConj σ) {x : K} (hx : x ≠ 0) {r : ℚ}
    (hr : (r : K) = x * σ x) : 0 < r := by
  let φ : K →+* ℂ := Classical.choice inferInstance
  have e := congrArg φ hr
  rw [map_mul, emb_conj hK hσ, Complex.mul_conj, map_ratCast] at e
  have e' : (r : ℝ) = Complex.normSq (φ x) := by exact_mod_cast e
  have : (0 : ℝ) < r := e' ▸ Complex.normSq_pos.2 ((map_ne_zero φ).2 hx)
  exact_mod_cast this

/-- `K = ℚ(ω)` with `ω² = -D`, `D` a positive integer. -/
theorem exists_gen (hK : IsImagQuad K) (hσ : IsConj σ) :
    ∃ (D : ℕ) (ω : K), 0 < D ∧ ω ^ 2 = -(D : K) ∧ σ ω = -ω ∧
      ∀ x : K, ∃ a b : ℚ, x = a + b * ω := by
  obtain ⟨x, hx⟩ := exists_conj_ne hσ
  obtain ⟨r, hr⟩ := exists_norm hK hσ (x - σ x)
  have hr0 := norm_pos hK hσ (sub_ne_zero.2 hx.symm) hr
  have hsq : (x - σ x) ^ 2 = -(r : K) := by
    rw [hr, map_sub, conj_conj hK hσ]; ring
  have hnum : 0 < r.num := Rat.num_pos.2 hr0
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hrn : (r : K) * r.den = n := by
    have : r * r.den = r.num := Rat.mul_den_eq_num r
    rw [hn] at this
    exact_mod_cast congrArg (Rat.cast : ℚ → K) this
  have hden : (r.den : K) ≠ 0 := by exact_mod_cast r.den_nz
  set ω : K := r.den * (x - σ x) with hω
  have hω0 : ω ≠ 0 := mul_ne_zero hden (sub_ne_zero.2 hx.symm)
  have hσω : σ ω = -ω := by rw [hω, map_mul, map_natCast, map_sub, conj_conj hK hσ]; ring
  refine ⟨n * r.den, ω, Nat.mul_pos (by omega) r.den_pos, ?_, hσω, fun y => ?_⟩
  · rw [hω]; push_cast; linear_combination (r.den : K) ^ 2 * hsq - r.den * hrn
  · obtain ⟨a, ha⟩ := exists_trace hK hσ y
    obtain ⟨b, hb⟩ := (conj_eq_self_iff hK hσ ((y - σ y) / ω)).1
      (by rw [map_div₀, map_sub, conj_conj hK hσ, hσω, div_neg, ← neg_div, neg_sub])
    refine ⟨a / 2, b / 2, ?_⟩
    push_cast
    rw [ha, hb]; field_simp; ring

/-! ### Diagonalization -/

/-- The form is hermitian. -/
def Herm (σ : K ≃ₐ[ℚ] K) (J : Mat K) : Prop := ∀ i j, J j i = σ (J i j)

theorem herm_swap {J : Mat K} (hJ : Herm σ J) (hσ : ∀ x, σ (σ x) = x) (x y : Fin 3 → K) :
    herm σ J y x = σ (herm σ J x y) := by
  have hJ' : ∀ i j, σ (J i j) = J j i := fun i j => (hJ i j).symm
  simp only [herm, dotProduct, mulVec, Fin.sum_univ_three, map_add, map_mul, hσ, hJ']
  ring

theorem herm_add_left (J : Mat K) (x x' y : Fin 3 → K) :
    herm σ J (x + x') y = herm σ J x y + herm σ J x' y := by
  simp [herm]

theorem herm_sub_left (J : Mat K) (x x' y : Fin 3 → K) :
    herm σ J (x - x') y = herm σ J x y - herm σ J x' y := by
  simp [herm]

theorem herm_smul_left (J : Mat K) (c : K) (x y : Fin 3 → K) :
    herm σ J (c • x) y = c * herm σ J x y := by
  simp [herm]

theorem herm_sub_right {J : Mat K} (hJ : Herm σ J) (hσ : ∀ x, σ (σ x) = x) (x y y' : Fin 3 → K) :
    herm σ J x (y - y') = herm σ J x y - herm σ J x y' := by
  rw [herm_swap hJ hσ, herm_sub_left, map_sub, ← herm_swap hJ hσ, ← herm_swap hJ hσ]

theorem herm_smul_right {J : Mat K} (hJ : Herm σ J) (hσ : ∀ x, σ (σ x) = x) (c : K) (x y : Fin 3 → K) :
    herm σ J x (c • y) = σ c * herm σ J x y := by
  rw [herm_swap hJ hσ, herm_smul_left, map_mul, ← herm_swap hJ hσ]

theorem gram_entry (J B : Mat K) (i j : Fin 3) :
    (Bᵀ * J * B.map (σ : K →+* K)) i j = herm σ J (fun k => B k i) (fun k => B k j) := by
  simp [herm, Matrix.mul_apply, dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- An orthogonal basis of an anisotropic ternary hermitian space. -/
theorem exists_orth {J : Mat K} (hJ : Herm σ J) (hσ : ∀ x, σ (σ x) = x)
    (han : ∀ x : Fin 3 → K, x ≠ 0 → herm σ J x x ≠ 0) :
    ∃ B : Mat K, IsUnit B.det ∧ Bᵀ * J * B.map (σ : K →+* K) =
      diagonal fun i => herm σ J (fun k => B k i) (fun k => B k i) := by
  let e₀ : Fin 3 → K := ![1, 0, 0]
  have h0 : herm σ J e₀ e₀ ≠ 0 := han _ fun h => by simpa [e₀] using congrFun h 0
  let f₁ : Fin 3 → K := ![0, 1, 0]
  let f₂ : Fin 3 → K := ![0, 0, 1]
  let e₁ := f₁ - (herm σ J f₁ e₀ / herm σ J e₀ e₀) • e₀
  have h10 : herm σ J e₁ e₀ = 0 := by
    simp only [e₁, herm_sub_left, herm_smul_left]; field_simp; ring
  have h01 : herm σ J e₀ e₁ = 0 := by rw [herm_swap hJ hσ, h10, map_zero]
  have e₁1 : e₁ 1 = 1 := by change (1 : K) - _ * 0 = 1; simp
  have e₁2 : e₁ 2 = 0 := by change (0 : K) - _ * 0 = 0; simp
  have h1 : herm σ J e₁ e₁ ≠ 0 := han _ fun h => by simpa [e₁1] using congrFun h 1
  let e₂ := f₂ - (herm σ J f₂ e₀ / herm σ J e₀ e₀) • e₀ - (herm σ J f₂ e₁ / herm σ J e₁ e₁) • e₁
  have h20 : herm σ J e₂ e₀ = 0 := by
    simp only [e₂, herm_sub_left, herm_smul_left, h10]; field_simp; ring
  have h21 : herm σ J e₂ e₁ = 0 := by
    simp only [e₂, herm_sub_left, herm_smul_left, h01]; field_simp; ring
  have h02 : herm σ J e₀ e₂ = 0 := by rw [herm_swap hJ hσ, h20, map_zero]
  have h12 : herm σ J e₁ e₂ = 0 := by rw [herm_swap hJ hσ, h21, map_zero]
  have e₂2 : e₂ 2 = 1 := by change (1 : K) - _ * 0 - _ * e₁ 2 = 1; simp [e₁2]
  let B : Mat K := Matrix.of fun k i => (![e₀, e₁, e₂] : Fin 3 → Fin 3 → K) i k
  have c0 : (fun k => B k 0) = e₀ := rfl
  have c1 : (fun k => B k 1) = e₁ := rfl
  have c2 : (fun k => B k 2) = e₂ := rfl
  refine ⟨B, ?_, ?_⟩
  · rw [det_fin_three]
    simp [B, e₁1, e₁2, e₂2, e₀]
  · ext i j
    rw [gram_entry]
    fin_cases i <;> fin_cases j <;> simp [c0, c1, c2, h10, h01, h20, h21, h02, h12]

theorem exists_scale {r : ℚ} (hr : 0 < r) :
    ∃ (n b : ℕ), 0 < n ∧ 0 < b ∧ (n : ℚ) ^ 2 * r = b := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hr).le
  have hm0 : 0 < m := by have := Rat.num_pos.2 hr; omega
  have := Rat.mul_den_eq_num r
  rw [hm] at this
  push_cast at this
  exact ⟨r.den, m * r.den, r.den_pos, Nat.mul_pos hm0 r.den_pos, by
    push_cast; linear_combination (r.den : ℚ) * this⟩

/-- Every definite ternary hermitian form over `K` is, up to a rational factor and a change
of basis, `⟨1, b₁, b₂⟩` with `b₁, b₂` positive integers. -/
theorem exists_diag {J : Mat K} (hJ : IsDefinite σ J) (hσ : ∀ x, σ (σ x) = x) :
    ∃ (B : Mat K) (r : ℚ) (b₁ b₂ : ℕ), r ≠ 0 ∧ 0 < b₁ ∧ 0 < b₂ ∧ IsUnit B.det ∧
      Bᵀ * J * B.map (σ : K →+* K) = (r : K) • diagonal ![1, (b₁ : K), (b₂ : K)] := by
  obtain ⟨hH, hdef⟩ := hJ
  have key : ∃ ε : ℚ, ε ≠ 0 ∧ ∀ x : Fin 3 → K, x ≠ 0 →
      ∃ r : ℚ, 0 < ε * r ∧ herm σ J x x = r := by
    rcases hdef with h | h
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · refine ⟨-1, by norm_num, fun x hx => ?_⟩
      obtain ⟨r, hr, e⟩ := h x hx
      exact ⟨r, by linarith, e⟩
  obtain ⟨ε, hε, key⟩ := key
  have han : ∀ x : Fin 3 → K, x ≠ 0 → herm σ J x x ≠ 0 := fun x hx => by
    obtain ⟨r, hr, e⟩ := key x hx
    rw [e]; exact_mod_cast right_ne_zero_of_mul hr.ne'
  obtain ⟨B, hB, hG⟩ := exists_orth hH hσ han
  have hcol : ∀ i, (fun k => B k i) ≠ 0 := fun i h =>
    hB.ne_zero (det_eq_zero_of_column_eq_zero i (congrFun h))
  obtain ⟨r₀, h0, e0⟩ := key _ (hcol 0)
  obtain ⟨r₁, h1, e1⟩ := key _ (hcol 1)
  obtain ⟨r₂, h2, e2⟩ := key _ (hcol 2)
  have pos : ∀ r, 0 < ε * r → 0 < r / r₀ := fun r hr => by
    rw [← mul_div_mul_left r r₀ hε]; exact div_pos hr h0
  obtain ⟨n₁, b₁, hn₁, hb₁, s1⟩ := exists_scale (pos r₁ h1)
  obtain ⟨n₂, b₂, hn₂, hb₂, s2⟩ := exists_scale (pos r₂ h2)
  have hr0 : r₀ ≠ 0 := right_ne_zero_of_mul h0.ne'
  have t1 : (n₁ : ℚ) * r₁ * n₁ = r₀ * b₁ := by rw [← s1]; field_simp
  have t2 : (n₂ : ℚ) * r₂ * n₂ = r₀ * b₂ := by rw [← s2]; field_simp
  let C : Mat K := diagonal ![1, (n₁ : K), (n₂ : K)]
  refine ⟨B * C, r₀, b₁, b₂, hr0, hb₁, hb₂, ?_, ?_⟩
  · rw [det_mul]; refine hB.mul ?_
    simp [C, Fin.prod_univ_three, hn₁.ne', hn₂.ne']
  · have hC : C.map (σ : K →+* K) = C := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C]
    calc (B * C)ᵀ * J * (B * C).map (σ : K →+* K)
        = Cᵀ * (Bᵀ * J * B.map (σ : K →+* K)) * C.map (σ : K →+* K) := by
          simp only [transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hG, hC]
        simp only [C, diagonal_transpose, diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          fin_cases i
          · simp [e0]
          · simp [e1]; exact_mod_cast congrArg (Rat.cast : ℚ → K) t1
          · simp [e2]; exact_mod_cast congrArg (Rat.cast : ℚ → K) t2
        · simp [hij]

end

end OrbitLib
