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

public import CubicKernel.Base
public import CubicKernel.Algebra.Diag

@[expose] public section

/-! # Discriminants of the fields of the family -/

set_option linter.all false

namespace CubicKernel.Arith.Sup

open NumberField Module Finset Real Filter CubicKernel.Defs CubicKernel.Core CubicKernel.Arith

noncomputable section

open scoped nonZeroDivisors

section Alg

variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_cub (φ : R →+* S) (a b c z : R) : φ (cub a b c z) = cub (φ a) (φ b) (φ c) (φ z) := by
  simp [cub]

theorem map_disc3 (φ : R →+* S) (a b c : R) : φ (disc3 a b c) = disc3 (φ a) (φ b) (φ c) := by
  simp [disc3, map_ofNat]

theorem cub_f (N : ℕ) (P Q : ℤ) (z : R) :
    cub ((fB N P : ℤ) : R) (fC N P Q) (-1) (1 + N * z) =
      (N : R) ^ 3 * cub ((gA N P Q : ℤ) : R) (gB N P Q) Q z := by
  simp only [cub, fB, fC, gA, gB]; push_cast; ring

theorem disc_f (N : ℕ) (P Q : ℤ) :
    disc3 (fB N P) (fC N P Q) (-1) = (N : ℤ) ^ 6 * disc3 (gA N P Q) (gB N P Q) Q := by
  simp only [disc3, fB, fC, gA, gB]; ring

theorem disc3_of_roots (x y z : R) :
    disc3 (-(x + y + z)) (x * y + x * z + y * z) (-(x * y * z)) = ((x - y) * (x - z) * (y - z)) ^ 2 := by
  simp only [disc3]; ring

end Alg

/-- In the region the discriminant of `f` is comparable to `X⁶`. -/
theorem disc_bounds {X b c : ℝ} (hX : 100 ≤ X) (h : InRegion X b c) :
    X ^ 6 ≤ disc3 b c (-1) ∧ disc3 b c (-1) ≤ 100 * X ^ 6 := by
  obtain ⟨hb, hc⟩ := h
  rw [abs_le] at hb hc
  have hX0 : 0 < X := by linarith
  obtain ⟨β, rfl⟩ : ∃ β, b = β * X := ⟨b / X, by field_simp⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, c = γ * X ^ 2 := ⟨c / X ^ 2, by field_simp⟩
  have b1 : 3.97 ≤ β := le_of_mul_le_mul_right (by linarith) hX0
  have b2 : β ≤ 4.03 := le_of_mul_le_mul_right (by linarith) hX0
  have hX2 : 0 < X ^ 2 := by positivity
  have c1 : 2.97 ≤ γ := le_of_mul_le_mul_right (by linarith) hX2
  have c2 : γ ≤ 3.03 := le_of_mul_le_mul_right (by linarith) hX2
  have hβ0 : 0 ≤ β := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have B1 : (15.7 : ℝ) ≤ β ^ 2 := by nlinarith
  have B2 : β ^ 2 ≤ 16.3 := by nlinarith
  have G1 : (8.8 : ℝ) ≤ γ ^ 2 := by nlinarith
  have G2 : γ ^ 2 ≤ 9.2 := by nlinarith
  have M1 : 8.8 * 3.5 ≤ γ ^ 2 * (β ^ 2 - 4 * γ) :=
    mul_le_mul G1 (by linarith) (by norm_num) (by positivity)
  have M2 : γ ^ 2 * (β ^ 2 - 4 * γ) ≤ 9.2 * 4.5 :=
    mul_le_mul G2 (by linarith) (by linarith) (by norm_num)
  have L1 : -18 * β * γ + 4 * β ^ 3 ≥ 0 := by
    have : 0 ≤ β * (4 * β ^ 2 - 18 * γ) := mul_nonneg hβ0 (by linarith)
    nlinarith
  have L2 : -18 * β * γ + 4 * β ^ 3 ≤ 300 := by
    have : β * (4 * β ^ 2 - 18 * γ) ≤ 4.03 * 13 :=
      mul_le_mul b2 (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hX3 : (1000000 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; exact this
  have e : disc3 (β * X) (γ * X ^ 2) (-1) = γ ^ 2 * (β ^ 2 - 4 * γ) * X ^ 6 +
      (-18 * β * γ + 4 * β ^ 3) * X ^ 3 - 27 := by simp only [disc3]; ring
  have e6 : X ^ 6 = X ^ 3 * X ^ 3 := by ring
  rw [e, e6]
  generalize γ ^ 2 * (β ^ 2 - 4 * γ) = m at *
  generalize -18 * β * γ + 4 * β ^ 3 = l at *
  generalize X ^ 3 = Y at *
  have hY : 0 ≤ Y := by linarith
  have p1 := mul_le_mul_of_nonneg_right M1 (mul_nonneg hY hY)
  have p2 := mul_le_mul_of_nonneg_right M2 (mul_nonneg hY hY)
  have p3 := mul_nonneg L1 hY
  have p4 := mul_le_mul_of_nonneg_right L2 hY
  have p5 := mul_le_mul_of_nonneg_right hX3 hY
  constructor <;> linarith

section Fld

variable {L : Type} [Field L] [NumberField L]

theorem cub_coe {a b c : ℤ} {u : 𝓞 L} (h : cub (a : 𝓞 L) b c u = 0) :
    cub (a : L) b c (u : L) = 0 := by
  simpa [map_cub] using congrArg (algebraMap (𝓞 L) L) h

/-- The discriminant of a monogenic cubic field. -/
theorem discr_eq {a b c : ℤ} {u : 𝓞 L} (h3 : finrank ℚ L = 3) (hu : cub (a : 𝓞 L) b c u = 0)
    (hspan : ∀ y : 𝓞 L, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2) :
    discr L = disc3 a b c := by
  let w : Fin 3 → 𝓞 L := ![1, u, u ^ 2]
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := fun y _ => by
    obtain ⟨i, j, k, rfl⟩ := hspan y
    have hm : ∀ i, w i ∈ Submodule.span ℤ (Set.range w) := fun i =>
      Submodule.subset_span ⟨i, rfl⟩
    have := add_mem (add_mem (zsmul_mem (hm 0) i) (zsmul_mem (hm 1) j)) (zsmul_mem (hm 2) k)
    simpa [w] using this
  let B := basisOfTopLeSpanOfCardEqFinrank w hsp (by rw [RingOfIntegers.rank, h3]; rfl)
  have hB : ⇑B = w := coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  let B' := B.localizationLocalization ℚ ℤ⁰ L
  have hB' : ∀ i, B' i = (w i : L) := fun i => by
    simp only [B', Basis.localizationLocalization_apply, hB]
  have hd : (discr L : ℚ) = Algebra.discr ℚ B' := by
    rw [Algebra.discr_localizationLocalization, discr_eq_discr L B]; rfl

  let e : Fin 3 ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, h3]; rfl)
  have hdet := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (b := ⇑B') e
  have hent : ∀ i j, Algebra.embeddingsMatrixReindex ℚ ℂ B' e i j = e j (w i : L) := fun i j => by
    rw [← hB']; rfl
  have hroot : ∀ j, cub (a : ℂ) b c (e j u) = 0 := fun j => by
    simpa [cub] using congrArg (e j) (cub_coe hu)
  have hx := hroot 0
  have hy := hroot 1
  have hz := hroot 2
  rw [Matrix.det_fin_three] at hdet
  simp only [hent] at hdet
  simp [w] at hdet
  generalize e 0 u = x at hdet hx
  generalize e 1 u = y at hdet hy
  generalize e 2 u = z at hdet hz
  have hdet' : ((discr L : ℤ) : ℂ) = ((x - y) * (x - z) * (y - z)) ^ 2 := by
    rw [show ((discr L : ℤ) : ℂ) = ((discr L : ℚ) : ℂ) by simp, hd, hdet]; ring
  have hne' : (x - y) * (x - z) * (y - z) ≠ 0 := fun h => by
    rw [h] at hdet'; exact discr_ne_zero L (by simpa using hdet')
  simp only [ne_eq, mul_eq_zero, not_or, sub_eq_zero] at hne'
  obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hne'
  obtain ⟨ha, hb, hc⟩ := vieta hxy hxz hyz hx hy hz
  have : ((discr L : ℤ) : ℂ) = ((disc3 a b c : ℤ) : ℂ) := by
    rw [hdet', ← disc3_of_roots, ← ha, ← hb, ← hc]
    exact (map_disc3 (Int.castRingHom ℂ) a b c).symm
  exact_mod_cast this

end Fld

end

end CubicKernel.Arith.Sup
