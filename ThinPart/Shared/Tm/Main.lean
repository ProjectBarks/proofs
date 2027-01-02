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

public import ThinPart.Shared.Tm.Unif
public import ThinPart.Shared.Tm.Ar

@[expose] public section

set_option linter.all false

/-!
# Bounds for a torus mass

Let `L/k` be Galois of degree at most `n` and let `m` be a mass on `Gal(L/k)`-lattices whose
value on `ℤ[Gal/H]` is within `Δ` of `log (h R)` of the fixed field of `H`. Then on every
stable lattice `Z` of rank at most `r`, `m.μ Z` is close to
`rk Z / 2 * log |disc k| + irk Z * log κ`, where `irk Z` is the rank of the invariants and
`log κ` is a common logarithmic residue, bounded above.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real NumberField OrbitGeom.Tor
open LieArith (dsc)
open IntermediateField (fixedField)
open scoped Classical

noncomputable section

/-- `m` is within `Δ` of `log (h R)` on the permutation lattices. -/
def Calib {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [IsGalois k L] (m : Mass (L ≃ₐ[k] L)) (Δ : ℝ) : Prop :=
  0 ≤ Δ ∧ ∀ H : Subgroup (L ≃ₐ[k] L), |m.μ (perm H) - lhr (fixedField H)| ≤ Δ

/-- **Two-sided bound for a calibrated mass.** -/
theorem exists_mass_cmp (hR : ResidueC) (n r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n → ∃ κ : ℝ,
      κ ≤ C * (finrank ℚ k + lrho k L) + ε * log (dsc k) ∧
      ∀ (m : Mass (L ≃ₐ[k] L)) (Δ : ℝ), Calib m Δ →
        ∀ {X : Type} [MulAction (L ≃ₐ[k] L) X] [Fintype X] (Z : AddSubgroup (X → ℤ)),
          Stb (L ≃ₐ[k] L) Z → rk Z ≤ r →
            |m.μ Z - (log (dsc k) / 2 * rk Z + κ * irk (L ≃ₐ[k] L) Z)| ≤
              C * (m.K + Δ) + C * (finrank ℚ k + lrho k L) + ε * log (dsc k) := by
  obtain ⟨A, hA, hctl⟩ := exists_ctl_unif n r
  set v := ε / (A + 1) with hv
  have hv0 : 0 < v := by positivity
  obtain ⟨C, hC, hcmp⟩ := exists_lhr_cmp hR n hv0
  refine ⟨A + (A + 1) * C, by positivity, fun k L _ _ _ _ _ _ hn => ?_⟩
  obtain ⟨hκ, hH⟩ := hcmp k L hn
  set κ := lres (fixedField (⊥ : Subgroup (L ≃ₐ[k] L)))
  set s : ℝ := finrank ℚ k + lrho k L with hs
  have hs0 : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) lrho_nonneg
  have l0 := log_dsc_nonneg k
  have ev : (A + 1) * v = ε := by rw [hv]; field_simp
  set E := C * s + v * log (dsc k) with hE
  have hE0 : 0 ≤ E := by positivity
  have e1 : (A + 1) * E + A * s = (A + (A + 1) * C) * s + ε * log (dsc k) := by
    rw [hE, ← ev]; ring
  have e2 : 0 ≤ A * s := by positivity
  have e3 : 0 ≤ A * E := by positivity
  refine ⟨κ, by linarith, fun m Δ ⟨hΔ, hm⟩ X _ _ Z hZ hr => ?_⟩
  have hcard : Fintype.card (L ≃ₐ[k] L) ≤ n := by
    rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have h := hctl _ hcard m (log (dsc k) / 2) κ (Δ + E) (by positivity) (fun H => by
    rw [tgt, rk_perm, irk_perm, Nat.cast_one, mul_one]
    exact (abs_sub_le _ _ _).trans (add_le_add (hm H) (hH H))) Z hZ hr
  have hK := m.K0
  have e4 : 0 ≤ (A + 1) * C * (m.K + Δ) := by positivity
  refine h.trans ?_
  linarith

/-- **Ready-made bounds.** A lower bound for anisotropic lattices and an upper bound for
all lattices. -/
theorem exists_mass_bounds (hR : ResidueC) (n r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n → ∀ (m : Mass (L ≃ₐ[k] L)) (Δ : ℝ), Calib m Δ →
        ∀ {X : Type} [MulAction (L ≃ₐ[k] L) X] [Fintype X] (Z : AddSubgroup (X → ℤ)),
          Stb (L ≃ₐ[k] L) Z → rk Z ≤ r →
            ((∀ z ∈ Z, (∀ g : L ≃ₐ[k] L, ga g z = z) → z = 0) →
              log (dsc k) / 2 * rk Z -
                (C * (m.K + Δ) + C * (finrank ℚ k + lrho k L) + ε * log (dsc k)) ≤ m.μ Z) ∧
            m.μ Z ≤ log (dsc k) / 2 * rk Z +
              (C * (m.K + Δ) + C * (finrank ℚ k + lrho k L) + ε * log (dsc k)) := by
  set v := ε / (r + 1) with hv
  have hv0 : 0 < v := by positivity
  obtain ⟨C, hC, h⟩ := exists_mass_cmp hR n r hv0
  refine ⟨(r + 1) * C, by positivity, fun k L _ _ _ _ _ _ hn m Δ hm X _ _ Z hZ hr => ?_⟩
  obtain ⟨κ, hκ, h⟩ := h k L hn
  obtain ⟨h1, h2⟩ := abs_le.1 (h m Δ hm Z hZ hr)
  have hK := m.K0
  have hΔ := hm.1
  set s : ℝ := finrank ℚ k + lrho k L with hs
  have hs0 : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) lrho_nonneg
  have l0 := log_dsc_nonneg k
  set E := C * s + v * log (dsc k) with hE
  have hE0 : 0 ≤ E := by positivity
  have ev : (r + 1) * v = ε := by rw [hv]; field_simp
  have e1 : (r + 1) * C * (m.K + Δ) + (r + 1) * C * s + ε * log (dsc k) =
      C * (m.K + Δ) + (r + 1) * E + r * (C * (m.K + Δ)) := by rw [hE, ← ev]; ring
  have e2 : 0 ≤ r * (C * (m.K + Δ)) := by positivity
  have e3 : 0 ≤ r * E := by positivity
  rw [e1]
  refine ⟨fun ha => ?_, ?_⟩
  · rw [irk_eq_zero hZ ha, Nat.cast_zero, mul_zero] at h1
    linarith
  · have hi : (irk (L ≃ₐ[k] L) Z : ℝ) ≤ r := Nat.cast_le.2 ((irk_le hZ).trans hr)
    have := mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg (irk (L ≃ₐ[k] L) Z) (α := ℝ))
    have := mul_le_mul_of_nonneg_right hi hE0
    linarith

end

end Shared.Tm
