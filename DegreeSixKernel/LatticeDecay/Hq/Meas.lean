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
public import DegreeSixKernel.LatticeDecay.Hq.Low
public import DegreeSixKernel.LatticeDecay.Sh.Dbl
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The measure on a cocompact lattice in `SL₃(ℍ)` (Lemma 13 and the analytic part of
Proposition 15) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion Filter Topology LatticeDecay.Sh MeasureTheory Finset
open scoped Quaternion

noncomputable section
variable {Γ : Type} [Group Γ]

/-- **Lemma 13 with a lower bound.** For every radius `R` there is a family of nonnegative
measures on `Γ` that equidistributes in finite quotients and gives weight `≫ X⁻¹⁶` to every
point of `B d_X B`. -/
theorem exists_measure (Λ : Lat SLH Γ) (R : ℝ) :
    ∃ (μ : ℝ → Γ →₀ ℝ) (c : ℝ), 0 < c ∧ (∀ X γ, 0 ≤ μ X γ) ∧ Equidistributes μ ∧
      ∀ X : ℝ, 400 ≤ X → ∀ γ : Γ, ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R,
        Λ.ι γ = c₁ * dX X * c₂ → c / X ^ 16 ≤ μ X γ := by
  obtain ⟨r, c, hr, hc, h⟩ := exists_bump_X R
  have hA := int_plat_pos (G := SLH) hr
  have hk := Λ.kap_pos hA
  refine ⟨fun X ↦ Λ.mu (shiftX X) (cc_plat r), Λ.kap (plat r) * c, by positivity,
    fun X γ ↦ mul_nonneg hk.le (kavg_nonneg _ (plat_nonneg r) _),
    Λ.equidistributes shiftX (cc_plat r) (plat_nonneg r) hA shiftX_m,
    fun X hX γ c₁ h1 c₂ h2 e ↦ ?_⟩
  change _ ≤ Λ.kap (plat r) * kavg (shiftX X) (plat r) (Λ.ι γ)
  rw [e, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h X hX c₁ h1 c₂ h2) hk.le

/-! ### The line `diag(e^l, e^{-2l}, e^l)` -/

/-- The entries `(e^l, e^{-2l}, e^l)`. -/
def lv (l : ℝ) : Fin 3 → ℝ := ![Real.exp l, Real.exp (-2 * l), Real.exp l]

theorem isDg_lv (l : ℝ) : IsDg (dgm (lv l)) (lv l) :=
  isDg_dgm (by
    simp only [lv, Fin.prod_univ_three]
    simp [← Real.exp_add]; ring_nf)

theorem IsDg.mul {g g' : SLH} {d d' : Fin 3 → ℝ} (hg : IsDg g d) (hg' : IsDg g' d') :
    IsDg (g * g') fun i ↦ d i * d' i := by
  rw [IsDg, mt_mul, hg, hg', rdiag_mul]

theorem IsDg.eq {g g' : SLH} {d : Fin 3 → ℝ} (hg : IsDg g d) (hg' : IsDg g' d) : g = g' :=
  ext_mt (hg.trans hg'.symm)

/-- The line `l ↦ diag(e^l, e^{-2l}, e^l)`. -/
def line : Line SLH where
  toFun l := dgm (lv l.toAdd)
  map_one' := (isDg_lv 0).eq (by
    change (1 : MH) = rdiag _
    rw [← rdiag_one]; congr 1; funext i; fin_cases i <;> simp [lv])
  map_mul' l m := by
    refine (isDg_lv _).eq ?_
    convert (isDg_lv l.toAdd).mul (isDg_lv m.toAdd) using 1
    funext i; fin_cases i <;> simp [lv, ← Real.exp_add] ; ring_nf

theorem isDg_line (l : ℝ) : IsDg (line.at' l) (lv l) := isDg_lv l

/-- Elements whose middle diagonal entry, and that of the inverse, have norm one. -/
def unit0 : Set SLH := {k | ‖mt k 1 1‖ = 1 ∧ ‖mt k⁻¹ 1 1‖ = 1}

theorem lv_one (l : ℝ) : lv l 1 = Real.exp (-2 * l) := rfl

theorem line_proper : line.Proper unit0 := by
  intro B
  refine ⟨B + 1, fun l k hk hB hB' ↦ ?_⟩
  have e0 := ent_le (g := line.at' l * k) hB 1 1
  rw [(isDg_line l).mul_apply, norm_smul, hk.1, mul_one, lv_one,
    Real.norm_of_nonneg (Real.exp_pos _).le] at e0
  have e1 := ent_le (g := (line.at' l * k)⁻¹) hB' 1 1
  rw [_root_.mul_inv_rev, (isDg_line l).inv.apply_mul, norm_smul, hk.2, mul_one, lv_one,
    ← Real.exp_neg, Real.norm_of_nonneg (Real.exp_pos _).le] at e1
  have := Real.add_one_le_exp (-2 * l)
  have := Real.add_one_le_exp (-(-2 * l))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma 13 and the analytic part of Proposition 15.** There is an equidistributing family
of measures on `Γ` under which every double coset `H g H` of the shape `x₀ g₀ y₀`, with `g₀`
commuting with `line` and near `d_X`, and with stabilizer of period `ρ`, carries mass
`≫ ρ X⁻¹⁶`. -/
theorem exists_measure_dbl (Λ : Lat SLH Γ) (H : Subgroup Γ) (Z : Set SLH) (R₀ R₁ : ℝ)
    (hcov : Cocompact Λ H Z R₀) (K : Set SLH) (hK : K ⊆ unit0)
    (hKc : ∀ k ∈ K, ∀ l, k * line.at' l = line.at' l * k) :
    ∃ (μ : ℝ → Γ →₀ ℝ) (c : ℝ), 0 < c ∧ (∀ X γ, 0 ≤ μ X γ) ∧ Equidistributes μ ∧
      ∀ X : ℝ, 400 ≤ X → ∀ (g : Γ) (x₀ g₀ y₀ : SLH) (ρ : ℝ), 0 < ρ →
        Λ.ι g = x₀ * g₀ * y₀ → (∀ l, g₀ * line.at' l = line.at' l * g₀) →
        (∀ l, x₀ * line.at' l ∈ Z ∧ y₀⁻¹ * line.at' l ∈ Z) →
        (∃ c₁ ∈ ball R₁, ∃ c₂ ∈ ball R₁, g₀ = c₁ * dX X * c₂) →
        (∀ u ∈ H, g⁻¹ * u * g ∈ H → ∃ (n : ℤ), ∃ k ∈ K,
          Λ.ι u = x₀ * (line.at' (n * ρ) * k) * x₀⁻¹) →
        ∃ T : Finset Γ, (∀ x ∈ T, ∃ γ ∈ H, ∃ δ ∈ H, x = γ * g * δ) ∧
          c * ρ / X ^ 16 ≤ ∑ x ∈ T, μ X x := by
  obtain ⟨C, s, hs, hcount⟩ := dbl_count Λ H Z R₀ R₁ hcov line K
    (fun B ↦ (line_proper B).imp fun L hL l k hk ↦ hL l k (hK hk)) hKc
  obtain ⟨μ, c, hc, hμ, heq, hlow⟩ := exists_measure Λ C
  refine ⟨μ, c / s, by positivity, hμ, heq, fun X hX g x₀ g₀ y₀ ρ hρ hg hcomm hZ hnear hst ↦ ?_⟩
  obtain ⟨T, hT, hT'⟩ := hcount g x₀ g₀ y₀ (dX X) ρ hρ hg hcomm hZ hnear hst
  refine ⟨T, fun x hx ↦ (hT' x hx).1, ?_⟩
  have hX0 : 0 < X := by linarith
  calc c / s * ρ / X ^ 16 = ρ / s * (c / X ^ 16) := by ring
    _ ≤ T.card * (c / X ^ 16) := by gcongr
    _ ≤ _ := by
      simpa using card_nsmul_le_sum T (fun x ↦ μ X x) (c / X ^ 16) fun x hx ↦ by
        obtain ⟨-, c₁, h1, c₂, h2, e⟩ := hT' x hx
        exact hlow X hX x c₁ h1 c₂ h2 e

end

end LatticeDecay.Hq
end
