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
public import DegreeSixKernel.LatticeDecay.Sh.Low
public import DegreeSixKernel.LatticeDecay.Sh.Equi
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Counting elements of a double coset near a reference element -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LatticeDecay.Sh

noncomputable section
open MeasureTheory Filter Topology Finset

variable {G : Type} [Amb G] {Γ : Type} [Group Γ]

/-- `H` moves every point of `Z` into the ball of radius `R`. -/
def Cocompact (Λ : Lat G Γ) (H : Subgroup Γ) (Z : Set G) (R : ℝ) : Prop :=
  ∀ z ∈ Z, ∃ γ ∈ H, Λ.ι γ * z ∈ ball R

/-- A one-parameter subgroup of `G`. -/
abbrev Line (G : Type) [Group G] := Multiplicative ℝ →* G

/-- The point at time `l`. -/
abbrev Line.at' (A : Line G) (l : ℝ) : G := A (.ofAdd l)

theorem Line.at_add (A : Line G) (l m : ℝ) : A.at' (l + m) = A.at' l * A.at' m :=
  map_mul A (.ofAdd l) (.ofAdd m)

theorem Line.at_neg (A : Line G) (l : ℝ) : A.at' (-l) = (A.at' l)⁻¹ := map_inv A (.ofAdd l)

/-- The line `A` is proper: bounded products `A l * k` with `k ∈ K` have bounded `l`. -/
def Line.Proper (A : Line G) (K : Set G) : Prop :=
  ∀ B : ℝ, ∃ L : ℝ, ∀ l, ∀ k ∈ K, A.at' l * k ∈ ball B →
    (A.at' l * k)⁻¹ ∈ ball B → |l| ≤ L

theorem eq_of_close {i j : ℕ} {n : ℤ} {s L ρ : ℝ} (hs : 2 * L < s) (hs0 : 0 < s)
    (hρ : 0 < ρ) (hi : i = 0 ∨ (i + 1) * s ≤ ρ) (hj : j = 0 ∨ (j + 1) * s ≤ ρ)
    (h : |(i : ℝ) * s - j * s + n * ρ| ≤ L) : i = j := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hi0 : (0 : ℝ) ≤ i * s := by positivity
  have hj0 : (0 : ℝ) ≤ j * s := by positivity
  by_cases hij : i = j
  · exact hij
  exfalso
  have hd : (i : ℝ) * s - j * s ≤ ρ - s ∧ (j : ℝ) * s - i * s ≤ ρ - s := by
    rcases hi with rfl | hi <;> rcases hj with rfl | hj <;> simp at * <;> constructor <;> linarith
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    nlinarith
  · simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
    rcases lt_or_gt_of_ne hij with hij | hij
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      nlinarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
      nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

/-- **Double coset count.** Let `ι g = x₀ g₀ y₀` with `g₀` commuting with the line `A` and
lying in `B D B`, and suppose the stabilizer of the double coset acts through `A (n ρ) k`.
Then the double coset `H g H` has at least `ρ / s` distinct elements near `D`. -/
theorem dbl_count (Λ : Lat G Γ) (H : Subgroup Γ) (Z : Set G) (R₀ R₁ : ℝ)
    (hcov : Cocompact Λ H Z R₀) (A : Line G) (K : Set G) (hA : A.Proper K)
    (hK : ∀ k ∈ K, ∀ l, k * A.at' l = A.at' l * k) :
    ∃ C s : ℝ, 0 < s ∧ ∀ (g : Γ) (x₀ g₀ y₀ D : G) (ρ : ℝ), 0 < ρ →
      Λ.ι g = x₀ * g₀ * y₀ → (∀ l, g₀ * A.at' l = A.at' l * g₀) →
      (∀ l, x₀ * A.at' l ∈ Z ∧ y₀⁻¹ * A.at' l ∈ Z) →
      (∃ c₁ ∈ ball R₁, ∃ c₂ ∈ ball R₁, g₀ = c₁ * D * c₂) →
      (∀ u ∈ H, g⁻¹ * u * g ∈ H → ∃ (n : ℤ), ∃ k ∈ K,
        Λ.ι u = x₀ * (A.at' (n * ρ) * k) * x₀⁻¹) →
      ∃ T : Finset Γ, ρ / s ≤ T.card ∧
        ∀ x ∈ T, (∃ γ ∈ H, ∃ δ ∈ H, x = γ * g * δ) ∧
          ∃ c₁ ∈ ball C, ∃ c₂ ∈ ball C, Λ.ι x = c₁ * D * c₂ := by
  classical
  obtain ⟨C₁, h1⟩ := exists_ball_inv (G := G) R₀
  obtain ⟨C₂, h2⟩ := exists_ball_mul (G := G) R₀ R₁
  obtain ⟨C₃, h3⟩ := exists_ball_mul (G := G) R₁ C₁
  obtain ⟨B, hB⟩ := exists_ball_mul (G := G) C₁ R₀
  obtain ⟨B', hB'⟩ := exists_ball_inv (G := G) B
  obtain ⟨L, hL⟩ := hA (max B B')
  set s := 2 * max L 0 + 1 with hs
  have hs0 : 0 < s := by have := le_max_right L 0; linarith
  have hsL : 2 * L < s := by have := le_max_left L 0; linarith
  refine ⟨max C₂ C₃, 2 * s, by positivity, fun g x₀ g₀ y₀ D ρ hρ hg hcomm hZ ⟨d₁, hd₁, d₂, hd₂, hg₀⟩ hstab ↦ ?_⟩
  choose γ hγH hγ using fun l : ℝ ↦ hcov _ (hZ l).1
  choose δ hδH hδ using fun l : ℝ ↦ hcov _ (hZ l).2
  let t : ℕ → ℝ := fun i ↦ i * s
  let N : ℕ := max 1 ⌊ρ / s⌋₊
  have hN : ∀ i < N, i = 0 ∨ ((i : ℝ) + 1) * s ≤ ρ := fun i hi ↦ by
    rcases lt_max_iff.1 hi with h | h
    · left; omega
    · right
      exact (le_div_iff₀ hs0).1 ((Nat.le_floor_iff (by positivity)).1 h |> fun h ↦ by
        exact_mod_cast h)
  let f : ℕ → Γ := fun i ↦ γ (t i) * g * (δ (t i))⁻¹
  have hinj : Set.InjOn f (range N) := by
    intro i hi j hj heq
    have heq' : γ (t i) * g * (δ (t i))⁻¹ = γ (t j) * g * (δ (t j))⁻¹ := heq
    set u := (γ (t j))⁻¹ * γ (t i) with hu
    have hu2 : g⁻¹ * u * g = (δ (t j))⁻¹ * δ (t i) := by
      calc g⁻¹ * u * g = g⁻¹ * (γ (t j))⁻¹ * (γ (t i) * g * (δ (t i))⁻¹) * δ (t i) := by
            rw [hu]; group
        _ = _ := by rw [heq']; group
    obtain ⟨n, k, hk, huk⟩ := hstab u (mul_mem (inv_mem (hγH _)) (hγH _))
      (hu2 ▸ mul_mem (inv_mem (hδH _)) (hδH _))
    have hdiff : (Λ.ι (γ (t j)) * (x₀ * A.at' (t j)))⁻¹ * (Λ.ι (γ (t i)) * (x₀ * A.at' (t i))) =
        A.at' (t i - t j + n * ρ) * k := by
      calc _ = (x₀ * A.at' (t j))⁻¹ * Λ.ι u * (x₀ * A.at' (t i)) := by
            rw [hu, map_mul, map_inv]; group
        _ = A.at' (-t j) * A.at' (n * ρ) * (k * A.at' (t i)) := by
            rw [huk, Line.at_neg]; group
        _ = _ := by
            rw [hK k hk, ← mul_assoc, ← Line.at_add, ← Line.at_add]; congr 2; ring
    exact eq_of_close hsL hs0 hρ (hN i (mem_range.1 hi)) (hN j (mem_range.1 hj))
      (hL _ k hk (hdiff ▸ ball_mono (hB _ (h1 _ (hγ (t j))) _ (hγ (t i))) (le_max_left _ _))
        (hdiff ▸ ball_mono (hB' _ (hB _ (h1 _ (hγ (t j))) _ (hγ (t i)))) (le_max_right _ _)))
  refine ⟨(range N).image f, ?_, fun x hx ↦ ?_⟩
  · rw [card_image_of_injOn hinj, card_range, div_le_iff₀ (by positivity)]
    have a1 : (1 : ℝ) ≤ N := by exact_mod_cast le_max_left 1 _
    have a2 : (⌊ρ / s⌋₊ : ℝ) ≤ N := by exact_mod_cast le_max_right 1 _
    have a3 := (div_lt_iff₀ hs0).1 (Nat.lt_floor_add_one (ρ / s))
    nlinarith
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    refine ⟨⟨_, hγH _, _, inv_mem (hδH _), rfl⟩, _, ball_mono (h2 _ (hγ (t i)) _ hd₁)
      (le_max_left _ _), _, ball_mono (h3 _ hd₂ _ (h1 _ (hδ (t i)))) (le_max_right _ _), ?_⟩
    have e : Λ.ι (f i) = Λ.ι (γ (t i)) * x₀ * (A.at' (t i) * g₀) *
        (Λ.ι (δ (t i)) * (y₀⁻¹ * A.at' (t i)))⁻¹ := by
      simp only [f, map_mul, map_inv, hg]
      rw [← hcomm]; group
    rw [e, hg₀]; group

/-- Lower bound for the mass of a set containing many points of weight at least `w`. -/
theorem le_mass_of_card (μ : Γ →₀ ℝ) (hμ : ∀ g, 0 ≤ μ g) {S : Set Γ} (T : Finset Γ)
    (hT : ∀ g ∈ T, g ∈ S) {w : ℝ} (hw : ∀ g ∈ T, w ≤ μ g) : T.card * w ≤ mass μ S :=
  le_trans (by simpa using card_nsmul_le_sum T (fun g ↦ μ g) w hw) (sum_le_mass μ hμ T hT)

end

end LatticeDecay.Sh
end
