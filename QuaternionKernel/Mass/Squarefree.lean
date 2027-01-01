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
public import QuaternionKernel.Mass.Box

/-!
# Elements generating squarefree ideals, and the exceptional field

If `(F)` is squarefree and `y² F` is integral, then `y` is integral. Consequently two such
`F`, `F'` in the same square class differ by a unit, and only boundedly many points of a box
give the same field.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain WithZero Module

variable {K : Type*} [Field K] [NumberField K]

/-- `(F)` is a squarefree ideal: no square of a prime divides `F`. -/
def SqFree (F : 𝓞 K) : Prop := ∀ v : HeightOneSpectrum (𝓞 K), F ∉ v.asIdeal ^ 2

theorem SqFree.ne_zero {F : 𝓞 K} (h : SqFree F) (v : HeightOneSpectrum (𝓞 K)) : F ≠ 0 := by
  rintro rfl; exact h v (zero_mem _)

theorem SqFree.of_squarefree {F : 𝓞 K} (h : Squarefree (Ideal.span {F})) : SqFree F := by
  intro v hv
  rw [sq] at hv
  exact v.prime.not_isUnit (h _ (Ideal.dvd_span_singleton.2 hv))

/-- If `(F) = q₀ e` with `q₀` and `e` squarefree and coprime, then `(F)` is squarefree. -/
theorem SqFree.of_mul {F : 𝓞 K} {I J : Ideal (𝓞 K)} (h : Ideal.span {F} = I * J)
    (hI : Squarefree I) (hJ : Squarefree J) (hc : IsCoprime I J) : SqFree F :=
  SqFree.of_squarefree (h ▸ (squarefree_mul_iff.2 ⟨hc.isRelPrime, hI, hJ⟩))

/-- If `(F)` is squarefree and `y² F` is integral, then `y` is integral. -/
theorem SqFree.mem_of_sq_mul {F : 𝓞 K} (h : SqFree F) {y : K}
    (hy : IsIntegral ℤ (y ^ 2 * (F : K))) : IsIntegral ℤ y := by
  obtain ⟨r, hr⟩ : y ∈ (algebraMap (𝓞 K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K y fun v => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hF0 := h.ne_zero v
    have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
    have h1 : v.valuation K (y ^ 2 * (F : K)) ≤ 1 := v.valuation_le_one (⟨_, hy⟩ : 𝓞 K)
    have h2 : ¬ v.valuation K (F : K) ≤ exp (-((2 : ℕ) : ℤ)) := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
      exact h v
    have hyv : v.valuation K y ≠ 0 := by simpa using hy0
    have hFv : v.valuation K (F : K) ≠ 0 := by simpa using hF0
    rw [map_mul, map_pow] at h1
    rw [← exp_log hyv] at h1 hlt
    rw [← exp_log hFv] at h1 h2
    simp only [← exp_nsmul, ← exp_add, ← exp_zero, exp_le_exp, exp_lt_exp, nsmul_eq_mul] at *
    push_cast at *
    omega
  rw [← hr]; exact r.2

/-- If `(F)` is squarefree and `F'` lies in the square class of `F`, then `F' = u² F` with
`u` integral. -/
theorem SqFree.exists_unit {F F' : 𝓞 K} (h : SqFree F) (hF : F ≠ 0)
    (hs : IsSquare ((F : K) * F')) : ∃ u : 𝓞 K, (F' : K) = (u : K) ^ 2 * F := by
  obtain ⟨r, hr⟩ := hs
  have hF' : (F : K) ≠ 0 := by simpa using hF
  have e : (F' : K) = (r / F) ^ 2 * F := by field_simp; linear_combination hr
  have hi : IsIntegral ℤ (r / F) := h.mem_of_sq_mul (by rw [← e]; exact F'.2)
  exact ⟨⟨_, hi⟩, e⟩

/-- The number of algebraic integers of `K` with all conjugates at most `4`. -/
noncomputable def smallInts (K : Type*) [Field K] [NumberField K] : ℕ :=
  (Embeddings.finite_of_norm_le K ℂ 4).toFinset.card

/-- At most two points give one value of `F`. -/
theorem Box.card_fiber_le [DecidableEq K] (B : Box K) (Z : Finset K) (f : K) :
    (Z.filter fun z => B.F z = f).card ≤ 2 := by
  by_cases hne : (Z.filter fun z => B.F z = f).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    rw [Finset.mem_filter] at hz₀
    refine (Finset.card_le_card (t := {z₀, -B.ga - z₀}) fun z hz => ?_).trans
      Finset.card_le_two
    rw [Finset.mem_filter] at hz
    have e := hz.2.trans hz₀.2.symm
    have := B.c_ne
    simp only [Box.F, Box.h] at e
    have : (z - z₀) * (z - (-B.ga - z₀)) = 0 := by
      unfold Box.ga; field_simp; linear_combination e
    simpa [sub_eq_zero] using this
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

open Classical in
/-- **Discarding the exceptional field.** For any `e ≠ 0`, the number of points of a box with
`(F z)` squarefree and `F z * e` a square is bounded in terms of `K` alone. -/
theorem Box.card_same_class_le {ι : Type*} (B : Box K) (Z : Finset ι) (pt : ι → K)
    (F : ι → 𝓞 K) (hinj : Set.InjOn pt Z) (hF : ∀ z ∈ Z, (F z : K) = B.F (pt z))
    (hZ : ∀ z ∈ Z, B.Mem (pt z)) (hsq : ∀ z ∈ Z, SqFree (F z)) {e : K} (he : e ≠ 0) :
    (Z.filter fun z => IsSquare (B.F (pt z) * e)).card ≤ 2 * smallInts K := by
  set W := Z.filter fun z => IsSquare (B.F (pt z) * e) with hW
  have hWZ : ∀ z ∈ W, z ∈ Z := fun z hz => (Finset.mem_filter.1 hz).1
  have hWe : ∀ z ∈ W, IsSquare (B.F (pt z) * e) := fun z hz => (Finset.mem_filter.1 hz).2
  rcases W.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · simp [h0]
  have hF0 : B.F (pt z₀) ≠ 0 := (hZ _ (hWZ _ hz₀)).F_ne
  have key : ∀ z ∈ W, ∃ u : K, B.F (pt z) = u ^ 2 * B.F (pt z₀) ∧
      u ∈ (Embeddings.finite_of_norm_le K ℂ 4).toFinset := by
    intro z hz
    have hs : IsSquare ((F z₀ : K) * F z) := by
      rw [hF _ (hWZ _ hz₀), hF _ (hWZ _ hz)]
      obtain ⟨r, hr⟩ := hWe z₀ hz₀
      obtain ⟨s, hs⟩ := hWe z hz
      refine ⟨r * s / e, ?_⟩
      field_simp
      linear_combination (B.F (pt z) * e) * hr + r * r * hs
    have hne : F z₀ ≠ 0 := fun h => hF0 (by rw [← hF _ (hWZ _ hz₀), h]; simp)
    obtain ⟨u, hu⟩ := (hsq _ (hWZ _ hz₀)).exists_unit hne hs
    rw [hF _ (hWZ _ hz₀), hF _ (hWZ _ hz)] at hu
    refine ⟨u, hu, ?_⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨u.2, (InfinitePlace.le_iff_le _ _).1 fun w => ?_⟩
    have h1 := (hZ _ (hWZ _ hz₀)).ratio_le (hZ _ (hWZ _ hz)) w
    rw [hu, map_mul, map_pow] at h1
    have h2 := le_of_mul_le_mul_right h1 (InfinitePlace.pos_iff.2 hF0)
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  choose! u hu hus using key
  refine Finset.card_le_mul_card_image_of_maps_to (f := u) hus 2 fun a _ => ?_
  rcases (W.filter fun z => u z = a).eq_empty_or_nonempty with h0 | ⟨z₁, hz₁⟩
  · simp [h0]
  rw [Finset.mem_filter] at hz₁
  refine le_trans ?_ (B.card_fiber_le (W.image pt) (B.F (pt z₁)))
  refine Finset.card_le_card_of_injOn pt (fun z hz => ?_)
    (hinj.mono fun z hz => hWZ z (Finset.mem_filter.1 hz).1)
  rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
  refine ⟨Finset.mem_image_of_mem _ hz.1, ?_⟩
  rw [hu _ hz.1, hu _ hz₁.1, hz.2, hz₁.2]

end QuaternionKernel.Mass
