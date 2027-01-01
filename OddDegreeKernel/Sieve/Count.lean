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

public import OddDegreeKernel.Inputs

/-! The lower bound for the number of detected members. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart

open Inputs Filter Finset

theorem count : Inputs.Contract.Count := by
  classical
  intro n _ ⟨η₀, hη₀, hs⟩ ⟨η₂, hη₂, hb⟩ η₁ hη₁
  set η := min η₁ (min η₀ η₂)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₀ hη₂)
  obtain ⟨c₁, hc₁, hs⟩ := hs η hη ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨C₀, θ, hθ0, hθ1, hb⟩ := hb η hη ((min_le_right _ _).trans (min_le_right _ _))
  have ht : Tendsto (fun m : ℕ => C₀ * θ ^ m) atTop (nhds (C₀ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul C₀
  rw [mul_zero] at ht
  obtain ⟨m, hm, hm1⟩ := ((ht.eventually_le_const (half_pos hc₁)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨η, m, hη, min_le_left _ _, hm1, fun R hR => ?_⟩
  obtain ⟨F, hF⟩ := hs R
  have hv : 0 < F.vol := by
    have := Nat.pos_of_ne_zero F.fits.1
    have : 0 < ∏ p ∈ F.N.primeFactors, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    unfold Fam.vol; positivity
  refine ⟨F.N, c₁ / 2 * F.vol, F.fits, by positivity, ?_⟩
  filter_upwards [hF, hb R F, eventually_ge_atTop 0] with X ⟨S, hS, hmem⟩ hbad hX
  refine ⟨S.filter (Detected R), ?_, fun g hg => ?_⟩
  · have h1 := hbad (S.filter fun g => ¬ Detected R g) fun g hg => by
      obtain ⟨h, h'⟩ := mem_filter.1 hg
      exact ⟨(hmem g h).1, (hmem g h).2, h'⟩
    rw [hR] at h1
    have h2 : ((S.filter (Detected R)).card : ℝ) + (S.filter fun g => ¬ Detected R g).card =
        S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) (Detected R)
    have h3 : C₀ * θ ^ m * X ^ pairs n * F.vol ≤ c₁ / 2 * X ^ pairs n * F.vol := by gcongr
    linarith
  · obtain ⟨h, h'⟩ := mem_filter.1 hg
    exact ⟨(hmem g h).2, h'⟩

end CountPart
