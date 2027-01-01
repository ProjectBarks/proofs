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
public import CubicKernel.Sieve.Main

@[expose] public section

/-! # The lower bound for the number of detected members -/

namespace CubicKernel.Arith

open CubicKernel.Core Filter Finset

theorem count : CubicKernel.Core.Contract.Count := by
  classical
  rintro ⟨c₁, hc₁, hs⟩ ⟨C₀, θ, hθ0, hθ1, hb⟩
  have ht : Tendsto (fun m : ℕ => C₀ * θ ^ m) atTop (nhds (C₀ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul C₀
  rw [mul_zero] at ht
  obtain ⟨m, hm, hm1⟩ := ((ht.eventually_le_const (half_pos hc₁)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨m, hm1, fun R hR => ?_⟩
  obtain ⟨F, hF⟩ := hs R
  have hv := Sv.vol_pos F
  refine ⟨F.N, c₁ / 2 * F.vol, F.fits, by positivity, ?_⟩
  filter_upwards [hF, hb R F, eventually_ge_atTop 0] with X ⟨S, hS, hmem⟩ hbad hX
  let good : ℤ × ℤ → Prop := fun pq => Detected R F.N pq.1 pq.2
  refine ⟨S.filter good, ?_, fun pq hpq => ?_⟩
  · have h1 := hbad (S.filter fun pq => ¬ good pq) fun pq hpq => by
      obtain ⟨h, h'⟩ := mem_filter.1 hpq
      exact ⟨(hmem pq h).1, (hmem pq h).2, h'⟩
    rw [hR] at h1
    have h2 : ((S.filter good).card : ℝ) + (S.filter fun pq => ¬ good pq).card = S.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) good
    have h3 : C₀ * θ ^ m * X ^ 3 * F.vol ≤ c₁ / 2 * X ^ 3 * F.vol := by gcongr
    linarith
  · obtain ⟨h, h'⟩ := mem_filter.1 hpq
    exact ⟨(hmem pq h).2, h'⟩

end CubicKernel.Arith
