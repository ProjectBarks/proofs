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

public import Fried.Full.GeoContracts
public import Fried.Core.Conjugates

/-! Derivation of the main statements from the algebraic and geometric halves. -/

@[expose] public section


namespace Fried.Full

namespace Final

theorem core_of (hB : Contract.BuildRoots) (hI : Contract.Integral) : Contract.Core := by
  intro lam h
  obtain ⟨R, hR, hG⟩ := hB lam h
  exact hR ▸ hI R hG

theorem realizes_mu_of (hC : Contract.Core) (hD : Contract.Direct) :
    ∀ lam : ℝ, IsBiPerron lam → Realizes (mu lam) := by
  intro lam h
  obtain ⟨d, m, p, hm, hp, hs⟩ := hC lam h
  exact hD d m _ p hm (Core.IsBiPerron.mu_isBiPerron h).1 hp hs

theorem realizes_pow_of (hT : ∀ lam : ℝ, IsBiPerron lam → Realizes (mu lam)) :
    ∀ lam : ℝ, IsBiPerron lam → ∃ k : ℕ, 1 ≤ k ∧ Realizes (lam ^ k) := by
  intro lam h
  obtain ⟨k, hk, e⟩ := Core.mu_eq_pow lam
  exact ⟨k, hk, e ▸ hT lam h⟩

theorem realizes_traceField_of (hT : ∀ lam : ℝ, IsBiPerron lam → Realizes (mu lam))
    (hF : Fried.Contract.Fields) :
    ∀ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K → ∃ α : ℝ, Realizes α ∧ traceField α = K := by
  intro K hK
  obtain ⟨α, h, -, hm, rfl⟩ := hF K hK
  exact ⟨α, hm ▸ hT α h, rfl⟩

end Final

end Fried.Full
