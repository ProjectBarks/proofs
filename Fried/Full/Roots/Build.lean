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

public import Fried.Full.Roots.Good

/-! Construction of the roots of `χ` for a bi-Perron number (Lemma 7.3). -/

@[expose] public section


namespace Fried.Full.Roots

open Finset Fried.Core

theorem exists_roots {x : ℝ} (h : IsBiPerron x) (hn : ¬ IsConj x ((-x⁻¹ : ℝ) : ℂ)) :
    ∃ R : Roots, R.μ = x ∧ ∀ z, (∃ θ, R.b θ = z) ↔ IsConj x z ∨ IsConj x z⁻¹ := by
  classical
  have hx0 := IsBiPerron.pos h
  have hq := IsBiPerron.isIntegral_rat h
  have hqi : IsIntegral ℚ x⁻¹ := hq.inv
  obtain ⟨χ, hχ⟩ := exists_chi h.2.1 h.2.2.1 hx0.ne'
  set S := conjs x ∪ conjs x⁻¹ with hSdef
  have hS : ∀ z, z ∈ S ↔ IsConj x z ∨ IsConj x z⁻¹ := fun z => by
    rw [hSdef, mem_union, mem_conjs hq, mem_conjs hqi, isConj_inv_iff hq hx0.ne']
  have hne : ∀ z ∈ S, z ≠ 0 := fun z hz => by
    rcases mem_union.1 hz with h1 | h1
    · exact isConj_ne_zero hq hx0.ne' ((mem_conjs hq).1 h1)
    · exact isConj_ne_zero hqi (inv_ne_zero hx0.ne') ((mem_conjs hqi).1 h1)
  have hinv : ∀ z ∈ S, z⁻¹ ∈ S := fun z hz => by
    rw [hS, inv_inv]; exact ((hS z).1 hz).symm
  have hconj : ∀ z ∈ S, starRingEnd ℂ z ∈ S := fun z hz => by
    rw [hS, ← map_inv₀]; exact ((hS z).1 hz).imp isConj_conj isConj_conj
  have hxm : (x : ℂ) ∈ S := (hS _).2 (Or.inl (isConj_self x))
  have hin : ∀ z, IsConj x z → z ≠ x → z ≠ (x : ℂ)⁻¹ → x⁻¹ < ‖z‖ ∧ ‖z‖ < x := fun z hz e e' => by
    rcases h.2.2.2 z hz e with rfl | rfl | h'
    · exact absurd (by simp) e'
    · exact absurd hz hn
    · exact h'
  refine ⟨{ Θ := S, b := fun θ => θ.1, inj := Subtype.val_injective, μ := x, hμ := h.1,
            o := ⟨x, hxm⟩, ho := rfl, iv := fun θ => ⟨_, hinv _ θ.2⟩, hiv := fun _ => rfl,
            cj := fun θ => ⟨_, hconj _ θ.2⟩, hcj := fun _ => rfl,
            inside := fun θ e e' => ?_, basis := fun k => ?_ }, rfl, fun z => ?_⟩
  · have e1 : θ.1 ≠ x := fun h' => e (Subtype.ext h')
    have e2 : θ.1 ≠ (x : ℂ)⁻¹ := fun h' => e' (Subtype.ext h')
    rcases (hS _).1 θ.2 with h1 | h1
    · exact hin _ h1 e1 e2
    · obtain ⟨a1, a2⟩ := hin _ h1 (fun h' => e2 (by rw [← h', inv_inv]))
        (fun h' => e1 (inv_injective h'))
      have hp : 0 < ‖θ.1⁻¹‖ := (inv_pos.2 hx0).trans a1
      have : ‖θ.1‖ = ‖θ.1⁻¹‖⁻¹ := by rw [norm_inv, inv_inv]
      rw [this]
      exact ⟨inv_strictAnti₀ hp a2, (inv_lt_comm₀ hp hx0).2 a1⟩
  · rw [Fintype.card_coe, ← hχ.deg]
    exact mem_powSpan.1 (zpow_mem_powSpan (fun θ : S => θ.1) (fun θ => hne _ θ.2) hχ.monic
      hχ.unit (fun θ => hχ.root _ θ.2) k)
  · rw [← hS]
    exact ⟨fun ⟨θ, e⟩ => e ▸ θ.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

theorem buildRoots : Contract.BuildRoots := fun lam h => by
  obtain ⟨R, hR, -⟩ := exists_roots (IsBiPerron.mu_isBiPerron h) (IsBiPerron.not_isConj_neg_inv_mu h)
  exact ⟨R, hR, good R⟩

end Fried.Full.Roots
