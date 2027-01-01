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

public import FunctionFieldKernel.Metaplectic.Choose

/-!
# Lemma 3: no central quotient of the congruence kernel

Following Prasad–Rapinchuk (1996), §3. A central quotient gives a central extension by
`𝔽_q`. Its local symbols vanish by reciprocity on suitable tori, so the extension splits
near `1`, which is impossible.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open KernelCore KernelCore.Group Inputs IsDedekindDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace Metaplectic

noncomputable section

open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

namespace Dec

variable {P : PrimeQuot X q} {D : Dec P}

/-- Reciprocity on a torus, after adding its bad places to `B`. -/
theorem symZero_ext (hS : SemiAb Z) (hR : TorusRecip Z.k) (τ : Tor Z) {s : Option (Place Z.k)}
    (hs : Sink q τ.d (D.ext τ.bad).B s) (hs0 : ∀ v, s = some v → D.Ok v → SymZero (D.sym v))
    {v₁ : Place Z.k} (h₁ : D.Ok v₁) (h₁s : s ≠ some v₁) (h₁t : LocSq v₁ τ.d ∧ v₁ ∉ τ.bad) :
    SymZero (D.sym v₁) := by
  have h₁' : (D.ext τ.bad).Ok v₁ := ok_ext.2 ⟨h₁, h₁t.2⟩
  rw [← sym_ext h₁']
  exact symZero_of_tor τ hS hR (fun _ h => (ok_ext.1 h).2) hs
    (fun v hv h => by rw [sym_ext h]; exact hs0 v hv (ok_ext.1 h).1) h₁' h₁s h₁t.1

/-- The case of a finite sink. -/
theorem symZero_fin (hO : OrderApi Z) (hS : SemiAb Z) (hR : TorusRecip Z.k)
    {v₀ v₁ : Place Z.k} (h₁ : D.Ok v₁) (hne : v₀ ≠ v₁) (hB₀ : v₀ ∉ D.B) (hr₀ : ¬ Z.Ram v₀)
    (h0 : D.Ok v₀ → SymZero (D.sym v₀)) : SymZero (D.sym v₁) := by
  obtain ⟨τ, hτ⟩ := exists_tor hO (V := {v₀, v₁}) ⟨v₀, by simp⟩ (fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hr₀
    · rw [Finset.mem_singleton.1 hv]; exact D.not_ram h₁)
  have t₀ := hτ v₀ (by simp)
  refine symZero_ext hS hR τ (s := some v₀) ⟨fun h => ?_, t₀.1⟩ (fun v hv => ?_) h₁
    (fun h => hne (Option.some.inj h)) (hτ v₁ (by simp))
  · rcases Finset.mem_union.1 h with h | h
    · exact hB₀ h
    · exact t₀.2 (Finset.mem_filter.1 h).1
  · obtain rfl := Option.some.inj hv; exact h0

/-- Every local symbol vanishes. -/
theorem symZero (hB : Bg Z) (hS : SemiAb Z) (hR : Recip Z.k) {v₁ : Place Z.k} (h₁ : D.Ok v₁) :
    SymZero (D.sym v₁) := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (show 0 < Z.S.card by rw [hB.red.2.1]; exact one_pos)
  exact symZero_fin hB.ord hS hR h₁ (fun e => h₁.1 (e ▸ hv₀)) (fun h => D.out v₀ h hv₀)
    (hB.red.2.2 v₀ hv₀) fun h => (h.1 hv₀).elim

end Dec

/-- **Lemma 3** (Prasad–Rapinchuk 1996, §3). -/
theorem noCentral (Z : Setup) (hB : Bg Z) (hS : SemiAb Z) (hL : LocExt Z) (hR : Recip Z.k) :
    NoCentral Z :=
  noCentral_of_isEmpty hB.grp fun _ _ => ⟨fun P => by
    obtain ⟨D⟩ := nonempty_dec P hB hL
    refine D.false_of_coc hS fun v g h => ?_
    by_cases hv : D.Ok v
    · have := Dec.symZero hB hS hR hv
      rw [D.sym_of hv] at this
      rw [Dec.coc, D.lc_of hv]; exact (D.dat hv).trivial this _ _
    · exact Dec.coc_of_not hv g h⟩

end

end Metaplectic
