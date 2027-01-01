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

public import TernaryKernel.Cover.Torus

/-!
# Vanishing of the local symbols
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open Full Full.Group QInputs QMetaplectic NumberField IsDedekindDomain

namespace HQm

noncomputable section

open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

namespace HDec

variable {P : HQ X q} {D : HDec P}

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
  obtain ⟨τ, hτ, -⟩ := exists_tor hO (V := {v₀, v₁}) ⟨v₀, by simp⟩ (fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hr₀
    · rw [Finset.mem_singleton.1 hv]; exact D.not_ram h₁) none (by simp)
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
  obtain ⟨v₀, hv₀⟩ := hB.red.2
  exact symZero_fin hB.ord hS hR.1 h₁ (fun e => h₁.1 (e ▸ hv₀)) (fun h => D.out v₀ h hv₀)
    (hB.red.1 v₀ hv₀) fun h => (h.1 hv₀).elim

/-- Every local cocycle vanishes. -/
theorem coc_zero (hB : Bg Z) (hS : SemiAb Z) (hR : Recip Z.k) (v : Place Z.k) (g h : Z.Gv v) :
    D.lc v g h = 0 := by
  by_cases hv : D.Ok v
  · have := symZero hB hS hR hv
    rw [D.sym_of hv] at this
    rw [D.lc_of hv]; exact (D.dat hv).trivial this _ _
  · exact dite_eq_right hv

/-- The local section at a good place, as a homomorphism. -/
def sec (hB : Bg Z) (hS : SemiAb Z) (hR : Recip Z.k) (v : Place Z.k) : Z.Gv v →* P.Ext :=
  MonoidHom.mk' (D.ls v) fun g h => by
    rw [D.ls_mul, coc_zero hB hS hR, P.emb_zero, one_mul]

end HDec

/-- **Prasad–Rapinchuk.** Outside a finite set containing `P.extra`, the cover splits over
`G_v`. -/
theorem exists_loc_split (P : HQ X q) (hB : Bg Z) (hS : SemiAb Z) (hL : LocExt Z)
    (hR : Recip Z.k) : ∃ B : Finset (Place Z.k), ∀ v : Z.Out, v.1 ∉ B →
      ∃ s : Z.Gv v.1 →* P.Ext, ∀ g, P.proj (s g) = X.incl v g := by
  obtain ⟨D⟩ := nonempty_hdec P hB hL
  exact ⟨D.B, fun v hv => ⟨D.sec hB hS hR v.1, fun g => D.proj_ls ⟨v.2, hv⟩ g⟩⟩

end

end HQm
