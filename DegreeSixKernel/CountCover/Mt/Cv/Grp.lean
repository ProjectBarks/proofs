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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generic group-theoretic helpers -/

set_option autoImplicit false
set_option linter.all false

namespace CountCover.Mt

variable {E : Type} [Group E]

/-- The elements whose left multiplication preserves `A`. -/
def stab (A : Set E) : Subgroup E where
  carrier := {g | ∀ e, g * e ∈ A ↔ e ∈ A}
  mul_mem' {g h} hg hh e := by rw [mul_assoc, hg, hh]
  one_mem' e := by rw [one_mul]
  inv_mem' {g} hg e := by rw [← hg, mul_inv_cancel_left]

theorem mem_stab {A : Set E} {g h : E} (hg : ∀ e ∈ A, g * e ∈ A)
    (hh : ∀ e ∈ A, h * e ∈ A) (e : h * g = 1) : g ∈ stab A := fun x =>
  ⟨fun hx => by rw [← one_mul x, ← e, mul_assoc]; exact hh _ hx, hg x⟩

theorem mem_of_stab {A : Set E} {g : E} (h1 : (1 : E) ∈ A) (hg : g ∈ stab A) : g ∈ A := by
  simpa using (hg 1).2 h1

/-- The elements conjugating `S` onto itself. -/
def nrm (S : Subgroup E) : Subgroup E where
  carrier := {g | ∀ e, g * e * g⁻¹ ∈ S ↔ e ∈ S}
  one_mem' e := by simp
  mul_mem' {g h} hg hh e := by
    rw [show g * h * e * (g * h)⁻¹ = g * (h * e * h⁻¹) * g⁻¹ by group, hg, hh]
  inv_mem' {g} hg e := by
    rw [← hg]; simp [mul_assoc]

theorem mem_nrm {S : Subgroup E} {g : E} (h : ∀ e ∈ S, g * e * g⁻¹ ∈ S)
    (h' : ∀ e ∈ S, g⁻¹ * e * g ∈ S) : g ∈ nrm S := fun e =>
  ⟨fun he => by simpa [mul_assoc] using h' _ he, h e⟩

theorem conj_mem_of {S : Subgroup E} {g e f : E} (h : g * e = f * g) (hf : f ∈ S) :
    g * e * g⁻¹ ∈ S := by rwa [h, mul_inv_cancel_right]

theorem conj_mem_of' {S : Subgroup E} {g e f : E} (h : g * f = e * g) (hf : f ∈ S) :
    g⁻¹ * e * g ∈ S := by rwa [mul_assoc, ← h, inv_mul_cancel_left]

/-- Conjugation by `g` maps a generated subgroup into `T` if it does so on generators. -/
theorem conj_closure {A : Set E} {T : Subgroup E} {g : E} (h : ∀ e ∈ A, g * e * g⁻¹ ∈ T)
    {e : E} (he : e ∈ Subgroup.closure A) : g * e * g⁻¹ ∈ T :=
  (Subgroup.closure_le (T.comap (MulAut.conj g).toMonoidHom)).2 h he

theorem nrm_closure {A : Set E} {g : E}
    (h : ∀ e ∈ A, g * e * g⁻¹ ∈ Subgroup.closure A)
    (h' : ∀ e ∈ A, g⁻¹ * e * g ∈ Subgroup.closure A) : g ∈ nrm (Subgroup.closure A) :=
  mem_nrm (fun _ => conj_closure h) fun _ he => by
    simpa using conj_closure (g := g⁻¹) (T := Subgroup.closure A) (by simpa using h') he

/-- The product `S T` when `T` normalizes `S`. -/
def semi (S T : Subgroup E) (h : T ≤ nrm S) : Subgroup E where
  carrier := {e | ∃ s ∈ S, ∃ t ∈ T, e = s * t}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, t, ht, rfl⟩ ⟨s', hs', t', ht', rfl⟩
    exact ⟨s * (t * s' * t⁻¹), mul_mem hs ((h ht s').2 hs'), t * t', mul_mem ht ht', by group⟩
  inv_mem' := by
    rintro _ ⟨s, hs, t, ht, rfl⟩
    exact ⟨t⁻¹ * s⁻¹ * t⁻¹⁻¹, (h (inv_mem ht) _).2 (inv_mem hs), t⁻¹, inv_mem ht, by group⟩

theorem le_semi_left {S T : Subgroup E} (h : T ≤ nrm S) : S ≤ semi S T h :=
  fun s hs => ⟨s, hs, 1, one_mem _, (mul_one _).symm⟩

theorem le_semi_right {S T : Subgroup E} (h : T ≤ nrm S) : T ≤ semi S T h :=
  fun t ht => ⟨1, one_mem _, t, ht, (one_mul _).symm⟩

/-- The commutator. -/
def cmr (e f : E) : E := e * f * e⁻¹ * f⁻¹

theorem cmr_eq {e f g : E} (h : e * f = g * e) : cmr e f = g * f⁻¹ := by
  rw [cmr, h, mul_inv_cancel_right]

theorem cmr_swap (e f : E) : cmr f e = (cmr e f)⁻¹ := by unfold cmr; group

theorem cmr_conj (g e f : E) : g * cmr e f * g⁻¹ = cmr (g * e * g⁻¹) (g * f * g⁻¹) := by
  unfold cmr; group

theorem cmr_mem {S : Subgroup E} {e f : E} (he : e ∈ S) (hf : f ∈ S) : cmr e f ∈ S :=
  mul_mem (mul_mem (mul_mem he hf) (inv_mem he)) (inv_mem hf)

theorem map_cmr {F : Type} [Group F] (φ : E →* F) (e f : E) : φ (cmr e f) = cmr (φ e) (φ f) := by
  simp [cmr]

end CountCover.Mt
end
