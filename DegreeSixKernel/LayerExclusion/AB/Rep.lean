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
public import DegreeSixKernel.LayerExclusion.AB.Eig
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generalities on representations and orbit spans -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open Module Finset Submodule

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]

theorem rep_mul (ρ : Representation F G V) (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]; rfl

theorem rep_inj (ρ : Representation F G V) (g : G) : Function.Injective (ρ g) :=
  Function.LeftInverse.injective (ρ.inv_self_apply g)

/-- The stabilizer of a vector. -/
def stab (ρ : Representation F G V) (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change ρ (g * h) x = x
    rw [rep_mul, show ρ h x = x from hh]; exact hg
  inv_mem' {g} hg := by
    change ρ g⁻¹ x = x
    conv_lhs => rw [← show ρ g x = x from hg]
    exact ρ.inv_self_apply g x

theorem mem_stab {ρ : Representation F G V} {x : V} {g : G} : g ∈ stab ρ x ↔ ρ g x = x := Iff.rfl

/-- The vectors fixed by an operator. -/
def fixedBy (S : End F V) : Submodule F V := LinearMap.ker (S - 1)

theorem mem_fixedBy {S : End F V} {x : V} : x ∈ fixedBy S ↔ S x = x := by
  simp [fixedBy, sub_eq_zero]

/-- The span of the `K`-orbit of `w`. -/
def orbitSpan (ρ : Representation F G V) (K : Subgroup G) (w : V) : Submodule F V :=
  span F ((fun k => ρ k w) '' (K : Set G))

section Orbit

variable {ρ : Representation F G V} {K : Subgroup G} {w : V}

theorem apply_mem_orbitSpan {k : G} (hk : k ∈ K) : ρ k w ∈ orbitSpan ρ K w :=
  subset_span ⟨k, hk, rfl⟩

theorem self_mem_orbitSpan : w ∈ orbitSpan ρ K w := by
  simpa using apply_mem_orbitSpan (ρ := ρ) (w := w) K.one_mem

theorem orbitSpan_le {Z : Submodule F V} (h : ∀ k ∈ K, ρ k w ∈ Z) : orbitSpan ρ K w ≤ Z :=
  span_le.mpr (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)

theorem orbitSpan_stable {k : G} (hk : k ∈ K) {x : V} (hx : x ∈ orbitSpan ρ K w) :
    ρ k x ∈ orbitSpan ρ K w := by
  have : orbitSpan ρ K w ≤ (orbitSpan ρ K w).comap (ρ k) :=
    orbitSpan_le fun k' hk' => by
      rw [mem_comap, ← rep_mul]; exact apply_mem_orbitSpan (K.mul_mem hk hk')
  exact this hx

theorem fixed_of_mem_orbitSpan {S : End F V} (h : ∀ k ∈ K, S (ρ k w) = ρ k w) {x : V}
    (hx : x ∈ orbitSpan ρ K w) : S x = x :=
  mem_fixedBy.mp (orbitSpan_le (fun k hk => mem_fixedBy.mpr (h k hk)) hx)

/-- A finite set exhausting the orbit bounds the dimension. -/
theorem finrank_orbitSpan_le (s : Finset V) (h : ∀ k ∈ K, ρ k w ∈ s) :
    FiniteDimensional F (orbitSpan ρ K w) ∧ finrank F (orbitSpan ρ K w) ≤ s.card := by
  have hle : orbitSpan ρ K w ≤ span F (s : Set V) := orbitSpan_le fun k hk => subset_span (h k hk)
  exact ⟨Submodule.finiteDimensional_of_le hle,
    (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card s)⟩

end Orbit

/-- Conjugating by an automorphism of `Y` does not decrease the rank of `S - 1`. -/
theorem dispRank_le_conj {ρ : Representation F G V} {Y : Submodule F V} [FiniteDimensional F Y]
    {h : G} (hh : ∀ x ∈ Y, ρ h x ∈ Y) (S : End F V) :
    dispRank Y S ≤ dispRank Y (ρ h * S * ρ h⁻¹) := by
  have hle : (Y.map (S - 1)).map (ρ h) ≤ Y.map (ρ h * S * ρ h⁻¹ - 1) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨ρ h x, hh x hx, ?_⟩
    change ρ h (S (ρ h⁻¹ (ρ h x))) - ρ h x = ρ h (S x - x)
    rw [ρ.inv_self_apply, map_sub]
  rw [dispRank, dispRank, (Submodule.equivMapOfInjective _ (rep_inj ρ h) (Y.map (S - 1))).finrank_eq]
  exact Submodule.finrank_mono hle

/-- The elements acting trivially on the whole orbit of `y`. -/
def orbitKer (ρ : Representation F G V) (y : V) : Subgroup G where
  carrier := {h | ∀ g, ρ h (ρ g y) = ρ g y}
  one_mem' g := by simp
  mul_mem' hg hh g := by rw [rep_mul, hh, hg]
  inv_mem' {h} hh g := by conv_lhs => rw [← hh g]; exact ρ.inv_self_apply h _

instance orbitKer_normal (ρ : Representation F G V) (y : V) : (orbitKer ρ y).Normal :=
  ⟨fun h hh k g => by
    rw [rep_mul, rep_mul, ← rep_mul ρ k⁻¹ g, hh, rep_mul, ρ.self_inv_apply]⟩

/-- Inverting an element that preserves `Y` does not decrease the rank of `g - 1`. -/
theorem dispRank_le_inv {ρ : Representation F G V} {Y : Submodule F V} [FiniteDimensional F Y]
    {g : G} (hg : ∀ x ∈ Y, ρ g x ∈ Y) : dispRank Y (ρ g) ≤ dispRank Y (ρ g⁻¹) := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨-ρ g x, Y.neg_mem (hg x hx), ?_⟩
  change ρ g⁻¹ (-ρ g x) - -ρ g x = ρ g x - x
  rw [map_neg, ρ.inv_self_apply]; abel

theorem exists_indep_of_le_finrank_map {Y : Submodule F V} {T : End F V} {k : ℕ}
    (hk : k ≤ finrank F (Y.map T)) :
    ∃ y : Fin k → V, (∀ i, y i ∈ Y) ∧ LinearIndependent F fun i => T (y i) := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
  choose y hy hyw using fun i => mem_map.1 (w i).2
  refine ⟨y, hy, ?_⟩
  simp only [hyw]
  exact hw.map' (Y.map T).subtype (ker_subtype _)

end LayerExclusion.AB
end
