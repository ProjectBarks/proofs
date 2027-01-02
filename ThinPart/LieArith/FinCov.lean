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

@[expose] public section

set_option linter.all false

/-!
# Sets covered by finitely many left cosets of a subgroup
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

variable {G : Type*} [Group G]

/-- `S` is covered by finitely many left cosets `t N`. -/
def FinCov (S : Set G) (N : Subgroup G) : Prop :=
  ∃ T : Finset G, ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ N

theorem FinCov.of_subset {S : Set G} {N : Subgroup G} (h : S ⊆ N) : FinCov S N :=
  ⟨{1}, fun s hs => ⟨1, by simp, by simpa using h hs⟩⟩

theorem FinCov.mono {S S' : Set G} {N N' : Subgroup G} (h : FinCov S N) (hS : S' ⊆ S)
    (hN : N ≤ N') : FinCov S' N' :=
  let ⟨T, hT⟩ := h
  ⟨T, fun s hs => let ⟨t, ht, h⟩ := hT s (hS hs); ⟨t, ht, hN h⟩⟩

/-- Representatives may be taken inside `S`. -/
theorem FinCov.inside {S : Set G} {N : Subgroup G} (h : FinCov S N) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ S) ∧ ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ N := by
  classical
  obtain ⟨T, hT⟩ := h
  let r : G → G := fun t => if h : ∃ s ∈ S, t⁻¹ * s ∈ N then h.choose else t
  have hr : ∀ t, (∃ s ∈ S, t⁻¹ * s ∈ N) → r t ∈ S ∧ t⁻¹ * r t ∈ N := fun t h => by
    simp only [r, dif_pos h]; exact h.choose_spec
  refine ⟨(T.filter fun t => ∃ s ∈ S, t⁻¹ * s ∈ N).image r, fun t ht => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 ht
    exact (hr t (Finset.mem_filter.1 ht').2).1
  · obtain ⟨t, ht, h⟩ := hT s hs
    have hex : ∃ s ∈ S, t⁻¹ * s ∈ N := ⟨s, hs, h⟩
    refine ⟨r t, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, hex⟩), ?_⟩
    have := N.mul_mem (N.inv_mem (hr t hex).2) h
    simpa [mul_assoc] using this

/-- A finite-valued invariant separating cosets gives a finite cover. -/
theorem FinCov.of_finite {S : Set G} {N : Subgroup G} {X : Type*} (f : G → X)
    (hf : (f '' S).Finite) (h : ∀ s ∈ S, ∀ t ∈ S, f s = f t → t⁻¹ * s ∈ N) : FinCov S N := by
  classical
  have : ∀ x ∈ f '' S, ∃ t ∈ S, f t = x := fun x hx => hx
  choose! r hr hr' using this
  refine ⟨hf.toFinset.image r, fun s hs => ?_⟩
  have hx : f s ∈ f '' S := ⟨s, hs, rfl⟩
  exact ⟨r (f s), Finset.mem_image_of_mem _ (hf.mem_toFinset.2 hx),
    h s hs _ (hr _ hx) (hr' _ hx).symm⟩

/-- Transitivity for subgroups. -/
theorem FinCov.trans {A B N : Subgroup G} (h1 : FinCov (A : Set G) B)
    (h2 : FinCov ((A ⊓ B : Subgroup G) : Set G) N) : FinCov (A : Set G) N := by
  classical
  obtain ⟨T, hTA, hT⟩ := h1.inside
  obtain ⟨U, hU⟩ := h2
  refine ⟨(T ×ˢ U).image fun p => p.1 * p.2, fun s hs => ?_⟩
  obtain ⟨t, ht, hts⟩ := hT s hs
  obtain ⟨u, hu, hus⟩ := hU _ ⟨A.mul_mem (A.inv_mem (hTA t ht)) hs, hts⟩
  exact ⟨t * u, Finset.mem_image.2 ⟨(t, u), Finset.mem_product.2 ⟨ht, hu⟩, rfl⟩,
    by simpa [mul_assoc] using hus⟩

/-- A homomorphism into a group taking finitely many values on `S`. -/
theorem FinCov.of_hom {S : Set G} {N : Subgroup G} {Q : Type*} [Group Q] (f : G →* Q)
    (hf : (f '' S).Finite) (h : ∀ s ∈ S, ∀ t ∈ S, f (t⁻¹ * s) = 1 → t⁻¹ * s ∈ N) :
    FinCov S N :=
  FinCov.of_finite f hf fun s hs t ht e => h s hs t ht (by rw [map_mul, map_inv, e, inv_mul_cancel])

theorem FinCov.finiteIndex {A N : Subgroup G} (h : FinCov (A : Set G) N) :
    (N.subgroupOf A).FiniteIndex := by
  obtain ⟨T, hTA, hT⟩ := h.inside
  refine ⟨?_⟩
  have : Finite (A ⧸ N.subgroupOf A) := by
    refine Finite.of_surjective (fun t : T => (QuotientGroup.mk (⟨t.1, hTA t.1 t.2⟩ : A) :
      A ⧸ N.subgroupOf A)) fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H s =>
      obtain ⟨t, ht, h⟩ := hT s s.2
      exact ⟨⟨t, ht⟩, QuotientGroup.eq.2 h⟩
  exact Subgroup.index_ne_zero_of_finite

end LieArith
