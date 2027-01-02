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

public import ThinPart.GapTheory.PolyFun
public import ThinPart.GapTheory.AdjWitness

@[expose] public section

set_option linter.all false

/-!
# Density of a lattice for functions of bounded degree

A complex function of bounded degree on the adjoint group, read on one block, that does not
vanish identically does not vanish identically on any lattice.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset Submodule MeasureTheory Module ThinPart Shared
open OrbitGeom (locRep Pl)
open scoped TensorProduct

/-- A function on tuples, linear in `τ` in each variable and nonzero somewhere, is nonzero at
a tuple from any set whose image spans. -/
theorem exists_tuple_of_span {F G B ι : Type*} [Field F] [AddCommGroup B] [Module F B]
    [Fintype ι] [DecidableEq ι] (τ : G → B) {T : Set G} (hT : ∀ g, τ g ∈ span F (τ '' T))
    {f : (ι → G) → F} (h : ∀ v i, ∃ ℓ : B →ₗ[F] F, ∀ g, ℓ (τ g) = f (Function.update v i g))
    (hne : ∃ v, f v ≠ 0) : ∃ v : ι → G, (∀ i, v i ∈ T) ∧ f v ≠ 0 := by
  suffices ∀ s : Finset ι, ∃ v : ι → G, (∀ i ∈ s, v i ∈ T) ∧ f v ≠ 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => obtain ⟨v, hv⟩ := hne; exact ⟨v, by simp, hv⟩
  | insert i s _ ih =>
    obtain ⟨v, hv, hf⟩ := ih
    obtain ⟨ℓ, hℓ⟩ := h v i
    obtain ⟨g, hg, hfg⟩ : ∃ g ∈ T, f (Function.update v i g) ≠ 0 := by
      by_contra! hc
      have : span F (τ '' T) ≤ LinearMap.ker ℓ := by
        rw [span_le]; rintro _ ⟨g, hg, rfl⟩; exact (hℓ g).trans (hc g hg)
      exact hf (by simpa [hℓ] using this (hT (v i)))
    refine ⟨_, fun j hj => ?_, hfg⟩
    by_cases e : j = i
    · subst e; simpa using hg
    · rw [Function.update_of_ne e]; exact hv j ((mem_insert.1 hj).resolve_left e)

variable {A : Amb} {P : Arith A}

/-- Every element of `G` lies in the complex envelope of a lattice in each tensor power of
each block. -/
theorem locRep_mem_envTop (σ : Pl P.pr) (Λ : Lat A) (q : ℕ) (g : A.G) :
    wordRep ℂ (locRep (multFree P) σ) q g ∈
      envTop ℂ ((wordRep ℂ (locRep (multFree P) σ) q).comp Λ.Γ.subtype) := by
  let ρ := locRep (multFree P) σ
  let x := slotRep ℂ ρ
  have key := mem_span_of_tpow (q := q) (g := g) (RingHom.id ℂ) x (slotR (coords A).rep) (S := Set.range Λ.Γ.subtype)
    (fun ℓ => ?_) ?_
  · rwa [← Set.range_comp] at key
  · let φ : Slot ℝ (Mat P.D ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun y => ℓ ((y.1 : ℂ), y.2)
        map_add' := fun y z => by rw [← map_add]; congr 1; simp
        map_smul' := fun c y => by
          change ℓ _ = (c : ℂ) • ℓ _
          rw [← map_smul]; congr 1; ext <;> simp }
    exact ⟨φ ∘ₗ toSlot σ, fun g => by
      change ℓ (((toSlot σ (slotR (coords A).rep g)).1 : ℂ),
        (toSlot σ (slotR (coords A).rep g)).2) = _
      rw [toSlot_apply]; rfl⟩
  · rw [← Set.range_comp]
    exact wordR_mem_envTop Λ q g

/-- **Density.** A function on tuples of elements of `G`, of bounded degree in each variable
on a block, that does not vanish identically is nonzero at a tuple of elements of `Λ`. -/
theorem exists_tuple_lat (σ : Pl P.pr) (Λ : Lat A) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} {f : (ι → A.G) → ℂ}
    (h : ∀ v i, (fun g => f (Function.update v i g)) ∈ polyFun ℂ (locRep (multFree P) σ) q ℂ)
    (hne : ∃ v, f v ≠ 0) : ∃ v : ι → Λ.Γ, f (fun i => v i) ≠ 0 := by
  obtain ⟨v, hv, hf⟩ := exists_tuple_of_span (wordRep ℂ (locRep (multFree P) σ) q)
    (T := Set.range Λ.Γ.subtype) (fun g => by rw [← Set.range_comp]; exact locRep_mem_envTop σ Λ q g)
    h hne
  choose w hw using hv
  exact ⟨w, by rwa [show (fun i => (w i : A.G)) = v from funext hw]⟩

/-- The same for a `k`-valued function on `Γ` that extends to a complex function on `G`. -/
theorem exists_tuple_rat (r : Rat P) (σ : Pl P.pr) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} {f : (ι → A.G) → ℂ} {f₀ : (ι → P.Γ) → P.k}
    (h : ∀ v i, (fun g => f (Function.update v i g)) ∈ polyFun ℂ (locRep (multFree P) σ) q ℂ)
    (he : ∀ v : ι → P.Γ, f (fun i => v i) = (σ : P.k →+* ℂ) (f₀ v))
    (hne : ∃ v, f v ≠ 0) : ∃ v, f₀ v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_tuple_lat σ P.toLat h hne
  exact ⟨v, (map_ne_zero (σ : P.k →+* ℂ)).1 (he v ▸ hv)⟩

end GapTheory
