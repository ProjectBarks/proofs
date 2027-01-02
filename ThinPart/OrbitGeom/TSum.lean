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

public import ThinPart.OrbitGeom.TLoss

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G M κ : Type} {X : κ → Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [∀ i, MulAction G (X i)] [∀ i, Fintype (X i)] [Fintype κ]

/-- Projection to a summand. -/
def prj (i : κ) : ((Σ i, X i) → ℤ) →+ (X i → ℤ) where
  toFun z x := z ⟨i, x⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion of a summand. -/
def inc (X : κ → Type) (i : κ) : (X i → ℤ) →+ ((Σ i, X i) → ℤ) where
  toFun z p := if h : p.1 = i then z (h ▸ p.2) else 0
  map_zero' := by ext p; simp
  map_add' z w := by ext ⟨j, x⟩; by_cases h : j = i <;> simp [h]

theorem prj_inc (i : κ) (z : X i → ℤ) : prj i (inc X i z) = z := by ext x; simp [prj, inc]

theorem prj_inc_ne {i j : κ} (h : j ≠ i) (z : X i → ℤ) : prj j (inc X i z) = 0 := by
  ext x; simp [prj, inc, h]

theorem sum_inc (z : (Σ i, X i) → ℤ) : ∑ i, inc X i (prj i z) = z := by
  ext ⟨j, x⟩
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [prj, inc]
  · intro i _ hi; simp [inc, hi.symm]
  · simp

theorem lhom_prj (i : κ) (Z : AddSubgroup ((Σ i, X i) → ℤ)) : LHom G Z (prj i) := fun _ _ _ => rfl

theorem lhom_inc (i : κ) (Z : AddSubgroup (X i → ℤ)) : LHom G Z (inc X i) := fun g z _ => by
  ext ⟨j, x⟩
  by_cases h : j = i
  · subst h; simp [inc, pact_app]
  · simp [inc, pact_app, h]

/-- Direct sum of lattices. -/
def dsum (Z : ∀ i, AddSubgroup (X i → ℤ)) : AddSubgroup ((Σ i, X i) → ℤ) where
  carrier := {z | ∀ i, prj i z ∈ Z i}
  add_mem' hz hw i := add_mem (hz i) (hw i)
  zero_mem' i := zero_mem _
  neg_mem' hz i := neg_mem (hz i)

variable {Z : ∀ i, AddSubgroup (X i → ℤ)}

theorem inc_mem {i : κ} {z : X i → ℤ} (hz : z ∈ Z i) : inc X i z ∈ dsum Z := fun j => by
  by_cases h : j = i
  · subst h; rwa [prj_inc]
  · rw [prj_inc_ne h]; exact zero_mem _

theorem stable_dsum (hZ : ∀ i, (pact G (X i) ℤ).Stable (Z i)) :
    (pact G (Σ i, X i) ℤ).Stable (dsum Z) := fun g z hz i => hZ i g _ (hz i)

theorem lmap_prj (i : κ) (f : (Σ i, X i) → M) (x : X i) : lmap (prj i) f x = f ⟨i, x⟩ :=
  congrFun (ext_ctr (g := fun x => f ⟨i, x⟩) fun l => ctr_lmap _ _ _) x

theorem sum_lmap_inc (f : (Σ i, X i) → M) : ∑ i, lmap (inc X i) (lmap (prj i) f) = f :=
  ext_ctr fun l => by simp only [map_sum, ctr_lmap, sum_inc]

theorem lmap_prj_inc (i : κ) (f : X i → M) : lmap (prj i) (lmap (inc X i) f) = f :=
  ext_ctr fun l => by simp only [ctr_lmap, prj_inc]

theorem lmap_prj_inc_ne {i j : κ} (h : j ≠ i) (f : X i → M) :
    lmap (prj j) (lmap (inc X i) f) = 0 := ext_ctr fun l => by simp [ctr_lmap, prj_inc_ne h]

theorem mem_tinv_dsum (a : Act G M) {f : (Σ i, X i) → M} :
    f ∈ tinv a (dsum Z) ↔ ∀ i, lmap (prj i) f ∈ tinv a (Z i) := by
  refine ⟨fun hf i => (lhom_prj i (dsum Z)).tinv_mem (Z' := Z i) (fun z hz => hz i) a hf, fun h => ?_⟩
  rw [← sum_lmap_inc f]
  exact sum_mem fun i _ => (lhom_inc i (Z i)).tinv_mem (fun z => inc_mem) a (h i)

/-- Index of a product of families. -/
theorem idx_dpi {A : κ → Type} [∀ i, AddCommGroup (A i)] (T S : ∀ i, AddSubgroup (A i)) :
    (pi Set.univ T).relIndex (pi Set.univ S) = ∏ i, (T i).relIndex (S i) := by
  let q : (pi Set.univ S) →+ (∀ i, S i ⧸ (T i).addSubgroupOf (S i)) :=
    { toFun := fun f i => QuotientAddGroup.mk ⟨f.1 i, f.2 i trivial⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [relIndex_eq_card _ _ q fun f => ⟨fun h i _ =>
      (QuotientAddGroup.eq_zero_iff (N := (T i).addSubgroupOf (S i)) ⟨f.1 i, f.2 i trivial⟩).1
        (congrFun h i),
    fun h => funext fun i => (QuotientAddGroup.eq_zero_iff _).2 ((mem_pi _).1 h i trivial)⟩]
  rw [AddMonoidHom.range_eq_top.2 fun c => ⟨⟨fun i => ((c i).out : S i), fun i _ => ((c i).out : S i).2⟩,
    funext fun i => QuotientAddGroup.out_eq' _⟩, card_top, Nat.card_pi]
  rfl

/-- The decomposition map. -/
def dec (X : κ → Type) [∀ i, Fintype (X i)] (M : Type) [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] : ((Σ i, X i) → M) →+ (∀ i, X i → M) :=
  AddMonoidHom.mk' (fun f i => lmap (prj i) f) fun f g => funext fun i => map_add _ _ _

theorem dec_app (f : (Σ i, X i) → M) (i : κ) : dec X M f i = lmap (prj i) f := rfl

theorem dec_sum (f : ∀ i, X i → M) : dec X M (∑ i, lmap (inc X i) (f i)) = f := by
  ext i : 1
  rw [dec_app, map_sum, Finset.sum_eq_single i]
  · exact lmap_prj_inc i _
  · intro j _ hj; exact lmap_prj_inc_ne hj.symm _
  · simp

theorem dec_inj : Function.Injective (dec X M) := fun f g e => by
  rw [← sum_lmap_inc f, ← sum_lmap_inc g]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun e i)

theorem map_dec (a : Act G M) : (tinv a (dsum Z)).map (dec X M) = pi Set.univ fun i => tinv a (Z i) := by
  ext f
  refine ⟨?_, fun h => ⟨∑ i, lmap (inc X i) (f i), (mem_tinv_dsum a).2 fun i => ?_, dec_sum f⟩⟩
  · rintro ⟨f, hf, rfl⟩ i _; exact (mem_tinv_dsum a).1 hf i
  · rw [← dec_app, dec_sum]; exact h i trivial

theorem idx_dsum (a : Act G M) {Z' : ∀ i, AddSubgroup (X i → ℤ)} (h : ∀ i, Z' i ≤ Z i) :
    (tinv a (dsum Z')).relIndex (tinv a (dsum Z)) = ∏ i, (tinv a (Z' i)).relIndex (tinv a (Z i)) := by
  rw [← relIndex_map_map_of_injective _ _ dec_inj, map_dec, map_dec, idx_dpi]

theorem Emb.h_dsum {ι : Type} [Fintype ι] {a : Act G M} (E : Emb a ι) :
    E.h (dsum Z) = ∏ i, E.h (Z i) := by
  have : (E.lo (dsum Z)).map (dec X _) = pi Set.univ fun i => E.lo (Z i) := by
    have e : (dec X _).comp (tmap E.j) =
        (AddMonoidHom.mk' (fun f i => tmap E.j (f i)) fun _ _ => funext fun _ => map_add _ _ _).comp (dec X M) :=
      AddMonoidHom.ext fun f => funext fun i => lmap_tmap _ _ _
    rw [Emb.lo, map_map, e, ← map_map, map_dec]
    ext f
    constructor
    · rintro ⟨f, hf, rfl⟩ i _; exact ⟨_, hf i trivial, rfl⟩
    · intro h
      choose g hg e using fun i => h i trivial
      exact ⟨g, fun i _ => hg i, funext e⟩
  rw [Emb.h, ← relIndex_map_map_of_injective _ _ dec_inj, this, map_dec, idx_dpi]; rfl

end

end OrbitGeom.Tor
