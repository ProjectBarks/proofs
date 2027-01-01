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
public import DegreeSixKernel.LatticeDecay.Mv.Crit
public import DegreeSixKernel.LatticeDecay.Mv.Bound
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Prasad–Rapinchuk, Proposition 2.5, for the completion of SL₁(D) -/

set_option autoImplicit false
set_option linter.all false

namespace LatticeDecay.Mv

noncomputable section

open DegreeSixKernel Filter Topology KernelCore KernelCore.Ord
open Classical

variable {Z : Setup}

theorem inK_one (v : Place) (n : ℕ) : Z.InK v n 1 := mem_Ksub.1 (one_mem (Ksub Z v n))

variable (X : Completion Z)

variable (W : Set (Place))

theorem finite_bad (x : X.A) : {v : Place | ¬ Z.InK v 0 (X.comp v x)}.Finite :=
  (X.range _).1 ⟨x, fun _ => rfl⟩

theorem exists_part (x : X.A) :
    ∃ y : X.A, ∀ v, X.comp v y = if v ∈ W then X.comp v x else 1 :=
  (X.range _).2 ((finite_bad X x).subset fun v hv h => by
    apply hv
    split_ifs
    · exact h
    · exact inK_one _ _)

/-- The components of `x` at the places of `W`. -/
def part (x : X.A) : X.A := (exists_part X W x).choose

variable {X W}

theorem comp_part_of_mem {v : Place} (hv : v ∈ W) (x : X.A) :
    X.comp v (part X W x) = X.comp v x := by
  rw [part, (exists_part X W x).choose_spec, ite_eq_left hv]

theorem comp_part_of_notMem {v : Place} (hv : v ∉ W) (x : X.A) :
    X.comp v (part X W x) = 1 := by
  rw [part, (exists_part X W x).choose_spec, ite_eq_right hv]

variable (X W)

/-- The projection onto the factors in `W`. -/
def projW : X.A →* X.A where
  toFun := part X W
  map_one' := X.ext _ _ fun v => by
    by_cases hv : v ∈ W
    · rw [comp_part_of_mem hv]
    · rw [comp_part_of_notMem hv, map_one]
  map_mul' x y := X.ext _ _ fun v => by
    rw [map_mul]
    by_cases hv : v ∈ W
    · simp only [comp_part_of_mem hv, map_mul]
    · simp only [comp_part_of_notMem hv, mul_one]

theorem projW_apply (x : X.A) : projW X W x = part X W x := rfl

/-- A subgroup of `G(𝔸_f)` with closed preimage that contains the factors at the places of
`W` contains every element supported on `W`. -/
theorem part_mem (hX : X.Api) {H : Subgroup X.A} (hH : IsClosed (X.θ ⁻¹' (H : Set X.A)))
    (h : ∀ v : Place, v ∈ W → ∀ g, X.incl v g ∈ H) (a : X.A) : part X W a ∈ H := by
  obtain ⟨e, he⟩ := X.surjective_θ (part X W a)
  rw [← he]
  change e ∈ X.θ ⁻¹' (H : Set X.A)
  rw [← hH.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hU' : (fun y => e * y⁻¹) ⁻¹' U ∈ 𝓝 (1 : X.E) :=
    (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, hVU⟩ := X.basisE _ hU'
  obtain ⟨T₀, hT₀⟩ := hX.tail _ ((X.isOpenMap_θ _ hV).mem_nhds ⟨1, V.one_mem, map_one _⟩)
  have hfin : {v : Place | v ∈ T₀}.Finite := T₀.finite_toSet
  obtain ⟨T, hT⟩ : ∃ T : Finset Place, ∀ v ∉ T,
      Z.InK v 0 (X.comp v (part X W a)) ∧ v ∉ T₀ :=
    ⟨((finite_bad X (part X W a)).union hfin).toFinset, fun v hv => by
      simpa using hv⟩
  have aux : ∀ T : Finset Place, ∃ y ∈ H, (∀ v ∈ T, X.comp v y = X.comp v (part X W a)) ∧
      ∀ v ∉ T, X.comp v y = 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, fun v _ => map_one _⟩
    | insert v T hvT ih =>
      obtain ⟨y, hy, h1, h2⟩ := ih
      refine ⟨X.incl v (X.comp v (part X W a)) * y, mul_mem ?_ hy, fun w hw => ?_,
        fun w hw => ?_⟩
      · by_cases hv : v ∈ W
        · exact h v hv _
        · rw [comp_part_of_notMem hv, map_one]; exact one_mem _
      · rw [map_mul]
        by_cases hw' : w = v
        · subst hw'; rw [X.comp_incl, h2 w hvT, mul_one]
        · rw [X.comp_incl_ne v w hw', one_mul, h1 w ((Finset.mem_insert.1 hw).resolve_left hw')]
      · rw [Finset.mem_insert, not_or] at hw
        rw [map_mul, X.comp_incl_ne v w hw.1, h2 w hw.2, one_mul]
  obtain ⟨y, hy, h1, h2⟩ := aux T
  obtain ⟨z, hz, hzy⟩ := hT₀ (y⁻¹ * part X W a) fun v => by
    rw [map_mul, map_inv]
    by_cases hv : v ∈ T
    · rw [h1 v hv, inv_mul_cancel]; exact ⟨inK_one _ _, fun _ => rfl⟩
    · rw [h2 v hv, inv_one, one_mul]; exact ⟨(hT v hv).1, fun h => absurd h (hT v hv).2⟩
  refine ⟨e * z⁻¹, hVU hz, ?_⟩
  change X.θ (e * z⁻¹) ∈ H
  rw [map_mul, map_inv, he, hzy, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  exact hy

/-- The data of Proposition 2.5 for a set `W` of isotropic places. -/
def p25 (hX : X.Api) (hI : Isotropic Z) (hW : ∀ v ∈ W, ¬ Anisotropic Z.D v) :
    P25 X.E X.A {v : Place // v ∈ W} Z.G fun v => Z.Gv v.1 where
  θ := X.θ
  surjective_θ := X.surjective_θ
  compact_C := hX.compact_C
  basisE := X.basisE
  pr := projW X W
  pr_pr a := X.ext _ _ fun v => by
    simp only [projW_apply]
    by_cases hv : v ∈ W
    · rw [comp_part_of_mem hv]
    · rw [comp_part_of_notMem hv, comp_part_of_notMem hv]
  commute a b := X.ext _ _ fun v => by
    simp only [projW_apply, map_mul, map_inv]
    by_cases hv : v ∈ W
    · simp only [comp_part_of_mem hv, inv_mul_cancel, mul_one, one_mul]
    · simp only [comp_part_of_notMem hv, mul_one, one_mul]
  incl v := X.incl v.1
  retr v := X.comp v.1
  retr_incl v := X.comp_incl v.1
  pr_incl v g := X.ext _ _ fun w => by
    rw [projW_apply]
    by_cases hw : w ∈ W
    · rw [comp_part_of_mem hw]
    · rw [comp_part_of_notMem hw, X.comp_incl_ne v.1 w fun e => hw (e ▸ v.2)]
  gen _ hH h a := part_mem X W hX hH (fun v hv => h ⟨v, hv⟩) a
  nofin v := hI _ (hW _ v.2)
  ι := X.ι
  dense_ι := X.dense_ι

variable {W}

/-- Finitely many elements of `G(𝔸_f)` meet every coset of `K` that meets the elements
supported on a finite set `S` of places where `K_v` has finite index. -/
theorem exists_cover_supp (S : Finset Place)
    (hS : ∀ v ∈ S, ∃ T : Finset (Z.Gv v), ∀ g, ∃ c ∈ T, c⁻¹ * g ∈ Ksub Z v 0) :
    ∃ T : Finset X.A, ∀ x : X.A, (∀ v ∉ S, X.comp v x = 1) →
      ∃ t ∈ T, ∀ v, X.comp v (t⁻¹ * x) ∈ Ksub Z v 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨{1}, fun x hx ↦ ⟨1, Finset.mem_singleton_self _, fun v ↦ by
      rw [inv_one, one_mul, hx v (Finset.notMem_empty v)]; exact one_mem _⟩⟩
  | insert w S hw ih =>
    obtain ⟨T, hT⟩ := ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)
    obtain ⟨C, hC⟩ := hS w (Finset.mem_insert_self _ _)
    refine ⟨(T ×ˢ C).image fun p ↦ X.incl w p.2 * p.1, fun x hx ↦ ?_⟩
    obtain ⟨c, hc, hcx⟩ := hC (X.comp w x)
    have hy : ∀ v, v ≠ w → X.comp v ((X.incl w (X.comp w x))⁻¹ * x) = X.comp v x :=
      fun v hv ↦ by rw [map_mul, map_inv, X.comp_incl_ne w v hv, inv_one, one_mul]
    obtain ⟨t, ht, htx⟩ := hT ((X.incl w (X.comp w x))⁻¹ * x) fun v hv ↦ by
      by_cases hvw : v = w
      · subst hvw; rw [map_mul, map_inv, X.comp_incl, inv_mul_cancel]
      · rw [hy v hvw]; exact hx v (by simp [hvw, hv])
    refine ⟨_, Finset.mem_image.2 ⟨(t, c), Finset.mem_product.2 ⟨ht, hc⟩, rfl⟩, fun v ↦ ?_⟩
    have := htx v
    by_cases hvw : v = w
    · subst hvw
      rw [map_mul, map_mul, map_inv, map_inv, X.comp_incl, inv_mul_cancel, mul_one] at this
      rw [map_mul, map_inv, map_mul, X.comp_incl, mul_inv_rev, mul_assoc]
      exact mul_mem this hcx
    · rw [map_mul, map_inv, hy v hvw] at this
      rwa [map_mul, map_inv, map_mul, X.comp_incl_ne w v hvw, one_mul]

/-- **Prasad–Rapinchuk, Proposition 2.5.** If at every isotropic place every element of
`G_v` has a lift centralizing `C/N`, then `C/N` is central. -/
theorem central_of_inZ (hX : X.Api) (hI : Isotropic Z) (hMP : MP Z) (S : Finset Place)
    (hS : ∀ v, v ∈ S ↔ Anisotropic Z.D v) {N : Subgroup X.E} [N.Normal]
    (hcl : IsClosed (N : Set X.E))
    (hZ : ∀ v, ¬ Anisotropic Z.D v →
      ∀ g : Z.Gv v, ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, commElt e c ∈ N) :
    X.Central N := by
  obtain ⟨T, hT⟩ := exists_cover_supp X S fun v hv ↦ exists_cover_an ((hS v).1 hv) 0
  let K : Set X.A := {x | ∃ t ∈ T, ∀ v, Z.InK v 0 (X.comp v (t⁻¹ * x))}
  have hK : IsCompact (X.θ ⁻¹' K) := by
    have : X.θ ⁻¹' K = ⋃ t ∈ T, (fun e ↦ Function.surjInv X.surjective_θ t * e) ''
        {e : X.E | ∀ v, Z.InK v 0 (X.comp v (X.θ e))} := by
      ext e
      simp only [K, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht, h⟩
        refine ⟨t, ht, (Function.surjInv X.surjective_θ t)⁻¹ * e, fun v ↦ ?_,
          mul_inv_cancel_left _ _⟩
        rw [map_mul, map_inv, Function.surjInv_eq X.surjective_θ]; exact h v
      · rintro ⟨t, ht, e, h, rfl⟩
        refine ⟨t, ht, fun v ↦ ?_⟩
        rw [map_mul X.θ, Function.surjInv_eq X.surjective_θ, inv_mul_cancel_left]; exact h v
    rw [this]
    exact T.isCompact_biUnion fun t _ ↦ X.compact.image (continuous_const.mul continuous_id)
  refine (p25 X {v | ¬ Anisotropic Z.D v} hX hI fun v hv => hv).central hcl
    (fun v => hZ v.1 v.2) hK (fun g => ?_) fun M hM hfi => ?_
  · refine hT _ fun v hv ↦ ?_
    change X.comp v ((part X {v | ¬ Anisotropic Z.D v} (X.θ (X.ι g)))⁻¹ * X.θ (X.ι g)) = 1
    rw [map_mul, map_inv, comp_part_of_mem (W := {v | ¬ Anisotropic Z.D v})
      (fun h ↦ hv ((hS v).2 h)), inv_mul_cancel]
  · obtain ⟨n, hn, hm⟩ := hMP M hM hfi
    have hB : X.Kn n ∈ 𝓝 (1 : X.A) := (X.basisA _).2 ⟨n, hn, subset_rfl⟩
    refine ⟨X.θ ⁻¹' interior (X.Kn n), isOpen_interior.preimage X.continuous_θ, fun c hc => ?_,
      fun g hg => hm g fun v _ => ?_⟩
    · change X.θ c ∈ interior (X.Kn n)
      rw [show X.θ c = 1 from hc]; exact mem_interior_iff_mem_nhds.2 hB
    · rw [← X.θ_ι]; exact interior_subset hg v

end

end LatticeDecay.Mv
end
