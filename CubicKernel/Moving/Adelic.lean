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

public import CubicKernel.Base
public import CubicKernel.Moving.Crit
public import CubicKernel.Approx.Approx

@[expose] public section

/-! # Prasad–Rapinchuk, Proposition 2.5, for the completion of SL₁(D) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Mv

noncomputable section

open CubicKernel.Defs Filter Topology CubicKernel.Arith
open Classical

set_option linter.style.openClassical false

variable {Z : Setup}

theorem inK_one (v : Place) (n : ℕ) : Z.InK v n 1 := inK_iff.2 (one_mem (Ksub Z v n))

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

/-- The data of Proposition 2.5 for a set `W` of split places. -/
def p25 (hX : X.Api) (hW : ∀ v ∈ W, ¬ Z.Ram v) :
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
  nofin v := eq_top_of_not_ram (hW _ v.2)
  ι := X.ι
  dense_ι := X.dense_ι

variable {W}

/-- **Prasad–Rapinchuk, Proposition 2.5.** If every split place lies in `Z(C/N)`, then
`C/N` is central. -/
theorem central_of_inZ (hX : X.Api) (hMP : MP Z) {N : Subgroup X.E} [N.Normal]
    (hcl : IsClosed (N : Set X.E)) (hZ : ∀ v, ¬ Z.Ram v → X.InZ N v) : X.Central N := by
  refine (p25 X {v | ¬ Z.Ram v} hX fun v hv => hv).central hcl (fun v => (hZ v.1 v.2).2)
    (K := {x | ∀ v, Z.InK v 0 (X.comp v x)}) X.compact (fun g v => ?_) fun M hM hfi => ?_
  · change Z.InK v 0 (X.comp v ((part X {v | ¬ Z.Ram v} (X.θ (X.ι g)))⁻¹ * X.θ (X.ι g)))
    rw [map_mul, map_inv]
    by_cases hv : v ∈ {v | ¬ Z.Ram v}
    · rw [comp_part_of_mem hv, inv_mul_cancel]; exact inK_one _ _
    · rw [comp_part_of_notMem hv, inv_one, one_mul, X.θ_ι]
      exact inK_iff.2 (mem_Ksub0.2 (dp_of_inR (not_not.1 hv)
        (by rw [InR, nrdB_lval]; exact vdeep_one)))
  · obtain ⟨n, hn, hm⟩ := hMP M hM hfi
    have hB : X.Kn n ∈ 𝓝 (1 : X.A) := (X.basisA _).2 ⟨n, hn, subset_rfl⟩
    refine ⟨X.θ ⁻¹' interior (X.Kn n), isOpen_interior.preimage X.continuous_θ, fun c hc => ?_,
      fun g hg => hm g fun v _ => ?_⟩
    · change X.θ c ∈ interior (X.Kn n)
      rw [show X.θ c = 1 from hc]; exact mem_interior_iff_mem_nhds.2 hB
    · rw [← X.θ_ι]; exact interior_subset hg v

end

end CubicKernel.Core.Mv
