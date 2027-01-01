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

public import QuaternionKernel.Detect.Core
public import QuaternionKernel.Iface.Local

/-!
# Prasad–Rapinchuk, Proposition 2.5, for the completion of `SL₁(D)`
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace QuaternionKernel.Detect

open NumberField IsDedekindDomain Filter Topology Matrix.SpecialLinearGroup

noncomputable section

open Classical

/-! ### Local groups at split places -/

theorem transvection_pow' {F : Type} [CommRing F] {i j : Fin 2} (h : i ≠ j) (c : F) (n : ℕ) :
    transvection h c ^ n = transvection h (n * c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← transvection_add]; congr 1; push_cast; ring

theorem sl2_noFiniteIndex {F : Type} [Field F] [CharZero F]
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (hH : H.FiniteIndex) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  refine Matrix.SL2.transvection_induction (· ∈ H) (fun i j h c => ?_) (fun _ _ => mul_mem) g
  have hn' : (H.normalCore.index : F) ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have hmem := H.normalCore.pow_index_mem (transvection h (c / H.normalCore.index))
  rw [transvection_pow', mul_div_cancel₀ _ hn'] at hmem
  exact H.normalCore_le hmem

variable {Z : Setup}

/-- At a split place, `G_v` has no proper subgroup of finite index. -/
theorem noFiniteIndex_of_split {v : Place Z.k} (M : MatModel Z v)
    (H : Subgroup (Z.Gv v)) (hH : H.FiniteIndex) : H = ⊤ := by
  have : CharZero (Kv v) := charZero_of_injective_ringHom (algebraMap Z.k (Kv v)).injective
  have h := sl2_noFiniteIndex (H.comap M.e.symm.toMonoidHom) inferInstance
  refine eq_top_iff.2 fun g _ => ?_
  have : M.e g ∈ H.comap M.e.symm.toMonoidHom := h ▸ Subgroup.mem_top _
  simpa using this

theorem inK_one (v : Place Z.k) (n : ℕ) : Z.InK v n 1 := by
  rw [Setup.InK, SL1.val_one, sub_self]; exact zero_mem _

/-! ### The adelic group -/

variable (X : Completion Z)

variable (W : Set (Place Z.k))

theorem finite_bad (x : X.A) : {v : Z.Out | ¬ Z.InK v.1 0 (X.comp v x)}.Finite :=
  (X.range _).1 ⟨x, fun _ => rfl⟩

theorem exists_part (x : X.A) :
    ∃ y : X.A, ∀ v, X.comp v y = if v.1 ∈ W then X.comp v x else 1 :=
  (X.range _).2 ((finite_bad X x).subset fun v hv h => by
    apply hv
    split_ifs
    · exact h
    · exact inK_one _ _)

/-- The components of `x` at the places of `W`. -/
def part (x : X.A) : X.A := (exists_part X W x).choose

variable {X W}

theorem comp_part_of_mem {v : Z.Out} (hv : v.1 ∈ W) (x : X.A) :
    X.comp v (part X W x) = X.comp v x := by
  rw [part, (exists_part X W x).choose_spec, ite_eq_left hv]

theorem comp_part_of_notMem {v : Z.Out} (hv : v.1 ∉ W) (x : X.A) :
    X.comp v (part X W x) = 1 := by
  rw [part, (exists_part X W x).choose_spec, ite_eq_right hv]

variable (X W)

/-- The projection onto the factors in `W`. -/
def projW : X.A →* X.A where
  toFun := part X W
  map_one' := X.ext _ _ fun v => by
    by_cases hv : v.1 ∈ W
    · rw [comp_part_of_mem hv]
    · rw [comp_part_of_notMem hv, map_one]
  map_mul' x y := X.ext _ _ fun v => by
    rw [map_mul]
    by_cases hv : v.1 ∈ W
    · simp only [comp_part_of_mem hv, map_mul]
    · simp only [comp_part_of_notMem hv, mul_one]

theorem projW_apply (x : X.A) : projW X W x = part X W x := rfl

/-- A subgroup of `G(A_S)` with closed preimage that contains the factors at the places of
`W` contains every element supported on `W`. -/
theorem part_mem (hX : X.Api) {H : Subgroup X.A} (hH : IsClosed (X.θ ⁻¹' (H : Set X.A)))
    (h : ∀ v : Z.Out, v.1 ∈ W → ∀ g, X.incl v g ∈ H) (a : X.A) : part X W a ∈ H := by
  obtain ⟨e, he⟩ := X.surjective_θ (part X W a)
  rw [← he]
  change e ∈ X.θ ⁻¹' (H : Set X.A)
  rw [← hH.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hU' : (fun y => e * y⁻¹) ⁻¹' U ∈ 𝓝 (1 : X.E) :=
    (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, hVU⟩ := X.basisE _ hU'
  obtain ⟨T₀, hT₀⟩ := hX.tail _ ((X.isOpenMap_θ _ hV).mem_nhds ⟨1, V.one_mem, map_one _⟩)
  have hfin : {v : Z.Out | v.1 ∈ T₀}.Finite :=
    T₀.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨T, hT⟩ : ∃ T : Finset Z.Out, ∀ v ∉ T,
      Z.InK v.1 0 (X.comp v (part X W a)) ∧ v.1 ∉ T₀ :=
    ⟨((finite_bad X (part X W a)).union hfin).toFinset, fun v hv => by
      simpa using hv⟩
  have aux : ∀ T : Finset Z.Out, ∃ y ∈ H, (∀ v ∈ T, X.comp v y = X.comp v (part X W a)) ∧
      ∀ v ∉ T, X.comp v y = 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, fun v _ => map_one _⟩
    | insert v T hvT ih =>
      obtain ⟨y, hy, h1, h2⟩ := ih
      refine ⟨X.incl v (X.comp v (part X W a)) * y, mul_mem ?_ hy, fun w hw => ?_,
        fun w hw => ?_⟩
      · by_cases hv : v.1 ∈ W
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
def p25 (hO : OrderApi Z) (hC : CongApi Z) (hX : X.Api) (hW : ∀ v ∈ W, ¬ Z.Ram v)
    (hcsp : Z.CSPW W) :
    P25 X.E X.A {v : Z.Out // v.1 ∈ W} Z.G fun v => Z.Gv v.1.1 where
  θ := X.θ
  surjective_θ := X.surjective_θ
  compact_C := hX.compact_C
  basisE := X.basisE
  pr := projW X W
  pr_pr a := X.ext _ _ fun v => by
    simp only [projW_apply]
    by_cases hv : v.1 ∈ W
    · rw [comp_part_of_mem hv]
    · rw [comp_part_of_notMem hv, comp_part_of_notMem hv]
  commute a b := X.ext _ _ fun v => by
    simp only [projW_apply, map_mul, map_inv]
    by_cases hv : v.1 ∈ W
    · simp only [comp_part_of_mem hv, inv_mul_cancel, mul_one, one_mul]
    · simp only [comp_part_of_notMem hv, mul_one, one_mul]
  incl v := X.incl v.1
  retr v := X.comp v.1
  retr_incl v := X.comp_incl v.1
  pr_incl v g := X.ext _ _ fun w => by
    rw [projW_apply]
    by_cases hw : w.1 ∈ W
    · rw [comp_part_of_mem hw]
    · rw [comp_part_of_notMem hw, X.comp_incl_ne v.1 w fun e => hw (e ▸ v.2)]
  gen _ hH h a := part_mem X W hX hH (fun v hv => h ⟨v, hv⟩) a
  nofin v := noFiniteIndex_of_split (hO.model _ (hW _ v.2)).some
  K := X.K0
  compact_K := X.compact
  ι := X.ι
  dense_ι := X.dense_ι
  ΓW := Z.GammaW W
  mem_K g hg v := by
    simp only [projW_apply, map_mul, map_inv]
    by_cases hv : v.1 ∈ W
    · rw [comp_part_of_mem hv, inv_mul_cancel]; exact inK_one _ _
    · rw [comp_part_of_notMem hv, inv_one, one_mul, X.θ_ι]
      exact (hC.mem_gammaW W g).1 hg v hv
  csp N hN hfi := by
    obtain ⟨m, hm⟩ := hcsp N hN hfi
    let l : Z.Lev := ⟨m.1, m.2.1, fun v hv => m.2.2 v (Or.inl hv)⟩
    let B : Set X.A := {x | ∀ v : Z.Out, v.1 ∉ W → Z.InKl v.1 l (X.comp v x)}
    have hB : B ∈ 𝓝 (1 : X.A) := (X.basisA _).2 ⟨l, fun x hx v _ => hx v⟩
    refine ⟨X.θ ⁻¹' interior B, isOpen_interior.preimage X.continuous_θ, fun c hc => ?_,
      fun g hg => ?_⟩
    · change X.θ c ∈ interior B
      rw [MonoidHom.mem_ker.1 hc]; exact mem_interior_iff_mem_nhds.2 hB
    have hg' : ∀ v : Z.Out, v.1 ∉ W → Z.InK v.1 (expo v.1 m.1) (Z.toLoc v.1 g) :=
      fun v hv => by rw [← X.θ_ι]; exact interior_subset hg v hv
    have hgW : g ∈ Z.GammaW W :=
      (hC.mem_gammaW W g).2 fun v hv => hC.anti _ _ _ _ (Nat.zero_le _) (hg' v hv)
    exact ⟨hgW, hm ((hC.mem_congW W m _).2 hg')⟩

/-- **Prasad–Rapinchuk, Proposition 2.5.** -/
theorem prop25 (hO : OrderApi Z) (hC : CongApi Z) (hX : X.Api) {N : Subgroup X.E} [N.Normal]
    (hcl : IsClosed (N : Set X.E)) (hW : ∀ v ∈ W, ¬ Z.Ram v)
    (hZ : ∀ v : Z.Out, v.1 ∈ W → ∀ g : Z.Gv v.1,
      ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, commElt e c ∈ N)
    (hcsp : Z.CSPW W) : X.Central N :=
  (p25 X W hO hC hX hW hcsp).central hcl fun v => hZ v.1 v.2

end

end QuaternionKernel.Detect
