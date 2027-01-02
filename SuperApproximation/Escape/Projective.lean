/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/openai/math
(commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/Probability/CriticalPercolation/GraphTopology/LocalProjectiveTopology.lean,
lean/OAI/Probability/CriticalPercolation/LinearGroups/LocalProjectiveAction.lean and
lean/OAI/Probability/CriticalPercolation/LinearGroups/LocalPositiveSubspaceOrbit.lean, licensed under the Apache License, Version 2.0.
Modifications: selected declarations from the three files were combined in
one module under a new namespace, adapted to representations by endomorphisms, and
given a module header.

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

public import SuperApproximation.Definitions

/-!
# Projective space over a local field

The projective space `Space K V` of a finite-dimensional normed space over a locally compact
field, with its compact metrizable topology, the action of a linear representation, and the
projectivizations of subspaces.

Adapted from `openai/math` (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185), files
`lean/OAI/Probability/CriticalPercolation/GraphTopology/LocalProjectiveTopology.lean` and
`.../LinearGroups/LocalProjectiveAction.lean`, `LocalPositiveSubspaceOrbit.lean`.
Licensed under the Apache License 2.0.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Set Function Filter MeasureTheory Module Metric TopologicalSpace
open scoped Topology ENNReal

set_option linter.unusedSectionVars false

noncomputable section

/-- Inverse laws for a representation by endomorphisms. -/
theorem rep_inv_apply {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (τ : G →* Module.End K V) (g : G) (x : V) : τ g⁻¹ (τ g x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem rep_apply_inv {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (τ : G →* Module.End K V) (g : G) (x : V) : τ g (τ g⁻¹ x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

theorem rep_mul_apply {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (τ : G →* Module.End K V) (g h : G) (x : V) : τ (g * h) x = τ g (τ h x) := by
  rw [map_mul, mul_apply_eq_comp]

theorem rep_one_apply {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (τ : G →* Module.End K V) (x : V) : τ 1 x = x := by
  rw [map_one, one_apply_eq_self]

theorem rep_ne_zero {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (τ : G →* Module.End K V) (g : G) {x : V} (hx : x ≠ 0) : τ g x ≠ 0 := fun h => hx (by
  rw [← rep_inv_apply τ g x, h, map_zero])

theorem mem_map_rep {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (τ : G →* Module.End K V) (g : G) (W : Submodule K V) (x : V) :
    x ∈ W.map (τ g) ↔ τ g⁻¹ x ∈ W := by
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [rep_inv_apply]
  · intro h; exact ⟨_, h, rep_apply_inv τ g x⟩

namespace Proj
variable (K V : Type*) [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

/-- Nonzero vectors. -/
abbrev NZ := {v : V // v ≠ 0}

instance nzMulAction : MulAction Kˣ (NZ V) where
  smul a v := ⟨(a:K) • (v:V),smul_ne_zero a.ne_zero v.property⟩
  one_smul v := Subtype.ext (one_smul K (v:V))
  mul_smul a b v := Subtype.ext (mul_smul (a:K) (b:K) (v:V))

instance nzContinuousConstSMul : ContinuousConstSMul Kˣ (NZ V) :=
  ⟨fun _ => (continuous_const.smul continuous_subtype_val).subtype_mk _⟩

/-- The projective space of `V`. -/
abbrev Space := Quotient (MulAction.orbitRel Kˣ (NZ V))

/-- The line through a nonzero vector. -/
def point (v : NZ V) : Space K V := Quotient.mk _ v

lemma point_surjective : Surjective (point K V) := Quotient.mk_surjective
lemma continuous_point : Continuous (point K V) := continuous_quot_mk
lemma openQuotient_point : IsOpenQuotientMap (point K V) :=
  MulAction.isOpenQuotientMap_quotientMk

variable {K V}
lemma point_eq_iff (v w : NZ V) : point K V v=point K V w ↔
    ∃ a : K, a • (w:V)=(v:V) := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := Quotient.exact he
    exact ⟨a,congrArg Subtype.val ha⟩
  · rintro ⟨a,ha⟩
    have hane : a≠0 := by intro he; rw [he,zero_smul] at ha; exact v.property ha.symm
    apply Quotient.sound
    exact ⟨Units.mk0 a hane,Subtype.ext ha⟩

lemma point_eq_iff_dependent (v w : NZ V) : point K V v=point K V w ↔
    ¬LinearIndependent K ![(v:V),(w:V)] := by
  rw [point_eq_iff,linearIndependent_fin2]
  change (∃ a : K, a • (w:V)=(v:V)) ↔ ¬((w:V)≠0 ∧ ∀ a : K, a • (w:V)≠(v:V))
  constructor
  · rintro ⟨a,ha⟩ h
    exact h.2 a ha
  · intro h
    by_contra hn
    exact h ⟨w.property,fun a ha => hn ⟨a,ha⟩⟩

instance spaceT2 [CompleteSpace K] : T2Space (Space K V) := by
  apply (t2Space_iff_of_isOpenQuotientMap (openQuotient_point K V)).mpr
  have hc : Continuous (fun z : NZ V × NZ V => ![(z.1:V),(z.2:V)]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  convert (isOpen_setOfPred_linearIndependent (𝕜:=K) (E:=V) (ι:=Fin 2)).isClosed_compl.preimage hc using 1
  ext z
  exact point_eq_iff_dependent z.1 z.2

variable (K V)
instance spaceCompact [ProperSpace K] [FiniteDimensional K V] : CompactSpace (Space K V) := by
  let : ProperSpace V := FiniteDimensional.proper K V
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm K
  let r : ℝ := 1/‖c‖
  have hr : 0<r := div_pos zero_lt_one (lt_trans zero_lt_one hc)
  let C : Set V := {v | r≤‖v‖ ∧ ‖v‖≤1}
  have hC : IsCompact C := by
    have he : C=Metric.closedBall (0:V) 1 ∩ {v | r≤‖v‖} := by
      ext v
      simp only [C,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right,and_comm]
    rw [he]
    exact (isCompact_closedBall (0:V) 1).inter_right (isClosed_le continuous_const continuous_norm)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : C → NZ V := fun v => ⟨v,fun he => by
    have hh := v.property.1
    rw [he,norm_zero] at hh
    exact hr.not_ge hh⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  apply Function.Surjective.compactSpace ((continuous_point K V).comp hf)
  intro q
  obtain ⟨v,rfl⟩ := point_surjective K V q
  obtain ⟨a,ha,hlt,hle,_⟩ := rescale_to_shell hc zero_lt_one (x:=(v:V)) v.property
  let w : C := ⟨a • (v:V),hle,hlt.le⟩
  refine ⟨w,(point_eq_iff (f w) v).mpr ⟨a,rfl⟩⟩

instance spaceSecondCountable [ProperSpace K] [FiniteDimensional K V] :
    SecondCountableTopology (Space K V) := by
  let : ProperSpace V := FiniteDimensional.proper K V
  exact ContinuousConstSMul.secondCountableTopology

instance spaceMetrizable [ProperSpace K] [FiniteDimensional K V] :
    MetrizableSpace (Space K V) := inferInstance

variable {K V}

instance spaceMeasurable : MeasurableSpace (Space K V) := borel _
instance spaceBorel : BorelSpace (Space K V) := ⟨rfl⟩

/-- The projectivization of a subspace. -/
def subspace (W : Submodule K V) : Set (Space K V) :=
  point K V '' {v : NZ V | (v:V)∈W}

lemma point_mem_subspace (W : Submodule K V) (v : NZ V) :
    point K V v∈subspace W ↔ (v:V)∈W := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨a,ha⟩ := (point_eq_iff v w).mp he.symm
    exact ha ▸ W.smul_mem a hw
  · intro hv
    exact ⟨v,hv,rfl⟩

lemma preimage_point_subspace (W : Submodule K V) :
    point K V ⁻¹' subspace W={v : NZ V | (v:V)∈W} := by
  ext v
  exact point_mem_subspace W v

lemma subspace_mono {U W : Submodule K V} (h : U ≤ W) : subspace U ⊆ subspace W :=
  image_mono fun _ hv => h hv

lemma closed_subspace [CompleteSpace K] [FiniteDimensional K V] (W : Submodule K V) :
    IsClosed (subspace W) := by
  apply (openQuotient_point K V).isQuotientMap.isClosed_preimage.mp
  rw [preimage_point_subspace]
  exact W.isClosed_of_finiteDimensional.preimage continuous_subtype_val

lemma measurable_subspace [CompleteSpace K] [FiniteDimensional K V] (W : Submodule K V) :
    MeasurableSet (subspace W) := (closed_subspace W).measurableSet

@[simp] lemma subspace_inf (U W : Submodule K V) :
    subspace (U⊓W)=subspace U∩subspace W := by
  ext q
  obtain ⟨v,rfl⟩ := point_surjective K V q
  simp only [mem_inter_iff,point_mem_subspace,Submodule.mem_inf]

@[simp] lemma subspace_bot : subspace (⊥:Submodule K V)=∅ := by
  ext q
  obtain ⟨v,rfl⟩ := point_surjective K V q
  simp only [point_mem_subspace,Submodule.mem_bot,mem_empty_iff_false,iff_false]
  exact v.property

@[simp] lemma subspace_top : subspace (⊤:Submodule K V)=univ := by
  ext q
  obtain ⟨v,rfl⟩ := point_surjective K V q
  simp only [point_mem_subspace,Submodule.mem_top,mem_univ]

variable {G : Type*} [Group G] (τ : G →* Module.End K V)

/-- The action of `g` on projective space. -/
def act (g : G) : Space K V → Space K V :=
  Quotient.map (fun v : NZ V => (⟨τ g v, rep_ne_zero τ g v.2⟩ : NZ V)) (by
    intro v w h
    obtain ⟨c,hc⟩ := h
    refine ⟨c,Subtype.ext ?_⟩
    change (c:K) • τ g (w:V)=τ g (v:V)
    rw [←map_smul]
    exact congrArg (τ g) (congrArg Subtype.val hc))

@[simp] lemma act_point (g : G) (v : NZ V) :
    act τ g (point K V v)=point K V ⟨τ g v, rep_ne_zero τ g v.2⟩ := rfl

lemma act_one (q : Space K V) : act τ 1 q=q := by
  obtain ⟨v,rfl⟩ := point_surjective K V q
  exact congrArg _ (Subtype.ext (rep_one_apply τ _))

lemma act_mul (g h : G) (q : Space K V) : act τ (g*h) q=act τ g (act τ h q) := by
  obtain ⟨v,rfl⟩ := point_surjective K V q
  exact congrArg _ (Subtype.ext (rep_mul_apply τ g h _))

lemma preimage_act_subspace (g : G) (W : Submodule K V) :
    act τ g ⁻¹' subspace W = subspace (W.map (τ g⁻¹)) := by
  ext q
  obtain ⟨v,rfl⟩ := point_surjective K V q
  simp only [mem_preimage,act_point,point_mem_subspace, mem_map_rep, inv_inv]

variable [CompleteSpace K] [FiniteDimensional K V]

lemma continuous_act (g : G) : Continuous (act τ g) := by
  apply (openQuotient_point K V).isQuotientMap.continuous_iff.mpr
  exact (continuous_point K V).comp
    (((τ g).continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)

lemma measurable_act (g : G) : Measurable (act τ g) := (continuous_act τ g).measurable

lemma small_intersection_rank (U W : Submodule K V)
    (he : finrank K U=finrank K W) (hne : U≠W) :
    finrank K ↥(U⊓W)<finrank K U := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro hi
  have hle : U≤W := by rw [←hi]; exact inf_le_right
  exact hne (Submodule.eq_of_le_of_finrank_eq hle he)

lemma finite_positive_subspaces (μ : Measure (Space K V)) [IsFiniteMeasure μ]
    (d : ℕ) (ε : ℝ≥0∞) (hε : ε≠0)
    (hnull : ∀ W : Submodule K V, finrank K W<d → μ (subspace W)=0) :
    {W : Submodule K V | finrank K W=d ∧ ε≤μ (subspace W)}.Finite := by
  let T := {W : Submodule K V | finrank K W=d ∧ ε≤μ (subspace W)}
  by_contra hfin
  have hinf : T.Infinite := hfin
  let : Infinite T := hinf.to_subtype
  have hdis : Pairwise (AEDisjoint μ on (fun W:T => subspace W.val)) := by
    intro U W hne
    change μ (subspace U.val∩subspace W.val)=0
    rw [←subspace_inf]
    apply hnull
    rw [←U.property.1]
    apply small_intersection_rank _ _ (U.property.1.trans W.property.1.symm)
    exact fun he => hne (Subtype.ext he)
  have hs := tsum_measure_le_measure_univ
    (fun W:T => (measurable_subspace W.val).nullMeasurableSet) hdis
  have hc : (∑' _ : T, ε)≤∑' W:T, μ (subspace W.val) :=
    tsum_le_tsum (fun W => W.property.2)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hε] at hc
  exact (measure_ne_top μ Set.univ) (top_unique (hc.trans hs))

/-- A subspace of least dimension with positive measure. -/
lemma exists_minimal_positive_subspace (μ : Measure (Space K V)) [IsProbabilityMeasure μ] :
    ∃ W : Submodule K V, W≠⊥ ∧ μ (subspace W)≠0 ∧
      ∀ U : Submodule K V, finrank K U<finrank K W → μ (subspace U)=0 := by
  classical
  have hex : ∃ d:ℕ, ∃ W : Submodule K V, finrank K W=d ∧ μ (subspace W)≠0 :=
    ⟨_, ⊤, rfl, by simp⟩
  obtain ⟨W,hWd,hWμ⟩ := Nat.find_spec hex
  refine ⟨W, ?_, hWμ, ?_⟩
  · intro he
    exact hWμ (by simp [he])
  · intro U hU
    by_contra hUμ
    have hi := Nat.find_min' hex ⟨U,rfl,hUμ⟩
    omega

lemma measure_subspace_map_eq (μ : Measure (Space K V))
    (hμ : ∀ g, Measure.map (act τ g) μ=μ) (g : G) (W : Submodule K V) :
    μ (subspace (W.map (τ g)))=μ (subspace W) := by
  conv_rhs => rw [←hμ g⁻¹]
  rw [Measure.map_apply (measurable_act τ _) (measurable_subspace _),preimage_act_subspace,
    inv_inv]

lemma finrank_map_rep (g : G) (W : Submodule K V) : finrank K (W.map (τ g)) = finrank K W :=
  (LinearEquiv.ofLinearMap (τ g) (τ g⁻¹) (by ext x; exact rep_apply_inv τ g x)
    (by ext x; exact rep_inv_apply τ g x)).finrank_map_eq W

/-- The orbit of a minimal positive subspace is finite. -/
lemma finite_orbit (μ : Measure (Space K V)) [IsFiniteMeasure μ]
    (hμ : ∀ g, Measure.map (act τ g) μ=μ) {W : Submodule K V} (hW : μ (subspace W) ≠ 0)
    (hnull : ∀ U : Submodule K V, finrank K U<finrank K W → μ (subspace U)=0) :
    (Set.range fun g => W.map (τ g)).Finite := by
  apply (finite_positive_subspaces μ (finrank K W) _ hW hnull).subset
  rintro U ⟨g,rfl⟩
  exact ⟨finrank_map_rep τ g W, (measure_subspace_map_eq τ μ hμ g W).ge⟩

end Proj
end
end Calculus.Esc
