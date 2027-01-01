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

public import FunctionFieldKernel.Group.Concrete
public import FunctionFieldKernel.Group.Build
public import FunctionFieldKernel.Group.Unique

/-!
# Existence, uniqueness and basic properties of the completion of a `Setup`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField Filter Topology

noncomputable section

variable (Z : Setup) in
/-- Strong approximation for `Z`. -/
def Approx : Prop :=
  ∀ (T : Finset Z.Out) (g : ∀ v : Z.Out, Z.Gv v.1) (l : Z.Lev),
    ∃ x : Z.G, (∀ v ∈ T, Z.InKl v.1 l ((g v)⁻¹ * Z.toLoc v.1 x)) ∧
      ∀ v, v ∉ T → Z.InK v.1 0 (Z.toLoc v.1 x)

variable {Z : Setup}

theorem approx_iff : (sys Z).Approx ↔ Approx Z := by
  simp only [Sys.Approx, Approx, mem_K_one]
  simp only [mem_K, sys_loc]

theorem coe_box {A : Type} [Group A] (c : ∀ v : Z.Out, A →* Z.Gv v.1) (l : Z.Lev) :
    ((sys Z).box c l : Set A) = {x | ∀ v : Z.Out, Z.InKl v.1 l (c v x)} := by
  simp only [Sys.coe_box, mem_K]

theorem coe_comap_box {A E : Type} [Group A] [Group E] (c : ∀ v : Z.Out, A →* Z.Gv v.1)
    (θ : E →* A) : (((sys Z).box c (sys Z).one).comap θ : Set E) =
      {e | ∀ v : Z.Out, Z.InK v.1 0 (c v (θ e))} :=
  Set.ext fun _ => Sys.mem_box.trans (forall_congr' fun _ => mem_K_one)

theorem set_bad (f : ∀ v : Z.Out, Z.Gv v.1) :
    {v | f v ∉ (sys Z).K v (sys Z).one} = {v : Z.Out | ¬ Z.InK v.1 0 (f v)} :=
  Set.ext fun _ => not_congr mem_K_one

/-- The completion built from strong approximation. -/
def build (hs : Approx Z) : Completion Z where
  A := (sys Z).GA
  comp := (sys Z).comp
  incl := (sys Z).incl
  comp_incl := (sys Z).comp_incl
  comp_incl_ne _ _ h := (sys Z).comp_incl_ne h
  ext _ _ := Sys.extGA
  range f := by rw [← set_bad]; exact (sys Z).rangeGA f
  basisA U := by
    simp only [← coe_box]; exact (sys Z).mem_nhds_GA U
  E := (sys Z).cdata.E
  t2E := Sys.t2E (ords Z).cpt (approx_iff.2 hs)
  θ := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).θ
  continuous_θ := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).continuous_θ
  isOpenMap_θ := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).isOpenMap_θ
  surjective_θ := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).surjective_θ
  ι := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).ι
  θ_ι _ _ := rfl
  dense_ι := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).dense_ι
  compact := by
    rw [← coe_comap_box]; exact ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).compact
  basisE := ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).basisE
  universal := transport_univ (gamma_eq Z).symm (sys Z).cdata.ι'
    (fun U : Subgroup (sys Z).cdata.E => IsOpen (U : Set (sys Z).cdata.E))
    ((sys Z).build (ords Z).cpt (approx_iff.2 hs)).universal

/-- Any completion, viewed over the abstract system. -/
def toExt (X : Completion Z) : Ext (sys Z) X.A X.E where
  comp := X.comp
  ext := X.ext
  basisA U := by simp only [coe_box]; exact X.basisA U
  θ := X.θ
  continuous_θ := X.continuous_θ
  isOpenMap_θ := X.isOpenMap_θ
  surjective_θ := X.surjective_θ
  ι := X.ι
  θ_ι := X.θ_ι
  dense_ι := X.dense_ι
  compact := by rw [coe_comap_box]; exact X.compact
  basisE := X.basisE
  universal := transport_univ (gamma_eq Z) X.ι (fun U : Subgroup X.E => IsOpen (U : Set X.E)) X.universal

/-- **Uniqueness.** Any two completions are isomorphic. -/
theorem unique (X Y : Completion Z) : ∃ f : X.E ≃ₜ* Y.E, (∀ g, f (X.ι g) = Y.ι g) ∧
    ∀ e v, Y.comp v (Y.θ (f e)) = X.comp v (X.θ e) :=
  Unique.unique (toExt X) (toExt Y)

variable (X : Completion Z)

/-- Triviality of the congruence kernel is equivalent to the finite-index form. -/
theorem C_eq_bot_iff : X.C = ⊥ ↔ Z.CSP := (toExt X).C_eq_bot_iff.trans csp_iff

theorem compact_C : IsCompact (X.C : Set X.E) := (toExt X).compact_C

theorem closed_θ : IsClosedMap X.θ := (toExt X).closed_θ

include X in
theorem t2A : T2Space X.A := (toExt X).t2A

/-- `K(l)` as a subgroup of `G(A_S)`. -/
def Kl (l : Z.Lev) : Subgroup X.A := (toExt X).K l

/-- `K` as a subgroup of `G(A_S)`. -/
def K0 : Subgroup X.A := (toExt X).K (sys Z).one

variable {X}

theorem mem_Kl {l : Z.Lev} {x : X.A} : x ∈ Kl X l ↔ ∀ v : Z.Out, Z.InKl v.1 l (X.comp v x) :=
  Sys.mem_box.trans (forall_congr' fun _ => mem_K)

theorem mem_K0 {x : X.A} : x ∈ K0 X ↔ ∀ v : Z.Out, Z.InK v.1 0 (X.comp v x) :=
  Sys.mem_box.trans (forall_congr' fun _ => mem_K_one)

theorem isOpen_Kl (l : Z.Lev) : IsOpen (Kl X l : Set X.A) := (toExt X).isOpen_K l

theorem isOpen_K0 : IsOpen (K0 X : Set X.A) := (toExt X).isOpen_K _

theorem Kl_le_K0 (l : Z.Lev) : Kl X l ≤ K0 X := Sys.box_le_one l

theorem conj_mem_Kl {l : Z.Lev} {k h : X.A} (hk : k ∈ K0 X) (hh : h ∈ Kl X l) :
    k * h * k⁻¹ ∈ Kl X l := Sys.conj_mem_box hk hh

theorem θ_ι_mem_K0 {g : Z.G} : X.θ (X.ι g) ∈ K0 X ↔ g ∈ Z.Gamma := by
  rw [gamma_eq]; exact (toExt X).ι_mem_Khat

theorem θ_ι_mem_Kl {l : Z.Lev} {g : Z.Gamma} : X.θ (X.ι g) ∈ Kl X l ↔ g ∈ Z.cong l :=
  (toExt X).ι_mem_Khat.trans mem_gam_iff

theorem dense_gamma : ((K0 X).comap X.θ : Set X.E) ⊆ closure (X.ι '' Z.Gamma) := by
  rw [gamma_eq]; exact (toExt X).dense_gam _

theorem dense_cong (l : Z.Lev) :
    ((Kl X l).comap X.θ : Set X.E) ⊆ closure ((fun g : Z.Gamma => X.ι g) '' Z.cong l) :=
  ((toExt X).dense_gam l).trans (closure_mono (by
    rintro _ ⟨g, hg, rfl⟩
    have hg' : g ∈ Z.Gamma := (gamma_eq Z).ge (Sys.box_le_one l hg)
    exact ⟨⟨g, hg'⟩, mem_gam_iff.1 hg, rfl⟩))

theorem tail {U : Set X.A} (hU : U ∈ 𝓝 (1 : X.A)) : ∃ T : Finset Z.Out,
    ∀ x : X.A, (∀ v ∈ T, X.comp v x = 1) → (∀ v, v ∉ T → Z.InK v.1 0 (X.comp v x)) → x ∈ U := by
  obtain ⟨T, hT⟩ := (toExt X).tail U hU
  exact ⟨T, fun x h1 h2 => hT x h1 fun v hv => mem_K_one.2 (h2 v hv)⟩

theorem commute_incl {v : Z.Out} (g : Z.Gv v.1) {x : X.A} (hx : X.comp v x = 1) :
    Commute (X.incl v g) x :=
  (toExt X).commute_of_disjoint fun w => by
    by_cases h : w = v
    · subst h; exact Or.inr hx
    · exact Or.inl (X.comp_incl_ne v w h g)

theorem finiteIndex_of_isOpen {U : Subgroup X.E} (hU : IsOpen (U : Set X.E)) :
    (U.comap (X.ι.comp Z.Gamma.subtype)).FiniteIndex :=
  finiteIndex_comap_of_compact _ (toExt X).compact
    (fun g : Z.Gamma => θ_ι_mem_K0.2 g.2) hU

/-! ### Congruence subgroups -/

theorem normal_cong (l : Z.Lev) : (Z.cong l).Normal := ⟨fun g hg k => by
  rw [mem_cong_iff] at hg ⊢
  intro v
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
  exact conj_inK (mem_gamma_iff.1 k.2 v) (hg v)⟩

theorem cong_anti {l m : Z.Lev} (h : l.1 ∣ m.1) : Z.cong m ≤ Z.cong l := fun g hg => by
  rw [mem_cong_iff] at hg ⊢
  intro v
  refine inK_mono ?_ (hg v)
  rw [← ordI_eq _ l.2.1, ← ordI_eq _ m.2.1]; exact ordI_mono _ m.2.1 h

/-- `Γ(l)` has finite index in `Γ`, with no approximation hypothesis. -/
theorem finiteIndex_cong (l : Z.Lev) : (Z.cong l).FiniteIndex := by
  have : (Z.cong l) = ((sys Z).B l).comap ((sys Z).toGA.comp Z.Gamma.subtype) := by
    ext g; exact mem_gam_iff.symm.trans (sys Z).toGA_mem_B.symm
  rw [this]
  exact finiteIndex_comap_of_compact _ ((sys Z).isCompact_B (ords Z).cpt)
    (fun g : Z.Gamma => (sys Z).toGA_mem_B.2 ((gamma_eq Z).le g.2)) ((sys Z).isOpen_B l)

end

end KernelCore.Group
