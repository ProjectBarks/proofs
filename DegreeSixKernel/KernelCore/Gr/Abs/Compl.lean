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
public import DegreeSixKernel.KernelCore.Gr.Abs.Topo
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Completion of a group along a map to a locally compact group and a permutation action

Given `d : G →* A` and `ρ : G →* Perm X`, we take the closure of the image of `G` in
`A × Perm X`, where `Perm X` carries the topology of pointwise convergence.
-/

set_option autoImplicit false

namespace KernelCore.Gr.Abs

open Filter Topology Equiv

set_option linter.unusedSectionVars false

/-- A type with the discrete topology. -/
structure Disc (X : Type) where
  val : X

instance (X : Type) : TopologicalSpace (Disc X) := ⊥
instance (X : Type) : DiscreteTopology (Disc X) := ⟨rfl⟩

/-- The pointwise stabilizer of a finite set. -/
def fixSet {X : Type} (F : Finset X) : Subgroup (Perm X) where
  carrier := {σ | ∀ x ∈ F, σ x = x}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ x hx := by rw [Perm.mul_apply, hτ x hx, hσ x hx]
  inv_mem' {σ} hσ x hx := by rw [Perm.inv_eq_iff_eq, hσ x hx]

theorem mem_fixSet {X : Type} {F : Finset X} {σ : Perm X} : σ ∈ fixSet F ↔ ∀ x ∈ F, σ x = x :=
  Iff.rfl

/-- Being mutually inverse passes to limits. -/
theorem inv_of_mem_closure {W X : Type} [TopologicalSpace W] {s t : W → X → Disc X}
    (hs : Continuous s) (ht : Continuous t) {S : Set W}
    (hst : ∀ w ∈ S, ∀ y, (s w (t w y).val).val = y) {w : W} (hw : w ∈ closure S) (y : X) :
    (s w (t w y).val).val = y := by
  by_contra hne
  have a1 : (fun w' => t w' y) ⁻¹' {t w y} ∈ 𝓝 w :=
    ((continuous_apply y).comp ht).continuousAt.preimage_mem_nhds
      ((isOpen_discrete _).mem_nhds rfl)
  have a2 : (fun w' => s w' (t w y).val) ⁻¹' {s w (t w y).val} ∈ 𝓝 w :=
    ((continuous_apply (t w y).val).comp hs).continuousAt.preimage_mem_nhds
      ((isOpen_discrete _).mem_nhds rfl)
  obtain ⟨w', ⟨b1, b2⟩, hw'⟩ := mem_closure_iff_nhds.1 hw _ (inter_mem a1 a2)
  have b1 : t w' y = t w y := b1
  have b2 : s w' (t w y).val = s w (t w y).val := b2
  have := hst w' hw' y
  rw [b1, b2] at this
  exact hne this

/-- Data for the completion. -/
structure CData (G A ι X : Type) [Group G] [Group A] where
  d : G →* A
  ρ : G →* Perm X
  B : ι → Subgroup A
  inter : ∀ i j, ∃ k, B k ≤ B i ⊓ B j
  conj : ∀ (a : A) i, ∃ j, ∀ h ∈ B j, a * h * a⁻¹ ∈ B i
  i₀ : ι

namespace CData

variable {G A ι X : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (D : CData G A ι X)

/-- The ambient group `A × Perm X`. -/
def Amb (_ : CData G A ι X) : Type := A × Perm X

instance : Group D.Amb := inferInstanceAs (Group (A × Perm X))

def fst : D.Amb →* A := MonoidHom.fst A (Perm X)
def snd : D.Amb →* Perm X := MonoidHom.snd A (Perm X)
def mkAmb (a : A) (σ : Perm X) : D.Amb := ((a, σ) : A × Perm X)

theorem extAmb {x y : D.Amb} (h1 : D.fst x = D.fst y) (h2 : D.snd x = D.snd y) : x = y :=
  Prod.ext h1 h2

def diag : G →* D.Amb := D.d.prod D.ρ

def basis (p : ι × Finset X) : Subgroup D.Amb := (D.B p.1).comap D.fst ⊓ (fixSet p.2).comap D.snd

theorem mem_basis {p : ι × Finset X} {x : D.Amb} :
    x ∈ D.basis p ↔ D.fst x ∈ D.B p.1 ∧ ∀ y ∈ p.2, D.snd x y = y := Iff.rfl

theorem basis_inter (p q : ι × Finset X) : ∃ r, D.basis r ≤ D.basis p ⊓ D.basis q := by
  classical
  obtain ⟨k, hk⟩ := D.inter p.1 q.1
  exact ⟨(k, p.2 ∪ q.2), fun x hx => ⟨⟨(hk hx.1).1, fun y hy => hx.2 y (by simp [hy])⟩,
    ⟨(hk hx.1).2, fun y hy => hx.2 y (by simp [hy])⟩⟩⟩

theorem basis_conj (x : D.Amb) (p : ι × Finset X) :
    ∃ q, ∀ h ∈ D.basis q, x * h * x⁻¹ ∈ D.basis p := by
  classical
  obtain ⟨j, hj⟩ := D.conj (D.fst x) p.1
  refine ⟨(j, p.2.image fun y => (D.snd x)⁻¹ y), fun h hh => ⟨?_, fun y hy => ?_⟩⟩
  · change D.fst (x * h * x⁻¹) ∈ D.B p.1
    rw [map_mul, map_mul, map_inv]; exact hj _ hh.1
  · have := hh.2 _ (Finset.mem_image_of_mem _ hy)
    rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, this]; simp

@[instance_reducible]
def fb : GroupFilterBasis D.Amb :=
  have : Nonempty ι := ⟨D.i₀⟩
  subgroupBasis D.basis D.basis_inter D.basis_conj

instance : TopologicalSpace D.Amb := D.fb.topology
instance : IsTopologicalGroup D.Amb := D.fb.isTopologicalGroup

theorem mem_nhds_amb (U : Set D.Amb) :
    U ∈ 𝓝 (1 : D.Amb) ↔ ∃ p, (D.basis p : Set D.Amb) ⊆ U :=
  have : Nonempty ι := ⟨D.i₀⟩
  mem_nhds_subgroupBasis D.basis D.basis_inter D.basis_conj U

theorem isOpen_basis (p : ι × Finset X) : IsOpen (D.basis p : Set D.Amb) :=
  Subgroup.isOpen_of_mem_nhds _ ((D.mem_nhds_amb _).2 ⟨p, subset_rfl⟩)

theorem isOpen_comap_fst (i : ι) : IsOpen ((D.B i).comap D.fst : Set D.Amb) :=
  Subgroup.isOpen_mono (H₁ := D.basis (i, ∅)) inf_le_left (D.isOpen_basis _)

theorem isOpen_stab (y : X) :
    IsOpen ((MulAction.stabilizer (Perm X) y).comap D.snd : Set D.Amb) :=
  Subgroup.isOpen_mono (H₁ := D.basis (D.i₀, {y})) (fun _ hx => hx.2 y (by simp))
    (D.isOpen_basis _)

/-- The hypotheses on the topology of `A`. -/
structure Good : Prop where
  basis : ∀ U ∈ 𝓝 (1 : A), ∃ i, (D.B i : Set A) ⊆ U
  isOpen : ∀ i, IsOpen (D.B i : Set A)
  sep : ∀ a : A, (∀ i, a ∈ D.B i) → a = 1
  compact : IsCompact (D.B D.i₀ : Set A)
  dense : DenseRange D.d
  fin : ∀ y : X, ((fun g => D.ρ g y) '' {g | D.d g ∈ D.B D.i₀}).Finite

variable {D}

theorem Good.continuous_fst (hD : D.Good) : Continuous D.fst :=
  continuous_of_continuousAt_one _ fun U hU => by
    rw [map_one] at hU
    obtain ⟨i, hi⟩ := hD.basis U hU
    exact mem_of_superset ((D.isOpen_comap_fst i).mem_nhds (one_mem _)) fun x hx => hi hx

theorem Good.t2A (hD : D.Good) : T2Space A :=
  IsTopologicalGroup.t2Space_of_one_sep fun a ha => by
    by_contra h
    push Not at h
    exact ha (hD.sep a fun i => h _ ((hD.isOpen i).mem_nhds (one_mem _)))

theorem Good.t2 (hD : D.Good) : T2Space D.Amb :=
  IsTopologicalGroup.t2Space_of_one_sep fun x hx => by
    by_contra h
    push Not at h
    refine hx (D.extAmb ?_ (Perm.ext fun y => ?_))
    · rw [map_one]
      exact hD.sep _ fun i => h _ ((D.isOpen_comap_fst i).mem_nhds (one_mem _))
    · exact h _ ((D.isOpen_stab y).mem_nhds (one_mem _))

variable (D)

/-- The completion. -/
abbrev E : Subgroup D.Amb := D.diag.range.topologicalClosure

def ι' : G →* D.E := D.diag.codRestrict _ fun g => Subgroup.le_topologicalClosure _ ⟨g, rfl⟩

def θ : D.E →* A := D.fst.comp D.E.subtype

theorem dense_ι' : DenseRange D.ι' := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  refine closure_mono ?_ hx
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g, rfl⟩, rfl⟩

theorem basisE (U : Set D.E) (hU : U ∈ 𝓝 (1 : D.E)) :
    ∃ H : Subgroup D.E, IsOpen (H : Set D.E) ∧ (H : Set D.E) ⊆ U := by
  rw [nhds_subtype, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨p, hp⟩ := (D.mem_nhds_amb V).1 hV
  exact ⟨(D.basis p).subgroupOf D.E, (D.isOpen_basis p).preimage continuous_subtype_val,
    fun x hx => hVU (hp hx)⟩

theorem exists_open_stab (y : X) : ∃ U : Subgroup D.E, IsOpen (U : Set D.E) ∧
    ∀ g, D.ι' g ∈ U ↔ D.ρ g y = y :=
  ⟨((MulAction.stabilizer (Perm X) y).comap D.snd).subgroupOf D.E,
    (D.isOpen_stab y).preimage continuous_subtype_val, fun _ => Iff.rfl⟩

/-- Recording an element of the ambient group in a product space. -/
def emb (x : D.Amb) : A × (X → Disc X) × (X → Disc X) :=
  (D.fst x, fun y => ⟨D.snd x y⟩, fun y => ⟨(D.snd x)⁻¹ y⟩)

variable {D}

theorem Good.isCompact_amb (hD : D.Good) :
    IsCompact {x : D.Amb | x ∈ D.E ∧ D.fst x ∈ D.B D.i₀} := by
  classical
  have := hD.t2
  let K := (D.B D.i₀).comap D.fst
  let S : Set D.Amb := {x | x ∈ D.E ∧ D.fst x ∈ D.B D.i₀}
  let R : Set D.Amb := D.diag '' {g | D.d g ∈ D.B D.i₀}
  have hRS : R ⊆ S := by
    rintro _ ⟨g, hg, rfl⟩; exact ⟨Subgroup.le_topologicalClosure _ ⟨g, rfl⟩, hg⟩
  have hSR : S ⊆ closure R := by
    rintro x ⟨hx, hxK⟩
    refine closure_mono ?_ ((D.isOpen_comap_fst D.i₀).inter_closure ⟨hxK, hx⟩)
    rintro _ ⟨hK, g, rfl⟩; exact ⟨g, hK, rfl⟩
  let O : X → Set (Disc X) := fun y => (fun g => ⟨D.ρ g y⟩) '' {g | D.d g ∈ D.B D.i₀}
  have hO : IsCompact (Set.univ.pi O) := isCompact_univ_pi fun y =>
    (((hD.fin y).image Disc.mk).subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
      ).isCompact
  let C : Set (A × (X → Disc X) × (X → Disc X)) :=
    (D.B D.i₀ : Set A) ×ˢ (Set.univ.pi O ×ˢ Set.univ.pi O)
  have hC : IsCompact C := hD.compact.prod (hO.prod hO)
  have hRC : ∀ x ∈ R, D.emb x ∈ C := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨hg, fun y _ => ⟨g, hg, rfl⟩, fun y _ => ⟨g⁻¹, ?_, ?_⟩⟩
    · change D.d g⁻¹ ∈ D.B D.i₀; rw [map_inv]; exact inv_mem hg
    · change (⟨D.ρ g⁻¹ y⟩ : Disc X) = ⟨(D.ρ g)⁻¹ y⟩; rw [map_inv]
  -- Inducing property on all of `Amb`.
  have hind : ∀ x : D.Amb, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (D.emb x), ∀ z, D.emb z ∈ V → z ∈ U := by
    intro x U hU
    obtain ⟨⟨i, F⟩, hF⟩ := exists_coset_subset D.basis (fun U hU => (D.mem_nhds_amb U).1 hU) hU
    refine ⟨coset (D.B i) (D.fst x) ×ˢ ((F : Set X).pi (fun y => {(D.emb x).2.1 y}) ×ˢ Set.univ),
      prod_mem_nhds (coset_mem_nhds (hD.isOpen i) _) (prod_mem_nhds
        (set_pi_mem_nhds F.finite_toSet fun y _ => (isOpen_discrete _).mem_nhds rfl) univ_mem),
      fun z hz => hF ⟨?_, fun y hy => ?_⟩⟩
    · change D.fst (x⁻¹ * z) ∈ D.B i; rw [map_mul, map_inv]; exact hz.1
    · have : D.snd z y = D.snd x y := congrArg Disc.val (hz.2.1 y hy)
      rw [map_mul, map_inv, Perm.mul_apply, this]; simp
  -- Continuity of `emb`.
  have hcont : Continuous D.emb := by
    have h1 : Continuous fun x : D.Amb => (D.emb x).2.1 := continuous_pi fun y => by
      rw [continuous_discrete_rng]
      intro z
      rw [isOpen_iff_mem_nhds]
      intro x hx
      refine mem_of_superset (coset_mem_nhds (D.isOpen_stab y) x) fun w hw => ?_
      have : D.snd (x⁻¹ * w) y = y := hw
      rw [map_mul, map_inv, Perm.mul_apply, Perm.inv_eq_iff_eq] at this
      have hx' : (⟨D.snd x y⟩ : Disc X) = z := hx
      change (⟨D.snd w y⟩ : Disc X) = z
      rw [this, hx']
    have h2 : Continuous fun x : D.Amb => (D.emb x).2.2 := by
      refine (h1.comp continuous_inv).congr fun x => ?_
      simp [emb]
    exact hD.continuous_fst.prodMk (h1.prodMk h2)
  have : T2Space A := hD.t2A
  have hSC : ∀ x ∈ S, D.emb x ∈ C := fun x hx =>
    closure_minimal (by rintro _ ⟨r, hr, rfl⟩; exact hRC r hr) hC.isClosed
      (image_closure_subset_closure_image hcont ⟨x, hSR hx, rfl⟩)
  refine isCompact_of_lift D.emb hC hSC (fun w hw => ?_) fun x _ U hU => ?_
  · have hwC : w ∈ C := closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hSC x hx) hC.isClosed hw
    have l : ∀ y, (w.2.2 (w.2.1 y).val).val = y :=
      inv_of_mem_closure (s := fun w => w.2.2) (t := fun w => w.2.1) continuous_snd.snd
        continuous_snd.fst (by rintro _ ⟨x, _, rfl⟩ y; exact (D.snd x).symm_apply_apply y) hw
    have r : ∀ y, (w.2.1 (w.2.2 y).val).val = y :=
      inv_of_mem_closure (s := fun w => w.2.1) (t := fun w => w.2.2) continuous_snd.fst
        continuous_snd.snd (by rintro _ ⟨x, _, rfl⟩ y; exact (D.snd x).apply_symm_apply y) hw
    let σ : Perm X :=
      { toFun := fun y => (w.2.1 y).val, invFun := fun y => (w.2.2 y).val,
        left_inv := l, right_inv := r }
    let x := D.mkAmb w.1 σ
    have hx : D.emb x = w := rfl
    refine ⟨x, ⟨?_, hwC.1⟩, hx⟩
    rw [← hx] at hw
    refine (Subgroup.isClosed_topologicalClosure _).closure_subset ?_
    rw [_root_.mem_closure_iff_nhds]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := hind x U hU
    obtain ⟨_, h, z, hz, rfl⟩ := _root_.mem_closure_iff_nhds.1 hw V hV
    exact ⟨z, hVU z h, hz.1⟩
  · obtain ⟨V, hV, hVU⟩ := hind x U hU
    exact ⟨V, hV, fun z _ => hVU z⟩

theorem Good.isCompact (hD : D.Good) : IsCompact ((D.B D.i₀).comap D.θ : Set D.E) := by
  rw [Subtype.isCompact_iff]
  convert hD.isCompact_amb using 1
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩

theorem Good.open_surj (hD : D.Good) : IsOpenMap D.θ ∧ Function.Surjective D.θ :=
  have := hD.t2A
  open_surjective_of_compact_comap D.θ (hD.continuous_fst.comp continuous_subtype_val) _
    (hD.isOpen _) hD.isCompact (hD.dense.mono (by rintro _ ⟨g, rfl⟩; exact ⟨D.ι' g, rfl⟩))
    D.basisE

end CData

end KernelCore.Gr.Abs
end
