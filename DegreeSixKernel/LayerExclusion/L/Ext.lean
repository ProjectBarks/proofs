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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Extending homomorphisms from a dense subgroup -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

open Filter Topology

section
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- A compact set is covered by finitely many cosets of an open subgroup. -/
theorem exists_finite_cover {S : Set E} (hS : IsCompact S) {U : Subgroup E}
    (hU : IsOpen (U : Set E)) : ∃ T : Finset E, ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ U := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun x => {y | x⁻¹ * y ∈ U})
    (fun x => hU.preimage (continuous_const.mul continuous_id))
    fun s _ => Set.mem_iUnion.2 ⟨s, by simp⟩
  refine ⟨T, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (hT hs)
  exact ⟨t, ht, h⟩

/-- The preimage of an open subgroup under a map into a compact set has finite index. -/
theorem finiteIndex_comap {G : Type*} [Group G] (f : G →* E) {S : Set E} (hS : IsCompact S)
    (hf : ∀ g, f g ∈ S) {U : Subgroup E} (hU : IsOpen (U : Set E)) :
    (U.comap f).FiniteIndex := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_cover hS hU
  have hT' : ∀ g, ∃ t ∈ T, t⁻¹ * f g ∈ U := fun g => hT _ (hf g)
  let φ : G ⧸ U.comap f → T := fun q => ⟨(hT' q.out).choose, (hT' q.out).choose_spec.1⟩
  have hφ : Function.Injective φ := by
    intro q r h
    have h1 := (hT' q.out).choose_spec.2
    have h2 := (hT' r.out).choose_spec.2
    have e : (hT' q.out).choose = (hT' r.out).choose := congrArg Subtype.val h
    rw [e] at h1
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
    simpa using mul_mem (inv_mem h1) h2
  have := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

theorem isOpen_coset {U : Subgroup E} (hU : IsOpen (U : Set E)) (x : E) :
    IsOpen {y : E | x⁻¹ * y ∈ U} := hU.preimage (continuous_const.mul continuous_id)

theorem isClosed_coset {U : Subgroup E} (hU : IsOpen (U : Set E)) (x : E) :
    IsClosed {y : E | x⁻¹ * y ∈ U} :=
  (Subgroup.isClosed_of_isOpen U hU).preimage (continuous_const.mul continuous_id)

variable {G : Type*} [Group G]

theorem exists_near {ι : G →* E} (hd : DenseRange ι) {U : Subgroup E} (hU : IsOpen (U : Set E))
    (x : E) : ∃ g, x⁻¹ * ι g ∈ U := hd.exists_mem_open (isOpen_coset hU x) ⟨x, by simp⟩

/-- Two continuous maps agreeing on a dense subgroup agree. -/
theorem ext_dense {F : Type*} [TopologicalSpace F] [T2Space F] {ι : G →* E} (hd : DenseRange ι)
    {a b : E → F} (ha : Continuous a) (hb : Continuous b) (h : ∀ g, a (ι g) = b (ι g)) (e : E) :
    a e = b e := congrFun (hd.equalizer ha hb (funext h)) e

/-- A homomorphism `f : G →* E` that is continuous for the topology induced by `ι` and maps a
neighbourhood of `1` into a compact set extends to a continuous endomorphism of `E`. -/
theorem exists_extension [T2Space E]
    (basis : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U)
    {ι : G →* E} (hd : DenseRange ι) (f : G →* E)
    (hcont : ∀ V : Subgroup E, IsOpen (V : Set E) →
      ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g, ι g ∈ U → f g ∈ V)
    {U₀ : Subgroup E} (hU₀ : IsOpen (U₀ : Set E)) {Kc : Set E} (hK : IsCompact Kc)
    (hfK : ∀ g, ι g ∈ U₀ → f g ∈ Kc) :
    ∃ F : E →* E, Continuous F ∧ ∀ g, F (ι g) = f g := by
  -- the relation
  let R : E → E → Prop := fun e y => ∀ V : Subgroup E, IsOpen (V : Set E) →
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g, e⁻¹ * ι g ∈ U → y⁻¹ * f g ∈ V
  have hdiff : ∀ {U : Subgroup E} {e : E} {g h : G}, e⁻¹ * ι g ∈ U → e⁻¹ * ι h ∈ U →
      ι (g⁻¹ * h) ∈ U := fun {U e g h} hg hh => by
    simpa [mul_assoc] using mul_mem (inv_mem hg) hh
  have hR : ∀ {e y : E} {V U : Subgroup E}, (∀ g, ι g ∈ U → f g ∈ V) → ∀ {g : G},
      e⁻¹ * ι g ∈ U → y⁻¹ * f g ∈ V → ∀ h, e⁻¹ * ι h ∈ U → y⁻¹ * f h ∈ V := by
    intro e y V U hU g hg hy h hh
    simpa [mul_assoc] using mul_mem hy (hU _ (hdiff hg hh))
  have hι : ∀ g, R (ι g) (f g) := fun g V hV => by
    obtain ⟨U, hU, h⟩ := hcont V hV
    exact ⟨U, hU, fun h' hh => by simpa using h (g⁻¹ * h') (by simpa using hh)⟩
  have huniq : ∀ e y z, R e y → R e z → y = z := by
    intro e y z hy hz
    by_contra hne
    have : {w : E | y * w ≠ z} ∈ 𝓝 (1 : E) :=
      (isOpen_ne_fun (continuous_const.mul continuous_id) continuous_const).mem_nhds
        (by simpa using hne)
    obtain ⟨V, hV, hsub⟩ := basis _ this
    obtain ⟨U, hU, h1⟩ := hy V hV
    obtain ⟨U', hU', h2⟩ := hz V hV
    obtain ⟨g, hg⟩ := exists_near hd (U := U ⊓ U') (hU.inter hU') e
    exact hsub (mul_mem (h1 g hg.1) (inv_mem (h2 g hg.2))) (by simp)
  have hex : ∀ e, ∃ y, R e y := by
    intro e
    obtain ⟨g₀, hg₀⟩ := exists_near hd hU₀ e
    let I := {U : Subgroup E // IsOpen (U : Set E)}
    have : Nonempty I := ⟨⟨U₀, hU₀⟩⟩
    let S : I → Set E := fun U => closure (f '' {g | e⁻¹ * ι g ∈ U.1 ∧ e⁻¹ * ι g ∈ U₀})
    have hdir : Directed (· ⊇ ·) S := fun U U' => ⟨⟨U.1 ⊓ U'.1, U.2.inter U'.2⟩,
      closure_mono (Set.image_mono fun g hg => ⟨hg.1.1, hg.2⟩),
      closure_mono (Set.image_mono fun g hg => ⟨hg.1.2, hg.2⟩)⟩
    have hne : ∀ U : I, (S U).Nonempty := fun U => by
      obtain ⟨g, hg⟩ := exists_near hd (U := U.1 ⊓ U₀) (U.2.inter hU₀) e
      exact ⟨f g, subset_closure ⟨g, hg, rfl⟩⟩
    have hKc := hK.image (continuous_const_mul (f g₀))
    have hcpt : ∀ U : I, IsCompact (S U) := fun U => by
      refine hKc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKc.isClosed)
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨f (g₀⁻¹ * g), hfK _ (hdiff hg₀ hg.2), by simp⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir
      hne hcpt fun _ => isClosed_closure
    refine ⟨y, fun V hV => ?_⟩
    obtain ⟨U, hU, h⟩ := hcont V hV
    obtain ⟨_, hy', g, hg, rfl⟩ := mem_closure_iff.1 (Set.mem_iInter.1 hy ⟨U, hU⟩) _
      (isOpen_coset hV y) (by simp)
    exact ⟨U, hU, hR h hg.1 hy'⟩
  choose F hF using hex
  have hFι : ∀ g, F (ι g) = f g := fun g => huniq _ _ _ (hF _) (hι g)
  -- continuity
  have hnear : ∀ e (V : Subgroup E), IsOpen (V : Set E) → ∃ U : Subgroup E, IsOpen (U : Set E) ∧
      ∀ e', e⁻¹ * e' ∈ U → (F e)⁻¹ * F e' ∈ V := by
    intro e V hV
    obtain ⟨U, hU, h⟩ := hF e V hV
    refine ⟨U, hU, fun e' he' => ?_⟩
    obtain ⟨U', hU', h'⟩ := hF e' V hV
    obtain ⟨g, hg⟩ := exists_near hd (U := U ⊓ U') (hU.inter hU') e'
    have h1 : e⁻¹ * ι g ∈ U := by simpa [mul_assoc] using mul_mem he' hg.1
    simpa [mul_assoc] using mul_mem (h g h1) (inv_mem (h' g hg.2))
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun e W hW => ?_
    rw [← map_mul_left_nhds_one (F e), mem_map] at hW
    obtain ⟨V, hV, hsub⟩ := basis _ hW
    obtain ⟨U, hU, h⟩ := hnear e V hV
    change F ⁻¹' W ∈ 𝓝 e
    refine mem_of_superset ((isOpen_coset hU e).mem_nhds (show e⁻¹ * e ∈ U by simp)) fun e' he' => ?_
    simpa using hsub (h e' he')
  have hmul : ∀ e e', F (e * e') = F e * F e' := by
    intro e e'
    have h1 : ∀ g, F (ι g * e') = F (ι g) * F e' := fun g =>
      ext_dense hd (a := fun x => F (ι g * x)) (b := fun x => F (ι g) * F x)
        (hFc.comp (continuous_const_mul _)) ((continuous_const_mul _).comp hFc)
        (fun h => by simp [← map_mul, hFι]) e'
    exact ext_dense hd (a := fun x => F (x * e')) (b := fun x => F x * F e')
      (hFc.comp (continuous_mul_const _)) (hFc.mul continuous_const) h1 e
  exact ⟨MonoidHom.mk' F hmul, hFc, hFι⟩

end

end LayerExclusion.L
end
