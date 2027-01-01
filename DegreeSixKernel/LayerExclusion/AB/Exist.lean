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
public import DegreeSixKernel.LayerExclusion.AB.Chars
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Existence of a nontrivial character when `C` is not topologically perfect -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open scoped Topology

/-- A nontrivial finite abelian group has a nontrivial character to some `𝔽_l`. -/
theorem exists_char_of_finite {Q : Type*} [CommGroup Q] [Finite Q] {q : Q} (hq : q ≠ 1) :
    ∃ l : ℕ, l.Prime ∧ ∃ f : Q →* Multiplicative (ZMod l), ∃ x, f x ≠ 1 := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  obtain ⟨i, -⟩ : ∃ i, e q i ≠ 1 := by
    by_contra h
    push Not at h
    exact hq ((MulEquiv.map_eq_one_iff e).mp (funext h))
  have hl : (n i).minFac.Prime := Nat.minFac_prime (hn i).ne'
  have := Fact.mk hl
  let f : Q →* Multiplicative (ZMod (n i).minFac) :=
    (AddMonoidHom.toMultiplicative
      (ZMod.castHom (Nat.minFac_dvd (n i)) (ZMod (n i).minFac)).toAddMonoidHom).comp
      ((Pi.evalMonoidHom (fun i => Multiplicative (ZMod (n i))) i).comp e.toMonoidHom)
  classical
  refine ⟨_, hl, f, e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)), ?_⟩
  intro h
  have h' : ZMod.castHom (Nat.minFac_dvd (n i)) (ZMod (n i).minFac)
      (Multiplicative.toAdd (e (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) i)) = 0 := h
  rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_same, toAdd_ofAdd, map_one] at h'
  exact one_ne_zero h'

/-- If `C` is not topologically perfect, it has a nontrivial continuous character to some
`𝔽_l`. -/
theorem exists_char {X : Ext} (h : (commutator X.C).topologicalClosure ≠ ⊤) :
    ∃ l : ℕ, l.Prime ∧ ∃ (y : W X l) (c : X.C), y.1 c ≠ 0 := by
  obtain ⟨c, hc⟩ : ∃ c : X.C, c ∉ closure (commutator X.C : Set X.C) := by
    by_contra hne
    push Not at hne
    exact h (eq_top_iff.mpr fun c _ => hne c)
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.mp (isClosed_closure (s := (commutator X.C : Set X.C))).isOpen_compl
  have hcU : (c : X.E) ∈ U := (Set.ext_iff.mp hUe c).mpr hc
  obtain ⟨H, hH, hHU⟩ := X.basisE ((fun x => (c : X.E) * x) ⁻¹' U)
    ((hU.preimage (by fun_prop)).mem_nhds (by simpa using hcU))
  have hdis : ∀ d : X.C, (c : X.E)⁻¹ * d ∈ H → d ∉ commutator X.C := fun d hd hdc => by
    have : (d : X.E) ∈ U := by simpa using hHU hd
    exact (Set.ext_iff.mp hUe d).mp this (subset_closure hdc)
  have : CompactSpace X.C := isCompact_iff_compactSpace.mp X.compact_C
  let H' : Subgroup X.C := H.subgroupOf X.C
  have hH' : IsOpen (H' : Set X.C) := hH.preimage continuous_subtype_val
  have : Finite (X.C ⧸ H') := Subgroup.quotient_finite_of_isOpen H' hH'
  have : H'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N : Subgroup X.C := H'.normalCore
  have hN : IsOpen (N : Set X.C) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (H'.normalCore_isClosed (Subgroup.isClosed_of_isOpen _ hH'))
  let pr : X.C →* _root_.Group.Abelianization (X.C ⧸ N) := _root_.Group.Abelianization.of.comp (QuotientGroup.mk' N)
  have hpr : pr c ≠ 1 := by
    intro h1
    have h2 : (c : X.C ⧸ N) ∈ commutator (X.C ⧸ N) := (QuotientGroup.eq_one_iff _).mp h1
    rw [commutator_def, ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      ← Subgroup.map_commutator, ← commutator_def] at h2
    obtain ⟨d, hd, hdc⟩ := h2
    have h3 : d⁻¹ * c ∈ N := QuotientGroup.eq.mp hdc
    have h4 : (c : X.E)⁻¹ * d ∈ H := by
      have h5 : c⁻¹ * d ∈ N := by simpa using N.inv_mem h3
      exact H'.normalCore_le h5
    exact hdis d h4 hd
  have : Finite (_root_.Group.Abelianization (X.C ⧸ N)) :=
    Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  obtain ⟨l, hl, f, x, hx⟩ := exists_char_of_finite hpr
  have hsurj : Function.Surjective pr :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)
  obtain ⟨d, rfl⟩ := hsurj x
  let K : Subgroup X.C := (f.comp pr).ker
  have hK : IsOpen (K : Set X.C) := Subgroup.isOpen_mono (H₁ := N) (fun k hk => by
    have : pr k = 1 := by
      change _root_.Group.Abelianization.of (k : X.C ⧸ N) = 1
      rw [(QuotientGroup.eq_one_iff k).mpr hk, map_one]
    simp [K, this]) hN
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp hK
  have hV1 : (1 : X.E) ∈ V := (Set.ext_iff.mp hVe 1).mpr K.one_mem
  obtain ⟨O, hO, hOV⟩ := X.basisE V (hV.mem_nhds hV1)
  exact ⟨l, hl, ⟨fun k => Multiplicative.toAdd (f (pr k)), fun a b => by simp,
    O, hO, fun k hk => (Set.ext_iff.mp hVe k).mp (hOV hk)⟩, d, hx⟩

end LayerExclusion.AB
end
