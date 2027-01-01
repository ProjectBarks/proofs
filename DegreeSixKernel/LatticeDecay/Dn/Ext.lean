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
public import DegreeSixKernel.LatticeDecay.Dn.Step
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Bundled finite extensions of number fields and the adjunction of one root. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LatticeDecay.Dn

open NumberField Module Polynomial

/-- A bundled finite extension of the field `K`. -/
structure Ext (K : Type) [Field K] where
  M : Type
  [field : Field M]
  [nf : NumberField M]
  [alg : Algebra K M]

attribute [instance] Ext.field Ext.nf Ext.alg

/-- `K` as an extension of itself. -/
def Ext.self (K : Type) [Field K] [NumberField K] : Ext K := ⟨K⟩

/-- Composition of extensions. -/
noncomputable def Ext.comp {K : Type} [Field K] (E : Ext K) (F : Ext E.M) : Ext K :=
  @Ext.mk K _ F.M _ _ ((algebraMap E.M F.M).comp (algebraMap K E.M)).toAlgebra

instance {K : Type} [Field K] (E : Ext K) (F : Ext E.M) : Algebra E.M (E.comp F).M := F.alg

instance {K : Type} [Field K] (E : Ext K) (F : Ext E.M) : IsScalarTower K E.M (E.comp F).M :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The number of residue maps. -/
noncomputable def cnt (K : Type) [Field K] (p : ℕ) : ℕ := Nat.card (Res K p)

/-- `c` counts the residue maps of some number field of degree at most `D` and root
discriminant at most `R`. -/
def IsCnt (D R : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K ≤ D ∧ DiscLe K R ∧ c = cnt K

theorem isCnt (K : Type) [Field K] [NumberField K] {D R : ℕ} (hD : finrank ℚ K ≤ D)
    (hR : DiscLe K R) : IsCnt D R (cnt K) := ⟨K, _, _, hD, hR, rfl⟩

theorem IsCnt.mono {D R D' R' : ℕ} {c : ℕ → ℕ} (h : IsCnt D R c) (hD : D ≤ D') (hR : R ≤ R') :
    IsCnt D' R' c := by
  obtain ⟨K, _, _, h1, h2, rfl⟩ := h
  exact isCnt K (h1.trans hD) (h2.mono hR)

section
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem aeval_coe (α : 𝓞 M) (P : (𝓞 K)[X]) :
    ((aeval α P : 𝓞 M) : M) = aeval (α : M) (P.map (algebraMap (𝓞 K) K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algebraMap_apply M α P).symm

theorem aeval_eq_zero_iff (α : 𝓞 M) (P : (𝓞 K)[X]) :
    aeval α P = 0 ↔ aeval (α : M) (P.map (algebraMap (𝓞 K) K)) = 0 := by
  rw [← aeval_coe]; exact RingOfIntegers.ext_iff

theorem finrank_le_of_root {α : 𝓞 M} (hα : Algebra.adjoin K {(α : M)} = ⊤) {P : (𝓞 K)[X]}
    (hP : P.Monic) (h : aeval α P = 0) : finrank K M ≤ P.natDegree := by
  rw [← natDegree_minpoly_eq α hα]
  exact natDegree_le_of_dvd
    (minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral (𝓞 K) M α) h) hP.ne_zero

/-- If `P` splits with distinct roots modulo `φ`, then `φ` has `[M : K]` extensions. -/
theorem fib_eq_of_splits {α : 𝓞 M} (hα : Algebra.adjoin K {(α : M)} = ⊤) {P : (𝓞 K)[X]}
    (hP : P.Monic) (h : aeval α P = 0) {m : ℕ} (hm : (m : 𝓞 M) ∈ conductor (𝓞 K) α)
    {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ m) (φ : Res K p) (hs : (P.map φ).Splits)
    (hn : (P.map φ).roots.Nodup) : fib M φ = finrank K M := by
  classical
  refine le_antisymm (fib_le hα hm hp φ) ?_
  have hint : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) M α
  have hd : (minpoly (𝓞 K) α).map φ ∣ P.map φ :=
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hint h)
  have h0 : P.map φ ≠ 0 := (hP.map φ).ne_zero
  calc finrank K M = ((minpoly (𝓞 K) α).map φ).roots.toFinset.card := by
        rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_of_le (roots.le_of_dvd h0 hd) hn),
          ← (hs.of_dvd h0 hd).natDegree_eq_card_roots, (minpoly.monic hint).natDegree_map,
          natDegree_minpoly_eq α hα]
    _ ≤ _ := le_fib hm hp φ _ fun r hr => by
        rw [← eval_map]; exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)

end

/-- Adjoin one root of a nonconstant monic polynomial. -/
theorem exists_ext {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X]} (hP : P.Monic)
    (hd : P.natDegree ≠ 0) :
    ∃ (E : Ext K) (α : 𝓞 E.M), aeval α P = 0 ∧ Algebra.adjoin K {(α : E.M)} = ⊤ := by
  set Q := P.map (algebraMap (𝓞 K) K)
  have hQ : Q.Monic := hP.map _
  have hQd : Q.natDegree ≠ 0 := by rwa [hP.natDegree_map]
  obtain ⟨g, hg, hgQ⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h => hQd (natDegree_eq_zero_of_isUnit h)) hQ.ne_zero
  have : Fact (Irreducible g) := ⟨hg⟩
  have : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have : NumberField (AdjoinRoot g) := NumberField.of_module_finite K _
  have hroot : aeval (AdjoinRoot.root g) Q = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hgQ (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have hint : IsIntegral ℤ (AdjoinRoot.root g) := by
    rw [aeval_map_algebraMap] at hroot
    exact isIntegral_trans _ ⟨P, hP, hroot⟩
  exact ⟨⟨AdjoinRoot g⟩, ⟨_, hint⟩, (aeval_eq_zero_iff _ _).mpr hroot, AdjoinRoot.adjoinRoot_eq_top⟩

end LatticeDecay.Dn
end
