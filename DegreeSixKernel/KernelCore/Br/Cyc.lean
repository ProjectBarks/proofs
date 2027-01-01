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
public import DegreeSixKernel.KernelCore.Br.Dual2
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conclusions for a completion with cyclic abelianized kernel -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open KernelCore.Gr.Abs

/-- `Q` is cyclic of order `r`. -/
def CycOf (Q : Type) [Group Q] (r : ℕ) : Prop :=
  ∃ g : Q, (∀ j : ℕ, g ^ j = 1 ↔ r ∣ j) ∧ ∀ x : Q, ∃ j : ℕ, g ^ j = x

namespace CycOf

variable {Q Q' : Type} [Group Q] [Group Q'] {r : ℕ} (h : CycOf Q r)
include h

theorem exists_gen : ∃ g : Q, orderOf g = r ∧ ∀ x, x ∈ Subgroup.zpowers g := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((h1 r).2 dvd_rfl))
    ((h1 _).1 (pow_orderOf_eq_one g)), fun x ↦ ?_⟩
  obtain ⟨j, rfl⟩ := h2 x
  exact pow_mem (Subgroup.mem_zpowers g) j

theorem isCyclic : IsCyclic Q := ⟨h.exists_gen.imp fun _ h ↦ h.2⟩

theorem card : Nat.card Q = r := by
  obtain ⟨g, rfl, hg⟩ := h.exists_gen
  exact (orderOf_eq_card_of_forall_mem_zpowers hg).symm

theorem finite (hr : 0 < r) : Finite Q := Nat.finite_of_card_ne_zero (h.card ▸ hr.ne')

theorem exists_hom (hr : 0 < r) [Finite Q'] [IsCyclic Q'] (hd : r ∣ Nat.card Q') :
    ∃ f : Q' →* Q, Function.Surjective f := by
  obtain ⟨g, rfl, hg⟩ := h.exists_gen
  obtain ⟨g', hg'⟩ := IsCyclic.exists_generator (α := Q')
  rw [← orderOf_eq_card_of_forall_mem_zpowers hg'] at hd
  refine ⟨monoidHomOfForallMemZpowers hg' hd, fun x ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hg x
  exact ⟨g' ^ j, by rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen]⟩

/-- The dual of a finite cyclic discrete group. -/
theorem dual (hr : 0 < r) [TopologicalSpace Q] [DiscreteTopology Q] :
    CycOf (PontryaginDual Q) r := by
  obtain ⟨g, hg, hgen⟩ := h.exists_gen
  let t : Multiplicative I →* Circle :=
    { toFun := fun x ↦ AddCircle.toCircle x.toAdd
      map_one' := AddCircle.toCircle_zero
      map_mul' := fun x y ↦ AddCircle.toCircle_add _ _ }
  have ht : Function.Injective t := AddCircle.injective_toCircle one_ne_zero
  have ho : ∀ j : ℕ, t (.ofAdd (gen r)) ^ j = 1 ↔ r ∣ j := fun j ↦ by
    rw [← map_pow, ← map_one t, ht.eq_iff]; exact gen_nsmul_eq_zero hr j
  have hd : orderOf (t (.ofAdd (gen r))) ∣ orderOf g :=
    orderOf_dvd_of_pow_eq_one ((ho _).2 hg.symm.dvd)
  let φ : PontryaginDual Q := (⟨monoidHomOfForallMemZpowers hgen hd,
    continuous_of_discreteTopology⟩ : Q →ₜ* Circle)
  have hφ : φ g = t (.ofAdd (gen r)) := monoidHomOfForallMemZpowers_apply_gen hgen hd
  have hext : ∀ ψ ψ' : PontryaginDual Q, ψ g = ψ' g → ψ = ψ' := fun ψ ψ' e ↦
    PontryaginDual.ext fun x ↦ by
      obtain ⟨j, rfl⟩ := hgen x
      rw [map_zpow, map_zpow, e]
  let ev : PontryaginDual Q →* Circle :=
    { toFun := fun ψ ↦ ψ g, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hev : ev φ = t (.ofAdd (gen r)) := hφ
  refine ⟨φ, fun j ↦ ⟨fun e ↦ (ho j).1 ?_, fun e ↦ hext _ _ (show ev (φ ^ j) = ev 1 from ?_)⟩,
    fun ψ ↦ ?_⟩
  · rw [← hev, ← map_pow, e, map_one]
  · rw [map_pow, hev, (ho j).2 e, map_one]
  · obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective (ψ g)
    rw [AddCircle.homeomorphCircle_apply] at hx
    have hx' : t (.ofAdd x) = ev ψ := hx
    have h0 : r • x = 0 := by
      have : t (.ofAdd (r • x)) = t 1 := by
        rw [ofAdd_nsmul, map_pow, hx', ← map_pow, map_one]

        have : ev (ψ ^ r) = ψ (g ^ r) := by rw [map_pow, map_pow]; rfl
        change ev (ψ ^ r) = 1
        rw [this, ← hg, pow_orderOf_eq_one, map_one]
      exact ht this
    obtain ⟨j, rfl⟩ := exists_nsmul_gen hr h0
    exact ⟨j, hext _ _ (show ev (φ ^ j) = ev ψ by
 rw [map_pow, hev, ← hx', ofAdd_nsmul, map_pow])⟩

end CycOf

theorem cycOf_mult {M : Type} [AddCommGroup M] {H : AddSubgroup M} {r : ℕ} {m : M} (hm : m ∈ H)
    (h1 : ∀ j : ℕ, j • m = 0 ↔ r ∣ j) (h2 : ∀ m' ∈ H, ∃ j : ℕ, j • m = m') :
    CycOf (Multiplicative H) r :=
  ⟨.ofAdd ⟨m, hm⟩, fun j ↦ (show (j • (⟨m, hm⟩ : H) = 0) ↔ _ from Subtype.ext_iff).trans (h1 j),
    fun x ↦ (h2 _ x.toAdd.2).imp fun j hj ↦ (Subtype.ext hj : j • (⟨m, hm⟩ : H) = x.toAdd)⟩

namespace Cov

variable {G A E : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {X : Cov G A E}

instance : X.D.Normal := Subgroup.is_normal_topologicalClosure _

/-- Build `Cyc` from a generator of order dividing `m`. -/
theorem nonempty_cyc {c : E} (hc : c ∈ X.C) {m : ℕ} (hm : 0 < m) (hcm : c ^ m ∈ X.D)
    (hgen : ∀ d ∈ X.C, ∃ i : ℕ, (c ^ i)⁻¹ * d ∈ X.D) :
    ∃ Z : X.Cyc, Z.r ∣ m := by
  let q : E ⧸ X.D := c
  have hd : orderOf q ∣ m := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hcm)
  exact ⟨⟨c, hc, orderOf q, Nat.pos_of_dvd_of_pos hd hm, hgen, fun i ↦ by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]⟩, hd⟩

variable (X) in
/-- `C/D`. -/
abbrev Ab : Subgroup (E ⧸ X.D) := X.C.map (QuotientGroup.mk' X.D)

theorem ab_le_center (h : X.Cen) : X.Ab ≤ Subgroup.center _ := by
  rintro _ ⟨c, hc, rfl⟩
  refine Subgroup.mem_center_iff.2 fun y ↦ ?_
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective y
  have := (QuotientGroup.eq_one_iff _).2 (h e c hc)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
  exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)

theorem Cyc.cycOf (Z : X.Cyc) : CycOf X.Ab Z.r := by
  refine ⟨⟨Z.c, Z.c, Z.hc, rfl⟩, fun j ↦ ?_, ?_⟩
  · rw [← Z.ord, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, Subtype.ext_iff]; rfl
  · rintro ⟨_, d, hd, rfl⟩
    obtain ⟨i, hi⟩ := Z.gen d hd
    exact ⟨i, Subtype.ext (by
      change (Z.c : E ⧸ X.D) ^ i = d
      rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.2 hi)⟩

/-- The conclusions, abstractly. -/
theorem concl [T2Space A] [T2Space E] (Z : X.Cyc) (hcen : X.Cen) (hD0 : X.D = ⊥)
    (hM : CycOf (Multiplicative X.Mk) Z.r)
    [TopologicalSpace (Multiplicative X.Mk)]
    [DiscreteTopology (Multiplicative X.Mk)] :
    X.C ≤ Subgroup.center E ∧ Finite X.C ∧
      Nonempty (X.C ≃ₜ* PontryaginDual (Multiplicative X.Mk)) ∧ Nat.card X.C = Z.r := by
  have := hM.finite Z.hr
  have hD := hM.dual Z.hr
  have hA : CycOf X.C Z.r := by
    refine ⟨⟨Z.c, Z.hc⟩, fun j ↦ ?_, fun d ↦ ?_⟩
    · rw [← Z.ord, hD0, Subgroup.mem_bot, Subtype.ext_iff]; rfl
    · obtain ⟨i, hi⟩ := Z.gen d d.2
      rw [hD0, Subgroup.mem_bot, inv_mul_eq_one] at hi
      exact ⟨i, Subtype.ext hi⟩
  have := hA.finite Z.hr
  have := hA.isCyclic
  have := hD.isCyclic
  let e := mulEquivOfCyclicCardEq (hA.card.trans hD.card.symm)
  refine ⟨fun c hc ↦ Subgroup.mem_center_iff.2 fun y ↦ ?_, inferInstance, ⟨{ e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }⟩, hA.card⟩
  have := hcen y c hc
  rw [hD0, Subgroup.mem_bot] at this
  exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this)

end Cov

end

end KernelCore.Br
end
