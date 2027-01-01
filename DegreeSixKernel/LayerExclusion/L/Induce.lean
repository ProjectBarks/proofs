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
public import DegreeSixKernel.LayerExclusion.L.Endgame
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The criterion passes to a subgroup of finite index -/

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

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

section
variable {Γ : Type} [Group Γ]

/-- The preimage of a set under a surjective homomorphism has the same density. -/
theorem card_preimage_mul {R Q : Type} [Group R] [Group Q] (ψ : R →* Q)
    (hψ : Function.Surjective ψ) (S : Set Q) :
    Nat.card (ψ ⁻¹' S) * Nat.card Q = Nat.card S * Nat.card R := by
  let e := QuotientGroup.quotientKerEquivOfSurjective ψ hψ
  have h1 : Nat.card (ψ ⁻¹' S) = Nat.card (ψ.ker × S) :=
    (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet ψ.ker (e ⁻¹' S))).trans
      (Nat.card_congr (Equiv.prodCongr (Equiv.refl _) (e.toEquiv.subtypeEquiv fun _ => Iff.rfl)))
  rw [h1, Nat.card_prod, ← Nat.card_congr e.toEquiv,
    Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker]; ring

/-- The core of the kernel of a finite quotient of a subgroup of index `k` has index at most
`(k |Q|)^k`. -/
theorem index_core_le (H : Subgroup Γ) [H.FiniteIndex] {Q : Type} [Group Q] [Finite Q]
    (f : H →* Q) (hf : Function.Surjective f) :
    (f.ker.map H.subtype).normalCore.index ≤ (Nat.card Q * H.index) ^ H.index := by
  classical
  have := Fintype.ofFinite (Γ ⧸ H)
  set K := f.ker.map H.subtype
  have hK : K.index = Nat.card Q * H.index := by
    rw [Subgroup.index_map_subtype, Subgroup.index_ker, MonoidHom.range_eq_top.2 hf,
      Subgroup.card_top]
  have : K.FiniteIndex := ⟨by
    rw [hK]; exact mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero⟩
  let C : Γ ⧸ H → Subgroup Γ := fun r => K.comap (MulAut.conj r.out⁻¹).toMonoidHom
  have hC : ∀ r, (C r).index = K.index := fun r => Subgroup.index_comap_of_surjective _
    (MulAut.conj r.out⁻¹).surjective
  have hle : (⨅ r, C r) ≤ K.normalCore := fun x hx b => by
    let r : Γ ⧸ H := ((b⁻¹ : Γ) : Γ ⧸ H)
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H b⁻¹
    have hx' : r.out⁻¹ * x * r.out⁻¹⁻¹ ∈ K := Subgroup.mem_iInf.1 hx r
    obtain ⟨y, hy, hyx⟩ := hx'
    refine ⟨h * y * h⁻¹, (MonoidHom.normal_ker f).conj_mem y hy h, ?_⟩
    rw [map_mul, map_mul, map_inv, hyx, hh]; simp only [Subgroup.coe_subtype]; group
  have h0 : (⨅ r, C r).index ≠ 0 := Subgroup.index_iInf_ne_zero fun r => by
    rw [hC]; exact Subgroup.FiniteIndex.index_ne_zero
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Subgroup.index_dvd_of_le hle)).trans
    ((Subgroup.index_iInf_le C).trans ?_)
  simp only [hC, hK, Finset.prod_const, Finset.card_univ]
  rw [Subgroup.index_eq_card (H := H), Nat.card_eq_fintype_card (α := Γ ⧸ H)]

/-- `NoCover` for `Γ` gives `NoCover` for a subgroup of finite index containing the good
elements. -/
theorem noCover_sub {ok : Place → Prop} {good : Place → Set Γ} (hcrit : NoCover ok good)
    (H : Subgroup Γ) [H.FiniteIndex] (hH : ∀ v, ok v → good v ⊆ H) :
    NoCover ok fun v => (Subtype.val ⁻¹' good v : Set H) := by
  intro C₅ hC₅
  set k : ℝ := (H.index : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  filter_upwards [hcrit (C₅ + 1) (by positivity), eventually_ge_atTop (max 1 (k * (1 + k)))]
    with T ⟨v, hv, hvT, hno⟩ hT
  refine ⟨v, hv, hvT, fun Q _ _ f hf Inv hlog hInv hsub => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTk : k * (1 + k) ≤ T := le_trans (le_max_right _ _) hT
  have : (f.ker.map H.subtype).FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  set N := (f.ker.map H.subtype).normalCore
  let φ : H →* Γ ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker : φ.rangeRestrict.ker ≤ f.ker := fun h hh => by
    have h1 : (h : Γ) ∈ N := (QuotientGroup.eq_one_iff _).1
      (congrArg Subtype.val (MonoidHom.mem_ker.1 hh))
    exact (Subgroup.mem_map_iff_mem H.subtype_injective).1 (Subgroup.normalCore_le _ h1)
  let ψ : φ.range →* Q := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨f, hker⟩
  have hψf : ∀ h, ψ (φ.rangeRestrict h) = f h := fun h =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ h
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨h, rfl⟩ := hf q; exact ⟨_, hψf h⟩
  refine hno (Γ ⧸ N) (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (Subtype.val '' (ψ ⁻¹' Inv)) ?_ ?_ fun g hg => ⟨φ.rangeRestrict ⟨g, hH v hv hg⟩, ?_, rfl⟩
  · have hQ0 : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
    have hN0 : (0 : ℝ) < Nat.card (Γ ⧸ N) := by exact_mod_cast Nat.card_pos
    have hi0 : (0 : ℝ) < H.index := by
      exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))
    have h1 : (Nat.card (Γ ⧸ N) : ℝ) ≤ ((Nat.card Q : ℝ) * H.index) ^ H.index := by
      exact_mod_cast index_core_le H f hf
    have h2 := Real.log_le_log hN0 h1
    rw [Real.log_pow, Real.log_mul hQ0.ne' hi0.ne', ← hk] at h2
    have h3 : Real.log H.index ≤ k := (Real.log_le_sub_one_of_pos hi0).trans (by linarith)
    have h4 : 1 ≤ T ^ C₅ := Real.one_le_rpow hT1 hC₅.le
    rw [Real.rpow_add_one (by positivity)]
    have h5 : Real.log (Nat.card Q) + Real.log H.index ≤ (1 + k) * T ^ C₅ := by nlinarith
    calc _ ≤ k * (Real.log (Nat.card Q) + Real.log H.index) := h2
      _ ≤ k * ((1 + k) * T ^ C₅) := by gcongr
      _ = T ^ C₅ * (k * (1 + k)) := by ring
      _ ≤ _ := by gcongr
  · rw [Nat.card_image_of_injective Subtype.val_injective]
    have hQ0 : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
    have h1 : (Nat.card (ψ ⁻¹' Inv) : ℝ) * Nat.card Q = Nat.card Inv * Nat.card φ.range := by
      exact_mod_cast card_preimage_mul ψ hψ Inv
    have h2 : (Nat.card φ.range : ℝ) ≤ Nat.card (Γ ⧸ N) := by
      exact_mod_cast Subgroup.card_le_card_group _
    refine le_of_mul_le_mul_right ?_ hQ0
    rw [h1]
    calc _ ≤ Real.exp (-T) * Nat.card Q * Nat.card (Γ ⧸ N) := by gcongr
      _ = _ := by ring
  · rw [Set.mem_preimage, hψf]; exact hsub hg
end

end

end LayerExclusion.L
end
