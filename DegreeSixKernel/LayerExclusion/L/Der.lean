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
public import DegreeSixKernel.LayerExclusion.L.Ext2
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The derived group of the preimage of `G_v` in `Ec` -/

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

open scoped commutatorElement

variable {Z : Setup}

/-- A finite-index subgroup of `D ≤ E`, where `[E : D]` is finite, contains a finite-index
normal subgroup of `E`. -/
theorem exists_normal_le {G : Type*} [Group G] {E D : Subgroup G} (hDE : D ≤ E)
    (hidx : (D.subgroupOf E).FiniteIndex) (H : Subgroup D) (hH : H.FiniteIndex) :
    ∃ N : Subgroup E, N.FiniteIndex ∧ ∀ x ∈ N, ∃ h : (x : G) ∈ D, (⟨x, h⟩ : D) ∈ H := by
  let D' := D.subgroupOf E
  let f : D' →* D := (E.subtype.comp D'.subtype).codRestrict D fun x => x.2
  have hf : Function.Surjective f := fun d => ⟨⟨⟨d, hDE d.2⟩, d.2⟩, rfl⟩
  have : (H.comap f).FiniteIndex := ⟨by rw [Subgroup.index_comap_of_surjective _ hf]; exact hH.1⟩
  let H' := (H.comap f).map D'.subtype
  have : H'.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hidx.1⟩
  refine ⟨H'.normalCore, inferInstance, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := H'.normalCore_le hx
  exact ⟨y.2, hy⟩

namespace Ctx
variable (W : Ctx Z)

/-- The preimage of `G_v` in `Ec`. -/
def Ev (v : Place) : Subgroup W.Ec := (W.X.incl v).range.comap W.π

/-- Its derived group. -/
def Dv' (v : Place) : Subgroup W.Ec := ⁅W.Ev v, W.Ev v⁆

instance (v : Place) : (W.Ev v).Normal := by
  have := W.normal_range v; unfold Ev; infer_instance

instance (v : Place) : (W.Dv' v).Normal := by unfold Dv'; infer_instance

theorem Dv'_le (v : Place) : W.Dv' v ≤ W.Ev v := Subgroup.commutator_le_left _ _

theorem cEc_mem_Ev {v : Place} {b : W.Ec} (hb : b ∈ W.Ev v) : W.cEc b ∈ W.Ev v := by
  obtain ⟨g, hg⟩ := hb
  exact ⟨Inv.cV W.I v g, by rw [π_cEc, ← hg, cA_incl]⟩

theorem cEc_mem_Dv' {v : Place} {b : W.Ec} (hb : b ∈ W.Dv' v) : W.cEc b ∈ W.Dv' v := by
  have : (W.Dv' v).map W.cEc ≤ W.Dv' v := by
    rw [Dv', Subgroup.map_commutator]
    have : (W.Ev v).map W.cEc ≤ W.Ev v := by rintro _ ⟨b, hb, rfl⟩; exact W.cEc_mem_Ev hb
    exact Subgroup.commutator_mono this this
  exact this ⟨b, hb, rfl⟩

/-- The derived group of a subgroup mapping onto `G_v` maps onto `G_v`. -/
theorem exists_mem_commutator {v : Place} (hv : ¬ Z.An v) {H : Subgroup W.Ec}
    (hH : ∀ g, ∃ b ∈ H, W.π b = W.X.incl v g) (g : Z.Gv v) :
    ∃ b ∈ ⁅H, H⁆, W.π b = W.X.incl v g := by
  have htop : commutator (Z.Gv v) ≤ ((⁅H, H⁆).map W.π).comap (W.X.incl v) := by
    rw [commutator_def]
    refine Subgroup.commutator_le.2 fun x _ y _ => ?_
    obtain ⟨a, ha, hax⟩ := hH x
    obtain ⟨b, hb, hby⟩ := hH y
    exact ⟨_, Subgroup.commutator_mem_commutator ha hb, by
      rw [map_commutatorElement, map_commutatorElement, hax, hby]⟩
  rw [W.loc.perfect v hv, top_le_iff] at htop
  obtain ⟨b, hb, e⟩ := htop ▸ Subgroup.mem_top g
  exact ⟨b, hb, e⟩

theorem exists_mem_Dv' {v : Place} (hv : ¬ Z.An v) (g : Z.Gv v) :
    ∃ b ∈ W.Dv' v, W.π b = W.X.incl v g :=
  W.exists_mem_commutator hv (fun g => ⟨W.cen2.lf (W.X.incl v g),
    show W.π _ ∈ (W.X.incl v).range from ⟨g, (W.cen2.π_lf _).symm⟩, W.cen2.π_lf _⟩) g

theorem exists_cen_of_Ev {v : Place} {H : Subgroup W.Ec}
    (hH : ∀ g, ∃ b ∈ H, W.π b = W.X.incl v g) {b : W.Ec} (hb : b ∈ W.Ev v) :
    ∃ a ∈ H, ∃ z, W.π z = 1 ∧ b = a * z := by
  obtain ⟨g, hg⟩ := hb
  obtain ⟨a, ha, e⟩ := hH g
  exact ⟨a, ha, Cen2.exists_of_eq (e.trans hg)⟩

/-- `Dv'` lies in the derived group of every subgroup mapping onto `G_v`. -/
theorem Dv'_le_commutator {v : Place} {H : Subgroup W.Ec}
    (hH : ∀ g, ∃ b ∈ H, W.π b = W.X.incl v g) : W.Dv' v ≤ ⁅H, H⁆ := by
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  obtain ⟨a', ha', z, hz, e1⟩ := W.exists_cen_of_Ev hH ha
  obtain ⟨b', hb', w, hw, e2⟩ := W.exists_cen_of_Ev hH hb
  have h1 : W.π a = W.π a' := by simp [e1, hz]
  have h2 : W.π b = W.π b' := by simp [e2, hw]
  change cm a b ∈ _
  rw [W.cen2.cm_congr h1 h2]
  exact Subgroup.commutator_mem_commutator ha' hb'

/-- A generator of `Zc`. -/
theorem exists_zc : ∃ z : W.Ec, W.π z = 1 ∧ ∀ w, W.π w = 1 → w = 1 ∨ w = z := by
  obtain ⟨c, hc, -, h⟩ := W.exists_gen
  refine ⟨W.qc c, hc, fun w hw => ?_⟩
  obtain ⟨w, rfl⟩ := W.qc_surj w
  exact (h w hw).imp W.qc_eq_one.2 fun h => (W.qc_eq.2 h).symm

theorem finiteIndex_Dv' {v : Place} (hv : ¬ Z.An v) :
    ((W.Dv' v).subgroupOf (W.Ev v)).FiniteIndex := by
  obtain ⟨z, hz, h⟩ := W.exists_zc
  have hzE : z ∈ W.Ev v := ⟨1, by rw [hz, map_one]⟩
  let Q := W.Ev v ⧸ (W.Dv' v).subgroupOf (W.Ev v)
  have : Finite Q := Finite.of_surjective
    (fun s : Bool => if s then ((⟨z, hzE⟩ : W.Ev v) : Q) else 1) fun q => by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha, w, hw, e⟩ := W.exists_cen_of_Ev (W.exists_mem_Dv' hv) b.2
      have ha1 : ((⟨a, W.Dv'_le v ha⟩ : W.Ev v) : Q) = 1 := (QuotientGroup.eq_one_iff _).2 ha
      rcases h w hw with rfl | rfl
      · refine ⟨false, ?_⟩
        rw [show b = ⟨a, W.Dv'_le v ha⟩ from Subtype.ext (by rw [e, mul_one]), ha1]; rfl
      · refine ⟨true, ?_⟩
        rw [show b = ⟨a, W.Dv'_le v ha⟩ * ⟨w, hzE⟩ from Subtype.ext e, QuotientGroup.mk_mul, ha1,
          one_mul]; rfl
  exact Subgroup.finiteIndex_of_finite_quotient

/-- `Dv'` has no proper subgroup of finite index. -/
theorem noFiniteIndex_Dv' {v : Place} (hv : ¬ Z.An v) (H : Subgroup (W.Dv' v))
    (hH : H.FiniteIndex) : H = ⊤ := by
  obtain ⟨N, hN, hle⟩ := exists_normal_le (W.Dv'_le v) (W.finiteIndex_Dv' hv) H hH
  let N' := N.map (W.Ev v).subtype
  let f : W.Ev v →* (W.X.incl v).range := W.π.subgroupComap _
  have hf : Function.Surjective f := fun ⟨x, hx⟩ =>
    ⟨⟨W.cen2.lf x, show W.π _ ∈ (W.X.incl v).range by rwa [W.cen2.π_lf]⟩, Subtype.ext (W.cen2.π_lf x)⟩
  have : (N.map f).FiniteIndex := ⟨fun h0 => by
    have h1 := Subgroup.index_map_dvd N hf
    rw [h0, zero_dvd_iff] at h1
    exact hN.1 h1⟩
  have htop := W.noFiniteIndex_range hv (N.map f) this
  have hsurj : ∀ g, ∃ b ∈ N', W.π b = W.X.incl v g := fun g => by
    obtain ⟨b, hb, e⟩ : (⟨_, g, rfl⟩ : (W.X.incl v).range) ∈ N.map f := htop ▸ Subgroup.mem_top _
    exact ⟨b, ⟨b, hb, rfl⟩, congrArg Subtype.val e⟩
  refine eq_top_iff.2 fun d _ => ?_
  obtain ⟨x, hx, e⟩ := (Subgroup.commutator_le_self N') (W.Dv'_le_commutator hsurj d.2)
  obtain ⟨h, h'⟩ := hle x hx
  rwa [show d = ⟨x, h⟩ from Subtype.ext e.symm]

/-- `Dv'` inside `Ec ⋊ ⟨c⟩`. -/
abbrev DT (v : Place) : Subgroup W.TB := (W.Dv' v).map Tw.inl

theorem conj_inl (x : W.TB) (b : W.Ec) : x * Tw.inl b * x⁻¹ = Tw.inl (x.g * ap x.b b * x.g⁻¹) := by
  obtain ⟨g, _ | _⟩ := x <;>
    exact Tw.ext (by simp [Tw.mul_g, Tw.mul_b, Tw.inv_g, mul_assoc]) rfl

instance (v : Place) : (W.DT v).Normal := ⟨by
  rintro _ ⟨b, hb, rfl⟩ x
  rw [conj_inl]
  refine ⟨_, Subgroup.Normal.conj_mem (H := W.Dv' v) _ ?_ _, rfl⟩
  cases x.b
  exacts [hb, W.cEc_mem_Dv' hb]⟩

theorem noFiniteIndex_DT {v : Place} (hv : ¬ Z.An v) (H : Subgroup (W.DT v))
    (hH : H.FiniteIndex) : H = ⊤ := by
  let f := (Tw.inl (G := W.Ec)).subgroupMap (W.Dv' v)
  have hf := (Tw.inl (G := W.Ec)).subgroupMap_surjective (W.Dv' v)
  have h1 : (H.comap f).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap_of_surjective _ hf]; exact hH.1⟩
  have h2 := Subgroup.map_comap_eq_self_of_surjective hf H
  rw [W.noFiniteIndex_Dv' hv _ h1, Subgroup.map_top_of_surjective _ hf] at h2
  exact h2.symm

theorem cc_mul_inl {G : Type} [Group G] [Inv2 G] (b : G) :
    (Tw.cc : Tw G) * Tw.inl b = Tw.inl (Inv2.c b) * Tw.cc := by
  rw [← Tw.conj_cc, inv_mul_cancel_right]

end Ctx

end

end LayerExclusion.L
end
