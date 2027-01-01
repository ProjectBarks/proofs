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
public import DegreeSixKernel.LayerExclusion.L.Cen
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The central quotient of the kernel -/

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

instance normalC0 (X : Completion Z) : X.C0.Normal := Subgroup.is_normal_topologicalClosure _

/-- `G` is isotropic where `D` splits. -/
theorem not_an_of_model {v : Place} (M : MatModel Z v) : ¬ Z.An v := fun h => by
  let i : Fin Z.n := ⟨0, by have := Z.five_le; omega⟩
  let j : Fin Z.n := ⟨1, by have := Z.five_le; omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let m : Mat Z.n (Kv v) := Matrix.single i i 1
  have hm : M.ψ.symm m ≠ 0 := fun h0 => by
    have := congrFun (congrFun (M.ψ.symm.injective (h0.trans (map_zero _).symm)) i) i
    simp [m] at this
  have hu := (h _ hm).map M.ψ
  rw [AlgEquiv.apply_symm_apply, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_eq_zero_of_row_eq_zero j (fun k => by simp [m, hij])] at hu
  exact not_isUnit_zero hu

theorem not_an (hO : OrderApi Z) {v : Place} (hv : ¬ Z.Ram v) : ¬ Z.An v :=
  not_an_of_model (hO.model v hv).some

/-- The elements centralizing `S` modulo `N`. -/
def cenMod {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (S : Set G) : Subgroup G :=
  (Subgroup.centralizer (QuotientGroup.mk' N '' S)).comap (QuotientGroup.mk' N)

theorem mem_cenMod {G : Type*} [Group G] {N : Subgroup G} [N.Normal] {S : Set G} {x : G} :
    x ∈ cenMod N S ↔ ∀ s ∈ S, cm x s ∈ N := by
  have key : ∀ s, cm x s ∈ N ↔ Commute (QuotientGroup.mk' N x) (QuotientGroup.mk' N s) :=
    fun s => by rw [← cm_mem_ker, QuotientGroup.ker_mk']
  simp only [cenMod, Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.forall_mem_image, key]
  exact forall₂_congr fun s _ => ⟨fun h => h.symm, fun h => h.symm⟩

namespace Ctx

variable (W : Ctx Z)

theorem isClosed_C0 : IsClosed (W.X.C0 : Set W.X.E) := Subgroup.isClosed_topologicalClosure _

theorem isClosed_C : IsClosed (W.X.C : Set W.X.E) := W.api.compact_C.isClosed

theorem C0_le : W.X.C0 ≤ W.X.C :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _) W.isClosed_C

theorem isCompact_C0 : IsCompact (W.X.C0 : Set W.X.E) :=
  W.api.compact_C.of_isClosed_subset W.isClosed_C0 W.C0_le

instance : CompactSpace W.X.C0 := isCompact_iff_compactSpace.1 W.isCompact_C0

theorem cm_mem_C0 (e : W.X.E) {c : W.X.E} (hc : c ∈ W.X.C) : cm e c ∈ W.X.C0 := by
  have := Subgroup.commutator_mem_commutator hc (Subgroup.mem_top e)
  have h2 : cm c e ∈ W.X.C0 := Subgroup.le_topologicalClosure _ this
  have : cm e c = (cm c e)⁻¹ := by simp only [cm]; group
  rw [this]; exact inv_mem h2

theorem central_C0 : W.X.Central W.X.C0 := fun _ hc e => W.cm_mem_C0 e hc

theorem isLayer_C0 : W.X.IsLayer W.X.C0 := ⟨W.C0_le, inferInstance, W.isClosed_C0⟩

theorem C0_le_of_central {N : Subgroup W.X.E} (hN : IsClosed (N : Set W.X.E))
    (h : W.X.Central N) : W.X.C0 ≤ N :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun c hc e _ => by
    have : ⁅c, e⁆ = (cm e c)⁻¹ := by simp only [cm, commutatorElement_def]; group
    rw [this]; exact inv_mem (h c hc e)) hN

theorem eq_one_of_forall_K {x : W.X.A} (h : ∀ n, x ∈ W.K n) : x = 1 := by
  have hcl : IsClosed ({1} : Set W.X.A) := by
    convert W.api.closed_θ _ W.isClosed_C using 1
    ext y
    exact ⟨fun h => ⟨1, one_mem _, by rw [map_one]; exact h.symm⟩, fun ⟨c, hc, e⟩ => e ▸ hc⟩
  by_contra hx
  obtain ⟨n, hn⟩ := W.exists_K_sub (hcl.isOpen_compl.preimage (continuous_const_mul x)
    |>.mem_nhds (by simpa using hx))
  exact hn (inv_mem (h n)) (by simp)

theorem θ_cE' (e : W.X.E) : W.X.θ (W.cE e) = W.cA (W.X.θ e) :=
  inv_mul_eq_one.1 (W.eq_one_of_forall_K fun n => W.θ_cE n e)

theorem cE_mem_C {c : W.X.E} (hc : c ∈ W.X.C) : W.cE c ∈ W.X.C := by
  rw [MonoidHom.mem_ker, θ_cE', MonoidHom.mem_ker.1 hc, map_one]

theorem cE_mem_C0 {c : W.X.E} (hc : c ∈ W.X.C0) : W.cE c ∈ W.X.C0 := by
  refine (Subgroup.topologicalClosure_minimal _ (t := W.X.C0.comap W.cE) ?_
    (W.isClosed_C0.preimage W.continuous_cE)) hc
  refine Subgroup.commutator_le.2 fun c hc e _ => ?_
  rw [Subgroup.mem_comap, map_commutatorElement]
  exact Subgroup.le_topologicalClosure _
    (Subgroup.commutator_mem_commutator (W.cE_mem_C hc) (Subgroup.mem_top _))

/-! ## `Ec = Ghat / C₀` -/

/-- `Ec = Ghat / C₀`. -/
abbrev Ec : Type := W.X.E ⧸ W.X.C0

/-- `Ghat → Ec`. -/
def qc : W.X.E →* W.Ec := QuotientGroup.mk' _

/-- `Ec → G(𝔸_f)`. -/
def π : W.Ec →* W.X.A := QuotientGroup.lift _ W.X.θ W.C0_le

@[simp] theorem π_qc (e : W.X.E) : W.π (W.qc e) = W.X.θ e := rfl

theorem qc_surj : Function.Surjective W.qc := QuotientGroup.mk'_surjective _

theorem qc_eq_one {e : W.X.E} : W.qc e = 1 ↔ e ∈ W.X.C0 := QuotientGroup.eq_one_iff e

theorem qc_eq {e e' : W.X.E} : W.qc e = W.qc e' ↔ e⁻¹ * e' ∈ W.X.C0 := QuotientGroup.eq

theorem continuous_qc : Continuous W.qc := QuotientGroup.continuous_mk

theorem isOpenMap_qc : IsOpenMap W.qc := QuotientGroup.isOpenMap_coe

theorem continuous_π : Continuous W.π :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 W.X.continuous_θ

theorem isOpenMap_π : IsOpenMap W.π := fun U hU => by
  have := W.X.isOpenMap_θ _ (hU.preimage W.continuous_qc)
  rwa [show W.X.θ '' (W.qc ⁻¹' U) = W.π '' U by
    rw [show (W.X.θ : W.X.E → W.X.A) = W.π ∘ W.qc from rfl, Set.image_comp,
      Set.image_preimage_eq _ W.qc_surj]] at this

/-- The structure of `Zc`. -/
theorem exists_gen : ∃ c ∈ W.X.C, c * c ∈ W.X.C0 ∧ ∀ d ∈ W.X.C, d ∈ W.X.C0 ∨ c⁻¹ * d ∈ W.X.C0 := by
  obtain ⟨c, hc, h2, h⟩ := (W.mb W.X _ W.isLayer_C0 W.central_C0).1
  exact ⟨c, hc, by rwa [← pow_two], h⟩

theorem cen2 : Cen2 W.π where
  surj x := ⟨W.qc (W.lft x), W.θ_lft x⟩
  cen z hz b := by
    obtain ⟨z, rfl⟩ := W.qc_surj z
    obtain ⟨b, rfl⟩ := W.qc_surj b
    rw [← cm_eq_one, ← map_cm, qc_eq_one] at *
    exact (W.cm_mem_C0 b hz |> fun h => by
      have : cm z b = (cm b z)⁻¹ := by simp only [cm]; group
      rw [this]; exact inv_mem h)
  sq z hz := by
    obtain ⟨z, rfl⟩ := W.qc_surj z
    obtain ⟨c, -, h2, h⟩ := W.exists_gen
    rw [← map_mul, qc_eq_one]
    rcases h z hz with h | h
    · exact mul_mem h h
    · have : W.qc z = W.qc c := (W.qc_eq.2 h).symm
      rw [← qc_eq_one, map_mul, this, ← map_mul, qc_eq_one]; exact h2

/-- `c` on `Ec`. -/
def cEc : W.Ec →* W.Ec := QuotientGroup.map _ _ W.cE fun _ h => W.cE_mem_C0 h

@[simp] theorem cEc_qc (e : W.X.E) : W.cEc (W.qc e) = W.qc (W.cE e) := rfl

@[simp] theorem π_cEc (b : W.Ec) : W.π (W.cEc b) = W.cA (W.π b) := by
  obtain ⟨e, rfl⟩ := W.qc_surj b; exact W.θ_cE' e

@[simp] theorem cEc_cEc (b : W.Ec) : W.cEc (W.cEc b) = b := by
  obtain ⟨e, rfl⟩ := W.qc_surj b; rw [cEc_qc, cEc_qc, cE_cE]

theorem continuous_cEc : Continuous W.cEc :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (W.continuous_qc.comp W.continuous_cE)

/-- `c` fixes `Zc`. -/
theorem cEc_of_cen {z : W.Ec} (hz : W.π z = 1) : W.cEc z = z := by
  obtain ⟨z, rfl⟩ := W.qc_surj z
  obtain ⟨c, hc, -, h⟩ := W.exists_gen
  rcases h z hz with h1 | h1
  · rw [W.qc_eq_one.2 h1, map_one]
  rw [← W.qc_eq.2 h1, cEc_qc]
  rcases h _ (W.cE_mem_C hc) with h2 | h2
  · have := W.cE_mem_C0 h2
    rw [cE_cE] at this
    rw [W.qc_eq_one.2 h2, W.qc_eq_one.2 this]
  · exact (W.qc_eq.2 h2).symm

/-- `[b, c]` does not depend on the lift. -/
theorem tw_congr {a b : W.Ec} (e : W.π a = W.π b) : a * (W.cEc a)⁻¹ = b * (W.cEc b)⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := Cen2.exists_of_eq e
  rw [map_mul, W.cEc_of_cen hz]; group

/-- Lifts over an isotropic place commute with lifts outside it. -/
theorem commute_out' {v : Place} (hv : ¬ Z.An v) {a b : W.Ec} {g : Z.Gv v}
    (ha : W.π a = W.X.incl v g) (hb : W.X.comp v (W.π b) = 1) : Commute a b :=
  W.cen2.commute_of_perfect (W.loc.perfect v hv) (W.X.incl v)
    (fun g => W.api.commute v g _ hb) ha

/-! ## Lemma 4(b) -/

/-- **Lemma 4(b).** If a subgroup over `G_v` mapping onto `G_v` centralizes `C₀` modulo `N`,
then `G_v` fixes `C/N`. -/
theorem fixes_of_centralizes {v : Place} (hv : ¬ Z.An v) (N : Subgroup W.X.E) [N.Normal]
    (H : Subgroup W.X.E) (hsurj : ∀ g, ∃ e ∈ H, W.X.θ e = W.X.incl v g)
    (hH : ∀ e ∈ H, ∀ c ∈ W.X.C0, cm e c ∈ N) : W.X.Fixes N v := by
  let q := QuotientGroup.mk' N
  have hq : ∀ e, q e = 1 ↔ e ∈ N := fun e => QuotientGroup.eq_one_iff e
  have hcm : ∀ e ∈ H, ∀ c ∈ W.X.C0, Commute (q e) (q c) := fun e he c hc =>
    cm_eq_one.1 (by rw [← map_cm, hq]; exact hH e he c hc)
  have hle : ⁅H, H⁆ ≤ cenMod N W.X.C := Subgroup.commutator_le.2 fun a ha b hb => by
    refine mem_cenMod.2 fun f hf => ?_
    rw [← hq, map_cm, cm_eq_one]
    have hff : f * f ∈ W.X.C0 := by
      rw [← qc_eq_one, map_mul]; exact W.cen2.sq _ hf
    have hinv : ∀ e ∈ H, q f * q (cm e f) * (q f)⁻¹ = (q (cm e f))⁻¹ := fun e he => by
      have := cm_eq_one.2 (hcm e he _ hff)
      rw [← map_cm, show cm e (f * f) = cm e f * (f * cm e f * f⁻¹) by simp only [cm]; group,
        map_mul] at this
      simpa using eq_inv_of_mul_eq_one_right this
    have hab : Commute (q (cm a f)) (q (cm b f)) := by
      have h1 := hinv a ha
      have h2 := hinv b hb
      have h3 : q f * (q (cm a f) * q (cm b f)) * (q f)⁻¹ =
          (q (cm a f) * q (cm b f))⁻¹ := by
        have e1 : cm (b * a) f = b * cm a f * b⁻¹ * cm b f := by simp only [cm]; group
        have := hinv _ (mul_mem hb ha)
        rwa [e1, map_mul, map_mul, map_mul, map_inv, ← ((hcm b hb _ (W.cm_mem_C0 a hf)).symm).eq,
          mul_inv_cancel_right] at this
      rw [show q f * (q (cm a f) * q (cm b f)) * (q f)⁻¹ =
        (q f * q (cm a f) * (q f)⁻¹) * (q f * q (cm b f) * (q f)⁻¹) by group, h1, h2,
        ← mul_inv_rev, inv_inj] at h3
      exact h3.symm
    let φ : H →* W.X.E ⧸ N :=
      MonoidHom.mk' (fun e => (q (cm e f))⁻¹) fun x y => by
        have : cm ((x * y : H) : W.X.E) f = x * cm (y : W.X.E) f * (x : W.X.E)⁻¹ * cm (x : W.X.E) f := by
          simp only [cm, Subgroup.coe_mul]; group
        rw [this, map_mul, map_mul, map_mul, map_inv,
          ← ((hcm x x.2 _ (W.cm_mem_C0 y hf)).symm).eq, mul_inv_cancel_right, mul_inv_rev]
    have := map_cm φ ⟨a, ha⟩ ⟨b, hb⟩
    change (q (cm (cm a b) f))⁻¹ = cm (q (cm a f))⁻¹ (q (cm b f))⁻¹ at this
    rw [cm_eq_one.2 hab.inv_inv, inv_eq_one, map_cm, cm_eq_one] at this
    exact this
  let M : Subgroup (Z.Gv v) := ((⁅H, H⁆).map W.X.θ).comap (W.X.incl v)
  have htop : commutator (Z.Gv v) ≤ M := by
    rw [commutator_def]
    refine Subgroup.commutator_le.2 fun x _ y _ => ?_
    obtain ⟨a, ha, hax⟩ := hsurj x
    obtain ⟨b, hb, hby⟩ := hsurj y
    exact ⟨_, Subgroup.commutator_mem_commutator ha hb, by
      rw [map_commutatorElement, map_commutatorElement, hax, hby]⟩
  rw [W.loc.perfect v hv, top_le_iff] at htop
  intro g
  obtain ⟨e, he, heg⟩ := htop ▸ Subgroup.mem_top g
  exact ⟨e, heg, fun c hc => mem_cenMod.1 (hle he) c hc⟩

/-- A moving place. -/
theorem exists_moving {N : Subgroup W.X.E} {v : Place} (h : v.prime ∈ W.X.moving N) :
    ¬ Z.Ram v ∧ ¬ W.X.Fixes N v := by
  obtain ⟨w, hw, hr, hz⟩ := h
  obtain rfl : w = v := Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hw)
  exact ⟨hr, fun hf => hz ⟨hr, hf⟩⟩

end Ctx

end
end LayerExclusion.L
end
