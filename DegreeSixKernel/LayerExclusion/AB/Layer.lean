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
public import DegreeSixKernel.LayerExclusion.AB.Split
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The finite quotient attached to a space of characters -/

set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open LayerExclusion.L

open Module Submodule

noncomputable section

namespace Spl

variable {X : Ext} [TopologicalSpace X.A] {p : ℕ} (S : Spl X p) {l : ℕ}

/-- `θ⁻¹(V)` inside `θ⁻¹(K)`. -/
abbrev P : Subgroup S.D := (S.V.comap X.θ).subgroupOf S.D

/-- `θ⁻¹(H)` inside `θ⁻¹(K)`. -/
abbrev HD : Subgroup S.D := (S.H.comap X.θ).subgroupOf S.D

instance : S.P.Normal := ⟨fun _ hx g => conj_comap S.norm_V g.2 hx⟩

theorem normal_of {O : Subgroup X.E} (h : T.Normalizes S.D O) : (O.subgroupOf S.D).Normal :=
  ⟨fun _ hx g => h _ g.2 _ hx⟩

theorem finiteIndex_of {O : Subgroup X.E} (h : IsOpen (O : Set X.E)) :
    (O.subgroupOf S.D).FiniteIndex := ⟨T.relIndex_ne_zero_of_isOpen S.compact h⟩

/-- The inclusion of the kernel. -/
def cP (c : X.C) : S.P := ⟨⟨c, ker_le_comap _ c.2⟩, ker_le_comap _ c.2⟩

variable [Fact l.Prime]

/-- Restriction to the kernel. -/
def rs : (S.P → ZMod l) →ₗ[ZMod l] (X.C → ZMod l) := LinearMap.funLeft _ _ S.cP

theorem repE_apply_fun (e : X.E) (y : W X l) : (repE X l e y).1 = fun c => y.1 (X.cj e⁻¹ c) := rfl

theorem rs_act (g : S.D) {f : S.P → ZMod l} {y : W X l} (h : S.rs f = y.1) :
    S.rs (actP l S.P g f) = (repA X l (X.θ g) y).1 := by
  rw [repA_θ, repE_apply_fun, ← h]; rfl

theorem rs_sub (g : S.D) {f : S.P → ZMod l} {y : W X l} (h : S.rs f = y.1) :
    S.rs (actP l S.P g f - f) = (repA X l (X.θ g) y - y).1 := by
  rw [map_sub, S.rs_act g h, h]; rfl

variable {O : Subgroup X.E} (Y : Submodule (ZMod l) (W X l))

variable (O) in
/-- Characters of `P` vanishing on `O` and restricting into `Y`. -/
def F0 : Submodule (ZMod l) (S.P → ZMod l) :=
  chars l S.P (O.subgroupOf S.D) ⊓ (Y.map (W X l).subtype).comap S.rs

variable (O) in
/-- Its augmentation part. -/
def F1 : Submodule (ZMod l) (S.P → ZMod l) := aug (actP l S.P) S.HD (S.F0 (O := O) Y)

variable {S Y}

theorem mem_F0 {f : S.P → ZMod l} :
    f ∈ S.F0 (O := O) Y ↔ f ∈ chars l S.P (O.subgroupOf S.D) ∧ ∃ y ∈ Y, S.rs f = y.1 := by
  rw [F0, mem_inf, mem_comap, mem_map]
  exact and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => eq_comm

theorem F0_stable [(O.subgroupOf S.D).Normal]
    (hY : ∀ a ∈ S.K, ∀ y ∈ Y, repA X l a y ∈ Y) (g : S.D) {f : S.P → ZMod l}
    (hf : f ∈ S.F0 (O := O) Y) : actP l S.P g f ∈ S.F0 (O := O) Y := by
  obtain ⟨h1, y, hy, e⟩ := mem_F0.1 hf
  exact mem_F0.2 ⟨actP_mem_chars g h1, _, hY _ g.2 y hy, S.rs_act g e⟩

theorem conj_HD (g : S.D) : ∀ h ∈ S.HD, g * h * g⁻¹ ∈ S.HD :=
  fun _ hh => conj_comap S.norm_H g.2 hh

theorem finite_F0 [(O.subgroupOf S.D).FiniteIndex] : Finite (S.F0 (O := O) Y) :=
  have := finite_chars (l := l) (P := S.P) (O := O.subgroupOf S.D)
  Finite.of_injective _ (Submodule.inclusion_injective
    (show S.F0 (O := O) Y ≤ chars l S.P (O.subgroupOf S.D) from inf_le_left))

/-- A character of `P` vanishing on `O` and on the kernel vanishes over `Vin`. -/
theorem vanish (hpl : (p : ZMod l) ≠ 0) (hO : IsOpen (O : Set X.E)) (hOP : O ≤ S.V.comap X.θ)
    {f : S.P → ZMod l} (hf : f ∈ chars l S.P (O.subgroupOf S.D)) (h0 : S.rs f = 0) (a : S.P)
    (ha : X.θ ((a : S.D) : X.E) ∈ S.Vin) : f a = 0 := by
  obtain ⟨N, hNU, hN, -⟩ := S.basis (O.map X.θ) (S.openMap _ hO)
  obtain ⟨j, hj⟩ := S.pow N hN _ (S.in_H ha)
  have hfc : IsPC f := hf.1
  have h1 := hfc.pow a (p ^ j)
  set b := a ^ p ^ j
  have hmem : X.θ ((b : S.D) : X.E) ∈ N := by simpa [b] using hj
  obtain ⟨o, ho, e⟩ := hNU hmem
  let o' : S.P := ⟨⟨o, Subgroup.comap_mono S.le_K (hOP ho)⟩, hOP ho⟩
  let c : X.C := ⟨o⁻¹ * ((b : S.D) : X.E), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]⟩
  have hb : b = o' * S.cP c := Subtype.ext (Subtype.ext (mul_inv_cancel_left _ _).symm)
  have hc : f (S.cP c) = 0 := congrFun h0 c
  rw [hb, hfc, hf.2 o' ho, hc, add_zero, Nat.cast_pow] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ hpl)

theorem fixed_of_rs (hpl : (p : ZMod l) ≠ 0) (hO : IsOpen (O : Set X.E))
    (hOP : O ≤ S.V.comap X.θ) {f : S.P → ZMod l} (hf : f ∈ chars l S.P (O.subgroupOf S.D))
    (h0 : S.rs f = 0) {h : S.D} (hh : h ∈ S.HD) : actP l S.P h f = f := by
  funext a
  have hfc : IsPC f := hf.1
  have hmem : X.θ ((cjP S.P h⁻¹ a * a⁻¹ : S.P) : S.D) ∈ S.Vin := by
    have := S.comm_H _ (inv_mem hh) _ a.2
    simpa [T.comm] using this
  have := vanish hpl hO hOP hf h0 _ hmem
  rwa [hfc, hfc.inv, add_neg_eq_zero] at this

/-- Some power `h ^ p ^ j` fixes every character vanishing on `O`. -/
theorem exists_pow_fix (hO : IsOpen (O : Set X.E)) (hOP : O ≤ S.V.comap X.θ) {h : S.D}
    (hh : h ∈ S.HD) : ∃ j : ℕ, ∀ f ∈ chars l S.P (O.subgroupOf S.D),
      actP l S.P (h ^ p ^ j) f = f := by
  obtain ⟨N, hNU, hN, -⟩ := S.basis (O.map X.θ) (S.openMap _ hO)
  obtain ⟨j, hj⟩ := S.pow N hN (X.θ (h : X.E)) hh
  obtain ⟨o, ho, e⟩ := hNU hj
  refine ⟨j, fun f hf => funext fun a => ?_⟩
  have hmem : ((h ^ p ^ j : S.D) : X.E) ∈ S.V.comap X.θ := by
    rw [Subgroup.mem_comap, Subgroup.coe_pow, map_pow, ← e]; exact hOP ho
  exact IsPC.conj hf.1 (inv_mem (show h ^ p ^ j ∈ S.P from hmem)) a

section Main

variable [(O.subgroupOf S.D).Normal]
  (hY : ∀ a ∈ S.K, ∀ y ∈ Y, repA X l a y ∈ Y)
include hY

theorem F1_le : S.F1 (O := O) Y ≤ S.F0 (O := O) Y := aug_le_self fun g _ _ hf => F0_stable hY g hf

theorem F1_stable (g : S.D) {f : S.P → ZMod l} (hf : f ∈ S.F1 (O := O) Y) :
    actP l S.P g f ∈ S.F1 (O := O) Y := aug_stable (conj_HD g) (fun _ => F0_stable hY g) hf

theorem eq_zero_F1 [(O.subgroupOf S.D).FiniteIndex] (hp : p.Prime) (hpl : (p : ZMod l) ≠ 0) (hO : IsOpen (O : Set X.E))
    (hOP : O ≤ S.V.comap X.θ) {f : S.P → ZMod l} (hf : f ∈ S.F1 (O := O) Y)
    (h0 : S.rs f = 0) : f = 0 := by
  have := finite_F0 (S := S) (O := O) (Y := Y)
  refine eq_zero_of_mem_aug hp hpl (fun g _ _ hf => F0_stable hY g hf) (fun h hh => ?_) hf
    fun h hh => fixed_of_rs hpl hO hOP (mem_F0.1 (F1_le hY hf)).1 h0 hh
  obtain ⟨j, hj⟩ := exists_pow_fix (l := l) hO hOP hh
  exact ⟨j, fun f hf => hj f (mem_F0.1 hf).1⟩

end Main

theorem exists_lift_aug (hsurj : ∀ y ∈ Y, ∃ f ∈ S.F0 (O := O) Y, S.rs f = y.1) {z : W X l}
    (hz : z ∈ aug (repA X l) S.H Y) : ∃ f ∈ S.F1 (O := O) Y, S.rs f = z.1 := by
  have : aug (repA X l) S.H Y ≤ ((S.F1 (O := O) Y).map S.rs).comap (W X l).subtype :=
    aug_le fun a ha y hy => by
      obtain ⟨f, hf, e⟩ := hsurj y hy
      let g : S.D := ⟨lift a, by rw [Subgroup.mem_comap, θ_lift]; exact S.H_le ha⟩
      have hg : g ∈ S.HD := by
        change X.θ (lift a) ∈ S.H; rwa [θ_lift]
      refine ⟨_, sub_mem_aug hg hf, ?_⟩
      rw [S.rs_sub g e]
      change (repA X l (X.θ (lift a)) y - y).1 = _
      rw [θ_lift]; rfl
  exact this hz

variable (S Y) in
/-- The quotient attached to `Y`. -/
def cq [(O.subgroupOf S.D).Normal] (hY : ∀ a ∈ S.K, ∀ y ∈ Y, repA X l a y ∈ Y) : CQ l S.D where
  P := S.P
  F := S.F1 (O := O) Y
  char _ hf := (mem_F0.1 (F1_le hY hf)).1.1
  stable g _ hf := F1_stable hY g hf

theorem rs_op2 (y c : S.D) {f : S.P → ZMod l} {z : W X l} (h : S.rs f = z.1) :
    S.rs (CQ.op2 (actP l S.P y) (actP l S.P c) f) =
      (CQ.op2 (repA X l (X.θ y)) (repA X l (X.θ c)) z).1 := by
  rw [CQ.op2_apply, CQ.op2_apply]; exact S.rs_sub c (S.rs_sub y h)

/-- The rank of `(c - 1)(y - 1)` on the vectors of the augmentation part fixed by `t`. -/
def qRank (S : Spl X p) (Y : Submodule (ZMod l) (W X l)) (t y c : X.A) : ℕ :=
  finrank (ZMod l) ((aug (repA X l) S.H Y ⊓ fixedBy (repA X l t)).map
    (CQ.op2 (repA X l y) (repA X l c)))

/-- The conclusion of `exists_cq`, stated over a subgroup `Δ` of `X.E`. -/
def HasCQ (S : Spl X p) (Y : Submodule (ZMod l) (W X l)) (Δ : Subgroup X.E) : Prop :=
    ∃ (R : CQ l Δ) (O : Subgroup X.E), R.P = (S.V.comap X.θ).subgroupOf Δ ∧
      IsOpen (O : Set X.E) ∧
      (∀ e : Δ, (e : X.E) ∈ O → R.pr e = 1) ∧ FiniteDimensional (ZMod l) R.F ∧
      finrank (ZMod l) R.F ≤ finrank (ZMod l) Y ∧
      ∀ (x y c : Δ) (k : ℕ), c⁻¹ = c →
        Commute (X.θ (cm x c : Δ)) (X.θ y) → k ≤ S.qRank Y (X.θ (cm x c : Δ)) (X.θ y) (X.θ c) →
        Nat.card (commSet (QuotientGroup.mk' R.B) (R.pr c) (QuotientGroup.mk' R.B (R.pr x))
          (QuotientGroup.mk' R.B (R.pr y))) * l ^ k ≤ Nat.card R.B

/-- The finite quotient of `θ⁻¹(K)` attached to a stable space of characters, with the
conclusion of Lemma 24. -/
theorem exists_cq (hp : p.Prime) (hpl : (p : ZMod l) ≠ 0) [FiniteDimensional (ZMod l) Y]
    (hY : ∀ a ∈ S.K, ∀ y ∈ Y, repA X l a y ∈ Y) (hext : ∀ y ∈ Y, y ∈ extSub l S.Vout)
    (hfix : ∀ y ∈ Y, ∀ a ∈ S.V, repA X l a y = y) : S.HasCQ Y S.D := by
  have : Finite Y := Module.finite_of_finite (ZMod l)
  obtain ⟨O, F, hOP, hO, hOn, hF⟩ := S.exists_ext hp hpl (fun i : Y => (i : W X l))
    (fun i => hext _ i.2) fun i => hfix _ i.2
  have := S.normal_of hOn
  have := S.finiteIndex_of hO
  have hsurj : ∀ y ∈ Y, ∃ f ∈ S.F0 (O := O) Y, S.rs f = y.1 := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hF ⟨y, hy⟩
    exact ⟨fun a => F ⟨y, hy⟩ ((a : S.D) : X.E), mem_F0.2 ⟨⟨fun a c => h1 _ a.2 _ c.2,
      fun a ha => h2 _ ha⟩, _, hy, funext h3⟩, funext h3⟩

  have := finite_F0 (S := S) (O := O) (Y := Y)
  have hfin : FiniteDimensional (ZMod l) (S.F1 (O := O) Y) :=
    Submodule.finiteDimensional_of_le (F1_le hY)
  have hinj : ∀ f ∈ S.F1 (O := O) Y, ∀ f' ∈ S.F1 (O := O) Y, S.rs f = S.rs f' → f = f' :=
    fun f hf f' hf' e => sub_eq_zero.1 (eq_zero_F1 hY hp hpl hO hOP (sub_mem hf hf')
      (by rw [map_sub, e, sub_self]))
  refine ⟨S.cq (O := O) Y hY, O, rfl, hO, fun e he => ?_, hfin, ?_, fun x y c k hc hyc hk => ?_⟩
  · exact (QuotientGroup.eq_one_iff (N := (S.cq (O := O) Y hY).ker) _).2
      ⟨hOP he, fun f hf => (mem_F0.1 (F1_le hY hf)).1.2 _ he⟩
  · change finrank (ZMod l) (S.F1 (O := O) Y) ≤ _
    let r : S.F1 (O := O) Y →ₗ[ZMod l] Y.map (W X l).subtype :=
      (S.rs ∘ₗ (S.F1 (O := O) Y).subtype).codRestrict _ fun f => (F1_le hY f.2).2
    refine (LinearMap.finrank_le_finrank_of_injective (f := r) fun f f' e =>
      Subtype.ext (hinj _ f.2 _ f'.2 (congrArg Subtype.val e))).trans ?_
    exact Submodule.finrank_map_le _ _
  · have : FiniteDimensional (ZMod l) (S.cq (O := O) Y hY).F := hfin
    obtain ⟨z, hz, hind⟩ := exists_indep_of_le_finrank_map hk
    choose f hf e using fun i => exists_lift_aug hsurj (hz i).1
    refine (S.cq (O := O) Y hY).card_commSet_mul_pow_le hc f hf (fun i => ?_) (fun i => ?_) fun v => ?_
    · refine hinj _ (F1_stable hY (cm x c) (hf i)) _ (hf i) ?_
      rw [S.rs_act (cm x c) (e i), mem_fixedBy.1 (hz i).2, e i]
    · refine hinj _ (F1_stable hY y (F1_stable hY (cm x c) (hf i))) _
        (F1_stable hY (cm x c) (F1_stable hY y (hf i))) ?_
      refine (S.rs_act y (S.rs_act (cm x c) (e i))).trans (Eq.trans ?_
        (S.rs_act (cm x c) (S.rs_act y (e i))).symm)
      rw [← rep_mul, ← rep_mul, hyc.eq]
    · obtain ⟨d, hd⟩ := surjective_of_indep _ hind v
      refine ⟨S.cP d, funext fun i => ?_⟩
      exact (congrFun (rs_op2 y c (e i)) d).trans (congrFun hd i)

theorem exists_cq' {Δ : Subgroup X.E} (hΔ : Δ = S.D) (h : S.HasCQ Y S.D) : S.HasCQ Y Δ :=
  hΔ ▸ h

end Spl

end

end LayerExclusion.AB
end
