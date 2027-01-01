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
public import DegreeSixKernel.LayerExclusion.AB.Glob
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The splitting of the congruence subgroups at a site. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.AB

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open LayerExclusion.L

/-! ## Generic facts on `G ⋊ ⟨c⟩` -/

section TwG
variable {G : Type} [Group G] [Inv2 G]

/-- `S` inside `G ⋊ ⟨c⟩`. -/
abbrev inT (S : Subgroup G) : Subgroup (Tw G) := S.map Tw.inl

theorem inT_mono {S S' : Subgroup G} (h : S ≤ S') : inT S ≤ inT S' := Subgroup.map_mono h

theorem mem_inT {S : Subgroup G} {b : G} (h : b ∈ S) : Tw.inl b ∈ inT S := ⟨b, h, rfl⟩

theorem inT_le_sub {S K : Subgroup G} {hK : ∀ g ∈ K, Inv2.c g ∈ K} (h : S ≤ K) :
    inT S ≤ Tw.sub K hK := by
  rintro _ ⟨b, hb, rfl⟩; exact h hb

theorem inl_mul_cc (b : G) : (Tw.inl b : Tw G) * Tw.cc = Tw.cc * Tw.inl (Inv2.c b) :=
  Tw.ext (by simp [Tw.mul_g]) rfl

theorem tw_norm {K S : Subgroup G} (hc : ∀ b ∈ S, Inv2.c b ∈ S)
    (h : ∀ a ∈ K, ∀ b ∈ S, a * b * a⁻¹ ∈ S) :
    ∀ x : Tw G, x.g ∈ K → ∀ y ∈ inT S, x * y * x⁻¹ ∈ inT S := by
  rintro ⟨a, _ | _⟩ hx _ ⟨b, hb, rfl⟩
  · exact mem_inT (h a hx b hb)
  · have e : (⟨a, true⟩ : Tw G) * Tw.inl b * (⟨a, true⟩ : Tw G)⁻¹ =
        Tw.inl (a * Inv2.c b * a⁻¹) :=
      Tw.ext (by simp [Tw.mul_g, Tw.inv_g, mul_assoc]) rfl
    rw [e]; exact mem_inT (h a hx _ (hc b hb))

theorem tw_norm' {K S : Subgroup G} {hK : ∀ g ∈ K, Inv2.c g ∈ K} (hc : ∀ b ∈ S, Inv2.c b ∈ S)
    (h : ∀ a ∈ K, ∀ b ∈ S, a * b * a⁻¹ ∈ S) {x : Tw G} (hx : x ∈ Tw.sub K hK) {y : Tw G}
    (hy : y ∈ inT S) : x⁻¹ * y * x ∈ inT S := by
  have := tw_norm hc h x⁻¹ (inv_mem hx) y hy
  rwa [inv_inv] at this

theorem tw_norm_inT {K S : Subgroup G} (h : ∀ a ∈ K, ∀ b ∈ S, a * b * a⁻¹ ∈ S) :
    T.Normalizes (inT K) (inT S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact mem_inT (h a ha b hb)

theorem isCompact_sub [TopologicalSpace G] {K : Subgroup G} {hK : ∀ g ∈ K, Inv2.c g ∈ K}
    (h : IsCompact (K : Set G)) : IsCompact (Tw.sub K hK : Set (Tw G)) := by
  have e : (Tw.sub K hK : Set (Tw G)) = Tw.inl '' K ∪ (fun g => (⟨g, true⟩ : Tw G)) '' K := by
    ext ⟨g, s⟩
    constructor
    · intro h
      cases s
      exacts [Or.inl ⟨g, h, rfl⟩, Or.inr ⟨g, h, rfl⟩]
    · rintro (⟨_, h, e⟩ | ⟨_, h, e⟩) <;> (obtain ⟨rfl, -⟩ := Tw.mk.inj e; exact h)
  rw [e]
  exact (Tw.isCompact_inl h).union (h.image (Tw.continuous_mk continuous_id continuous_const))

theorem isOpen_sub [TopologicalSpace G] {K : Subgroup G} {hK : ∀ g ∈ K, Inv2.c g ∈ K}
    (h : IsOpen (K : Set G)) : IsOpen (Tw.sub K hK : Set (Tw G)) :=
  Tw.isOpen_iff.2 fun _ => h

/-- A cover of `K ⋊ ⟨c⟩` from a cover of `K`. -/
theorem tw_cover {K V : Subgroup G} (hK : ∀ g ∈ K, Inv2.c g ∈ K) (T : Finset K)
    (hT : ∀ x : K, ∃ t ∈ T, ((t⁻¹ * x : K) : G) ∈ V) {x : Tw G} (hx : x.g ∈ K) :
    ∃ p ∈ (Finset.univ : Finset Bool) ×ˢ T,
      (⟨ap p.1 p.2, p.1⟩ : Tw G)⁻¹ * x ∈ inT V := by
  obtain ⟨k, s⟩ := x
  have hk' : ap s k ∈ K := by cases s; exacts [hx, hK _ hx]
  obtain ⟨t, ht, h⟩ := hT ⟨_, hk'⟩
  refine ⟨(s, t), Finset.mem_product.2 ⟨Finset.mem_univ _, ht⟩, ?_⟩
  rw [inv_mul_eq_iff_eq_mul.2 (show (⟨k, s⟩ : Tw G) = ⟨ap s t, s⟩ * Tw.inl ((t⁻¹ * ⟨_, hk'⟩ : K) : G) from
    Tw.ext (show k = ap s (t : G) * ap s ((t : G)⁻¹ * ap s k) by
      rw [← ap_mul, mul_inv_cancel_left, ap_ap]) (Bool.xor_false _).symm)]
  exact mem_inT h

end TwG

/-! ## The extension -/

variable {Z : Setup}

/-- `Ghat ⋊ ⟨c⟩ → Ec ⋊ ⟨c⟩` as an abstract extension. -/
abbrev extOf (Cx : Ctx Z) : Ext where
  A := Cx.TB
  E := Cx.TE
  θ := Cx.θT
  surjective_θ := Cx.θT_surj
  compact_C := Cx.isCompact_ker_θT
  basisE := Tw.basis Cx.X.basisE

instance (Cx : Ctx Z) : TopologicalSpace (extOf Cx).A := inferInstanceAs (TopologicalSpace Cx.TB)

variable {Cx : Ctx Z} {m : Lev} (S : Site Cx m)

/-! ## The factors -/

/-- `sg(K_v(k))`. -/
def vin (k : ℕ) : Subgroup Cx.Ec := Cx.sgS (S.Vs k ⊓ (Cx.out S.v).ker)

/-- `sg(Vs 0 outside v)`. -/
def vout : Subgroup Cx.Ec := Cx.sgS (S.Vs 0 ⊓ (Cx.X.comp S.v).ker)

variable {S}

theorem vs_anti {j k : ℕ} (h : j ≤ k) : S.Vs k ≤ S.Vs j := fun _ hx =>
  ⟨⟨Cg_anti h hx.1.1, hx.1.2⟩, Cg_anti h hx.2.1, hx.2.2⟩

theorem vin_le_VL (k : ℕ) : vin S k ≤ S.VL k := fun _ h => ⟨h.1, h.2.1⟩
theorem vin_anti {j k : ℕ} (h : j ≤ k) : vin S k ≤ vin S j := fun _ hb => ⟨hb.1, vs_anti h hb.2.1, hb.2.2⟩

theorem vout_le_VL (k : ℕ) : vout S ≤ S.VL k := fun _ h => ⟨h.1,
  S.mem_Vs_of (by rw [Frame.cmp_eq_one h.2.2]; exact one_mem _) (S.out_mem_of_Vs h.2.1)⟩

theorem vout_le_Os : vout S ≤ S.Os := fun _ h => ⟨h.1, S.Vk_le (k := 0) h.2.1.1, h.2.2⟩

theorem isOpen_VL (k : ℕ) : IsOpen (S.VL k : Set Cx.Ec) :=
  Cx.spl.isOpen.inter ((S.isOpen_Vs k).preimage Cx.continuous_π)

theorem sL_mem_vin (F : Frame S.M) {k : ℕ} {g : G6 S.v} (hg : g ∈ Cg S.v k) :
    S.sL F g ∈ vin S k := by
  have h : F.inc Cx g ∈ S.Vs k := S.mem_Vs_of (((S.mem_Vk' F (x := F.inc Cx g)).2
    ⟨by rwa [Frame.cmp_inc], by rw [Frame.out_inc]; exact one_mem _⟩).1)
    (by rw [Frame.out_inc]; exact one_mem _)
  exact Cx.sg_mem_sgS (S := S.Vs k ⊓ (Cx.out S.v).ker) (fun _ h => S.Vs_le k h.1)
    ⟨h, F.out_inc g⟩

theorem eq_sL_of_vin (F : Frame S.M) {k : ℕ} {b : Cx.Ec} (hb : b ∈ vin S k) :
    b = S.sL F (F.cmp Cx (Cx.π b)) := by
  have : F.inc Cx (F.cmp Cx (Cx.π b)) = Cx.π b := by
    conv_rhs => rw [← F.inc_cmp_mul_out (Cx.π b)]
    rw [show Cx.out S.v (Cx.π b) = 1 from hb.2.2, mul_one]
  rw [Site.sL, this]; exact Cx.eq_sg_of_mem hb

theorem cmp_vin (F : Frame S.M) {k : ℕ} {b : Cx.Ec} (hb : b ∈ vin S k) :
    F.cmp Cx (Cx.π b) ∈ Cg S.v k := ((S.mem_Vk' F).1 hb.2.1.1).1

theorem conj_vin {k : ℕ} {a b : Cx.Ec} (ha : a ∈ Cx.Bc) (hb : b ∈ vin S k) :
    a * b * a⁻¹ ∈ vin S k := by
  refine ⟨(S.conj_mem_VL ha (vin_le_VL k hb)).1, (S.conj_mem_VL ha (vin_le_VL k hb)).2, ?_⟩
  change Cx.out S.v (Cx.π _) = 1
  simp [show Cx.out S.v (Cx.π b) = 1 from hb.2.2]

theorem cEc_vin {k : ℕ} {b : Cx.Ec} (hb : b ∈ vin S k) : Cx.cEc b ∈ vin S k := by
  refine ⟨(S.cEc_mem_VL (vin_le_VL k hb)).1, (S.cEc_mem_VL (vin_le_VL k hb)).2, ?_⟩
  change Cx.out S.v (Cx.π _) = 1
  rw [Cx.π_cEc, ← Cx.cA_out, show Cx.out S.v (Cx.π b) = 1 from hb.2.2, map_one]

theorem conj_vout {a b : Cx.Ec} (ha : a ∈ Cx.Bc) (hb : b ∈ vout S) : a * b * a⁻¹ ∈ vout S := by
  refine ⟨(S.conj_mem_VL ha (vout_le_VL 0 hb)).1, (S.conj_mem_VL ha (vout_le_VL 0 hb)).2, ?_⟩
  change Cx.X.comp S.v (Cx.π _) = 1
  simp [show Cx.X.comp S.v (Cx.π b) = 1 from hb.2.2]

theorem cEc_vout {b : Cx.Ec} (hb : b ∈ vout S) : Cx.cEc b ∈ vout S := by
  refine ⟨(S.cEc_mem_VL (vout_le_VL 0 hb)).1, (S.cEc_mem_VL (vout_le_VL 0 hb)).2, ?_⟩
  change Cx.X.comp S.v (Cx.π _) = 1
  rw [Cx.π_cEc]; exact S.comp_cA_eq_one hb.2.2

theorem out_mem_vout {k : ℕ} {x : Cx.X.A} (hx : x ∈ S.Vs k) :
    Cx.spl.sg (Cx.out S.v x) ∈ vout S :=
  Cx.sg_mem_sgS (S := S.Vs 0 ⊓ (Cx.X.comp S.v).ker) (fun _ h => S.Vs_le 0 h.1)
    ⟨S.mem_Vs_of (by rw [Frame.cmp_out]; exact one_mem _) (by rw [out_out]; exact S.out_mem_of_Vs hx),
      Cx.comp_out _ _⟩

theorem decomp_VL {k : ℕ} {b : Cx.Ec} (hb : b ∈ S.VL k) :
    S.sL S.F (S.F.cmp Cx (Cx.π b)) ∈ vin S k ∧
      (S.sL S.F (S.F.cmp Cx (Cx.π b)))⁻¹ * b = Cx.spl.sg (Cx.out S.v (Cx.π b)) :=
  ⟨sL_mem_vin S.F hb.2.1.1, inv_mul_eq_iff_eq_mul.2
    ((Cx.eq_sg_of_mem hb).trans (S.sg_split S.F (S.Vk_le hb.2.1)))⟩

theorem decomp_VL' {k : ℕ} {b : Cx.Ec} (hb : b ∈ S.VL k) :
    ∃ a ∈ vin S k, a⁻¹ * b ∈ vout S :=
  ⟨_, (decomp_VL hb).1, by rw [(decomp_VL hb).2]; exact out_mem_vout hb.2⟩

theorem comm_vin {k : ℕ} {a b : Cx.Ec} (ha : a ∈ vin S k) (hb : b ∈ vout S) : Commute a b := by
  rw [eq_sL_of_vin S.F ha]; exact Site.comm_sL S.F hb.2.2 _

theorem comm_H_VL {k : ℕ} {h x : Cx.Ec} (hh : h ∈ vin S 1) (hx : x ∈ S.VL k) :
    h * x * h⁻¹ * x⁻¹ ∈ vin S k := by
  have h1 : h * x * h⁻¹ * x⁻¹ ∈ S.VL k :=
    (S.VL k).mul_mem (S.conj_mem_VL (S.VL_le 1 (vin_le_VL 1 hh)) hx) ((S.VL k).inv_mem hx)
  refine ⟨h1.1, h1.2, ?_⟩
  change Cx.out S.v (Cx.π _) = 1
  simp [show Cx.out S.v (Cx.π h) = 1 from hh.2.2]

theorem exists_K_sg {U : Subgroup Cx.Ec} (hU : IsOpen (U : Set Cx.Ec)) :
    ∃ N : Lev, ∀ x ∈ Cx.K N, Cx.spl.sg x ∈ U := by
  obtain ⟨N, hN⟩ := Cx.exists_K_le (U := (Cx.spl.O ⊓ U).map Cx.π)
    (Cx.isOpenMap_π _ (Cx.spl.isOpen.inter hU))
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨o, ⟨ho, hoU⟩, rfl⟩ := hN hx
  rwa [Cx.spl.sg_eq ho]

theorem basis_VL (k : ℕ) {U : Subgroup Cx.Ec} (hU : IsOpen (U : Set Cx.Ec)) :
    ∃ N : Subgroup Cx.Ec, N ≤ U ∧ IsOpen (N : Set Cx.Ec) ∧
      ∀ x ∈ N, ∃ a ∈ vin S k, a ∈ U ∧ a⁻¹ * x ∈ vout S := by
  obtain ⟨j, hj⟩ := S.exists_Cg_sg S.F hU
  obtain ⟨N, hN⟩ := exists_K_sg hU
  have hle : S.VL (k + j) ≤ S.VL k := fun _ h => ⟨h.1, vs_anti (Nat.le_add_right _ _) h.2⟩
  have hin : ∀ x ∈ S.VL (k + j), S.sL S.F (S.F.cmp Cx (Cx.π x)) ∈ U := fun x hx =>
    hj _ (Cg_anti (Nat.le_add_left _ _) hx.2.1.1)
  refine ⟨S.VL (k + j) ⊓ Cx.sgS (Cx.K N), fun x hx => ?_,
    (isOpen_VL _).inter (Cx.spl.isOpen.inter ((Cx.isOpen_K N).preimage Cx.continuous_π)),
    fun x hx => ⟨_, (decomp_VL (hle hx.1)).1, hin x hx.1, ?_⟩⟩
  · rw [Cx.eq_sg_of_mem hx.1, S.sg_split S.F (S.Vk_le hx.1.2.1)]
    exact U.mul_mem (hin x hx.1) (hN _ (Cx.out_mem_K hx.2.2 _))
  · rw [(decomp_VL (hle hx.1)).2]; exact out_mem_vout hx.1.2

theorem pow_vin {U : Subgroup Cx.Ec} (hU : IsOpen (U : Set Cx.Ec)) {a : Cx.Ec}
    (ha : a ∈ vin S 1) : ∃ j : ℕ, a ^ S.v.prime ^ j ∈ U := by
  obtain ⟨j, hj⟩ := S.exists_Cg_sg S.F hU
  refine ⟨j, ?_⟩
  rw [eq_sL_of_vin S.F ha, ← S.sL_pow S.F (Cg_anti (Nat.zero_le _) (cmp_vin S.F ha))]
  exact hj _ (Cg_anti (Nat.le_add_left _ _) (pow_pow_mem_Cg le_rfl (cmp_vin S.F ha) j))

theorem isOpen_comap_inl {U : Subgroup Cx.TB} (hU : IsOpen (U : Set Cx.TB)) :
    IsOpen (U.comap Tw.inl : Set Cx.Ec) := hU.preimage Tw.continuous_inl

variable (S) in
/-- The splitting of `sg(K_v(k) U₀^v)`. -/
def splT (k : ℕ) (hk : 1 ≤ k) : Spl (extOf Cx) S.v.prime where
  K := Cx.AmbB
  V := inT (S.VL k)
  Vin := inT (vin S k)
  Vout := inT (vout S)
  H := inT (vin S 1)
  compact := isCompact_sub (K := Cx.Δc) (hK := fun _ => Cx.cE_mem_Δc) Cx.isCompact_Δc
  isOpen := isOpen_sub (K := Cx.Δc) (hK := fun _ => Cx.cE_mem_Δc) Cx.isOpen_Δc
  cont := Cx.continuous_θT
  openMap := Cx.isOpenMap_θT
  le_K := inT_le_sub (S.VL_le k)
  isOpen_V := Tw.isOpenMap_inl _ (isOpen_VL k)
  norm_V := tw_norm (fun _ => S.cEc_mem_VL) fun _ ha _ hb => S.conj_mem_VL ha hb
  in_le := inT_mono (vin_le_VL k)
  out_le := inT_mono (vout_le_VL k)
  in_H := inT_mono (vin_anti hk)
  H_le := inT_le_sub ((vin_le_VL 1).trans (S.VL_le 1))
  norm_out := tw_norm_inT fun _ ha _ hb => conj_vout (S.VL_le k ha) hb
  norm_in := tw_norm_inT fun _ ha _ hb => conj_vin (S.VL_le k ha) hb
  norm_H := tw_norm (fun _ => cEc_vin) fun _ ha _ hb => conj_vin ha hb
  comm := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact (comm_vin ha hb).map Tw.inl
  comm_H := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact mem_inT (comm_H_VL ha hb)
  decomp := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := decomp_VL' hb
    exact ⟨_, mem_inT ha, mem_inT (b := a⁻¹ * b) hab⟩
  basis U hU := by
    obtain ⟨N, hNU, hN, h⟩ := basis_VL (S := S) k (isOpen_comap_inl hU)
    refine ⟨inT N, ?_, Tw.isOpenMap_inl _ hN, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩; exact hNU hb
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, haU, hab⟩ := h b hb
      exact ⟨_, mem_inT ha, haU, mem_inT (b := a⁻¹ * b) hab⟩
  pow U hU := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨j, hj⟩ := pow_vin (isOpen_comap_inl hU) ha
    exact ⟨j, by rw [← map_pow]; exact hj⟩

end

end LayerExclusion.AB
end
