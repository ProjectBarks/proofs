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

public import HomologyGrowth.FormTheory.QModel
public import HomologyGrowth.Shared.Herm

@[expose] public section

/-!
# Instantiation of the rational model for isotropic hermitian spaces
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace FormTheory

open NumberField Shared
open ReductionTheory (IsI ql)

noncomputable section

namespace Inst

section Abs

variable {V E ι : Type} [AddCommGroup V] [Module ℚ V] [Field E] [Algebra ℚ E] [Module E V]
  [Fintype ι] [DecidableEq ι]

/-- A complete family of orthogonal `E`-linear idempotents. -/
structure Dec (V E ι : Type) [AddCommGroup V] [Field E] [Module E V] [Fintype ι]
    [DecidableEq ι] where
  p : ι → V →+ V
  smul : ∀ i (e : E) x, p i (e • x) = e • p i x
  mul : ∀ i j x, p i (p j x) = if i = j then p i x else 0
  sum : ∀ x, ∑ i, p i x = x

variable (P : Dec V E ι)

/-- The action of `ι → E`. -/
def Dec.act (a : ι → E) (x : V) : V := ∑ i, a i • P.p i x

theorem Dec.p_act (i : ι) (a : ι → E) (x : V) : P.p i (P.act a x) = a i • P.p i x := by
  rw [Dec.act, map_sum, Finset.sum_eq_single i]
  · rw [P.smul, P.mul, ite_eq_left rfl]
  · intro j _ hj; rw [P.smul, P.mul, ite_eq_right hj.symm, smul_zero]
  · simp

theorem Dec.act_const (e : E) (x : V) : P.act (fun _ ↦ e) x = e • x := by
  rw [Dec.act, ← Finset.smul_sum, P.sum]

theorem Dec.act_single (i : ι) (e : E) (x : V) : P.act (Pi.single i e) x = e • P.p i x := by
  rw [Dec.act, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · simp

theorem Dec.act_add (a : ι → E) (x y : V) : P.act a (x + y) = P.act a x + P.act a y := by
  simp only [Dec.act, map_add, smul_add, Finset.sum_add_distrib]

/-- The action as an algebra homomorphism. -/
def Dec.rho : (ι → E) →ₐ[ℚ] Module.End ℚ V :=
  AlgHom.ofLinearMap (ql (fun a ↦ ql (P.act a) (P.act_add a)) fun a b ↦ LinearMap.ext fun x ↦ by
      simp only [ReductionTheory.ql_apply, LinearMap.add_apply, Dec.act, Pi.add_apply, add_smul,
        Finset.sum_add_distrib])
    (LinearMap.ext fun x ↦ (P.act_const 1 x).trans (one_smul _ _))
    fun a b ↦ LinearMap.ext fun x ↦ by
      change P.act (a * b) x = P.act a (P.act b x)
      conv_rhs => rw [Dec.act]
      simp only [P.p_act, smul_smul]; rfl

theorem Dec.rho_apply (a : ι → E) (x : V) : P.rho a x = P.act a x := rfl

theorem Dec.act_comm (f : V →+ V) (he : ∀ (e : E) x, f (e • x) = e • f x)
    (hp : ∀ i x, f (P.p i x) = P.p i (f x)) (a : ι → E) (x : V) :
    f (P.act a x) = P.act a (f x) := by
  simp only [Dec.act, map_sum, he, hp]

theorem Dec.act_adj (β : LinearMap.BilinForm ℚ V) (τ : E → E)
    (he : ∀ (e : E) x y, β (e • x) y = β x (τ e • y)) (hp : ∀ i x y, β (P.p i x) y = β x (P.p i y))
    (a : ι → E) (x y : V) : β (P.act a x) y = β x (P.act (fun i ↦ τ (a i)) y) := by
  simp only [Dec.act, map_sum, LinearMap.sum_apply, he, hp, P.smul]

end Abs

variable {X : Sp} [Eps X]

theorem nd_of {B : Set X.Sub} (hB : X.Blocks B ⊥) (W : B) : (fm X).Nondeg W.1 :=
  nd_iff.1 (hB.2.1 W.1 W.2).1

theorem oprj_oprj {B : Set X.Sub} (hB : X.Blocks B ⊥) [DecidableEq B] (W W' : B) (x : X.V) :
    oprj W.1 (oprj W'.1 x) = if W = W' then oprj W.1 x else 0 := by
  split_ifs with h
  · subst h; exact oprj_left (nd_of hB W) (oprj_mem (nd_of hB W) x)
  · exact oprj_right (nd_of hB W) (orth_iff.1 (hB.2.2 W'.2 W.2 fun e ↦ h (Subtype.ext e.symm))
      (oprj_mem (nd_of hB W') x))

theorem oprj_smul (W : X.Sub) (e : X.E) (x : X.V) : oprj W (e • x) = e • oprj W x :=
  LinearMap.map_smul_of_tower _ _ _

/-- The projection onto a block, or onto the complement of all blocks. -/
def bpr (B : Set X.Sub) [Fintype B] : Option B → X.V →+ X.V
  | some W => (oprj W.1).toAddMonoidHom
  | none => AddMonoidHom.id _ - ∑ W : B, (oprj W.1).toAddMonoidHom

theorem bpr_some {B : Set X.Sub} [Fintype B] (W : B) (x : X.V) :
    bpr B (some W) x = oprj W.1 x := rfl

theorem bpr_none {B : Set X.Sub} [Fintype B] (x : X.V) :
    bpr B none x = x - ∑ W : B, oprj W.1 x := by
  simp [bpr]

theorem sum_oprj {B : Set X.Sub} [Fintype B] [DecidableEq B] (hB : X.Blocks B ⊥) (W : B)
    (x : X.V) : oprj W.1 (∑ W' : B, oprj W'.1 x) = oprj W.1 x := by
  rw [map_sum]; simp [oprj_oprj hB]

theorem oprj_sum' {B : Set X.Sub} [Fintype B] [DecidableEq B] (hB : X.Blocks B ⊥) (W : B)
    (x : X.V) : ∑ W' : B, oprj W'.1 (oprj W.1 x) = oprj W.1 x := by
  simp [oprj_oprj hB]

/-- The decomposition given by the blocks. -/
def dec {B : Set X.Sub} [Fintype B] [DecidableEq B] (hB : X.Blocks B ⊥) :
    Dec X.V X.E (Option B) where
  p := bpr B
  smul i e x := by
    cases i with
    | some W => exact oprj_smul _ _ _
    | none => simp only [bpr_none, oprj_smul, smul_sub, Finset.smul_sum]
  mul i j x := by
    cases i with
    | some W =>
      cases j with
      | some W' => simp only [bpr_some, oprj_oprj hB, Option.some.injEq]
      | none => simp [bpr_some, bpr_none, sum_oprj hB]
    | none =>
      cases j with
      | some W => simp [bpr_some, bpr_none, oprj_sum' hB]
      | none => simp [bpr_none, sum_oprj hB]
  sum x := by simp [Fintype.sum_option, bpr_some, bpr_none]

variable (H : Herm X)

theorem tau_tau (e : X.E) : H.τ (H.τ e) = e :=
  (algebraMap X.E X.D).injective (by rw [← H.hτ, ← H.hτ, X.ι.involutive])

/-- The trace form. -/
def tb : LinearMap.BilinForm ℚ X.V :=
  have := H.finq
  mkB H.tr H.tr_add H.tr_comm

theorem tb_apply (x y : X.V) : tb H x y = H.tr x y := rfl

theorem tb_zero {x y : X.V} (h : X.h.h x y = 0) : tb H x y = 0 := by
  rw [tb_apply, Herm.tr, Herm.hE, h, map_zero, map_zero]

theorem tb_comm (x y : X.V) : tb H x y = tb H y x := H.tr_comm x y

theorem oprj_adj {W : X.Sub} (hW : (fm X).Nondeg W) (x y : X.V) :
    tb H (oprj W x) y = tb H x (oprj W y) := by
  have key : ∀ x y, tb H (x - oprj W x) (oprj W y) = 0 := fun x y ↦
    tb_zero H (mem_perp_iff.1 (sub_oprj_mem hW x) _ (oprj_mem hW y))
  have h1 := key x y
  have h2 := key y x
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1 h2
  rw [h1, tb_comm H (oprj W x), h2, tb_comm]

theorem bpr_adj {B : Set X.Sub} [Fintype B] (hB : X.Blocks B ⊥) (i : Option B) (x y : X.V) :
    tb H (bpr B i x) y = tb H x (bpr B i y) := by
  cases i with
  | some W => exact oprj_adj H (nd_of hB W) x y
  | none =>
    simp only [bpr_none, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun W _ ↦ oprj_adj H (nd_of hB W) x y

variable {B : Set X.Sub} [Fintype B] [DecidableEq B] (hB : X.Blocks B ⊥)

/-- The model attached to the blocks `B`. -/
def qm : QMod X.V X.E (Option B) where
  β := tb H
  symm := tb_comm H
  nd := H.tr_nd
  ρ := (dec hB).rho
  τ := H.τ.restrictScalars ℚ
  ττ := tau_tau H
  adj := (dec hB).act_adj (tb H) H.τ
    (fun e x y ↦ by rw [tb_apply, tb_apply, Herm.tr, Herm.tr, H.hE_smul_l, H.hE_smul_r, mul_comm])
    (bpr_adj H hB)

/-- The action of `ugrp` over `ℚ`. -/
def actU (B : Set X.Sub) : X.ugrp B →* Module.End ℚ X.V where
  toFun g := ql (X.act g.1) fun _ _ ↦ Matrix.mulVec_add _ _ _
  map_one' := LinearMap.ext fun x ↦ X.act_one x
  map_mul' g k := LinearMap.ext fun x ↦ X.act_mul g.1 k.1 x

theorem actU_apply (g : X.ugrp B) (x : X.V) : actU B g x = X.act g.1 x := rfl

theorem ok_actU (g : X.ugrp B) : (qm H hB).Ok (actU B g) := by
  refine ⟨fun x y ↦ ?_, fun a ↦ LinearMap.ext fun x ↦ ?_⟩
  · have : X.h.h (X.act g.1 x) (X.act g.1 y) = X.h.h x y := g.2.1 x y
    change H.tr (X.act g.1 x) (X.act g.1 y) = H.tr x y
    rw [Herm.tr, Herm.tr, Herm.hE, Herm.hE, this]
  · refine (dec hB).act_comm (actU B g).toAddMonoidHom (autF_smul X g.1) (fun i x ↦ ?_) a x
    have hc : ∀ (W : B) x, X.act g.1 (oprj W.1 x) = oprj W.1 (X.act g.1 x) := fun W ↦
      oprj_comm (nd_of hB W) g.2.1 fun y ↦ (g.2.2 W y).2
    change X.act g.1 (bpr B i x) = bpr B i (X.act g.1 x)
    cases i with
    | some W => exact hc W x
    | none =>
      simp only [bpr_none, ← autF_apply, map_sub, map_sum]
      simp only [autF_apply, hc]

theorem ok_smul {f : Module.End ℚ X.V} (hf : (qm H hB).Ok f) (e : X.E) (x : X.V) :
    f (e • x) = e • f x := by
  have := LinearMap.congr_fun (hf.2 fun _ ↦ e) x
  change f ((dec hB).act _ x) = (dec hB).act _ (f x) at this
  rwa [Dec.act_const, Dec.act_const] at this

theorem ok_oprj {f : Module.End ℚ X.V} (hf : (qm H hB).Ok f) (W : B) (x : X.V) :
    f (oprj W.1 x) = oprj W.1 (f x) := by
  have := LinearMap.congr_fun (hf.2 (Pi.single (some W) 1)) x
  change f ((dec hB).act _ x) = (dec hB).act _ (f x) at this
  rwa [Dec.act_single, Dec.act_single, one_smul, one_smul] at this

include H in
theorem op_smul (c : X.Dᵐᵒᵖ) (x : X.V) : c • x = H.φ.symm c.unop • x := by
  rw [← Herm.rmul_eq, ← H.φ_apply, AlgEquiv.apply_symm_apply]; rfl

/-- An `E`-linear map as a `D`-linear map. -/
def toE {f : Module.End ℚ X.V} (hf : (qm H hB).Ok f) : EndV X.D X.m where
  toFun := f
  map_add' := map_add f
  map_smul' c x := by
    change f (c • x) = c • f x
    rw [op_smul H, op_smul H, ok_smul H hB hf]

theorem ok_block {f : Module.End ℚ X.V} (hf : (qm H hB).Ok f) (W : B) {x : X.V} (hx : x ∈ W.1) :
    f x ∈ W.1 := by
  rw [← oprj_left (nd_of hB W) hx, ok_oprj H hB hf]; exact oprj_mem (nd_of hB W) _

theorem exists_actU (f f' : Module.End ℚ X.V) (h1 : f * f' = 1) (h2 : f' * f = 1)
    (hf : (qm H hB).Ok f) (hf' : (qm H hB).Ok f') : ∃ g, actU B g = f := by
  let g : X.GLV := ofAut (LinearEquiv.ofLinearMap (toE H hB hf) (toE H hB hf')
    (LinearMap.ext fun x ↦ LinearMap.congr_fun h1 x)
    (LinearMap.ext fun x ↦ LinearMap.congr_fun h2 x))
  have g1 : ∀ x, X.act g x = f x := ReductionTheory.act_ofAut _
  have hg : g ∈ X.ugrp B := by
    refine ⟨fun x y ↦ ?_, fun W x ↦ ?_⟩
    · change X.h.h (X.act g x) (X.act g y) = _
      rw [g1, g1, ← H.φ_hE, ← H.φ_hE x y]
      congr 1
      rw [← sub_eq_zero]
      refine (traceForm_nondegenerate ℚ X.E).1 _ fun e ↦ ?_
      rw [Algebra.traceForm_apply, sub_mul, map_sub, ← H.hE_smul_r, ← H.hE_smul_r,
        ← ok_smul H hB hf, sub_eq_zero]
      exact hf.1 _ _
    · rw [g1]
      refine ⟨fun hx ↦ ?_, ok_block H hB hf W⟩
      have := ok_block H hB hf' W hx
      rwa [show f' (f x) = x from LinearMap.congr_fun h2 x] at this
  exact ⟨⟨g, hg⟩, LinearMap.ext g1⟩

/-! ### Lattices -/

theorem hE_nsmul (n : ℕ) (x y : X.V) : H.hE (n • x) y = n * H.hE x y := by
  rw [← Nat.cast_smul_eq_nsmul X.E, H.hE_smul_l, map_natCast]

theorem int_tau {e : X.E} (h : IsIntegral ℤ e) : IsIntegral ℤ (H.τ e) :=
  h.map (H.τ.toAlgHom.toRingHom.toIntAlgHom)

variable {n : ℕ} {L : X.Lat}

include H in
theorem smul_mem_of (hd : X.NearDual n L) (w : 𝓞 X.E) {x : X.V} (hx : x ∈ L) :
    (n * n) • (oi w • x) ∈ L := by
  rw [mul_smul]
  refine hd.2 _ fun y hy ↦ ?_
  rw [H.int_iff', hE_nsmul, H.hE_smul_l, mul_left_comm]
  exact (int_tau H w.2).mul ((H.int_iff n x y).1 (hd.1 x hx y hy))

include hB in
theorem oprj_mem_of (hs : X.NearSplit B n L) (W : B) {x : X.V} (hx : x ∈ L) :
    n • oprj W.1 x ∈ L := by
  obtain ⟨y, hy, hyW, z, -, hz, e⟩ := hs W.1 W.2 x hx
  rwa [← map_nsmul, e, map_add, oprj_left (nd_of hB W) hyW,
    oprj_right (nd_of hB W) (mem_perp_iff.2 hz), add_zero]

include hB in
theorem bpr_mem_of (hs : X.NearSplit B n L) (i : Option B) {x : X.V} (hx : x ∈ L) :
    n • bpr B i x ∈ L := by
  cases i with
  | some W => exact oprj_mem_of hB hs W hx
  | none =>
    rw [bpr_none, smul_sub, Finset.smul_sum]
    exact sub_mem (nsmul_mem hx n) (sum_mem fun W _ ↦ oprj_mem_of hB hs W hx)

theorem good_of {δ : ℕ} (hδ : ∀ z : X.E,
      (∀ w : 𝓞 X.E, IsI (Algebra.trace ℚ X.E (z * oi w))) → IsIntegral ℤ ((δ : X.E) * z))
    (hd : X.NearDual n L) (hs : X.NearSplit B n L) :
    (qm H hB).Good n (n * n * n) (n * (δ * (n * (n * n)))) (L.restrictScalars ℤ) where
  int x hx y hy := by
    have := isI_trace ((H.int_iff n x y).1 (hd.1 x hx y hy))
    rwa [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at this
  idx x hx := by
    rw [mul_smul]
    refine hd.2 _ fun y hy ↦ ?_
    rw [H.int_iff', hE_nsmul, Nat.cast_mul, mul_assoc]
    refine hδ _ fun w ↦ ?_
    have := hx _ (smul_mem_of H hd w hy)
    change IsI (n * H.tr _ x) at this
    rw [H.tr_comm, ← Nat.cast_smul_eq_nsmul X.E (n * n), smul_smul, H.tr_nsmul] at this
    rwa [mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  stab i w x hx := by
    change ((n * n * n : ℕ) : ℚ) • (dec hB).act _ x ∈ L
    rw [Nat.cast_smul_eq_nsmul, Dec.act_single, mul_smul, smul_comm n]
    exact smul_mem_of H hd w (bpr_mem_of hB hs i hx)

include H hB in
theorem model_of (hP : PushC) (hC : CobC) (hn : n ≠ 0) (hL : X.IsLat L)
    (hd : X.NearDual n L) (hs : X.NearSplit B n L) :
    (∀ T : Theory, T.FP (X.ustab B L)) ∧
    ∃ R : Finset X.Lat, ∀ L' : X.Lat, X.IsLat L' → X.NearDual n L' → X.NearSplit B n L' →
      ∃ g ∈ X.ugrp B, ∃ L'' ∈ R, ∀ x, X.act g x ∈ L' ↔ x ∈ L'' := by
  classical
  have := H.finq
  obtain ⟨δ, hδ0, hδ⟩ := exists_traceDual_bound (E := X.E)
  have := full_z hL.1 hL.2
  obtain ⟨Δ, hΔ, ⟨Δ', _, ⟨e⟩, hbar⟩, R, hR⟩ := (qm H hB).exists_model hP hC (actU B)
    (fun g k e ↦ Subtype.ext (ReductionTheory.glv_ext (LinearMap.congr_fun e))) (ok_actU H hB)
    (exists_actU H hB) hn (by positivity) (by positivity) (L.restrictScalars ℤ)
    (good_of H hB hδ hd hs)
  refine ⟨fun T ↦ ?_, R.image fun M ↦ Classical.epsilon fun L' : X.Lat ↦
    L'.restrictScalars ℤ = M, fun L' hL' hd' hs' ↦ ?_⟩
  · have hle : X.ustab B L ≤ X.ugrp B := fun g hg ↦ hg.1
    have : Δ = (X.ustab B L).subgroupOf (X.ugrp B) := by
      ext g; rw [hΔ, Subgroup.mem_subgroupOf]
      exact ⟨fun h ↦ ⟨g.2, fun _ ↦ h⟩, fun h ↦ h.2 ()⟩
    subst this
    exact T.fp_iso _ _ (e.trans (Subgroup.subgroupOfEquivOfLe hle)) (T.fp_bar _ hbar)
  · obtain ⟨g, M, hM, h⟩ := hR (L'.restrictScalars ℤ) (full_z hL'.1 hL'.2)
      (good_of H hB hδ hd' hs')
    have hex : ∃ L'' : X.Lat, L''.restrictScalars ℤ = M := ⟨img (autF X g.1⁻¹) L', by
      ext x
      rw [← h x, Submodule.restrictScalars_mem, actU_apply, ← autF_apply, ← apply_mem_img,
        ← img_mul, ← map_mul, mul_inv_cancel, map_one, img_one]; rfl⟩
    refine ⟨g.1, g.2, _, Finset.mem_image_of_mem _ hM, fun x ↦ ?_⟩
    change _ ↔ x ∈ (Classical.epsilon fun L' : X.Lat ↦ L'.restrictScalars ℤ = M).restrictScalars ℤ
    rw [Classical.epsilon_spec hex]
    exact h x

end Inst

/-- `InstC` holds. -/
theorem instC (T : Theory) : InstC T := by
  intro hP hC X hX hiso B hB
  classical
  obtain ⟨H⟩ := nonempty_herm hX hiso
  have : Eps X := ⟨.inl H.hε⟩
  have := (finite_blocks hB).fintype
  refine ⟨fun L hL ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨D, n, rfl, -, hn, -, -, -, hnear⟩ := H.exists_sys hL (π := 1) one_ne_zero hB
    exact (Inst.model_of H hB hP hC hn hL (hnear _ D.good0).1 (hnear _ D.good0).2).1 T
  · by_cases h : ∃ L, X.IsLat L ∧ X.NearDual n L ∧ X.NearSplit B n L
    · obtain ⟨L, hL, hd, hs⟩ := h
      exact (Inst.model_of H hB hP hC hn hL hd hs).2
    · exact ⟨∅, fun L hL hd hs ↦ (h ⟨L, hL, hd, hs⟩).elim⟩

end

end FormTheory
