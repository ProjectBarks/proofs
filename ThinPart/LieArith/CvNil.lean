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

public import ThinPart.LieArith.CvConj
public import ThinPart.LieArith.SplitC
public import TauCeti.Algebra.Lie.CartanExists
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.Algebra.Lie.Sl2.JacobsonMorozov
public import TauCeti.Algebra.Lie.Sl2.Spectrum

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Graded elements, exponentials of arbitrary nilpotents, and dominance -/

theorem sgn_rsysOf {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) : Sgn (rsysOf b) := fun i =>
  ((b.exists_root_eq_sum_int ((rIx b).symm i)).choose_spec.2.1).imp
    (fun h j => h.le _) fun h j => h.le _

section Lie
open LieAlgebra LieAlgebra.IsKilling
variable {F : Type} [Field F] [CharZero F] {D : ℕ} {c : Bracket D F}

/-- The eigenvectors of `ad h` for integer eigenvalues span. -/
def Grd (c : Bracket D F) (h : Vec D F) : Prop :=
  Submodule.span F {x | ∃ z : ℤ, br c h x = (z : F) • x} = ⊤

/-- `h` is a neutral element for the nilpotent `e`. -/
def Neu (c : Bracket D F) (e h : Vec D F) : Prop := br c h e = (2 : F) • e ∧ ∃ y, br c e y = h

theorem two_nsmul' {V : Type} [AddCommGroup V] [Module F V] (x : V) : (2 : ℕ) • x = (2 : F) • x :=
  (Nat.cast_smul_eq_nsmul F 2 x).symm

theorem exists_neu (hc : IsSemisimple c) {e : Vec D F} (he : IsNilpotent (ad c e)) (h0 : e ≠ 0) :
    ∃ h, Neu c e h := by
  let B : SBr D F := ⟨c, hc⟩
  obtain ⟨h, f, T⟩ := TauCeti.exists_isSl2Triple_of_isNilpotent_ad (K := F)
    (e := ((LieOf.vec B).symm e)) (by rw [LieOf.ad_eq]; exact he.map _) h0
  exact ⟨h, T.lie_h_e_smul F, f, T.lie_e_f⟩

variable [IsAlgClosed F]

theorem Neu.grd (hc : IsSemisimple c) {e h : Vec D F} (he : IsNilpotent (ad c e)) (h0 : e ≠ 0)
    (H : Neu c e h) : Grd c h := by
  let B : SBr D F := ⟨c, hc⟩
  obtain ⟨H1, y, H2⟩ := H
  have hh : h ≠ 0 := by
    rintro rfl
    rw [br_zero_left] at H1
    exact h0 ((smul_eq_zero.1 H1.symm).resolve_left two_ne_zero)
  obtain ⟨f, T, -⟩ := TauCeti.existsUnique_isSl2Triple_of_isNilpotent_ad (K := F)
    (e := (LieOf.vec B).symm e) (h := (LieOf.vec B).symm h)
    (by rw [LieOf.ad_eq]; exact he.map _) (show br c h e = (2 : ℕ) • e from H1.trans (two_nsmul' e).symm) ⟨y, H2⟩ hh
  have := TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (K := F) (M := LieOf B) T
  rw [Grd, eq_top_iff]
  intro m _
  have hm : ((LieOf.vec B).symm m) ∈ ⨆ z : ℤ,
      (LieModule.toEnd F (LieOf B) (LieOf B) ((LieOf.vec B).symm h)).eigenspace (z : F) :=
    this ▸ Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := fun m : LieOf B =>
    LieOf.vec B m ∈ Submodule.span F _) hm
    (fun z m hm => Submodule.subset_span ⟨z, Module.End.mem_eigenspace_iff.1 hm⟩) (zero_mem _)
    fun _ _ => add_mem

theorem Grd.exists_rfr (hc : IsSemisimple c) {h : Vec D F} (H : Grd c h) :
    ∃ (S : RSys) (R : RFr S c) (t : Fin S.r → F), h = R.cart t := by
  let B : SBr D F := ⟨c, hc⟩
  have hs : (ad F (LieOf B) ((LieOf.vec B).symm h)).IsSemisimple := by
    refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (eq_top_iff.2 fun m _ => ?_)
    have hm : LieOf.vec B m ∈ Submodule.span F {x | ∃ z : ℤ, br c h x = (z : F) • x} :=
      H ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ => (LieOf.vec B).symm x ∈ ⨆ μ : F,
      (ad F (LieOf B) ((LieOf.vec B).symm h)).eigenspace μ) ?_ (zero_mem _)
      (fun _ _ _ _ => add_mem) (fun r _ _ => Submodule.smul_mem _ r) hm
    rintro x ⟨z, hz⟩
    exact Submodule.mem_iSup_of_mem (z : F) (Module.End.mem_eigenspace_iff.2 hz)
  obtain ⟨C, hC, hmem⟩ := TauCeti.exists_isCartanSubalgebra_mem_of_isSemisimple_ad hs
  obtain ⟨b⟩ := (rootSystem C).nonempty_base
  obtain ⟨y, hy⟩ := TauCeti.exists_isSl2System F C
  let C' : SplitC B := ⟨C, b, y, hy⟩
  exact ⟨_, C'.R, (C'.mem_H h).1 hmem⟩

end Lie

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F}

theorem nil_of_ad {x : Vec X.D F} (hx : IsNilpotent (ad P.c x)) : P.Nil x :=
  LieOf.isNilpotent_of_ad (B := ⟨P.c, P.hc⟩) P.τ P.hom hx

/-- Integer eigenvalues on a Cartan point. -/
theorem exists_int_of_grd {t : Fin X.S.r → F} (H : Grd P.c (P.R.cart t)) :
    ∃ w : Fin X.S.r → ℤ, t = cst F w := by
  have : ∀ i, ∃ z : ℤ, X.S.ev t i = z := fun i => by
    by_contra! hne
    have key : ∀ x ∈ Submodule.span F {x | ∃ z : ℤ, br P.c (P.R.cart t) x = (z : F) • x},
        rc x i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, hz⟩ := hx
        have := congrFun hz (X.ix (.inr i))
        rw [br_cart_apply, evc_inr, Pi.smul_apply, smul_eq_mul] at this
        exact (mul_eq_mul_right_iff.1 this).resolve_left (hne z)
      | zero => rfl
      | add _ _ _ _ h h' => simp only [rc, Pi.add_apply] at *; rw [h, h', add_zero]
      | smul r _ _ h => simp only [rc, Pi.smul_apply] at *; rw [h, smul_zero]
    have := key (P.R.e i) (H ▸ Submodule.mem_top)
    rw [rc_e] at this; simp at this
  choose w hw using fun j => this (X.S.s j)
  exact ⟨w, funext fun j => by simpa using hw j⟩

theorem upV_of_eig {w : Fin X.S.r → ℤ} {x : Vec X.D F} {z : ℤ} (hz : 0 < z)
    (h : br P.c (P.R.cart (cst F w)) x = (z : F) • x) : UpV (X.dl (lift X.S w)) 1 x := by
  have key : ∀ l, X.rw' l ⬝ᵥ w ≠ z → x l = 0 := fun l hl => by
    have := congrFun h l
    rw [br_cart_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : evc (X := X) (cst F w) l = ((X.rw' l ⬝ᵥ w : ℤ) : F) := by
      rw [evc, X.S.evI_cast, X.S.evI_eq]; rfl
    rw [e] at this
    exact (mul_eq_mul_right_iff.1 this).resolve_left fun e => hl (Int.cast_injective e)
  intro l hl
  refine key l fun e => ?_
  rw [Dat.dl, lift_spec, dotProduct_smul, smul_eq_mul , e] at hl
  have := mul_pos (det_sq_pos X.S) hz; omega

/-! ### Dominance -/

/-- The sum of the values on positive roots. -/
def psum (S : RSys) (w : Fin S.r → ℤ) : ℤ := ∑ i, if 0 < hgt S i then S.ev w i else 0

include P in
theorem psum_rfc (hS : Sgn X.S) (j : Fin X.S.r) (w : Fin X.S.r → ℤ) :
    psum X.S (rfc X.S (X.S.s j) w) = psum X.S w - 2 * w j := by
  obtain ⟨π, hr, ha⟩ : ∃ π, IsRf X.S (X.S.s j) π ∧ X.S.IsAut π :=
    ⟨_, isRf (P := P) _, (pm_W (P := P) _).isAut⟩
  have e1 : psum X.S (rfc X.S (X.S.s j) w) =
      ∑ i, if 0 < hgt X.S (π i) then X.S.ev w i else 0 :=
    Fintype.sum_equiv π _ _ fun i => by
      rw [show π (π i) = i from X.S.inj (by rw [hr, hr, rf_rf]), ev_rfc, ← hr]; rfl
  have e2 : ∀ i, (if 0 < hgt X.S (π i) then X.S.ev w i else 0) =
      (if 0 < hgt X.S i then X.S.ev w i else 0) +
        ((if i = X.S.neg (X.S.s j) then -w j else 0) - if i = X.S.s j then w j else 0) := by
    intro i
    have side : ∀ i, 0 < hgt X.S i → i ≠ X.S.s j → 0 < hgt X.S (π i) := fun i hi hne => by
      obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero
        (show ∑ l ∈ univ.erase j, X.S.A i l ≠ 0 by
          rw [← hgt'_sum]; exact ((hgt'_pos (P := P) hS).2 ⟨hi, hne⟩).ne')
      exact hS.pos_of (j := l) (by
        rw [hr, rf_s, if_neg (mem_erase.1 hl).1, sub_zero]; have := hS.nonneg hi l; omega)
    by_cases h1 : i = X.S.s j
    · subst h1; rw [hr.self]; simp [(X.S.neg_ne _).symm]
    by_cases h2 : i = X.S.neg (X.S.s j)
    · subst h2; rw [hr.neg]; simp [X.S.neg_ne, X.S.ev_neg]
    rw [if_neg h1, if_neg h2]
    rcases lt_or_gt_of_ne (hS.ne i) with h | h
    · have := side (X.S.neg i) (by rw [hgt_neg]; omega) fun e => h2 (by rw [← e, X.S.neg_neg])
      rw [ha.neg, hgt_neg] at this
      rw [if_neg (by omega), if_neg (by omega)]; simp
    · rw [if_pos (side i h h1), if_pos h]; simp
  rw [e1, sum_congr rfl fun i _ => e2 i, sum_add_distrib, sum_sub_distrib]
  simp [psum]; ring

theorem cst_act (π : Equiv.Perm (Fin X.S.m)) (w : Fin X.S.r → ℤ) :
    RSys.act π (cst F w) = cst F (RSys.act π w) := funext fun _ => ev_cst _ _

/-- Every integral coweight is conjugate to a dominant one. -/
theorem exists_dom (hS : Sgn X.S) (w : Fin X.S.r → ℤ) :
    ∃ u ∈ P.G0, ∃ w' : Fin X.S.r → ℤ, (∀ j, 0 ≤ w' j) ∧
      ac u (P.R.cart (cst F w)) = P.R.cart (cst F w') := by
  obtain ⟨π, ⟨u, hu, h⟩, hmax⟩ := Set.exists_max_image
    {π : Equiv.Perm (Fin X.S.m) | ∃ u ∈ P.G0, Pm P u π} (fun π => psum X.S (RSys.act π w))
    (Set.toFinite _) ⟨1, 1, one_mem _, pm_one⟩
  refine ⟨u, hu, RSys.act π w, fun j => not_lt.1 fun hj => ?_, by rw [h.cart, cst_act]⟩
  have h2 := (pm_W (P := P) (X.S.s j)).mul h
  have e : RSys.act (P.wπ (X.S.s j) * π) w = rfc X.S (X.S.s j) (RSys.act π w) := by
    have := h2.cart (cst F w)
    rw [ac_mul, h.cart, cst_act, cst_act, ac_W_cart, cst_rfc] at this
    exact funext fun l => Int.cast_injective (α := F) (congrFun (P.R.cart_injective this) l).symm
  have := hmax _ ⟨_, mul_mem (W_mem0 _ _) hu, h2⟩
  simp only [e, psum_rfc (P := P) hS] at this
  omega

variable [IsAlgClosed F]

/-- Every integer-graded element is conjugate to an integral coweight. -/
theorem exists_conj_grd {h : Vec X.D F} (H : Grd P.c h) :
    ∃ u ∈ P.G0, ∃ w : Fin X.S.r → ℤ, ac u (P.R.cart (cst F w)) = h := by
  obtain ⟨S, R, t, rfl⟩ := H.exists_rfr P.hc
  obtain ⟨u, hu, hu'⟩ := exists_conj R
  obtain ⟨t', e⟩ := hu' t
  have H' : Grd P.c (P.R.cart t') := by
    rw [Grd, eq_top_iff]
    intro x _
    have hx : ac u⁻¹ x ∈ Submodule.span F _ := H ▸ Submodule.mem_top
    rw [← ac_ac_inv u x]
    refine Submodule.span_induction (p := fun x _ => ac u x ∈ Submodule.span F _) ?_
      (by rw [ac_zero]; exact zero_mem _) (fun _ _ _ _ h h' => by rw [ac_add]; exact add_mem h h')
      (fun r _ _ h => by rw [ac_smul]; exact Submodule.smul_mem _ r h) hx
    rintro y ⟨z, hz⟩
    exact Submodule.subset_span ⟨z, by rw [← e, ← ac_br (G0_le_Nrm hu), hz, ac_smul]⟩
  obtain ⟨w, rfl⟩ := exists_int_of_grd H'
  exact ⟨u⁻¹, inv_mem hu, w, by rw [← e, ac_inv_ac]⟩

/-- The exponential of every nilpotent element lies in `G0`. -/
theorem E_mem0 {x : Vec X.D F} (hx : P.Nil x) : P.E x ∈ P.G0 := by
  by_cases h0 : x = 0
  · rw [h0, E_zero]; exact one_mem _
  obtain ⟨h, H⟩ := exists_neu P.hc hx.ad h0
  obtain ⟨u, hu, w, rfl⟩ := exists_conj_grd (H.grd P.hc hx.ad h0)
  have h2 : br P.c (P.R.cart (cst F w)) (ac u⁻¹ x) = ((2 : ℤ) : F) • ac u⁻¹ x := by
    rw [← ac_inv_ac u (P.R.cart _), ← ac_br (inv_mem (G0_le_Nrm hu)), H.1, ac_smul]; simp
  have := U_le_G0 _ (E_mem_U (P := P) (upV_of_eig (by norm_num) h2))
  have := mul_mem (mul_mem hu this) (inv_mem hu)
  rwa [conj_E (hx.ac (inv_mem (G0_le_Nrm hu))) (G0_le_Nrm hu), ac_ac_inv] at this

theorem G_eq_G0 : P.G = P.G0 := le_antisymm (G_le fun _ => E_mem0) G0_le_G

end Rep

end

end LieArith.Cv
