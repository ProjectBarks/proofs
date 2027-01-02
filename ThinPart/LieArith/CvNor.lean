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

public import ThinPart.LieArith.CvUni

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Root groups, elements normalizing the Cartan subalgebra, and reflections -/

open Shared.Tor (cor_perm ev_add' ev_smul')

theorem ev_sub' {S : RSys} {F : Type} [CommRing F] (w w' : Fin S.r → F) (i : Fin S.m) :
    S.ev (w - w') i = S.ev w i - S.ev w' i := congrFun (mulVec_sub _ _ _) i

theorem ev_dot (S : RSys) (w : Fin S.r → ℤ) (i : Fin S.m) : S.ev w i = S.A i ⬝ᵥ w := rfl

/-- The reflection of the root `i` on root coordinates. -/
def rf (S : RSys) (i : Fin S.m) (a : Fin S.r → ℤ) : Fin S.r → ℤ := a - (a ⬝ᵥ S.cor i) • S.A i

/-- The reflection of the root `i` on coweights. -/
def rfc (S : RSys) (i : Fin S.m) (w : Fin S.r → ℤ) : Fin S.r → ℤ := w - S.ev w i • S.cor i

theorem rf_dot (S : RSys) (i : Fin S.m) (a w : Fin S.r → ℤ) : rf S i a ⬝ᵥ w = a ⬝ᵥ rfc S i w := by
  simp only [rf, rfc, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ev_dot]; ring

theorem rf_rf (S : RSys) (i : Fin S.m) (a : Fin S.r → ℤ) : rf S i (rf S i a) = a := by
  have : rf S i a ⬝ᵥ S.cor i = -(a ⬝ᵥ S.cor i) := by
    rw [rf_dot, rfc, S.ev_cor, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  rw [rf, this, rf]; simp

/-- The degree of a root for `μ` in coroot coordinates. -/
def dg (S : RSys) (μ : Fin S.r → ℤ) (i : Fin S.m) : ℤ := S.A i ⬝ᵥ (S.C *ᵥ μ)

/-- `μ` vanishes on no root. -/
def Rgl (S : RSys) (μ : Fin S.r → ℤ) : Prop := ∀ i, dg S μ i ≠ 0

theorem dg_neg (S : RSys) (μ : Fin S.r → ℤ) (i : Fin S.m) : dg S μ (S.neg i) = -dg S μ i := by
  simp [dg, S.A_neg]

theorem dg_negμ (S : RSys) (μ : Fin S.r → ℤ) (i : Fin S.m) : dg S (-μ) i = -dg S μ i := by
  simp [dg, mulVec_neg]

theorem Rgl.neg {S : RSys} {μ : Fin S.r → ℤ} (h : Rgl S μ) : Rgl S (-μ) := fun i => by
  rw [dg_negμ]; exact neg_ne_zero.2 (h i)

theorem dg_lift (S : RSys) (ν : Fin S.r → ℤ) (i : Fin S.m) :
    dg S (lift S ν) i = S.C.det * S.C.det * S.ev ν i := ev_lift S ν i

theorem ev_gen_ne (S : RSys) (i : Fin S.m) : S.ev S.gen i ≠ 0 := fun h => by
  obtain ⟨j, -⟩ := Function.ne_iff.1 (S.ne i)
  simpa [RSys.cls] using S.ev_gen_inj (a := .inr i) (b := .inl j) (h.trans (zero_dotProduct _).symm)

theorem ev_gen_inj' (S : RSys) : Function.Injective (S.ev S.gen) := fun i j h => by
  simpa [RSys.cls] using S.ev_gen_inj (a := .inr i) (b := .inr j) h

theorem rgl_gen (S : RSys) : Rgl S (lift S S.gen) := fun i => by
  rw [dg_lift]; exact mul_ne_zero (det_sq_pos S).ne' (ev_gen_ne S i)

theorem reg_gen (S : RSys) (F : Type) [Field F] [CharZero F] :
    Function.Injective (S.ev (cst F S.gen)) ∧ ∀ i, S.ev (cst F S.gen) i ≠ 0 :=
  ⟨fun i j h => ev_gen_inj' S (by rw [ev_cst, ev_cst] at h; exact_mod_cast h),
    fun i => by rw [ev_cst]; exact Int.cast_ne_zero.2 (ev_gen_ne S i)⟩

namespace Dat
variable (X : Dat)
theorem dl_inr (μ : Fin X.S.r → ℤ) (i : Fin X.S.m) : X.dl μ (X.ix (.inr i)) = dg X.S μ i :=
  X.dl_ix μ _
@[simp] theorem dl_inl (μ : Fin X.S.r → ℤ) (j : Fin X.S.r) : X.dl μ (X.ix (.inl j)) = 0 := by
  simp [RSys.wt]
theorem ix_ind {p : Fin X.D → Prop} (h1 : ∀ j, p (X.ix (.inl j))) (h2 : ∀ i, p (X.ix (.inr i)))
    (l : Fin X.D) : p l := by
  obtain ⟨a | a, rfl⟩ := X.ix.surjective l
  exacts [h1 a, h2 a]
end Dat

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] (P : Rep X F)

/-! ### Coordinates -/

/-- The coordinate of the root `i`. -/
abbrev rc (x : Vec X.D F) (i : Fin X.S.m) : F := x (X.ix (.inr i))

/-- The Cartan coordinates. -/
def cc (x : Vec X.D F) : Fin X.S.r → F := fun j => x (X.ix (.inl j))

@[simp] theorem cc_cart (t : Fin X.S.r → F) : cc (P.R.cart t) = t :=
  funext fun j => (P.co_eq _ _).symm.trans (P.R.co_cart_inl _ _)

theorem ext_c {x y : Vec X.D F} (h1 : cc x = cc y) (h2 : ∀ i, rc x i = rc y i) : x = y :=
  funext (X.ix_ind (congrFun h1) h2)

theorem eq_cart' {x : Vec X.D F} (h : ∀ i, rc x i = 0) : x = P.R.cart (cc x) :=
  ext_c (P.cc_cart _).symm fun i => (h i).trans (P.cart_apply _ _).symm

theorem rc_e (i l : Fin X.S.m) : rc (P.R.e i) l = if l = i then 1 else 0 := by
  rw [rc, RFr.e, P.v_eq]; simp [Pi.single_apply]

theorem cc_e (i : Fin X.S.m) : cc (P.R.e i) = 0 := funext fun j => by
  rw [cc, RFr.e, P.v_eq]; simp

theorem e_eq_single (i : Fin X.S.m) : P.R.e i = Pi.single (X.ix (.inr i)) 1 := P.v_eq _

/-- The value of a Cartan point on each coordinate. -/
def evc (t : Fin X.S.r → F) (l : Fin X.D) : F := X.S.evI t (X.ix.symm l)

@[simp] theorem evc_inr (t : Fin X.S.r → F) (i : Fin X.S.m) : evc t (X.ix (.inr i)) = X.S.ev t i := by
  simp [evc, RSys.evI]
@[simp] theorem evc_inl (t : Fin X.S.r → F) (j : Fin X.S.r) : evc t (X.ix (.inl j)) = 0 := by
  simp [evc, RSys.evI]

theorem br_cart_apply (t : Fin X.S.r → F) (x : Vec X.D F) (l : Fin X.D) :
    br P.c (P.R.cart t) x l = evc t l * x l := by
  rw [← ad_mulVec, P.R.ad_cart, dg_eq, mulVec_diagonal]; rfl

theorem br_cart_apply' (t : Fin X.S.r → F) (x : Vec X.D F) (l : Fin X.D) :
    br P.c x (P.R.cart t) l = -(evc t l * x l) := by
  rw [br_swap P.hc, Pi.neg_apply, br_cart_apply]

theorem ev_H (μ : Fin X.S.r → ℤ) (i : Fin X.S.m) : X.S.ev (cst F (X.S.C *ᵥ μ)) i = dg X.S μ i :=
  ev_cst _ _

theorem upV_iff {μ : Fin X.S.r → ℤ} {k : ℤ} {x : Vec X.D F} :
    UpV (X.dl μ) k x ↔ (k ≤ 0 ∨ cc x = 0) ∧ ∀ i, dg X.S μ i < k → rc x i = 0 := by
  constructor
  · intro h
    refine ⟨or_iff_not_imp_left.2 fun hk => funext fun j => h _ (by rw [X.dl_inl]; omega),
      fun i hi => h _ (by rwa [X.dl_inr])⟩
  · rintro ⟨h1, h2⟩
    refine X.ix_ind (fun j hj => ?_) fun i hi => h2 i (by rwa [X.dl_inr] at hi)
    rw [X.dl_inl] at hj
    exact congrFun (h1.resolve_left (not_le.2 hj)) j

theorem upV_e {μ : Fin X.S.r → ℤ} {k : ℤ} {i : Fin X.S.m} (h : k ≤ dg X.S μ i) :
    UpV (X.dl μ) k (P.R.e i) := by
  rw [e_eq_single]; exact UpV.single (by rwa [X.dl_inr])

theorem eq_cart_of_upV {μ : Fin X.S.r → ℤ} (hμ : Rgl X.S μ) {x : Vec X.D F}
    (h1 : UpV (X.dl μ) 0 x) (h2 : UpV (X.dl (-μ)) 0 x) : x = P.R.cart (cc x) :=
  eq_cart' P fun i => by
    rcases lt_or_gt_of_ne (hμ i) with h | h
    · exact (upV_iff.1 h1).2 i h
    · exact (upV_iff.1 h2).2 i (by rw [dg_negμ]; omega)

/-! ### Root groups -/

/-- The root group element. -/
def xr (i : Fin X.S.m) (t : F) : Pr X F := P.E (t • P.R.e i)

/-- The group generated by the unipotent groups of all gradings. -/
def G0 : Subgroup (Pr X F) := ⨆ μ, P.U μ

variable {P}

theorem U_le_G0 (μ : Fin X.S.r → ℤ) : P.U μ ≤ P.G0 := le_iSup (fun μ => P.U μ) μ
theorem G0_le_G : P.G0 ≤ P.G := iSup_le fun _ => U_le_G
theorem G0_le_Nrm : P.G0 ≤ P.Nrm := G0_le_G.trans G_le_Nrm

theorem dg_co (i : Fin X.S.m) : dg X.S (X.S.co i) i = 2 := X.S.two i

theorem xr_mem_U {μ : Fin X.S.r → ℤ} {i : Fin X.S.m} (h : 0 < dg X.S μ i) (t : F) :
    P.xr i t ∈ P.U μ := E_mem_U ((P.upV_e h).smul t)

theorem xr_mem (i : Fin X.S.m) (t : F) : P.xr i t ∈ P.G0 :=
  U_le_G0 _ (xr_mem_U (by rw [dg_co]; norm_num) t)

theorem xr_add (i : Fin X.S.m) (s t : F) : P.xr i (s + t) = P.xr i s * P.xr i t :=
  E_smul_add (nil_e i) s t
@[simp] theorem xr_zero (i : Fin X.S.m) : P.xr i 0 = 1 := by simp [xr, E_zero]
theorem xr_neg (i : Fin X.S.m) (t : F) : P.xr i (-t) = (P.xr i t)⁻¹ := by
  rw [xr, neg_smul, E_neg ((nil_e i).smul t)]; rfl

theorem W_mem0 (i : Fin X.S.m) (t : F) : P.W i t ∈ P.G0 :=
  mul_mem (mul_mem (xr_mem _ _) (xr_mem _ _)) (xr_mem _ _)

theorem T_mem0 (z : Fin X.S.r → Fˣ) : P.T z ∈ P.G0 := by
  have : (⊤ : Subgroup (Fin X.S.r → Fˣ)) ≤ P.G0.comap P.T := by
    rw [← Subgroup.pi_top, Subgroup.pi_le_iff]
    rintro j _ ⟨t, -, rfl⟩
    have := mul_mem (W_mem0 (P := P) (X.S.s j) t) (inv_mem (W_mem0 (X.S.s j) 1))
    rw [W_ratio, X.S.co_s] at this
    change P.T _ ∈ P.G0
    convert this using 2
    ext l
    by_cases h : l = j <;> simp [h]
  exact this trivial

/-! ### Normalizing elements -/

variable (P) in
/-- `u` preserves the Cartan subalgebra. -/
def NC (u : Pr X F) : Prop := u ∈ P.Nrm ∧ ∀ t, ∃ t', ac u (P.R.cart t) = P.R.cart t'

theorem ac_inj (u : Pr X F) : Function.Injective (ac u) :=
  Function.LeftInverse.injective (ac_inv_ac u)

theorem NC.surj {u : Pr X F} (h : P.NC u) (t' : Fin X.S.r → F) :
    ∃ t, ac u (P.R.cart t) = P.R.cart t' := by
  choose f hf using h.2
  let L : (Fin X.S.r → F) →ₗ[F] (Fin X.S.r → F) :=
    { toFun := fun t => cc (ac u (P.R.cart t))
      map_add' := fun a b => by rw [P.R.cart_add, ac_add]; rfl
      map_smul' := fun r a => by rw [P.R.cart_smul, ac_smul]; rfl }
  have hL : ∀ t, ac u (P.R.cart t) = P.R.cart (L t) := fun t => by
    change _ = P.R.cart (cc (ac u _)); rw [hf, cc_cart]
  have hinj : Function.Injective L := fun a b e =>
    P.R.cart_injective (ac_inj u (by rw [hL, hL, e]))
  obtain ⟨t, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj t'
  exact ⟨t, hL t⟩

theorem NC.inv {u : Pr X F} (h : P.NC u) : P.NC u⁻¹ := ⟨inv_mem h.1, fun t => by
  obtain ⟨t', e⟩ := h.surj t; exact ⟨t', by rw [← e, ac_inv_ac]⟩⟩

theorem NC.mul {u v : Pr X F} (h : P.NC u) (h' : P.NC v) : P.NC (u * v) :=
  ⟨mul_mem h.1 h'.1, fun t => by
    obtain ⟨a, ha⟩ := h'.2 t; obtain ⟨b, hb⟩ := h.2 a; exact ⟨b, by rw [ac_mul, ha, hb]⟩⟩

theorem nc_T (z : Fin X.S.r → Fˣ) : P.NC (P.T z) := ⟨P.T_mem_Nrm z, fun t => ⟨t, P.ac_T_cart z t⟩⟩
theorem nc_one : P.NC 1 := ⟨one_mem _, fun t => ⟨t, ac_one _⟩⟩
theorem nc_W (i : Fin X.S.m) : P.NC (P.W i 1) := ⟨G0_le_Nrm (W_mem0 i 1), fun t => ⟨_, P.ac_W_cart i t⟩⟩

/-- The transport attached to a normalizing element. -/
def NC.tr {u : Pr X F} (h : P.NC u) : RFr.Tr P.R P.R where
  σ := RingHom.id F
  f := (toLin' (u.2 : Mat X.D F)).toAddMonoidHom
  smul r x := mulVec_smul _ r x
  br := ac_br h.1
  inj := ac_inj u
  cart j := by rw [← P.R.cart_single]; exact h.2 _
  cart' j := by rw [← P.R.cart_single]; exact h.surj _

variable (P) in
/-- `u` permutes the root lines by `π`. -/
def Pm (u : Pr X F) (π : Equiv.Perm (Fin X.S.m)) : Prop :=
  P.NC u ∧ ∀ i, ∃ c : F, c ≠ 0 ∧ ac u (P.R.e i) = c • P.R.e (π i)

theorem NC.pm {u : Pr X F} (h : P.NC u) : Pm P u h.tr.perm := ⟨h, h.tr.rt_spec⟩

theorem Pm.eq {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) : h.1.tr.perm = π :=
  Equiv.ext fun i => let ⟨_, _, e⟩ := h.2 i; h.1.tr.rt_eq e

theorem Pm.unique {u : Pr X F} {π π' : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) (h' : Pm P u π') :
    π = π' := h.eq.symm.trans h'.eq

theorem Pm.isAut {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) : X.S.IsAut π :=
  h.eq ▸ h.1.tr.isAut P.hc P.hc

theorem Pm.cart {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) (t : Fin X.S.r → F) :
    ac u (P.R.cart t) = P.R.cart (RSys.act π t) := h.eq ▸ h.1.tr.map_cart_eq P.hc P.hc t

theorem Pm.pr {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) (l i : Fin X.S.m) :
    pr X.S (π l) (π i) = pr X.S l i := h.eq ▸ cor_perm P.hc h.1.tr i l

theorem Pm.mul {u v : Pr X F} {π π' : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) (h' : Pm P v π') :
    Pm P (u * v) (π * π') := ⟨h.1.mul h'.1, fun i => by
  obtain ⟨a, ha, e⟩ := h'.2 i; obtain ⟨b, hb, e'⟩ := h.2 (π' i)
  exact ⟨a * b, mul_ne_zero ha hb, by rw [ac_mul, e, ac_smul, e', smul_smul]; rfl⟩⟩

theorem Pm.inv {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) : Pm P u⁻¹ π⁻¹ :=
  ⟨h.1.inv, fun i => by
    obtain ⟨a, ha, e⟩ := h.2 (π.symm i)
    rw [Equiv.apply_symm_apply] at e
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    have := congrArg (ac u⁻¹) e
    rw [ac_inv_ac, ac_smul] at this
    rw [show (π⁻¹) i = π.symm i from rfl, this, inv_smul_smul₀ ha]⟩

theorem pm_one : Pm P 1 1 := ⟨nc_one, fun i => ⟨1, one_ne_zero, by simp⟩⟩
theorem pm_T (z : Fin X.S.r → Fˣ) : Pm P (P.T z) 1 :=
  ⟨nc_T z, fun i => ⟨_, Units.ne_zero _, P.ac_T_e z i⟩⟩

theorem Pm.fix {u : Pr X F} (h : Pm P u 1) (t : Fin X.S.r → F) : ac u (P.R.cart t) = P.R.cart t := by
  rw [h.cart]; congr 1; exact X.S.comp_ev t

/-- An element fixing every root line acts on the Lie algebra through the torus. -/
theorem Pm.mem_T {u : Pr X F} (h : Pm P u 1) : u.2 ∈ P.R.T.range :=
  P.R.mem_range_T_of_fix P.hc (reg_gen X.S F) (aut h.1.1) (h.fix _)

theorem Pm.conj_xr {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) (i : Fin X.S.m) :
    ∃ c : F, c ≠ 0 ∧ ∀ t, u * P.xr i t * u⁻¹ = P.xr (π i) (c * t) := by
  obtain ⟨c, hc, e⟩ := h.2 i
  exact ⟨c, hc, fun t => by
    rw [xr, xr, conj_E ((nil_e i).smul t) h.1.1, ac_smul, e, smul_smul, mul_comm]⟩

end Rep

end

end LieArith.Cv
