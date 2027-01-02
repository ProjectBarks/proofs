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

public import SuperApproximation.Affine.Openness
public import SuperApproximation.Adjoint.Center

/-!
# Components of the adjoint model over `ℚ_p`
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV LieModel pexp plog)
open scoped NumberField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! ### Central idempotents and the exponential -/

section Idem
variable {p D : ℕ} [hp : Fact p.Prime] {e x y : PMat p D}

/-- The component of a group element. -/
def cut (e g : PMat p D) : PMat p D := 1 + e * (g - 1)

theorem cut_mul (he : e * e = e) (hx : e * x = x * e) : cut e (x * y) = cut e x * cut e y := by
  have h1 : e * (x - 1) * (e * (y - 1)) = e * ((x - 1) * (y - 1)) := by
    have : (x - 1) * e = e * (x - 1) := by rw [sub_mul, mul_sub, hx, one_mul, mul_one]
    rw [mul_assoc, ← mul_assoc (x - 1), this, ← mul_assoc, ← mul_assoc, he, mul_assoc]
  have h2 : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by noncomm_ring
  rw [cut, cut, cut, h2, mul_add, mul_add, ← h1]; noncomm_ring

theorem mul_cut (he : e * e = e) (g : PMat p D) : e * (cut e g - 1) = e * (g - 1) := by
  rw [cut, add_sub_cancel_left, ← mul_assoc, he]

theorem pexp_cut (he : e * e = e) (hx : Dp 2 x) (hex : Dp 2 (e * x)) (hc : e * x = x * e) :
    pexp (e * x) = cut e (pexp x) := by
  have h1 : e * pexp x = pexp (e * x) * e :=
    intertwine_pexp hx hex (by rw [mul_assoc, ← hc, ← mul_assoc, he])
  have h2 : (1 - e) * (pexp (e * x) - 1) = 0 :=
    mul_pexp_sub_one hex (by rw [sub_mul, one_mul, ← mul_assoc, he, sub_self])
  have h3 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h4 : pexp (e * x) * e = e * pexp (e * x) :=
    (commute_pexp hex (by rw [← mul_assoc, he, mul_assoc, ← hc, ← mul_assoc, he])).symm
  rw [cut, mul_sub, h1, h4, mul_one]
  rw [sub_mul, one_mul, mul_sub, mul_one, sub_eq_zero] at h2
  rw [← h2]; abel

theorem plog_cut (he : e * e = e) (hx : Dp 2 (x - 1)) (hex : Dp 2 (e * plog x))
    (hc : e * x = x * e) : plog (cut e x) = e * plog x := by
  have := pexp_cut he (dp_plog le_rfl hx) hex (commute_plog hx hc)
  rw [pexp_plog hx] at this
  rw [← this, plog_pexp hex]

theorem lmul_cut (he : e * e = e) (hx : Dp 2 x) (hy : Dp 2 y) (hex : Dp 2 (e * x))
    (hey : Dp 2 (e * y)) (hel : Dp 2 (e * lmul x y)) (hcx : e * x = x * e) (hcy : e * y = y * e) :
    lmul (e * x) (e * y) = e * lmul x y := by
  rw [lmul, lmul, ← plog_cut he (dp_pexp_mul le_rfl hx hy) hel, cut_mul he (commute_pexp hx hcx),
    ← pexp_cut he hx hex hcx, ← pexp_cut he hy hey hcy]
  exact ((Commute.mul_right (commute_pexp hx hcx) (commute_pexp hy hcy))).eq

end Idem

/-! ### Components -/

theorem ι_orth {K : Type} [Field K] [NumberField K] {p D : ℕ} [Fact p.Prime] (S : KEmb K D)
    {k l : Fin (kdec p K).n} (h : k ≠ l) (x : (kdec p K).L k) (y : (kdec p K).L l) :
    S.ι p k x * S.ι p l y = 0 := by
  rw [KEmb.ι_apply, KEmb.ι_apply, ← KEmb.φ_mul, KDec.inc_mul_inc _ h, map_zero]

/-- The embedding of the `i`-th centroid. -/
def kemb {𝔤 : LieModel} (i : Fin 𝔤.r) : KEmb (𝔤.K i) 𝔤.D := ⟨𝔤.sc i, 𝔤.sc_mul i, sc_inj, 𝔤.sc_int i⟩

variable (p : ℕ) [hp : Fact p.Prime] (𝔤 : LieModel)

/-- The components over `p`. -/
structure Comp where
  /-- The factor. -/
  i : Fin 𝔤.r
  /-- The place. -/
  k : Fin (kdec p (𝔤.K i)).n
deriving DecidableEq

/-- Components as pairs. -/
def Comp.equiv : Comp p 𝔤 ≃ Σ i : Fin 𝔤.r, Fin (kdec p (𝔤.K i)).n :=
  ⟨fun κ => ⟨κ.i, κ.k⟩, fun κ => ⟨κ.1, κ.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (Comp p 𝔤) := Fintype.ofEquiv _ (Comp.equiv p 𝔤).symm

variable {p 𝔤}

theorem Zq_eq (i : Fin 𝔤.r) : Zq p 𝔤 i = LinearMap.range ((kemb i).φ p) :=
  ((kemb i).range_φ).symm

theorem apq_eq_mul {i : Fin 𝔤.r} {z X : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 i) (hX : X ∈ Vq p 𝔤) :
    apq p 𝔤 z X = z * X := by
  obtain ⟨x, rfl⟩ := hX
  have h1 : ∀ a : 𝔤.K i, adq p 𝔤 (tp p (𝔤.sc i a) *ᵥ x) = tp p (𝔤.sc i a) * adq p 𝔤 x := fun a =>
    vec_ind (adq p 𝔤 ∘ₗ (tp p (𝔤.sc i a)).mulVecLin)
      (LinearMap.mulLeft ℚ_[p] (tp p (𝔤.sc i a)) ∘ₗ adq p 𝔤)
      (fun x => by simp [tp_mulVec, ← map_mul, 𝔤.sc_ad]) x
  rw [apq, unq_adq]
  exact (spanP_le (T := LinearMap.eqLocus (adq p 𝔤 ∘ₗ evAt x)
    (LinearMap.mulRight ℚ_[p] (adq p 𝔤 x))) (by rintro _ ⟨a, rfl⟩; exact h1 a)) hz

theorem Zq_mul_mem {i : Fin 𝔤.r} {z X : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 i) (hX : X ∈ Vq p 𝔤) :
    z * X ∈ Vq p 𝔤 := apq_eq_mul hz hX ▸ apq_mem z X

theorem Zq_comm {i : Fin 𝔤.r} {y z : PMat p 𝔤.D} (hy : y ∈ Zq p 𝔤 i) (hz : z ∈ Zq p 𝔤 i) :
    y * z = z * y := Env_comm (Zq_le_Env i hy) hz

theorem br_mul_left {z X Y : PMat p 𝔤.D} (h : Y * z = z * Y) : br (z * X) Y = z * br X Y := by
  simp only [br, mul_sub, mul_assoc, ← mul_assoc Y, h]

theorem br_mul_right {z X Y : PMat p 𝔤.D} (h : X * z = z * X) : br X (z * Y) = z * br X Y := by
  simp only [br, mul_sub, mul_assoc, ← mul_assoc X, h]

theorem card_comp_le : Fintype.card (Comp p 𝔤) ≤ ∑ i, Module.finrank ℚ (𝔤.K i) := by
  rw [Fintype.card_congr (Comp.equiv p 𝔤), Fintype.card_sigma]
  exact sum_le_sum fun i _ => by simpa using (kdec p (𝔤.K i)).n_le

namespace Comp
variable (κ : Comp p 𝔤)

/-- The idempotent of a component. -/
def e : PMat p 𝔤.D := (kemb κ.i).ι p κ.k 1

/-- The frame of the factor. -/
abbrev F : Frame κ.i := frame κ.i

/-- `z` lies in the local field of the component. -/
def Loc (z : PMat p 𝔤.D) : Prop := z ∈ Zq p 𝔤 κ.i ∧ κ.e * z = z

theorem e_mem : κ.e ∈ Zq p 𝔤 κ.i := by rw [Zq_eq]; exact ⟨_, rfl⟩
theorem e_ne : κ.e ≠ 0 := (kemb κ.i).ι_ne
theorem e_mul_e : κ.e * κ.e = κ.e := by rw [e, ← KEmb.ι_mul, mul_one]
theorem e_env : κ.e ∈ Env p 𝔤 := Zq_le_Env _ κ.e_mem
theorem comm {y : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) : κ.e * y = y * κ.e := (Env_comm hy κ.e_mem).symm
theorem commV {X : PMat p 𝔤.D} (hX : X ∈ Vq p 𝔤) : κ.e * X = X * κ.e := κ.comm (Vq_le_Env hX)
theorem e_mul_idem : κ.e * tp p (idem 𝔤 κ.i) = κ.e := by
  rw [Zq_comm κ.e_mem (tp_mem_Zq 1), idem_mul_Zq κ.e_mem]

theorem e_orth_same (i : Fin 𝔤.r) (k l : Fin (kdec p (𝔤.K i)).n) (h : k ≠ l) :
    (⟨i, k⟩ : Comp p 𝔤).e * (⟨i, l⟩ : Comp p 𝔤).e = 0 :=
  ι_orth (p := p) (kemb i) h 1 1

theorem e_orth {κ μ : Comp p 𝔤} (h : κ ≠ μ) : κ.e * μ.e = 0 := by
  by_cases hij : κ.i = μ.i
  · obtain ⟨i, k⟩ := κ; obtain ⟨j, l⟩ := μ
    change i = j at hij
    subst hij
    exact e_orth_same i k l fun e => h (by rw [e])
  · exact Zq_mul_Zq (y := κ.e) (z := μ.e) hij κ.e_mem μ.e_mem

theorem sum_e_fac (i : Fin 𝔤.r) :
    ∑ k, (⟨i, k⟩ : Comp p 𝔤).e = tp p (idem 𝔤 i) := by
  change ∑ k, (kemb i).φ p ((kdec p (𝔤.K i)).inc k 1) = _
  rw [← map_sum]
  have := (kdec p (𝔤.K i)).sum_inc 1
  simp only [map_one] at this
  rw [this, KEmb.φ_one]; rfl

theorem sum_e : ∑ κ : Comp p 𝔤, κ.e = 1 := by
  rw [← (Comp.equiv p 𝔤).symm.sum_comp, Fintype.sum_sigma, ← sum_idem]
  exact sum_congr rfl fun i _ => sum_e_fac i

theorem exists_loc {z : PMat p 𝔤.D} (hz : κ.Loc z) : ∃ x, (kemb κ.i).ι p κ.k x = z := by
  obtain ⟨hz, h⟩ := hz
  rw [Zq_eq] at hz
  obtain ⟨y, rfl⟩ := hz
  exact ⟨_, ((kemb κ.i).ι_mul_φ 1 y).symm.trans h⟩

theorem loc_ι (x : (kdec p (𝔤.K κ.i)).L κ.k) : κ.Loc ((kemb κ.i).ι p κ.k x) :=
  ⟨by rw [Zq_eq]; exact ⟨_, rfl⟩, by rw [e, ← KEmb.ι_mul, one_mul]⟩

theorem loc_e : κ.Loc κ.e := ⟨κ.e_mem, κ.e_mul_e⟩
theorem loc_mul {z : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 κ.i) : κ.Loc (κ.e * z) :=
  ⟨Zq_mul κ.e_mem hz, by rw [← mul_assoc, e_mul_e]⟩
theorem loc_sc (a : 𝔤.K κ.i) : κ.Loc (κ.e * tp p (𝔤.sc κ.i a)) := κ.loc_mul (tp_mem_Zq a)

variable {κ} in
theorem Loc.mul {z w : PMat p 𝔤.D} (hz : κ.Loc z) (hw : κ.Loc w) : κ.Loc (z * w) :=
  ⟨Zq_mul hz.1 hw.1, by rw [← mul_assoc, hz.2]⟩
variable {κ} in
theorem Loc.add {z w : PMat p 𝔤.D} (hz : κ.Loc z) (hw : κ.Loc w) : κ.Loc (z + w) :=
  ⟨add_mem hz.1 hw.1, by rw [mul_add, hz.2, hw.2]⟩
variable {κ} in
theorem Loc.sub {z w : PMat p 𝔤.D} (hz : κ.Loc z) (hw : κ.Loc w) : κ.Loc (z - w) :=
  ⟨sub_mem hz.1 hw.1, by rw [mul_sub, hz.2, hw.2]⟩
variable {κ} in
theorem Loc.smul {z : PMat p 𝔤.D} (hz : κ.Loc z) (r : ℚ_[p]) : κ.Loc (r • z) :=
  ⟨Submodule.smul_mem _ _ hz.1, by rw [mul_smul_comm, hz.2]⟩
variable {κ} in
theorem Loc.zero : κ.Loc 0 := ⟨zero_mem _, mul_zero _⟩
variable {κ} in
theorem Loc.mul_e {z : PMat p 𝔤.D} (hz : κ.Loc z) : z * κ.e = κ.e * z := Zq_comm hz.1 κ.e_mem

theorem exists_inv {z : PMat p 𝔤.D} (hz : κ.Loc z) (h0 : z ≠ 0) : ∃ w, κ.Loc w ∧ z * w = κ.e := by
  obtain ⟨x, rfl⟩ := κ.exists_loc hz
  exact ⟨_, κ.loc_ι x⁻¹, by rw [← KEmb.ι_mul, mul_inv_cancel₀ (by rintro rfl; simp at h0)]; rfl⟩

/-! #### The Lie algebra of a component -/

/-- The Lie algebra of the component. -/
def V : Submodule ℚ_[p] (PMat p 𝔤.D) :=
  Vq p 𝔤 ⊓ LinearMap.eqLocus (LinearMap.mulLeft ℚ_[p] κ.e) LinearMap.id

variable {κ} in
theorem mem_V {X : PMat p 𝔤.D} : X ∈ κ.V ↔ X ∈ Vq p 𝔤 ∧ κ.e * X = X := Iff.rfl

theorem proj_mem {X : PMat p 𝔤.D} (hX : X ∈ Vq p 𝔤) : κ.e * X ∈ κ.V :=
  ⟨Zq_mul_mem κ.e_mem hX, show κ.e * (κ.e * X) = κ.e * X by rw [← mul_assoc, e_mul_e]⟩

theorem V_lie : ∀ x ∈ κ.V, ∀ y ∈ κ.V, br x y ∈ κ.V := fun x hx y hy => by
  rw [mem_V] at hx hy ⊢
  exact ⟨Vq_lie _ hx.1 _ hy.1, by rw [← br_mul_left (κ.commV hy.1).symm, hx.2]⟩

/-- The saturated lattice of the component. -/
def lat : LieLat p 𝔤.D where
  V := κ.V
  L := { carrier := {x | x ∈ κ.V ∧ Dp 0 x}
         add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, hx.2.add hy.2⟩
         zero_mem' := ⟨zero_mem _, Dp.zero 0⟩
         neg_mem' := fun hx => ⟨neg_mem hx.1, hx.2.neg⟩ }
  c := 0
  le_V _ h := h.1
  int _ h := h.2
  lie := κ.V_lie
  br_mem x hx y hy := ⟨κ.V_lie x hx.1 y hy.1, hx.2.br hy.2⟩
  sat _ h h' := ⟨h, h'⟩

variable {κ} in
theorem mem_F {i : ℤ} {X : PMat p 𝔤.D} : X ∈ κ.lat.F i ↔ X ∈ κ.V ∧ Dp i X :=
  ⟨fun h => ⟨LieLat.F_V h, LieLat.F_dp h⟩, fun h => LieLat.mem_F_of_dp' h.1 h.2 (by simp [lat])⟩

variable {κ} in
theorem ω_eq : κ.lat.ω = 8 := rfl

theorem sum_proj (X : PMat p 𝔤.D) : ∑ κ : Comp p 𝔤, κ.e * X = X := by
  rw [← sum_mul, sum_e, one_mul]

theorem apq_mem_V {y X : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) (hX : X ∈ κ.V) : apq p 𝔤 y X ∈ κ.V := by
  rw [mem_V] at hX ⊢
  refine ⟨apq_mem _ _, ?_⟩
  rw [← apq_eq_mul κ.e_mem (apq_mem _ _), ← apq_mul, κ.comm hy, apq_mul,
    apq_eq_mul κ.e_mem hX.1, hX.2]

theorem proj_apq {y X : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) (hX : X ∈ Vq p 𝔤) :
    κ.e * apq p 𝔤 y X = apq p 𝔤 y (κ.e * X) := by
  rw [← apq_eq_mul κ.e_mem (apq_mem _ _), ← apq_mul, κ.comm hy, apq_mul, apq_eq_mul κ.e_mem hX]

variable {κ} in
theorem apq_e {X : PMat p 𝔤.D} (hX : X ∈ Vq p 𝔤) : apq p 𝔤 κ.e X = κ.e * X :=
  apq_eq_mul κ.e_mem hX

theorem loc_act {z X : PMat p 𝔤.D} (hz : κ.Loc z) (hX : X ∈ Vq p 𝔤) : z * X ∈ κ.V :=
  ⟨Zq_mul_mem hz.1 hX, show κ.e * (z * X) = z * X by rw [← mul_assoc, hz.2]⟩

/-! #### Coordinates -/

/-- The `a`-th basis vector of the component. -/
def b (a : Fin κ.F.n) : PMat p 𝔤.D := κ.e * adq p 𝔤 (vp p (κ.F.b a))

/-- The `a`-th coordinate. -/
def cf (a : Fin κ.F.n) (X : PMat p 𝔤.D) : PMat p 𝔤.D := κ.e * κ.F.cfq a (unq p 𝔤 X)

theorem b_mem (a : Fin κ.F.n) : κ.b a ∈ κ.V := κ.proj_mem (adq_mem _)
theorem loc_cf (a : Fin κ.F.n) (X : PMat p 𝔤.D) : κ.Loc (κ.cf a X) := κ.loc_mul (κ.F.cfq_mem _ _)

theorem e_mul_e_mul {z : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 κ.i) (w : PMat p 𝔤.D) :
    κ.e * z * (κ.e * w) = κ.e * (z * w) := by
  rw [mul_assoc, ← mul_assoc z, Zq_comm hz κ.e_mem, ← mul_assoc, ← mul_assoc, e_mul_e, mul_assoc]

theorem cf_mul_b (c a : Fin κ.F.n) (x : PVec p 𝔤.D) :
    κ.e * κ.F.cfq c x * κ.b a = adq p 𝔤 (κ.e *ᵥ (κ.F.cfq c x *ᵥ vp p (κ.F.b a))) := by
  rw [b, κ.e_mul_e_mul (κ.F.cfq_mem _ _), ← apq_eq_mul (κ.F.cfq_mem _ _) (adq_mem _),
    ← apq_e (apq_mem _ _), apq_adq, apq_adq]

theorem recon {X : PMat p 𝔤.D} (hX : X ∈ κ.V) : ∑ a, κ.cf a X * κ.b a = X := by
  obtain ⟨⟨x, rfl⟩, h⟩ := mem_V.1 hX
  simp only [cf, unq_adq, cf_mul_b]
  rw [← map_sum, ← mulVec_sum, κ.F.reconq, mulVec_mulVec, e_mul_idem, ← apq_adq (κ.e) x, apq_e, h]
  exact adq_mem _

theorem cf_mul {z X : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 κ.i) (hX : X ∈ Vq p 𝔤) (a : Fin κ.F.n) :
    κ.cf a (z * X) = z * κ.cf a X := by
  obtain ⟨x, rfl⟩ := hX
  rw [← apq_eq_mul hz (adq_mem _), apq_adq, cf, cf, unq_adq, unq_adq, κ.F.cfq_Zq hz, ← mul_assoc,
    Zq_comm κ.e_mem hz, mul_assoc]

theorem cf_b (a c : Fin κ.F.n) : κ.cf a (κ.b c) = if a = c then κ.e else 0 := by
  rw [b, κ.cf_mul κ.e_mem (adq_mem _), cf, unq_adq, ← mul_assoc, e_mul_e, κ.F.cfq_b]
  split_ifs
  · exact κ.e_mul_idem
  · exact mul_zero _

theorem cf_add (a : Fin κ.F.n) (X Y : PMat p 𝔤.D) : κ.cf a (X + Y) = κ.cf a X + κ.cf a Y := by
  simp [cf, mul_add]
theorem cf_sub (a : Fin κ.F.n) (X Y : PMat p 𝔤.D) : κ.cf a (X - Y) = κ.cf a X - κ.cf a Y := by
  simp [cf, mul_sub]
theorem cf_smul (a : Fin κ.F.n) (r : ℚ_[p]) (X : PMat p 𝔤.D) : κ.cf a (r • X) = r • κ.cf a X := by
  simp [cf]
theorem cf_sum {ι : Type*} (a : Fin κ.F.n) (s : Finset ι) (X : ι → PMat p 𝔤.D) :
    κ.cf a (∑ j ∈ s, X j) = ∑ j ∈ s, κ.cf a (X j) := by simp [cf, mul_sum]

/-- The matrix unit of the component. -/
def u (a c : Fin κ.F.n) : PMat p 𝔤.D := κ.e * tp p (κ.F.u a c)

theorem u_env (a c : Fin κ.F.n) : κ.u a c ∈ Env p 𝔤 := Env_mul κ.e_env (tp_mem_Env (κ.F.u_mem a c))

theorem apq_u (a c : Fin κ.F.n) (X : PMat p 𝔤.D) : apq p 𝔤 (κ.u a c) X = κ.cf c X * κ.b a := by
  rw [u, cf, cf_mul_b, apq_mul,
    show apq p 𝔤 (tp p (κ.F.u a c)) X = adq p 𝔤 (κ.F.cfq c (unq p 𝔤 X) *ᵥ vp p (κ.F.b a)) by
      rw [apq, κ.F.uq_mulVec], apq_adq]

theorem expand {y : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) :
    κ.e * y = ∑ a, ∑ c, κ.cf a (apq p 𝔤 y (κ.b c)) * κ.u a c := by
  rw [← e_mul_idem, mul_assoc, κ.F.expandq hy]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [b, ← κ.proj_apq hy (adq_mem _), κ.cf_mul κ.e_mem (apq_mem _ _), cf,
    show unq p 𝔤 (apq p 𝔤 y (adq p 𝔤 (vp p (κ.F.b c)))) = y *ᵥ vp p (κ.F.b c) by rw [apq, unq_adq, unq_adq], u,
    ← mul_assoc κ.e κ.e, e_mul_e, κ.e_mul_e_mul (κ.F.cfq_mem _ _)]

end Comp

end

end Calculus.Ad
