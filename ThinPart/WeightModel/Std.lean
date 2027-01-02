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

public import ThinPart.WeightModel.Mod
public import ThinPart.Shared.Tr.Main

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # The canonical representation in standard coordinates -/

/-! ### Rescaling a frame -/

section Rsc
variable {S : RSys} {D : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)
  (z : Fin S.r → Fˣ)

/-- The factor of a basis vector under a torus twist. -/
def tf (a : S.Ix) : F := ((RFr.tor z a : Fˣ) : F)

theorem tf_ne (a : S.Ix) : tf z a ≠ 0 := Units.ne_zero _

/-- The frame twisted by a torus element. -/
def rsc : RFr S c where
  v a := tf z a • R.v a
  w a := (tf z a)⁻¹ • R.w a
  dual a b := by
    rw [smul_dotProduct, dotProduct_smul, R.dual, smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · subst h; simp [tf_ne]
    · simp
  recon x := by
    conv_rhs => rw [← R.recon x]
    refine sum_congr rfl fun a _ => ?_
    rw [smul_dotProduct, smul_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ (tf_ne z a),
      one_mul]
  comm i j := by rw [br_smul_left, br_smul_right, R.comm]; simp
  act j i := by
    rw [br_smul_left, br_smul_right, R.act, show tf z (.inl j) = 1 by simp [tf], one_smul,
      smul_comm]
  opp i := by
    rw [br_smul_left, br_smul_right, R.opp, smul_smul]
    simp [tf, S.A_neg]
  sum_ne i j l h := by
    rw [br_smul_left, br_smul_right]
    exact smul_ne_zero (tf_ne z _) (smul_ne_zero (tf_ne z _) (R.sum_ne i j l h))

theorem rsc_cart (t : Fin S.r → F) : (rsc R z).cart t = R.cart t := by
  change ∑ j, t j • tf z (.inl j) • R.h j = _; simp [RFr.cart, tf]

theorem rsc_e (i : Fin S.m) : (rsc R z).e i = ((mono z (S.A i) : Fˣ) : F) • R.e i := rfl

theorem rsc_eS (j : Fin S.r) : eS (rsc R z) j = (z j : F) • eS R j := by simp [rsc_e, S.A_s]

theorem rsc_fS (j : Fin S.r) : fS (rsc R z) j = (z j : F)⁻¹ • fS R j := by
  simp [rsc_e, S.A_s, S.A_neg]

end Rsc

/-! ### Linear combinations of the model -/

section Lin
variable {S : RSys} {D : ℕ} (h : S.r + S.m = D) (F : Type) [Field F]

/-- The model in standard coordinates. -/
def tm : Vec D F →ₗ[F] Mat (nn S) F :=
  Fintype.linearCombination F fun l => mq F (mdl S ((ixOf S h).symm l))

variable {F}

theorem tm_single (a : S.Ix) : tm h F (Pi.single (ixOf S h a) 1) = mq F (mdl S a) := by
  simp [tm]

theorem tm_apply (x : Vec D F) : tm h F x = ∑ a, x (ixOf S h a) • mq F (mdl S a) := by
  rw [tm, Fintype.linearCombination_apply, ← Equiv.sum_comp (ixOf S h)]; simp

end Lin

variable (S : RSys) in
/-- The Gram matrix of the trace form. -/
def tg : Matrix S.Ix S.Ix ℚ := Matrix.of fun a b => (mdl S a * mdl S b).trace

variable (S : RSys) in
/-- The dual of the model for the trace form. -/
def du (a : S.Ix) : Mat (nn S) ℚ := ∑ b, (tg S)⁻¹ a b • mdl S b

theorem tr_du {S : RSys} (hd : IsUnit (tg S).det) (a b : S.Ix) :
    (du S a * mdl S b).trace = if a = b then 1 else 0 := by
  have := congrFun (congrFun (nonsing_inv_mul _ hd) a) b
  rw [Matrix.one_apply] at this
  rw [← this, du, sum_mul, trace_sum, Matrix.mul_apply]
  simp [tg]

theorem tr_du_tm {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] (h : S.r + S.m = D)
    (hd : IsUnit (tg S).det) (x : Vec D F) (a : S.Ix) :
    (mq F (du S a) * tm h F x).trace = x (ixOf S h a) := by
  rw [tm_apply, mul_sum, trace_sum, sum_eq_single a]
  · rw [mul_smul_comm, trace_smul, ← mq_mul, mq_tr, tr_du hd]; simp
  · intro b _ hb
    rw [mul_smul_comm, trace_smul, ← mq_mul, mq_tr, tr_du hd]; simp [hb.symm]
  · simp

theorem tm_inj {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] (h : S.r + S.m = D)
    (hd : IsUnit (tg S).det) : Function.Injective (tm h F) := fun x y e => funext fun l => by
  obtain ⟨a, rfl⟩ := (ixOf S h).surjective l
  rw [← tr_du_tm h hd x, e, tr_du_tm h hd]

/-! ### The change of basis -/

namespace Can
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} {R : RFr S c}
  (X : Can R)

/-- The same modules for a twisted frame. -/
def twist (z : Fin S.r → Fˣ) : Can (rsc R z) where
  hc := X.hc
  hs := X.hs
  n := X.n
  M := X.M
  T i := (IsTop.exists_top (v := (X.T i).v)
    ⟨(X.T i).hv.ne, fun j => by rw [hS, rsc_cart]; exact (X.T i).hv.wt j, fun j => by
      rw [rsc_eS, map_smul, smul_mulVec, (X.T i).hv.kill, smul_zero]⟩ X.hc X.hs).choose

/-- The scaling of a basis vector. -/
def lam (R : RFr S c) : S.Ix → F
  | .inl _ => 1
  | .inr i => lm R i

include X in
theorem lam_ne (a : S.Ix) : lam R a ≠ 0 := by
  rcases a with j | i
  exacts [one_ne_zero, (X.lm_mul i).1]

theorem τ_lam (a : S.Ix) : X.τ (lam R a • R.v a) = mq F (mdl S a) := by
  rcases a with j | i
  · rw [lam, one_smul]; exact X.τ_h j
  · rw [← X.τ_nv, X.nv_eq]; rfl

/-- The standard vector of an index. -/
abbrev sv (R : RFr S c) (a : S.Ix) : Vec D F := Pi.single (ixOf S R.card_eq a) 1

/-- The change of basis as a linear equivalence. -/
def Be : Vec D F ≃ₗ[F] Vec D F where
  toFun x := ∑ a, (x (ixOf S R.card_eq a) * lam R a) • R.v a
  invFun y l := (lam R ((ixOf S R.card_eq).symm l))⁻¹ * R.co ((ixOf S R.card_eq).symm l) y
  map_add' x y := by simp [add_mul, add_smul, sum_add_distrib]
  map_smul' t x := by simp [mul_assoc, mul_smul, smul_sum]
  left_inv x := funext fun l => by
    obtain ⟨a, rfl⟩ := (ixOf S R.card_eq).surjective l
    simp only [Equiv.symm_apply_apply, R.co_sum]
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ (X.lam_ne a), mul_one]
  right_inv y := by
    conv_rhs => rw [← R.sum_co y]
    simp only [Equiv.symm_apply_apply]
    exact sum_congr rfl fun a _ => by rw [mul_right_comm, inv_mul_cancel₀ (X.lam_ne a), one_mul]

/-- The change of basis from standard coordinates. -/
def B : (Mat D F)ˣ := ⟨LinearMap.toMatrix' X.Be.toLinearMap, LinearMap.toMatrix' X.Be.symm.toLinearMap,
  by rw [← LinearMap.toMatrix'_comp]; simp, by rw [← LinearMap.toMatrix'_comp]; simp⟩

theorem B_apply (x : Vec D F) : (X.B : Mat D F) *ᵥ x = X.Be x := LinearMap.toMatrix'_mulVec _ _

theorem B_v (a : S.Ix) : (X.B : Mat D F) *ᵥ sv R a = lam R a • R.v a := by
  rw [B_apply]
  change ∑ b, (sv R a (ixOf S R.card_eq b) * lam R b) • R.v b = _
  simp [Pi.single_apply]

theorem inv_apply (y : Vec D F) (a : S.Ix) :
    (((X.B⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ y) (ixOf S R.card_eq a) = (lam R a)⁻¹ * R.co a y := by
  change (LinearMap.toMatrix' X.Be.symm.toLinearMap *ᵥ y) _ = _
  rw [LinearMap.toMatrix'_mulVec]; simp [Be]

theorem B_inv (x : Vec D F) : (X.B : Mat D F) *ᵥ (((X.B⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ x) = x := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

theorem inv_B (x : Vec D F) : ((X.B⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ ((X.B : Mat D F) *ᵥ x) = x := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- The bracket in standard coordinates. -/
def cs : Bracket D F := fun i j =>
  ((X.B⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ br c ((X.B : Mat D F) *ᵥ Pi.single i 1)
    ((X.B : Mat D F) *ᵥ Pi.single j 1)

theorem B_br (x y : Vec D F) : (X.B : Mat D F) *ᵥ br X.cs x y =
    br c ((X.B : Mat D F) *ᵥ x) ((X.B : Mat D F) *ᵥ y) := by
  let L := toLin' (X.B : Mat D F)
  have : (brL X.cs).compr₂ L = (brL c).compl₁₂ L L := bilin_ext fun i j => by
    change (X.B : Mat D F) *ᵥ br X.cs (Pi.single i 1) (Pi.single j 1) = _
    rw [show br X.cs (Pi.single i 1) (Pi.single j 1) = X.cs i j from funext (br_single _ i j)]
    exact X.B_inv _
  exact LinearMap.congr_fun₂ this x y

theorem B_inj : Function.Injective (X.B : Mat D F).mulVec := Function.LeftInverse.injective X.inv_B

theorem br_cs {x y w : Vec D F} (h : br c ((X.B : Mat D F) *ᵥ x) ((X.B : Mat D F) *ᵥ y) =
    (X.B : Mat D F) *ᵥ w) : br X.cs x y = w := X.B_inj ((X.B_br x y).trans h)

theorem ad_cs (x : Vec D F) : ad c ((X.B : Mat D F) *ᵥ x) = cju X.B (ad X.cs x) :=
  ((cju_eq_iff _).2 (Cv.mat_ext' fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec, ad_mulVec, B_br])).symm

theorem kil_cs (x y : Vec D F) :
    killing c ((X.B : Mat D F) *ᵥ x) ((X.B : Mat D F) *ᵥ y) = killing X.cs x y := by
  rw [killing, killing, ad_cs, ad_cs, ← cju_mul, cju, trace_mul_cycle, Units.inv_mul, one_mul]

theorem ss : IsSemisimple X.cs where
  alt x := X.br_cs (by rw [X.hc.alt, mulVec_zero])
  jacobi x y z := X.br_cs (by simp only [mulVec_add, X.B_br]; exact X.hc.jacobi _ _ _)
  nondeg := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    obtain ⟨y, hy, e⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hy (X.B_inj ?_)
    rw [mulVec_zero]
    refine eq_zero_of_killing X.hc fun w => ?_
    rw [← X.B_inv w, kil_cs, killing_comm, killing_eq, e, dotProduct_zero]

/-- The standard frame. -/
def Rs : RFr S X.cs where
  toDBas := Cv.stdB F (ixOf S R.card_eq)
  comm i j := X.br_cs (x := sv R (.inl i)) (y := sv R (.inl j)) (by simp [X.B_v, lam, R.comm])
  act j i := X.br_cs (x := sv R (.inl j)) (y := sv R (.inr i)) (w := _ • sv R (.inr i)) (by
    rw [mulVec_smul, X.B_v, X.B_v, show lam R (.inl j) = 1 from rfl, one_smul, br_smul_right, R.act,
      smul_comm])
  opp i := X.br_cs (x := sv R (.inr i)) (y := sv R (.inr (S.neg i)))
    (w := ∑ j, (S.cor i j : F) • sv R (.inl j)) (by
    rw [X.B_v, X.B_v, br_smul_left, br_smul_right, R.opp, smul_smul, lam, lam, (X.lm_mul i).2,
      one_smul, mulVec_sum]
    simp [mulVec_smul, X.B_v, lam])
  sum_ne i j l h h0 := by
    have := X.B_br (sv R (.inr i)) (sv R (.inr j))
    rw [show br X.cs (sv R (.inr i)) (sv R (.inr j)) = 0 from h0, mulVec_zero, X.B_v, X.B_v,
      br_smul_left, br_smul_right] at this
    exact smul_ne_zero (X.lam_ne _) (smul_ne_zero (X.lam_ne _) (R.sum_ne i j l h)) this.symm

theorem B_cart (t : Fin S.r → F) : (X.B : Mat D F) *ᵥ X.Rs.cart t = R.cart t := by
  simp only [RFr.cart, mulVec_sum, mulVec_smul]
  exact sum_congr rfl fun j _ => by
    rw [show X.Rs.h j = sv R (.inl j) from rfl, X.B_v]; simp [lam]

theorem tm_eq (x : Vec D F) : tm R.card_eq F x = X.τ ((X.B : Mat D F) *ᵥ x) := by
  have : tm R.card_eq F = X.τ ∘ₗ toLin' (X.B : Mat D F) := (Pi.basisFun F _).ext fun l => by
    obtain ⟨a, rfl⟩ := (ixOf S R.card_eq).surjective l
    rw [Pi.basisFun_apply, tm_single, LinearMap.comp_apply, toLin'_apply, X.B_v, X.τ_lam]
  exact LinearMap.congr_fun this x

include X in
/-- The trace form is nondegenerate. -/
theorem tg_unit : IsUnit (tg S).det := by
  let I : Submodule F (Vec D F) :=
    { carrier := {x | ∀ y, (X.τ x * X.τ y).trace = 0}
      add_mem' := fun hx hy y => by rw [map_add, add_mul, trace_add, hx, hy, add_zero]
      zero_mem' := fun y => by simp
      smul_mem' := fun t x hx y => by rw [map_smul, smul_mul_assoc, trace_smul, hx, smul_zero] }
  have hI : I = ⊥ := ideal_eq_bot (R := R) X.hc (fun w x hx y => by
      change (X.τ (br c w x) * X.τ y).trace = 0
      have := hx (br c w y)
      rw [X.hom, mul_sub, trace_sub] at this
      rw [X.hom, sub_mul, trace_sub, mul_assoc, trace_mul_comm (X.τ w), mul_assoc, mul_assoc, ← neg_sub, this,
        neg_zero]) fun μ hμ' => by
    have h1 : (X.τ (hμ R μ) * X.τ (hμ R μ)).trace = 0 := hμ' _
    rw [X.τ_hμ, diagonal_mul_diagonal, trace_diagonal] at h1
    have h2 : ∑ a, (wt S a ⬝ᵥ μ) * (wt S a ⬝ᵥ μ) = 0 := by exact_mod_cast h1
    refine funext fun j => ?_
    obtain ⟨a, ha⟩ := X.exists_tp j
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 h2 _ (mem_univ (bix (sz S) ⟨j, a⟩))
    simpa [wt_bix, bw, ha, wwt] using this
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨y, hy, e⟩ := exists_mulVec_eq_zero_iff.2 h0
  let x : Vec D F := ∑ b, (y b : F) • (lam R b • R.v b)
  have hx : x ∈ I := fun w => by
    change (X.τ x * X.τ w).trace = 0
    rw [← R.sum_co w, map_sum X.τ (fun a => R.co a w • R.v a), mul_sum, trace_sum]
    refine sum_eq_zero fun a _ => ?_
    have h1 : ∑ b, (tg S a b : F) * y b = 0 := by
      have := congrArg (Rat.cast : ℚ → F) (congrFun e a)
      simpa [mulVec, dotProduct] using this
    have h2 : (X.τ x * X.τ (lam R a • R.v a)).trace = 0 := by
      rw [← h1, map_sum, sum_mul, trace_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [map_smul, X.τ_lam, X.τ_lam, smul_mul_assoc, trace_smul, trace_mul_comm, ← mq_mul, mq_tr,
        smul_eq_mul, mul_comm]; rfl
    rw [map_smul, mul_smul_comm, trace_smul] at h2 ⊢
    rw [(smul_eq_zero.1 h2).resolve_left (X.lam_ne a), smul_zero]
  rw [hI, Submodule.mem_bot] at hx
  refine hy (funext fun b => ?_)
  have := congrArg (R.co b) hx
  simp only [x, map_sum, map_smul, R.co_v, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, if_true, map_zero, mul_assoc] at this
  exact_mod_cast (mul_eq_zero.1 this).resolve_right (X.lam_ne b)

/-- The canonical representation in standard coordinates. -/
def Q : Cv.Rep (dat S R.card_eq) F where
  c := X.cs
  hc := X.ss
  R := X.Rs
  std := rfl
  τ := tm R.card_eq F
  inj := tm_inj _ X.tg_unit
  hom x y := by rw [X.tm_eq, X.tm_eq, X.tm_eq, X.B_br, X.hom]
  diag j := by rw [X.tm_eq, X.B_cart]; exact X.diag j

theorem Q_τ (x : Vec D F) : X.Q.τ x = X.τ ((X.B : Mat D F) *ᵥ x) := X.tm_eq x

end Can

end

end WeightModel.HW
