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

public import ThinPart.Shared.Gen.Cell

@[expose] public section

set_option linter.all false

/-!
# Highest coefficients of products of an upper and a lower exponential in rank one and two
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Gen

open Module Finset Matrix Function ThinPart LieArith LieArith.Cv LieArith.Cv.Rep
open Shared.Tor (cst ev_cst pr pr_self)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

/-! ### Combinatorics of simple roots -/

theorem pr_ss (i j : Fin X.S.r) : pr X.S (X.S.s i) (X.S.s j) = X.S.C i j := by
  rw [pr_s, X.S.cor_s]

include P in
theorem C_nonpos (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) : X.S.C i j ≤ 0 := by
  have hr := isRf (P := P) (X.S.s j)
  have h1 : 0 < X.S.A (P.wπ (X.S.s j) (X.S.s i)) i := by rw [hr, rf_s]; simp [h, X.S.A_s]
  have := hS.nonneg (hS.pos_of h1) j
  rw [hr, rf_s, pr_ss] at this
  simpa [X.S.A_s, h.symm] using this

theorem not_root_sub (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) (l : Fin X.S.m) :
    X.S.A l ≠ X.S.A (X.S.s i) + X.S.A (X.S.neg (X.S.s j)) := fun e => by
  have h1 := congrFun e i
  have h2 := congrFun e j
  simp [X.S.A_s, X.S.A_neg, h, h.symm] at h1 h2
  rcases hS l with h' | h'
  · have := h' j; omega
  · have := h' i; omega

include P in
theorem not_root_add (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) (h0 : X.S.C j i = 0)
    (l : Fin X.S.m) : X.S.A l ≠ X.S.A (X.S.s i) + X.S.A (X.S.s j) := fun e => by
  refine not_root_sub hS h.symm (P.wπ (X.S.s i) l) ?_
  have : pr X.S l (X.S.s i) = 2 := by
    rw [pr, X.S.ev_add _ e, X.S.ev_cor, ← pr, pr_ss, h0, add_zero]
  rw [isRf (P := P), rf, show X.S.A l ⬝ᵥ X.S.cor (X.S.s i) = 2 from this, e, X.S.A_neg, two_smul]
  abel

/-! ### The action on vectors -/

variable (P) in
/-- The action of the Lie algebra on the representation. -/
def ap : Vec X.D F →ₗ[F] Vec X.n F →ₗ[F] Vec X.n F := mulVecBilin F F ∘ₗ P.τ

theorem ap_apply (x : Vec X.D F) (v : Vec X.n F) : ap P x v = P.τ x *ᵥ v := rfl

theorem sw (x y : Vec X.D F) (v : Vec X.n F) :
    ap P x (ap P y v) = ap P y (ap P x v) + ap P (br P.c x y) v := by
  simp only [ap_apply, P.hom, mulVec_mulVec, sub_mulVec]; abel

theorem ap_br (x y : Vec X.D F) (v : Vec X.n F) :
    ap P (br P.c x y) v = ap P x (ap P y v) - ap P y (ap P x v) := by rw [sw x y]; abel

theorem jac (x y z : Vec X.D F) :
    br P.c (br P.c x y) z = br P.c x (br P.c y z) - br P.c y (br P.c x z) := by
  rw [P.hc.jacobi x y z]; abel

/-! ### Triples -/

/-- The simple coroot. -/
abbrev hs (X : Dat) (j : Fin X.S.r) : Fin X.S.r → ℤ := Pi.single j 1

theorem br_H_s (j l : Fin X.S.r) : br P.c (P.H (hs X j)) (P.R.e (X.S.s l)) =
    (X.S.C l j : F) • P.R.e (X.S.s l) := by
  rw [H, P.R.br_cart_e, ev_cst, X.S.ev_s]; simp

theorem br_H_ns (j l : Fin X.S.r) : br P.c (P.H (hs X j)) (P.R.e (X.S.neg (X.S.s l))) =
    (-(X.S.C l j : F)) • P.R.e (X.S.neg (X.S.s l)) := by
  rw [H, P.R.br_cart_e, ev_cst, X.S.ev_neg, X.S.ev_s]; simp

variable (P) in
/-- An `sl₂` triple with Cartan element `H μ`. -/
structure T3 (μ : Fin X.S.r → ℤ) (e f : Vec X.D F) : Prop where
  ef : br P.c e f = P.H μ
  he : br P.c (P.H μ) e = (2 : F) • e
  hf : br P.c (P.H μ) f = (-2 : F) • f

theorem exists_T3 (j : Fin X.S.r) {e : Vec X.D F} (h : OnL P (X.S.s j) e) :
    ∃ f, OnL P (X.S.neg (X.S.s j)) f ∧ T3 P (hs X j) e f := by
  obtain ⟨s, hs0, rfl⟩ := h
  refine ⟨_, (onL_e _).smul (inv_ne_zero hs0), ?_, ?_, ?_⟩
  · rw [br_smul_left, br_smul_right, smul_smul, mul_inv_cancel₀ hs0, one_smul, P.R.br_opp,
      ← H_co, X.S.co_s]
  · rw [br_smul_right, br_H_s, C_self, smul_comm]; simp
  · rw [br_smul_right, br_H_ns, C_self, smul_comm]; simp

/-- A highest vector of a triple has nonnegative weight. -/
theorem T3.kill {μ} {e f : Vec X.D F} (t : T3 P μ e f) {v : Vec X.n F}
    {n : ℤ} (hn : n < 0) (hv : ap P (P.H μ) v = (n : F) • v) (he : ap P e v = 0) : v = 0 := by
  by_contra h0
  have T : IsSl2Triple (P.τ (P.H μ)) (P.τ e) (P.τ f) :=
    { h_ne_zero := fun h => by
        rw [ap_apply, h, zero_mulVec] at hv
        exact (smul_ne_zero (Int.cast_ne_zero.2 hn.ne) h0) hv.symm
      lie_e_f := by rw [Ring.lie_def, ← P.hom, t.ef]
      lie_h_e_nsmul := by rw [Ring.lie_def, ← P.hom, t.he, map_smul, two_smul, two_smul]
      lie_h_f_nsmul := by
        rw [Ring.lie_def, ← P.hom, t.hf, map_smul, neg_smul, two_smul, two_smul] }
  have Q : T.HasPrimitiveVectorWith v (n : F) := ⟨h0, hv, he⟩
  obtain ⟨m, hm⟩ := Q.exists_nat
  have : n = m := by exact_mod_cast hm
  omega

/-- The lowering operator kills a highest vector of weight zero. -/
theorem T3.f0 {μ} {e f : Vec X.D F} (t : T3 P μ e f) {v : Vec X.n F}
    (hv : ap P (P.H μ) v = 0) (he : ap P e v = 0) : ap P f v = 0 :=
  t.kill (n := -2) (by norm_num) (by rw [sw, t.hf, hv]; simp) (by rw [sw, t.ef, hv, he]; simp)

/-- On a highest vector of weight one, the triple spans a plane. -/
theorem T3.f1 {μ} {e f : Vec X.D F} (t : T3 P μ e f) {v : Vec X.n F}
    (hv : ap P (P.H μ) v = v) (he : ap P e v = 0) :
    ap P e (ap P f v) = v ∧ ap P f (ap P f v) = 0 := by
  have h1 : ap P e (ap P f v) = v := by rw [sw, t.ef, hv, he]; simp
  have h2 : ap P (P.H μ) (ap P f v) = -ap P f v := by
    rw [sw, t.hf, hv]; simp; module
  refine ⟨h1, t.kill (n := -3) (by norm_num) ?_ ?_⟩
  · rw [sw, t.hf, h2]; simp; module
  · rw [sw, t.ef, h2, h1]; simp

/-! ### Exponentials -/

theorem exp_ap {x : Vec X.D F} (hx : P.Nil x) {v : Vec X.n F}
    (h : ap P x (ap P x (ap P x v)) = 0) :
    ((P.E x).1 : Mat X.n F) *ᵥ v = v + ap P x v + (1 / 2 : F) • ap P x (ap P x v) := by
  rw [coe_E_fst hx, nilExp_eq hx, IsNilpotent.exp_eq_sum (k := X.n + 3)
    (pow_eq_zero_of_le (by omega) (pow_card_eq_zero hx)), sum_mulVec, sum_range_succ',
    sum_range_succ', sum_range_succ', sum_eq_zero fun i _ => ?_]
  · simp only [ap_apply, zero_add, Nat.reduceAdd, pow_two, pow_one, pow_zero, ← mulVec_mulVec,
      one_mulVec, smul_mulVec,
      ← Rat.cast_smul_eq_qsmul F]
    norm_num; abel
  · simp only [ap_apply, mulVec_mulVec] at h
    rw [show i + 1 + 1 + 1 = i + 3 from rfl, pow_add, smul_mulVec, ← mulVec_mulVec,
      show (P.τ x) ^ 3 = P.τ x * (P.τ x * P.τ x) by rw [pow_succ', pow_two], h]; simp

theorem cf_eq (x y : Vec X.D F) (j : Fin X.S.r) : cf Q (P.E x * P.E y) j =
    Q.hl j ⬝ᵥ (((P.E x).1 : Mat X.n F) *ᵥ (((P.E y).1 : Mat X.n F) *ᵥ Q.hv j)) := by
  rw [cf, Coef.f, Prod.fst_mul, Units.val_mul, mulVec_mulVec]

theorem hl_f (hQ : Coef.Ok P Q M) (j : Fin X.S.r) {y : Vec X.D F} (hy : Neg y) (v : Vec X.n F) :
    Q.hl j ⬝ᵥ ap P y v = 0 := by
  rw [ap_apply, dotProduct_mulVec, τ_ind (P := P) (p := fun A => Q.hl j ᵥ* A = 0) hy (vecMul_zero _)
    (fun A B h h' => by rw [vecMul_add, h, h', add_zero])
    (fun r A h => by rw [vecMul_smul, h, smul_zero]) fun i hi => hQ.dn j i (dg_nμ0_pos.1 hi),
    zero_dotProduct]

theorem ap_hv (hQ : Coef.Ok P Q M) (j : Fin X.S.r) {x : Vec X.D F} (hx : Pos x) :
    ap P x (Q.hv j) = 0 :=
  τ_ind (P := P) (p := fun A => A *ᵥ Q.hv j = 0) hx (zero_mulVec _)
    (fun A B h h' => by rw [add_mulVec, h, h', add_zero])
    (fun r A h => by rw [smul_mulVec, h, smul_zero]) fun i hi => hQ.up j i (dg_μ0_pos.1 hi)

theorem H_hv (hQ : Coef.Ok P Q M) (j : Fin X.S.r) (μ : Fin X.S.r → ℤ) :
    ap P (P.H μ) (Q.hv j) = (μ j : F) • Q.hv j := (hQ.wv j).H μ

/-! ### Subalgebras generated by sets of simple roots -/

variable (P) in
/-- The Lie subalgebra generated by the simple root vectors in `C` and their opposites. -/
inductive Cl (C : Fin X.S.r → Prop) : Vec X.D F → Prop
  | zero : Cl C 0
  | up {j} : C j → Cl C (P.R.e (X.S.s j))
  | dn {j} : C j → Cl C (P.R.e (X.S.neg (X.S.s j)))
  | add {x y} : Cl C x → Cl C y → Cl C (x + y)
  | smul {x} (r : F) : Cl C x → Cl C (r • x)
  | brk {x y} : Cl C x → Cl C y → Cl C (br P.c x y)

theorem OnL.cl_up {C : Fin X.S.r → Prop} {j} (hj : C j) {x} (h : OnL P (X.S.s j) x) : Cl P C x := by
  obtain ⟨s, -, rfl⟩ := h; exact (Cl.up hj).smul s

theorem OnL.cl_dn {C : Fin X.S.r → Prop} {j} (hj : C j) {x} (h : OnL P (X.S.neg (X.S.s j)) x) :
    Cl P C x := by
  obtain ⟨s, -, rfl⟩ := h; exact (Cl.dn hj).smul s

theorem hgt_s_pos (j : Fin X.S.r) : 0 < hgt X.S (X.S.s j) := by simp

theorem t3_s (j : Fin X.S.r) : T3 P (hs X j) (P.R.e (X.S.s j)) (P.R.e (X.S.neg (X.S.s j))) where
  ef := by rw [P.R.br_opp, ← H_co, X.S.co_s]
  he := by rw [br_H_s, C_self]; simp
  hf := by rw [br_H_ns, C_self]; simp

/-- Subalgebras off `j` kill the highest vector of `j`. -/
theorem Cl.kill (hQ : Coef.Ok P Q M) {C : Fin X.S.r → Prop} {j : Fin X.S.r} (hj : ¬ C j)
    {x : Vec X.D F} (h : Cl P C x) : ap P x (Q.hv j) = 0 := by
  induction h with
  | zero => simp
  | up _ => exact ap_hv hQ j (pos_e (hgt_s_pos _))
  | @dn l hl =>
    exact (t3_s l).f0 (by rw [H_hv hQ]; simp [show j ≠ l from fun e => hj (e ▸ hl)])
      (ap_hv hQ j (pos_e (hgt_s_pos _)))
  | add _ _ h h' => simp [h, h']
  | smul r _ h => simp [h]
  | brk _ _ h h' => rw [ap_br, h, h']; simp

theorem br_s_ns (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) :
    br P.c (P.R.e (X.S.s i)) (P.R.e (X.S.neg (X.S.s j))) = 0 :=
  P.R.br_e_e_eq_zero P.hc (fun e => h (X.S.s_inj (by
    simpa [X.S.neg_neg] using (congrArg X.S.neg e).symm))) (not_root_sub hS h)

theorem br_ns_s (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) :
    br P.c (P.R.e (X.S.neg (X.S.s i))) (P.R.e (X.S.s j)) = 0 := by
  rw [br_swap P.hc, br_s_ns hS h.symm, neg_zero]

theorem br_s_s (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) (h0 : X.S.C j i = 0) :
    br P.c (P.R.e (X.S.s i)) (P.R.e (X.S.s j)) = 0 :=
  P.R.br_e_e_eq_zero P.hc (fun e => by
    have := congrArg (hgt X.S) e; simp at this) (not_root_add (P := P) hS h h0)

theorem br_ns_ns (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) (h0 : X.S.C j i = 0) :
    br P.c (P.R.e (X.S.neg (X.S.s i))) (P.R.e (X.S.neg (X.S.s j))) = 0 :=
  P.R.br_e_e_eq_zero P.hc (fun e => by
    have := congrArg (hgt X.S) e; simp [X.S.neg_neg] at this) fun l e =>
    not_root_add (P := P) hS h h0 (X.S.neg l) (by rw [X.S.A_neg, e, X.S.A_neg, X.S.A_neg]; abel)

/-- The centralizer of a vector. -/
theorem Cl.comm_left {C : Fin X.S.r → Prop} {x z : Vec X.D F} (h : Cl P C x)
    (hu : ∀ j, C j → br P.c (P.R.e (X.S.s j)) z = 0)
    (hd : ∀ j, C j → br P.c (P.R.e (X.S.neg (X.S.s j))) z = 0) : br P.c x z = 0 := by
  induction h with
  | zero => simp
  | up h => exact hu _ h
  | dn h => exact hd _ h
  | add _ _ h h' => rw [br_add_left, h, h', add_zero]
  | smul r _ h => rw [br_smul_left, h, smul_zero]
  | brk _ _ h h' => rw [jac, h, h']; simp

theorem Cl.comm_right {C : Fin X.S.r → Prop} {x z : Vec X.D F} (h : Cl P C x)
    (hu : ∀ j, C j → br P.c z (P.R.e (X.S.s j)) = 0)
    (hd : ∀ j, C j → br P.c z (P.R.e (X.S.neg (X.S.s j))) = 0) : br P.c z x = 0 := by
  rw [br_swap P.hc, h.comm_left (fun j hj => by rw [br_swap P.hc, hu j hj, neg_zero])
    (fun j hj => by rw [br_swap P.hc, hd j hj, neg_zero]), neg_zero]

/-- Orthogonal sets of simple roots. -/
def Orth (X : Dat) (C C' : Fin X.S.r → Prop) : Prop := ∀ i j, C i → C' j → i ≠ j ∧ X.S.C i j = 0 ∧
  X.S.C j i = 0

theorem Cl.comm (hS : Sgn X.S) {C C' : Fin X.S.r → Prop} (ho : Orth X C C') {x y : Vec X.D F}
    (hx : Cl P C x) (hy : Cl P C' y) : br P.c x y = 0 :=
  hx.comm_left (fun i hi => hy.comm_right (fun j hj => br_s_s hS (ho i j hi hj).1 (ho i j hi hj).2.2)
    fun j hj => br_s_ns hS (ho i j hi hj).1)
    fun i hi => hy.comm_right (fun j hj => br_ns_s hS (ho i j hi hj).1)
      fun j hj => br_ns_ns hS (ho i j hi hj).1 (ho i j hi hj).2.2

/-! ### Commuting summands -/

theorem commute_τ {x y : Vec X.D F} (h : br P.c x y = 0) : Commute (P.τ x) (P.τ y) := by
  have := P.hom x y
  rw [h, map_zero] at this
  exact sub_eq_zero.1 this.symm

theorem E_add {x y : Vec X.D F} (h : br P.c x y = 0) (hx : P.Nil x) (hy : P.Nil y) :
    P.E (x + y) = P.E x * P.E y := by
  have hc := commute_τ h
  have hxy : P.Nil (x + y) := by rw [Nil, map_add]; exact hc.isNilpotent_add hx hy
  exact eq_of_fst (E_mem_Nrm hxy) (mul_mem (E_mem_Nrm hx) (E_mem_Nrm hy)) (by
    rw [Prod.fst_mul, E, E, E, map_add]; exact ex_add hc hx hy)

theorem exp_fix {x : Vec X.D F} (hx : P.Nil x) {v : Vec X.n F} (h : ap P x v = 0) :
    ((P.E x).1 : Mat X.n F) *ᵥ v = v := by rw [coe_E_fst hx]; exact nilExp_mv h

/-- Adding commuting summands that kill the highest vector does not change the coefficient. -/
theorem cf_add {j : Fin X.S.r} {x y x' y' : Vec X.D F} (hx : Pos x) (hy : Neg y) (hx' : Pos x')
    (hy' : Neg y') (c1 : br P.c x x' = 0) (c2 : br P.c y y' = 0) (c3 : br P.c x' y = 0)
    (k1 : ap P x' (Q.hv j) = 0) (k2 : ap P y' (Q.hv j) = 0) :
    cf Q (P.E (x + x') * P.E (y + y')) j = cf Q (P.E x * P.E y) j := by
  have n1 := P.nil_of_upV hx
  have n2 := P.nil_of_upV hy
  have n3 := P.nil_of_upV hx'
  have n4 := P.nil_of_upV hy'
  rw [cf_eq, cf_eq, E_add c1 n1 n3, E_add c2 n2 n4]
  simp only [Prod.fst_mul, Units.val_mul, ← mulVec_mulVec, exp_fix n4 k2]
  rw [exp_fix n3]
  rw [ap_apply, coe_E_fst n2, mulVec_mulVec, ← (commute_nilExp (commute_τ c3).symm).eq,
    ← mulVec_mulVec, ← ap_apply, k1, mulVec_zero]

theorem cf_of_kill (hQ : Coef.Ok P Q M) {j : Fin X.S.r} {x y : Vec X.D F} (hx : Pos x)
    (hy : Neg y) (k : ap P y (Q.hv j) = 0) : cf Q (P.E x * P.E y) j = 1 := by
  rw [cf_eq, exp_fix (P.nil_of_upV hy) k, exp_fix (P.nil_of_upV hx) (ap_hv hQ j hx), hQ.one]

/-! ### Rank one -/

theorem cf_one (hQ : Coef.Ok P Q M) {j : Fin X.S.r} {e f : Vec X.D F} (t : T3 P (hs X j) e f)
    (he : Pos e) (hf : Neg f) (a : F) : cf Q (P.E (a • e) * P.E f) j = 1 + a := by
  have k := ap_hv hQ j he
  obtain ⟨h1, h2⟩ := t.f1 (by rw [H_hv hQ]; simp) k
  rw [cf_eq, exp_ap (P.nil_of_upV hf) (by simp [h2]), exp_ap ((P.nil_of_upV he).smul a)
    (by simp [h1, h2, k])]
  simp [h1, h2, k, hl_f hQ j hf, hQ.one]

/-! ### Rank two -/

theorem br_H_e2 {j l : Fin X.S.r} {e : Vec X.D F} (h : OnL P (X.S.s l) e) :
    br P.c (P.H (hs X j)) e = (X.S.C l j : F) • e := by
  obtain ⟨s, -, rfl⟩ := h; rw [br_smul_right, br_H_s, smul_comm]

theorem br_H_f2 {j l : Fin X.S.r} {e : Vec X.D F} (h : OnL P (X.S.neg (X.S.s l)) e) :
    br P.c (P.H (hs X j)) e = (-(X.S.C l j : F)) • e := by
  obtain ⟨s, -, rfl⟩ := h; rw [br_smul_right, br_H_ns, smul_comm]

theorem br_cross (hS : Sgn X.S) {i j : Fin X.S.r} (h : i ≠ j) {e f : Vec X.D F}
    (he : OnL P (X.S.s i) e) (hf : OnL P (X.S.neg (X.S.s j)) f) : br P.c e f = 0 := by
  obtain ⟨s, -, rfl⟩ := he; obtain ⟨r, -, rfl⟩ := hf
  rw [br_smul_left, br_smul_right, br_s_ns hS h]; simp

theorem br_H_add (μ ν : Fin X.S.r → ℤ) (x : Vec X.D F) :
    br P.c (P.H (μ + ν)) x = br P.c (P.H μ) x + br P.c (P.H ν) x := by rw [H_add, br_add_left]

/-- The coefficient in a component of type `A₂`. -/
theorem cf_two (hQ : Coef.Ok P Q M) (hS : Sgn X.S) {j l : Fin X.S.r} (hjl : j ≠ l)
    (c1 : X.S.C l j = -1) (c2 : X.S.C j l = -1) {e1 f1 e2 f2 : Vec X.D F}
    (o1 : OnL P (X.S.s j) e1) (p1 : OnL P (X.S.neg (X.S.s j)) f1)
    (o2 : OnL P (X.S.s l) e2) (p2 : OnL P (X.S.neg (X.S.s l)) f2)
    (t1 : T3 P (hs X j) e1 f1) (t2 : T3 P (hs X l) e2 f2) (a b c d : F) :
    cf Q (P.E (a • e1 + b • e2 + c • br P.c e1 e2) * P.E (d • br P.c f2 f1)) j =
      1 + d * (c + a * b / 2) := by
  have u1 := o1.pos (hgt_s_pos j)
  have u2 := o2.pos (hgt_s_pos l)
  have w1 := p1.neg (hgt_s_pos j)
  have w2 := p2.neg (hgt_s_pos l)
  have u3 : Pos (br P.c e1 e2) := (P.upV_br u1 u2).mono (by norm_num)
  have w3 : Neg (br P.c f2 f1) := (P.upV_br w2 w1).mono (by norm_num)
  have x12 := br_cross hS hjl o1 p2
  have x21 := br_cross hS hjl.symm o2 p1
  -- the third triple
  have r1 : br P.c e1 (br P.c f2 f1) = -f2 := by
    rw [P.hc.jacobi, x12, t1.ef, br_swap P.hc f2, br_H_f2 p2, c1]; simp
  have r2 : br P.c e2 (br P.c f2 f1) = f1 := by
    rw [P.hc.jacobi, x21, t2.ef, br_H_f2 p1, c2]; simp
  have t3 : T3 P (hs X j + hs X l) (br P.c e1 e2) (br P.c f2 f1) :=
    { ef := by rw [jac, r1, r2, br_neg_right, t1.ef, t2.ef, H_add]; abel
      he := by
        rw [P.hc.jacobi, br_H_add, br_H_add, t1.he, t2.he, br_H_e2 o1, br_H_e2 o2, c1, c2,
          ← add_smul, ← add_smul, br_smul_left, br_smul_right, ← add_smul]
        norm_num
      hf := by
        rw [P.hc.jacobi, br_H_add, br_H_add, t1.hf, t2.hf, br_H_f2 p1, br_H_f2 p2, c1, c2,
          ← add_smul, ← add_smul, br_smul_left, br_smul_right, ← add_smul]
        norm_num }
  set v0 := Q.hv j with hv0
  have k1 : ap P e1 v0 = 0 := ap_hv hQ j u1
  have k2 : ap P e2 v0 = 0 := ap_hv hQ j u2
  have k3 : ap P (br P.c e1 e2) v0 = 0 := ap_hv hQ j u3
  have H1 : ap P (P.H (hs X j)) v0 = v0 := by rw [hv0, H_hv hQ]; simp
  have H2 : ap P (P.H (hs X l)) v0 = 0 := by rw [hv0, H_hv hQ]; simp [hjl]
  have H3 : ap P (P.H (hs X j + hs X l)) v0 = v0 := by rw [H_add]; simp [H1, H2]
  obtain ⟨a1, a2⟩ := t1.f1 H1 k1
  have a3 : ap P f2 v0 = 0 := t2.f0 H2 k2
  have a4 : ap P (br P.c f2 f1) v0 = ap P f2 (ap P f1 v0) := by rw [ap_br, a3]; simp
  obtain ⟨a5, a6⟩ := t3.f1 H3 k3
  rw [a4] at a5 a6
  set v1 := ap P f1 v0
  set v2 := ap P f2 v1
  have b1 : ap P e2 v1 = 0 := by rw [sw, x21, k2]; simp
  have b2 : ap P (P.H (hs X l)) v1 = v1 := by rw [sw, br_H_f2 p1, c2, H2]; simp [v1]
  obtain ⟨b3, -⟩ := t2.f1 b2 b1
  have b4 : ap P e1 v2 = 0 := by rw [sw, x12, a1, a3]; simp
  have b5 : ap P (br P.c e1 e2) v1 = 0 := by rw [ap_br, b1, a1, k2]; simp
  have b3 : ap P e2 v2 = v1 := b3
  have z1 : Q.hl j ⬝ᵥ v1 = 0 := hl_f hQ j w1 _
  have z2 : Q.hl j ⬝ᵥ v2 = 0 := hl_f hQ j w2 _
  have z0 : Q.hl j ⬝ᵥ v0 = 1 := hQ.one j
  have ux : Pos (a • e1 + b • e2 + c • br P.c e1 e2) := ((u1.smul a).add (u2.smul b)).add (u3.smul c)
  have X0 : ap P (a • e1 + b • e2 + c • br P.c e1 e2) v0 = 0 := ap_hv hQ j ux
  have X1 : ap P (a • e1 + b • e2 + c • br P.c e1 e2) v1 = a • v0 := by simp [a1, b1, b5]
  have X2 : ap P (a • e1 + b • e2 + c • br P.c e1 e2) v2 = b • v1 + c • v0 := by simp [a5, b3, b4]
  generalize a • e1 + b • e2 + c • br P.c e1 e2 = x at ux X0 X1 X2 ⊢
  rw [cf_eq, ← hv0, exp_ap ((P.nil_of_upV w3).smul d) (by simp [a4, a6])]
  simp only [map_smul, LinearMap.smul_apply, a4, a6, smul_zero, add_zero]
  rw [exp_ap (P.nil_of_upV ux) (by simp [X0, X1, X2])]
  simp [X0, X1, X2, z0, z1, z2]
  ring

end

end Shared.Gen
