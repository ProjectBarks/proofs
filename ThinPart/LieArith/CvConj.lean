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

import all Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
import all Mathlib.Analysis.Normed.Algebra.Exponential
import all Mathlib.FieldTheory.RatFunc.Luroth
import all Mathlib.Lean.Meta.Tactic.Rewrite
import all Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import all Mathlib.NumberTheory.FLT.Three
import all Mathlib.Order.Types.Defs
import all Mathlib.SetTheory.Ordinal.Basic
import all TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
import all TauCeti.LinearAlgebra.Matrix.Exponential.Truncated
public import ThinPart.LieArith.CvCell
public import TauCeti.RingTheory.MvPolynomial.MatrixExponential
public import TauCeti.RingTheory.MvPolynomial.Dominant

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Conjugacy of Cartan subalgebras and a uniform exponent for automorphisms -/

/-- The combinatorial data of the adjoint representation. -/
abbrev Dat.adj (X : Dat) : Dat := ⟨X.S, X.D, X.ix, X.D, fun i => fw X.S (X.rw' i)⟩

/-- The pair attached to an automorphism in the adjoint representation. -/
def dd {X : Dat} {F : Type} [Field F] : (Mat X.D F)ˣ →* Pr X.adj F :=
  (MonoidHom.id _).prod (MonoidHom.id _)

section Gen
variable {F : Type} [Field F] {D : ℕ} {c : Bracket D F}

theorem mv_mul (u v : (Mat D F)ˣ) (x : Vec D F) :
    ((u * v : (Mat D F)ˣ) : Mat D F) *ᵥ x = (u : Mat D F) *ᵥ ((v : Mat D F) *ᵥ x) := by
  rw [Units.val_mul, mulVec_mulVec]
theorem mv_inv_mv (u : (Mat D F)ˣ) (x : Vec D F) :
    ((u⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ ((u : Mat D F) *ᵥ x) = x := by
  rw [← mv_mul, inv_mul_cancel, Units.val_one, one_mulVec]
theorem mv_mv_inv (u : (Mat D F)ˣ) (x : Vec D F) :
    (u : Mat D F) *ᵥ (((u⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ x) = x := by
  rw [← mv_mul, mul_inv_cancel, Units.val_one, one_mulVec]

theorem hgram_cju (k : ℕ) (u : (Mat D F)ˣ) (A : Mat D F) : hgram k (cju u A) = hgram k A := by
  unfold hgram; congr 1; funext i
  rw [← cjuHom_apply, ← map_pow, cjuHom_apply, cju, trace_mul_cycle]; simp

/-- The regularity polynomial. -/
def regP (c : Bracket D F) (k : ℕ) : MvPolynomial (Fin D) F :=
  hgram k (ad (c.map MvPolynomial.C) MvPolynomial.X)

theorem eval_regP (k : ℕ) (x : Vec D F) : MvPolynomial.eval x (regP c k) = hgram k (ad c x) := by
  rw [regP, map_hgram]; congr 1; ext l j; simp [ad, Bracket.map]

/-- Substitution of a linear map into a polynomial. -/
def subP (A : Mat D F) (q : MvPolynomial (Fin D) F) : MvPolynomial (Fin D) F :=
  MvPolynomial.bind₁ (A.map MvPolynomial.C *ᵥ MvPolynomial.X) q

theorem eval_subP (A : Mat D F) (q : MvPolynomial (Fin D) F) (x : Vec D F) :
    MvPolynomial.eval x (subP A q) = MvPolynomial.eval (A *ᵥ x) q := by
  have : ∀ q : MvPolynomial (Fin D) F, MvPolynomial.eval x
      (MvPolynomial.bind₁ (A.map MvPolynomial.C *ᵥ MvPolynomial.X) q) =
      MvPolynomial.eval (A *ᵥ x) q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mulVec, dotProduct]
  exact this q

theorem exists_eval_ne [Infinite F] {σ : Type} {q : MvPolynomial σ F} (hq : q ≠ 0) :
    ∃ x, MvPolynomial.eval x q ≠ 0 := by
  by_contra! h; exact hq (MvPolynomial.funext fun x => by simpa using h x)

variable [CharZero F]

theorem expSeries_eq {A : Mat D F} (hA : IsNilpotent A) (t : F) :
    Matrix.expSeries A (D + 2) t = nilExp (t • A) := by
  have e : A.map (algebraMap F F) = A := rfl
  rw [Matrix.expSeries, e, nilExp, sum_range_succ _ (D + 1),
    pow_eq_zero_of_le (Nat.le_succ D) (pow_card_eq_zero hA), smul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [_root_.smul_pow, smul_smul, mul_comm]; simp

/-- An eigenvector of an adjoint operator for a nonzero eigenvalue is ad-nilpotent. -/
theorem nilp_ad_of_eig (hc : IsSemisimple c) {x y : Vec D F} {r : F} (hr : r ≠ 0)
    (h : br c y x = r • x) : IsNilpotent (ad c x) := by
  let B : SBr D F := ⟨c, hc⟩
  have := TauCeti.isNilpotent_apply_of_lie_eq_smul (ρ := LieOf.rep (B := B) (adL c) (ad_br hc))
    (x := (LieOf.vec B).symm x) (y := (LieOf.vec B).symm y) hr h
  exact LieOf.isNilpotent_toLin_iff.1 this

theorem nilp_ad_e {S : RSys} (hc : IsSemisimple c) (R : RFr S c) (i : Fin S.m) :
    IsNilpotent (ad c (R.e i)) :=
  nilp_ad_of_eig hc (r := 2) two_ne_zero (by
    rw [R.br_cart_e (cst F (S.cor i)), ev_cst]
    rw [show S.ev (S.cor i) i = 2 from S.two i]; simp)

theorem ex_mem_aut (hc : IsSemisimple c) {x : Vec D F} (hx : IsNilpotent (ad c x)) :
    ex (ad c x) ∈ autGroup c := by
  change PreservesBracket c _; rw [coe_ex hx, nilExp_eq hx]; exact preserves_exp hc hx

theorem ex_nsmul {A : Mat D F} (h : IsNilpotent A) (k : ℕ) : ex ((k : F) • A) = ex A ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_smul, ex_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, ex_smul_add h, ih, one_smul, pow_succ]

variable [IsAlgClosed F]

/-- The conjugates of the Cartan subalgebra of a frame under products of its root
exponentials contain a nonempty open set. -/
theorem exists_open_conj {S : RSys} (hc : IsSemisimple c) (R : RFr S c)
    (K : Subgroup (Mat D F)ˣ) (hK : ∀ i (t : F), ex (t • ad c (R.e i)) ∈ K) :
    ∃ q : MvPolynomial (Fin D) F, q ≠ 0 ∧ ∀ x, MvPolynomial.eval x q ≠ 0 →
      ∃ u ∈ K, ∃ t, (u : Mat D F) *ᵥ R.cart t = x := by
  let l := List.finRange S.m
  let A : Fin S.m → Mat D F := fun i => ad c (R.e i)
  let s0 : Fin S.r → F := cst F S.gen
  have hJ : (TauCeti.jacobiMatrixAt (List.expProdPoly l A (fun _ => D + 2) R.h)
      (Sum.elim 0 s0)).mulVec.Surjective := fun y => by
    refine ⟨Sum.elim (fun i => -(R.co (.inr i) y / S.ev s0 i)) fun j => R.co (.inl j) y, ?_⟩
    rw [List.jacobiMatrixAt_expProdPoly_mulVec _ _ (fun _ => by omega)]
    change _ *ᵥ R.cart s0 + R.cart _ = _
    have : ∀ i, ((-(R.co (.inr i) y / S.ev s0 i)) • A i) *ᵥ R.cart s0 = R.co (.inr i) y • R.e i :=
      fun i => by
        rw [smul_mulVec, ad_mulVec, br_swap hc, R.br_cart_e, smul_neg, ← neg_smul, neg_neg,
          smul_smul, div_mul_cancel₀ _ ((reg_gen S F).2 i)]
    simp only [l, ← Fin.sum_univ_def, Sum.elim_inl, Sum.elim_inr, sum_mulVec, this]
    conv_rhs => rw [← R.sum_co y, Fintype.sum_sum_type, add_comm]
    rfl
  obtain ⟨q, hq, H⟩ := (TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt
    hJ).exists_ne_zero_setOf_eval_ne_zero_subset_range
  refine ⟨q, hq, fun x hx => ?_⟩
  obtain ⟨p, rfl⟩ := H hx
  refine ⟨(l.map fun i => ex (p (.inl i) • A i)).prod, list_prod_mem fun u hu => ?_,
    fun j => p (.inr j), ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu; exact hK i _
  · ext i
    simp only [List.eval_expProdPoly]
    congr 2
    rw [show ∀ L : List (Mat D F)ˣ, ((L.prod : (Mat D F)ˣ) : Mat D F) = (L.map Units.val).prod
      from fun L => map_list_prod (Units.coeHom _) L, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    rw [expSeries_eq (nilp_ad_e hc R i), ← coe_ex (isNilpotent_smul' (nilp_ad_e hc R i) _)]; rfl

end Gen

/-- The exponent killing the outer automorphisms and the fundamental group. -/
def expo (S : RSys) : ℕ := S.m.factorial * (S.C.det * S.C.det).toNat

theorem expo_pos (S : RSys) : 0 < expo S :=
  Nat.mul_pos (Nat.factorial_pos _) (by have := det_sq_pos S; omega)

namespace Rep
variable {X : Dat} {F : Type} [Field F] [CharZero F] (P : Rep X F)

/-- The adjoint representation. -/
def adj : Rep X.adj F where
  c := P.c
  hc := P.hc
  R := P.R
  std := P.std
  τ := adL P.c
  inj := ad_injective P.hc
  hom := ad_br P.hc
  diag j := (P.ad_H (Pi.single j 1)).trans (congrArg diagonal (funext fun i => by
    change ((X.rw' i ⬝ᵥ (X.S.C *ᵥ Pi.single j 1) : ℤ) : F) = fw X.S (X.rw' i) j
    rw [← fw_dot, dotProduct_single, mul_one]))

/-- The adjoint image of `G0`. -/
def A0 : Subgroup (Mat X.D F)ˣ := P.G0.map (MonoidHom.snd _ _)

variable {P}

theorem mem_A0 {a : (Mat X.D F)ˣ} : a ∈ P.A0 ↔ ∃ u ∈ P.G0, u.2 = a := Iff.rfl

theorem A0_le : P.A0 ≤ autGroup P.c := by
  rintro _ ⟨_, hu, rfl⟩; exact aut (G0_le_Nrm hu)

theorem dd_mem {a : (Mat X.D F)ˣ} (ha : a ∈ autGroup P.c) : dd (X := X) a ∈ P.adj.Nrm :=
  fun x => ad_mulVec_cju ha x

theorem xr_adj (i : Fin X.S.m) (t : F) : P.adj.xr i t = dd (P.xr i t).2 := rfl

theorem mem_A0_of_adj {u : Pr X.adj F} (hu : u ∈ P.adj.G0) : u.2 ∈ P.A0 :=
  G0_le (P := P.adj) (K := P.A0.comap (MonoidHom.snd _ _))
    (fun i t => mem_A0.2 ⟨P.xr i t, xr_mem (P := P) i t, rfl⟩) hu

theorem adj_mem {u : Pr X F} (hu : u ∈ P.G0) : dd (X := X) u.2 ∈ P.adj.G0 :=
  G0_le (K := P.adj.G0.comap (dd.comp (MonoidHom.snd _ _))) (fun i t => xr_mem (P := P.adj) i t) hu

theorem ex_mem_A0 (i : Fin X.S.m) (t : F) : ex (t • ad P.c (P.R.e i)) ∈ P.A0 :=
  ⟨_, xr_mem i t, by rw [xr, E, ad_smul]; rfl⟩

theorem Pm.pow {u : Pr X F} {π : Equiv.Perm (Fin X.S.m)} (h : Pm P u π) (k : ℕ) :
    Pm P (u ^ k) (π ^ k) := by
  induction k with
  | zero => exact pm_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem T_pow_mem (z : Fin X.S.r → Fˣ) :
    P.R.T z ^ (X.S.C.det * X.S.C.det).toNat ∈ P.A0 := by
  refine ⟨_, T_mem0 (P := P) (monoM (X.S.C.det • X.S.C.adjugate) z), ?_⟩
  change P.R.T (monoM X.S.C _) = _
  rw [monoM_monoM, Matrix.mul_smul, mul_adjugate, smul_smul, ← map_pow]
  congr 1; ext i
  change ((mono z _ : Fˣ) : F) = _
  rw [show ((X.S.C.det * X.S.C.det) • (1 : Matrix _ _ ℤ)) i =
    (X.S.C.det * X.S.C.det) • Pi.single i 1 from funext fun j => by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]]
  rw [mono_smul, ← zpow_natCast, Int.toNat_of_nonneg (det_sq_pos _).le]
  simp [mono, Pi.single_apply]

theorem NC.pow_mem_T {u : Pr X F} (h : P.NC u) : (u.2 ^ X.S.m.factorial) ∈ P.R.T.range := by
  have h1 := h.pm.pow X.S.m.factorial
  rw [show h.tr.perm ^ X.S.m.factorial = 1 from by
    simpa [Fintype.card_perm] using pow_card_eq_one' (x := h.tr.perm)] at h1
  have := h1.mem_T
  rwa [Prod.pow_snd] at this

theorem NC.pow_mem {a : (Mat X.D F)ˣ} (h : P.adj.NC (dd a)) : a ^ expo X.S ∈ P.A0 := by
  obtain ⟨z, hz⟩ : a ^ X.S.m.factorial ∈ P.R.T.range := h.pow_mem_T
  rw [expo, pow_mul, ← hz]; exact T_pow_mem z

theorem conj_ex_ad {a : (Mat X.D F)ˣ} (ha : a ∈ autGroup P.c) {x : Vec X.D F}
    (hx : IsNilpotent (ad P.c x)) :
    a * ex (ad P.c x) * a⁻¹ = ex (ad P.c ((a : Mat X.D F) *ᵥ x)) := by
  rw [conj_ex a hx, ad_mulVec_cju ha]

theorem A0_le_norm {a : (Mat X.D F)ˣ} (h : P.adj.NC (dd a)) :
    a ∈ Subgroup.normalizer (P.A0 : Set (Mat X.D F)ˣ) := by
  have key : ∀ b, P.adj.NC (dd (X := X) b) → ∀ u ∈ P.A0, b * u * b⁻¹ ∈ P.A0 := by
    intro b hb
    have : P.A0 ≤ P.A0.comap (MulAut.conj b).toMonoidHom := by
      rintro _ ⟨u, hu, rfl⟩
      refine G0_le (K := (P.A0.comap (MulAut.conj b).toMonoidHom).comap (MonoidHom.snd _ _))
        (fun i t => ?_) hu
      obtain ⟨c, -, e⟩ : ∃ c : F, c ≠ 0 ∧ (b : Mat X.D F) *ᵥ P.R.e i = c • P.R.e (hb.tr.perm i) :=
        hb.pm.2 i
      change b * ex (ad P.c (t • P.R.e i)) * b⁻¹ ∈ P.A0
      rw [conj_ex_ad (P := P) (a := b) (aut (P := P.adj) hb.1) ((P.nil_e i).smul t).ad, mulVec_smul, e, smul_smul,
        ad_smul]; exact ex_mem_A0 _ _
    exact this
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨key a h u, fun hu => ?_⟩
  have := key a⁻¹ (by rw [map_inv]; exact h.inv) _ hu
  simpa [mul_assoc] using this

theorem exists_regP : ∃ q : MvPolynomial (Fin X.D) F, q ≠ 0 ∧ ∀ (u : (Mat X.D F)ˣ),
    u ∈ autGroup P.c → ∀ t, MvPolynomial.eval ((u : Mat X.D F) *ᵥ P.R.cart t) q ≠ 0 →
      ∀ i, X.S.ev t i ≠ 0 := by
  rcases Nat.eq_zero_or_pos X.S.r with h0 | hr
  · refine ⟨1, one_ne_zero, fun _ _ _ _ i => ?_⟩
    obtain ⟨j, -⟩ := Function.ne_iff.1 (X.S.ne i)
    exact absurd j.2 (by omega)
  refine ⟨regP P.c (X.S.m + 1), fun e => (P.R.hgram_gen hr).1 ?_, fun u hu t h => ?_⟩
  · rw [← eval_regP, e, map_zero]
  · rw [eval_regP, ad_mulVec_cju hu, hgram_cju] at h
    exact ((P.R.hgram_cart_iff hr t).1 h).2

variable [IsAlgClosed F]

/-- Every automorphism is a translate of a normalizer of the Cartan subalgebra. -/
theorem exists_nc {a : (Mat X.D F)ˣ} (ha : a ∈ autGroup P.c) :
    ∃ u ∈ P.A0, P.adj.NC (dd (u * a)) := by
  obtain ⟨q, hq, H⟩ := exists_open_conj P.hc P.R P.A0 ex_mem_A0
  obtain ⟨r, hr, R⟩ := exists_regP (P := P)
  have hq' : subP ((a⁻¹ : (Mat X.D F)ˣ) : Mat X.D F) q ≠ 0 := fun e => by
    obtain ⟨x, hx⟩ := exists_eval_ne hq
    have := eval_subP ((a⁻¹ : (Mat X.D F)ˣ) : Mat X.D F) q ((a : Mat X.D F) *ᵥ x)
    rw [e, map_zero, mv_inv_mv] at this; exact hx this.symm
  obtain ⟨x, hx⟩ := exists_eval_ne (mul_ne_zero (mul_ne_zero hq hq') hr)
  simp only [map_mul, mul_ne_zero_iff, eval_subP] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  obtain ⟨u, hu, t, rfl⟩ := H _ h1
  obtain ⟨v, hv, t', e⟩ := H _ h2
  have e' : ((u⁻¹ * a * v : (Mat X.D F)ˣ) : Mat X.D F) *ᵥ P.R.cart t' = P.R.cart t := by
    rw [mv_mul, mv_mul, e, mv_mv_inv, mv_inv_mv]
  have hn : P.adj.NC (dd (u⁻¹ * a * v)) := nc_of_ac
    (dd_mem (mul_mem (mul_mem (inv_mem (A0_le hu)) ha) (A0_le hv))) (R u (A0_le hu) t h3) e'
  refine ⟨(u⁻¹ * a * v) * v * (u⁻¹ * a * v)⁻¹ * u⁻¹, mul_mem
    ((Subgroup.mem_normalizer_iff.1 (A0_le_norm hn) _).1 hv) (inv_mem hu), ?_⟩
  convert hn using 2; group

theorem A0_norm {a : (Mat X.D F)ˣ} (ha : a ∈ autGroup P.c) :
    a ∈ Subgroup.normalizer (P.A0 : Set (Mat X.D F)ˣ) := by
  obtain ⟨u, hu, h⟩ := exists_nc (P := P) ha
  simpa using mul_mem (inv_mem (Subgroup.le_normalizer hu)) (A0_le_norm h)

/-- A uniform power of every automorphism lies in the adjoint image of `G0`. -/
theorem pow_mem_A0 {a : (Mat X.D F)ˣ} (ha : a ∈ autGroup P.c) : a ^ expo X.S ∈ P.A0 := by
  obtain ⟨u, hu, h⟩ := exists_nc (P := P) ha
  have hn := A0_norm (P := P) ha
  have : ∀ k : ℕ, ∃ w ∈ P.A0, (u * a) ^ k = w * a ^ k := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, e⟩ := ih
      refine ⟨u * (a * w * a⁻¹), mul_mem hu ((Subgroup.mem_normalizer_iff.1 hn _).1 hw), ?_⟩
      rw [pow_succ', e, pow_succ']; group
  obtain ⟨w, hw, e⟩ := this (expo X.S)
  have := NC.pow_mem h
  rw [e] at this
  exact (Subgroup.mul_mem_cancel_left _ hw).1 this

theorem ex_ad_mem {x : Vec X.D F} (hx : IsNilpotent (ad P.c x)) : ex (ad P.c x) ∈ P.A0 := by
  have h1 := isNilpotent_smul' hx ((expo X.S : F)⁻¹)
  have h2 : IsNilpotent (ad P.c ((expo X.S : F)⁻¹ • x)) := by rwa [ad_smul]
  have := pow_mem_A0 (P := P) (ex_mem_aut P.hc h2)
  rw [ad_smul] at this
  rwa [← ex_nsmul h1, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (expo_pos _).ne'),
    one_smul] at this

/-- Every Cartan subalgebra is conjugate to the standard one. -/
theorem exists_conj {S : RSys} (R' : RFr S P.c) :
    ∃ u ∈ P.G0, ∀ t', ∃ t, ac u (R'.cart t') = P.R.cart t := by
  obtain ⟨q, hq, H⟩ := exists_open_conj P.hc P.R P.A0 ex_mem_A0
  obtain ⟨q', hq', H'⟩ := exists_open_conj P.hc R' P.A0 fun i t =>
    ad_smul P.c t _ ▸ ex_ad_mem (P := P) (x := t • R'.e i)
      (by rw [ad_smul]; exact isNilpotent_smul' (nilp_ad_e P.hc R' i) t)
  obtain ⟨r, hr, R⟩ := exists_regP (P := P)
  obtain ⟨x, hx⟩ := exists_eval_ne (mul_ne_zero (mul_ne_zero hq hq') hr)
  simp only [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  obtain ⟨u, hu, t, rfl⟩ := H _ h1
  obtain ⟨v, hv, t', e⟩ := H' _ h2
  obtain ⟨w, hw, ew⟩ := mem_A0.1 (mul_mem (inv_mem hu) hv)
  refine ⟨w, hw, fun s => ⟨_, P.R.eq_cart_of_br (R u (A0_le hu) t h3) ?_⟩⟩
  have e' : ac w (R'.cart t') = P.R.cart t := by
    rw [ac, ew, mv_mul, e, mv_inv_mv]
  rw [← e', ← ac_br (G0_le_Nrm hw), R'.br_cart_cart, ac_zero]

end Rep

end

end LieArith.Cv
