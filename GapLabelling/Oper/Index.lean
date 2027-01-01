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

public import GapLabelling.Oper.TC

@[expose] public section

section
/-!
# The measured Fredholm index over a frame

Subspaces are star projections `p`, `q` in `Φ.Mult` (`Φ.Sub p`). An operator from `p` to `q`
is `D ∈ Φ.Mult` with `D * p = D` and `q * D = D` (`Φ.Mor p q D`).

`Φ.Parametrix p q D Q`: `Q` goes from `q` to `p` and some powers of `p - Q * D` and
`q - D * Q` are trace class. `Φ.Fredholm p q D` says that such a `Q` exists, and
`Φ.ind p q D` is the index `tr ((p - Q D)^N) - tr ((q - D Q)^N)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Algebra of intertwiners -/

section Alg

variable {A : Type*} [Ring A]

theorem intertwine_pow {D S T : A} (h : D * S = T * D) (N : ℕ) : D * S ^ N = T ^ N * D := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]

/-- `∑_{j<N} S^j`. -/
def geo (S : A) (N : ℕ) : A := ∑ j ∈ Finset.range N, S ^ j

theorem geo_mul_one_sub (S : A) (N : ℕ) : geo S N * (1 - S) = 1 - S ^ N :=
  geom_sum_mul_neg S N

theorem intertwine_geo {D S T : A} (h : D * S = T * D) (N : ℕ) : D * geo S N = geo T N * D := by
  simp only [geo, Finset.mul_sum, Finset.sum_mul, intertwine_pow h]

theorem pow_mul_right_of {S p : A} (h : S * p = S) {N : ℕ} (hN : 0 < N) : S ^ N * p = S ^ N := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [zero_add, pow_succ, mul_assoc, h]

theorem pow_mul_left_of {S p : A} (h : p * S = S) {N : ℕ} (hN : 0 < N) : p * S ^ N = S ^ N := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [zero_add, pow_succ', ← mul_assoc, h]

end Alg

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]

/-! ### Subspaces and operators between them -/

variable (Φ) in
/-- A subspace: a star projection in `Mult`. -/
structure Sub (p : E →L[ℂ] E) : Prop where
  proj : IsStarProjection p
  mem : p ∈ Φ.Mult

variable (Φ) in
/-- An operator in `Mult` from the subspace `p` to the subspace `q`. -/
structure Mor (p q D : E →L[ℂ] E) : Prop where
  src : Φ.Sub p
  tgt : Φ.Sub q
  mem : D ∈ Φ.Mult
  right : D * p = D
  left : q * D = D

theorem Sub.idem {p : E →L[ℂ] E} (h : Φ.Sub p) : p * p = p := h.proj.isIdempotentElem.eq
theorem Sub.adj {p : E →L[ℂ] E} (h : Φ.Sub p) : star p = p := h.proj.isSelfAdjoint.star_eq
theorem Sub.idem' {p : E →L[ℂ] E} (h : Φ.Sub p) (x : E →L[ℂ] E) : p * (p * x) = p * x := by
  rw [← mul_assoc, h.idem]

theorem Sub.zero : Φ.Sub 0 := ⟨.zero _, zero_mem _⟩
theorem Sub.one : Φ.Sub 1 := ⟨.one _, one_mem _⟩
theorem Sub.supp : Φ.Sub Φ.supp := ⟨isStarProjection_supp, supp_mem_mult⟩
theorem Sub.compl {p : E →L[ℂ] E} (h : Φ.Sub p) : Φ.Sub (1 - p) :=
  ⟨h.proj.one_sub, sub_mem (one_mem _) h.mem⟩

theorem Sub.orth_symm {p q : E →L[ℂ] E} (hp : Φ.Sub p) (hq : Φ.Sub q) (h : p * q = 0) :
    q * p = 0 := by
  have := congrArg star h
  rwa [star_mul, hp.adj, hq.adj, star_zero] at this

theorem Sub.add {p q : E →L[ℂ] E} (hp : Φ.Sub p) (hq : Φ.Sub q) (h : p * q = 0) :
    Φ.Sub (p + q) := ⟨hp.proj.add hq.proj h, add_mem hp.mem hq.mem⟩

theorem Sub.id {p : E →L[ℂ] E} (h : Φ.Sub p) : Φ.Mor p p p := ⟨h, h, h.mem, h.idem, h.idem⟩

theorem Mor.right' {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) (x : E →L[ℂ] E) :
    D * (p * x) = D * x := by rw [← mul_assoc, h.right]
theorem Mor.left' {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) (x : E →L[ℂ] E) :
    q * (D * x) = D * x := by rw [← mul_assoc, h.left]

theorem Mor.zero {p q : E →L[ℂ] E} (hp : Φ.Sub p) (hq : Φ.Sub q) : Φ.Mor p q 0 :=
  ⟨hp, hq, zero_mem _, zero_mul _, mul_zero _⟩

theorem Mor.mk' {p q D : E →L[ℂ] E} (hp : Φ.Sub p) (hq : Φ.Sub q) (hD : D ∈ Φ.Mult) :
    Φ.Mor p q (q * D * p) :=
  ⟨hp, hq, mul_mem (mul_mem hq.mem hD) hp.mem, by rw [mul_assoc, hp.idem],
    by rw [mul_assoc, hq.idem']⟩

theorem Mor.mul {p q r D F : E →L[ℂ] E} (hF : Φ.Mor q r F) (hD : Φ.Mor p q D) :
    Φ.Mor p r (F * D) :=
  ⟨hD.src, hF.tgt, mul_mem hF.mem hD.mem, by rw [mul_assoc, hD.right],
    by rw [← mul_assoc, hF.left]⟩

theorem Mor.add {p q D F : E →L[ℂ] E} (hD : Φ.Mor p q D) (hF : Φ.Mor p q F) :
    Φ.Mor p q (D + F) :=
  ⟨hD.src, hD.tgt, add_mem hD.mem hF.mem, by rw [add_mul, hD.right, hF.right],
    by rw [mul_add, hD.left, hF.left]⟩

theorem Mor.sub {p q D F : E →L[ℂ] E} (hD : Φ.Mor p q D) (hF : Φ.Mor p q F) :
    Φ.Mor p q (D - F) :=
  ⟨hD.src, hD.tgt, sub_mem hD.mem hF.mem, by rw [sub_mul, hD.right, hF.right],
    by rw [mul_sub, hD.left, hF.left]⟩

theorem Mor.smul {p q D : E →L[ℂ] E} (c : ℂ) (hD : Φ.Mor p q D) : Φ.Mor p q (c • D) :=
  ⟨hD.src, hD.tgt, SMulMemClass.smul_mem c hD.mem, by rw [smul_mul_assoc, hD.right],
    by rw [mul_smul_comm, hD.left]⟩

theorem Mor.adj {p q D : E →L[ℂ] E} (hD : Φ.Mor p q D) : Φ.Mor q p (star D) :=
  ⟨hD.tgt, hD.src, star_mem hD.mem, by rw [← hD.tgt.adj, ← star_mul, hD.left],
    by rw [← hD.src.adj, ← star_mul, hD.right]⟩

theorem Mor.mono {p q p' q' D : E →L[ℂ] E} (hD : Φ.Mor p q D) (hp : Φ.Sub p') (hq : Φ.Sub q')
    (h1 : p * p' = p) (h2 : q' * q = q) : Φ.Mor p' q' D :=
  ⟨hp, hq, hD.mem, by rw [← hD.right, mul_assoc, h1], by rw [← hD.left, ← mul_assoc, h2]⟩

theorem Mor.orth {p q r s D F : E →L[ℂ] E} (hF : Φ.Mor r s F) (hD : Φ.Mor p q D)
    (h : r * q = 0) : F * D = 0 := by
  rw [← hF.right, ← hD.left, mul_assoc, ← mul_assoc r, h, zero_mul, mul_zero]

/-! ### Invertibility between subspaces -/

variable (Φ) in
/-- `U` inverts `D` between `p` and `q`. -/
structure Inv (p q D U : E →L[ℂ] E) : Prop where
  fwd : Φ.Mor p q D
  bwd : Φ.Mor q p U
  left_inv : U * D = p
  right_inv : D * U = q

theorem Inv.of_bounded {p q D U : E →L[ℂ] E} (hD : Φ.Mor p q D) (hUq : U * q = U)
    (hpU : p * U = U) (h1 : U * D = p) (h2 : D * U = q) : Φ.Inv p q D U :=
  ⟨hD, ⟨hD.tgt, hD.src, mem_mult_of_inv_between hD.src.mem hD.mem hD.src.proj hD.tgt.proj
    hD.right hD.left hUq hpU h1 h2, hUq, hpU⟩, h1, h2⟩

theorem Inv.symm {p q D U : E →L[ℂ] E} (h : Φ.Inv p q D U) : Φ.Inv q p U D :=
  ⟨h.bwd, h.fwd, h.right_inv, h.left_inv⟩

theorem Inv.mul {p q r D U F V : E →L[ℂ] E} (hF : Φ.Inv q r F V) (hD : Φ.Inv p q D U) :
    Φ.Inv p r (F * D) (U * V) :=
  ⟨hF.fwd.mul hD.fwd, hD.bwd.mul hF.bwd,
    by rw [mul_assoc, ← mul_assoc V, hF.left_inv, hD.fwd.left, hD.left_inv],
    by rw [mul_assoc, ← mul_assoc D, hD.right_inv, hF.bwd.left, hF.right_inv]⟩

/-- An endomorphism of `p` whose extension by the identity is invertible on `E` is
invertible on `p`. -/
theorem Mor.exists_inv {p A : E →L[ℂ] E} (hA : Φ.Mor p p A) (hu : IsUnit (A + (1 - p))) :
    ∃ V, Φ.Inv p p A V := by
  have hp := hA.src
  obtain ⟨u, hu⟩ := hu
  set R : E →L[ℂ] E := ↑u⁻¹
  have e1 : (A + (1 - p)) * R = 1 := by rw [← hu]; exact u.mul_inv
  have e2 : R * (A + (1 - p)) = 1 := by rw [← hu]; exact u.inv_mul
  have c1 : (A + (1 - p)) * p = A := by
    rw [add_mul, sub_mul, one_mul, hA.right, hp.idem, sub_self, add_zero]
  have c2 : p * (A + (1 - p)) = A := by
    rw [mul_add, mul_sub, mul_one, hA.left, hp.idem, sub_self, add_zero]
  have c3 : R * p = p * R := by
    have : Commute (u : E →L[ℂ] E) p := by rw [hu]; exact c1.trans c2.symm
    exact this.units_inv_left.eq
  refine ⟨p * R, .of_bounded hA (by rw [mul_assoc, c3, hp.idem']) (hp.idem' _) ?_ ?_⟩
  · rw [mul_assoc, ← c1, ← mul_assoc R, e2, one_mul, hp.idem]
  · rw [hA.right', ← c2, mul_assoc, e1, mul_one]

theorem Mor.exists_inv_of_near {p A : E →L[ℂ] E} (hA : Φ.Mor p p A) (h : ‖p - A‖ < 1) :
    ∃ V, Φ.Inv p p A V := by
  refine hA.exists_inv ?_
  have := (Units.oneSub (p - A) h).isUnit
  rwa [Units.val_oneSub, show 1 - (p - A) = A + (1 - p) by abel] at this

theorem proj_inner_left {p : E →L[ℂ] E} (hp : IsStarProjection p) (x y : E) :
    ⟪p x, y⟫_ℂ = ⟪x, p y⟫_ℂ := by
  conv_lhs => rw [← hp.isSelfAdjoint.star_eq]
  exact inner_star_left _ _ _

theorem proj_apply_apply {p : E →L[ℂ] E} (hp : IsStarProjection p) (x : E) : p (p x) = p x := by
  rw [← mul_ap, hp.isIdempotentElem.eq]

theorem re_inner_proj {p : E →L[ℂ] E} (hp : IsStarProjection p) (x : E) :
    (⟪x, p x⟫_ℂ).re = ‖p x‖ ^ 2 := by
  rw [← re_inner_self]
  conv_rhs => rw [proj_inner_left hp, proj_apply_apply hp]

theorem norm_sq_split {p : E →L[ℂ] E} (hp : IsStarProjection p) (x : E) :
    ‖x‖ ^ 2 = ‖p x‖ ^ 2 + ‖(1 - p) x‖ ^ 2 := by
  rw [← re_inner_self, ← re_inner_proj hp, ← re_inner_proj hp.one_sub]
  change _ = _ + (⟪x, x - p x⟫_ℂ).re
  rw [inner_sub_right, Complex.sub_re]; ring

theorem Mor.inner_eq {p q D : E →L[ℂ] E} (hD : Φ.Mor p q D) (x : E) :
    ⟪x, D x⟫_ℂ = ⟪q x, D (p x)⟫_ℂ := by
  rw [proj_inner_left hD.tgt.proj, ← mul_ap, ← mul_ap, mul_assoc, hD.right, hD.left]

/-- A coercive endomorphism of `p` is invertible on `p`. -/
theorem Mor.exists_inv_of_coercive {p A : E →L[ℂ] E} (hA : Φ.Mor p p A) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖p x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) : ∃ V, Φ.Inv p p A V := by
  refine hA.exists_inv ?_
  have hm : 0 < min c 1 := lt_min hc one_pos
  refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨min c 1, hm.le⟩) hm fun x => ?_
  refine le_trans ?_ (Complex.re_le_norm _)
  have e : (⟪(A + (1 - p)) x, x⟫_ℂ).re = (⟪x, A x⟫_ℂ).re + ‖(1 - p) x‖ ^ 2 := by
    rw [show (⟪(A + (1 - p)) x, x⟫_ℂ).re = (⟪x, (A + (1 - p)) x⟫_ℂ).re from
        inner_re_symm (𝕜 := ℂ) _ _, ← re_inner_proj hA.src.proj.one_sub]
    change (⟪x, A x + (1 - p) x⟫_ℂ).re = _
    rw [inner_add_right, Complex.add_re]
  change ‖x‖ ^ 2 * min c 1 ≤ _
  rw [e, norm_sq_split hA.src.proj x]
  have := h x
  nlinarith [min_le_left c 1, min_le_right c 1, sq_nonneg ‖p x‖, sq_nonneg ‖(1 - p) x‖]

/-! ### Fredholm operators -/

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

theorem tc_pow_of_le {S : E →L[ℂ] E} (hS : S ∈ Φ.Mult) {N M : ℕ} (h : S ^ N ∈ Φ.TC)
    (hle : N ≤ M) : S ^ M ∈ Φ.TC := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add]; exact TC.rmul h (pow_mem hS k)

variable (Φ) in
/-- `Q` is a parametrix of `D`: some powers of both defects are trace class. -/
structure Parametrix (p q D Q : E →L[ℂ] E) : Prop where
  fwd : Φ.Mor p q D
  bwd : Φ.Mor q p Q
  pow_src : ∃ N : ℕ, 0 < N ∧ (p - Q * D) ^ N ∈ Φ.TC
  pow_tgt : ∃ N : ℕ, 0 < N ∧ (q - D * Q) ^ N ∈ Φ.TC

variable (Φ) in
/-- `D` is Fredholm from `p` to `q`. -/
def Fredholm (p q D : E →L[ℂ] E) : Prop := ∃ Q, Φ.Parametrix p q D Q

variable (Φ) in
/-- A parametrix whose defects themselves are trace class. -/
structure GoodPar (p q D Q : E →L[ℂ] E) : Prop where
  fwd : Φ.Mor p q D
  bwd : Φ.Mor q p Q
  src : p - Q * D ∈ Φ.TC
  tgt : q - D * Q ∈ Φ.TC

variable (Φ) in
/-- The index computed with the parametrix `Q` and the exponent `N`. -/
def idx (p q D Q : E →L[ℂ] E) (N : ℕ) : ℝ := Φ.tr ((p - Q * D) ^ N) - Φ.tr ((q - D * Q) ^ N)

open Classical in
variable (Φ) in
/-- The measured Fredholm index of `D : p → q`. -/
def ind (p q D : E →L[ℂ] E) : ℝ :=
  if h : ∃ Q, Φ.GoodPar p q D Q then
    Φ.tr (p - h.choose * D) - Φ.tr (q - D * h.choose) else 0

theorem Parametrix.fredholm {p q D Q : E →L[ℂ] E} (h : Φ.Parametrix p q D Q) :
    Φ.Fredholm p q D := ⟨Q, h⟩

theorem GoodPar.parametrix {p q D Q : E →L[ℂ] E} (h : Φ.GoodPar p q D Q) :
    Φ.Parametrix p q D Q := ⟨h.fwd, h.bwd, ⟨1, one_pos, by simpa using h.src⟩, ⟨1, one_pos, by simpa using h.tgt⟩⟩

theorem GoodPar.fredholm {p q D Q : E →L[ℂ] E} (h : Φ.GoodPar p q D Q) : Φ.Fredholm p q D :=
  h.parametrix.fredholm

/-- Constructor for a parametrix from unbundled hypotheses. -/
theorem Parametrix.of {p q D Q : E →L[ℂ] E} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (mp : p ∈ Φ.Mult) (mq : q ∈ Φ.Mult) (mD : D ∈ Φ.Mult) (mQ : Q ∈ Φ.Mult)
    (hDp : D * p = D) (hqD : q * D = D) (hQq : Q * q = Q) (hpQ : p * Q = Q) {N : ℕ}
    (hN : 0 < N) (h0 : (p - Q * D) ^ N ∈ Φ.TC) (h1 : (q - D * Q) ^ N ∈ Φ.TC) :
    Φ.Parametrix p q D Q :=
  ⟨⟨⟨hp, mp⟩, ⟨hq, mq⟩, mD, hDp, hqD⟩, ⟨⟨hq, mq⟩, ⟨hp, mp⟩, mQ, hQq, hpQ⟩,
    ⟨N, hN, h0⟩, ⟨N, hN, h1⟩⟩

theorem Fredholm.mor {p q D : E →L[ℂ] E} (h : Φ.Fredholm p q D) : Φ.Mor p q D :=
  h.choose_spec.fwd

theorem intertwine_fwd {p q D Q : E →L[ℂ] E} (hD : Φ.Mor p q D) :
    D * (p - Q * D) = (q - D * Q) * D := by
  rw [mul_sub, sub_mul, hD.right, hD.left, mul_assoc]

theorem intertwine_bwd {p q D Q : E →L[ℂ] E} (hQ : Φ.Mor q p Q) :
    Q * (q - D * Q) = (p - Q * D) * Q := intertwine_fwd hQ

theorem geo_mem {S : E →L[ℂ] E} (hS : S ∈ Φ.Mult) (N : ℕ) : geo S N ∈ Φ.Mult :=
  sum_mem fun j _ => pow_mem hS j

/-- The improved parametrix. -/
theorem Parametrix.improve {p q D Q : E →L[ℂ] E} (h : Φ.Parametrix p q D Q) {N : ℕ}
    (hN : 0 < N) (h0 : (p - Q * D) ^ N ∈ Φ.TC) (h1 : (q - D * Q) ^ N ∈ Φ.TC) :
    Φ.GoodPar p q D (geo (p - Q * D) N * Q) ∧
      p - geo (p - Q * D) N * Q * D = (p - Q * D) ^ N ∧
      q - D * (geo (p - Q * D) N * Q) = (q - D * Q) ^ N := by
  have m0 := h.fwd.src.id.sub (h.bwd.mul h.fwd)
  have m1 := h.fwd.tgt.id.sub (h.fwd.mul h.bwd)
  have key : ∀ r S : E →L[ℂ] E, Φ.Mor r r S → r - geo S N * (r - S) = S ^ N := by
    intro r S m
    have : r - S = (1 - S) * r := by rw [sub_mul, one_mul, m.right]
    rw [this, ← mul_assoc, geo_mul_one_sub, sub_mul, one_mul, sub_sub_cancel,
      pow_mul_right_of m.right hN]
  have e0 : p - geo (p - Q * D) N * Q * D = (p - Q * D) ^ N := by
    have := key p _ m0
    rwa [sub_sub_cancel, ← mul_assoc] at this
  have e1 : q - D * (geo (p - Q * D) N * Q) = (q - D * Q) ^ N := by
    have := key q _ m1
    rw [sub_sub_cancel] at this
    rwa [← mul_assoc D, intertwine_geo (intertwine_fwd h.fwd), mul_assoc]
  refine ⟨⟨h.fwd, ⟨h.bwd.src, h.bwd.tgt, mul_mem (geo_mem m0.mem N) h.bwd.mem,
    by rw [mul_assoc, h.bwd.right], ?_⟩, e0 ▸ h0, e1 ▸ h1⟩, e0, e1⟩
  have : p * geo (p - Q * D) N = geo (p - Q * D) N * p :=
    intertwine_geo (m0.left.trans m0.right.symm) N
  rw [← mul_assoc, this, mul_assoc, h.bwd.left]

theorem Parametrix.exists_good {p q D Q : E →L[ℂ] E} (h : Φ.Parametrix p q D Q) :
    ∃ Q', Φ.GoodPar p q D Q' := by
  obtain ⟨N, -, h0⟩ := h.pow_src
  obtain ⟨M, -, h1⟩ := h.pow_tgt
  exact ⟨_, (h.improve (N := N + M + 1) (Nat.succ_pos _)
    (tc_pow_of_le (h.fwd.src.id.sub (h.bwd.mul h.fwd)).mem h0 (by omega))
    (tc_pow_of_le (h.fwd.tgt.id.sub (h.fwd.mul h.bwd)).mem h1 (by omega))).1⟩

theorem Fredholm.exists_good {p q D : E →L[ℂ] E} (h : Φ.Fredholm p q D) :
    ∃ Q, Φ.GoodPar p q D Q := h.choose_spec.exists_good

variable {p q r D Q : E →L[ℂ] E}

/-! ### Independence of the parametrix and the exponent -/

/-- The difference of two good parametrices is trace class. -/
theorem GoodPar.diff_mem (h : Φ.GoodPar p q D Q) {R : E →L[ℂ] E} (h' : Φ.GoodPar p q D R) :
    R - Q ∈ Φ.TC := by
  have e : R - Q = (p - Q * D) * R - Q * (q - D * R) := by
    rw [sub_mul, mul_sub, h'.bwd.left, h.bwd.right, mul_assoc]; abel
  rw [e]; exact sub_mem (TC.rmul h.src h'.bwd.mem) (TC.lmul h.bwd.mem h'.tgt)

theorem GoodPar.eq (h : Φ.GoodPar p q D Q) {R : E →L[ℂ] E} (h' : Φ.GoodPar p q D R) :
    Φ.tr (p - R * D) - Φ.tr (q - D * R) = Φ.tr (p - Q * D) - Φ.tr (q - D * Q) := by
  have hd := h.diff_mem h'
  have e0 : p - R * D = p - Q * D - (R - Q) * D := by rw [sub_mul]; abel
  have e1 : q - D * R = q - D * Q - D * (R - Q) := by rw [mul_sub]; abel
  rw [e0, e1, TC.tr_sub h.src (TC.rmul hd h.fwd.mem), TC.tr_sub h.tgt (TC.lmul h.fwd.mem hd),
    TC.tr_comm hd h.fwd.mem]
  ring

theorem GoodPar.ind_eq (h : Φ.GoodPar p q D Q) :
    Φ.ind p q D = Φ.tr (p - Q * D) - Φ.tr (q - D * Q) := by
  have hx : ∃ Q, Φ.GoodPar p q D Q := ⟨Q, h⟩
  rw [ind, dite_eq_left hx]
  exact h.eq hx.choose_spec

/-- The index does not depend on the parametrix or the exponent. -/
theorem Parametrix.ind_eq (h : Φ.Parametrix p q D Q) {N : ℕ} (hN : 0 < N)
    (h0 : (p - Q * D) ^ N ∈ Φ.TC) (h1 : (q - D * Q) ^ N ∈ Φ.TC) :
    Φ.ind p q D = Φ.idx p q D Q N := by
  obtain ⟨g, e0, e1⟩ := h.improve hN h0 h1
  rw [g.ind_eq, e0, e1, idx]

/-! ### Invertible operators, adjoints, composition -/

theorem Inv.goodPar {U : E →L[ℂ] E} (h : Φ.Inv p q D U) : Φ.GoodPar p q D U :=
  ⟨h.fwd, h.bwd, by rw [h.left_inv, sub_self]; exact zero_mem _,
    by rw [h.right_inv, sub_self]; exact zero_mem _⟩

theorem Inv.fredholm {U : E →L[ℂ] E} (h : Φ.Inv p q D U) : Φ.Fredholm p q D :=
  h.goodPar.fredholm

theorem Inv.ind_eq_zero {U : E →L[ℂ] E} (h : Φ.Inv p q D U) : Φ.ind p q D = 0 := by
  rw [h.goodPar.ind_eq, h.left_inv, h.right_inv, sub_self, sub_self, sub_self]

theorem GoodPar.adj (h : Φ.GoodPar p q D Q) : Φ.GoodPar q p (star D) (star Q) := by
  refine ⟨h.fwd.adj, h.bwd.adj, ?_, ?_⟩
  · have := TC.adj h.tgt
    rwa [star_sub, star_mul, h.fwd.tgt.adj] at this
  · have := TC.adj h.src
    rwa [star_sub, star_mul, h.fwd.src.adj] at this

theorem Fredholm.adj (h : Φ.Fredholm p q D) : Φ.Fredholm q p (star D) :=
  h.exists_good.choose_spec.adj.fredholm

theorem Fredholm.ind_adj (h : Φ.Fredholm p q D) : Φ.ind q p (star D) = -Φ.ind p q D := by
  obtain ⟨Q, g⟩ := h.exists_good
  rw [g.ind_eq, g.adj.ind_eq, ← tr_star (p - Q * D), ← tr_star (q - D * Q), star_sub, star_sub,
    star_mul, star_mul, h.mor.src.adj, h.mor.tgt.adj]
  ring

theorem Fredholm.ind_eq_zero_of_selfAdjoint (h : Φ.Fredholm p p D) (hs : star D = D) :
    Φ.ind p p D = 0 := by
  have := h.ind_adj
  rw [hs] at this
  linarith

theorem comp_src (h : Φ.Mor q p Q) (F R : E →L[ℂ] E) :
    p - Q * R * (F * D) = p - Q * D + Q * (q - R * F) * D := by
  rw [mul_sub, sub_mul, h.right]; simp only [mul_assoc]; abel

theorem comp_tgt {F R : E →L[ℂ] E} (h' : Φ.Mor q r F) :
    r - F * D * (Q * R) = r - F * R + F * (q - D * Q) * R := by
  rw [mul_sub, h'.right, sub_mul]; simp only [mul_assoc]; abel

theorem GoodPar.mul {F R : E →L[ℂ] E} (h' : Φ.GoodPar q r F R) (h : Φ.GoodPar p q D Q) :
    Φ.GoodPar p r (F * D) (Q * R) :=
  ⟨h'.fwd.mul h.fwd, h.bwd.mul h'.bwd,
    by rw [comp_src h.bwd]; exact add_mem h.src (TC.rmul (TC.lmul h.bwd.mem h'.src) h.fwd.mem),
    by rw [comp_tgt h'.fwd]; exact add_mem h'.tgt (TC.rmul (TC.lmul h'.fwd.mem h.tgt) h'.bwd.mem)⟩

theorem Fredholm.mul {F : E →L[ℂ] E} (h' : Φ.Fredholm q r F) (h : Φ.Fredholm p q D) :
    Φ.Fredholm p r (F * D) :=
  (h'.exists_good.choose_spec.mul h.exists_good.choose_spec).fredholm

/-- Additivity of the index under composition. -/
theorem Fredholm.ind_mul {F : E →L[ℂ] E} (h' : Φ.Fredholm q r F) (h : Φ.Fredholm p q D) :
    Φ.ind p r (F * D) = Φ.ind q r F + Φ.ind p q D := by
  obtain ⟨Q, g⟩ := h.exists_good
  obtain ⟨R, g'⟩ := h'.exists_good
  rw [(g'.mul g).ind_eq, g.ind_eq, g'.ind_eq, comp_src g.bwd, comp_tgt g'.fwd]
  have t0 := TC.rmul (TC.lmul g.bwd.mem g'.src) g.fwd.mem
  have t1 := TC.rmul (TC.lmul g'.fwd.mem g.tgt) g'.bwd.mem
  rw [TC.tr_add g.src t0, TC.tr_add g'.tgt t1]
  have m0 := (g'.fwd.src.id.sub (g'.bwd.mul g'.fwd))
  have m1 := (g.fwd.tgt.id.sub (g.fwd.mul g.bwd))
  have e0 : Φ.tr (Q * (q - R * F) * D) =
      Φ.tr (q - R * F) - Φ.tr ((q - R * F) * (q - D * Q)) := by
    rw [mul_assoc, TC.tr_comm (TC.rmul g'.src g.fwd.mem) g.bwd.mem, mul_assoc,
      ← TC.tr_sub g'.src (TC.rmul g'.src m1.mem), mul_sub, m0.right, sub_sub_cancel]
  have e1 : Φ.tr (F * (q - D * Q) * R) =
      Φ.tr (q - D * Q) - Φ.tr ((q - D * Q) * (q - R * F)) := by
    rw [mul_assoc, TC.tr_comm (TC.rmul g.tgt g'.bwd.mem) g'.fwd.mem, mul_assoc,
      ← TC.tr_sub g.tgt (TC.rmul g.tgt m0.mem), mul_sub, m1.right, sub_sub_cancel]
  rw [e0, e1, TC.tr_comm g'.src m1.mem]
  ring

/-! ### Perturbations -/

theorem GoodPar.perturb {K : E →L[ℂ] E} (h : Φ.GoodPar p q D Q) (hK : Φ.Mor p q K)
    (tK : K ∈ Φ.TC) : Φ.GoodPar p q (D + K) Q :=
  ⟨h.fwd.add hK, h.bwd,
    by rw [mul_add, ← sub_sub]; exact sub_mem h.src (TC.lmul h.bwd.mem tK),
    by rw [add_mul, ← sub_sub]; exact sub_mem h.tgt (TC.rmul tK h.bwd.mem)⟩

theorem GoodPar.ind_perturb {K : E →L[ℂ] E} (h : Φ.GoodPar p q D Q) (hK : Φ.Mor p q K)
    (tK : K ∈ Φ.TC) : Φ.ind p q (D + K) = Φ.ind p q D := by
  rw [h.ind_eq, (h.perturb hK tK).ind_eq, mul_add, add_mul, ← sub_sub, ← sub_sub,
    TC.tr_sub h.src (TC.lmul h.bwd.mem tK), TC.tr_sub h.tgt (TC.rmul tK h.bwd.mem),
    TC.tr_comm tK h.bwd.mem]
  ring

theorem Fredholm.perturb {K : E →L[ℂ] E} (h : Φ.Fredholm p q D) (hK : Φ.Mor p q K)
    (tK : K ∈ Φ.TC) : Φ.Fredholm p q (D + K) :=
  (h.exists_good.choose_spec.perturb hK tK).fredholm

theorem Fredholm.ind_perturb {K : E →L[ℂ] E} (h : Φ.Fredholm p q D) (hK : Φ.Mor p q K)
    (tK : K ∈ Φ.TC) : Φ.ind p q (D + K) = Φ.ind p q D :=
  h.exists_good.choose_spec.ind_perturb hK tK

/-- Invariance under a trace class difference. -/
theorem Fredholm.of_sub_mem {F : E →L[ℂ] E} (h : Φ.Fredholm p q D) (hF : Φ.Mor p q F)
    (t : F - D ∈ Φ.TC) : Φ.Fredholm p q F ∧ Φ.ind p q F = Φ.ind p q D := by
  have := And.intro (h.perturb (hF.sub h.mor) t) (h.ind_perturb (hF.sub h.mor) t)
  rwa [add_sub_cancel] at this

theorem sq_add_mem_tc {S T : E →L[ℂ] E} (hS : S ∈ Φ.TC) (hT : Φ.L2 T) :
    (S + T) ^ 2 ∈ Φ.TC := by
  have mT := mult_of_loc hT.1
  rw [pow_two, add_mul, mul_add, mul_add]
  exact add_mem (add_mem (TC.rmul hS (TC.mult hS)) (TC.rmul hS mT)) (add_mem (TC.lmul mT hS) (hT.tc_mul hT))

/-- Invariance under a Hilbert–Schmidt perturbation. -/
theorem Fredholm.perturb_l2 {K : E →L[ℂ] E} (h : Φ.Fredholm p q D) (hK : Φ.Mor p q K)
    (tK : Φ.L2 K) : Φ.Fredholm p q (D + K) ∧ Φ.ind p q (D + K) = Φ.ind p q D := by
  obtain ⟨Q, g⟩ := h.exists_good
  have a0 := tK.lmul g.bwd.mem
  have a1 := tK.rmul g.bwd.mem
  have e0 : p - Q * (D + K) = p - Q * D + -(Q * K) := by rw [mul_add]; abel
  have e1 : q - (D + K) * Q = q - D * Q + -(K * Q) := by rw [add_mul]; abel
  have t0 : (p - Q * (D + K)) ^ 2 ∈ Φ.TC := e0 ▸ sq_add_mem_tc g.src a0.neg
  have t1 : (q - (D + K) * Q) ^ 2 ∈ Φ.TC := e1 ▸ sq_add_mem_tc g.tgt a1.neg
  have par : Φ.Parametrix p q (D + K) Q := ⟨g.fwd.add hK, g.bwd, ⟨2, two_pos, t0⟩, ⟨2, two_pos, t1⟩⟩
  refine ⟨par.fredholm, ?_⟩
  have s0 := TC.pow g.src two_pos
  have s1 := TC.pow g.tgt two_pos
  rw [par.ind_eq two_pos t0 t1, g.parametrix.ind_eq two_pos s0 s1, idx, idx]
  have d0 : (p - Q * (D + K)) ^ 2 - (p - Q * D) ^ 2 =
      -((p - Q * (D + K)) * (Q * K) + Q * K * (p - Q * D)) := by
    rw [pow_two, pow_two, mul_add]; noncomm_ring
  have d1 : (q - (D + K) * Q) ^ 2 - (q - D * Q) ^ 2 =
      -((q - (D + K) * Q) * (K * Q) + K * Q * (q - D * Q)) := by
    rw [pow_two, pow_two, add_mul]; noncomm_ring
  have w0 : Φ.L2 (p - Q * (D + K)) := e0 ▸ (TC.l2 g.src).add a0.neg
  have w1 : Φ.L2 (q - (D + K) * Q) := e1 ▸ (TC.l2 g.tgt).add a1.neg
  have u0 := w0.tc_mul a0
  have v0 := TC.lmul (mult_of_loc a0.1) g.src
  have u1 := w1.tc_mul a1
  have v1 := TC.lmul (mult_of_loc a1.1) g.tgt
  have f0 := TC.tr_sub t0 s0
  have f1 := TC.tr_sub t1 s1
  rw [d0, tr_neg, TC.tr_add u0 v0] at f0
  rw [d1, tr_neg, TC.tr_add u1 v1] at f1
  have c0 : Φ.tr ((p - Q * (D + K)) * (Q * K)) = Φ.tr ((q - (D + K) * Q) * (K * Q)) := by
    rw [← mul_assoc, ← intertwine_bwd g.bwd, mul_assoc, TC.tr_comm (w1.tc_mul tK) g.bwd.mem,
      mul_assoc]
  have c1 : Φ.tr (Q * K * (p - Q * D)) = Φ.tr (K * Q * (q - D * Q)) := by
    rw [mul_assoc, TC.tr_comm (TC.lmul hK.mem g.src) g.bwd.mem, mul_assoc,
      ← intertwine_bwd g.bwd, mul_assoc]
  rw [c0, c1] at f0
  linarith

/-! ### Stability and homotopy invariance -/

theorem Mor.inv_unipotent {N : E →L[ℂ] E} (m : Φ.Mor q q N) (nn : N * N = 0) :
    Φ.Inv q q (q + N) (q - N) :=
  ⟨m.src.id.add m, m.src.id.sub m,
    by rw [sub_mul, mul_add q, mul_add N, m.src.idem, m.left, m.right, nn]; abel,
    by rw [add_mul, mul_sub q, mul_sub N, m.src.idem, m.left, m.right, nn]; abel⟩

/-- If `D' - W D` is trace class for an invertible `W`, then `D'` has the index of `D`. -/
theorem Fredholm.of_factor {F W V : E →L[ℂ] E} (h : Φ.Fredholm p q D) (hW : Φ.Inv q q W V)
    (hF : Φ.Mor p q F) (t : F - W * D ∈ Φ.TC) :
    Φ.Fredholm p q F ∧ Φ.ind p q F = Φ.ind p q D := by
  obtain ⟨a, b⟩ := (hW.fredholm.mul h).of_sub_mem hF t
  exact ⟨a, by rw [b, hW.fredholm.ind_mul h, hW.ind_eq_zero, zero_add]⟩

/-- Local constancy of the index. -/
theorem GoodPar.near (h : Φ.GoodPar p q D Q) {F : E →L[ℂ] E} (hF : Φ.Mor p q F)
    (hn : ‖(F - D) * Q‖ < 1) : Φ.Fredholm p q F ∧ Φ.ind p q F = Φ.ind p q D := by
  have mΔ := hF.sub h.fwd
  obtain ⟨V, hV⟩ := (h.fwd.tgt.id.add (mΔ.mul h.bwd)).exists_inv_of_near
    (by rwa [sub_add_cancel_left, norm_neg])
  refine h.fredholm.of_factor hV hF ?_
  have e : F - (q + (F - D) * Q) * D = (F - D) * (p - Q * D) := by
    rw [add_mul, h.fwd.left, mul_sub (F - D), mΔ.right, mul_assoc]; abel
  rw [e]; exact TC.lmul mΔ.mem h.src

theorem Fredholm.eventually_near (h : Φ.Fredholm p q D) :
    ∃ ε > 0, ∀ F, Φ.Mor p q F → ‖F - D‖ < ε → Φ.Fredholm p q F ∧ Φ.ind p q F = Φ.ind p q D := by
  obtain ⟨Q, g⟩ := h.exists_good
  have hQ : 0 < ‖Q‖ + 1 := by positivity
  refine ⟨1 / (‖Q‖ + 1), by positivity, fun F hF hn => g.near hF ?_⟩
  rw [lt_div_iff₀ hQ] at hn
  exact (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg (F - D)])

/-- Homotopy invariance on a preconnected parameter set. -/
theorem ind_eq_of_continuousOn {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {F : α → E →L[ℂ] E} (hc : ContinuousOn F s)
    (hF : ∀ t ∈ s, Φ.Fredholm p q (F t)) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    Φ.ind p q (F a) = Φ.ind p q (F b) := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  have loc : IsLocallyConstant fun t : s => Φ.ind p q (F t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨ε, hε, H⟩ := (hF t t.2).eventually_near
    have := (hc.domRestrict.tendsto t).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with u hu
    exact (H _ (hF u u.2).mor (by rwa [← dist_eq_norm])).2
  exact loc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

/-- Homotopy invariance on an interval. -/
theorem ind_eq_of_homotopy {F : ℝ → E →L[ℂ] E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn F (Set.Icc a b)) (hF : ∀ t ∈ Set.Icc a b, Φ.Fredholm p q (F t)) :
    Φ.ind p q (F a) = Φ.ind p q (F b) :=
  ind_eq_of_continuousOn isPreconnected_Icc hc hF ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩

/-! ### Accretive operators -/

theorem Fredholm.ind_eq_zero_of_re_nonneg (h : Φ.Fredholm p p D)
    (hre : ∀ x, 0 ≤ (⟪x, D x⟫_ℂ).re) : Φ.ind p p D = 0 := by
  obtain ⟨ε, hε, H⟩ := h.eventually_near
  set c : ℝ := ε / 2
  have hc : 0 < c := by positivity
  have hp := h.mor.src
  have mA := h.mor.add (hp.id.smul (c : ℂ))
  have hpx := re_inner_proj hp.proj
  obtain ⟨V, hV⟩ := mA.exists_inv_of_coercive hc fun x => by
    change _ ≤ (⟪x, D x + (c : ℂ) • p x⟫_ℂ).re
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hpx]
    linarith [hre x]
  have hn : ‖D + (c : ℂ) • p - D‖ < ε := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have := hp.proj.norm_le
    have : c = ε / 2 := rfl
    nlinarith
  rw [← (H _ mA hn).2, hV.ind_eq_zero]

/-! ### Trace class subspaces -/

theorem goodPar_of_tc (hD : Φ.Mor p q D) (hp : p ∈ Φ.TC) (hq : q ∈ Φ.TC) :
    Φ.GoodPar p q D 0 :=
  ⟨hD, .zero hD.tgt hD.src, by simpa using hp, by simpa using hq⟩

theorem fredholm_of_tc (hD : Φ.Mor p q D) (hp : p ∈ Φ.TC) (hq : q ∈ Φ.TC) :
    Φ.Fredholm p q D := (goodPar_of_tc hD hp hq).fredholm

theorem ind_of_tc (hD : Φ.Mor p q D) (hp : p ∈ Φ.TC) (hq : q ∈ Φ.TC) :
    Φ.ind p q D = Φ.tr p - Φ.tr q := by
  rw [(goodPar_of_tc hD hp hq).ind_eq]; simp

/-! ### Orthogonal sums -/

section Sum

variable {p₁ p₂ q₁ q₂ D₁ D₂ Q₁ Q₂ : E →L[ℂ] E}

theorem Mor.osum (h₁ : Φ.Mor p₁ q₁ D₁) (h₂ : Φ.Mor p₂ q₂ D₂) (hp : p₁ * p₂ = 0)
    (hq : q₁ * q₂ = 0) : Φ.Mor (p₁ + p₂) (q₁ + q₂) (D₁ + D₂) := by
  have hp' := h₁.src.orth_symm h₂.src hp
  have hq' := h₁.tgt.orth_symm h₂.tgt hq
  exact ⟨h₁.src.add h₂.src hp, h₁.tgt.add h₂.tgt hq, add_mem h₁.mem h₂.mem,
    by rw [add_mul, mul_add, mul_add, h₁.right, h₂.right, h₁.orth h₂.src.id hp,
      h₂.orth h₁.src.id hp', add_zero, zero_add],
    by rw [add_mul, mul_add, mul_add, h₁.left, h₂.left, h₁.tgt.id.orth h₂ hq,
      h₂.tgt.id.orth h₁ hq', add_zero, zero_add]⟩

theorem defect_osum (h₁ : Φ.Mor p₁ q₁ D₁) (h₂ : Φ.Mor p₂ q₂ D₂) (k₁ : Φ.Mor q₁ p₁ Q₁)
    (k₂ : Φ.Mor q₂ p₂ Q₂) (hq : q₁ * q₂ = 0) :
    p₁ + p₂ - (Q₁ + Q₂) * (D₁ + D₂) = p₁ - Q₁ * D₁ + (p₂ - Q₂ * D₂) := by
  rw [add_mul, mul_add, mul_add, k₁.orth h₂ hq,
    k₂.orth h₁ (h₁.tgt.orth_symm h₂.tgt hq)]
  abel

theorem GoodPar.osum (g₁ : Φ.GoodPar p₁ q₁ D₁ Q₁) (g₂ : Φ.GoodPar p₂ q₂ D₂ Q₂)
    (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) :
    Φ.GoodPar (p₁ + p₂) (q₁ + q₂) (D₁ + D₂) (Q₁ + Q₂) :=
  ⟨g₁.fwd.osum g₂.fwd hp hq, g₁.bwd.osum g₂.bwd hq hp,
    by rw [defect_osum g₁.fwd g₂.fwd g₁.bwd g₂.bwd hq]; exact add_mem g₁.src g₂.src,
    by rw [defect_osum g₁.bwd g₂.bwd g₁.fwd g₂.fwd hp]; exact add_mem g₁.tgt g₂.tgt⟩

theorem Fredholm.osum (h₁ : Φ.Fredholm p₁ q₁ D₁) (h₂ : Φ.Fredholm p₂ q₂ D₂)
    (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) : Φ.Fredholm (p₁ + p₂) (q₁ + q₂) (D₁ + D₂) :=
  (h₁.exists_good.choose_spec.osum h₂.exists_good.choose_spec hp hq).fredholm

/-- Additivity of the index under orthogonal sums. -/
theorem Fredholm.ind_osum (h₁ : Φ.Fredholm p₁ q₁ D₁) (h₂ : Φ.Fredholm p₂ q₂ D₂)
    (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) :
    Φ.ind (p₁ + p₂) (q₁ + q₂) (D₁ + D₂) = Φ.ind p₁ q₁ D₁ + Φ.ind p₂ q₂ D₂ := by
  obtain ⟨Q₁, g₁⟩ := h₁.exists_good
  obtain ⟨Q₂, g₂⟩ := h₂.exists_good
  rw [(g₁.osum g₂ hp hq).ind_eq, g₁.ind_eq, g₂.ind_eq,
    defect_osum g₁.fwd g₂.fwd g₁.bwd g₂.bwd hq, defect_osum g₁.bwd g₂.bwd g₁.fwd g₂.fwd hp,
    TC.tr_add g₁.src g₂.src, TC.tr_add g₁.tgt g₂.tgt]
  ring

/-- The block triangular operator `[[D₁, B], [0, D₂]]` with Fredholm diagonal blocks is
Fredholm and its index is the sum of the indices of the diagonal blocks. -/
theorem Fredholm.triangular {B : E →L[ℂ] E} (h₁ : Φ.Fredholm p₁ q₁ D₁)
    (h₂ : Φ.Fredholm p₂ q₂ D₂) (hB : Φ.Mor p₂ q₁ B) (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) :
    Φ.Fredholm (p₁ + p₂) (q₁ + q₂) (D₁ + D₂ + B) ∧
      Φ.ind (p₁ + p₂) (q₁ + q₂) (D₁ + D₂ + B) = Φ.ind p₁ q₁ D₁ + Φ.ind p₂ q₂ D₂ := by
  obtain ⟨Q₂, g₂⟩ := h₂.exists_good
  have hq' := h₁.mor.tgt.orth_symm h₂.mor.tgt hq
  have sq := h₁.mor.tgt.add h₂.mor.tgt hq
  have mD := h₁.mor.osum h₂.mor hp hq
  have mB : Φ.Mor (p₁ + p₂) (q₁ + q₂) B := hB.mono mD.src sq
    (by rw [mul_add, h₁.mor.src.orth_symm h₂.mor.src hp, h₂.mor.src.idem, zero_add])
    (by rw [add_mul, hq', h₁.mor.tgt.idem, add_zero])
  have mN := hB.mul g₂.bwd
  have mN' : Φ.Mor (q₁ + q₂) (q₁ + q₂) (B * Q₂) := mN.mono sq sq
    (by rw [mul_add, hq', h₂.mor.tgt.idem, zero_add])
    (by rw [add_mul, hq', h₁.mor.tgt.idem, add_zero])
  have nn : B * Q₂ * (B * Q₂) = 0 := mN.orth mN hq'
  have hW := mN'.inv_unipotent nn
  rw [← h₁.ind_osum h₂ hp hq]
  refine (h₁.osum h₂ hp hq).of_factor hW (mD.add mB) ?_
  have e : D₁ + D₂ + B - (q₁ + q₂ + B * Q₂) * (D₁ + D₂) = B * (p₂ - Q₂ * D₂) := by
    rw [add_mul, mD.left, mul_add (B * Q₂), mN.orth h₁.mor hq', mul_sub, hB.right, mul_assoc]
    abel
  rw [e]; exact TC.lmul hB.mem g₂.src

end Sum

end Frame

end

end GapLabelling.Oper
end
