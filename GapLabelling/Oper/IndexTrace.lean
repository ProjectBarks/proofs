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

public import GapLabelling.Oper.Amp

@[expose] public section

section
/-!
# The index lies in the range of the trace on K-theory

For projections `f`, `g` in `Mult` with `f - g` trace class, `tr (f - g)` is the index of
`g f : f → g`. This relative trace vanishes for close projections and lies in
`traceRange n μ`. The index of any Fredholm operator is such a relative trace, through the
Connes–Moscovici idempotent and the Kaplansky projection.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace IdxAlg

variable {A : Type*} [Ring A]

/-! ### The Connes–Moscovici idempotent for orthogonal `P`, `G` -/

/-- `D : P → G`, `Q : G → P` for orthogonal idempotents `P`, `G`. -/
structure CM (P G D Q : A) : Prop where
  pp : P * P = P
  gg : G * G = G
  pg : P * G = 0
  gp : G * P = 0
  dp : D * P = D
  dg : G * D = D
  qg : Q * G = Q
  qp : P * Q = Q

def cmX (D Q : A) : A := (1 - Q) * (1 + D) * (1 - Q)
def cmY (D Q : A) : A := (1 + Q) * (1 - D) * (1 + Q)

/-- The Connes–Moscovici idempotent. -/
def cm (P D Q : A) : A := cmX D Q * P * cmY D Q

variable {P G D Q : A}

theorem CM.zero_pg (h : CM P G D Q) {x y : A} (hx : x * P = x) (hy : G * y = y) : x * y = 0 := by
  rw [← hx, ← hy, mul_assoc, ← mul_assoc P, h.pg, zero_mul, mul_zero]

theorem CM.zero_gp (h : CM P G D Q) {x y : A} (hx : x * G = x) (hy : P * y = y) : x * y = 0 := by
  rw [← hx, ← hy, mul_assoc, ← mul_assoc G, h.gp, zero_mul, mul_zero]

theorem CM.dd (h : CM P G D Q) : D * D = 0 := h.zero_pg h.dp h.dg
theorem CM.qq (h : CM P G D Q) : Q * Q = 0 := h.zero_gp h.qg h.qp

theorem one_add_mul_one_sub {N : A} (hN : N * N = 0) : (1 + N) * (1 - N) = 1 := by
  rw [add_mul, mul_sub, mul_sub, hN]; noncomm_ring

theorem one_sub_mul_one_add {N : A} (hN : N * N = 0) : (1 - N) * (1 + N) = 1 := by
  rw [sub_mul, mul_add, mul_add, hN]; noncomm_ring

theorem CM.yx (h : CM P G D Q) : cmY D Q * cmX D Q = 1 := by
  have e : cmY D Q * cmX D Q =
      (1 + Q) * ((1 - D) * (((1 + Q) * (1 - Q)) * (1 + D))) * (1 - Q) := by
    simp only [cmX, cmY, mul_assoc]
  rw [e, one_add_mul_one_sub h.qq, one_mul, one_sub_mul_one_add h.dd, mul_one,
    one_add_mul_one_sub h.qq]

theorem CM.idem (h : CM P G D Q) : cm P D Q * cm P D Q = cm P D Q := by
  have e : cm P D Q * cm P D Q = cmX D Q * (P * ((cmY D Q * cmX D Q) * P)) * cmY D Q := by
    simp only [cm, mul_assoc]
  rw [e, h.yx, one_mul, h.pp, cm]

theorem CM.xp (h : CM P G D Q) : cmX D Q * P = P - Q * D + D := by
  have qp0 : Q * P = 0 := h.zero_gp h.qg h.pp
  simp only [cmX, mul_assoc, sub_mul, add_mul, mul_add, mul_sub, one_mul, qp0, h.pp, h.dp,
    sub_zero, mul_zero]
  abel

theorem CM.py (h : CM P G D Q) : P * cmY D Q = P - Q * D + (Q + (P - Q * D) * Q) := by
  have pd0 : P * D = 0 := h.zero_pg h.pp h.dg
  have e : P * cmY D Q = (P + Q) * (1 - D) * (1 + Q) := by
    rw [cmY, ← mul_assoc, ← mul_assoc, mul_add P, mul_one, h.qp]
  rw [e]
  simp only [mul_sub, sub_mul, add_mul, mul_add, mul_one, one_mul, pd0, h.qp, h.qq, zero_mul]
  abel

/-- The four blocks of the Connes–Moscovici idempotent. -/
theorem CM.expand (h : CM P G D Q) : cm P D Q - G =
    (P - Q * D) * (P - Q * D) + (P - Q * D) * (Q + (P - Q * D) * Q) + (G - D * Q) * D
      - (G - D * Q) * (G - D * Q) := by
  have e : cm P D Q = cmX D Q * P * (P * cmY D Q) := by
    rw [← mul_assoc (cmX D Q * P), mul_assoc (cmX D Q), h.pp, cm]
  have ds : D * (P - Q * D) = (G - D * Q) * D := by
    rw [mul_sub, sub_mul, h.dp, h.dg, mul_assoc]
  have dq : D * (Q + (P - Q * D) * Q) = G - (G - D * Q) * (G - D * Q) := by
    rw [mul_add, ← mul_assoc, ds]
    have dg' : ∀ x, G * (D * x) = D * x := fun x => by rw [← mul_assoc, h.dg]
    simp only [mul_assoc, mul_sub, sub_mul, h.gg, h.qg, dg']
    abel
  rw [e, h.xp, h.py, add_mul, mul_add D, ds, dq, mul_add (P - Q * D) (P - Q * D)]
  abel

theorem CM.supp (h : CM P G D Q) :
    (P + G) * cm P D Q = cm P D Q ∧ cm P D Q * (P + G) = cm P D Q := by
  have e : cm P D Q = cmX D Q * P * (P * cmY D Q) := by
    rw [← mul_assoc (cmX D Q * P), mul_assoc (cmX D Q), h.pp, cm]
  have ps : P * (P - Q * D) = P - Q * D := by rw [mul_sub, h.pp, ← mul_assoc, h.qp]
  have sp : (P - Q * D) * P = P - Q * D := by rw [sub_mul, h.pp, mul_assoc, h.dp]
  have l : (P + G) * (cmX D Q * P) = cmX D Q * P := by
    rw [h.xp, add_mul, mul_add, mul_add, ps, h.dg, h.zero_pg h.pp h.dg, h.zero_gp h.gg ps]
    abel
  have r : P * cmY D Q * (P + G) = P * cmY D Q := by
    have b : (Q + (P - Q * D) * Q) * G = Q + (P - Q * D) * Q := by
      rw [add_mul, mul_assoc, h.qg]
    rw [h.py]
    generalize Q + (P - Q * D) * Q = B at b ⊢
    rw [mul_add, add_mul, add_mul, sp, b, h.zero_pg sp h.gg, h.zero_gp b h.pp]
    abel
  rw [e]
  exact ⟨by rw [← mul_assoc, l], by rw [mul_assoc, r]⟩

/-! ### The Kaplansky projection -/

section Kap

variable [StarRing A]

def kapZ (e : A) : A := 1 + (e - star e) * (star e - e)

variable {e w : A}

theorem kapZ_mul (he : e * e = e) : kapZ e * e = e * star e * e := by
  have ee : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, he]
  have ss : star e * star e = star e := by rw [← star_mul, he]
  simp only [kapZ, add_mul, sub_mul, mul_sub, one_mul, mul_assoc, he, ss, ee]
  abel

theorem mul_kapZ (he : e * e = e) : e * kapZ e = e * star e * e := by
  have ee : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, he]
  have ss : ∀ x, star e * (star e * x) = star e * x := fun x => by
    rw [← mul_assoc, ← star_mul, he]
  have s2 : star e * star e = star e := by rw [← star_mul, he]
  simp only [kapZ, mul_add, sub_mul, mul_sub, mul_one, mul_assoc, he, ee, ss, s2]
  abel

theorem star_kapZ (e : A) : star (kapZ e) = kapZ e := by
  simp [kapZ]

theorem star_kapZ_inv (h1 : kapZ e * w = 1) : star w = w := by
  have : star w * kapZ e = 1 := by rw [← star_kapZ, ← star_mul, h1, star_one]
  calc star w = star w * (kapZ e * w) := by rw [h1, mul_one]
    _ = w := by rw [← mul_assoc, this, one_mul]

theorem kap_comm (he : e * e = e) (h1 : kapZ e * w = 1) (h2 : w * kapZ e = 1) :
    w * e = e * w := by
  calc w * e = w * e * (kapZ e * w) := by rw [h1, mul_one]
    _ = w * (kapZ e * e) * w := by
      rw [kapZ_mul he, ← mul_kapZ he]; simp only [mul_assoc]
    _ = e * w := by rw [← mul_assoc, h2, one_mul]

theorem kap_mul (he : e * e = e) (h1 : kapZ e * w = 1) (h2 : w * kapZ e = 1) :
    e * star e * w * e = e := by
  rw [mul_assoc, kap_comm he h1 h2, ← mul_assoc, ← mul_kapZ he, mul_assoc, h1, mul_one]

theorem mul_kap (he : e * e = e) : e * (e * star e * w) = e * star e * w := by
  rw [← mul_assoc, ← mul_assoc, he]

theorem star_kap (he : e * e = e) (h1 : kapZ e * w = 1) (h2 : w * kapZ e = 1) :
    star (e * star e * w) = e * star e * w := by
  have c := kap_comm he h1 h2
  have c' : star e * w = w * star e := by
    have := congrArg star c
    rwa [star_mul, star_mul, star_kapZ_inv h1] at this
  rw [star_mul, star_mul, star_star, star_kapZ_inv h1, ← mul_assoc, c, mul_assoc, ← c',
    mul_assoc]

theorem kap_idem (he : e * e = e) (h1 : kapZ e * w = 1) (h2 : w * kapZ e = 1) :
    e * star e * w * (e * star e * w) = e * star e * w := by
  rw [← mul_assoc, ← mul_assoc, kap_mul he h1 h2]

theorem kap_sub (he : e * e = e) (h1 : kapZ e * w = 1) (h2 : w * kapZ e = 1) :
    e * star e * w - e = e * star e * w * (star e - e) := by
  have : e * star e * w * star e = e * star e * w := by
    have := congrArg star (mul_kap (w := w) he)
    rwa [star_mul e, star_kap he h1 h2] at this
  rw [mul_sub, this, kap_mul he h1 h2]

end Kap


/-! ### The reflection exchanging the two ends of a partial isometry -/

section Refl

variable [StarRing A] {W : A}

def refl (W : A) : A := 1 - star W * W - W * star W + W + star W

theorem star_refl (W : A) : star (refl W) = refl W := by
  simp only [refl, star_add, star_sub, star_mul, star_star, star_one]; abel

structure PIso (W : A) : Prop where
  ww : W * W = 0
  wsw : W * (star W * W) = W

theorem PIso.ss (h : PIso W) : star W * star W = 0 := by rw [← star_mul, h.ww, star_zero]
theorem PIso.sws (h : PIso W) : star W * (W * star W) = star W := by
  have := congrArg star h.wsw
  simpa [mul_assoc] using this

theorem PIso.refl_sq (h : PIso W) : refl W * refl W = 1 := by
  have a : ∀ x, W * (W * x) = 0 := fun x => by rw [← mul_assoc, h.ww, zero_mul]
  have b : ∀ x, star W * (star W * x) = 0 := fun x => by rw [← mul_assoc, h.ss, zero_mul]
  have c : ∀ x, W * (star W * (W * x)) = W * x := fun x => by
    rw [← mul_assoc (star W), ← mul_assoc, h.wsw]
  have d : ∀ x, star W * (W * (star W * x)) = star W * x := fun x => by
    rw [← mul_assoc W, ← mul_assoc, h.sws]
  simp only [refl, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, h.ww, h.ss,
    h.wsw, h.sws, a, b, c, d, mul_zero, zero_mul]
  abel

theorem PIso.refl_mul (h : PIso W) : refl W * (star W * W) = W := by
  have a : ∀ x, W * (W * x) = 0 := fun x => by rw [← mul_assoc, h.ww, zero_mul]
  have b : ∀ x, star W * (star W * x) = 0 := fun x => by rw [← mul_assoc, h.ss, zero_mul]
  have c : ∀ x, star W * (W * (star W * x)) = star W * x := fun x => by
    rw [← mul_assoc W, ← mul_assoc, h.sws]
  simp only [refl, add_mul, sub_mul, one_mul, mul_assoc, h.wsw, a, b, c, mul_zero]
  abel

theorem PIso.mul_refl (h : PIso W) : W * refl W = W * star W := by
  have a : ∀ x, W * (W * x) = 0 := fun x => by rw [← mul_assoc, h.ww, zero_mul]
  simp only [refl, mul_add, mul_sub, mul_one, h.wsw, h.ww, a]
  abel

theorem PIso.conj (h : PIso W) : refl W * (star W * W) * refl W = W * star W := by
  rw [h.refl_mul, h.mul_refl]

theorem refl_comm {x : A} (h1 : W * x = 0) (h2 : x * W = 0) (h3 : star W * x = 0)
    (h4 : x * star W = 0) : refl W * x = x ∧ x * refl W = x := by
  constructor
  · simp [refl, add_mul, sub_mul, mul_assoc, h1, h3]
  · simp [refl, mul_add, mul_sub, ← mul_assoc, h2, h4]

end Refl

/-! ### Compression identities -/

theorem compress_defect {K F G : A} (hK : K * K = K) (hF : F * F = F) (hc : G * K = K * G) :
    K * F * K * (K * F * K) - K * F * K = -(K * ((F - G) * (1 - K)) * ((F - G) * K)) := by
  have kk : ∀ x, K * (K * x) = K * x := fun x => by rw [← mul_assoc, hK]
  have ff : ∀ x, F * (F * x) = F * x := fun x => by rw [← mul_assoc, hF]
  have gk : ∀ x, G * (K * x) = K * (G * x) := fun x => by rw [← mul_assoc, hc, mul_assoc]
  simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc, kk, ff, gk, hK, hc]
  abel

theorem compress_diff {K F G : A} (hK : K * K = K) (hc : G * K = K * G) :
    K * F * K + (1 - K) * G - F = -((1 - K) * (F - G)) - K * ((F - G) * (1 - K)) := by
  have kk : ∀ x, K * (K * x) = K * x := fun x => by rw [← mul_assoc, hK]
  simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc, kk, hK, hc]
  abel

theorem rel_defect {f g : A} (hf : f * f = f) (hg : g * g = g) :
    f - f * g * (g * f) = f * (f - g) * f := by
  have : f * g * (g * f) = f * g * f := by rw [mul_assoc, ← mul_assoc g, hg, ← mul_assoc]
  rw [this, mul_sub, sub_mul, hf, hf]

theorem rel_defect' {f g : A} (hf : f * f = f) (hg : g * g = g) :
    f - f * g * (g * f) = f * ((f - g) * (f - g)) * f := by
  rw [rel_defect hf hg]
  have ff : ∀ x, f * (f * x) = f * x := fun x => by rw [← mul_assoc, hf]
  have gg : ∀ x, g * (g * x) = g * x := fun x => by rw [← mul_assoc, hg]
  simp only [mul_sub, sub_mul, mul_assoc, hf, ff, gg]
  abel

theorem rel_sum {f g : A} (hf : f * f = f) (hg : g * g = g) :
    (f - g) * f + (f - g) * g - (f - g) = (f - g) * g - g * (f - g) := by
  simp only [sub_mul, mul_sub, hf, hg]; abel

end IdxAlg

open IdxAlg

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]
  [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

/-! ### Relative traces of pairs of projections -/

variable {f g h : E →L[ℂ] E}

theorem rel_goodPar (hf : Φ.Sub f) (hg : Φ.Sub g) (t : f - g ∈ Φ.TC) :
    Φ.GoodPar f g (g * f) (f * g) := by
  have m1 : Φ.Mor f g (g * f) := by simpa using Mor.mk' hf hg (one_mem _)
  have m2 : Φ.Mor g f (f * g) := by simpa using Mor.mk' hg hf (one_mem _)
  refine ⟨m1, m2, ?_, ?_⟩
  · rw [rel_defect hf.idem hg.idem]; exact TC.rmul (TC.lmul hf.mem t) hf.mem
  · rw [rel_defect hg.idem hf.idem, ← neg_sub f g]
    exact TC.rmul (TC.lmul hg.mem (neg_mem t)) hg.mem

theorem tr_conj_proj {A : E →L[ℂ] E} (hf : Φ.Sub f) (t : A ∈ Φ.TC) :
    Φ.tr (f * A * f) = Φ.tr (A * f) := by
  rw [mul_assoc, TC.tr_comm (TC.rmul t hf.mem) hf.mem, mul_assoc, hf.idem]

/-- The relative trace of two projections differing by a trace class element is the index
of `g f : f → g`. -/
theorem ind_rel (hf : Φ.Sub f) (hg : Φ.Sub g) (t : f - g ∈ Φ.TC) :
    Φ.ind f g (g * f) = Φ.tr (f - g) := by
  rw [(rel_goodPar hf hg t).ind_eq, rel_defect hf.idem hg.idem, rel_defect hg.idem hf.idem,
    ← neg_sub f g, tr_conj_proj hf t, tr_conj_proj hg (neg_mem t), neg_mul, tr_neg,
    sub_neg_eq_add, ← TC.tr_add (TC.rmul t hf.mem) (TC.rmul t hg.mem), ← sub_eq_zero,
    ← TC.tr_sub (add_mem (TC.rmul t hf.mem) (TC.rmul t hg.mem)) t, rel_sum hf.idem hg.idem,
    TC.tr_sub (TC.rmul t hg.mem) (TC.lmul hg.mem t), TC.tr_comm t hg.mem, sub_self]

theorem rel_add (t1 : f - g ∈ Φ.TC)
    (t2 : g - h ∈ Φ.TC) : Φ.tr (f - h) = Φ.tr (f - g) + Φ.tr (g - h) := by
  rw [← TC.tr_add t1 t2, sub_add_sub_cancel]

/-- An operator between subspaces with a left and a right inverse is invertible. -/
theorem Mor.inv_of_sides {p q D L R : E →L[ℂ] E} (hD : Φ.Mor p q D) (hL : Φ.Mor q p L)
    (hR : Φ.Mor q p R) (e1 : L * D = p) (e2 : D * R = q) : Φ.Inv p q D L := by
  have : L = R := by rw [← hL.right, ← e2, ← mul_assoc, e1, hR.left]
  exact ⟨hD, hL, e1, this ▸ e2⟩

theorem exists_inv_rel (hf : Φ.Sub f) (hg : Φ.Sub g) (hn : ‖f - g‖ < 1) :
    ∃ V, Φ.Inv f f (f * g * (g * f)) V := by
  have m1 : Φ.Mor f g (g * f) := by simpa using Mor.mk' hf hg (one_mem _)
  have m2 : Φ.Mor g f (f * g) := by simpa using Mor.mk' hg hf (one_mem _)
  refine (m2.mul m1).exists_inv_of_near ?_
  rw [rel_defect' hf.idem hg.idem]
  have b1 : ‖f * ((f - g) * (f - g)) * f‖ ≤ ‖f - g‖ * ‖f - g‖ :=
    calc _ ≤ ‖f * ((f - g) * (f - g))‖ :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf.proj.norm_le)
      _ ≤ ‖(f - g) * (f - g)‖ :=
          (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hf.proj.norm_le)
      _ ≤ _ := norm_mul_le _ _
  nlinarith [norm_nonneg (f - g)]

/-- Close projections differing by a trace class element have relative trace zero. -/
theorem rel_eq_zero_of_close (hf : Φ.Sub f) (hg : Φ.Sub g) (t : f - g ∈ Φ.TC)
    (hn : ‖f - g‖ < 1) : Φ.tr (f - g) = 0 := by
  have G := rel_goodPar hf hg t
  obtain ⟨V, hV⟩ := exists_inv_rel hf hg hn
  obtain ⟨W, hW⟩ := exists_inv_rel hg hf (by rwa [norm_sub_rev])
  rw [← ind_rel hf hg t]
  exact (G.fwd.inv_of_sides (hV.bwd.mul G.bwd) (G.bwd.mul hW.bwd)
    (by rw [mul_assoc, hV.left_inv]) (by rw [← mul_assoc, hW.right_inv])).ind_eq_zero

theorem rel_eq_of_close (hf : Φ.Sub f) (hh : Φ.Sub h) (t1 : f - h ∈ Φ.TC)
    (t2 : h - g ∈ Φ.TC) (hn : ‖f - h‖ < 1) : Φ.tr (f - g) = Φ.tr (h - g) := by
  rw [rel_add t1 t2, rel_eq_zero_of_close hf hh t1 hn, zero_add]

/-! ### Compression to a finite corner -/

theorem tc_of_cut {F : Finset ι} {A : E →L[ℂ] E} (hA : A ∈ Φ.Mult) (h : Φ.cut F * A = A) :
    A ∈ Φ.TC := by
  rw [← h]; exact TC.rmul (corner_cut F).tc hA

theorem norm_sandwich_le {K A : E →L[ℂ] E} (hK : ‖K‖ ≤ 1) : ‖K * A‖ ≤ ‖A‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hK)

/-- If `g` commutes with all cuts, the relative trace lies in `traceRange`. -/
theorem rel_mem_traceRange_of_comm (hf : Φ.Sub f) (hg : Φ.Sub g) (t : f - g ∈ Φ.TC)
    (hc : ∀ F, g * Φ.cut F = Φ.cut F * g) : Φ.tr (f - g) ∈ traceRange n μ := by
  have l := TC.loc t
  have ev1 := (tendsto_cut_mul l).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/100))
  have ev2 := (tendsto_mul_cut l).eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/100))
  obtain ⟨F, h1, h2⟩ := (ev1.and ev2).exists
  rw [dist_eq_norm] at h1 h2
  set K := Φ.cut F with hKdef
  have sK : Φ.Sub K := ⟨isStarProjection_cut F, mult_of_loc (cut_mem_loc F)⟩
  have nK : ‖K‖ ≤ 1 := norm_cut_le F
  have cK := hc F
  rw [← hKdef] at cK
  set A := f - g with hA
  have b1 : ‖(1 - K) * A‖ < 1 / 100 := by rwa [sub_mul, one_mul, norm_sub_rev]
  have b2 : ‖A * (1 - K)‖ < 1 / 100 := by rwa [mul_sub, mul_one, norm_sub_rev]
  set a := K * f * K with ha
  have ka : K * a = a := by rw [ha, mul_assoc, sK.idem']
  have ak : a * K = a := by rw [ha, mul_assoc, sK.idem]
  have sa : star a = a := by rw [ha, star_mul, star_mul, sK.adj, hf.adj, mul_assoc]
  have la : a ∈ Φ.Loc := loc_mul_mult (loc_mul_mult (cut_mem_loc F) hf.mem) sK.mem
  have na : ‖a‖ ≤ 3 / 2 := by
    have := (norm_mul_cut_le (Φ := Φ) F (K * f)).trans (norm_sandwich_le (A := f) nK)
    have := hf.proj.norm_le
    linarith
  have da : ‖a * a - a‖ ≤ 1 / 40 := by
    rw [ha, compress_defect sK.idem hf.idem cK, norm_neg, ← hA]
    have c1 := norm_sandwich_le (A := A * (1 - K)) nK
    have c2 : ‖A * K‖ ≤ 2 := by
      have := (norm_sub_le f g).trans (add_le_add hf.proj.norm_le hg.proj.norm_le)
      have := norm_mul_cut_le (Φ := Φ) F A
      linarith
    exact (norm_mul_le _ _).trans ((mul_le_mul (c1.trans b2.le) c2 (norm_nonneg _)
      (by norm_num)).trans (by norm_num))
  let S : Set (E →L[ℂ] E) := {T | T ∈ Φ.Loc ∧ K * T = T ∧ T * K = T}
  have hS : IsClosed S := isClosed_loc.inter
    ((isClosed_eq (by fun_prop) continuous_id).inter (isClosed_eq (by fun_prop) continuous_id))
  obtain ⟨c, ⟨lc, kc, ck⟩, pc, dc⟩ := exists_proj_near (S := S) hS
    (fun x hx y hy => ⟨add_mem_loc hx.1 hy.1, by rw [mul_add, hx.2.1, hy.2.1],
      by rw [add_mul, hx.2.2, hy.2.2]⟩)
    (fun x hx y hy => ⟨loc_sub hx.1 hy.1, by rw [mul_sub, hx.2.1, hy.2.1],
      by rw [sub_mul, hx.2.2, hy.2.2]⟩)
    (fun x hx y hy => ⟨loc_mul hx.1 hy.1, by rw [← mul_assoc, hx.2.1],
      by rw [mul_assoc, hy.2.2]⟩)
    norm_id_le ⟨la, ka, ak⟩ sa na da
  have sc : Φ.Sub c := ⟨pc, mult_of_loc lc⟩
  have tc := tc_of_cut sc.mem kc
  have kg : K * (K * g) = K * g := sK.idem' _
  have tkg := tc_of_cut (mul_mem sK.mem hg.mem) kg
  have skg : Φ.Sub (K * g) := ⟨sK.proj.mul hg.proj cK.symm, mul_mem sK.mem hg.mem⟩
  have sr : Φ.Sub ((1 - K) * g) :=
    ⟨sK.proj.one_sub.mul hg.proj ((Commute.one_left g).sub_left cK.symm),
      mul_mem sK.compl.mem hg.mem⟩
  have sh : Φ.Sub (c + (1 - K) * g) := sc.add sr (by
    rw [← ck, mul_assoc, ← mul_assoc K, mul_sub, mul_one, sK.idem, sub_self, zero_mul,
      mul_zero])
  have eh : c + (1 - K) * g - g = c - K * g := by rw [sub_mul, one_mul]; abel
  have th : c + (1 - K) * g - g ∈ Φ.TC := eh ▸ sub_mem tc tkg
  have tf : f - (c + (1 - K) * g) ∈ Φ.TC := by
    have := sub_mem t th
    rwa [hA, sub_sub_sub_cancel_right] at this
  have hn : ‖f - (c + (1 - K) * g)‖ < 1 := by
    have e : f - (c + (1 - K) * g) = -(c - a) + ((1 - K) * A + K * (A * (1 - K))) := by
      have := compress_diff (F := f) sK.idem cK
      rw [← hA, ← ha] at this
      rw [show (1 - K) * A + K * (A * (1 - K)) = -(a + (1 - K) * g - f) by rw [this]; abel]
      abel
    rw [e]
    have := norm_add_le (-(c - a)) ((1 - K) * A + K * (A * (1 - K)))
    have := norm_add_le ((1 - K) * A) (K * (A * (1 - K)))
    have := norm_sandwich_le (A := A * (1 - K)) nK
    rw [norm_neg] at *
    linarith
  rw [rel_eq_of_close hf sh tf th hn, eh, TC.tr_sub tc tkg]
  exact sub_mem (tr_mem_traceRange pc (TC.l2 tc)) (tr_mem_traceRange skg.proj (TC.l2 tkg))

/-! ### From idempotents to projections -/

theorem isUnit_kapZ (e : E →L[ℂ] E) : IsUnit (kapZ e) := by
  refine isUnit_of_forall_le_norm_inner_map _ (c := 1) one_pos fun x => ?_
  refine le_trans ?_ (Complex.re_le_norm _)
  have e1 : kapZ e = 1 + star (star e - e) * (star e - e) := by
    rw [kapZ, star_sub, star_star]
  rw [show (⟪kapZ e x, x⟫_ℂ).re = (⟪x, kapZ e x⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _, e1]
  change ‖x‖ ^ 2 * ((1 : NNReal) : ℝ) ≤ (⟪x, x + (star (star e - e) * (star e - e)) x⟫_ℂ).re
  rw [inner_add_right, Complex.add_re, inner_star_mul, re_inner_self, re_inner_self]
  simp

/-- The Kaplansky projection of an idempotent that differs from a projection by a trace
class element. -/
theorem exists_proj_of_idem {e : E →L[ℂ] E} (he : e * e = e) (me : e ∈ Φ.Mult)
    (hg : Φ.Sub g) (t : e - g ∈ Φ.TC) :
    ∃ f, Φ.Sub f ∧ f - g ∈ Φ.TC ∧ Φ.tr (f - g) = Φ.tr (e - g) ∧ e * f = f := by
  obtain ⟨u, hu⟩ := isUnit_kapZ e
  set w : E →L[ℂ] E := ↑u⁻¹
  have h1 : kapZ e * w = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : w * kapZ e = 1 := by rw [← hu]; exact u.inv_mul
  have mz : kapZ e ∈ Φ.Mult :=
    add_mem (one_mem _) (mul_mem (sub_mem me (star_mem me)) (sub_mem (star_mem me) me))
  have mf : e * star e * w ∈ Φ.Mult :=
    mul_mem (mul_mem me (star_mem me)) (mem_mult_of_inv mz h1 h2)
  have t' : star e - e ∈ Φ.TC := by
    have := sub_mem (TC.adj t) t
    rwa [star_sub, hg.adj, sub_sub_sub_cancel_right] at this
  have td : e * star e * w - e ∈ Φ.TC := by
    rw [kap_sub he h1 h2]; exact TC.lmul mf t'
  have t0 : Φ.tr (e * star e * w - e) = 0 := by
    have a1 : e * (e * star e * w - e) = e * star e * w - e := by rw [mul_sub, mul_kap he, he]
    have a2 : (e * star e * w - e) * e = 0 := by rw [sub_mul, kap_mul he h1 h2, he, sub_self]
    rw [← a1, TC.tr_comm td me, a2, tr_zero]
  refine ⟨_, ⟨⟨kap_idem he h1 h2, star_kap he h1 h2⟩, mf⟩, ?_, ?_, mul_kap he⟩
  · rw [← sub_add_sub_cancel _ e]; exact add_mem td t
  · rw [rel_add td t, t0, zero_add]

/-- Conjugation by a symmetry preserves relative traces. -/
theorem rel_conj {U : E →L[ℂ] E} (mU : U ∈ Φ.Mult) (sU : star U = U) (uU : U * U = 1)
    (hf : Φ.Sub f) (hg : Φ.Sub g) (t : f - g ∈ Φ.TC) :
    Φ.Sub (U * f * U) ∧ Φ.Sub (U * g * U) ∧ U * f * U - U * g * U ∈ Φ.TC ∧
      Φ.tr (U * f * U - U * g * U) = Φ.tr (f - g) := by
  have cj : ∀ x, Φ.Sub x → Φ.Sub (U * x * U) := fun x hx =>
    ⟨⟨by change _ * _ = _; rw [← mul_assoc, ← mul_assoc, mul_assoc _ U U, uU, mul_one,
        mul_assoc U, hx.idem],
      by change star _ = _; rw [star_mul, star_mul, sU, hx.adj, mul_assoc]⟩,
      mul_mem (mul_mem mU hx.mem) mU⟩
  rw [← sub_mul, ← mul_sub]
  refine ⟨cj f hf, cj g hg, TC.rmul (TC.lmul mU t) mU, ?_⟩
  rw [mul_assoc, TC.tr_comm (TC.rmul t mU) mU, mul_assoc, uU, mul_one]

/-! ### The Connes–Moscovici idempotent -/

theorem tr_offdiag {P A : E →L[ℂ] E} (mP : P ∈ Φ.Mult) (t : A ∈ Φ.TC) (h1 : P * A = A)
    (h2 : A * P = 0) : Φ.tr A = 0 := by
  rw [← h1, TC.tr_comm t mP, h2, tr_zero]

theorem cm_spec {p q D Q : E →L[ℂ] E} (G : Φ.GoodPar p q D Q) (hpq : p * q = 0) :
    CM p q D Q :=
  ⟨G.fwd.src.idem, G.fwd.tgt.idem, hpq, G.fwd.src.orth_symm G.fwd.tgt hpq, G.fwd.right,
    G.fwd.left, G.bwd.right, G.bwd.left⟩

theorem cm_mem {p q D Q : E →L[ℂ] E} (G : Φ.GoodPar p q D Q) : cm p D Q ∈ Φ.Mult := by
  have mD := G.fwd.mem
  have mQ := G.bwd.mem
  have o : (1 : E →L[ℂ] E) ∈ Φ.Mult := one_mem _
  exact mul_mem (mul_mem (mul_mem (mul_mem (sub_mem o mQ) (add_mem o mD)) (sub_mem o mQ))
    G.fwd.src.mem) (mul_mem (mul_mem (add_mem o mQ) (sub_mem o mD)) (add_mem o mQ))

theorem cm_trace {p q D Q : E →L[ℂ] E} (G : Φ.GoodPar p q D Q) (hpq : p * q = 0) :
    cm p D Q - q ∈ Φ.TC ∧ Φ.tr (cm p D Q - q) = Φ.ind p q D := by
  have c := cm_spec G hpq
  have m0 := G.fwd.src.id.sub (G.bwd.mul G.fwd)
  have m1 := G.fwd.tgt.id.sub (G.fwd.mul G.bwd)
  have mb := G.bwd.add (m0.mul G.bwd)
  have ta := TC.rmul G.src m0.mem
  have tb := TC.rmul G.src mb.mem
  have tc := TC.rmul G.tgt G.fwd.mem
  have td := TC.rmul G.tgt m1.mem
  rw [c.expand]
  refine ⟨sub_mem (add_mem (add_mem ta tb) tc) td, ?_⟩
  rw [TC.tr_sub (add_mem (add_mem ta tb) tc) td, TC.tr_add (add_mem ta tb) tc, TC.tr_add ta tb,
    tr_offdiag G.fwd.src.mem tb (m0.mul mb).left (c.zero_gp (m0.mul mb).right c.pp),
    tr_offdiag G.fwd.tgt.mem tc (m1.mul G.fwd).left (c.zero_pg (m1.mul G.fwd).right c.gg),
    G.parametrix.ind_eq two_pos (TC.pow G.src two_pos) (TC.pow G.tgt two_pos), idx, pow_two,
    pow_two]
  ring

/-! ### Normalization of the reference projection -/

/-- `x` is orthogonal to both ends of `W`. -/
def Orth (W x : E →L[ℂ] E) : Prop := W * x = 0 ∧ x * W = 0 ∧ star W * x = 0 ∧ x * star W = 0

theorem Orth.of_supp {W M x : E →L[ℂ] E} (h : Orth W M) (h1 : M * x = x) (h2 : x * M = x) :
    Orth W x :=
  ⟨by rw [← h1, ← mul_assoc, h.1, zero_mul], by rw [← h2, mul_assoc, h.2.1, mul_zero],
    by rw [← h1, ← mul_assoc, h.2.2.1, zero_mul], by rw [← h2, mul_assoc, h.2.2.2, mul_zero]⟩

theorem Orth.conj {W x : E →L[ℂ] E} (h : Orth W x) : refl W * x * refl W = x := by
  rw [(refl_comm h.1 h.2.1 h.2.2.1 h.2.2.2).1, (refl_comm h.1 h.2.1 h.2.2.1 h.2.2.2).2]

theorem Orth.left {W x : E →L[ℂ] E} (h : Orth W x) : x * (star W * W) = 0 := by
  rw [← mul_assoc, h.2.2.2, zero_mul]

/-- If adding the source of a partial isometry `W` orthogonal to `f` and `g` and exchanging
its ends turns `g` into a projection commuting with cuts, the relative trace lies in
`traceRange`. -/
theorem rel_mem_traceRange_of_piso {W : E →L[ℂ] E} (hf : Φ.Sub f) (hg : Φ.Sub g)
    (t : f - g ∈ Φ.TC) (mW : W ∈ Φ.Mult) (hW : PIso W) (of : Orth W f) (og : Orth W g)
    (hc : ∀ F, (g + W * star W) * Φ.cut F = Φ.cut F * (g + W * star W)) :
    Φ.tr (f - g) ∈ traceRange n μ := by
  have sc : Φ.Sub (star W * W) :=
    ⟨⟨by change _ * _ = _; rw [mul_assoc, hW.wsw], by change star _ = _; simp⟩,
      mul_mem (star_mem mW) mW⟩
  have e : f + star W * W - (g + star W * W) = f - g := by abel
  have mU : refl W ∈ Φ.Mult :=
    add_mem (add_mem (sub_mem (sub_mem (one_mem _) sc.mem) (mul_mem mW (star_mem mW))) mW)
      (star_mem mW)
  obtain ⟨s1, s2, t', e'⟩ := rel_conj mU (star_refl W) hW.refl_sq (hf.add sc of.left)
    (hg.add sc og.left) (e ▸ t)
  rw [e] at e'
  rw [← e']
  refine rel_mem_traceRange_of_comm s1 s2 t' ?_
  rwa [mul_add, add_mul, og.conj, hW.conj]

/-! ### The main theorem -/

/-- The index of a Fredholm operator between orthogonal subspaces. -/
theorem GoodPar.ind_mem_of_piso {p q D Q W : E →L[ℂ] E} (G : Φ.GoodPar p q D Q)
    (hpq : p * q = 0) (mW : W ∈ Φ.Mult) (hW : PIso W) (o : Orth W (p + q))
    (hc : ∀ F, (q + W * star W) * Φ.cut F = Φ.cut F * (q + W * star W)) :
    Φ.ind p q D ∈ traceRange n μ := by
  have c := cm_spec G hpq
  obtain ⟨t, et⟩ := cm_trace G hpq
  have oq : Orth W q := o.of_supp (by rw [add_mul, hpq, c.gg, zero_add])
    (by rw [mul_add, c.gp, c.gg, zero_add])
  obtain ⟨f, sf, tf, ef, hef⟩ := exists_proj_of_idem c.idem (cm_mem G) G.fwd.tgt t
  have sM := G.fwd.src.add G.fwd.tgt hpq
  have f1 : (p + q) * f = f := by rw [← hef, ← mul_assoc, c.supp.1]
  have f2 : f * (p + q) = f := by rw [← sf.adj, ← sM.adj, ← star_mul, f1]
  rw [← et, ← ef]
  exact rel_mem_traceRange_of_piso sf G.fwd.tgt tf mW hW (o.of_supp f1 f2) oq hc

theorem diagOp_three (a b c : E →L[ℂ] E) :
    diagOp ![a, b, c] = slot 0 0 a + slot 1 1 b + slot 2 2 c := by
  simp [diagOp, Fin.sum_univ_three]

/-- The measured index of a Fredholm operator lies in `traceRange n μ`. -/
theorem Fredholm.ind_mem_traceRange {p q D : E →L[ℂ] E} (h : Φ.Fredholm p q D) :
    Φ.ind p q D ∈ traceRange n μ := by
  obtain ⟨Q, G⟩ := h.exists_good
  have hq := G.fwd.tgt
  have hr := hq.compl
  have qr : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.idem, sub_self]
  have rq : (1 - q) * q = 0 := hq.orth_symm hr qr
  rw [← h.ind_slot (1 : Fin 3) 0]
  refine (G.inSlot (1 : Fin 3) 0).ind_mem_of_piso (W := slot 1 2 (1 - q))
    (slot_mul_slot_ne _ _ (by decide) _ _) (slot_mem_mult _ _ hr.mem) ⟨?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    fun F => ?_
  · exact slot_mul_slot_ne _ _ (by decide) _ _
  · rw [star_slot, hr.adj, slot_mul_slot, slot_mul_slot, hr.idem, hr.idem]
  · rw [mul_add, slot_mul_slot_ne _ _ (by decide), slot_mul_slot_ne _ _ (by decide), add_zero]
  · rw [add_mul, slot_mul_slot_ne _ _ (by decide), slot_mul_slot, qr, slot_zero, add_zero]
  · rw [star_slot, hr.adj, mul_add, slot_mul_slot_ne _ _ (by decide), slot_mul_slot, rq,
      slot_zero, add_zero]
  · rw [star_slot, add_mul, slot_mul_slot_ne _ _ (by decide), slot_mul_slot_ne _ _ (by decide),
      add_zero]
  · rw [star_slot, hr.adj, slot_mul_slot, hr.idem, ← slot_add, add_sub_cancel]
    have := diagOp_comm_cut (Φ := Φ) (f := ![(0 : E →L[ℂ] E), 1, 0]) (fun i F => by
      fin_cases i <;> simp) F
    simp only [diagOp_three, slot_zero, zero_add, add_zero] at this
    exact this

end Frame

end

end GapLabelling.Oper
end
