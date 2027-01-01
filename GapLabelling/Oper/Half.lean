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

public import GapLabelling.Oper.Zig
public import GapLabelling.Oper.Cone
public import GapLabelling.Oper.Halving
public import GapLabelling.Oper.IndexTrace

@[expose] public section

section
/-!
# Half the Euler characteristic through a double complex
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap Pert IdxAlg
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- `p` is the range projection of `e`, algebraically. -/
def Rng {R : Type*} [Ring R] (e p : R) : Prop := e * p = p ∧ p * e = e

namespace Rng
variable {R : Type*} [Ring R] {e p : R}

theorem into (h : Rng e p) {x : R} (hx : e * x = x) : p * x = x := by
  rw [← hx, ← mul_assoc, h.2]

theorem out' (h : Rng e p) {y : R} (hy : e * y = y) (x : R) : x * (p * y) = x * y := by
  rw [h.into hy]


end Rng

/-- Replace the spaces of the finite complex by idempotents with the same ranges. -/
def mvC {R : Type*} [Ring R] (Z : Dbl R) (C : Fin 3 → R) : Dbl R :=
  { Z with
    c := C
    b := fun i => C i.succ * (Z.b i * C i.castSucc)
    inc := fun i => Z.inc i * C i
    pr := fun i => C i * Z.pr i }

section
variable {R : Type*} [Ring R] {Z : Dbl R} {C : Fin 3 → R}

theorem mvC_ok (hZ : Z.Ok) (hC : ∀ i, Rng (Z.c i) (C i)) (iC : ∀ i, C i * C i = C i) :
    (mvC Z C).Ok := by
  have iC' : ∀ i x, C i * (C i * x) = C i * x := fun i x => by rw [← mul_assoc, iC]
  have o : ∀ i y, Z.c i * y = y → ∀ x z, x * (C i * (y * z)) = x * (y * z) :=
    fun i y hy x z => (hC i).out' (by rw [← mul_assoc, hy]) x
  have b0 : Z.c 1 * Z.b 0 = Z.b 0 := (hZ.b_maps 0).2
  exact {
    k_idem := hZ.k_idem
    s_idem := hZ.s_idem
    c_idem := iC
    dk_maps := hZ.dk_maps
    d_maps := hZ.d_maps
    r_maps := hZ.r_maps
    e_maps := hZ.e_maps
    hr_maps := hZ.hr_maps
    he_maps := hZ.he_maps
    b_maps := fun i => ⟨by simp only [mvC, mul_assoc, iC], iC' _ _⟩
    inc_maps := fun i => ⟨by simp only [mvC, mul_assoc, iC], by simp only [mvC, ← mul_assoc, (hZ.inc_maps i).2]⟩
    pr_maps := fun i => ⟨by simp only [mvC, mul_assoc, (hZ.pr_maps i).1], iC' _ _⟩
    h_maps := hZ.h_maps
    dk_sq := hZ.dk_sq
    d_sq := hZ.d_sq
    e_sq := hZ.e_sq
    e_r := hZ.e_r
    b_sq := show C 2 * (Z.b 1 * C 1) * (C 1 * (Z.b 0 * C 0)) = 0 by
      simp only [mul_assoc, iC', o 1 _ b0]
      rw [← mul_assoc (Z.b 1), hZ.b_sq, zero_mul, mul_zero]
    r_comm := hZ.r_comm
    e_comm := hZ.e_comm
    inc_comm := fun i => by
      change Z.e i 0 * (Z.inc i.castSucc * C i.castSucc) =
        Z.inc i.succ * C i.succ * (C i.succ * (Z.b i * C i.castSucc))
      rw [mul_assoc (Z.inc i.succ), iC', o _ _ (hZ.b_maps i).2, ← mul_assoc, ← mul_assoc,
        hZ.inc_comm]
    inc_d := fun i => by simp only [mvC, ← mul_assoc, hZ.inc_d, zero_mul]
    row_k := hZ.row_k
    row_0 := hZ.row_0
    row_1 := hZ.row_1
    row_2 := hZ.row_2
    col_c := fun i => by
      simp only [mvC, mul_assoc, ← mul_assoc (Z.pr i), hZ.col_c, (hC i).1, iC]
    col_0 := fun i => by
      simp only [mvC, mul_assoc, (hC i).out' (hZ.pr_maps i).2, hZ.col_0]
    col_1 := hZ.col_1
    col_2 := hZ.col_2
  }

theorem mvC_in {B : Subring R} (hB : Z.In B) (mC : ∀ i, C i ∈ B) : (mvC Z C).In B :=
  { hB with
    c := mC
    b := fun i => mul_mem (mC _) (mul_mem (hB.b i) (mC _))
    inc := fun i => mul_mem (hB.inc i) (mC _)
    pr := fun i => mul_mem (mC _) (hB.pr i) }

end

section Ex
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem ap_h2 {A B C D P : E →L[ℂ] E} (h : A * B + C * D = P) (x : E) :
    A (B x) + C (D x) = P x := congrArg (fun T : E →L[ℂ] E => T x) h

theorem ap_h3 {A B C D F G P : E →L[ℂ] E} (h : A * B + C * D + F * G = P) (x : E) :
    A (B x) + C (D x) + F (G x) = P x := congrArg (fun T : E →L[ℂ] E => T x) h

theorem ap_fix {e x : E →L[ℂ] E} (hx : e * x = x) (v : E) : e (x v) = x v := by
  rw [← mul_ap, hx]

theorem neg_sub_eq {x y z : E} (h : y + x = z) : -x - y = -z := by rw [← h]; abel

theorem ap_c {A B C D : E →L[ℂ] E} (h : A * B = C * D) (x : E) : A (B x) = C (D x) :=
  congrArg (fun T : E →L[ℂ] E => T x) h

variable {k c : Fin 3 → E →L[ℂ] E} {a b : Fin 2 → E →L[ℂ] E} {B : Subring (E →L[ℂ] E)}
  (H : HE3 k a c b B)
include H

theorem he_ex0 {c₀ : E} (hc : c 0 c₀ = c₀) (h1 : H.f 0 c₀ = 0) (h2 : b 0 c₀ = 0) : c₀ = 0 := by
  have := ap_h2 H.r0 c₀
  rw [h1, h2, map_zero, map_zero, add_zero, hc] at this
  exact this.symm

theorem he_ex1 {k₀ c₁ : E} (hk : k 0 k₀ = k₀) (hc : c 1 c₁ = c₁)
    (h1 : a 0 k₀ + H.f 1 c₁ = 0) (h2 : b 1 c₁ = 0) :
    ∃ c₀, H.f 0 c₀ = k₀ ∧ -b 0 c₀ = c₁ := by
  have e1 := eq_neg_of_add_eq_zero_left h1
  have f0 := ap_c (H.cf 0)
  have g0 := ap_c (H.cg 0)
  change ∀ x, a 0 (H.f 0 x) = H.f 1 (b 0 x) at f0
  change ∀ x, b 0 (H.g 0 x) = H.g 1 (a 0 x) at g0
  have r1 := ap_h3 H.r1 c₁
  rw [h2, map_zero, add_zero, hc] at r1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = H.g 0 k₀ - H.v 0 c₁ := ⟨_, rfl⟩
  have hb : b 0 c₀ = -c₁ := by
    rw [hc₀, map_sub, g0, e1, map_neg]; exact neg_sub_eq r1
  obtain ⟨z, hz⟩ : ∃ z, z = H.f 0 c₀ - k₀ := ⟨_, rfl⟩
  have ha : a 0 z = 0 := by rw [hz, map_sub, f0, hb, map_neg, e1, sub_self]
  have lz := ap_h2 H.l0 z
  have kz : k 0 z = z := by
    rw [hz, map_sub, hk, ← mul_ap, (H.mf 0).2]
  rw [ha, map_zero, zero_add, kz] at lz
  refine ⟨c₀ - H.g 0 z, ?_, ?_⟩
  · rw [map_sub, lz, hz, sub_sub_cancel]
  · rw [map_sub, hb, g0, ha, map_zero, sub_zero, neg_neg]

theorem he_ex2 (ma : k 1 * a 0 = a 0) (aa : a 1 * a 0 = 0) {k₁ c₂ : E} (hk : k 1 k₁ = k₁)
    (hc : c 2 c₂ = c₂) (h1 : a 1 k₁ + H.f 2 c₂ = 0) :
    ∃ k₀ c₁, a 0 k₀ + H.f 1 c₁ = k₁ ∧ -b 1 c₁ = c₂ := by
  have e1 := eq_neg_of_add_eq_zero_left h1
  have f1 := ap_c (H.cf 1)
  have g1 := ap_c (H.cg 1)
  change ∀ x, a 1 (H.f 1 x) = H.f 2 (b 1 x) at f1
  change ∀ x, b 1 (H.g 1 x) = H.g 2 (a 1 x) at g1
  have r2 := ap_h2 H.r2 c₂
  rw [hc] at r2
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = H.g 1 k₁ - H.v 1 c₂ := ⟨_, rfl⟩
  have hb : b 1 c₁ = -c₂ := by
    rw [hc₁, map_sub, g1, e1, map_neg]; exact neg_sub_eq r2
  obtain ⟨z, hz⟩ : ∃ z, z = a 0 (H.u 0 k₁) + H.f 1 c₁ - k₁ := ⟨_, rfl⟩
  have ha : a 1 z = 0 := by
    rw [hz, map_sub, map_add, ← mul_ap (a 1), aa, f1, hb, map_neg, e1]; simp
  have kz : k 1 z = z := by
    rw [hz, map_sub, map_add, hk, ap_fix ma, ap_fix (H.mf 1).2]
  have lz := ap_h3 H.l1 z
  rw [ha, map_zero, add_zero, kz] at lz
  refine ⟨H.u 0 k₁ - H.u 0 z, c₁ - H.g 1 z, ?_, ?_⟩
  · rw [map_sub (a 0), map_sub (H.f 1), sub_add_sub_comm, lz, hz, sub_sub_cancel]
  · rw [map_sub, hb, g1, ha, map_zero, sub_zero, neg_neg]

theorem he_ex3 {k₂ : E} (hk : k 2 k₂ = k₂) : ∃ k₁ c₂, a 1 k₁ + H.f 2 c₂ = k₂ :=
  ⟨_, _, (ap_h2 H.l2 k₂).trans hk⟩

end Ex

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]
  [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

/-- The orthogonal projection onto the range of an idempotent. -/
theorem exists_rangeProj {e : E →L[ℂ] E} (he : e * e = e) (me : e ∈ Φ.Mult) :
    ∃ f, Φ.Sub f ∧ Rng e f := by
  obtain ⟨u, hu⟩ := isUnit_kapZ e
  set w : E →L[ℂ] E := ↑u⁻¹
  have h1 : kapZ e * w = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : w * kapZ e = 1 := by rw [← hu]; exact u.inv_mul
  have mz : kapZ e ∈ Φ.Mult :=
    add_mem (one_mem _) (mul_mem (sub_mem me (star_mem me)) (sub_mem (star_mem me) me))
  exact ⟨_, ⟨⟨kap_idem he h1 h2, star_kap he h1 h2⟩,
    mul_mem (mul_mem me (star_mem me)) (mem_mult_of_inv mz h1 h2)⟩, mul_kap he,
    kap_mul he h1 h2⟩

theorem Sub.op_eq {e f : E →L[ℂ] E} (hf : Φ.Sub f) (h : Rng e f)
    (c : AntiInv E) (hc : c.op e = e) : c.op f = f := by
  have g : Rng e (c.op f) := ⟨by rw [← hc, ← c.op_mul, h.1], by rw [← hc, ← c.op_mul, h.2]⟩
  have := congrArg star (h.into g.1)
  rwa [star_mul, ← c.op_star, hf.adj, g.into h.1, eq_comm] at this

theorem Sub.tc_rng {e f : E →L[ℂ] E} (hf : Φ.Sub f) (h : Rng e f)
    (t : e ∈ Φ.TC) : f ∈ Φ.TC ∧ Φ.tr f = Φ.tr e :=
  ⟨h.1 ▸ TC.rmul t hf.mem, by rw [← h.1, ← TC.tr_comm t hf.mem, h.2]⟩

theorem mor_of_mp {p q x : E →L[ℂ] E} (hp : Φ.Sub p) (hq : Φ.Sub q) (hx : Mp p q x)
    (mx : x ∈ Φ.Mult) : Φ.Mor p q x := ⟨hp, hq, mx, hx.1, hx.2⟩

/-- A homotopy equivalence with a trace class complex computes the index. -/
theorem ind_of_he3 {c : Fin 3 → E →L[ℂ] E} {b : Fin 2 → E →L[ℂ] E} (K : Φ.Cplx3)
    (sc : ∀ i, Φ.Sub (c i)) (tc : ∀ i, c i ∈ Φ.TC)
    (mb : ∀ i, Mp (c i.castSucc) (c i.succ) (b i)) (bb : ∀ i, b i ∈ Φ.Mult)
    (bsq : b 1 * b 0 = 0)
    (H : HE3 ![K.s₀, K.s₁, K.s₂] ![K.d₀, K.d₁] c b Φ.Mult.toSubring) :
    (Φ.amp ConeIdx).Fredholm K.even K.odd K.fold ∧
      (Φ.amp ConeIdx).ind K.even K.odd K.fold = Φ.tr (c 0) - Φ.tr (c 1) + Φ.tr (c 2) :=
  let D : Φ.Cplx3 := ⟨c 0, c 1, c 2, b 0, b 1, mor_of_mp (sc 0) (sc 1) (mb 0) (bb 0),
    mor_of_mp (sc 1) (sc 2) (mb 1) (bb 1), bsq⟩
  let f : ChainMap3 D K := ⟨H.f 0, H.f 1, H.f 2, mor_of_mp (sc 0) K.mor₀.src (H.mf 0) (H.mem 0),
    mor_of_mp (sc 1) K.mor₀.tgt (H.mf 1) (H.mem 1),
    mor_of_mp (sc 2) K.mor₁.tgt (H.mf 2) (H.mem 2), H.cf 0, H.cf 1⟩
  f.ind_fold ⟨tc 0, tc 1, tc 2⟩ ⟨fun _ => he_ex0 H, fun _ _ => he_ex1 H,
    fun _ _ => he_ex2 H K.mor₀.left K.comp, fun _ => he_ex3 H⟩

/-! ### Halving -/

/-- The complex structure `(u, v) ↦ (v, -u)` on two copies of `P`. -/
def rot (P : E →L[ℂ] E) : ConeOp E := slot 0 2 P - slot 2 0 P

theorem rot_vec6 (P : E →L[ℂ] E) (a b c d e g : E) :
    rot P (vec6 a b c d e g) = vec6 (P c) 0 (-P a) 0 0 0 := by
  simp [rot, slot_apply, incl6_0, incl6_2, sub_eq_add_neg]

theorem even_vec6' (P : E →L[ℂ] E) (a b c d e g : E) :
    (slot 0 0 P + slot 2 2 P : ConeOp E) (vec6 a b c d e g) = vec6 (P a) 0 (P c) 0 0 0 := by
  simp [slot_apply, incl6_0, incl6_2]

theorem fold_vec6 (A B : E →L[ℂ] E) (a b c d e g : E) :
    (slot 1 0 A + slot 1 2 B : ConeOp E) (vec6 a b c d e g) = vec6 0 (A a + B c) 0 0 0 0 := by
  simp [slot_apply, incl6_1]

theorem odd_vec6' (A : E →L[ℂ] E) (a b c d e g : E) :
    (slot 1 1 A : ConeOp E) (vec6 a b c d e g) = vec6 0 (A b) 0 0 0 0 := by
  simp [slot_apply, incl6_1]

theorem cstr_rot {P : E →L[ℂ] E} (hP : Φ.Sub P) :
    (Φ.amp ConeIdx).CStr (slot 0 0 P + slot 2 2 P) (rot P) := by
  have s := (hP.inSlot (0 : ConeIdx)).add (hP.inSlot 2) (slot_mul_slot_ne _ _ (by decide) _ _)
  have pp : ∀ x, P (P x) = P x := ap_fix hP.idem
  refine ⟨⟨s, s, sub_mem (slot_mem_mult _ _ hP.mem) (slot_mem_mult _ _ hP.mem), ?_, ?_⟩, ?_, ?_⟩
  · refine ext6 fun a b c d e g => ?_
    simp only [mul_ap, rot_vec6, even_vec6', pp, map_neg, neg_apply, vec6_neg, neg_zero]
  · refine ext6 fun a b c d e g => ?_
    simp only [mul_ap, rot_vec6, even_vec6', pp, map_neg, neg_apply, vec6_neg, neg_zero]
  · refine ext6 fun a b c d e g => ?_
    simp only [mul_ap, rot_vec6, even_vec6', pp, map_neg, neg_apply, vec6_neg, neg_zero]
  · rw [rot, star_sub, star_slot, star_slot, hP.adj, neg_sub]

/-- Halving the index of the folded de Rham operator. -/
theorem half_of_fold {P w a j : E →L[ℂ] E} (ma : Φ.Mor P w a) (cj : Φ.CStr w j)
    (c : AntiInv E)
    (hV : ∀ i x, c.toFun (Φ.V i x) = Φ.V i (lpConj.toFun x))
    (cP : c.op P = P) (cw : c.op w = w) (ca : c.op a = a) (cjj : c.op j = j)
    (fr : (Φ.amp ConeIdx).Fredholm (slot 0 0 P + slot 2 2 P : ConeOp E) (slot 1 1 w)
      (slot 1 0 a + star (slot 2 1 (star a * j)))) :
    (Φ.amp ConeIdx).ind (slot 0 0 P + slot 2 2 P : ConeOp E) (slot 1 1 w)
      (slot 1 0 a + star (slot 2 1 (star a * j))) / 2 ∈ traceRange n μ := by
  have ef : (slot 1 0 a + star (slot 2 1 (star a * j)) : ConeOp E) =
      slot 1 0 a + slot 1 2 (-(j * a)) := by
    rw [star_slot, star_mul, star_star, cj.adj, neg_mul]
  rw [ef] at fr ⊢
  have c1 : (Φ.amp ConeIdx).CStr (slot 1 1 w) (slot 1 1 j) :=
    ⟨cj.mor.inSlot 1 1, by rw [slot_mul_slot, cj.sq, slot_neg],
      by rw [star_slot, cj.adj, slot_neg]⟩
  have jj : ∀ x, j (j (a x)) = -a x := fun x => by
    rw [← mul_ap, cj.sq, neg_apply, ma.apply_tgt]
  have hJ : (slot 1 1 j : ConeOp E) * (slot 1 0 a + slot 1 2 (-(j * a))) =
      (slot 1 0 a + slot 1 2 (-(j * a))) * rot P := by
    refine ext6 fun u v x d e g => ?_
    simp only [mul_ap, rot_vec6, fold_vec6, odd_vec6', neg_apply, map_add, map_neg, jj,
      ma.apply_src, neg_neg]
    rw [add_comm]
  let C : (Φ.amp ConeIdx).Conj := Conj.of_V (c.pi ConeIdx) fun i x => by
    rw [amp_V, amp_V, AntiInv.pi_incl, hV]
  have hC : ∀ (i k : ConeIdx) T, C.op (slot i k T) = slot i k (c.op T) := c.pi_op_slot
  obtain ⟨fr', i'⟩ := fr.halving_of_eq (cstr_rot ma.src) c1 hJ C
    (by simp only [AntiInv.op_add, hC, AntiInv.op_neg, AntiInv.op_mul, ca, cjj])
    (by simp only [rot, AntiInv.op_sub, hC, cP]) (by rw [hC, cjj])
    (by simp only [AntiInv.op_add, hC, cP]) (by rw [hC, cw])
  rw [← i']
  exact fr'.ind_mem_traceRange

/-- Half the Euler characteristic of the finite complex of a double complex resolving a
de Rham complex with complex structure is a trace. -/
theorem half_euler (Z : Dbl (E →L[ℂ] E)) (hZ : Z.Ok) (hB : Z.In Φ.Mult.toSubring)
    (tc : ∀ i, Z.c i ∈ Φ.TC) {P w a j : E →L[ℂ] E} (ma : Φ.Mor P w a) (cj : Φ.CStr w j)
    (gr : star a * j * a = 0) (c : AntiInv E)
    (hV : ∀ i x, c.toFun (Φ.V i x) = Φ.V i (lpConj.toFun x))
    (cP : c.op P = P) (cw : c.op w = w) (ca : c.op a = a) (cjj : c.op j = j)
    (hk : Z.k = ![P, w, P]) (hd : Z.dk = ![a, star a * j]) :
    (Φ.tr (Z.c 0) - Φ.tr (Z.c 1) + Φ.tr (Z.c 2)) / 2 ∈ traceRange n μ := by
  choose C sC hC using fun i => exists_rangeProj (hZ.c_idem i) (hB.c i)
  have ok := mvC_ok hZ hC fun i => (sC i).idem
  have mem := mvC_in hB fun i => (sC i).mem
  obtain ⟨H⟩ := (mvC Z C).he3 ok mem
  let K : Φ.Cplx3 := ⟨P, w, P, a, star a * j, ma, ma.adj.mul cj.mor, gr⟩
  have H' : HE3 ![K.s₀, K.s₁, K.s₂] ![K.d₀, K.d₁] C (mvC Z C).b Φ.Mult.toSubring := by
    have : HE3 Z.k Z.dk C (mvC Z C).b Φ.Mult.toSubring := H
    rwa [hk, hd] at this
  obtain ⟨fr, i⟩ := ind_of_he3 K sC (fun i => ((sC i).tc_rng (hC i) (tc i)).1) ok.b_maps
    mem.b ok.b_sq H'
  have := half_of_fold ma cj c hV cP cw ca cjj fr
  change (Φ.amp ConeIdx).ind (slot 0 0 P + slot 2 2 P : ConeOp E) (slot 1 1 w)
      (slot 1 0 a + star (slot 2 1 (star a * j))) = _ at i
  rwa [i, ((sC 0).tc_rng (hC 0) (tc 0)).2, ((sC 1).tc_rng (hC 1) (tc 1)).2,
    ((sC 2).tc_rng (hC 2) (tc 2)).2] at this

end Frame

end

end GapLabelling.Oper
end
