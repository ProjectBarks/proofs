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

public import GapLabelling.Shared.Ops

@[expose] public section

section
/-!
# The ladder

Let `x` and `y` be independent vectors on the lines of family `i`. The triangle with corners
`g`, `g + a`, `g + a + b` is crossed by the line of family `i` through `p` either not at all
or in exactly two sides, one going up and one going down. For each such `g` in a fixed slab
of a second family we join the path systems attached to these two sides by a quadrilateral
split into two triangles. The upward side is traversed along `y`, the downward side along `-y`.
-/

noncomputable section

namespace GapLabelling.Sobolev

open GapLabelling.Shared GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Ladder

set_option linter.style.openClassical false

open Classical

/-! ### Preliminaries -/

lemma indep_iff {x y : Lam} : Indep x y ↔ ∀ m n : ℤ, zs m x + zs n y = 0 → m = 0 ∧ n = 0 :=
  Iff.rfl

lemma ne_zero_of_indep {x y : Lam} (h : Indep x y) : x ≠ 0 := by
  rintro rfl
  simpa using indep_iff.1 h 1 0 (by simp)

lemma isPath_of {i : Fin 9} {x y v : Lam} (hx : ell i x = 0) (hy : ell i y = 0)
    (hxy : Indep x y) (hv : ell i v ≠ 0) : IsPath x v y := by
  have hv' : eta i v ≠ 0 := mt eta_eq_zero.1 hv
  refine ⟨⟨mt dt_eq_zero.2 ?_, i, hx⟩, fun h => ?_⟩
  · rw [dt_eq_along hx]; exact mul_ne_zero (along_ne_zero hx (ne_zero_of_indep hxy)) hv'
  · obtain ⟨n, a, b, hn, e⟩ := dep_iff.1 h
    have := congrArg (eta i) e
    simp only [eta_zs, eta_add, eta_of_eq_zero hx, eta_of_eq_zero hy, mul_zero, zero_add,
      eq_comm (a := (0 : ℝ)), mul_eq_zero, Int.cast_eq_zero, hv', or_false] at this
    subst this
    exact hn (indep_iff.1 hxy (-a) n (by rw [e, zs_neg]; simp)).2

/-- `z` with the sign of `r`. -/
def sg (r : ℝ) (z : Cyc) : Cyc := if 0 < r then z else -z

@[simp] lemma sg_zero (r : ℝ) : sg r 0 = 0 := by simp [sg]
@[simp] lemma sg_neg_right (r : ℝ) (z : Cyc) : sg r (-z) = -sg r z := by
  unfold sg; split_ifs <;> rfl
lemma sg_add (r : ℝ) (z w : Cyc) : sg r (z + w) = sg r z + sg r w := by
  unfold sg; split_ifs
  · rfl
  · rw [neg_add]
lemma sg_sub (r : ℝ) (z w : Cyc) : sg r (z - w) = sg r z - sg r w := by
  rw [sub_eq_add_neg, sg_add, sg_neg_right, sub_eq_add_neg]
lemma sg_neg_left {r : ℝ} (hr : r ≠ 0) (z : Cyc) : sg (-r) z = -sg r z := by
  unfold sg
  rcases hr.lt_or_gt with h | h
  · rw [if_pos (neg_pos.2 h), if_neg (not_lt.2 h.le), neg_neg]
  · rw [if_neg (not_lt.2 (neg_lt_zero.2 h).le), if_pos h]
lemma sg_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (z : Cyc) : sg (r * s) z = sg r (sg s z) := by
  rcases hr.lt_or_gt with h | h <;> rcases hs.lt_or_gt with h' | h'
  · simp [sg, not_lt.2 h.le, not_lt.2 h'.le, mul_pos_of_neg_of_neg h h']
  · simp [sg, not_lt.2 h.le, h', not_lt.2 (mul_neg_of_neg_of_pos h h').le]
  · simp [sg, h, not_lt.2 h'.le, not_lt.2 (mul_neg_of_pos_of_neg h h').le]
  · simp [sg, h, h', mul_pos h h']

lemma or_sg {r : ℝ} {z : Cyc} : z = sg r z ∨ z = -sg r z := by
  unfold sg; split_ifs
  · exact Or.inl rfl
  · exact Or.inr (neg_neg z).symm

lemma slabRep_shift_add {j : Fin 9} {x : Lam} (hj : eta j x ≠ 0) (p : Pl) (g v : Lam) :
    slabRep j x p (slabRep j x p g + v) = slabRep j x p (g + v) := by
  rw [show slabRep j x p g + v = g + v + zs (slabIdx j x p g) x by rw [slabRep]; abel,
    slabRep_shift hj]

/-! ### Crossings of a triangle -/

/-- The side from a corner of type `u` to one of type `v` goes up (`t`) or down (`!t`). -/
def Cr (t : Bool) (u v : Prop) : Prop := if t then u ∧ ¬ v else ¬ u ∧ v

lemma cr_unique (t : Bool) (u : Fin 3 → Prop) (k l : Fin 3) (hk : Cr t (u k) (u (k + 1)))
    (hl : Cr t (u l) (u (l + 1))) : k = l := by
  have e0 : (0 : Fin 3) + 1 = 1 := rfl
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  have c : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases c k with rfl | rfl | rfl <;> rcases c l with rfl | rfl | rfl <;>
    simp only [e0, e1, e2, Cr] at hk hl ⊢ <;> cases t <;> simp at hk hl <;> tauto

lemma cr_exists (t : Bool) (u : Fin 3 → Prop) (k : Fin 3) (hk : Cr true (u k) (u (k + 1))) :
    ∃ l, Cr t (u l) (u (l + 1)) := by
  cases t
  · by_contra h
    simp only [not_exists, Cr] at h hk
    have h0 : ¬ (¬ u 0 ∧ u 1) := h 0
    have h1 : ¬ (¬ u 1 ∧ u 2) := h 1
    have h2 : ¬ (¬ u 2 ∧ u 0) := h 2
    have c : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases c k with rfl | rfl | rfl
    · change u 0 ∧ ¬ u 1 at hk; tauto
    · change u 1 ∧ ¬ u 2 at hk; tauto
    · change u 2 ∧ ¬ u 0 at hk; tauto
  · exact ⟨k, hk⟩

/-! ### Parameters -/

/-- The data of a ladder in which some side of the triangle leaves the line. -/
structure Par where
  i : Fin 9
  x : Lam
  y : Lam
  a : Lam
  b : Lam
  hx : ell i x = 0
  hy : ell i y = 0
  hxy : Indep x y
  k0 : Fin 3
  hk0 : ell i (![a, b, a + b] k0) ≠ 0

namespace Par

variable (q : Par)

/-- Corners of the triangle. -/
def cn : Fin 3 → Lam := ![0, q.a, q.a + q.b]

/-- Directed sides. -/
def dv (k : Fin 3) : Lam := q.cn (k + 1) - q.cn k

/-- Second generators of the slots. -/
def cv : Fin 3 → Lam := ![q.a, q.b, q.a + q.b]

lemma dv0 : q.dv 0 = q.a := by simp [dv, cn]
lemma dv1 : q.dv 1 = q.b := by simp [dv, cn]
lemma dv2 : q.dv 2 = -(q.a + q.b) := by simp [dv, cn]
lemma cv0 : q.cv 0 = q.a := rfl
lemma cv1 : q.cv 1 = q.b := rfl
lemma cv2 : q.cv 2 = q.a + q.b := rfl

lemma fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

lemma abs_dv (k : Fin 3) : |eta q.i (q.dv k)| = |eta q.i (q.cv k)| := by
  rcases fin3 k with rfl | rfl | rfl
  · rw [dv0, cv0]
  · rw [dv1, cv1]
  · rw [dv2, cv2, eta_neg, abs_neg]

/-- The slots. -/
abbrev Sl : Type := {k : Fin 3 // ell q.i (q.cv k) ≠ 0}

instance : Nonempty q.Sl := ⟨⟨q.k0, q.hk0⟩⟩

lemma path (s : q.Sl) : IsPath q.x (q.cv s.1) q.y := isPath_of q.hx q.hy q.hxy s.2

lemma hx0 : q.x ≠ 0 := ne_zero_of_indep q.hxy

lemma eta_xj : eta (other q.i) q.x ≠ 0 := fun h =>
  q.hx0 (eq_zero_of_eta (other_ne q.i).symm (eta_of_eq_zero q.hx) h)

/-- The base of a slot. -/
def B (s : q.Sl) : Base := Base.mk' q.x (q.cv s.1) (q.path s).1

/-- Side `k` goes up. -/
def fw (k : Fin 3) : Bool := decide (0 < eta q.i (q.dv k))

/-- The lower end of side `k`. -/
def lo (k : Fin 3) : Lam := if q.fw k then q.cn k else q.cn (k + 1)

/-- `p` lies above corner `k` of the triangle at `g`. -/
def ab (p : Pl) (g : Lam) (k : Fin 3) : Prop := eta q.i (g + q.cn k) ≤ ht q.i p

/-- Side `k` is crossed in direction `t`. -/
def X (t : Bool) (k : Fin 3) (p : Pl) (g : Lam) : Prop := Cr t (q.ab p g k) (q.ab p g (k + 1))

lemma X_fw {t : Bool} {k : Fin 3} {p : Pl} {g : Lam} (h : q.X t k p g) : q.fw k = t := by
  unfold X Cr ab at h
  unfold fw dv
  rw [eta_sub]
  rw [eta_add, eta_add] at h
  cases t <;> simp at h ⊢
  · by_contra hc
    linarith [h.1, h.2]
  · linarith [h.1, h.2]

lemma X_valid {t : Bool} {k : Fin 3} {p : Pl} {g : Lam} (h : q.X t k p g) :
    ell q.i (q.cv k) ≠ 0 := by
  intro h0
  have := q.abs_dv k
  rw [eta_of_eq_zero h0, abs_zero, abs_eq_zero, dv, eta_sub, sub_eq_zero] at this
  have e : q.ab p g (k + 1) = q.ab p g k := by simp [ab, this]
  unfold X Cr at h
  rw [e] at h
  cases t <;> simp at h

lemma inSlab_lo (s : q.Sl) (p : Pl) (g : Lam) :
    InSlab q.i (q.cv s.1) p (g + q.lo s.1) ↔ q.X (q.fw s.1) s.1 p g := by
  have hne : eta q.i (q.dv s.1) ≠ 0 := by
    rw [← abs_ne_zero, abs_dv, abs_ne_zero]; exact mt eta_eq_zero.1 s.2
  unfold InSlab
  rw [← abs_dv]
  unfold lo X Cr ab
  unfold dv at hne ⊢
  rw [eta_sub] at hne ⊢
  simp only [eta_add]
  rcases hne.lt_or_gt with h | h
  · have : q.fw s.1 = false := by
      simp only [fw, dv, eta_sub, decide_eq_false_iff_not]; exact not_lt.2 h.le
    rw [this, abs_of_neg h]
    simp only [Bool.false_eq_true, if_false, eta_add, not_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have : q.fw s.1 = true := by
      simp only [fw, dv, eta_sub, decide_eq_true_eq]; exact h
    rw [this, abs_of_pos h]
    simp only [if_true, eta_add, not_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Anchors -/

/-- `g` is an anchor at `p`. -/
def On (p : Pl) (g : Lam) : Prop := InSlab (other q.i) q.x p g ∧ ∃ k, q.X true k p g

lemma eta_cv (s : q.Sl) : eta q.i (q.cv s.1) ≠ 0 := mt eta_eq_zero.1 s.2

/-- The anchor attached to the vertex `h` of slot `s`. -/
def anc (s : q.Sl) (p : Pl) (h : Lam) : Lam :=
  slabRep (other q.i) q.x p (slabRep q.i (q.cv s.1) p h - q.lo s.1)

/-- The vertex of slot `s` attached to the anchor `g`, shifted by `w`. -/
def pt (s : q.Sl) (p : Pl) (g w : Lam) : Lam := (q.B s).rp p (g + q.lo s.1 + w)

/-- The anchor `w` further along. -/
def nb (p : Pl) (g w : Lam) : Lam := slabRep (other q.i) q.x p (g + w)

lemma exists_anc (s : q.Sl) (p : Pl) (h : Lam) :
    ∃ m n : ℤ, q.anc s p h + q.lo s.1 = h + zs m q.x + zs n (q.cv s.1) :=
  ⟨slabIdx (other q.i) q.x p (slabRep q.i (q.cv s.1) p h - q.lo s.1),
    slabIdx q.i (q.cv s.1) p h, by simp only [anc, slabRep]; abel⟩

lemma anc_shift (s : q.Sl) (p : Pl) (h : Lam) (m n : ℤ) :
    q.anc s p (h + zs m q.x + zs n (q.cv s.1)) = q.anc s p h := by
  unfold anc
  rw [slabRep_shift (q.eta_cv s)]
  have e : slabRep q.i (q.cv s.1) p (h + zs m q.x) = slabRep q.i (q.cv s.1) p h + zs m q.x := by
    rw [show slabRep q.i (q.cv s.1) p h + zs m q.x =
      h + zs m q.x + zs (slabIdx q.i (q.cv s.1) p h) (q.cv s.1) by rw [slabRep]; abel]
    apply slabRep_eq (q.eta_cv s)
    rw [add_right_comm]
    simpa [InSlab, eta_of_eq_zero q.hx] using inSlab_slabIdx (q.eta_cv s) p h
  rw [e, add_sub_right_comm, slabRep_shift q.eta_xj]

lemma anc_eq (s : q.Sl) {p : Pl} {g : Lam} (hg : InSlab (other q.i) q.x p g)
    (hs : q.X (q.fw s.1) s.1 p g) : q.anc s p (g + q.lo s.1) = g := by
  rw [anc, slabRep_self (q.eta_cv s) ((q.inSlab_lo s p g).2 hs), add_sub_cancel_right,
    slabRep_self q.eta_xj hg]

lemma anc_pt (s : q.Sl) (p : Pl) (g w v : Lam) :
    q.anc s p (q.pt s p g w + v) = q.anc s p (g + q.lo s.1 + (w + v)) := by
  obtain ⟨m, n, e⟩ := Base.exists_rp (B := q.B s) p (g + q.lo s.1 + w)
  change q.pt s p g w = g + q.lo s.1 + w + zs m q.x + zs n (q.cv s.1) at e
  have : g + q.lo s.1 + w + zs m q.x + zs n (q.cv s.1) + v =
      g + q.lo s.1 + (w + v) + zs m q.x + zs n (q.cv s.1) := by abel
  rw [e, this, anc_shift]

lemma pt_anc (s : q.Sl) (p : Pl) (h w : Lam) : q.pt s p (q.anc s p h) w = (q.B s).rp p (h + w) := by
  obtain ⟨m, n, e⟩ := q.exists_anc s p h
  rw [pt, e]
  have : h + zs m q.x + zs n (q.cv s.1) + w = h + w + zs m (q.B s).x + zs n (q.B s).c := by
    change _ = h + w + zs m q.x + zs n (q.cv s.1); abel
  rw [this, Base.rp_shift]

lemma X_anc (s : q.Sl) (p : Pl) (h : Lam) :
    InSlab (other q.i) q.x p (q.anc s p h) ∧ q.X (q.fw s.1) s.1 p (q.anc s p h) := by
  refine ⟨inSlab_slabRep q.eta_xj p _, (q.inSlab_lo s p _).1 ?_⟩
  obtain ⟨m, e⟩ : ∃ m, q.anc s p h + q.lo s.1 = slabRep q.i (q.cv s.1) p h + zs m q.x :=
    ⟨slabIdx (other q.i) q.x p (slabRep q.i (q.cv s.1) p h - q.lo s.1), by
      simp only [anc]; rw [show ∀ g, slabRep (other q.i) q.x p g =
        g + zs (slabIdx (other q.i) q.x p g) q.x from fun _ => rfl]; abel⟩
  rw [e]
  simpa [InSlab, eta_of_eq_zero q.hx] using inSlab_slabRep (q.eta_cv s) p h

lemma pt_nb (s : q.Sl) (p : Pl) (g w v : Lam) : q.pt s p (q.nb p g w) v = q.pt s p g (w + v) := by
  unfold pt nb
  have : slabRep (other q.i) q.x p (g + w) + q.lo s.1 + v =
      g + q.lo s.1 + (w + v) + zs (slabIdx (other q.i) q.x p (g + w)) (q.B s).x +
        zs 0 (q.B s).c := by
    rw [zs_zero, slabRep]; change _ = _ + zs _ q.x + 0; abel
  rw [this, Base.rp_shift]

lemma nb_nb (p : Pl) (g w v : Lam) : q.nb p (q.nb p g w) v = q.nb p g (w + v) := by
  rw [nb, nb, nb, slabRep_shift_add q.eta_xj, add_assoc]

lemma nb_zero {p : Pl} {g : Lam} (hg : q.On p g) : q.nb p g 0 = g := by
  rw [nb, add_zero, slabRep_self q.eta_xj hg.1]

lemma X_nb {w : Lam} (hw : eta q.i w = 0) (t : Bool) (k : Fin 3) (p : Pl) (g : Lam) :
    q.X t k p (q.nb p g w) = q.X t k p g := by
  simp [X, ab, nb, slabRep, hw, eta_of_eq_zero q.hx]

lemma on_nb {w : Lam} (hw : eta q.i w = 0) {p : Pl} {g : Lam} (hg : q.On p g) :
    q.On p (q.nb p g w) := ⟨inSlab_slabRep q.eta_xj p _, by simpa only [q.X_nb hw] using hg.2⟩

/-! ### Selection of sides -/

/-- The side crossed at the anchor `g` in direction `t`. -/
def sel (t : Bool) (p : Pl) (g : Lam) : q.Sl := Classical.epsilon fun s : q.Sl => q.X t s.1 p g

lemma sel_spec (t : Bool) {p : Pl} {g : Lam} (hg : q.On p g) : q.X t (q.sel t p g).1 p g := by
  obtain ⟨-, k, hk⟩ := hg
  obtain ⟨l, hl⟩ := cr_exists t (q.ab p g) k hk
  exact Classical.epsilon_spec (p := fun s : q.Sl => q.X t s.1 p g) ⟨⟨l, q.X_valid hl⟩, hl⟩

lemma fw_sel (t : Bool) {p : Pl} {g : Lam} (hg : q.On p g) : q.fw (q.sel t p g).1 = t :=
  q.X_fw (q.sel_spec t hg)

lemma sel_eq (s : q.Sl) {p : Pl} {g : Lam} (hg : q.On p g) (hs : q.X (q.fw s.1) s.1 p g) :
    q.sel (q.fw s.1) p g = s :=
  Subtype.ext (cr_unique _ _ _ _ (q.sel_spec _ hg) hs)

lemma on_of_X (s : q.Sl) {p : Pl} {g : Lam} (hg : InSlab (other q.i) q.x p g)
    (hs : q.X (q.fw s.1) s.1 p g) : q.On p g := by
  refine ⟨hg, ?_⟩
  cases h : q.fw s.1
  · rw [h] at hs
    have := cr_exists false (fun k => ¬ q.ab p g k) s.1 (by simpa [X, Cr, h] using hs)
    obtain ⟨l, hl⟩ := this
    exact ⟨l, by simpa [X, Cr] using hl⟩
  · rw [h] at hs; exact ⟨_, hs⟩

lemma sel_nb {w : Lam} (hw : eta q.i w = 0) (t : Bool) (p : Pl) (g : Lam) :
    q.sel t p (q.nb p g w) = q.sel t p g := by
  simp only [sel, q.X_nb hw]

/-! ### The strip -/

/-- The step along the side of direction `t`. -/
def st (t : Bool) : Lam := if t then q.y else -q.y

/-- The offset of the initial vertex of the boundary side of direction `t`. -/
def o0 (t : Bool) : Lam := if t then 0 else q.y

/-- The offset of the terminal vertex of the boundary side of direction `t`. -/
def o1 (t : Bool) : Lam := if t then q.y else 0

@[simp] lemma eta_st (t : Bool) : eta q.i (q.st t) = 0 := by
  cases t <;> simp [st, eta_of_eq_zero q.hy]

lemma o0_add_st (t : Bool) : q.o0 t + q.st t = q.o1 t := by cases t <;> simp [o0, o1, st]
lemma o0_not (t : Bool) : q.o0 (!t) = q.o1 t := by cases t <;> rfl
lemma st_add_o1 (t : Bool) : q.st t + q.o1 (!t) = q.o1 t := by cases t <;> simp [o1, st]
@[simp] lemma st_not (t : Bool) : q.st (!t) = -q.st t := by cases t <;> simp [st]

lemma nd (s : q.Sl) : ¬ Dep (q.B s).x (q.B s).c (q.st (q.fw s.1)) := by
  unfold st; split_ifs
  exacts [(q.path s).2, not_dep_neg (q.path s).2]

def slot (s : q.Sl) : Trail := ⟨q.B s, q.st (q.fw s.1), q.nd s⟩

/-- Direction of the side carrying corner `k` of a triangle of type `t`. -/
def cs (t : Bool) (k : Fin 3) : Bool := if k = 2 then !t else t

/-- Offset of corner `k` of a triangle of type `t`. -/
def co (t : Bool) (k : Fin 3) : Lam := if k = 0 then q.o0 t else q.o1 t

/-- Shift of the anchor of the opposite triangle. -/
def sh (t : Bool) (k : Fin 3) : Lam := if k = 1 then q.st t else 0

@[simp] lemma eta_sh (t : Bool) (k : Fin 3) : eta q.i (q.sh t k) = 0 := by
  unfold sh; split_ifs <;> simp

def rk : Fin 3 → ℕ := ![0, 2, 1]

def raw : Raw q.Sl Bool where
  slot := q.slot
  on p _ g := q.On p g
  vert p d := (q.sel (cs d.1 d.2.2) p d.2.1,
    q.pt (q.sel (cs d.1 d.2.2) p d.2.1) p d.2.1 (q.co d.1 d.2.2))
  bd _ k := decide (k = 0)
  twin p d := (!d.1, q.nb p d.2.1 (q.sh d.1 d.2.2), d.2.2)
  out p s h := (q.fw s.1, q.anc s p (h + -q.o0 (q.fw s.1)), 0)

/-! ### Equivariance and locality -/

lemma X_mv (h : Lam) (t : Bool) (k : Fin 3) (p : Pl) (g : Lam) :
    q.X t k (p + proj h) (g + h) = q.X t k p g := by
  simp only [X, ab, ht_add, eta_add]
  have : ∀ r : ℝ, (eta q.i g + eta q.i h + r ≤ ht q.i p + eta q.i h) =
      (eta q.i g + r ≤ ht q.i p) := fun r => propext ⟨fun e => by linarith, fun e => by linarith⟩
  simp only [this]

lemma on_mv (h : Lam) (p : Pl) (g : Lam) : q.On (p + proj h) (g + h) ↔ q.On p g := by
  simp only [On, inSlab_add, X_mv]

lemma sel_mv (h : Lam) (t : Bool) (p : Pl) (g : Lam) :
    q.sel t (p + proj h) (g + h) = q.sel t p g := by simp only [sel, X_mv]

lemma pt_mv (h : Lam) (s : q.Sl) (p : Pl) (g w : Lam) :
    q.pt s (p + proj h) (g + h) w = q.pt s p g w + h := by
  rw [pt, pt, add_right_comm g, add_right_comm _ h, Base.rp_add]

lemma anc_mv (h : Lam) (s : q.Sl) (p : Pl) (g : Lam) :
    q.anc s (p + proj h) (g + h) = q.anc s p g + h := by
  rw [anc, anc, slabRep_add (q.eta_cv s), add_sub_right_comm, slabRep_add q.eta_xj]

lemma nb_mv (h : Lam) (p : Pl) (g w : Lam) : q.nb (p + proj h) (g + h) w = q.nb p g w + h := by
  rw [nb, nb, add_right_comm, slabRep_add q.eta_xj]

lemma loc_ab (g : Lam) (k : Fin 3) : Loc fun p => q.ab p g k := loc_le _ _

lemma loc_X (t : Bool) (k : Fin 3) (g : Lam) : Loc fun p => q.X t k p g :=
  (q.loc_ab g k).map₂ (q.loc_ab g (k + 1)) (Cr t)

lemma loc_on (g : Lam) : Loc fun p => q.On p g :=
  (loc_inSlab _ _ g).map₂ (Loc.pi fun k => q.loc_X true k g) fun u v => u ∧ ∃ k, v k

lemma X_bound {t : Bool} {k : Fin 3} {p : Pl} {g : Lam} (h : q.X t k p g) :
    |ht q.i p| ≤ |eta q.i (g + q.lo k)| + |eta q.i (q.cv k)| := by
  have hv := q.X_valid h
  obtain rfl := q.X_fw h
  exact ((q.inSlab_lo ⟨k, hv⟩ p g).2 h).bound

lemma bdd_on (g : Lam) : Bdd fun p => q.On p g := by
  let R : Fin 3 → ℝ := fun k => |eta q.i (g + q.lo k)| + |eta q.i (q.cv k)|
  refine (bdd_of_ht (other_ne q.i).symm
    (max (R 0 + R 1 + R 2) (|eta (other q.i) g| + |eta (other q.i) q.x|))).mono ?_
  rintro p ⟨h1, k, hk⟩
  refine ⟨(q.X_bound hk).trans (le_trans ?_ (le_max_left _ _)),
    h1.bound.trans (le_max_right _ _)⟩
  have hR : ∀ k, 0 ≤ R k := fun k => by positivity
  change R k ≤ _
  rcases fin3 k with rfl | rfl | rfl <;> linarith [hR 0, hR 1, hR 2]

lemma loc_sel (t : Bool) : LocOn (fun p => q.On p 0) fun p => q.sel t p 0 :=
  LocOn.of_choice Finset.univ (R := fun s p => q.X t s.1 p 0) (fun s _ => q.loc_X t s.1 0)
    (fun p hp => ⟨Finset.mem_univ _, q.sel_spec t hp⟩)
    (fun p s _ hp hs => Subtype.ext (cr_unique _ _ _ _ (q.sel_spec t hp) hs))

lemma loc_anc (s : q.Sl) (h : Lam) :
    LocOn (fun p => (q.B s).Pres p 0) fun p => q.anc s p h :=
  ((locOn_slabRep (q.eta_cv s) (Base.loc_pres 0) ((q.B s).bdd_pres 0) h).bind
    (Base.loc_pres 0) (F := fun k p => slabRep (other q.i) q.x p (k - q.lo s.1))
    fun k _ => locOn_slabRep q.eta_xj (Base.loc_pres 0) ((q.B s).bdd_pres 0) _)

/-! ### The piece -/

lemma succ_pt (s : q.Sl) (p : Pl) (g w : Lam) :
    (q.slot s).succ p (q.pt s p g w) = q.pt s p g (w + q.st (q.fw s.1)) := by
  change (q.B s).rp p ((q.B s).rp p _ + _) = _
  rw [Base.rp_rp_add, pt, add_assoc _ w]; rfl

lemma bd_cases {k : Fin 3} (h : decide (k = 0) = true) : k = 0 := of_decide_eq_true h
lemma int_cases {k : Fin 3} (h : decide (k = 0) = false) : k = 1 ∨ k = 2 := by
  revert k; decide

lemma out_pt (s : q.Sl) {p : Pl} {g : Lam} (hg : q.On p g) (hs : q.X (q.fw s.1) s.1 p g)
    (w : Lam) : q.anc s p (q.pt s p g w + -w) = g := by
  rw [anc_pt, add_neg_cancel, add_zero, q.anc_eq s hg.1 hs]

def piece : Piece q.Sl Bool where
  toRaw := q.raw
  on_mv h p _ g := q.on_mv h p g
  vert_mv h p d _ := by simp only [raw, Sd.mv_fst, Sd.mv_g, Sd.mv_k, sel_mv, pt_mv]
  twin_mv h p d _ _ := by simp only [raw, Sd.mv, nb_mv]
  out_mv h p s g _ := by simp only [raw, Sd.mv, add_right_comm g h, anc_mv]
  loc_on _ := q.loc_on 0
  bdd_on _ := q.bdd_on 0
  loc_vert t k := (q.loc_sel (cs t k)).bind (q.loc_on 0)
    (F := fun s p => (s, q.pt s p 0 (q.co t k)))
    fun s _ => (locOn_rp (q.B s) (q.loc_on 0) (q.bdd_on 0) _).map fun g => (s, g)
  loc_twin t k _ := (locOn_slabRep q.eta_xj (q.loc_on 0) (q.bdd_on 0) (0 + q.sh t k)).map
    fun g => (!t, g, k)
  loc_out s := (q.loc_anc s _).map fun g => (q.fw s.1, g, (0 : Fin 3))
  bd_edge p d hg hd := by
    obtain ⟨t, g, k⟩ := d
    obtain rfl := bd_cases hd
    change q.sel t p g = q.sel t p g ∧ (q.B (q.sel t p g)).Pres p (q.pt (q.sel t p g) p g (q.o0 t)) ∧
      q.pt (q.sel t p g) p g (q.o1 t) =
        (q.slot (q.sel t p g)).succ p (q.pt (q.sel t p g) p g (q.o0 t))
    rw [succ_pt, q.fw_sel t hg, o0_add_st]
    exact ⟨rfl, Base.pres_rp _ _, rfl⟩
  out_vert p d hg hd := by
    obtain ⟨t, g, k⟩ := d
    obtain rfl := bd_cases hd
    have hf := q.fw_sel t hg
    have hs := q.sel_spec t hg
    change (q.fw (q.sel t p g).1, q.anc (q.sel t p g) p
      (q.pt (q.sel t p g) p g (q.o0 t) + -q.o0 (q.fw (q.sel t p g).1)), (0 : Fin 3)) = _
    have H := q.out_pt (q.sel t p g) hg (by rw [hf]; exact hs) (q.o0 t)
    rw [hf, H]
  out_spec p s h hh := by
    obtain ⟨h1, h2⟩ := q.X_anc s p (h + -q.o0 (q.fw s.1))
    have hg := q.on_of_X s h1 h2
    refine ⟨hg, rfl, ?_⟩
    change (q.sel (q.fw s.1) p _, q.pt (q.sel (q.fw s.1) p _) p _ (q.o0 (q.fw s.1))) = _
    simp only [raw]
    rw [q.sel_eq s hg h2, pt_anc, neg_add_cancel_right, Base.rp_self (B := q.B s) hh]
  twin_on p d hg hd := ⟨q.on_nb (q.eta_sh _ _) hg, hd⟩
  twin_twin p d hg hd := by
    obtain ⟨t, g, k⟩ := d
    simp only [raw, Bool.not_not, nb_nb]
    have : q.sh t k + q.sh (!t) k = 0 := by
      unfold sh; split_ifs <;> simp
    rw [this, q.nb_zero hg]
  twin_ne p d _ _ e := by
    have := congrArg Prod.fst e
    simp [raw] at this
  twin_vert p d hg hd := by
    obtain ⟨t, g, k⟩ := d
    simp only [raw, Sd.nx_fst, Sd.nx_g, Sd.nx_k, sel_nb q (q.eta_sh t k), pt_nb]
    rcases int_cases hd with rfl | rfl
    · change (q.sel (!!t) p g, q.pt (q.sel (!!t) p g) p g (q.st t + q.o1 (!t))) =
        (q.sel t p g, q.pt (q.sel t p g) p g (q.o1 t))
      rw [Bool.not_not, st_add_o1]
    · change (q.sel (!t) p g, q.pt (q.sel (!t) p g) p g (0 + q.o0 (!t))) =
        (q.sel (!t) p g, q.pt (q.sel (!t) p g) p g (q.o1 t))
      rw [zero_add, o0_not]
  rank _ d := rk d.2.2
  K := 2
  rank_le _ d _ := by
    have : ∀ k, rk k ≤ 2 := by decide
    exact this _
  rank_lt _ d _ hd := by
    have : ∀ k, decide (k = 0) = false → rk (k + 1) < rk k := by decide
    exact this _ hd
  z := 0
  holds := by
    rw [Raw.euler_zero _ fun t => by
      change (Finset.univ.filter fun k : Fin 3 => decide (k = 0) = true).card = 1; decide]
    exact Holds.zero

/-! ### The boundary -/

/-- The class of the raw path system over `⟨x, v⟩` with step `y`. -/
def rc (v : Lam) : Cyc :=
  if h : IsPath q.x v q.y then (Trail.raw (Base.mk' q.x v h.1) q.y h.2).cyc else 0

lemma cyc_slot (s : q.Sl) : (q.slot s).cyc = sg (eta q.i (q.dv s.1)) (q.rc (q.cv s.1)) := by
  rw [rc, dif_pos (q.path s), sg]
  by_cases h : 0 < eta q.i (q.dv s.1)
  · rw [if_pos h]
    exact Trail.cyc_congr rfl (by simp [slot, st, fw, h, Trail.raw])
  · rw [if_neg h, ← Trail.cyc_rev]
    exact Trail.cyc_congr rfl (by simp [slot, st, fw, h, Trail.raw])

lemma lcyc_eq (v : Lam) : lcyc q.i q.x q.y v = sg (along q.i q.x) (sg (eta q.i v) (q.rc v)) := by
  unfold lcyc
  split_ifs with hv
  · rw [rc, dif_neg fun h => ell_ne_of_dt q.hx (mt dt_eq_zero.1 h.1.1) hv]; simp
  · have hp := isPath_of q.hx q.hy q.hxy hv
    rw [tcyc_raw hp hp.2, rc, dif_pos hp, ← sg_mul (along_ne_zero q.hx q.hx0)
      (mt eta_eq_zero.1 hv), ← dt_eq_along q.hx]
    rfl

lemma cyc_raw : q.raw.cyc =
    sg (eta q.i q.a) (q.rc q.a) + sg (eta q.i q.b) (q.rc q.b) -
      sg (eta q.i (q.a + q.b)) (q.rc (q.a + q.b)) := by
  let F : Fin 3 → Cyc := fun k => sg (eta q.i (q.dv k)) (q.rc (q.cv k))
  have h1 : q.raw.cyc = ∑ s : q.Sl, F s.1 := Finset.sum_congr rfl fun s _ => q.cyc_slot s
  have h2 : ∑ s : q.Sl, F s.1 = ∑ k, F k := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => ell q.i (q.cv k) ≠ 0) (by simp) F]
    refine Finset.sum_filter_of_ne fun k _ hk h0 => hk ?_
    simp only [F, rc]
    rw [dif_neg fun h => ell_ne_of_dt q.hx (mt dt_eq_zero.1 h.1.1) h0, sg_zero]
  rw [h1, h2, Fin.sum_univ_three]
  simp only [F, dv0, dv1, dv2, cv0, cv1, cv2, eta_neg, sub_eq_add_neg]
  congr 1
  by_cases h0 : eta q.i (q.a + q.b) = 0
  · rw [rc, dif_neg fun h => ell_ne_of_dt q.hx (mt dt_eq_zero.1 h.1.1) (eta_eq_zero.1 h0)]
    simp
  · exact sg_neg_left h0 _

end Par
end Ladder

open Ladder in
theorem ladderExist : LadderExist := by
  intro i x y a b hx hy hxy
  by_cases h : ∃ k : Fin 3, ell i (![a, b, a + b] k) ≠ 0
  · obtain ⟨k, hk⟩ := h
    let q : Par := ⟨i, x, y, a, b, hx, hy, hxy, k, hk⟩
    refine ⟨⟨_, _, q.piece⟩, ?_, ⟨0, rfl⟩⟩
    change q.raw.cyc = _ ∨ q.raw.cyc = _
    have e : lcyc i x y (a + b) - lcyc i x y a - lcyc i x y b = -sg (along i x) q.raw.cyc := by
      rw [q.cyc_raw, sg_sub, sg_add, ← q.lcyc_eq, ← q.lcyc_eq, ← q.lcyc_eq]
      change _ = -(lcyc i x y a + lcyc i x y b - lcyc i x y (a + b))
      abel
    rw [e]
    rcases or_sg (r := along i x) (z := q.raw.cyc) with h | h
    · exact Or.inr (by rw [neg_neg]; exact h)
    · exact Or.inl h
  · simp only [not_exists, not_not] at h
    have ha : ell i a = 0 := h 0
    have hb : ell i b = 0 := h 1
    have hc : ell i (a + b) = 0 := h 2
    refine ⟨AnyPiece.sum (I := Empty) Empty.elim, Or.inl ?_, ?_⟩
    · simp [AnyPiece.sum_cyc, lcyc, ha, hb, hc]
    · simp [AnyPiece.sum_z]

end GapLabelling.Sobolev
end
end
