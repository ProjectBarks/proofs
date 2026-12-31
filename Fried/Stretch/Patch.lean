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

public import Fried.Invariance.Develop

/-! Half-translations of the plane, axis-parallel boxes, and flat parametrizations of pieces
of a half-translation surface. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric
open Fried.Invariance

noncomputable section

/-! ### Half-translations -/

/-- `1` or `-1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma sgn_false : sgn false = 1 := rfl
@[simp] lemma sgn_true : sgn true = -1 := rfl
lemma sgn_xor (b b' : Bool) : sgn (xor b b') = sgn b * sgn b' := by cases b <;> cases b' <;> simp
lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp
lemma sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by cases b <;> simp
lemma exists_sgn {ε : ℝ} (h : ε = 1 ∨ ε = -1) : ∃ b, sgn b = ε := by
  rcases h with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- The half-translation `p ↦ ± p + c`. -/
structure Mot where
  b : Bool
  c : Plane

namespace Mot

/-- Action on points. -/
def ap (m : Mot) (p : Plane) : Plane := sgn m.b • p + m.c

/-- Composite: first `n`, then `m`. -/
def comp (m n : Mot) : Mot := ⟨xor m.b n.b, m.ap n.c⟩

/-- Inverse. -/
def inv (m : Mot) : Mot := ⟨m.b, -(sgn m.b • m.c)⟩

@[simp] lemma ap_comp (m n : Mot) (p : Plane) : (m.comp n).ap p = m.ap (n.ap p) := by
  simp only [ap, comp, sgn_xor, smul_add, mul_smul, add_assoc]

@[simp] lemma ap_inv (m : Mot) (p : Plane) : m.ap (m.inv.ap p) = p := by
  obtain ⟨b, c⟩ := m; cases b <;> simp [ap, inv]

@[simp] lemma inv_ap (m : Mot) (p : Plane) : m.inv.ap (m.ap p) = p := by
  obtain ⟨b, c⟩ := m; cases b <;> simp [ap, inv]

lemma inj (m : Mot) : Function.Injective m.ap := fun p q h => by
  rw [← m.inv_ap p, h, inv_ap]

@[fun_prop] lemma continuous_ap (m : Mot) : Continuous m.ap := by unfold ap; fun_prop

lemma ap_sub (m : Mot) (p q : Plane) : m.ap p - m.ap q = sgn m.b • (p - q) := by
  simp only [ap, smul_sub]; abel

@[simp] lemma dist_ap (m : Mot) (p q : Plane) : dist (m.ap p) (m.ap q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ap_sub]; obtain ⟨b, c⟩ := m; cases b <;> simp [norm_sub_rev]

lemma ext_ap {m n : Mot} {p q : Plane} (hpq : p ≠ q) (hp : m.ap p = n.ap p)
    (hq : m.ap q = n.ap q) : m = n := by
  have h : sgn m.b • (p - q) = sgn n.b • (p - q) := by rw [← ap_sub, ← ap_sub, hp, hq]
  obtain ⟨b, c⟩ := m; obtain ⟨b', c'⟩ := n
  have hb : b = b' := by
    by_contra hne
    have h2 : (2 : ℝ) • (p - q) = 0 := by
      rw [two_smul]
      cases b <;> cases b' <;> simp only [sgn_false, sgn_true, one_smul, neg_smul] at h hne
      · simp at hne
      · rw [← neg_neg (p - q), ← h]; nth_rw 2 [h]; simp
      · nth_rw 1 [← h]; simp
      · simp at hne
    exact hpq (sub_eq_zero.1 (by simpa using h2))
  subst hb
  simp only [ap, add_right_inj] at hp
  rw [hp]

/-- The motion of sign `b` sending `p` to `q`. -/
def mk' (b : Bool) (p q : Plane) : Mot := ⟨b, q - sgn b • p⟩

@[simp] lemma ap_mk' (b : Bool) (p q : Plane) : (mk' b p q).ap p = q := by simp [ap, mk']

lemma of_affineNear {g : Plane → Plane} {p : Plane} (h : SignedAffineNear g 1 p) :
    ∃ m : Mot, ∀ᶠ q in 𝓝 p, g q = m.ap q := by
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨⟨false, c⟩, hc.mono fun q hq => by simp [ap, hq]⟩
  · exact ⟨⟨true, c⟩, hc.mono fun q hq => by simp [ap, hq]⟩

end Mot

/-- Every neighborhood of a point of the plane contains another point. -/
lemma exists_ne_of_eventually {p : Plane} {P : Plane → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q, P q ∧ q ≠ p := by
  obtain ⟨q, h1, h2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {p}ᶜ) (a := p))).exists
  exact ⟨q, h1, h2⟩

/-! ### Boxes -/

/-- A closed axis-parallel rectangle. -/
structure Box where
  x0 : ℝ
  x1 : ℝ
  y0 : ℝ
  y1 : ℝ

namespace Box

/-- The closed rectangle. -/
def cl (B : Box) : Set Plane := Icc B.x0 B.x1 ×ˢ Icc B.y0 B.y1

/-- The open rectangle. -/
def op (B : Box) : Set Plane := Ioo B.x0 B.x1 ×ˢ Ioo B.y0 B.y1

/-- Nondegenerate. -/
def Pos (B : Box) : Prop := B.x0 < B.x1 ∧ B.y0 < B.y1

lemma mem_cl {B : Box} {p : Plane} :
    p ∈ B.cl ↔ B.x0 ≤ p.1 ∧ p.1 ≤ B.x1 ∧ B.y0 ≤ p.2 ∧ p.2 ≤ B.y1 := by
  simp only [cl, mem_prod, mem_Icc, and_assoc]

lemma mem_op {B : Box} {p : Plane} :
    p ∈ B.op ↔ B.x0 < p.1 ∧ p.1 < B.x1 ∧ B.y0 < p.2 ∧ p.2 < B.y1 := by
  simp only [op, mem_prod, mem_Ioo, and_assoc]

lemma op_sub (B : Box) : B.op ⊆ B.cl := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
lemma isOpen_op (B : Box) : IsOpen B.op := isOpen_Ioo.prod isOpen_Ioo
lemma isCompact_cl (B : Box) : IsCompact B.cl := isCompact_Icc.prod isCompact_Icc
lemma isClosed_cl (B : Box) : IsClosed B.cl := isClosed_Icc.prod isClosed_Icc
lemma convex_cl (B : Box) : Convex ℝ B.cl := (convex_Icc _ _).prod (convex_Icc _ _)
lemma convex_op (B : Box) : Convex ℝ B.op := (convex_Ioo _ _).prod (convex_Ioo _ _)

lemma closure_op {B : Box} (h : B.Pos) : closure B.op = B.cl := by
  rw [op, cl, closure_prod_eq, closure_Ioo h.1.ne, closure_Ioo h.2.ne]

/-- Center. -/
def mid (B : Box) : Plane := ((B.x0 + B.x1) / 2, (B.y0 + B.y1) / 2)

lemma mid_mem {B : Box} (h : B.Pos) : B.mid ∈ B.op := by
  obtain ⟨h1, h2⟩ := h
  rw [mem_op]; simp only [mid]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The square of radius `r` about `o`. -/
def sq (o : Plane) (r : ℝ) : Box := ⟨o.1 - r, o.1 + r, o.2 - r, o.2 + r⟩

lemma cl_sq (o : Plane) (r : ℝ) : (sq o r).cl = closedBall o r := by
  ext p; rw [mem_cl, mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
    abs_le, abs_le]; simp only [sq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma op_sq (o : Plane) (r : ℝ) : (sq o r).op = ball o r := by
  ext p; rw [mem_op, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
    abs_lt, abs_lt]; simp only [sq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma pos_sq (o : Plane) {r : ℝ} (hr : 0 < r) : (sq o r).Pos := by
  simp only [Pos, sq]; constructor <;> linarith

/-- Image under a half-translation. -/
def mv (m : Mot) (B : Box) : Box :=
  if m.b then ⟨m.c.1 - B.x1, m.c.1 - B.x0, m.c.2 - B.y1, m.c.2 - B.y0⟩
  else ⟨B.x0 + m.c.1, B.x1 + m.c.1, B.y0 + m.c.2, B.y1 + m.c.2⟩

lemma mem_cl_mv (m : Mot) (B : Box) (p : Plane) : m.ap p ∈ (B.mv m).cl ↔ p ∈ B.cl := by
  obtain ⟨b, c⟩ := m
  rw [mem_cl, mem_cl]
  cases b <;> simp only [mv, Mot.ap, sgn_false, sgn_true, Bool.false_eq_true, ite_false, ite_true,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma mem_op_mv (m : Mot) (B : Box) (p : Plane) : m.ap p ∈ (B.mv m).op ↔ p ∈ B.op := by
  obtain ⟨b, c⟩ := m
  rw [mem_op, mem_op]
  cases b <;> simp only [mv, Mot.ap, sgn_false, sgn_true, Bool.false_eq_true, ite_false, ite_true,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma cl_mv (m : Mot) (B : Box) : (B.mv m).cl = m.ap '' B.cl := by
  ext p
  constructor
  · intro h
    refine ⟨m.inv.ap p, ?_, m.ap_inv p⟩
    rwa [← mem_cl_mv m, m.ap_inv]
  · rintro ⟨q, hq, rfl⟩; exact (mem_cl_mv m B q).2 hq

lemma op_mv (m : Mot) (B : Box) : (B.mv m).op = m.ap '' B.op := by
  ext p
  constructor
  · intro h
    refine ⟨m.inv.ap p, ?_, m.ap_inv p⟩
    rwa [← mem_op_mv m, m.ap_inv]
  · rintro ⟨q, hq, rfl⟩; exact (mem_op_mv m B q).2 hq

lemma Pos.mv {B : Box} (h : B.Pos) (m : Mot) : (B.mv m).Pos := by
  obtain ⟨h1, h2⟩ := h
  unfold Box.mv Pos; split_ifs <;> simp only <;> constructor <;> linarith

end Box

/-! ### Flat parametrizations -/

variable {S : Surface} {F : FlatStructure S}

/-- Near `p`, the parametrization `g` is a half-translation in the chart `c`. -/
def FlatIn (c : Chart S) (g : Plane → S) (p : Plane) : Prop :=
  ∃ m : Mot, ∀ᶠ q in 𝓝 p, g q ∈ c.source ∧ c (g q) = m.ap q

/-- Near `p`, the parametrization `g` is a half-translation in some flat chart. -/
def FlatAt (F : FlatStructure S) (g : Plane → S) (p : Plane) : Prop :=
  ∃ c ∈ F.atlas, FlatIn c g p

variable {g g' : Plane → S} {p : Plane} {c : Chart S}

lemma FlatIn.src (h : FlatIn c g p) : g p ∈ c.source := h.choose_spec.self_of_nhds.1

lemma FlatIn.continuousAt (h : FlatIn c g p) : ContinuousAt g p := by
  obtain ⟨m, hm⟩ := h
  have h0 := hm.self_of_nhds
  have : ContinuousAt (fun q => c.symm (m.ap q)) p :=
    ContinuousAt.comp (f := m.ap) (c.continuousAt_symm (h0.2 ▸ c.map_source h0.1))
      m.continuous_ap.continuousAt
  exact this.congr (hm.mono fun q hq => by simp only; rw [← hq.2, c.left_inv hq.1])

lemma FlatIn.eventually (h : FlatIn c g p) : ∀ᶠ q in 𝓝 p, FlatIn c g q := by
  obtain ⟨m, hm⟩ := h
  exact hm.eventually_nhds.mono fun q hq => ⟨m, hq⟩

lemma FlatIn.comp (h : FlatIn c g p) (n : Mot) {q : Plane} (hq : n.ap q = p) :
    FlatIn c (fun r => g (n.ap r)) q := by
  obtain ⟨m, hm⟩ := h
  subst hq
  exact ⟨m.comp n, ((n.continuous_ap.tendsto q).eventually hm).mono fun r hr => by simpa using hr⟩

lemma FlatIn.congr (h : FlatIn c g p) (e : ∀ᶠ q in 𝓝 p, g' q = g q) : FlatIn c g' p := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, (hm.and e).mono fun q hq => by rw [hq.2]; exact hq.1⟩

lemma FlatAt.continuousAt (h : FlatAt F g p) : ContinuousAt g p := h.choose_spec.2.continuousAt

lemma FlatAt.notMem (h : FlatAt F g p) : g p ∉ F.sing := by
  obtain ⟨c, hc, h⟩ := h; exact F.atlas_sub c hc h.src

lemma FlatAt.comp (h : FlatAt F g p) (n : Mot) {q : Plane} (hq : n.ap q = p) :
    FlatAt F (fun r => g (n.ap r)) q := by
  obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, h.comp n hq⟩

lemma FlatAt.congr (h : FlatAt F g p) (e : ∀ᶠ q in 𝓝 p, g' q = g q) : FlatAt F g' p := by
  obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, h.congr e⟩

/-- Flatness can be read in any flat chart. -/
lemma FlatAt.flatIn (h : FlatAt F g p) (hc : c ∈ F.atlas) (hp : g p ∈ c.source) :
    FlatIn c g p := by
  obtain ⟨c', hc', h⟩ := h
  have hcont := h.continuousAt
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := Mot.of_affineNear (FlatStructure.compat hc' hc hm.self_of_nhds.1 hp)
  rw [hm.self_of_nhds.2] at hn
  refine ⟨n.comp m, ?_⟩
  filter_upwards [hm, (m.continuous_ap.tendsto p).eventually hn,
    hcont.eventually (c.open_source.mem_nhds hp)] with q h1 h2 h3
  rw [← h1.2, c'.left_inv h1.1, h1.2] at h2
  exact ⟨h3, by rw [h2, Mot.ap_comp]⟩

lemma flatAt_chart (hc : c ∈ F.atlas) (hp : p ∈ c.target) : FlatAt F c.symm p :=
  ⟨c, hc, ⟨false, 0⟩, eventually_of_mem (c.open_target.mem_nhds hp) fun q hq =>
    ⟨c.map_target hq, by simp [c.right_inv hq, Mot.ap]⟩⟩

/-- Two flat parametrizations through the same point differ locally by a half-translation. -/
lemma FlatAt.exists_mot (h : FlatAt F g p) {q : Plane} (h' : FlatAt F g' q) (e : g p = g' q) :
    ∃ τ : Mot, τ.ap q = p ∧ ∀ᶠ r in 𝓝 q, g (τ.ap r) = g' r := by
  obtain ⟨c, hc, m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'.flatIn hc (e ▸ hm.self_of_nhds.1)
  let τ := m.inv.comp n
  have hτ : ∀ r, m.ap (τ.ap r) = n.ap r := fun r => by simp [τ]
  have hτq : τ.ap q = p := m.inj (by rw [hτ, ← hn.self_of_nhds.2, ← hm.self_of_nhds.2, e])
  refine ⟨τ, hτq, ?_⟩
  have ht : Tendsto τ.ap (𝓝 q) (𝓝 p) := hτq ▸ τ.continuous_ap.tendsto q
  filter_upwards [hn, ht.eventually hm] with r h1 h2
  exact c.injOn h2.1 h1.1 (by rw [h2.2, h1.2, hτ])

/-- If two flat parametrizations agree at `p` and at points arbitrarily close to `p`, they
agree near `p`. -/
lemma FlatAt.eventuallyEq (h : FlatAt F g p) (h' : FlatAt F g' p) (e : g p = g' p)
    (hf : ∃ᶠ q in 𝓝 p, q ≠ p ∧ g q = g' q) : ∀ᶠ q in 𝓝 p, g q = g' q := by
  obtain ⟨c, hc, m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'.flatIn hc (e ▸ hm.self_of_nhds.1)
  obtain ⟨q, ⟨hq, eq⟩, h1, h2⟩ := (hf.and_eventually (hm.and hn)).exists
  have : m = n := Mot.ext_ap hq (by rw [← h1.2, ← h2.2, eq])
    (by rw [← hm.self_of_nhds.2, ← hn.self_of_nhds.2, e])
  subst this
  filter_upwards [hm, hn] with r h1 h2
  exact c.injOn h1.1 h2.1 (h1.2.trans h2.2.symm)

/-- Continuation: two flat parametrizations of a preconnected set that agree near one point
agree everywhere. -/
lemma eqOn_of_flatAt {D : Set Plane} (hD : IsPreconnected D) (h : ∀ q ∈ D, FlatAt F g q)
    (h' : ∀ q ∈ D, FlatAt F g' q) (hp : p ∈ D) (e : ∀ᶠ q in 𝓝 p, g q = g' q) :
    EqOn g g' D := by
  let A : Set Plane := {q | ∀ᶠ r in 𝓝 q, g r = g' r}
  have hA : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hAe : ∀ r ∈ A, g r = g' r := fun r hr => Eventually.self_of_nhds (p := fun r => g r = g' r) hr
  let B : Set Plane := interior {q | q ∉ A}
  have hcov : D ⊆ A ∪ B := fun q hq => by
    by_cases hqA : q ∈ A
    · exact Or.inl hqA
    right
    change q ∈ interior {q | q ∉ A}
    rw [mem_interior_iff_mem_nhds]
    by_contra hn
    have hfr : ∃ᶠ r in 𝓝 q, r ∈ A := not_eventually.1 hn |>.mono fun r hr => not_not.1 hr
    have heq : g q = g' q := by
      by_contra hne
      have : ∀ᶠ r in 𝓝 q, g r ≠ g' r :=
        ((h q hq).continuousAt.prodMk (h' q hq).continuousAt).eventually
          (isClosed_diagonal.isOpen_compl.mem_nhds hne)
      obtain ⟨r, hr, hr'⟩ := (hfr.and_eventually this).exists
      exact hr' (hAe r hr)
    refine hqA ((h q hq).eventuallyEq (h' q hq) heq ?_)
    exact (hfr.mono fun r hr => ⟨fun e => hqA (e ▸ hr), hAe r hr⟩)
  have hdis : D ∩ (A ∩ B) = ∅ := eq_empty_of_forall_notMem fun q hq =>
    (interior_subset hq.2.2 : q ∉ A) hq.2.1
  rcases isPreconnected_iff_subset_of_disjoint.1 hD A B hA isOpen_interior hcov hdis with h1 | h1
  · exact fun q hq => hAe q (h1 hq)
  · exact absurd e (interior_subset (h1 hp) : p ∉ A)

/-- A flat parametrization maps open sets to open sets. -/
lemma isOpen_image_of_flatAt {U : Set Plane} (hU : IsOpen U) (h : ∀ q ∈ U, FlatAt F g q) :
    IsOpen (g '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨c, -, m, hm⟩ := h q hq
  have h0 := hm.self_of_nhds
  have ht : Tendsto (fun x => m.inv.ap (c x)) (𝓝 (g q)) (𝓝 q) := by
    have := (m.inv.continuous_ap.tendsto _).comp (c.continuousAt h0.1).tendsto
    rwa [h0.2, Mot.inv_ap] at this
  filter_upwards [c.open_source.mem_nhds h0.1, ht.eventually (hm.and (hU.mem_nhds hq))]
    with x hx ⟨⟨h1, h2⟩, h3⟩
  exact ⟨_, h3, c.injOn h1 hx (by rw [h2, Mot.ap_inv])⟩

end
end Fried.Stretch
