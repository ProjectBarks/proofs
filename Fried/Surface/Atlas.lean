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

public import Fried.Surface.Hausdorff
public import Fried.Final.Orient

/-! Charts built from parametrizations, and the translation atlas off the vertices. -/

@[expose] public section


namespace Fried.Surface

open Set Filter Topology

noncomputable section

/-! ### Charts from parametrizations -/

/-- A parametrization of an open set `U`, controlled on a compact `K ⊇ U`. -/
structure Param (E X : Type) [TopologicalSpace E] [TopologicalSpace X] where
  g : E → X
  U : Set E
  K : Set E
  isOpen : IsOpen U
  isCompact : IsCompact K
  sub : U ⊆ K
  cont : ContinuousOn g K
  inj : ∀ u ∈ U, ∀ k ∈ K, g k = g u → k = u
  isOpen_image : IsOpen (g '' U)

namespace Param
variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] [Nonempty E]
  (P : Param E X)

omit [T2Space X] [Nonempty E] in
lemma injOn : InjOn P.g P.U := fun _ ha b hb h => P.inj b hb _ (P.sub ha) h

omit [Nonempty E] in
lemma isOpenMap_aux {V : Set E} (hV : IsOpen V) (hVU : V ⊆ P.U) : IsOpen (P.g '' V) := by
  have : P.g '' V = P.g '' P.U \ P.g '' (P.K \ V) := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨v, hVU hv, rfl⟩, ?_⟩
      rintro ⟨k, hk, e⟩
      exact hk.2 (P.inj v (hVU hv) k hk.1 e ▸ hv)
    · rintro ⟨⟨u, hu, rfl⟩, h⟩
      by_contra hn
      exact h ⟨u, ⟨P.sub hu, fun hv => hn ⟨u, hv, rfl⟩⟩, rfl⟩
  rw [this]
  exact P.isOpen_image.sdiff ((P.isCompact.diff hV).image_of_continuousOn
    (P.cont.mono sdiff_subset)).isClosed

/-- The parametrization as a partial homeomorphism. -/
def oph : OpenPartialHomeomorph E X :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (P.injOn.toPartialEquiv P.g P.U)
    (P.cont.mono P.sub) (fun W hW => by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
      convert P.isOpenMap_aux (hV.inter P.isOpen) inter_subset_right using 1
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, ⟨hu, u.2⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu.2⟩, hu.1, rfl⟩) P.isOpen

@[simp] lemma oph_apply (u : E) : P.oph u = P.g u := rfl
@[simp] lemma oph_source : P.oph.source = P.U := rfl
@[simp] lemma oph_target : P.oph.target = P.g '' P.U := rfl
lemma oph_symm_apply {u : E} (hu : u ∈ P.U) : P.oph.symm (P.g u) = u := P.oph.left_inv hu

end Param

/-! ### Locally constant differences -/

lemma eq_of_coe_eq {x y : ℝ} (h : (x : UnitAddCircle) = y) (hd : |x - y| < 1) : x = y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  rw [← hn, abs_lt] at hd
  have : n = 0 := by
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hd.1
    have h2 : n < 1 := by exact_mod_cast hd.2
    omega
  subst this; simp at hn; linarith

/-- A continuous map that is a translation modulo `ℤ²` is locally a translation. -/
lemma affineNear_of_torus {T : Plane → Plane} {p : Plane} (hT : ContinuousAt T p)
    (h : ∀ᶠ z in 𝓝 p, ((T z).1 : UnitAddCircle) = z.1 ∧ ((T z).2 : UnitAddCircle) = z.2) :
    AffineNear T 1 p := by
  refine ⟨T p - p, ?_⟩
  have h0 := h.self_of_nhds
  have c : ContinuousAt (fun z => T z - z) p := hT.sub continuousAt_id
  filter_upwards [h, Metric.tendsto_nhds.1 c 1 one_pos] with z hz hd
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
  have e1 := eq_of_coe_eq (x := (T z - z).1) (y := (T p - p).1)
    (by simp [AddCircle.coe_sub, hz.1, h0.1]) hd.1
  have e2 := eq_of_coe_eq (x := (T z - z).2) (y := (T p - p).2)
    (by simp [AddCircle.coe_sub, hz.2, h0.2]) hd.2
  rw [act_one, ← Prod.ext e1 e2]; abel

variable {A B Q : Type} {G : Fried.Gluing A B Q}

namespace Space

/-- Whether a coordinate is interior. -/
def Inner (x : ℝ) : Prop := 0 < x ∧ x < 1

lemma wrap_eq_zero_iff {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : wrap x = 0 ↔ ¬ Inner x := by
  unfold wrap Inner; split_ifs with h
  · simp [h]
  · exact ⟨fun e => by simp [e], fun hn => by
      by_contra e; exact hn ⟨lt_of_le_of_ne hx.1 (Ne.symm e), lt_of_le_of_ne hx.2 h⟩⟩

lemma nf_of_inner_snd (q : Q) {p : Plane} (h : Inner p.2) :
    nf G q p = ((nfX G q p.1).1, ((nfX G q p.1).2, p.2)) := by
  simp [nf, nfY, h.2.ne, h.1.ne']

lemma nf_of_inner_fst (q : Q) {p : Plane} (h : Inner p.1) :
    nf G q p = ((nfY G q p.2).1, (p.1, (nfY G q p.2).2)) := by
  simp [nf, nfX, h.2.ne, h.1.ne']

lemma wrap_cases {a b : ℝ} (e : wrap a = wrap b) : a = b ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  unfold wrap at e; split_ifs at e <;> simp_all

lemma eq_of_wrap_eq {a b : ℝ} (ha : Inner a) (e : wrap a = wrap b) : a = b := by
  rcases wrap_cases e with e | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact e
  · exact absurd ha.2 (lt_irrefl _)
  · exact absurd ha.1 (lt_irrefl _)

/-- Equality of points off the vertices. -/
lemma pt_eq_cases {q r : Q} {x y x' y' : ℝ} (hp : (x, y) ∈ unitSq) (hp' : (x', y') ∈ unitSq)
    (hin : Inner x ∨ Inner y) (h : pt G q (x, y) = pt G r (x', y')) :
    (q = r ∧ x = x' ∧ y = y') ∨ (x = 1 ∧ x' = 0 ∧ r = G.right q ∧ y = y') ∨
    (x = 0 ∧ x' = 1 ∧ q = G.right r ∧ y = y') ∨
    (y = 1 ∧ y' = 0 ∧ r = G.up q ∧ x = x') ∨
    (y = 0 ∧ y' = 1 ∧ q = G.up r ∧ x = x') := by
  obtain ⟨w1, w2⟩ := wrap_eq_of_pt_eq hp hp' h
  rw [pt_eq_iff hp hp'] at h
  simp only at w1 w2
  rcases hin with hin | hin
  · obtain rfl := eq_of_wrap_eq hin w1
    rw [nf_of_inner_fst _ hin, nf_of_inner_fst _ hin] at h
    rcases wrap_cases w2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨?_, rfl, rfl⟩
      by_cases hy : y = 1
      · simpa [nfY, hy] using h
      · simpa [nfY, hy] using h
    · simp [nfY] at h; simp [h]
    · simp [nfY] at h; simp [h]
  · obtain rfl := eq_of_wrap_eq hin w2
    rw [nf_of_inner_snd _ hin, nf_of_inner_snd _ hin] at h
    rcases wrap_cases w1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; refine ⟨?_, rfl, rfl⟩
      by_cases hx : x = 1
      · simpa [nfX, hx] using h
      · simpa [nfX, hx] using h
    · simp [nfX] at h; simp [h]
    · simp [nfX] at h; simp [h]

/-! ### Windows -/

/-- Development of cell `q` and its right and upper neighbors. -/
def dev (G : Fried.Gluing A B Q) (q : Q) (p : Plane) : Space G :=
  if 1 < p.1 then pt G (G.right q) (p.1 - 1, p.2)
  else if 1 < p.2 then pt G (G.up q) (p.1, p.2 - 1) else pt G q p

/-- Offsets of the three windows attached to a cell. -/
def off : Fin 3 → Plane
  | 0 => (0, 0)
  | 1 => (1 / 2, 0)
  | 2 => (0, 1 / 2)

lemma off_cases (i : Fin 3) : off i = (0, 0) ∨ off i = (1 / 2, 0) ∨ off i = (0, 1 / 2) := by
  fin_cases i <;> simp [off]

def winU (i : Fin 3) : Set Plane := Ioo (off i).1 ((off i).1 + 1) ×ˢ Ioo (off i).2 ((off i).2 + 1)
def winK (i : Fin 3) : Set Plane := Icc (off i).1 ((off i).1 + 1) ×ˢ Icc (off i).2 ((off i).2 + 1)

lemma winU_sub (i : Fin 3) : winU i ⊆ winK i :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

lemma isOpen_winU (i : Fin 3) : IsOpen (winU i) := isOpen_Ioo.prod isOpen_Ioo

lemma dev_self (q : Q) {p : Plane} (hp : p ∈ unitSq) : dev G q p = pt G q p := by
  simp [dev, not_lt.2 hp.1.2, not_lt.2 hp.2.2]

lemma dev_right (q : Q) {x y : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) 1) :
    dev G q (x, y) = pt G (G.right q) (x - 1, y) := by
  rcases hx.1.eq_or_lt with e | e
  · subst e
    rw [dev_self q ⟨one_mem01, hy⟩, pt_right q hy, sub_self]
  · simp [dev, e]

lemma dev_up (q : Q) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (1 : ℝ) 2) :
    dev G q (x, y) = pt G (G.up q) (x, y - 1) := by
  rcases hy.1.eq_or_lt with e | e
  · subst e
    rw [dev_self q ⟨hx, one_mem01⟩, pt_up q hx, sub_self]
  · simp [dev, e, not_lt.2 hx.2]

/-- The three pieces of a development: cell and translation. -/
def piece (G : Fried.Gluing A B Q) (q : Q) : Fin 3 → Q × Plane
  | 0 => (q, 0)
  | 1 => (G.right q, (1, 0))
  | 2 => (G.up q, (0, 1))

@[simp] lemma piece0 (q : Q) : piece G q 0 = (q, 0) := rfl
@[simp] lemma piece1 (q : Q) : piece G q 1 = (G.right q, (1, 0)) := rfl
@[simp] lemma piece2 (q : Q) : piece G q 2 = (G.up q, (0, 1)) := rfl

lemma fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

lemma winK_bounds {i : Fin 3} {p : Plane} (hp : p ∈ winK i) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 3 / 2 ∧ p.2 ≤ 3 / 2 ∧ (p.1 ≤ 1 ∨ p.2 ≤ 1) := by
  simp only [winK, mem_prod, mem_Icc] at hp
  rcases off_cases i with e | e | e <;> rw [e] at hp <;> simp only at hp
  · exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inr (by linarith)⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith, Or.inl (by linarith)⟩

lemma dev_piece (q : Q) {i : Fin 3} (k : Fin 3) {p : Plane} (hp : p ∈ winK i)
    (hk : p - (piece G q k).2 ∈ unitSq) : dev G q p = pt G (piece G q k).1 (p - (piece G q k).2) := by
  obtain ⟨x, y⟩ := p
  rcases fin3 k with rfl | rfl | rfl <;> simp only [piece0, piece1, piece2, sub_zero, Prod.mk_sub_mk] at hk ⊢
  · exact dev_self q hk
  · rw [mem_unitSq] at hk; exact dev_right q ⟨by linarith [hk.1.1], by linarith [hk.1.2]⟩ hk.2
  · rw [mem_unitSq] at hk; exact dev_up q hk.1 ⟨by linarith [hk.2.1], by linarith [hk.2.2]⟩

lemma exists_piece (q : Q) {i : Fin 3} {p : Plane} (hp : p ∈ winK i) :
    ∃ k, p - (piece G q k).2 ∈ unitSq := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := winK_bounds hp
  by_cases h1 : 1 < p.1
  · exact ⟨1, by simp [piece, mem_unitSq]; refine ⟨⟨by linarith, by linarith⟩, b2, by rcases b5 with h | h <;> linarith⟩⟩
  by_cases h2 : 1 < p.2
  · exact ⟨2, by simp [piece, mem_unitSq]; exact ⟨⟨b1, by linarith⟩, by linarith, by linarith⟩⟩
  · exact ⟨0, by simp [piece, mem_unitSq]; exact ⟨⟨b1, by linarith⟩, b2, by linarith⟩⟩

lemma continuousOn_dev (q : Q) (i : Fin 3) : ContinuousOn (dev G q) (winK i) := by
  have : winK i = ⋃ k : Fin 3, winK i ∩ (fun p => p - (piece G q k).2) ⁻¹' unitSq := by
    ext p; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun h => (exists_piece (G := G) q h).imp fun _ => And.intro h, fun ⟨_, h⟩ => h.1⟩
  rw [this]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun k => ?_) fun k => ?_
  · exact (isClosed_Icc.prod isClosed_Icc).inter
      ((isClosed_Icc.prod isClosed_Icc).preimage (by fun_prop))
  · exact ContinuousOn.congr (f := fun p => pt G (piece G q k).1 (p - (piece G q k).2))
      (by fun_prop) fun p hp => dev_piece q k hp.1 hp.2

lemma torus_dev (q : Q) {i : Fin 3} {p : Plane} (hp : p ∈ winK i) :
    torus (dev G q p) = ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle)) := by
  obtain ⟨k, hk⟩ := exists_piece (G := G) q hp
  rw [dev_piece q k hp hk, torus_pt _ hk]
  rcases fin3 k with rfl | rfl | rfl <;> simp [AddCircle.coe_sub, coe_one_circle]

lemma winU_bounds {i : Fin 3} {p : Plane} (hp : p ∈ winU i) :
    0 < p.1 ∧ 0 < p.2 ∧ ((p.1 < 1 ∧ p.2 < 1) ∨ (1 / 2 < p.1 ∧ p.1 < 3 / 2 ∧ p.2 < 1) ∨
      (1 / 2 < p.2 ∧ p.2 < 3 / 2 ∧ p.1 < 1)) := by
  simp only [winU, mem_prod, mem_Ioo] at hp
  rcases off_cases i with e | e | e <;> rw [e] at hp <;> simp only at hp
  · exact ⟨by linarith, by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨by linarith, by linarith, Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)⟩
  · exact ⟨by linarith, by linarith, Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)⟩

lemma inner_piece (q : Q) {i : Fin 3} (k : Fin 3) {p : Plane} (hp : p ∈ winU i)
    (hk : p - (piece G q k).2 ∈ unitSq) :
    Inner (p - (piece G q k).2).1 ∨ Inner (p - (piece G q k).2).2 := by
  have := winU_bounds hp
  rw [mem_unitSq] at hk
  rcases fin3 k with rfl | rfl | rfl <;> simp [Inner] at hk ⊢ <;>
    rcases this.2.2 with h | h | h <;> first | (left; constructor <;> linarith) | (right; constructor <;> linarith)

/-- Points of a window have the expected representations. -/
lemma dev_eq_iff (q : Q) {i : Fin 3} {p : Plane} (hp : p ∈ winU i) {r : Q} {z : Plane}
    (hz : z ∈ unitSq) : dev G q p = pt G r z ↔ ∃ k, (piece G q k).1 = r ∧ p - (piece G q k).2 = z := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_piece (G := G) q (winU_sub i hp)
    rw [dev_piece q k (winU_sub i hp) hk] at h
    have hin := inner_piece q k hp hk
    have hb := winU_bounds hp
    obtain ⟨x, y⟩ := p; obtain ⟨u, v⟩ := z
    simp only at hb
    rcases fin3 k with rfl | rfl | rfl <;>
      simp only [piece0, piece1, piece2, sub_zero, Prod.mk_sub_mk] at hk hin h
    · rcases pt_eq_cases hk hz hin h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, -⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, -⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · linarith
      · exact ⟨2, by simp⟩
      · linarith
    · have hk' := mem_unitSq.1 hk; simp only at hk'
      rcases pt_eq_cases hk hz hin h with ⟨rfl, rfl, rfl⟩ | ⟨e, -⟩ | ⟨e, rfl, e', rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · exact ⟨1, by simp⟩
      · rcases hb.2.2 with h | h | h <;> linarith
      · obtain rfl := G.right.injective e'
        exact ⟨0, by simp; linarith⟩
      · rcases hb.2.2 with h | h | h <;> linarith
      · linarith
    · have hk' := mem_unitSq.1 hk; simp only at hk'
      rcases pt_eq_cases hk hz hin h with ⟨rfl, rfl, rfl⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, rfl, e', rfl⟩
      · exact ⟨2, by simp⟩
      · rcases hb.2.2 with h | h | h <;> linarith
      · linarith
      · rcases hb.2.2 with h | h | h <;> linarith
      · obtain rfl := G.up.injective e'
        exact ⟨0, by simp; linarith⟩
  · rintro ⟨k, rfl, rfl⟩; exact dev_piece q k (winU_sub i hp) hz

lemma dev_inj (q : Q) {i : Fin 3} {p p' : Plane} (hp : p ∈ winU i) (hp' : p' ∈ winK i)
    (h : dev G q p' = dev G q p) : p' = p := by
  have t := congrArg torus h
  rw [torus_dev q hp', torus_dev q (winU_sub i hp), Prod.mk.injEq] at t
  simp only [winU, winK, mem_prod, mem_Ioo, mem_Icc] at hp hp'
  exact Prod.ext (eq_of_coe_eq t.1 (abs_lt.2 ⟨by linarith, by linarith⟩))
    (eq_of_coe_eq t.2 (abs_lt.2 ⟨by linarith, by linarith⟩))

open Classical in
lemma isOpen_dev_image (q : Q) (i : Fin 3) : IsOpen (dev G q '' winU i) := by
  refine isOpen_iff.2 fun r => ⟨⋃ k ∈ {k | (piece G q k).1 = r},
    (fun z => z + (piece G q k).2) ⁻¹' winU i, ?_, fun z hz => ?_⟩
  · exact isOpen_biUnion fun k _ => (isOpen_winU i).preimage (by fun_prop)
  · simp only [mem_image, mem_iUnion, mem_setOf_eq, mem_preimage, exists_prop]
    constructor
    · rintro ⟨p, hp, e⟩
      obtain ⟨k, rfl, rfl⟩ := (dev_eq_iff q hp hz).1 e
      exact ⟨k, rfl, by simpa using hp⟩
    · rintro ⟨k, rfl, hk⟩
      exact ⟨_, hk, (dev_eq_iff q hk hz).2 ⟨k, rfl, by simp⟩⟩

/-- The window `i` at cell `q`. -/
def window (G : Fried.Gluing A B Q) (q : Q) (i : Fin 3) : Param Plane (Space G) where
  g := dev G q
  U := winU i
  K := winK i
  isOpen := isOpen_winU i
  isCompact := isCompact_Icc.prod isCompact_Icc
  sub := winU_sub i
  cont := continuousOn_dev q i
  inj _ hp _ hp' h := dev_inj q hp hp' h
  isOpen_image := isOpen_dev_image q i

/-- The chart of window `i` at cell `q`. -/
def chart (G : Fried.Gluing A B Q) (q : Q) (i : Fin 3) : Chart (Space G) := (window G q i).oph.symm

lemma chart_source (q : Q) (i : Fin 3) : (chart G q i).source = dev G q '' winU i := rfl
lemma chart_target (q : Q) (i : Fin 3) : (chart G q i).target = winU i := rfl
lemma chart_symm_apply (q : Q) (i : Fin 3) (p : Plane) : (chart G q i).symm p = dev G q p := rfl
lemma chart_dev (q : Q) {i : Fin 3} {p : Plane} (hp : p ∈ winU i) : chart G q i (dev G q p) = p :=
  (window G q i).oph_symm_apply hp

lemma winU_zero : winU 0 = openSq := by simp [winU, off, openSq]

lemma chart_pt (q : Q) {p : Plane} (hp : p ∈ openSq) : chart G q 0 (pt G q p) = p := by
  rw [← dev_self q ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩]
  exact chart_dev q (winU_zero.symm ▸ hp : p ∈ winU 0)

lemma pt_mem_chart (q : Q) {p : Plane} (hp : p ∈ openSq) : pt G q p ∈ (chart G q 0).source :=
  ⟨p, (winU_zero.symm ▸ hp : p ∈ winU 0), dev_self q ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩⟩

lemma isOpen_openSq : IsOpen openSq := isOpen_Ioo.prod isOpen_Ioo

/-- The translation atlas. -/
def atlas (G : Fried.Gluing A B Q) : Set (Chart (Space G)) := {e | ∃ q i, e = chart G q i}

lemma torus_chart (q : Q) (i : Fin 3) {x : Space G} (hx : x ∈ (chart G q i).source) :
    torus x = (((chart G q i x).1 : UnitAddCircle), ((chart G q i x).2 : UnitAddCircle)) := by
  rw [chart_source] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [chart_dev q hp, torus_dev q (winU_sub i hp)]

lemma chart_transition (q r : Q) (i j : Fin 3) {x : Space G}
    (hx : x ∈ (chart G q i).source ∩ (chart G r j).source) :
    AffineNear (fun p => chart G r j ((chart G q i).symm p)) 1 (chart G q i x) := by
  have hn := transition_mem_nhds hx
  refine affineNear_of_torus ?_ ?_
  · exact ((chart G r j).continuousAt (by simpa [(chart G q i).left_inv hx.1] using hx.2)).comp
      ((chart G q i).continuousAt_symm ((chart G q i).map_source hx.1))
  · filter_upwards [hn] with z hz
    have := torus_chart r j hz.2
    rw [chart_symm_apply, torus_dev q (winU_sub i hz.1), Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- The vertices of the glued space. -/
def verts (G : Fried.Gluing A B Q) : Set (Space G) := range fun q => pt G q (0, 0)

lemma pt_mem_verts {q : Q} {p : Plane} (hp : p ∈ unitSq) :
    pt G q p ∈ verts G ↔ ¬ Inner p.1 ∧ ¬ Inner p.2 := by
  rw [← wrap_eq_zero_iff hp.1, ← wrap_eq_zero_iff hp.2]
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSq := ⟨zero_mem01, zero_mem01⟩
  constructor
  · rintro ⟨r, e⟩
    simpa using (wrap_eq_of_pt_eq hp h0 e.symm)
  · rintro ⟨h1, h2⟩
    have := norm_pt (G := G) q hp
    refine ⟨(nf G q p).1, ?_⟩
    have e : (nf G q p).2 = (0, 0) := by rw [nf_snd, h1, h2]
    show pt G _ _ = _
    rw [← e, ← this, pt_norm]

lemma exists_chart {x : Space G} (hx : x ∉ verts G) : ∃ q i, x ∈ (chart G q i).source := by
  have hm := norm_mem x; have hm' := norm_mem' x
  rw [← pt_norm x] at hx ⊢
  rw [pt_mem_verts hm'] at hx
  generalize norm x = a at *
  obtain ⟨q, u, v⟩ := a
  dsimp only at *
  rw [mem_prod, mem_Ico, mem_Ico] at hm
  dsimp only at hm
  by_cases hu : u = 0
  · subst hu
    have hv : Inner v := by by_contra h; exact hx ⟨fun h' => h'.1.false, h⟩
    refine ⟨G.right.symm q, 1, (1, v), ?_, ?_⟩
    · show (1 / 2 < (1:ℝ) ∧ (1:ℝ) < 1 / 2 + 1) ∧ (0 < v ∧ v < 0 + 1)
      exact ⟨by norm_num, hv.1, by linarith [hv.2]⟩
    · show dev G _ _ = _
      rw [dev_right _ ⟨le_rfl, one_le_two⟩ hm'.2]; simp
  by_cases hv : v = 0
  · subst hv
    have hu : Inner u := by by_contra h; exact hx ⟨h, fun h' => h'.1.false⟩
    refine ⟨G.up.symm q, 2, (u, 1), ?_, ?_⟩
    · show (0 < u ∧ u < 0 + 1) ∧ (1 / 2 < (1:ℝ) ∧ (1:ℝ) < 1 / 2 + 1)
      exact ⟨⟨hu.1, by linarith [hu.2]⟩, by norm_num⟩
    · show dev G _ _ = _
      rw [dev_up _ hm'.1 ⟨le_rfl, one_le_two⟩]; simp
  exact ⟨q, 0, pt_mem_chart q ⟨⟨lt_of_le_of_ne hm.1.1 (Ne.symm hu), hm.1.2⟩,
    ⟨lt_of_le_of_ne hm.2.1 (Ne.symm hv), hm.2.2⟩⟩⟩

end Space
end
end Fried.Surface
