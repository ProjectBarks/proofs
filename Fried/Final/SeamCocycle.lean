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

public import Fried.Final.GeoSeams
public import Fried.Final.GridWalk
public import Fried.Final.ClosedGlue

/-! Transports between tiles of a tiling at their common points. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Final

open Set Filter Topology Fried.Growth

noncomputable section

open Classical

lemma co_swap {α : Type} (d : Bool) (p : α × α) : co d p.swap = co (!d) p := by cases d <;> rfl

lemma mem_rect_iff (d : Bool) {w p : Plane} :
    p ∈ rect w ↔ co d p ∈ Icc 0 (co d w) ∧ co (!d) p ∈ Icc 0 (co (!d) w) := by
  cases d; exacts [Iff.rfl, and_comm]

lemma mem_orect_iff (d : Bool) {w p : Plane} :
    p ∈ orect w ↔ co d p ∈ Ioo 0 (co d w) ∧ co (!d) p ∈ Ioo 0 (co (!d) w) := by
  cases d; exacts [Iff.rfl, and_comm]

lemma sc_mem {l : ℝ} (hl : 0 ≤ l) (s : Bool) : sc l s ∈ Icc 0 l := by
  cases s <;> simp [sc, hl]

lemma sc_inj {l : ℝ} (hl : 0 < l) {s s' : Bool} (h : sc l s = sc l s') : s = s' := by
  cases s <;> cases s' <;> simp [sc] at h ⊢ <;> linarith

lemma sc_notMem {l : ℝ} (s : Bool) : sc l s ∉ Ioo 0 l := by cases s <;> simp [sc]

lemma exists_sc {l t : ℝ} (h : t ∈ Icc 0 l) (h' : t ∉ Ioo 0 l) : ∃ s, t = sc l s := by
  rcases h.1.eq_or_lt with e | e
  · exact ⟨false, e.symm⟩
  · exact ⟨true, le_antisymm h.2 (not_lt.1 fun h2 => h' ⟨e, h2⟩)⟩

variable {S : Surface} {F : FlatStructure S} {ι E : Type} [Fintype E]

namespace Tiling
variable (T : Tiling F ι)

lemma len_pos (i : ι) (d : Bool) : 0 < T.len i d := by
  cases d; exacts [(T.pos i).2, (T.pos i).1]

lemma mem_box (d : Bool) {i : ι} {p : Plane} :
    p ∈ T.box i ↔ co d p ∈ Icc 0 (T.len i d) ∧ co (!d) p ∈ Icc 0 (T.len i (!d)) := by
  rw [box, mem_rect_iff d, co_swap, co_swap]; rfl

lemma swap_mem {i : ι} {p : Plane} : p.swap ∈ rect (T.sz i) ↔ p ∈ T.box i := and_comm

lemma gp_inj {i : ι} {p q : Plane} (hp : p ∈ T.box i) (hq : q ∈ T.box i)
    (h : T.gp i p = T.gp i q) : p = q :=
  Prod.swap_injective (T.inj i ((T.swap_mem).2 hp) ((T.swap_mem).2 hq) h)

lemma isCompact_box (i : ι) : IsCompact (T.box i) := isCompact_Icc.prod isCompact_Icc

lemma cont_gp (i : ι) : ContinuousOn (T.gp i) (T.box i) :=
  (T.cont i).comp continuous_swap.continuousOn fun _ h => (T.swap_mem).2 h

lemma exists_side {i j : ι} {p q : Plane} (hp : p ∈ T.box i) (hq : q ∈ T.box j)
    (h : T.gp i p = T.gp j q) (hij : i ≠ j) :
    ∃ d s, co d p = sc (T.len i d) s := by
  by_contra hc
  push Not at hc
  have hin : ∀ d, co d p ∈ Ioo 0 (T.len i d) := fun d => by
    by_contra h2
    obtain ⟨s, hs⟩ := exists_sc ((T.mem_box d).1 hp).1 h2
    exact hc d s hs
  exact hij (T.disj i j p.swap ⟨hin true, hin false⟩ q.swap ((T.swap_mem).2 hq) h)

end Tiling

namespace Seams
variable (Z : Seams ι E)

lemma cm_mem {e : E} {t : ℝ} (ht : t ∈ Icc (Z.lo e) (Z.hi e)) :
    Z.cm e t ∈ Icc (Z.lo (Z.mt e)) (Z.hi (Z.mt e)) := by
  have := Z.mt_len e
  obtain ⟨h1, h2⟩ := ht
  unfold cm; split_ifs <;> constructor <;> linarith

lemma cm_mem' {e : E} {t : ℝ} (ht : t ∈ Ioo (Z.lo e) (Z.hi e)) :
    Z.cm e t ∈ Ioo (Z.lo (Z.mt e)) (Z.hi (Z.mt e)) := by
  have := Z.mt_len e
  obtain ⟨h1, h2⟩ := ht
  unfold cm; split_ifs <;> constructor <;> linarith

lemma cm_cm (e : E) (t : ℝ) : Z.cm (Z.mt e) (Z.cm e t) = t := by
  have := Z.mt_len e
  unfold cm; rw [Z.mt_mt, Z.fl_mt]; split_ifs <;> linarith

lemma cm_en (e : E) (b : Bool) : Z.cm e (Z.en e b) = Z.en (Z.mt e) (xor b (Z.fl e)) := by
  have := Z.mt_len e
  unfold cm en; cases b <;> cases Z.fl e <;> simp <;> linarith

lemma en_mem (e : E) (b : Bool) : Z.en e b ∈ Icc (Z.lo e) (Z.hi e) := by
  cases b <;> simp [en, (Z.lt e).le]

lemma en_notMem (e : E) (b : Bool) : Z.en e b ∉ Ioo (Z.lo e) (Z.hi e) := by
  cases b <;> simp [en]

lemma mem_or_en {e : E} {t : ℝ} (ht : t ∈ Icc (Z.lo e) (Z.hi e)) :
    t ∈ Ioo (Z.lo e) (Z.hi e) ∨ ∃ b, t = Z.en e b := by
  by_cases h1 : t = Z.lo e
  · exact .inr ⟨false, h1⟩
  by_cases h2 : t = Z.hi e
  · exact .inr ⟨true, h2⟩
  exact .inl ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩

lemma co_pt (e : E) (t : ℝ) :
    co (Z.side e).2.1 (Z.pt e t) = sc (Z.len (Z.side e).1 (Z.side e).2.1) (Z.side e).2.2 :=
  co_mk2 _ _ _

lemma co_pt' (e : E) (t : ℝ) : co (!(Z.side e).2.1) (Z.pt e t) = t := co_mk2' _ _ _

lemma eq_of_mem {e e' : E} {t : ℝ} (hs : Z.side e = Z.side e')
    (h : t ∈ Ioo (Z.lo e) (Z.hi e)) (h' : t ∈ Icc (Z.lo e') (Z.hi e')) : e = e' := by
  by_contra hne
  rcases Z.sep e e' hs hne with a | a <;> linarith [h.1, h.2, h'.1, h'.2]

end Seams

namespace GeoSeams
variable {T : Tiling F ι} (H : GeoSeams T E)

lemma pt_mem {e : E} {t : ℝ} (ht : t ∈ Icc (H.Z.lo e) (H.Z.hi e)) :
    H.Z.pt e t ∈ T.box (H.Z.side e).1 := by
  rw [T.mem_box (H.Z.side e).2.1, Seams.co_pt, Seams.co_pt', ← H.len_eq]
  exact ⟨sc_mem (H.Z.len_pos _ _).le _, (H.lo_nonneg e).trans ht.1, ht.2.trans (H.hi_le e)⟩

/-- The image of `t` along `e`. -/
def im (e : E) (t : ℝ) : S := T.gp (H.Z.side e).1 (H.Z.pt e t)

/-- The vertices of the tiling. -/
def V : Set S := range fun eb : E × Bool => H.im eb.1 (H.Z.en eb.1 eb.2)

lemma finite_V : H.V.Finite := finite_range _

lemma im_cm {e : E} {t : ℝ} (ht : t ∈ Icc (H.Z.lo e) (H.Z.hi e)) :
    H.im (H.Z.mt e) (H.Z.cm e t) = H.im e t := (H.glue e t ht).symm

lemma exists_on {i : ι} {p : Plane} (hp : p ∈ T.box i) {d s : Bool}
    (hs : co d p = sc (T.len i d) s) :
    ∃ e, H.Z.side e = (i, d, s) ∧ co (!d) p ∈ Icc (H.Z.lo e) (H.Z.hi e) ∧
      H.Z.pt e (co (!d) p) = p := by
  obtain ⟨e, he, ht⟩ := H.covers (i, d, s) (co (!d) p) (by rw [H.len_eq]; exact ((T.mem_box d).1 hp).2)
  refine ⟨e, he, ht, ?_⟩
  rw [Seams.pt, he, spt, H.len_eq]
  exact ext2 d (by simp [hs]) (by simp)

/-- A point of a tile on a side, not interior to its piece, is a vertex. -/
lemma mem_V_of_en (e : E) (b : Bool) : H.im e (H.Z.en e b) ∈ H.V := ⟨(e, b), rfl⟩

lemma side_of_pt {e : E} {d s : Bool} {t : ℝ} (hd : d ≠ (H.Z.side e).2.1)
    (h : co d (H.Z.pt e t) = sc (H.Z.len (H.Z.side e).1 d) s) :
    t = sc (H.Z.len (H.Z.side e).1 (!(H.Z.side e).2.1)) s := by
  rw [Bool.eq_not_of_ne hd] at h
  rwa [Seams.co_pt'] at h

/-- An interior point of a piece lies on no other piece of its tile. -/
lemma eq_of_pt {e e' : E} {t t' : ℝ} (hi : (H.Z.side e).1 = (H.Z.side e').1)
    (ht : t ∈ Ioo (H.Z.lo e) (H.Z.hi e)) (h : H.Z.pt e t = H.Z.pt e' t')
    (ht' : t' ∈ Icc (H.Z.lo e') (H.Z.hi e')) : e = e' ∧ t = t' := by
  have h1 := H.Z.co_pt e' t'
  rw [← h, ← hi] at h1
  by_cases hd : (H.Z.side e').2.1 = (H.Z.side e).2.1
  · rw [hd, Seams.co_pt] at h1
    have hs := sc_inj (H.Z.len_pos _ _) h1
    have hside : H.Z.side e = H.Z.side e' := Wt.side_eq hi hd.symm hs
    have h2 := H.Z.co_pt' e' t'
    rw [← h, hd, Seams.co_pt'] at h2
    subst h2
    exact ⟨H.Z.eq_of_mem hside ht ht', rfl⟩
  · have h3 := H.side_of_pt hd h1
    have h4 : t ∈ Ioo 0 (H.Z.len (H.Z.side e).1 (!(H.Z.side e).2.1)) :=
      ⟨(H.lo_nonneg e).trans_lt ht.1, ht.2.trans_le (H.hi_le e)⟩
    rw [h3] at h4
    exact absurd h4 (sc_notMem _)

lemma pt_eq_of_im {e e' : E} {t t' : ℝ} (hi : (H.Z.side e).1 = (H.Z.side e').1)
    (ht : t ∈ Icc (H.Z.lo e) (H.Z.hi e)) (ht' : t' ∈ Icc (H.Z.lo e') (H.Z.hi e'))
    (h : H.im e t = H.im e' t') : H.Z.pt e t = H.Z.pt e' t' := by
  have := H.pt_mem ht'
  unfold im at h
  rw [← hi] at this h
  exact T.gp_inj (H.pt_mem ht) this h

lemma notMem_V {e : E} {t : ℝ} (ht : t ∈ Ioo (H.Z.lo e) (H.Z.hi e)) : H.im e t ∉ H.V := by
  rintro ⟨⟨e', b⟩, h⟩
  have ht' := Ioo_subset_Icc_self ht
  have hb := H.Z.en_mem e' b
  rcases H.only e t ht _ _ (H.pt_mem hb) h with hi | hi
  · obtain ⟨rfl, e2⟩ := H.eq_of_pt hi.symm ht (H.pt_eq_of_im hi.symm ht' hb h.symm) hb
    exact H.Z.en_notMem e b (e2 ▸ ht)
  · have h' : H.im e' (H.Z.en e' b) = H.im (H.Z.mt e) (H.Z.cm e t) := h.trans (H.im_cm ht').symm
    have hc := H.Z.cm_mem' ht
    obtain ⟨e1, e2⟩ := H.eq_of_pt hi.symm hc
      (H.pt_eq_of_im hi.symm (Ioo_subset_Icc_self hc) hb h'.symm) hb
    rw [← e1] at e2
    exact H.Z.en_notMem _ b (e2 ▸ hc)

/-- A common point of two tiles off the vertices is interior to a piece joining them. -/
lemma exists_inner {i j : ι} {p q : Plane} (hp : p ∈ T.box i) (hq : q ∈ T.box j)
    (h : T.gp i p = T.gp j q) (hij : i ≠ j) (hV : T.gp i p ∉ H.V) :
    ∃ e t, (H.Z.side e).1 = i ∧ (H.Z.side (H.Z.mt e)).1 = j ∧ t ∈ Ioo (H.Z.lo e) (H.Z.hi e) ∧
      H.Z.pt e t = p ∧ H.Z.pt (H.Z.mt e) (H.Z.cm e t) = q := by
  obtain ⟨d, s, hs⟩ := T.exists_side hp hq h hij
  obtain ⟨e, he, ht, hpt⟩ := H.exists_on hp hs
  have hi : (H.Z.side e).1 = i := by rw [he]
  have him : H.im e (co (!d) p) = T.gp i p := by rw [im, hi, hpt]
  rcases H.Z.mem_or_en ht with ht | ⟨b, hb⟩
  · have hj : (H.Z.side (H.Z.mt e)).1 = j :=
      ((H.only e _ ht j q hq (h.symm.trans him.symm)).resolve_left (hi ▸ hij.symm)).symm
    refine ⟨e, _, hi, hj, ht, hpt, ?_⟩
    have := H.im_cm (Ioo_subset_Icc_self ht)
    have hm := H.pt_mem (H.Z.cm_mem (Ioo_subset_Icc_self ht))
    rw [him, h, im, hj] at this
    rw [hj] at hm
    exact T.gp_inj hm hq this
  · rw [hb] at him
    exact absurd (him ▸ H.mem_V_of_en e b) hV


/-- The coordinate of `x` in tile `i`. -/
def crd (i : ι) (x : S) : Plane := Function.invFunOn (T.gp i) (T.box i) x

lemma crd_gp {i : ι} {p : Plane} (hp : p ∈ T.box i) : crd (T := T) i (T.gp i p) = p := by
  have h : ∃ a ∈ T.box i, T.gp i a = T.gp i p := ⟨p, hp, rfl⟩
  exact T.gp_inj (Function.invFunOn_mem h) hp (Function.invFunOn_eq h)

lemma crd_spec {i : ι} {x : S} (h : x ∈ T.gp i '' T.box i) :
    crd (T := T) i x ∈ T.box i ∧ T.gp i (crd (T := T) i x) = x :=
  ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

lemma crd_im {e : E} {t : ℝ} (ht : t ∈ Icc (H.Z.lo e) (H.Z.hi e)) :
    crd (T := T) (H.Z.side e).1 (H.im e t) = H.Z.pt e t := crd_gp (H.pt_mem ht)

lemma im_mem {e : E} {t : ℝ} (ht : t ∈ Icc (H.Z.lo e) (H.Z.hi e)) :
    H.im e t ∈ T.gp (H.Z.side e).1 '' T.box (H.Z.side e).1 := ⟨_, H.pt_mem ht, rfl⟩

/-- `x` is interior to the piece `e` joining `i` to `j`. -/
def Inn (i j : ι) (x : S) (e : E) : Prop :=
  (H.Z.side e).1 = i ∧ (H.Z.side (H.Z.mt e)).1 = j ∧ ∃ t ∈ Ioo (H.Z.lo e) (H.Z.hi e), H.im e t = x

lemma inn_unique {i j : ι} {x : S} {e e' : E} (h : H.Inn i j x e) (h' : H.Inn i j x e') :
    e = e' := by
  obtain ⟨hi, -, t, ht, rfl⟩ := h
  obtain ⟨hi', -, t', ht', he⟩ := h'
  have hi2 := hi.trans hi'.symm
  have a := Ioo_subset_Icc_self ht
  have b := Ioo_subset_Icc_self ht'
  exact (H.eq_of_pt hi2 ht (H.pt_eq_of_im hi2 a b he.symm) b).1

lemma inn_mt {i j : ι} {x : S} {e : E} (h : H.Inn i j x e) : H.Inn j i x (H.Z.mt e) := by
  obtain ⟨hi, hj, t, ht, rfl⟩ := h
  exact ⟨hj, by rwa [H.Z.mt_mt], _, H.Z.cm_mem' ht, H.im_cm (Ioo_subset_Icc_self ht)⟩

lemma exists_inn {i j : ι} {x : S} (hi : x ∈ T.gp i '' T.box i) (hj : x ∈ T.gp j '' T.box j)
    (hij : i ≠ j) (hV : x ∉ H.V) : ∃ e, H.Inn i j x e := by
  obtain ⟨p, hp, rfl⟩ := hi
  obtain ⟨q, hq, h⟩ := hj
  obtain ⟨e, t, a, b, ht, rfl, -⟩ := H.exists_inner hp hq h.symm hij hV
  exact ⟨e, a, b, t, ht, by rw [im, a]⟩

/-- The image of the closed piece `e`. -/
def seg (e : E) : Set S := H.im e '' Icc (H.Z.lo e) (H.Z.hi e)

lemma cont_pt (e : E) : Continuous (H.Z.pt e) := by
  unfold Seams.pt spt mk2; split_ifs <;> fun_prop

lemma isClosed_seg (e : E) : IsClosed (H.seg e) :=
  (isCompact_Icc.image_of_continuousOn ((T.cont_gp _).comp (H.cont_pt e).continuousOn
    fun _ ht => H.pt_mem ht)).isClosed

variable [Finite ι] (W : Wt H.Z)

/-- The grid index at `t` along side `σ`. -/
def idx (σ : Side ι) (t : ℝ) : ℕ := ∑ e ∈ (H.Z.pcs σ).filter fun e => H.Z.hi e ≤ t, W.w e

lemma idx_lo (e : E) : H.idx W (H.Z.side e) (H.Z.lo e) = W.off e := by
  refine Finset.sum_congr (Finset.filter_congr fun f hf => ?_) fun _ _ => rfl
  rw [Seams.mem_pcs] at hf
  have := H.Z.lt f
  refine ⟨fun h => by linarith, fun h => ?_⟩
  rcases H.Z.sep f e hf (fun e' => by rw [e'] at h; exact lt_irrefl _ h) with a | a
  · exact a
  · linarith [H.Z.lt e]

lemma idx_hi (e : E) : H.idx W (H.Z.side e) (H.Z.hi e) = W.off e + W.w e := by
  rw [Wt.off, add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [Finset.mem_insert, Finset.mem_filter, Seams.mem_pcs]
  have := H.Z.lt f; have := H.Z.lt e
  constructor
  · rintro ⟨hf, h⟩
    by_cases hne : f = e
    · exact .inl hne
    refine .inr ⟨hf, ?_⟩
    rcases H.Z.sep f e hf hne with a | a <;> linarith
  · rintro (rfl | ⟨hf, h⟩)
    · exact ⟨rfl, le_rfl⟩
    refine ⟨hf, ?_⟩
    rcases H.Z.sep f e hf (fun e' => by rw [e'] at h; exact lt_irrefl _ h) with a | a <;> linarith

lemma idx_sc (σ : Side ι) (s : Bool) :
    H.idx W σ (sc (H.Z.len σ.1 (!σ.2.1)) s) = W.vs σ.1 (!σ.2.1) s := by
  obtain ⟨i, d, b⟩ := σ
  have hl : ∀ e, H.Z.side e = (i, d, b) → H.Z.hi e ≤ H.Z.len i (!d) := fun e he => by
    have := H.hi_le e; rwa [he] at this
  cases s
  · refine Finset.sum_eq_zero fun e he => ?_
    simp only [Finset.mem_filter, sc] at he
    have := H.lo_nonneg e; have := H.Z.lt e
    simp at he; linarith
  · simp only [Wt.vs, ite_true, idx, sc]
    rw [← W.tot_eq i d b]
    exact congrArg (∑ e ∈ ·, W.w e) (Finset.filter_true_of_mem fun e he =>
      hl e ((Seams.mem_pcs _).1 he))

/-- Coordinate `d` of the grid vertex at `p`. -/
def vc (i : ι) (p : Plane) (d : Bool) : ℕ :=
  if co (!d) p = 0 then H.idx W (i, !d, false) (co d p)
  else if co (!d) p = H.Z.len i (!d) then H.idx W (i, !d, true) (co d p)
  else W.vs i d (decide (co d p = H.Z.len i d))

/-- The grid vertex at a vertex `p` of tile `i`. -/
def vtx (i : ι) (p : Plane) : ℕ × ℕ := (H.vc W i p false, H.vc W i p true)

lemma vc_side {i : ι} {p : Plane} {d s : Bool} (h : co (!d) p = sc (H.Z.len i (!d)) s) :
    H.vc W i p d = H.idx W (i, !d, s) (co d p) := by
  have := (H.Z.len_pos i (!d)).ne'
  cases s <;> simp [sc] at h <;> simp [vc, h, this]

lemma vc_other {i : ι} {p : Plane} {d s : Bool} (h : co d p = sc (H.Z.len i d) s)
    (h' : co (!d) p ∈ Icc 0 (H.Z.len i (!d))) : H.vc W i p d = W.vs i d s := by
  have key : ∀ b, co (!d) p = sc (H.Z.len i (!d)) b → H.vc W i p d = W.vs i d s := fun b hb => by
    rw [H.vc_side W hb, h]
    have := H.idx_sc W (i, !d, b) s
    simpa using this
  by_cases h0 : co (!d) p = 0
  · exact key false h0
  by_cases h1 : co (!d) p = H.Z.len i (!d)
  · exact key true h1
  have := (H.Z.len_pos i d).ne
  rw [vc, ite_eq_right h0, ite_eq_right h1, h]
  cases s <;> simp [sc, this]

lemma vtx_ev (e : E) (b : Bool) : H.vtx W (H.Z.side e).1 (H.Z.pt e (H.Z.en e b)) = W.ev e b := by
  have hm := H.Z.en_mem e b
  have h1 : H.vc W (H.Z.side e).1 (H.Z.pt e (H.Z.en e b)) (!(H.Z.side e).2.1) =
      if b then W.off e + W.w e else W.off e := by
    rw [H.vc_side W (s := (H.Z.side e).2.2) (by rw [Bool.not_not, Seams.co_pt]), Bool.not_not,
      Seams.co_pt']
    cases b
    exacts [H.idx_lo W e, H.idx_hi W e]
  have h2 := H.vc_other W (H.Z.co_pt e (H.Z.en e b)) (by
    rw [Seams.co_pt']; exact ⟨(H.lo_nonneg e).trans hm.1, hm.2.trans (H.hi_le e)⟩)
  have hc : ∀ d, co d (H.vtx W (H.Z.side e).1 (H.Z.pt e (H.Z.en e b))) =
      H.vc W (H.Z.side e).1 (H.Z.pt e (H.Z.en e b)) d := fun d => by cases d <;> rfl
  exact ext2 (H.Z.side e).2.1 (by rw [hc, h2, Wt.ev, Wt.sv, co_mk2])
    (by rw [hc, h1, Wt.ev, Wt.sv, co_mk2'])

variable {U : Type} (C : Sys (W.G H.noBigon) U)

/-- Transport from the origin of tile `i` to the vertex at `x`. -/
def tv (i : ι) (x : S) : Equiv.Perm U := W.Tv H.noBigon C i (H.vtx W i (crd (T := T) i x))

/-- Transport from tile `i` to tile `j` at `x`. -/
def tr (i j : ι) (x : S) : Equiv.Perm U :=
  if h : ∃ e, H.Inn i j x e then W.tau H.noBigon C h.choose
  else (H.tv W C j x)⁻¹ * H.tv W C i x

lemma tr_self (i : ι) (x : S) : H.tr W C i i x = 1 := by
  rw [tr, dite_eq_right fun ⟨e, h⟩ => H.Z.mt_ne e (h.2.1.trans h.1.symm), inv_mul_cancel]

lemma tr_V {i j : ι} {x : S} (hx : x ∈ H.V) :
    H.tr W C i j x = (H.tv W C j x)⁻¹ * H.tv W C i x :=
  dite_eq_right fun ⟨_, _, _, _, ht, he⟩ => H.notMem_V ht (he ▸ hx)

lemma tr_inn {i j : ι} {x : S} {e : E} (h : H.Inn i j x e) :
    H.tr W C i j x = W.tau H.noBigon C e := by
  rw [tr, dite_eq_left ⟨e, h⟩]
  congr 1
  exact H.inn_unique (Exists.choose_spec _) h

lemma tv_en (e : E) (b : Bool) : H.tv W C (H.Z.side e).1 (H.im e (H.Z.en e b)) =
    W.Tv H.noBigon C (H.Z.side e).1 (W.ev e b) := by
  rw [tv, H.crd_im (H.Z.en_mem e b), vtx_ev]

lemma tr_eq {e : E} {t : ℝ} (ht : t ∈ Icc (H.Z.lo e) (H.Z.hi e)) :
    H.tr W C (H.Z.side e).1 (H.Z.side (H.Z.mt e)).1 (H.im e t) = W.tau H.noBigon C e := by
  rcases H.Z.mem_or_en ht with h | ⟨b, rfl⟩
  · exact H.tr_inn W C ⟨rfl, rfl, t, h, rfl⟩
  · have h2 := H.tv_en W C (H.Z.mt e) (xor b (H.Z.fl e))
    rw [← Seams.cm_en, H.im_cm ht] at h2
    rw [H.tr_V W C (H.mem_V_of_en e b), h2, tv_en, Wt.tau_end]

lemma tr_comp {i j k : ι} {x : S} (hi : x ∈ T.gp i '' T.box i) (hj : x ∈ T.gp j '' T.box j)
    (hk : x ∈ T.gp k '' T.box k) : H.tr W C j k x * H.tr W C i j x = H.tr W C i k x := by
  by_cases hij : i = j
  · rw [hij, tr_self, mul_one]
  by_cases hjk : j = k
  · rw [hjk, tr_self, one_mul]
  by_cases hV : x ∈ H.V
  · rw [H.tr_V W C hV, H.tr_V W C hV, H.tr_V W C hV]; group
  obtain ⟨e, he⟩ := H.exists_inn hi hj hij hV
  have he' := H.inn_mt he
  obtain ⟨k', hk', hik'⟩ := hk
  obtain ⟨t, ht, hik⟩ := he.2.2
  rcases H.only e t ht k k' hk' (hik'.trans hik.symm) with h | h
  · rw [h.trans he.1, H.tr_inn W C he, H.tr_inn W C he', Wt.tau_mt, tr_self, inv_mul_cancel]
  · exact absurd (he.2.1.symm.trans h.symm) hjk

lemma tr_loc {i j : ι} {x : S} (hi : x ∈ T.gp i '' T.box i) (hj : x ∈ T.gp j '' T.box j) :
    ∀ᶠ y in 𝓝 x, y ∈ T.gp i '' T.box i → y ∈ T.gp j '' T.box j →
      H.tr W C i j y = H.tr W C i j x := by
  by_cases hij : i = j
  · subst hij; exact .of_forall fun y _ _ => by rw [tr_self, tr_self]
  have h1 := eventually_mem_of_mem (locallyFinite_of_finite H.seg) H.isClosed_seg x
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ H.V → y = x := by
    filter_upwards [(H.finite_V.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds
      (fun h : x ∈ H.V \ {x} => h.2 rfl)] with y hy hyV
    by_contra hne; exact hy ⟨hyV, hne⟩
  filter_upwards [h1, h2] with y hy1 hy2 hyi hyj
  by_cases hV : y ∈ H.V
  · rw [hy2 hV]
  obtain ⟨e, he⟩ := H.exists_inn hyi hyj hij hV
  obtain ⟨t, ht, rfl⟩ := he.2.2
  obtain ⟨t', ht', rfl⟩ := hy1 e ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  rw [H.tr_inn W C he, ← he.1, ← he.2.1, H.tr_eq W C ht']

/-- Only finitely many transports occur. -/
lemma finite_tr : {σ | ∃ i j x, x ∈ T.gp i '' T.box i ∧ x ∈ T.gp j '' T.box j ∧
    σ = H.tr W C i j x}.Finite := by
  refine (((finite_range (W.tau H.noBigon C)).insert 1).union
    ((H.finite_V.prod (finite_univ (α := ι × ι))).image
      fun z : S × ι × ι => H.tr W C z.2.1 z.2.2 z.1)).subset ?_
  rintro _ ⟨i, j, x, hi, hj, rfl⟩
  by_cases hij : i = j
  · rw [hij, tr_self]; exact .inl (.inl rfl)
  by_cases hV : x ∈ H.V
  · exact .inr ⟨(x, i, j), ⟨hV, trivial⟩, rfl⟩
  obtain ⟨e, he⟩ := H.exists_inn hi hj hij hV
  exact .inl (.inr ⟨e, (H.tr_inn W C he).symm⟩)

end GeoSeams
end
end Fried.Final
