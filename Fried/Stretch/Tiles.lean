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

public import Fried.Stretch.Star
public import Fried.Stretch.Cut

/-! Every half-translation structure has a tiling by flat rectangles. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Stretch

open Set Filter Topology Metric
open Fried.Invariance Fried.Final

noncomputable section

variable {S : Surface} {F : FlatStructure S}

/-! ### Patches -/

/-- An embedded flat rectangle `A` whose parametrization extends to the open set `U`. -/
structure Pc (F : FlatStructure S) where
  g : Plane → S
  A : Box
  U : Set Plane
  pos : A.Pos
  op_sub : A.op ⊆ U
  flat : ∀ p ∈ U, FlatAt F g p
  inj : InjOn g (U ∪ A.cl)
  cont : ContinuousOn g A.cl

namespace Pc

/-- Image. -/
def img (P : Pc F) : Set S := P.g '' P.A.cl

lemma isOpen (P : Pc F) : IsOpen (P.g '' P.A.op) :=
  isOpen_image_of_flatAt P.A.isOpen_op fun p hp => P.flat p (P.op_sub hp)

/-- `τ` carries the box of `Q` into the domain of `P`. -/
def Fits (Q P : Pc F) (τ : Mot) : Prop := ∀ q ∈ Q.A.cl, τ.ap q ∈ P.U ∧ P.g (τ.ap q) = Q.g q

/-- Trace of `Q` in the coordinates of `P`. -/
lemma Fits.trace {Q P : Pc F} {τ : Mot} (h : Q.Fits P τ) {p : Plane} (hp : p ∈ P.A.cl) :
    P.g p ∈ Q.img ↔ p ∈ (Q.A.mv τ).cl := by
  rw [Box.cl_mv]
  constructor
  · rintro ⟨q, hq, e⟩
    exact ⟨q, hq, P.inj (Or.inl (h q hq).1) (Or.inr hp) ((h q hq).2.trans e)⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (h q hq).2.symm⟩

/-- Trace of `P` in the coordinates of `Q`. -/
lemma Fits.trace' {Q P : Pc F} {τ : Mot} (h : Q.Fits P τ) {q : Plane} (hq : q ∈ Q.A.cl) :
    Q.g q ∈ P.img ↔ q ∈ (P.A.mv τ.inv).cl := by
  have : q ∈ (P.A.mv τ.inv).cl ↔ τ.ap q ∈ P.A.cl := by
    rw [← Box.mem_cl_mv τ.inv P.A (τ.ap q), Mot.inv_ap]
  rw [this, ← (h q hq).2]
  constructor
  · rintro ⟨p, hp, e⟩
    rwa [← P.inj (Or.inr hp) (Or.inl (h q hq).1) e]
  · exact fun h' => ⟨_, h', rfl⟩

/-- If `Q` is small compared with the domain of `P` around a common point, `Q` fits in `P`. -/
lemma exists_fits {Q P : Pc F} {d : ℝ} (hQ : Q.A.cl ⊆ Q.U)
    (hd : ∀ q ∈ Q.A.cl, ∀ q' ∈ Q.A.cl, dist q' q ≤ d) {q p : Plane} (hq : q ∈ Q.A.cl)
    (hp : p ∈ P.U) (e : P.g p = Q.g q) (hroom : closedBall p d ⊆ P.U) : ∃ τ, Q.Fits P τ := by
  obtain ⟨τ, hτ, hev⟩ := (P.flat p hp).exists_mot (Q.flat q (hQ hq)) e
  have hin : ∀ r ∈ Q.A.cl, τ.ap r ∈ P.U := fun r hr =>
    hroom (by rw [mem_closedBall, ← hτ, Mot.dist_ap]; exact hd q hq r hr)
  have := eqOn_of_flatAt (g := fun r => P.g (τ.ap r)) Q.A.convex_cl.isPreconnected
    (fun r hr => (P.flat _ (hin r hr)).comp τ rfl) (fun r hr => Q.flat r (hQ hr)) hq hev
  exact ⟨τ, fun r hr => ⟨hin r hr, this hr⟩⟩

end Pc

/-! ### Regular patches -/

/-- A regular square patch of radius `r`. -/
structure Reg (F : FlatStructure S) where
  c : Chart S
  mem : c ∈ F.atlas
  o : Plane
  r : ℝ
  r_pos : 0 < r
  sub : ball o (5 * r) ⊆ c.target

namespace Reg
variable (R : Reg F)

lemma cl_sub : (Box.sq R.o R.r).cl ⊆ ball R.o (5 * R.r) := by
  rw [Box.cl_sq]; exact closedBall_subset_ball (by linarith [R.r_pos])

/-- The patch. -/
def pc : Pc F where
  g := R.c.symm
  A := Box.sq R.o R.r
  U := ball R.o (5 * R.r)
  pos := Box.pos_sq _ R.r_pos
  op_sub := (Box.op_sub _).trans R.cl_sub
  flat _ hp := flatAt_chart R.mem (R.sub hp)
  inj := R.c.symm.injOn.mono (union_subset R.sub (R.cl_sub.trans R.sub))
  cont := R.c.continuousOn_symm.mono (R.cl_sub.trans R.sub)

lemma dist_le : ∀ q ∈ R.pc.A.cl, ∀ q' ∈ R.pc.A.cl, dist q' q ≤ 2 * R.r := by
  intro q hq q' hq'
  change q ∈ (Box.sq _ _).cl at hq; change q' ∈ (Box.sq _ _).cl at hq'
  rw [Box.cl_sq, mem_closedBall] at hq hq'
  linarith [dist_triangle_right q' q R.o]

lemma room {R' : Reg F} (h : R'.r ≤ R.r) {p : Plane} (hp : p ∈ R.pc.A.cl) :
    closedBall p (2 * R'.r) ⊆ R.pc.U := by
  change p ∈ (Box.sq _ _).cl at hp
  rw [Box.cl_sq, mem_closedBall] at hp
  intro q hq
  change dist q R.o < 5 * R.r
  rw [mem_closedBall] at hq
  linarith [dist_triangle q p R.o, R.r_pos]

lemma reg : ∀ p ∈ R.pc.A.cl, R.pc.g p ∉ F.sing := fun p hp => (R.pc.flat p (R.cl_sub hp)).notMem

end Reg

lemma exists_reg {x : S} (hx : x ∉ F.sing) {N : Set S} (hN : N ∈ 𝓝 x) {M : ℝ} (hM : 0 < M) :
    ∃ R : Reg F, R.r ≤ M ∧ x ∈ R.c.symm '' (Box.sq R.o R.r).op ∧ R.pc.img ⊆ N := by
  obtain ⟨c, hc, hcx⟩ := F.atlas_cover x hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (c.open_target.mem_nhds (c.map_source hcx)) (chart_tendsto_symm c hcx hN))
  let r := min M (δ / 5)
  have hr : 0 < r := lt_min hM (by positivity)
  have hrδ : 5 * r ≤ δ := by have := min_le_right M (δ / 5); simp only [r]; linarith
  let R : Reg F := ⟨c, hc, c x, r, hr, fun p hp => (hsub (ball_subset_ball hrδ hp)).1⟩
  refine ⟨R, min_le_left _ _, ⟨c x, by rw [Box.op_sq]; exact mem_ball_self hr, c.left_inv hcx⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (hsub (ball_subset_ball hrδ (R.cl_sub hp))).2

/-! ### Patches at cone points -/

namespace Star
variable {s : S} (K : Cone F s) {N : Set S} {a : ℝ}

lemma qbox_mem {n : ℕ} (ha : 0 < a) {p : Plane} (hp : p ∈ (qbox n a).cl) :
    ‖p‖ ≤ 2 * a ∧ (p = 0 ∨ 0 < qd n p) := by
  obtain ⟨h1, h2⟩ := (mem_cl_qbox ha.le).1 hp
  exact ⟨by linarith, or_iff_not_imp_left.2 h1.qd_pos⟩

lemma zero_mem_qbox (n : ℕ) (ha : 0 < a) : (0 : Plane) ∈ (qbox n a).cl :=
  (mem_cl_qbox ha.le).2 ⟨by simp [InQ], by simpa using ha.le⟩

/-- The patch in the `n`-th quadrant. -/
def pc (ha : 0 < a) (hM : Small K N (2 * a)) (n : ℕ) : Pc F where
  g := G K n
  A := qbox n a
  U := {p | 0 < qd n p} ∩ ball 0 (2 * a)
  pos := pos_qbox n ha
  op_sub p hp := by
    obtain ⟨h1, h2⟩ := (mem_op_qbox ha.le).1 hp
    exact ⟨(InOQ.inQ' h1).qd_pos (InOQ.ne' h1), mem_ball_zero_iff.2 (by linarith)⟩
  flat p hp := flatAt_G K hp.1 (ok_lg K hM n (ne_of_qd hp.1) (mem_ball_zero_iff.1 hp.2).le)
  inj := (injOn_G K hM n).mono (union_subset
    (fun p hp => show ‖p‖ ≤ 2 * a ∧ (p = 0 ∨ 0 < qd n p) from ⟨(mem_ball_zero_iff.1 hp.2).le, Or.inr hp.1⟩) fun p hp => qbox_mem ha hp)
  cont p hp := by
    by_cases h0 : p = 0
    · subst h0; exact (continuousAt_G_zero K n).continuousWithinAt
    · exact (flatAt_G K ((qbox_mem ha hp).2.resolve_left h0)
        (ok_lg K hM n h0 (qbox_mem ha hp).1)).continuousAt.continuousWithinAt

lemma corner {n : ℕ} (ha : 0 < a) {p : Plane} (hp : p = 0) :
    (p.1 = (qbox n a).x0 ∨ p.1 = (qbox n a).x1) ∧ (p.2 = (qbox n a).y0 ∨ p.2 = (qbox n a).y1) := by
  subst hp
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (0 : ℝ) = min 0 (σ * a) ∨ (0 : ℝ) = max 0 (σ * a) := by
    rintro σ (rfl | rfl)
    · left; rw [one_mul, min_eq_left ha.le]
    · right; rw [neg_one_mul, max_eq_left (by linarith)]
  exact ⟨key _ (qx_cases n), key _ (qy_cases n)⟩

/-- The closed star of size `r`. -/
def star (r : ℝ) : Set S := ⋃ j : Fin (2 * K.k), G K j '' (qbox j r).cl

lemma self_mem_star {r : ℝ} (hr : 0 < r) : s ∈ star K r :=
  mem_iUnion.2 ⟨⟨0, by have := k_pos K; omega⟩, 0, zero_mem_qbox _ hr, G_zero K _⟩

lemma disc_sub_star {r r' : ℝ} (hr : 0 < r) (h : r' ≤ r) : disc K r' ⊆ star K r := by
  intro x hx
  rcases (mem_disc K).1 hx with rfl | ⟨ζ, -, hζ, rfl⟩
  · exact self_mem_star K hr
  obtain ⟨j, hj, p, h1, h2, h3⟩ := cover K ζ
  exact mem_iUnion.2 ⟨⟨j, hj⟩, p, (mem_cl_qbox hr.le).2 ⟨h1, by linarith⟩, h3⟩

lemma star_sub_disc {r r' : ℝ} (hr : 0 < r) (h : r < r') (hM : Small K N r) :
    star K r ⊆ disc K r' := by
  intro x hx
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
  have := ((mem_cl_qbox hr.le).1 hp).2
  exact (G_mem_disc K hM (hr.trans h) j this).2 (this.trans_lt h)

lemma isClosed_star (ha : 0 < a) (hM : Small K N (2 * a)) {r : ℝ} (hr : 0 < r) (h : r ≤ a) :
    IsClosed (star K r) := by
  refine (isCompact_iUnion fun j : Fin (2 * K.k) =>
    (qbox j r).isCompact_cl.image_of_continuousOn ((pc K ha hM j).cont.mono ?_)).isClosed
  intro p hp
  obtain ⟨h1, h2⟩ := (mem_cl_qbox hr.le).1 hp
  exact (mem_cl_qbox ha.le).2 ⟨h1, h2.trans h⟩

lemma fits (ha : 0 < a) (hM : Small K N (2 * a)) (j : Fin (2 * K.k)) (R : Reg F)
    (hR : R.r ≤ a / 32) (hdis : Disjoint R.pc.img (star K (a / 4))) {q p : Plane}
    (hq : q ∈ R.pc.A.cl) (hp : p ∈ (qbox j a).cl) (e : G K j p = R.pc.g q) :
    ∃ τ, R.pc.Fits (pc K ha hM j) τ := by
  obtain ⟨h1, h2⟩ := (mem_cl_qbox ha.le).1 hp
  have h3 : a / 4 < ‖p‖ := by
    by_contra hn
    exact disjoint_left.1 hdis ⟨q, hq, e.symm⟩
      (mem_iUnion.2 ⟨j, p, (mem_cl_qbox (by positivity)).2 ⟨h1, not_lt.1 hn⟩, rfl⟩)
  have h4 := h1.norm_le_qd
  have hroom : closedBall p (2 * R.r) ⊆ (pc K ha hM j).U := fun r hr => by
    rw [mem_closedBall] at hr
    refine ⟨show 0 < qd j r by linarith [qd_sub_le j p r], mem_ball_zero_iff.2 ?_⟩
    have := norm_le_norm_add_norm_sub' r p
    rw [dist_eq_norm] at hr
    linarith
  exact Pc.exists_fits (P := pc K ha hM j) R.cl_sub R.dist_le hq
    (hroom (mem_closedBall_self (by linarith [R.r_pos]))) e hroom

end Star

/-! ### Assembly -/

lemma exists_pos_le {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > 0, ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨i, hi⟩ := Finite.exists_min f
  exact ⟨f i, hf i, hi⟩

/-- The empty box. -/
def Box.empty : Box := ⟨1, 0, 1, 0⟩

lemma Box.notMem_empty (p : Plane) : p ∉ Box.empty.cl := fun h => by
  rw [Box.mem_cl] at h; simp only [Box.empty] at h; linarith [h.1, h.2.1]

/-- A trace exists whenever one of two meeting patches fits in the other. -/
lemma exists_trace (P Q : Pc F)
    (h : (P.img ∩ Q.img).Nonempty → (∃ τ, Q.Fits P τ) ∨ ∃ τ, P.Fits Q τ) :
    ∃ B : Box, ∀ p ∈ P.A.cl, P.g p ∈ Q.img ↔ p ∈ B.cl := by
  by_cases hm : (P.img ∩ Q.img).Nonempty
  · rcases h hm with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
    · exact ⟨_, fun p hp => hτ.trace hp⟩
    · exact ⟨_, fun p hp => hτ.trace' hp⟩
  · exact ⟨Box.empty, fun p hp => iff_of_false (fun h' => hm ⟨_, ⟨p, hp, rfl⟩, h'⟩)
      (Box.notMem_empty p)⟩

variable (F) in
theorem exists_fam : ∃ ι : Type, Nonempty (Fam F ι) := by
  classical
  have : Finite F.sing := F.sing_finite.to_subtype
  let K : ∀ s : F.sing, Cone F s := fun s => (nonempty_cone s.2).some
  obtain ⟨N, hN, hNd⟩ := F.sing_finite.t2_separation
  choose M hM hMs using fun s : F.sing => Star.exists_small (K s) ((hN s).2.mem_nhds (hN s).1)
  obtain ⟨m, hm, hmM⟩ := exists_pos_le M hM
  set a := m / 2 with ha_def
  have ha : 0 < a := half_pos hm
  have hS : ∀ s, Star.Small (K s) (N s) (2 * a) := fun s =>
    Star.Small.mono (K s) (hMs s) (by rw [ha_def]; linarith [hmM s])
  -- forbidden and covered regions
  let K0 : Set S := ⋃ s, Star.star (K s) (a / 4)
  let K1 : Set S := ⋃ s, Star.disc (K s) (a / 2)
  have hK0 : IsClosed K0 := isClosed_iUnion_of_finite fun s =>
    Star.isClosed_star (K s) ha (hS s) (by positivity) (by linarith)
  have hK1 : IsOpen K1 := isOpen_iUnion fun s => Star.isOpen_disc (K s) (by positivity)
  have h01 : K0 ⊆ K1 := iUnion_mono fun s => Star.star_sub_disc (K s) (by positivity)
    (by linarith) (Star.Small.mono (K s) (hS s) (by linarith))
  have hsing : ∀ x ∈ F.sing, x ∈ K1 := fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Star.self_mem_disc _ _⟩
  choose R hR hRx hRN using fun x : (K1ᶜ : Set S) => exists_reg (F := F) (x := x.1)
    (fun h => x.2 (hsing _ h)) (hK0.isOpen_compl.mem_nhds fun h => x.2 (h01 h))
    (show 0 < a / 32 by positivity)
  obtain ⟨t, ht⟩ := hK1.isClosed_compl.isCompact.elim_finite_subcover
    (fun x => (R x).c.symm '' (Box.sq (R x).o (R x).r).op) (fun x => (R x).pc.isOpen)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hRx _⟩
  let n := t.card
  let Rg : Fin n → Reg F := fun i => R (t.equivFin.symm i)
  have hRg : ∀ i, (Rg i).r ≤ a / 32 := fun i => hR _
  have hRd : ∀ i s, Disjoint (Rg i).pc.img (Star.star (K s) (a / 4)) := fun i s =>
    disjoint_left.2 fun x hx hx' => hRN _ hx (mem_iUnion.2 ⟨s, hx'⟩)
  let ι := (Σ s : F.sing, Fin (2 * (K s).k)) ⊕ Fin n
  let P : ι → Pc F := Sum.elim (fun u => Star.pc (K u.1) ha (hS u.1) u.2) fun i => (Rg i).pc
  have htr : ∀ i j : ι, i.isRight → ∃ B : Box, ∀ p ∈ (P i).A.cl, (P i).g p ∈ (P j).img ↔ p ∈ B.cl := by
    rintro (_ | i) j hi
    · simp at hi
    refine exists_trace _ _ ?_
    rintro ⟨_, ⟨q, hq, rfl⟩, p, hp, e⟩
    rcases j with ⟨s, j⟩ | j
    · exact Or.inr (Star.fits (K s) ha (hS s) j (Rg i) (hRg i) (hRd i s) hq hp e)
    · rcases le_total (Rg j).r (Rg i).r with h | h
      · exact Or.inl (Pc.exists_fits (P := (Rg i).pc) (Rg j).cl_sub (Rg j).dist_le hp
          ((Rg i).cl_sub hq) e.symm ((Rg i).room h hq))
      · exact Or.inr (Pc.exists_fits (P := (Rg j).pc) (Rg i).cl_sub (Rg i).dist_le hq
          ((Rg j).cl_sub hp) e ((Rg j).room h hp))
  have htr' : ∀ i j : ι, ∃ B : Box, i.isRight →
      ∀ p ∈ (P i).A.cl, (P i).g p ∈ (P j).img ↔ p ∈ B.cl := fun i j => by
    by_cases hi : i.isRight
    · obtain ⟨B, hB⟩ := htr i j hi; exact ⟨B, fun _ => hB⟩
    · exact ⟨Box.empty, fun h => absurd h hi⟩
  choose B hB using htr'
  have hNmem : ∀ (s : F.sing) (j : ℕ) p, p ∈ (qbox j a).cl → Star.G (K s) j p ∈ N s :=
    fun s j p hp => Star.G_mem (K s) (hS s) (hN s).1 j (Star.qbox_mem ha hp).1
  have hsingN : ∀ (s : F.sing) (j : ℕ) p, p ∈ (qbox j a).cl → Star.G (K s) j p ∈ F.sing → p = 0 := by
    intro s j p hp hs
    refine (Star.G_eq_iff (K s) fun h => Star.ok_lg (K s) (hS s) j h (Star.qbox_mem ha hp).1).1 ?_
    by_contra hne
    exact disjoint_left.1 (hNd s.2 hs (Ne.symm hne)) (hNmem s j p hp) (hN _).1
  refine ⟨ι, ⟨{
    fin := inferInstance
    g := fun i => (P i).g
    A := fun i => (P i).A
    pos := fun i => (P i).pos
    cont := fun i => (P i).cont
    inj := fun i => (P i).inj.mono subset_union_right
    flat := ?_
    cover := ?_
    cut := fun i => i.isRight
    rank := Sum.elim (fun _ => 0) fun i => i.1 + 1
    rank_cut := ?_
    rank_lt := ?_
    isOpen := fun i => (P i).isOpen
    B := B
    trace := fun i j hi _ => hB i j hi
    reg := ?_
    corner := ?_
    disj := ?_
    three := ?_ }⟩⟩
  · rintro (⟨s, j⟩ | i) p hp hs
    · have h0 : p ≠ 0 := by
        rintro rfl; exact hs (show Star.G (K s) j 0 ∈ F.sing by rw [Star.G_zero]; exact s.2)
      exact Star.flatAt_G (K s) ((Star.qbox_mem ha hp).2.resolve_left h0)
        (Star.ok_lg (K s) (hS s) j h0 (Star.qbox_mem ha hp).1)
    · exact (Rg i).pc.flat p ((Rg i).cl_sub hp)
  · intro x
    by_cases hx : x ∈ K1
    · obtain ⟨s, hs⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 (Star.disc_sub_star (K s) ha (by linarith) hs)
      exact ⟨Sum.inl ⟨s, j⟩, hj⟩
    · obtain ⟨y, hy, hx'⟩ := mem_iUnion₂.1 (ht hx)
      refine ⟨Sum.inr (t.equivFin ⟨y, hy⟩), ?_⟩
      have : Rg (t.equivFin ⟨y, hy⟩) = R y := by simp [Rg]
      change x ∈ (Rg _).pc.img
      rw [this]; exact image_mono (Box.op_sub _) hx'
  · rintro (_ | i) (_ | j) hij hi h
    · simp at hi
    · simp at hi
    · simp at h
    · exact hij (congrArg Sum.inr (Fin.ext (by simpa using h)))
  · rintro (_ | i) (_ | j) hi hj
    · simp at hj
    · exact Nat.succ_pos _
    · simp at hi
    · simp at hi
  · rintro (_ | i) hi
    · simp at hi
    · exact (Rg i).reg
  · rintro (⟨s, j⟩ | i) p hp hs
    · exact Star.corner ha (hsingN s j p hp hs)
    · exact absurd hs ((Rg i).reg p hp)
  · rintro (⟨s, i⟩ | i) (⟨s', j⟩ | j) hi hj p hp q hq e
    · change Star.G (K s) i p = Star.G (K s') j q at e
      have hp' := (qbox i a).op_sub hp
      obtain rfl : s = s' := by
        by_contra hne
        exact disjoint_left.1 (hNd s.2 s'.2 fun h => hne (Subtype.ext h)) (hNmem s i p hp')
          (e ▸ hNmem s' j q hq)
      have h1 := ((mem_op_qbox ha.le).1 hp).1
      have := Star.disj (K s) i.2 j.2 h1 ((mem_cl_qbox ha.le).1 hq).1
        (Star.ok_lg (K s) (hS s) i (Star.InOQ.ne' h1) (Star.qbox_mem ha hp').1)
        (fun h => Star.ok_lg (K s) (hS s) j h (Star.qbox_mem ha hq).1) e
      rw [Fin.ext this]
    all_goals simp at *
  · intro x hx
    let s : F.sing := ⟨x, hx⟩
    have hk : 4 ≤ 2 * (K s).k := by have := (K s).two_le; omega
    let T : Fin 3 → ι := fun i => Sum.inl ⟨s, ⟨i, by omega⟩⟩
    have mem : ∀ i, x ∈ (P (T i)).g '' (P (T i)).A.cl := fun i =>
      ⟨0, Star.zero_mem_qbox i ha, Star.G_zero (K s) i⟩
    have ne : ∀ i j, i ≠ j → T i ≠ T j := fun i j hn e =>
      hn (Fin.ext (congrArg (Sum.elim (fun u : Σ s : F.sing, Fin (2 * (K s).k) => u.2.1) fun _ => 0) e))
    exact ⟨T 0, T 1, T 2, by simp [T], by simp [T], by simp [T],
      ne _ _ (by decide), ne _ _ (by decide), ne _ _ (by decide), mem _, mem _, mem _⟩

/-- Every half-translation structure has a tiling. -/
theorem nonempty_tiling (F : FlatStructure S) : ∃ ι : Type, Nonempty (Tiling F ι) := by
  obtain ⟨ι, ⟨P⟩⟩ := exists_fam F
  exact ⟨_, ⟨P.tiling⟩⟩

theorem hasTiling : HasTiling := fun _ F _ _ _ _ => nonempty_tiling F

end
end Fried.Stretch
