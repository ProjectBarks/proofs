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

public import GapLabelling.Shared.Piece

@[expose] public section

section
/-!
# Operations on pieces: reversal and disjoint union
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

@[simp] lemma Sd.pv_mv {Ty : Type} (h : Lam) (d : Sd Ty) : (d.mv h).pv = d.pv.mv h := rfl

namespace Piece

variable {S Ty : Type} [Fintype S] [Fintype Ty] (P : Piece S Ty)

/-! ### Locality at arbitrary anchors -/

lemma on_iff (p : Pl) (t : Ty) (g : Lam) : P.on p t g ↔ P.on (p - proj g) t 0 := by
  have := P.on_mv g (p - proj g) t 0
  rwa [sub_add_cancel, zero_add] at this

lemma loc_on' (t : Ty) (g : Lam) : Loc fun p => P.on p t g :=
  ((P.loc_on t).translate g).congr fun p => propext (P.on_iff p t g).symm

lemma vert_eq {p : Pl} {d : Sd Ty} (hd : P.on p d.1 d.2.1) :
    P.vert p d = ((P.vert (p - proj d.2.1) (d.1, 0, d.2.2)).1,
      (P.vert (p - proj d.2.1) (d.1, 0, d.2.2)).2 + d.2.1) := by
  have := P.vert_mv d.2.1 (p - proj d.2.1) (d.1, 0, d.2.2) ((P.on_iff _ _ _).1 hd)
  simpa [Sd.mv] using this

lemma twin_eq {p : Pl} {d : Sd Ty} (hd : P.on p d.1 d.2.1) (hb : P.bd d.1 d.2.2 = false) :
    P.twin p d = (P.twin (p - proj d.2.1) (d.1, 0, d.2.2)).mv d.2.1 := by
  have := P.twin_mv d.2.1 (p - proj d.2.1) (d.1, 0, d.2.2) ((P.on_iff _ _ _).1 hd) hb
  simpa [Sd.mv] using this

lemma out_eq {p : Pl} {s : S} {g : Lam} (hg : (P.slot s).B.Pres p g) :
    P.out p s g = (P.out (p - proj g) s 0).mv g := by
  have h0 : (P.slot s).B.Pres (p - proj g) 0 := by
    have := Base.pres_add (B := (P.slot s).B) g (p - proj g) 0
    rw [sub_add_cancel, zero_add] at this
    exact this.1 hg
  have := P.out_mv g (p - proj g) s 0 h0
  rwa [sub_add_cancel, zero_add] at this

end Piece

lemma LocOn.translate {α : Type*} {P : Pl → Prop} {f : Pl → α} (h : LocOn P f) (g : Lam) :
    LocOn (fun p => P (p - proj g)) fun p => f (p - proj g) := by
  classical
  obtain ⟨L, hL⟩ := h
  refine ⟨L.image fun l => (l.1, l.2 + ell l.1 g), fun p q hp hq hpq => hL _ _ hp hq fun l hl => ?_⟩
  have := hpq _ (Finset.mem_image_of_mem _ hl)
  have e : ∀ r : Pl, side off (l.1, l.2 + ell l.1 g) r = side off l (r - proj g) := fun r => by
    rw [← side_add_proj off l g, sub_add_cancel]
  rwa [e, e] at this

/-- Dependent composition where the second function is local only where it is used. -/
lemma LocOn.bind' {α β : Type*} {P : Pl → Prop} {f : Pl → α} (hP : Loc P) (h : LocOn P f)
    {F : α → Pl → β} (hF : ∀ a, LocOn (fun p => P p ∧ f p = a) (F a)) :
    LocOn P fun p => F (f p) p := by
  classical
  have : Finite (f '' {p | P p}) := (h.finite_image hP).to_subtype
  choose L hL using fun a : f '' {p | P p} => hF a
  have := Fintype.ofFinite (f '' {p | P p})
  obtain ⟨M, hM⟩ := h
  refine ⟨M ∪ Finset.univ.biUnion L, fun p q hp hq e => ?_⟩
  have e1 := hM p q hp hq (e.mono Finset.subset_union_left)
  simp only [e1]
  exact hL ⟨f q, q, hq, rfl⟩ p q ⟨hp, e1⟩ ⟨hq, rfl⟩ (e.mono ((Finset.subset_biUnion_of_mem L
    (Finset.mem_univ _)).trans Finset.subset_union_right))

namespace Piece

variable {S Ty : Type} [Fintype S] [Fintype Ty] (P : Piece S Ty)

lemma loc_vert' (d : Sd Ty) : LocOn (fun p => P.on p d.1 d.2.1) fun p => P.vert p d :=
  ((((P.loc_vert d.1 d.2.2).translate d.2.1).map fun v => (v.1, v.2 + d.2.1)).mono
    fun p hp => (P.on_iff _ _ _).1 hp).congr fun p hp => (P.vert_eq hp).symm

lemma loc_twin' (d : Sd Ty) (hb : P.bd d.1 d.2.2 = false) :
    LocOn (fun p => P.on p d.1 d.2.1) fun p => P.twin p d :=
  ((((P.loc_twin d.1 d.2.2 hb).translate d.2.1).map (Sd.mv d.2.1)).mono
    fun p hp => (P.on_iff _ _ _).1 hp).congr fun p hp => (P.twin_eq hp hb).symm

lemma loc_out' (s : S) (g : Lam) :
    LocOn (fun p => (P.slot s).B.Pres p g) fun p => P.out p s g :=
  ((((P.loc_out s).translate g).map (Sd.mv g)).mono fun p hp => by
    have := Base.pres_add (B := (P.slot s).B) g (p - proj g) 0
    rw [sub_add_cancel, zero_add] at this
    exact this.1 hp).congr fun p hp => (P.out_eq hp).symm

/-! ### Reversal -/

lemma vert_twin {p : Pl} {d : Sd Ty} (hd : P.on p d.1 d.2.1) (hb : P.bd d.1 d.2.2 = false) :
    P.vert p (P.twin p d) = P.vert p d.nx := by
  obtain ⟨h1, h2⟩ := P.twin_on p d hd hb
  have := P.twin_vert p _ h1 h2
  rw [P.twin_twin p d hd hb] at this
  exact this.symm

end Piece

/-- Mirror the sides of a triangle, reversing their cyclic order. -/
def Sd.mir {Ty : Type} (d : Sd Ty) : Sd Ty := (d.1, d.2.1, -d.2.2)

@[simp] lemma Sd.mir_fst {Ty : Type} (d : Sd Ty) : d.mir.1 = d.1 := rfl
@[simp] lemma Sd.mir_g {Ty : Type} (d : Sd Ty) : d.mir.2.1 = d.2.1 := rfl
@[simp] lemma Sd.mir_k {Ty : Type} (d : Sd Ty) : d.mir.2.2 = -d.2.2 := rfl
@[simp] lemma Sd.mir_mir {Ty : Type} (d : Sd Ty) : d.mir.mir = d := by simp [Sd.mir]
@[simp] lemma Sd.mir_nx {Ty : Type} (d : Sd Ty) : d.nx.mir = d.mir.pv := by
  obtain ⟨t, g, k⟩ := d; simp only [Sd.mir, Sd.nx, Sd.pv]; congr; revert k; decide
@[simp] lemma Sd.mir_mv {Ty : Type} (h : Lam) (d : Sd Ty) : (d.mv h).mir = d.mir.mv h := rfl

namespace Piece

variable {S Ty : Type} [Fintype S] [Fintype Ty] (P : Piece S Ty)

/-- The data of the reversed piece. -/
def revRaw : Raw S Ty where
  slot s := (P.slot s).rev
  on := P.on
  vert p d := P.vert p d.mir.nx
  bd t k := P.bd t (-k)
  twin p d := (P.twin p d.mir).mir
  out p s g := (P.out p s ((P.slot s).pred p g)).mir

lemma rev_out_vert {p : Pl} {d : Sd Ty} (hd : P.on p d.1 d.2.1) (hb : P.bd d.1 d.2.2 = true) :
    P.out p (P.vert p d.nx).1 ((P.slot (P.vert p d.nx).1).pred p (P.vert p d.nx).2) = d := by
  obtain ⟨h1, h2, h3⟩ := P.bd_edge p d hd hb
  rw [h1, h3, Trail.pred_succ, Base.rp_self h2, P.out_vert p d hd hb]

lemma rev_bd_edge {p : Pl} {d : Sd Ty} (hd : P.on p d.1 d.2.1) (hb : P.bd d.1 d.2.2 = true) :
    (P.vert p d).1 = (P.vert p d.nx).1 ∧ (P.slot (P.vert p d.nx).1).B.Pres p (P.vert p d.nx).2 ∧
      (P.vert p d).2 = (P.slot (P.vert p d.nx).1).rev.succ p (P.vert p d.nx).2 := by
  obtain ⟨h1, h2, h3⟩ := P.bd_edge p d hd hb
  rw [h1, h3, Trail.succ_rev, Trail.pred_succ, Base.rp_self h2]
  exact ⟨rfl, Trail.pres_succ _ _, rfl⟩

lemma rev_rank_lt {p : Pl} {d : Sd Ty} (hd : P.on p d.1 d.2.1) (hb : P.bd d.1 d.2.2 = false) :
    P.K - P.rank p (P.twin p d) < P.K - P.rank p d.nx := by
  obtain ⟨h1, h2⟩ := P.twin_on p d hd hb
  have h3 := P.rank_lt p _ h1 h2
  rw [P.twin_twin p d hd hb] at h3
  have h4 := P.rank_le p _ h1
  omega

/-- The reversed piece. -/
def rev : Piece S Ty where
  toRaw := P.revRaw
  on_mv := P.on_mv
  vert_mv h p d hd := P.vert_mv h p d.mir.nx hd
  twin_mv h p d hd hb := congrArg Sd.mir (P.twin_mv h p d.mir hd hb)
  out_mv h p s g hg := by
    simp only [revRaw, Trail.pred_add]
    rw [P.out_mv h p s _ (Trail.pres_pred p g)]; rfl
  loc_on := P.loc_on
  bdd_on := P.bdd_on
  loc_vert t k := P.loc_vert t (-k + 1)
  loc_twin t k hb := (P.loc_twin t (-k) hb).map Sd.mir
  loc_out s := by
    have hP := Base.loc_pres (B := (P.slot s).B) 0
    have h1 : LocOn (fun p => (P.slot s).B.Pres p 0) fun p => (P.slot s).pred p 0 :=
      LocOn.of_ite (Trail.loc_pred hP ((P.slot s).B.bdd_pres 0) 0)
    exact (h1.bind' hP (F := fun g p => P.out p s g) fun g =>
      (P.loc_out' s g).mono fun p hp => hp.2 ▸ Trail.pres_pred p 0).map Sd.mir
  bd_edge p d hd hb := by
    simp only [revRaw, Sd.mir_nx, Sd.nx_pv]
    exact P.rev_bd_edge hd hb
  out_vert p d hd hb := (congrArg Sd.mir (P.rev_out_vert (d := d.mir) hd hb)).trans (Sd.mir_mir d)
  out_spec p s g hg := by
    have hg' : (P.slot s).B.Pres p g := hg
    obtain ⟨h1, h2, h3⟩ := P.out_spec p s _ (Trail.pres_pred p g)
    obtain ⟨h4, -, h5⟩ := P.bd_edge p _ h1 h2
    rw [h3] at h4 h5
    simp only [revRaw, Sd.mir_mir, Sd.mir_fst, Sd.mir_g, Sd.mir_k, neg_neg]
    refine ⟨h1, h2, Prod.ext h4 ?_⟩
    rw [h5]; simp only [Trail.succ_pred, Base.rp_self hg']
  twin_on p d hd hb := by
    simp only [revRaw, Sd.mir_fst, Sd.mir_g, Sd.mir_k, neg_neg]
    exact P.twin_on p d.mir hd hb
  twin_twin p d hd hb := by
    simp only [revRaw, Sd.mir_mir]
    rw [P.twin_twin p d.mir hd hb, Sd.mir_mir]
  twin_ne p d hd hb e := P.twin_ne p d.mir hd hb (by
    have := congrArg Sd.mir e
    simpa [revRaw] using this)
  twin_vert p d hd hb := by
    simp only [revRaw, Sd.mir_nx, Sd.mir_mir, Sd.nx_pv]
    exact P.vert_twin hd hb
  rank p d := P.K - P.rank p d.mir.nx
  K := P.K
  rank_le p d _ := Nat.sub_le _ _
  rank_lt p d hd hb := by
    simp only [revRaw, Sd.mir_nx, Sd.mir_mir, Sd.nx_pv]
    exact P.rev_rank_lt hd hb
  z := P.z
  holds := by
    have : ∀ t, P.revRaw.nb t = P.nb t := fun t =>
      Finset.card_equiv (Equiv.neg (Fin 3)) fun k => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have e : P.revRaw.euler = P.euler := by
      simp only [Raw.euler, this]; rfl
    rw [e]; exact P.holds

lemma rev_cyc : P.rev.cyc = -P.cyc := by
  simp [Raw.cyc, rev, revRaw]

end Piece

/-! ### Disjoint union -/

/-- Include a side of one summand into a disjoint union. -/
def Sd.inc {I : Type} {Ty : I → Type} (i : I) (d : Sd (Ty i)) : Sd (Σ i, Ty i) :=
  (⟨i, d.1⟩, d.2)

@[simp] lemma Sd.inc_fst {I : Type} {Ty : I → Type} (i : I) (d : Sd (Ty i)) :
    (Sd.inc i d).1 = ⟨i, d.1⟩ := rfl
@[simp] lemma Sd.inc_snd {I : Type} {Ty : I → Type} (i : I) (d : Sd (Ty i)) :
    (Sd.inc i d).2 = d.2 := rfl
@[simp] lemma Sd.inc_nx {I : Type} {Ty : I → Type} (i : I) (d : Sd (Ty i)) :
    (Sd.inc i d).nx = Sd.inc i d.nx := rfl
@[simp] lemma Sd.inc_mv {I : Type} {Ty : I → Type} (i : I) (h : Lam) (d : Sd (Ty i)) :
    (Sd.inc i d).mv h = Sd.inc i (d.mv h) := rfl

lemma Sd.inc_inj {I : Type} {Ty : I → Type} {i : I} {d e : Sd (Ty i)}
    (h : Sd.inc i d = Sd.inc i e) : d = e := by
  obtain ⟨t, g⟩ := d; obtain ⟨t', g'⟩ := e
  simp only [Sd.inc, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
  rw [h.1, h.2]

namespace AnyPiece

variable {I : Type} [Fintype I] (A : I → AnyPiece)

/-- The data of a disjoint union. -/
def sumRaw : Raw (Σ i, (A i).S) (Σ i, (A i).Ty) where
  slot s := (A s.1).P.slot s.2
  on p t g := (A t.1).P.on p t.2 g
  vert p d := let v := (A d.1.1).P.vert p (d.1.2, d.2); (⟨d.1.1, v.1⟩, v.2)
  bd t k := (A t.1).P.bd t.2 k
  twin p d := Sd.inc (Ty := fun i => (A i).Ty) d.1.1 ((A d.1.1).P.twin p (d.1.2, d.2))
  out p s g := Sd.inc (Ty := fun i => (A i).Ty) s.1 ((A s.1).P.out p s.2 g)

lemma sumRaw_euler : (sumRaw A).euler = ∑ i, (A i).P.euler := by
  simp only [Raw.euler, Fintype.sum_sigma]; rfl

lemma sumRaw_cyc : (sumRaw A).cyc = ∑ i, (A i).P.cyc := by
  simp only [Raw.cyc, Fintype.sum_sigma]; rfl

/-- A disjoint union of pieces. -/
def sumPiece : Piece (Σ i, (A i).S) (Σ i, (A i).Ty) where
  toRaw := sumRaw A
  on_mv h p t g := (A t.1).P.on_mv h p t.2 g
  vert_mv h p d hd := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    have := (A i).P.vert_mv h p (t, g, k) hd
    simp only [sumRaw, Sd.mv] at this ⊢
    rw [this]
  twin_mv h p d hd hb := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    exact congrArg (Sd.inc (Ty := fun i => (A i).Ty) i) ((A i).P.twin_mv h p (t, g, k) hd hb)
  out_mv h p s g hg := congrArg (Sd.inc (Ty := fun i => (A i).Ty) s.1) ((A s.1).P.out_mv h p s.2 g hg)
  loc_on t := (A t.1).P.loc_on t.2
  bdd_on t := (A t.1).P.bdd_on t.2
  loc_vert t k := ((A t.1).P.loc_vert t.2 k).map fun v => ((⟨t.1, v.1⟩ : Σ i, (A i).S), v.2)
  loc_twin t k hb := ((A t.1).P.loc_twin t.2 k hb).map (Sd.inc (Ty := fun i => (A i).Ty) t.1)
  loc_out s := ((A s.1).P.loc_out s.2).map (Sd.inc (Ty := fun i => (A i).Ty) s.1)
  bd_edge p d hd hb := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    obtain ⟨h1, h2, h3⟩ := (A i).P.bd_edge p (t, g, k) hd hb
    exact ⟨congrArg (Sigma.mk i) h1, h2, h3⟩
  out_vert p d hd hb := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    exact congrArg (Sd.inc (Ty := fun i => (A i).Ty) i) ((A i).P.out_vert p (t, g, k) hd hb)
  out_spec p s g hg := by
    obtain ⟨i, s⟩ := s
    obtain ⟨h1, h2, h3⟩ := (A i).P.out_spec p s g hg
    refine ⟨h1, h2, ?_⟩
    simp only [sumRaw, Sd.inc, h3]
  twin_on p d hd hb := (A d.1.1).P.twin_on p (d.1.2, d.2) hd hb
  twin_twin p d hd hb := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    exact congrArg (Sd.inc (Ty := fun i => (A i).Ty) i) ((A i).P.twin_twin p (t, g, k) hd hb)
  twin_ne p d hd hb e := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    exact (A i).P.twin_ne p (t, g, k) hd hb
      (Sd.inc_inj (Ty := fun i => (A i).Ty) (i := i) (e := (t, g, k)) e)
  twin_vert p d hd hb := by
    obtain ⟨⟨i, t⟩, g, k⟩ := d
    have := (A i).P.twin_vert p (t, g, k) hd hb
    exact congrArg (fun v : (A i).S × Lam => ((⟨i, v.1⟩ : Σ i, (A i).S), v.2)) this
  rank p d := (A d.1.1).P.rank p (d.1.2, d.2)
  K := Finset.univ.sup fun i => (A i).P.K
  rank_le p d hd := ((A d.1.1).P.rank_le p (d.1.2, d.2) hd).trans
    (Finset.le_sup (f := fun i => (A i).P.K) (Finset.mem_univ _))
  rank_lt p d hd hb := (A d.1.1).P.rank_lt p (d.1.2, d.2) hd hb
  z := ∑ i, (A i).P.z
  holds := by rw [sumRaw_euler]; exact Holds.sum _ fun i _ => (A i).P.holds

/-- A disjoint union of pieces. -/
def sum : AnyPiece := ⟨_, _, sumPiece A⟩

/-- The reversed piece. -/
def rev (B : AnyPiece) : AnyPiece := ⟨_, _, B.P.rev⟩

lemma sum_cyc : (sum A).P.cyc = ∑ i, (A i).P.cyc := sumRaw_cyc A
lemma sum_z : (sum A).P.z = ∑ i, (A i).P.z := rfl
lemma rev_cyc (B : AnyPiece) : B.rev.P.cyc = -B.P.cyc := B.P.rev_cyc
lemma rev_z (B : AnyPiece) : B.rev.P.z = B.P.z := rfl

end AnyPiece

end GapLabelling.Shared
end
end
