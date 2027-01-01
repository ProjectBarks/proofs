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

public import GapLabelling.Shared.Peel
public import GapLabelling.Arith.DatComb

@[expose] public section

section
/-!
# Every patch of the mesh is good
-/

noncomputable section

namespace GapLabelling.Shared.Peel

open GapLabelling.Arith.Dat GapLabelling.Sobolev Function

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Local data -/

/-- A position inside a block. -/
abbrev LP := Fin 4 × Fin 4

/-- Slot, root position and a boundary side of each kind of patch. -/
def info : Kind → (Fin 3 × Fin 3) × LP × (LP × Fin 4)
  | .N => ((0, 0), (0, 0), ((0, 2), 2))
  | .E => ((0, 1), (3, 0), ((2, 0), 3))
  | .F => ((0, 2), (3, 3), ((1, 1), 0))
  | .NE => ((1, 0), (2, 1), ((2, 1), 1))
  | .EF => ((1, 1), (2, 1), ((2, 1), 0))
  | .NF => ((1, 2), (1, 1), ((1, 1), 0))
  | .T => ((2, 0), (2, 1), ((2, 1), 0))
  | .U => ((2, 0), (1, 2), ((1, 2), 0))

/-- Kinds made of a cycle of blocks. -/
def cy : Kind → Bool
  | .N | .E | .F => true
  | _ => false

/-- Coordinates in a normalized frame and the sides towards decreasing coordinates. -/
def fr : Kind → LP → ℕ × ℕ × Fin 4 × Fin 4
  | .N, (i, j) => (i, j, 3, 0)
  | .F, (i, j) => (3 - i.1, 3 - j.1, 1, 2)
  | .E, (i, j) => if 2 ≤ i.1 then (j, 3 - i.1, 0, 1) else (3 - j.1, i, 2, 3)
  | .NF, (i, j) => (i.1 - 1, j.1 - 1, 3, 0)
  | .NE, (i, j) => if 2 ≤ i.1 then (0, 1 - j.1, 1, 2) else (0, 2 + i.1, 2, 3)
  | .EF, (i, j) => if 2 ≤ i.1 then (0, i.1 - 2, 2, 3) else (0, 5 - j.1, 1, 2)
  | _, _ => (0, 0, 3, 0)

def mv (h : LP × Fin 4) : Mv := (loc h.1.1 h.1.2 h.2).1
def tw (h : LP × Fin 4) : LP × Fin 4 := (loc h.1.1 h.1.2 h.2).2
def lst (h : LP × Fin 4) : LP × Fin 4 := ((tw h).1, (tw h).2 - 1)

def minv : Mv → Mv
  | .h => .h | .rot => .ri | .ri => .rot | .nx => .pv | .pv => .nx

def la (k : Kind) (h : LP × Fin 4) : Bool := adj (info k).1.1 (info k).1.2 h.1.1 h.1.2 h.2
/-- Positions occurring in patches of a kind. -/
def lmP : Kind → Fin 4 → Fin 4 → Bool
  | .N, i, j => inN i j
  | .F, i, j => inF i j
  | .E, i, j => inE i j ∨ inE' i j
  | .NE, i, j => inN i j ∧ (inE i j ∨ inE' i j)
  | .EF, i, j => inF i j ∧ (inE i j ∨ inE' i j)
  | .NF, i, j => inN i j ∧ inF i j
  | .T, i, j => inN i j ∧ inF i j ∧ inE i j
  | .U, i, j => inN i j ∧ inF i j ∧ inE' i j
def lm (k : Kind) (p : LP) : Bool := lmP k p.1 p.2
def ld (k : Kind) (p : LP) : ℕ := (fr k p).1 + (fr k p).2.1
def lup (k : Kind) (p : LP) : Fin 4 := if 0 < (fr k p).2.1 then (fr k p).2.2.2 else (fr k p).2.2.1
def isup (k : Kind) (h : LP × Fin 4) : Bool := (cy k || 0 < ld k h.1) && h.2 == lup k h.1
def ltr (k : Kind) (h : LP × Fin 4) : Bool := isup k h || isup k (tw h)
def can (k : Kind) (h : LP × Fin 4) : Bool := !ltr k h && h.2 == (fr k h.1).2.2.1
def lrk (k : Kind) (h : LP × Fin 4) : ℕ :=
  if ltr k h then 0 else if can k h then (fr k h.1).2.1 else (fr k (tw h).1).2.1

def kd : Fin 8 → Kind := ![.N, .E, .F, .NE, .EF, .NF, .T, .U]

theorem kd_surj (k : Kind) : ∃ a, kd a = k := by
  cases k
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]

theorem c0 : ∀ i j s : Fin 4, tw (tw ((i, j), s)) = ((i, j), s) ∧
    minv (mv (tw ((i, j), s))) = mv ((i, j), s) ∧
    (s.1 < 2 ↔ ¬ (tw ((i, j), s)).2.1 < 2) := by decide +kernel

def C1 (k : Kind) (p : LP) : Prop := lm k p = true →
  (0 < ld k p → la k (p, lup k p) = true ∧ ld k (tw (p, lup k p)).1 < ld k p) ∧
  (ld k p = 0 → cy k = true → la k (p, lup k p) = true ∧ ld k (tw (p, lup k p)).1 = 0 ∧
      lst (p, lup k p) = ((tw (p, lup k p)).1, lup k (tw (p, lup k p)).1)) ∧
  (ld k p = 0 → cy k = false → p = (info k).2.1)

def C2 (k : Kind) (h : LP × Fin 4) : Prop := la k h = true →
  lm k h.1 = true ∧ (ltr k h = true ∨ ((can k h = true ∨ can k (tw h) = true) ∧
      lrk k (tw h) = lrk k h ∧ 0 < lrk k h)) ∧
  (can k h = true →
    (la k (lst h) = true ∧ lrk k (lst h) < lrk k h) ∧
    (la k (lst (lst h)) = true ∧ lrk k (lst (lst h)) < lrk k h) ∧
    (la k (lst (lst (lst h))) = true ∧ lrk k (lst (lst (lst h))) < lrk k h) ∧
    lst (lst (lst (lst h))) = h ∧ mv (lst h) = .h ∧ mv (lst (lst h)) = minv (mv h) ∧
    mv (lst (lst (lst h))) = .h)

instance (k : Kind) (p : LP) : Decidable (C1 k p) := by unfold C1; infer_instance
instance (k : Kind) (h : LP × Fin 4) : Decidable (C2 k h) := by unfold C2; infer_instance

theorem c1' : ∀ (a : Fin 8) (i j : Fin 4), C1 (kd a) (i, j) := by decide +kernel
theorem c2' : ∀ (a : Fin 8) (i j s : Fin 4), C2 (kd a) ((i, j), s) := by decide +kernel
theorem c3' : ∀ a : Fin 8, (fun k =>
    slot (info k).1.1 (info k).1.2 (info k).2.1.1 (info k).2.1.2 = some (k, .here) ∧
    ld k (info k).2.1 = 0 ∧ la k (info k).2.2 = false) (kd a) := by decide +kernel

theorem c1 (k : Kind) (p : LP) : C1 k p := by
  obtain ⟨a, rfl⟩ := kd_surj k; exact c1' a p.1 p.2
theorem c2 (k : Kind) (h : LP × Fin 4) : C2 k h := by
  obtain ⟨a, rfl⟩ := kd_surj k; exact c2' a h.1.1 h.1.2 h.2

/-! ### Global data -/

section
variable {D : Type} (R : RSys D)

theorem ap_minv (m : Mv) (d : D) : (minv m).ap R (m.ap R d) = d := by
  cases m <;> simp [minv, Mv.ap, R.next_prev, R.prev_next, RSys.rot, RSys.rotInv, R.twin_twin]

theorem ap_minv' (m : Mv) (d : D) : m.ap R ((minv m).ap R d) = d := by
  cases m <;> simp [minv, Mv.ap, R.next_prev, R.prev_next, RSys.rot, RSys.rotInv, R.twin_twin]

theorem ap_h (d : D) : Mv.h.ap R d = d := rfl

/-- The side of a real square at a local side. -/
abbrev rl (d : D) (h : LP × Fin 4) : Cell D × Fin 4 := ((d, h.1), h.2)
abbrev lc (h : Cell D × Fin 4) : LP × Fin 4 := (h.1.2, h.2)

theorem nbr_rl (d : D) (h : LP × Fin 4) : R.nbr (d, h.1) h.2 = rl ((mv h).ap R d) (tw h) :=
  nbr_loc R d h.1.1 h.1.2 h.2

theorem nbr_rl' (d : D) (h : LP × Fin 4) : R.nbr (rl d h).1 (rl d h).2 = rl ((mv h).ap R d) (tw h) :=
  nbr_loc R d h.1.1 h.1.2 h.2

theorem st_rl (d : D) (h : LP × Fin 4) : st R.nbr (rl d h) = rl ((mv h).ap R d) (lst h) := by
  rw [st, nbr_rl']; rfl

def gup (k : Kind) (c : Cell D) : Fin 4 := lup k c.2
def gpar (k : Kind) (c : Cell D) : Cell D := (R.nbr c (gup k c)).1
def grk (k : Kind) (c : Cell D) (s : Fin 4) : ℕ := lrk k (c.2, s)
def groot (k : Kind) (d : D) : Cell D := (d, (info k).2.1)

theorem gpar_N (e : D) : gpar R .N (e, 0, 0) = (R.rotInv e, 0, 0) := rfl
theorem gpar_F (e : D) : gpar R .F (e, 3, 3) = (R.next e, 3, 3) := rfl
theorem gpar_E (e : D) : gpar R .E (e, 3, 0) = (R.rot e, 0, 3) := rfl
theorem gpar_E' (e : D) : gpar R .E (e, 0, 3) = (R.prev e, 3, 0) := rfl

theorem reach_back {f g : D → D} (hg : ∀ x, g (f x) = x) (d : D) (n : ℕ) :
    g^[n] (f^[n] d) = d := LeftInverse.iterate hg n d

theorem lm_of {k : Kind} {d : D} {c : Cell D} (h : R.Mem k d c) : lm k c.2 = true := by
  obtain ⟨e, i, j⟩ := c
  cases k <;> simp only [RSys.Mem] at h <;> simp only [lm, lmP, decide_eq_true_eq] <;> tauto

theorem root_eq {k : Kind} {d e : D} {p : LP} (hm : R.Mem k d (e, p)) (hd : ld k p = 0)
    (hc : cy k = false) : (e, p) = groot k d := by
  obtain rfl := (c1 k p (lm_of R hm)).2.2 hd hc
  cases k <;> simp [cy] at hc <;> simp [RSys.Mem, info, inE, inE'] at hm <;>
    simp [groot, info, hm]

theorem reach_root {k : Kind} {d e : D} {p : LP} (hm : R.Mem k d (e, p)) (hd : ld k p = 0) :
    ∃ n, (gpar R k)^[n] (e, p) = groot k d := by
  have hl := lm_of R hm
  cases hcy : cy k
  · exact ⟨0, root_eq R hm hd hcy⟩
  obtain ⟨i, j⟩ := p
  cases k <;> simp [cy] at hcy
  case N =>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 :=
      (by decide +kernel : ∀ i j, lm .N (i, j) = true → ld .N (i, j) = 0 → i = 0 ∧ j = 0) i j hl hd
    obtain ⟨n, rfl⟩ := hm.1
    refine ⟨n, ?_⟩
    have : ∀ n e, (gpar R .N)^[n] (e, 0, 0) = (R.rotInv^[n] e, 0, 0) := by
      intro n; induction n with
      | zero => intro; rfl
      | succ n ih => intro e; exact ih _
    rw [this, reach_back (g := R.rotInv) (fun x => by simp [RSys.rot, RSys.rotInv, R.twin_twin, R.prev_next])]; rfl
  case F =>
    obtain ⟨rfl, rfl⟩ : i = 3 ∧ j = 3 :=
      (by decide +kernel : ∀ i j, lm .F (i, j) = true → ld .F (i, j) = 0 → i = 3 ∧ j = 3) i j hl hd
    obtain ⟨n, hn⟩ := Reach.symm (R.next_per d) hm.1
    refine ⟨n, ?_⟩
    have : ∀ n e, (gpar R .F)^[n] (e, 3, 3) = (R.next^[n] e, 3, 3) := by
      intro n; induction n with
      | zero => intro; rfl
      | succ n ih => intro e; exact ih _
    rw [this, hn]; rfl
  case E =>
    have hp := (by decide +kernel : ∀ i j, lm .E (i, j) = true → ld .E (i, j) = 0 →
      (i, j) = (3, 0) ∧ inE i j ∨ (i, j) = (0, 3) ∧ inE' i j) i j hl hd
    have A : ∀ e, (gpar R .E)^[2] (e, 3, 0) = (R.twin e, 3, 0) := fun e => by
      change gpar R .E (gpar R .E (e, 3, 0)) = _
      rw [gpar_E, gpar_E', RSys.rot, R.prev_next]
    have A' : ∀ e, e = d ∨ e = R.twin d → ∃ n, (gpar R .E)^[n] (e, 3, 0) = groot .E d := by
      rintro e (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨2, by rw [A, R.twin_twin]; rfl⟩
    rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · rcases hm with ⟨h, -⟩ | ⟨-, h⟩
      · exact A' e h
      · exact absurd h (not_both _ _ h')
    · rcases hm with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h' (not_both _ _ h)
      · obtain ⟨n, hn⟩ := A' (R.prev e) (by
          rcases h with rfl | rfl <;> simp [R.prev_next])
        exact ⟨n + 1, hn⟩

theorem bd_mem (k : Kind) (d : D) : R.Mem k d (d, (info k).2.2.1) := by
  cases k <;> simp [RSys.Mem, info, inN, inF, inE, inE'] <;> exact ⟨0, rfl⟩

theorem closing {k : Kind} {d : D} (hld : ld k (info k).2.1 = 0) {c : Cell D} {s : Fin 4}
    (h : isup k (c.2, s) = true) (hn : ¬ (c ≠ groot k d ∧ s = gup k c)) :
    (c, s) = (groot k d, gup k (groot k d)) ∧ cy k = true := by
  simp only [isup, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain rfl : c = groot k d := by_contra fun hne => hn ⟨hne, h.2⟩
  refine ⟨by rw [h.2]; rfl, h.1.resolve_right ?_⟩
  simp [groot, hld]

section
variable (k : Kind) (P : Finset (Cell D))
  (hadj : ∀ c ∈ P, ∀ s, (R.nbr c s).1 ∈ P ↔ la k (c.2, s) = true)

include hadj in
theorem loop4 (e : D) (h : LP × Fin 4) (hin : (e, h.1) ∈ P) (ha : la k h = true)
    (hc : can k h = true) :
    Loop R.nbr P (rl e h) 4 ∧ ∀ i, 0 < i → i < 4 →
      lrk k (lc ((st R.nbr)^[i] (rl e h))) < lrk k h := by
  have hins : ∀ e h, (e, h.1) ∈ P → la k h = true → Ins R.nbr P (rl e h) :=
    fun e h h1 h2 => ⟨h1, (hadj _ h1 _).2 h2⟩
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, h4, m1, m2, m3⟩ := (c2 k h ha).2.2 hc
  have i0 := hins e h hin ha
  have e1 : (st R.nbr)^[1] (rl e h) = rl ((mv h).ap R e) (lst h) := st_rl R e h
  have i1 : Ins R.nbr P (rl ((mv h).ap R e) (lst h)) :=
    hins _ _ (by have := i0.2; rwa [nbr_rl'] at this) a1
  have e2 : (st R.nbr)^[2] (rl e h) = rl ((mv h).ap R e) (lst (lst h)) := by
    rw [iterate_succ_apply', e1, st_rl, m1, ap_h]
  have i2 : Ins R.nbr P (rl ((mv h).ap R e) (lst (lst h))) :=
    hins _ _ (by have := i1.2; rwa [nbr_rl', m1, ap_h] at this) a2
  have e3 : (st R.nbr)^[3] (rl e h) = rl e (lst (lst (lst h))) := by
    rw [iterate_succ_apply', e2, st_rl, m2, ap_minv]
  have i3 : Ins R.nbr P (rl e (lst (lst (lst h)))) :=
    hins _ _ (by have := i2.2; rwa [nbr_rl', m2, ap_minv] at this) a3
  refine ⟨⟨by norm_num, ?_, fun i hi => ?_⟩, fun i i0' hi => ?_⟩
  · rw [iterate_succ_apply', e3, st_rl, m3, h4, ap_h]
  · interval_cases i
    · exact i0
    · rw [e1]; exact i1
    · rw [e2]; exact i2
    · rw [e3]; exact i3
  · interval_cases i
    · rw [e1]; exact b1
    · rw [e2]; exact b2
    · rw [e3]; exact b3

end

theorem centre (k : Kind) (d : D) (P : Finset (Cell D))
    (hadj : ∀ c ∈ P, ∀ s, (R.nbr c s).1 ∈ P ↔ la k (c.2, s) = true)
    (hlm : ∀ c ∈ P, lm k c.2 = true)
    (hreach : ∀ c ∈ P, ∃ n, (gpar R k)^[n] c = groot k d)
    (hrm : groot k d ∈ P) (hld : ld k (info k).2.1 = 0) (hcy : cy k = true) :
    ∃ n, Loop R.nbr P (groot k d, gup k (groot k d)) n ∧ ∀ i, 0 < i → i < n →
      Tree R.nbr (groot k d) (gup k) ((st R.nbr)^[i] (groot k d, gup k (groot k d))) := by
  let g : Cell D → Cell D × Fin 4 := fun c => (c, gup k c)
  let Q : Cell D → Prop := fun c => c ∈ P ∧ ld k c.2 = 0
  have hQ : ∀ c, Q c → Ins R.nbr P (g c) ∧ Q (gpar R k c) ∧ st R.nbr (g c) = g (gpar R k c) := by
    rintro ⟨e, p⟩ ⟨hc, h0⟩
    obtain ⟨h1, h2, h3⟩ := (c1 k p (hlm _ hc)).2.1 h0 hcy
    have i1 := (hadj _ hc _).2 h1
    refine ⟨⟨hc, i1⟩, ?_, ?_⟩
    · rw [nbr_rl R e (p, lup k p)] at i1
      simp only [gpar, gup]; rw [nbr_rl R e (p, lup k p)]; exact ⟨i1, h2⟩
    · change st R.nbr (rl e (p, lup k p)) = _
      simp only [g, gpar, gup]
      rw [nbr_rl R e (p, lup k p), st_rl, h3]
  have hit : ∀ n, (st R.nbr)^[n] (g (groot k d)) = g ((gpar R k)^[n] (groot k d)) ∧
      Q ((gpar R k)^[n] (groot k d)) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hrm, hld⟩
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih.1]
      exact ⟨(hQ _ ih.2).2.2, (hQ _ ih.2).2.1⟩
  obtain ⟨n, hn⟩ := hreach _ (hQ _ (hit 0).2).2.1.1
  have hper : ∃ n, 0 < n ∧ (gpar R k)^[n] (groot k d) = groot k d := ⟨n + 1, n.succ_pos, hn⟩
  classical
  change ∃ n, Loop R.nbr P (g (groot k d)) n ∧ ∀ i, 0 < i → i < n →
      Tree R.nbr (groot k d) (gup k) ((st R.nbr)^[i] (g (groot k d)))
  refine ⟨Nat.find hper, ⟨(Nat.find_spec hper).1, ?_, fun i _ => ?_⟩,
    fun i i0 i1 => .inl ⟨?_, ?_⟩⟩
  · rw [(hit _).1, (Nat.find_spec hper).2]
  · rw [(hit i).1]; exact (hQ _ (hit i).2).1
  · rw [(hit i).1]; exact fun h => Nat.find_min hper i1 ⟨i0, h⟩
  · rw [(hit i).1]

variable [DecidableEq D]

theorem good_of (k : Kind) (d : D) (P : Finset (Cell D)) (hP : ∀ c, c ∈ P ↔ R.Mem k d c) :
    Good R.nbr P := by
  obtain ⟨a, ha⟩ := kd_surj k
  have h3 := c3' a
  rw [ha] at h3
  obtain ⟨hsl, hld, hbd⟩ := h3
  have hpat : ∀ c, c ∈ pat R (info k).1.1 (info k).1.2 (groot k d) ↔ c ∈ P := fun c => by
    rw [hP, pat_some R (c := groot k d) hsl]; rfl
  have hrm : groot k d ∈ P := (hpat _).1 ((self_mem_pat R _ _ _).2 (by simp [act, groot, hsl]))
  have hadj : ∀ c ∈ P, ∀ s, (R.nbr c s).1 ∈ P ↔ la k (c.2, s) = true := fun c hc s => by
    rw [← hpat, ← pat_eq R ((hpat c).2 hc)]
    exact mem_pat_nbr R _ _ c s
  have hlm : ∀ c ∈ P, lm k c.2 = true := fun c hc => lm_of R ((hP c).1 hc)
  have hinv : ∀ c ∈ P, ∀ s, (R.nbr c s).1 ∈ P → R.nbr (R.nbr c s).1 (R.nbr c s).2 = (c, s) := by
    rintro ⟨e, p⟩ - s -
    obtain ⟨h1, h2, -⟩ := c0 p.1 p.2 s
    rw [nbr_rl R e (p, s), nbr_rl', h1, ← h2, ap_minv']
  have hor : ∀ c ∈ P, ∀ s, (R.nbr c s).1 ∈ P → (s.1 < 2 ↔ ¬ (R.nbr c s).2.1 < 2) := by
    rintro ⟨e, p⟩ - s -
    rw [nbr_rl R e (p, s)]
    exact (c0 p.1 p.2 s).2.2
  have hdesc : ∀ n c, c ∈ P → ld k c.2 = n → ∃ m, (gpar R k)^[m] c ∈ P ∧
      ld k ((gpar R k)^[m] c).2 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro ⟨e, p⟩ hc rfl
      rcases Nat.eq_zero_or_pos (ld k p) with h0 | h0
      · exact ⟨0, hc, h0⟩
      obtain ⟨h1, h2⟩ := (c1 k p (hlm _ hc)).1 h0
      have hin := (hadj _ hc _).2 h1
      rw [nbr_rl R e (p, lup k p)] at hin
      obtain ⟨m, hm⟩ := ih _ h2 _ hin rfl
      refine ⟨m + 1, ?_⟩
      rw [iterate_succ_apply, gpar, gup, nbr_rl R e (p, lup k p)]
      exact hm
  have hreach : ∀ c ∈ P, ∃ n, (gpar R k)^[n] c = groot k d := by
    intro c hc
    obtain ⟨m, hm, h0⟩ := hdesc _ c hc rfl
    rw [hP] at hm
    obtain ⟨n, hn⟩ := reach_root R (e := ((gpar R k)^[m] c).1) hm h0
    exact ⟨n + m, by rw [iterate_add_apply]; exact hn⟩
  have hupIn : ∀ c ∈ P, c ≠ groot k d → (R.nbr c (gup k c)).1 ∈ P := by
    intro c hc hne
    rw [hadj c hc]
    rcases Nat.eq_zero_or_pos (ld k c.2) with h0 | h0
    · cases hcy : cy k
      · exact absurd (root_eq R (e := c.1) ((hP c).1 hc) h0 hcy) hne
      · exact ((c1 k c.2 (hlm c hc)).2.1 h0 hcy).1
    · exact ((c1 k c.2 (hlm c hc)).1 h0).1
  refine Cert.good (r := groot k d) (up := gup k) (rk := grk k)
    ⟨hinv, hor, hrm, hupIn, hreach, ⟨_, (hP _).2 (bd_mem R k d), (info k).2.2.2, ?_⟩, ?_⟩
  · rw [hadj _ ((hP _).2 (bd_mem R k d))]
    exact fun h => Bool.false_ne_true (hbd.symm.trans h)
  rintro ⟨e, p⟩ hc s hs
  have ha' := (hadj _ hc s).1 hs
  obtain ⟨-, hcase, -⟩ := c2 k (p, s) ha'
  by_cases ht : (e, p) ≠ groot k d ∧ s = gup k (e, p) ∨
      ((R.nbr (e, p) s).1 ≠ groot k d ∧ (R.nbr (e, p) s).2 = gup k (R.nbr (e, p) s).1)
  · exact .inl ht
  right
  rcases hcase with htr | ⟨hcs, hrk, -⟩
  · -- the closing side at the centre
    simp only [ltr, Bool.or_eq_true] at htr
    have hcl : ((e, p), s) = (groot k d, gup k (groot k d)) ∧ cy k = true ∨
        R.nbr (e, p) s = (groot k d, gup k (groot k d)) ∧ cy k = true := by
      rcases htr with h | h
      · exact .inl (closing hld h fun h' => ht (.inl h'))
      · rw [nbr_rl R e (p, s)] at ht ⊢
        exact .inr (closing hld h fun h' => ht (.inr h'))
    have hcy : cy k = true := hcl.elim (·.2) (·.2)
    obtain ⟨n, L, hi⟩ := centre R k d P hadj hlm hreach hrm hld hcy
    exact ⟨_, n, hcl.imp (·.1.symm) (·.1.symm), L, fun i i0 i1 => .inl (hi i i0 i1)⟩
  · rcases hcs with hcs | hcs
    · obtain ⟨L, hi⟩ := loop4 R k P hadj e _ hc ha' hcs
      exact ⟨_, 4, .inl rfl, L, fun i i0 i1 => .inr (hi i i0 i1)⟩
    · have hin := hinv _ hc s hs
      have ha2 := (hadj _ hs _).1 (by rw [hin]; exact hc)
      rw [nbr_rl R e (p, s)] at hs ha2 ⊢
      obtain ⟨L, hi⟩ := loop4 R k P hadj _ _ hs ha2 hcs
      refine ⟨_, 4, .inr rfl, L, fun i i0 i1 => .inr ?_⟩
      have := hi i i0 i1
      rwa [hrk] at this

end

end GapLabelling.Shared.Peel

/-- Every patch of the mesh is good. -/
theorem GapLabelling.Shared.patchesGood : GapLabelling.Sobolev.PatchesGood := fun _ R k d P hP =>
  @GapLabelling.Shared.Peel.good_of _ R (Classical.decEq _) k d P hP
end
end
