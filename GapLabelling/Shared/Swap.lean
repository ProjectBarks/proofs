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

public import GapLabelling.Shared.SwapGeo

@[expose] public section

section
/-!
# The swap piece
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Swap.Par
variable (q : Par)

/-! Triangles `(false, g)` have corners `A g`, `A (upA g)`, `B (pB g)`.
Triangles `(true, h)` have corners `B (upB h)`, `B h`, `A (pA h)`. -/

/-- The base of a side. -/
def base : Bool → Base
  | false => q.A
  | true => q.B

/-- Lower rung of a triangle. -/
def lo (p : Pl) : Bool × Lam → Lam × Lam
  | (false, g) => (g, q.pB p g)
  | (true, h) => (q.pA p h, h)

/-- Upper rung of a triangle. -/
def hi' (p : Pl) : Bool × Lam → Lam × Lam
  | (false, g) => (q.upA p g, q.pB p g)
  | (true, h) => (q.pA p h, q.upB p h)

/-- The triangle above a rung. -/
def above (p : Pl) (r : Lam × Lam) : Bool × Lam :=
  if eta q.i (q.v - q.u) ≤ q.E p r.1 r.2 then (false, r.1) else (true, r.2)

/-- The triangle below a rung. -/
def below (p : Pl) (r : Lam × Lam) : Bool × Lam :=
  if eta q.i 0 ≤ q.E p r.1 r.2 then (true, q.dnB p r.2) else (false, q.dnA p r.1)

/-- A rung of the strip. -/
def Rung (p : Pl) (r : Lam × Lam) : Prop :=
  q.A.Pres p r.1 ∧ q.B.Pres p r.2 ∧ q.Rel r.1 r.2 ∧ -q.α ≤ q.E p r.1 r.2 ∧ q.E p r.1 r.2 < q.β

/-- The triangle is present. -/
def On (p : Pl) (t : Bool × Lam) : Prop := (q.base t.1).Pres p t.2

variable {q} {p : Pl}

lemma above_pos {g h : Lam} (H : q.β - q.α ≤ q.E p g h) : q.above p (g, h) = (false, g) :=
  if_pos (by rwa [eta_sub])
lemma above_neg {g h : Lam} (H : q.E p g h < q.β - q.α) : q.above p (g, h) = (true, h) :=
  if_neg (by rw [eta_sub]; exact not_le.2 H)
lemma below_pos {g h : Lam} (H : 0 ≤ q.E p g h) : q.below p (g, h) = (true, q.dnB p h) :=
  if_pos (by rwa [eta_zero])
lemma below_neg {g h : Lam} (H : q.E p g h < 0) : q.below p (g, h) = (false, q.dnA p g) :=
  if_neg (by rw [eta_zero]; exact not_le.2 H)

lemma specA (g : Lam) : q.Rel g (q.pB p g) ∧ q.β - q.α ≤ q.E p g (q.pB p g) ∧
    q.E p g (q.pB p g) < q.β := by
  obtain ⟨H, h1, h2⟩ := pB_spec (q := q) p g
  rw [E_upA H] at h1 h2
  exact ⟨H, by linarith, by linarith⟩

lemma specB (h : Lam) : q.Rel (q.pA p h) h ∧ -q.α ≤ q.E p (q.pA p h) h ∧
    q.E p (q.pA p h) h < q.β - q.α := by
  obtain ⟨H, h1, h2⟩ := pA_spec (q := q) p h
  rw [E_upB H] at h1 h2
  exact ⟨H, by linarith, by linarith⟩

lemma pB_eq {g h : Lam} (hh : q.B.Pres p h) (H : q.Rel g h) (h1 : q.β - q.α ≤ q.E p g h)
    (h2 : q.E p g h < q.β) : q.pB p g = h := by
  obtain ⟨H', h3, h4⟩ := specA (q := q) (p := p) g
  exact uniqB (Base.pres_rp _ _) hh H' H (abs_lt.2 ⟨by linarith, by linarith⟩)

lemma pA_eq {g h : Lam} (hg : q.A.Pres p g) (H : q.Rel g h) (h1 : -q.α ≤ q.E p g h)
    (h2 : q.E p g h < q.β - q.α) : q.pA p h = g := by
  obtain ⟨H', h3, h4⟩ := specB (q := q) (p := p) h
  exact uniqA (Base.pres_rp _ _) hg H' H (abs_lt.2 ⟨by linarith, by linarith⟩)

lemma lo_spec {t : Bool × Lam} (ht : q.On p t) : q.Rung p (q.lo p t) ∧ q.above p (q.lo p t) = t := by
  have := q.α_pos; have := q.β_pos
  rcases t with ⟨_ | _, g⟩
  · obtain ⟨H, h1, h2⟩ := specA (q := q) (p := p) g
    exact ⟨⟨ht, Base.pres_rp _ _, H, le_trans (by linarith) h1, h2⟩, above_pos h1⟩
  · obtain ⟨H, h1, h2⟩ := specB (q := q) (p := p) g
    exact ⟨⟨Base.pres_rp _ _, ht, H, h1, lt_trans h2 (by linarith)⟩, above_neg h2⟩

lemma hi_spec {t : Bool × Lam} (ht : q.On p t) :
    q.Rung p (q.hi' p t) ∧ q.below p (q.hi' p t) = t := by
  have := q.α_pos; have := q.β_pos
  rcases t with ⟨_ | _, g⟩
  · obtain ⟨H, h1, h2⟩ := pB_spec (q := q) p g
    refine ⟨⟨Base.pres_rp _ _, Base.pres_rp _ _, (moves_upA p g _).rel H, h1,
      lt_trans h2 q.β_pos⟩, ?_⟩
    exact (below_neg h2).trans (by rw [dnA_upA ht])
  · obtain ⟨H, h1, h2⟩ := pA_spec (q := q) p g
    refine ⟨⟨Base.pres_rp _ _, Base.pres_rp _ _, (moves_upB p _ g).rel H,
      le_trans (by linarith) h1, h2⟩, ?_⟩
    exact (below_pos h1).trans (by rw [dnB_upB ht])

lemma above_spec {r : Lam × Lam} (hr : q.Rung p r) :
    q.On p (q.above p r) ∧ q.lo p (q.above p r) = r := by
  obtain ⟨g, h⟩ := r
  obtain ⟨hg, hh, H, h1, h2⟩ : q.A.Pres p g ∧ q.B.Pres p h ∧ q.Rel g h ∧
    -q.α ≤ q.E p g h ∧ q.E p g h < q.β := hr
  rcases le_or_gt (q.β - q.α) (q.E p g h) with h3 | h3
  · rw [above_pos h3]; exact ⟨hg, by simp only [lo, pB_eq hh H h3 h2]⟩
  · rw [above_neg h3]; exact ⟨hh, by simp only [lo, pA_eq hg H h1 h3]⟩

lemma below_spec {r : Lam × Lam} (hr : q.Rung p r) :
    q.On p (q.below p r) ∧ q.hi' p (q.below p r) = r := by
  obtain ⟨g, h⟩ := r
  obtain ⟨hg, hh, H, h1, h2⟩ : q.A.Pres p g ∧ q.B.Pres p h ∧ q.Rel g h ∧
    -q.α ≤ q.E p g h ∧ q.E p g h < q.β := hr
  rcases le_or_gt 0 (q.E p g h) with h3 | h3
  · rw [below_pos h3]
    refine ⟨Base.pres_rp _ _, ?_⟩
    simp only [hi', upB_dnB hh]
    rw [pA_eq hg ((moves_dnB p g h).rel H) (by rw [E_dnB H]; linarith) (by rw [E_dnB H]; linarith)]
  · rw [below_neg h3]
    refine ⟨Base.pres_rp _ _, ?_⟩
    simp only [hi', upA_dnA hg]
    rw [pB_eq hh ((moves_dnA p g h).rel H) (by rw [E_dnA H]; linarith) (by rw [E_dnA H]; linarith)]

/-! ### Sides -/

variable (q)

/-- The side index of the lower rung. -/
def kLo (b : Bool) : Fin 3 := if b then 1 else 2
/-- The side index of the upper rung. -/
def kHi (b : Bool) : Fin 3 := if b then 2 else 1

def vert (p : Pl) (d : Sd Bool) : Bool × Lam :=
  if d.1 then ![(true, q.upB p d.2.1), (true, d.2.1), (false, q.pA p d.2.1)] d.2.2
  else ![(false, d.2.1), (false, q.upA p d.2.1), (true, q.pB p d.2.1)] d.2.2

/-- Whether an interior side is the upper rung. -/
def isUp (d : Sd Bool) : Bool := d.2.2 == kHi d.1

/-- The rung of an interior side. -/
def rung (p : Pl) (d : Sd Bool) : Lam × Lam :=
  if isUp d then q.hi' p (d.1, d.2.1) else q.lo p (d.1, d.2.1)

def twin (p : Pl) (d : Sd Bool) : Sd Bool :=
  if isUp d then ((q.above p (q.hi' p (d.1, d.2.1))).1, (q.above p (q.hi' p (d.1, d.2.1))).2,
    kLo (q.above p (q.hi' p (d.1, d.2.1))).1)
  else ((q.below p (q.lo p (d.1, d.2.1))).1, (q.below p (q.lo p (d.1, d.2.1))).2,
    kHi (q.below p (q.lo p (d.1, d.2.1))).1)

lemma tab : ∀ (b : Bool) (k : Fin 3), k ≠ 0 → k = kHi b ∨ k = kLo b := by decide
lemma tab2 : ∀ b : Bool, kHi b ≠ 0 ∧ kLo b ≠ 0 ∧ kHi b ≠ kLo b ∧
    (kLo b + 1 = if b then 2 else 0) ∧ (kHi b + 1 = if b then 0 else 2) := by decide

lemma isUp_hi (b : Bool) (g : Lam) : isUp (b, g, kHi b) = true := by simp [isUp]
lemma isUp_lo (b : Bool) (g : Lam) : isUp (b, g, kLo b) = false := by
  simp [isUp, (tab2 b).2.2.1.symm]

variable {q}

lemma twin_hi (t : Bool × Lam) : q.twin p (t.1, t.2, kHi t.1) =
    ((q.above p (q.hi' p t)).1, (q.above p (q.hi' p t)).2, kLo (q.above p (q.hi' p t)).1) := by
  rw [twin, isUp_hi]; rfl
lemma twin_lo (t : Bool × Lam) : q.twin p (t.1, t.2, kLo t.1) =
    ((q.below p (q.lo p t)).1, (q.below p (q.lo p t)).2, kHi (q.below p (q.lo p t)).1) := by
  rw [twin, isUp_lo]; rfl
lemma rung_hi (t : Bool × Lam) : q.rung p (t.1, t.2, kHi t.1) = q.hi' p t := by
  rw [rung, isUp_hi]; rfl
lemma rung_lo (t : Bool × Lam) : q.rung p (t.1, t.2, kLo t.1) = q.lo p t := by
  rw [rung, isUp_lo]; rfl

lemma vert_hi (t : Bool × Lam) : q.vert p (t.1, t.2, kHi t.1) = (false, (q.hi' p t).1) := by
  rcases t with ⟨_ | _, g⟩ <;> rfl
lemma vert_lo (t : Bool × Lam) : q.vert p (t.1, t.2, kLo t.1) = (true, (q.lo p t).2) := by
  rcases t with ⟨_ | _, g⟩ <;> rfl
lemma vert_hi_nx (t : Bool × Lam) : q.vert p (t.1, t.2, kHi t.1 + 1) = (true, (q.hi' p t).2) := by
  rw [(tab2 t.1).2.2.2.2]; rcases t with ⟨_ | _, g⟩ <;> rfl
lemma vert_lo_nx (t : Bool × Lam) : q.vert p (t.1, t.2, kLo t.1 + 1) = (false, (q.lo p t).1) := by
  rw [(tab2 t.1).2.2.2.1]; rcases t with ⟨_ | _, g⟩ <;> rfl

lemma cases_int {d : Sd Bool} (hk : d.2.2 ≠ 0) {C : Sd Bool → Prop}
    (h1 : ∀ t : Bool × Lam, C (t.1, t.2, kHi t.1)) (h2 : ∀ t : Bool × Lam, C (t.1, t.2, kLo t.1)) :
    C d := by
  obtain ⟨b, g, k⟩ := d
  rcases tab b k hk with rfl | rfl
  exacts [h1 (b, g), h2 (b, g)]

/-! ### Rank -/

variable (q)

def γ : ℝ := min q.α q.β
lemma γ_pos : 0 < q.γ := lt_min q.α_pos q.β_pos

def rk (e : ℝ) : ℕ := ⌊(q.β - e) / q.γ⌋₊ + 1

def rank (p : Pl) (d : Sd Bool) : ℕ :=
  if d.2.2 = 0 then 0 else q.rk (q.E p (q.rung p d).1 (q.rung p d).2)

lemma rk_lt {e δ : ℝ} (hδ : q.γ ≤ δ) (he : e + δ < q.β) : q.rk (e + δ) < q.rk e := by
  unfold rk
  have hγ := q.γ_pos
  have : (q.β - (e + δ)) / q.γ + 1 ≤ (q.β - e) / q.γ := by
    rw [div_add_one hγ.ne']; gcongr; linarith
  have h0 : 0 ≤ (q.β - (e + δ)) / q.γ := div_nonneg (by linarith) hγ.le
  have := Nat.floor_mono this
  rw [Nat.floor_add_one h0] at this
  omega

lemma rk_le {e : ℝ} (he : -q.α ≤ e) : q.rk e ≤ ⌊(q.β + q.α) / q.γ⌋₊ + 1 := by
  unfold rk
  have := q.γ_pos
  gcongr; linarith

variable {q}

lemma rank_hi (t : Bool × Lam) : q.rank p (t.1, t.2, kHi t.1) =
    q.rk (q.E p (q.hi' p t).1 (q.hi' p t).2) := by
  rw [rank, if_neg (tab2 t.1).1, rung_hi]
lemma rank_lo (t : Bool × Lam) : q.rank p (t.1, t.2, kLo t.1) =
    q.rk (q.E p (q.lo p t).1 (q.lo p t).2) := by
  rw [rank, if_neg (tab2 t.1).2.1, rung_lo]
lemma rank_zero (b : Bool) (g : Lam) : q.rank p (b, g, 0) = 0 := if_pos rfl

lemma rank_le' {d : Sd Bool} (hd : q.On p (d.1, d.2.1)) :
    q.rank p d ≤ ⌊(q.β + q.α) / q.γ⌋₊ + 1 := by
  by_cases hk : d.2.2 = 0
  · rw [rank, if_pos hk]; exact Nat.zero_le _
  refine cases_int hk (C := fun d => q.On p (d.1, d.2.1) → q.rank p d ≤ _) (fun t ht => ?_)
    (fun t ht => ?_) hd
  · rw [rank_hi]; exact q.rk_le (hi_spec ht).1.2.2.2.1
  · rw [rank_lo]; exact q.rk_le (lo_spec ht).1.2.2.2.1

lemma rank_lt' {d : Sd Bool} (hd : q.On p (d.1, d.2.1)) (hk : d.2.2 ≠ 0) :
    q.rank p (q.twin p d).nx < q.rank p d := by
  refine cases_int hk (C := fun d => q.On p (d.1, d.2.1) →
    q.rank p (q.twin p d).nx < q.rank p d) (fun t ht => ?_) (fun t ht => ?_) hd
  · rw [rank_hi, twin_hi]
    obtain ⟨hr, -⟩ := hi_spec ht
    obtain ⟨h1, h2⟩ := above_spec hr
    simp only [Sd.nx]
    generalize q.above p (q.hi' p t) = s at h1 h2
    rw [(tab2 s.1).2.2.2.1]
    rcases s with ⟨_ | _, h⟩
    · rw [if_neg (by simp), rank_zero]; exact Nat.succ_pos _
    · rw [if_pos rfl, show (2 : Fin 3) = kHi true from rfl, rank_hi (true, h)]
      have h3 := (hi_spec h1).1.2.2.2.2
      rw [← h2]
      have H : q.Rel (q.pA p h) h := (specB h).1
      change q.E p (q.pA p h) (q.upB p h) < _ at h3
      change q.rk (q.E p (q.pA p h) (q.upB p h)) < q.rk (q.E p (q.pA p h) h)
      rw [E_upB H] at h3 ⊢
      exact q.rk_lt (min_le_left _ _) h3
  · rw [rank_lo, twin_lo]
    obtain ⟨hr, -⟩ := lo_spec ht
    obtain ⟨h1, h2⟩ := below_spec hr
    simp only [Sd.nx]
    generalize q.below p (q.lo p t) = s at h1 h2
    rw [(tab2 s.1).2.2.2.2]
    rcases s with ⟨_ | _, h⟩
    · rw [if_neg (by simp), show (2 : Fin 3) = kLo false from rfl, rank_lo (false, h)]
      have h3 := (lo_spec h1).1.2.2.2.2
      rw [← h2]
      have H : q.Rel h (q.pB p h) := (specA h).1
      change q.E p h (q.pB p h) < _ at h3
      change q.rk (q.E p h (q.pB p h)) < q.rk (q.E p (q.upA p h) (q.pB p h))
      rw [E_upA H]
      have := q.rk_lt (e := q.E p h (q.pB p h) - q.β) (δ := q.β) (min_le_right _ _)
        (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
    · rw [if_pos rfl, rank_zero]; exact Nat.succ_pos _

/-! ### Equivariance and locality -/

lemma lo_mv (w : Lam) (t : Bool × Lam) :
    q.lo (p + proj w) (t.1, t.2 + w) = ((q.lo p t).1 + w, (q.lo p t).2 + w) := by
  rcases t with ⟨_ | _, g⟩ <;> simp [lo, pA_mv, pB_mv]
lemma hi_mv (w : Lam) (t : Bool × Lam) :
    q.hi' (p + proj w) (t.1, t.2 + w) = ((q.hi' p t).1 + w, (q.hi' p t).2 + w) := by
  rcases t with ⟨_ | _, g⟩ <;> simp [hi', pA_mv, pB_mv, upA_mv, upB_mv]

lemma twin_mv' (w : Lam) {d : Sd Bool} (hd : q.On p (d.1, d.2.1)) (hk : d.2.2 ≠ 0) :
    q.twin (p + proj w) (d.mv w) = (q.twin p d).mv w := by
  refine cases_int hk (C := fun d => q.On p (d.1, d.2.1) →
    q.twin (p + proj w) (d.mv w) = (q.twin p d).mv w) (fun t ht => ?_) (fun t ht => ?_) hd
  · change q.twin _ (t.1, t.2 + w, kHi t.1) = _
    rw [twin_hi (t.1, t.2 + w), twin_hi, hi_mv]
    simp only [above, E_mv (hi_spec ht).1.2.2.1]
    split_ifs <;> rfl
  · change q.twin _ (t.1, t.2 + w, kLo t.1) = _
    rw [twin_lo (t.1, t.2 + w), twin_lo, lo_mv]
    simp only [below, E_mv (lo_spec ht).1.2.2.1, dnA_mv, dnB_mv]
    split_ifs <;> rfl

lemma twin_vert' {d : Sd Bool} (hd : q.On p (d.1, d.2.1)) (hk : d.2.2 ≠ 0) :
    q.vert p (q.twin p d).nx = q.vert p d := by
  refine cases_int hk (C := fun d => q.On p (d.1, d.2.1) →
    q.vert p (q.twin p d).nx = q.vert p d) (fun t ht => ?_) (fun t ht => ?_) hd
  · rw [twin_hi, vert_hi]
    refine (vert_lo_nx (q := q) (p := p) (q.above p (q.hi' p t))).trans ?_
    rw [(above_spec (hi_spec ht).1).2]
  · rw [twin_lo, vert_lo]
    refine (vert_hi_nx (q := q) (p := p) (q.below p (q.lo p t))).trans ?_
    rw [(below_spec (lo_spec ht).1).2]

variable (q)

lemma loc_lo (t : Bool × Lam) : LocOn (fun p => q.On p t) fun p => q.lo p t := by
  rcases t with ⟨_ | _, g⟩
  · exact (loc_pB (Base.loc_pres g) (q.A.bdd_pres g) g).map fun h => (g, h)
  · exact (loc_pA (Base.loc_pres g) (q.B.bdd_pres g) g).map fun h => (h, g)

lemma loc_hi (t : Bool × Lam) : LocOn (fun p => q.On p t) fun p => q.hi' p t := by
  rcases t with ⟨_ | _, g⟩
  · have hP := Base.loc_pres (B := q.A) g
    exact (locOn_rp q.A hP (q.A.bdd_pres g) (g + q.v)).map₂ (loc_pB hP (q.A.bdd_pres g) g) Prod.mk
  · have hP := Base.loc_pres (B := q.B) g
    exact (loc_pA hP (q.B.bdd_pres g) g).map₂ (locOn_rp q.B hP (q.B.bdd_pres g) (g - q.u)) Prod.mk

lemma loc_twin' (b : Bool) (k : Fin 3) :
    LocOn (fun p => q.On p (b, 0)) fun p => q.twin p (b, 0, k) := by
  have hP : Loc fun p => q.On p (b, 0) := Base.loc_pres 0
  have hb : Bdd fun p => q.On p (b, 0) := (q.base b).bdd_pres 0
  unfold twin
  by_cases hu : isUp (b, 0, k) = true
  · simp only [hu, if_true]
    refine ((q.loc_hi (b, 0)).bind hP (F := fun r p => q.above p r) fun r _ =>
      LocOn.ite (LocOn.of_loc (loc_E (q := q) r.1 r.2 (q.v - q.u))) (LocOn.const (false, r.1))
        (LocOn.const (true, r.2))).map
      fun s => (s.1, s.2, kLo s.1)
  · simp only [hu, if_false, Bool.false_eq_true]
    refine ((q.loc_lo (b, 0)).bind hP (F := fun r p => q.below p r) fun r _ =>
      LocOn.ite (LocOn.of_loc (loc_E (q := q) r.1 r.2 0))
        ((locOn_rp q.B hP hb (r.2 + q.u)).map fun g => (true, g))
        ((locOn_rp q.A hP hb (r.1 - q.v)).map fun g => (false, g))).map
      fun s => (s.1, s.2, kHi s.1)

lemma loc_vert' (b : Bool) (k : Fin 3) :
    LocOn (fun p => q.On p (b, 0)) fun p => q.vert p (b, 0, k) := by
  cases b
  · have hP := Base.loc_pres (B := q.A) 0
    have hb := q.A.bdd_pres 0
    fin_cases k
    · exact LocOn.const _
    · exact (locOn_rp q.A hP hb (0 + q.v)).map fun g => (false, g)
    · exact (loc_pB hP hb 0).map fun g => (true, g)
  · have hP := Base.loc_pres (B := q.B) 0
    have hb := q.B.bdd_pres 0
    fin_cases k
    · exact (locOn_rp q.B hP hb (0 - q.u)).map fun g => (true, g)
    · exact LocOn.const _
    · exact (loc_pA hP hb 0).map fun g => (false, g)

/-! ### The piece -/

def slot : Bool → Trail
  | false => ⟨q.A, q.v, q.ndA⟩
  | true => ⟨q.B, q.u, q.ndB⟩

lemma slot_B (b : Bool) : (q.slot b).B = q.base b := by cases b <;> rfl

def raw : Raw Bool Bool where
  slot := q.slot
  on p b g := (q.base b).Pres p g
  vert := q.vert
  bd _ k := decide (k = 0)
  twin := q.twin
  out p b g := if b then (true, q.dnB p g, 0) else (false, g, 0)

lemma ne0 {d : Sd Bool} (h : decide (d.2.2 = 0) = false) : d.2.2 ≠ 0 := of_decide_eq_false h

lemma nb_raw (b : Bool) : q.raw.nb b = 1 := by
  change (Finset.univ.filter fun k : Fin 3 => decide (k = 0) = true).card = 1
  decide

def piece : Piece Bool Bool where
  toRaw := q.raw
  on_mv w p b g := Base.pres_add w p g
  vert_mv w p d _ := by
    obtain ⟨b, g, k⟩ := d
    change q.vert _ (b, g + w, k) = ((q.vert p (b, g, k)).1, (q.vert p (b, g, k)).2 + w)
    cases b <;> fin_cases k <;> simp [vert, upA_mv, upB_mv, pA_mv, pB_mv]
  twin_mv w p d hd hk := twin_mv' w hd (ne0 hk)
  out_mv w p b g _ := by cases b <;> simp [raw, Sd.mv, dnB_mv]
  loc_on b := Base.loc_pres 0
  bdd_on b := (q.base b).bdd_pres 0
  loc_vert := q.loc_vert'
  loc_twin b k _ := q.loc_twin' b k
  loc_out b := by
    change LocOn (fun p => (q.slot b).B.Pres p 0) _
    cases b
    · exact LocOn.const _
    · exact (locOn_rp q.B (Base.loc_pres 0) (q.B.bdd_pres 0) (0 + q.u)).map
        fun g => ((true, g, 0) : Sd Bool)
  bd_edge p d hd hk := by
    obtain ⟨b, g, k⟩ := d
    obtain rfl : k = 0 := of_decide_eq_true hk
    cases b
    · exact ⟨rfl, hd, rfl⟩
    · refine ⟨rfl, Base.pres_rp _ _, ?_⟩
      exact (dnB_upB (q := q) hd).symm
  out_vert p d hd hk := by
    obtain ⟨b, g, k⟩ := d
    obtain rfl : k = 0 := of_decide_eq_true hk
    cases b
    · rfl
    · change ((true, q.dnB p (q.upB p g), 0) : Sd Bool) = _
      rw [dnB_upB hd]
  out_spec p b g hg := by
    cases b
    · exact ⟨hg, rfl, rfl⟩
    · refine ⟨Base.pres_rp _ _, rfl, ?_⟩
      change ((true, q.upB p (q.dnB p g)) : Bool × Lam) = _
      rw [upB_dnB hg]
  twin_on p d hd hk := by
    refine cases_int (ne0 hk) (C := fun d => q.On p (d.1, d.2.1) →
      q.On p ((q.twin p d).1, (q.twin p d).2.1) ∧ decide ((q.twin p d).2.2 = 0) = false)
      (fun t ht => ?_) (fun t ht => ?_) hd
    · rw [twin_hi]; exact ⟨(above_spec (hi_spec ht).1).1, decide_eq_false (tab2 _).2.1⟩
    · rw [twin_lo]; exact ⟨(below_spec (lo_spec ht).1).1, decide_eq_false (tab2 _).1⟩
  twin_twin p d hd hk := by
    refine cases_int (ne0 hk) (C := fun d => q.On p (d.1, d.2.1) →
      q.twin p (q.twin p d) = d) (fun t ht => ?_) (fun t ht => ?_) hd
    · obtain ⟨h1, h2⟩ := hi_spec ht
      rw [twin_hi, twin_lo, (above_spec h1).2, h2]
    · obtain ⟨h1, h2⟩ := lo_spec ht
      rw [twin_lo, twin_hi, (below_spec h1).2, h2]
  twin_ne p d hd hk := by
    refine cases_int (ne0 hk) (C := fun d => q.twin p d ≠ d) (fun t e => ?_) (fun t e => ?_)
    · rw [twin_hi] at e
      have := congrArg isUp e
      simp only [isUp_hi, isUp_lo] at this
      exact Bool.false_ne_true this
    · rw [twin_lo] at e
      have := congrArg isUp e
      simp only [isUp_hi, isUp_lo] at this
      exact Bool.false_ne_true this.symm
  twin_vert p d hd hk := twin_vert' hd (ne0 hk)
  rank := q.rank
  K := ⌊(q.β + q.α) / q.γ⌋₊ + 1
  rank_le p d hd := rank_le' hd
  rank_lt p d hd hk := rank_lt' hd (ne0 hk)
  z := 0
  holds := by rw [Raw.euler_zero _ q.nb_raw]; exact Holds.zero

end Swap.Par

/-! ### Signs -/

lemma tcyc_posv {x c y : Lam} (h : IsPath x c y) (w : Lam)
    (hw : ¬ Dep (Base.mk' x c h.1).x (Base.mk' x c h.1).c w) (s : Prop) [Decidable s]
    (hw' : w = if s then y else -y) :
    tcyc x c y = if (0 < dt x c ↔ s) then (Trail.raw _ w hw).cyc else -(Trail.raw _ w hw).cyc := by
  rw [tcyc_raw h h.2]
  by_cases hs : s
  · rw [if_pos hs] at hw'; subst hw'
    by_cases hd : 0 < dt x c <;> simp [hs, hd]
  · rw [if_neg hs] at hw'; subst hw'
    have : (Trail.raw _ (-y) hw).cyc = -(Trail.raw (Base.mk' x c h.1) y h.2).cyc :=
      Trail.cyc_rev ⟨_, y, h.2⟩
    rw [this]
    by_cases hd : 0 < dt x c <;> simp [hs, hd]

lemma sign_aux {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((0 < a * b ↔ 0 < c) ↔ (0 < a * c ↔ 0 < b)) := by
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb <;>
    rcases hc.lt_or_gt with hc | hc <;>
    simp [mul_pos_iff, ha, hb, hc, not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 hc.le]

theorem swapExist : SwapExist := by
  intro x u v h h'
  let q : Swap.Par := ⟨Base.mk' x u h.1, Base.mk' x v h'.1, rfl, rfl, h.2, h'.2⟩
  refine ⟨⟨_, _, q.piece⟩, ?_, by simp [Swap.Par.piece]⟩
  change q.raw.cyc = _ ∨ q.raw.cyc = _
  have hc : q.raw.cyc = (q.slot true).cyc + (q.slot false).cyc := Fintype.sum_bool _
  have e1 := tcyc_posv h q.v q.ndA (0 < eta q.i v) rfl
  have e2 := tcyc_posv h' q.u q.ndB (0 < eta q.i u) rfl
  have s1 : dt x u = along q.i x * eta q.i u := q.A.dt_xc
  have s2 : dt x v = along q.i x * eta q.i v := q.B.dt_xc
  have key := sign_aux (along_ne_zero q.A.hx q.A.hx0) q.hu q.hv
  change ((0 < along q.i x * eta q.i u ↔ 0 < eta q.i v) ↔
    (0 < along q.i x * eta q.i v ↔ 0 < eta q.i u)) at key
  rw [hc, e1, e2, s1, s2]
  change (Trail.raw (Base.mk' x v h'.1) q.u q.ndB).cyc + (Trail.raw (Base.mk' x u h.1) q.v q.ndA).cyc = _ ∨
    (Trail.raw (Base.mk' x v h'.1) q.u q.ndB).cyc + (Trail.raw (Base.mk' x u h.1) q.v q.ndA).cyc = _
  by_cases hs : (0 < along q.i x * eta q.i u ↔ 0 < eta q.i v)
  · rw [if_pos hs, if_pos (key.1 hs)]; left; abel
  · rw [if_neg hs, if_neg (mt key.2 hs)]; right; abel

end GapLabelling.Shared
end
end
