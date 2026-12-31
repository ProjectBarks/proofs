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

public import Fried.Growth.LWalk
public import Fried.Growth.Cocycle

/-! A combinatorial covering of the 1-skeleton extends over the surface, and so labels the
vertices of the lifted skeleton in the universal cover. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function
open Fried.Invariance (Cov Deck pr)

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

/-! ### Descent to the cover -/

variable (R) in
/-- A chosen tile and point over `u`. -/
def lrep (u : Cov S) : Tile R × Plane :=
  ((Tile.exists_mem (R := R) u).choose, (Tile.exists_mem (R := R) u).choose_spec.choose)

lemma lrep_mem (u : Cov S) : (lrep R u).2 ∈ unitSq :=
  (Tile.exists_mem (R := R) u).choose_spec.choose_spec.1
lemma lrep_f (u : Cov S) : (lrep R u).1.f (lrep R u).2 = u :=
  (Tile.exists_mem (R := R) u).choose_spec.choose_spec.2

/-- Descent of an invariant function to the cover. -/
def ldesc {Y : Type} (g : Tile R → Plane → Y) (u : Cov S) : Y := g (lrep R u).1 (lrep R u).2

lemma LInv.ldesc_eq {Y : Type} {g : Tile R → Plane → Y} (hg : LInv R g) (T : Tile R) {p : Plane}
    (hp : p ∈ unitSq) : ldesc g (T.f p) = g T p :=
  hg.eq (lrep_mem _) hp (lrep_f _)

/-! ### The half grid -/

/-- A coordinate in `{0, 1/2, 1}`; `none` is the middle. -/
abbrev Gd := Option Bool

def gc : Gd → ℝ
  | none => 1 / 2
  | some b => bc b

@[simp] lemma gc_none : gc none = 1 / 2 := rfl
@[simp] lemma gc_some (b : Bool) : gc (some b) = bc b := rfl
lemma gc_mem (k : Gd) : gc k ∈ Icc (0 : ℝ) 1 := by
  rcases k with _ | b; exacts [half_mem, bc_mem b]

def gfl (k : Gd) : Gd := k.map not
@[simp] lemma gc_gfl (k : Gd) : gc (gfl k) = 1 - gc k := by
  rcases k with _ | b
  · norm_num [gfl]
  · simp [gfl]
@[simp] lemma gfl_gfl (k : Gd) : gfl (gfl k) = k := by rcases k with _ | b <;> simp [gfl]

abbrev Gp := Gd × Gd
def gp (k : Gp) : Plane := (gc k.1, gc k.2)
lemma gp_mem (k : Gp) : gp k ∈ unitSq := ⟨gc_mem _, gc_mem _⟩
def gflp (k : Gp) : Gp := (gfl k.1, gfl k.2)
@[simp] lemma gp_gflp (k : Gp) : gp (gflp k) = turnPt (gp k) := by simp [gp, gflp, turnPt]
@[simp] lemma gflp_gflp (k : Gp) : gflp (gflp k) = k := by simp [gflp]

def nr1 (ρ t : ℝ) (k : Gd) : Prop := |t - gc k| < ρ
def nr (ρ : ℝ) (p : Plane) (k : Gp) : Prop := nr1 ρ p.1 k.1 ∧ nr1 ρ p.2 k.2

lemma nr1_gfl (ρ t : ℝ) (k : Gd) : nr1 ρ (1 - t) (gfl k) ↔ nr1 ρ t k := by
  rw [nr1, nr1, gc_gfl, show 1 - t - (1 - gc k) = -(t - gc k) by ring, abs_neg]
lemma nr_gflp (ρ : ℝ) (p : Plane) (k : Gp) : nr ρ (turnPt p) (gflp k) ↔ nr ρ p k := by
  simp only [nr, gflp, turnPt, nr1_gfl]

lemma nr1_mono {ρ ρ' t : ℝ} {k : Gd} (h : nr1 ρ t k) (h' : ρ ≤ ρ') : nr1 ρ' t k := h.trans_le h'
lemma nr_mono {ρ ρ' : ℝ} {p : Plane} {k : Gp} (h : nr ρ p k) (h' : ρ ≤ ρ') : nr ρ' p k :=
  ⟨h.1.trans_le h', h.2.trans_le h'⟩

lemma nr1_side {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {b : Bool} {k : Gd} (h : nr1 ρ (bc b) k) : k = some b := by
  unfold nr1 at h; rw [abs_lt] at h
  rcases k with _ | _ | _ <;> cases b <;> simp at h ⊢ <;> linarith [h.1, h.2]

lemma nr1_self {ρ : ℝ} (hρ : 0 < ρ) (b : Bool) : nr1 ρ (bc b) (some b) := by simpa [nr1]

lemma nr1_inj {ρ t : ℝ} (hρ : ρ ≤ 1 / 2) {k k' : Gd} (h : nr1 ρ t k) (h' : nr1 ρ t k')
    (e : mid (gc k) = mid (gc k')) : k = k' := by
  unfold nr1 at h h'; rw [abs_lt] at h h'
  rcases k with _ | _ | _ <;> rcases k' with _ | _ | _ <;> simp [mid] at h h' e ⊢ <;>
    linarith [h.1, h.2, h'.1, h'.2]

lemma nr_inj {ρ : ℝ} (hρ : ρ ≤ 1 / 2) (T : Tile R) {p : Plane} {k k' : Gp} (h : nr ρ p k)
    (h' : nr ρ p k') (e : T.f (gp k) = T.f (gp k')) : k = k' := by
  have e' : mids R false (P R false T.x (gp k)) = mids R false (P R false T.x (gp k')) := by
    rw [P_false, P_false, ← T.proj' (gp_mem k), ← T.proj' (gp_mem k'), e]
  rw [mids_P R _ _ (gp_mem k), mids_P R _ _ (gp_mem k'), Prod.mk.injEq] at e'
  exact Prod.ext (nr1_inj hρ h.1 h'.1 e'.1) (nr1_inj hρ h.2 h'.2 e'.2)

open Classical in
/-- The nearest grid coordinate. -/
def ng1 (t : ℝ) : Gd := if t < 1 / 4 then some false else if t ≤ 3 / 4 then none else some true
def ng (p : Plane) : Gp := (ng1 p.1, ng1 p.2)

lemma nr1_ng1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : nr1 (3 / 8) t (ng1 t) := by
  unfold ng1 nr1; split_ifs <;> rw [abs_lt] <;> simp <;> constructor <;> linarith [ht.1, ht.2]
lemma nr_ng {p : Plane} (hp : p ∈ unitSq) : nr (3 / 8) p (ng p) := ⟨nr1_ng1 _ hp.1, nr1_ng1 _ hp.2⟩

lemma isOpen_nr (ρ : ℝ) (k : Gp) : IsOpen {p | nr ρ p k} :=
  (isOpen_lt (f := fun p : Plane => |p.1 - gc k.1|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : Plane => |p.2 - gc k.2|) (by fun_prop) continuous_const)

lemma nr1_shift {t t' : ℝ} {k : Gd} (h : nr1 (3 / 8) t' k) (hd : |t' - t| < 1 / 16) :
    nr1 (7 / 16) t k := by
  unfold nr1 at *; rw [abs_lt] at *; constructor <;> linarith [h.1, h.2, hd.1, hd.2]

lemma eventually_nr_shift (p : Plane) :
    ∀ᶠ r in 𝓝 p, ∀ k, nr (3 / 8) r k → nr (7 / 16) p k := by
  filter_upwards [Metric.ball_mem_nhds p (show (0 : ℝ) < 1 / 16 by norm_num)] with r hr k hk
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hr
  exact ⟨nr1_shift hk.1 hr.1, nr1_shift hk.2 hr.2⟩

/-! ### Gauges -/

lemma rev_ne (e : Ed Q) : rev G e ≠ e := by
  intro h
  have h1 : halfTurn ((fwd G (!e.1)).symm e.2) = e.2 := congrArg Prod.snd h
  apply fwd_ne (G := G) (!e.1) ((fwd G (!e.1)).symm e.2)
  rw [Equiv.apply_symm_apply, h1]

/-- A chosen element of a set. -/
def pick {E : Type} (s : Set E) (d : E) : E :=
  open Classical in if h : s.Nonempty then h.some else d

lemma pick_mem {E : Type} {s : Set E} (h : s.Nonempty) (d : E) : pick s d ∈ s := by
  rw [pick, dite_eq_left h]; exact h.some_mem

lemma pick_congr {E : Type} {s : Set E} (h : s.Nonempty) (d d' : E) : pick s d = pick s d' := by
  rw [pick, pick, dite_eq_left h, dite_eq_left h]

open Classical in
/-- A chosen orientation of each undirected edge. -/
def eb (G : HalfGluing A B Q) (e : Ed Q) : Bool := decide (pick {e, rev G e} e = e)

lemma eb_rev (e : Ed Q) : eb G (rev G e) = !eb G e := by
  classical
  have h : ({e, rev G e} : Set (Ed Q)).Nonempty := ⟨e, .inl rfl⟩
  unfold eb; rw [rev_rev, pair_comm, pick_congr h (rev G e) e]
  rcases pick_mem h e with hs | hs
  · rw [hs]; simp [(rev_ne (G := G) e).symm]
  · rw [mem_singleton_iff.1 hs]; simp [rev_ne (G := G) e]

lemma rev_turn (d : Bool) (x : Fr Q) : rev G (d, halfTurn x) = (d, fwd G (!d) x) := by
  simp [rev, bwd_turn]

lemma eb_top (d : Bool) (x : Fr Q) : eb G (d, halfTurn x) = !eb G (d, fwd G (!d) x) := by
  rw [← rev_turn (G := G) d x, eb_rev, Bool.not_not]

/-- The corner whose frame serves the grid point `k`. -/
def ac (G : HalfGluing A B Q) (x : Fr Q) : Gp → Cor
  | (some i, some j) => (i, j)
  | (none, none) => (x.2, x.2)
  | (none, some false) => (eb G (false, x), false)
  | (none, some true) => (!eb G (false, halfTurn x), true)
  | (some false, none) => (false, eb G (true, x))
  | (some true, none) => (true, !eb G (true, halfTurn x))

lemma ac_turn (x : Fr Q) (k : Gp) : ac G (halfTurn x) (gflp k) = cflip (ac G x k) := by
  obtain ⟨_ | _ | _, _ | _ | _⟩ := k <;> simp [ac, gflp, gfl, cflip, halfTurn]

lemma ac_right (x : Fr Q) (j : Gd) : ac G (G.right x) (some false, j) = (false, (ac G x (some true, j)).2) := by
  rcases j with _ | j
  · simp [ac, eb_top, fwd]
  · rfl

lemma ac_up (x : Fr Q) (i : Gd) : ac G (G.up x) (i, some false) = ((ac G x (i, some true)).1, false) := by
  rcases i with _ | i
  · simp [ac, eb_top, fwd]
  · rfl

variable {U : Type} (C : Sys G U)

/-- Transport from the lower left corner to the corner `c`. -/
def toC (x : Fr Q) : Cor → Equiv.Perm U
  | (false, false) => 1
  | (true, false) => C.mv (false, x)
  | (false, true) => C.mv (true, x)
  | (true, true) => C.mv (true, G.right x) * C.mv (false, x)

lemma toC_right (x : Fr Q) (j : Bool) (u : U) :
    toC C (G.right x) (false, j) (C.mv (false, x) u) = toC C x (true, j) u := by cases j <;> rfl
lemma toC_up (x : Fr Q) (i : Bool) (u : U) :
    toC C (G.up x) (i, false) (C.mv (true, x) u) = toC C x (i, true) u := by
  cases i; exacts [rfl, (C.sq x u).symm]

lemma toC_turn (x : Fr Q) (c : Cor) (u : U) :
    toC C (halfTurn x) (cflip c) (toC C x (true, true) u) = toC C x c u := by
  have inv : ∀ {e e' : Ed Q} (u : U), rev G e = e' → C.mv e (C.mv e' u) = u := by
    rintro e _ u rfl; simpa using C.mv_rev (rev G e) u
  have h1 : rev G (false, halfTurn x) = (false, G.up x) := rev_turn false x
  have h2 : rev G (true, halfTurn x) = (true, G.right x) := rev_turn true x
  have h3 : rev G (true, G.right (halfTurn x)) = (true, x) := by
    rw [G.right_turn, rev_turn]; simp [fwd]
  obtain ⟨_ | _, _ | _⟩ := c
  · change C.mv (true, G.right (halfTurn x)) (C.mv (false, halfTurn x)
      (C.mv (true, G.right x) (C.mv (false, x) u))) = u
    rw [C.sq x, inv _ h1, inv _ h3]
  · change C.mv (false, halfTurn x) (C.mv (true, G.right x) (C.mv (false, x) u)) = C.mv (true, x) u
    rw [C.sq, inv _ h1]
  · exact inv _ h2
  · rfl

/-- Transport from the lower left corner to the frame of the grid point `k`. -/
def gg (x : Fr Q) (k : Gp) : Equiv.Perm U := toC C x (ac G x k)

/-! ### Tables of transitions -/

/-- The transition from the frame of `k` to that of `k'`. -/
def trk (x : Fr Q) (k k' : Gp) (u : U) : U := gg C x k' ((gg C x k).symm u)

lemma trk_congr {x y : Fr Q} {k k' j j' : Gp} (σ : Equiv.Perm U)
    (h : ∀ u, gg C y j (σ u) = gg C x k u) (h' : ∀ u, gg C y j' (σ u) = gg C x k' u) :
    trk C y j j' = trk C x k k' := by
  funext u
  obtain ⟨v, rfl⟩ := (gg C x k).surjective u
  rw [trk, trk, Equiv.symm_apply_apply, ← h, Equiv.symm_apply_apply, h']

open Classical in
/-- The transitions between the charts near `p`, computed in the tile `T`. -/
def tab (T : Tile R) (p : Plane) (m m' : Cov S) : Option (U → U) :=
  if h : ∃ kk : Gp × Gp, nr (7 / 16) p kk.1 ∧ nr (7 / 16) p kk.2 ∧ T.f (gp kk.1) = m ∧
      T.f (gp kk.2) = m' then some (trk C T.x h.choose.1 h.choose.2) else none

lemma r_le : (7 / 16 : ℝ) ≤ 1 / 2 := by norm_num
lemma r_le' : (3 / 8 : ℝ) ≤ 7 / 16 := by norm_num

lemma tab_eq (T : Tile R) {p : Plane} {k k' : Gp} (h : nr (7 / 16) p k) (h' : nr (7 / 16) p k') :
    tab C T p (T.f (gp k)) (T.f (gp k')) = some (trk C T.x k k') := by
  have hx : ∃ kk : Gp × Gp, nr (7 / 16) p kk.1 ∧ nr (7 / 16) p kk.2 ∧ T.f (gp kk.1) = T.f (gp k) ∧
      T.f (gp kk.2) = T.f (gp k') := ⟨(k, k'), h, h', rfl, rfl⟩
  rw [tab, dite_eq_left hx]
  obtain ⟨a1, a2, a3, a4⟩ := hx.choose_spec
  rw [nr_inj r_le T a1 h a3, nr_inj r_le T a2 h' a4]

lemma tab_some {T : Tile R} {p : Plane} {m m' : Cov S} {f : U → U} (h : tab C T p m m' = some f) :
    ∃ k k', nr (7 / 16) p k ∧ nr (7 / 16) p k' ∧ T.f (gp k) = m ∧ T.f (gp k') = m' ∧
      trk C T.x k k' = f := by
  unfold tab at h
  split_ifs at h with hx
  obtain ⟨a1, a2, a3, a4⟩ := hx.choose_spec
  exact ⟨_, _, a1, a2, a3, a4, Option.some.inj h⟩

/-- The charts containing `p`, computed in the tile `T`. -/
def chs (T : Tile R) (p : Plane) : Set (Cov S) := {m | ∃ k, nr (3 / 8) p k ∧ T.f (gp k) = m}

/-- A correspondence of the charts near two names of one point. -/
structure Corr (T T' : Tile R) (p p' : Plane) (φ : Gp → Gp) (σ : Equiv.Perm U) : Prop where
  near : ∀ ρ, ρ ≤ 1 / 2 → ∀ k, nr ρ p k → nr ρ p' (φ k)
  back : ∀ ρ, ρ ≤ 1 / 2 → ∀ j, nr ρ p' j → ∃ k, nr ρ p k ∧ φ k = j
  pt : ∀ k, nr (7 / 16) p k → T'.f (gp (φ k)) = T.f (gp k)
  gauge : ∀ k, nr (7 / 16) p k → ∀ u, gg C T'.x (φ k) (σ u) = gg C T.x k u

variable {C} in
lemma Corr.chs_eq {T T' : Tile R} {p p' : Plane} {φ : Gp → Gp} {σ : Equiv.Perm U}
    (h : Corr C T T' p p' φ σ) : chs T p = chs T' p' := by
  ext m
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨φ k, h.near _ (r_le'.trans r_le) k hk, h.pt k (nr_mono hk r_le')⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨k, hk, rfl⟩ := h.back _ (r_le'.trans r_le) j hj
    exact ⟨k, hk, (h.pt k (nr_mono hk r_le')).symm⟩

variable {C} in
lemma Corr.tab_eq {T T' : Tile R} {p p' : Plane} {φ : Gp → Gp} {σ : Equiv.Perm U}
    (h : Corr C T T' p p' φ σ) : tab C T p = tab C T' p' := by
  have key : ∀ k k', nr (7 / 16) p k → nr (7 / 16) p k' →
      tab C T p (T.f (gp k)) (T.f (gp k')) = tab C T' p' (T.f (gp k)) (T.f (gp k')) := by
    intro k k' a b
    rw [Growth.tab_eq C T a b, ← h.pt k a, ← h.pt k' b,
      Growth.tab_eq C T' (h.near _ r_le k a) (h.near _ r_le k' b),
      trk_congr C σ (h.gauge k a) (h.gauge k' b)]
  funext m m'
  rcases e : tab C T p m m' with _ | f
  · rcases e' : tab C T' p' m m' with _ | f'
    · rfl
    · obtain ⟨j, j', a, b, rfl, rfl, -⟩ := tab_some C e'
      obtain ⟨k, c, rfl⟩ := h.back _ r_le j a
      obtain ⟨k', d, rfl⟩ := h.back _ r_le j' b
      rw [h.pt k c, h.pt k' d] at e e'
      rw [← e, ← e', key k k' c d]
  · obtain ⟨k, k', a, b, rfl, rfl, -⟩ := tab_some C e
    rw [← key k k' a b, e]

lemma nr1_side' {ρ t t' : ℝ} {b b' : Bool} {k : Gd} (hρ : ρ ≤ 1 / 2) (ht : t = bc b)
    (ht' : t' = bc b') (h : nr1 ρ t k) : nr1 ρ t' (some b') := by
  subst ht ht'
  obtain rfl := nr1_side hρ h
  simpa [nr1] using h

lemma linv_corr {Y : Type} {g : Tile R → Plane → Y}
    (hg : ∀ T T' p p' φ σ, Corr C T T' p p' φ σ → g T p = g T' p') : LInv R g where
  turn T p _ := by
    refine (hg _ _ _ _ gflp (toC C T.x (true, true)) ⟨fun ρ _ k => (nr_gflp _ _ _).2,
      fun ρ _ j hj => ⟨gflp j, by rwa [← nr_gflp, gflp_gflp], gflp_gflp j⟩,
      fun k _ => by simp, fun k _ u => ?_⟩).symm
    rw [gg, gg, Tile.turn_x, ac_turn, toC_turn]
  right T y _ := by
    refine hg _ _ _ _ (fun k => (some false, k.2)) (C.mv (false, T.x))
      ⟨fun ρ hρ k hk => ⟨nr1_side' (b := true) (b' := false) hρ rfl rfl hk.1, hk.2⟩, fun ρ hρ j hj => ?_,
      fun k hk => ?_, fun k hk u => ?_⟩
    · obtain ⟨i, j⟩ := j
      obtain rfl : i = some false := nr1_side hρ (b := false) hj.1
      exact ⟨(some true, j), ⟨nr1_side' (b := false) (b' := true) hρ rfl rfl hj.1, hj.2⟩, rfl⟩
    · obtain ⟨i, j⟩ := k
      obtain rfl : i = some true := nr1_side r_le (b := true) hk.1
      exact (T.f_right (gc_mem j)).symm
    · obtain ⟨i, j⟩ := k
      obtain rfl : i = some true := nr1_side r_le (b := true) hk.1
      rw [gg, gg, Tile.right_x, ac_right]
      have : ac G T.x (some true, j) = (true, (ac G T.x (some true, j)).2) := by
        rcases j with _ | j <;> rfl
      rw [this]; exact toC_right C _ _ u
  up T s _ := by
    refine hg _ _ _ _ (fun k => (k.1, some false)) (C.mv (true, T.x))
      ⟨fun ρ hρ k hk => ⟨hk.1, nr1_side' (b := true) (b' := false) hρ rfl rfl hk.2⟩, fun ρ hρ j hj => ?_,
      fun k hk => ?_, fun k hk u => ?_⟩
    · obtain ⟨i, j⟩ := j
      obtain rfl : j = some false := nr1_side hρ (b := false) hj.2
      exact ⟨(i, some true), ⟨hj.1, nr1_side' (b := false) (b' := true) hρ rfl rfl hj.2⟩, rfl⟩
    · obtain ⟨i, j⟩ := k
      obtain rfl : j = some true := nr1_side r_le (b := true) hk.2
      exact (T.f_up (gc_mem i)).symm
    · obtain ⟨i, j⟩ := k
      obtain rfl : j = some true := nr1_side r_le (b := true) hk.2
      rw [gg, gg, Tile.up_x, ac_up]
      have : ac G T.x (i, some true) = ((ac G T.x (i, some true)).1, true) := by
        rcases i with _ | i <;> rfl
      rw [this]; exact toC_up C _ _ u

lemma linv_tab : LInv R (tab C) := linv_corr C fun _ _ _ _ _ _ h => h.tab_eq
include C in
lemma linv_chs : LInv R chs := linv_corr C fun _ _ _ _ _ _ h => h.chs_eq

variable (R) in
/-- The chart around the grid point `m`. -/
def chart (m : Cov S) : Set (Cov S) := {u | m ∈ ldesc (chs (R := R)) u}

include C in
lemma mem_chart {T : Tile R} {p : Plane} (hp : p ∈ unitSq) {m : Cov S} :
    T.f p ∈ chart R m ↔ ∃ k, nr (3 / 8) p k ∧ T.f (gp k) = m := by
  have := (linv_chs C (R := R)).ldesc_eq T hp
  change m ∈ ldesc chs (T.f p) ↔ m ∈ chs T p
  rw [this]

include C in
lemma mem_chart' {T : Tile R} {p : Plane} (hp : p ∈ unitSq) {k : Gp} (hk : nr (3 / 8) p k) :
    T.f p ∈ chart R (T.f (gp k)) := (mem_chart C hp).2 ⟨k, hk, rfl⟩

variable (R) in
/-- The transition between two charts. -/
def trans' (m m' u : Cov S) : U → U := (ldesc (tab (R := R) C) u m m').getD id

lemma trans'_eq {T : Tile R} {p : Plane} (hp : p ∈ unitSq) {k k' : Gp} (h : nr (7 / 16) p k)
    (h' : nr (7 / 16) p k') : trans' R C (T.f (gp k)) (T.f (gp k')) (T.f p) = trk C T.x k k' := by
  rw [trans', (linv_tab C).ldesc_eq T hp, tab_eq C T h h']; rfl

include C in
lemma isOpen_chart (m : Cov S) : IsOpen (chart R m) := isOpen_of_tiles (R := R) fun T p hp hm => by
  obtain ⟨k, hk, rfl⟩ := (mem_chart C hp).1 hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_nr _ k).mem_nhds hk),
    self_mem_nhdsWithin] with r hr hr'
  exact mem_chart' C (k := k) hr' hr

lemma cocycle : Cocycle U (chart R) (trans' R C) where
  isOpen := isOpen_chart C
  self m u hm v := by
    obtain ⟨T, p, hp, rfl⟩ := Tile.exists_mem (R := R) u
    obtain ⟨k, hk, rfl⟩ := (mem_chart C hp).1 hm
    rw [trans'_eq C hp (nr_mono hk r_le') (nr_mono hk r_le'), trk, Equiv.apply_symm_apply]
  comp m m' m'' u hm hm' hm'' v := by
    obtain ⟨T, p, hp, rfl⟩ := Tile.exists_mem (R := R) u
    obtain ⟨k, hk, rfl⟩ := (mem_chart C hp).1 hm
    obtain ⟨k', hk', rfl⟩ := (mem_chart C hp).1 hm'
    obtain ⟨k'', hk'', rfl⟩ := (mem_chart C hp).1 hm''
    have a := nr_mono hk r_le'; have b := nr_mono hk' r_le'; have c := nr_mono hk'' r_le'
    rw [trans'_eq C hp a b, trans'_eq C hp b c, trans'_eq C hp a c]
    simp [trk]
  loc m m' u hm hm' := by
    filter_upwards [eventually_near (R := R) u (fun _ p r => ∀ k, nr (3 / 8) r k → nr (7 / 16) p k)
      fun _ p _ _ => mem_nhdsWithin_of_mem_nhds (eventually_nr_shift p),
      (isOpen_chart C m).mem_nhds hm,
      (isOpen_chart C m').mem_nhds hm'] with v ⟨T, p, hp, r, hr, e1, e2, hv⟩ h1 h2
    subst e1 e2
    obtain ⟨k, hk, rfl⟩ := (mem_chart C hr).1 h1
    obtain ⟨k', hk', rfl⟩ := (mem_chart C hr).1 h2
    rw [trans'_eq C hr (nr_mono hk r_le') (nr_mono hk' r_le'), trans'_eq C hp (hv k hk) (hv k' hk')]

/-! ### The labeling -/

variable (R) in
/-- `Λ` labels the lifted vertices compatibly with `C`. -/
def Labels (Λ : Cov S → U) : Prop := ∀ e a b, LStep R e a b → Λ b = C.mv e (Λ a)

variable {C} in
lemma Labels.run {Λ : Cov S → U} (hΛ : Labels R C Λ) {a b : Cov S} {l : List (Ed Q)}
    (h : LW R a l b) : Λ b = C.run l (Λ a) := by
  induction h with
  | nil => rfl
  | cons s _ ih => rw [ih, Sys.run_cons, hΛ _ _ _ s]

lemma nr_self (k : Gp) : nr (3 / 8) (gp k) k := by
  constructor <;> simp [nr1, gp]

/-- A labeling of the lifted vertices with a prescribed value. -/
theorem exists_labels (T₀ : Tile R) (u₀ : U) :
    ∃ Λ : Cov S → U, Labels R C Λ ∧ Λ (T₀.f (0, 0)) = u₀ := by
  have hc : ∀ T : Tile R, T.f (0, 0) ∈ chart R (T.f (0, 0)) := fun T =>
    mem_chart' C Tile.mem00 (nr_self (some false, some false))
  have hcov : ∀ u : Cov S, ∃ m, u ∈ chart R m := fun u => by
    obtain ⟨T, p, hp, rfl⟩ := Tile.exists_mem (R := R) u
    exact ⟨_, mem_chart' C hp (nr_ng hp)⟩
  obtain ⟨s, hs0, hs, hloc⟩ := (cocycle (R := R) C).exists_section
    (fun u => (hcov u).choose) (fun u => (hcov u).choose_spec) (hc T₀) u₀
  let val : Tile R → Gp → Plane → U := fun T k p => (gg C T.x k).symm (s (T.f (gp k)) (T.f p))
  have hval : ∀ (T : Tile R) {p : Plane} {k k' : Gp}, p ∈ unitSq → nr (3 / 8) p k →
      nr (3 / 8) p k' → val T k' p = val T k p := by
    intro T p k k' hp hk hk'
    simp only [val]
    rw [← hs _ _ _ (mem_chart' C hp hk) (mem_chart' C hp hk'),
      trans'_eq C hp (nr_mono hk r_le') (nr_mono hk' r_le'), trk, Equiv.symm_apply_apply]
  have hconst : ∀ (T : Tile R) {p : Plane} {k : Gp}, p ∈ unitSq → nr (3 / 8) p k →
      val T k p = s (T.f (0, 0)) (T.f (0, 0)) := by
    intro T p k hp hk
    rw [hval T hp (nr_ng hp) hk]
    refine isPreconnected_Icc.prod isPreconnected_Icc |>.induction₂'
      (fun p r => val T (ng r) r = val T (ng p) p) (fun p hp => ?_)
      (fun _ _ _ _ _ _ h h' => h'.trans h) Tile.mem00 hp |>.trans ?_
    · have h1 : ∀ᶠ r in 𝓝 p, s (T.f (gp (ng p))) (T.f r) = s (T.f (gp (ng p))) (T.f p) :=
        T.cont.continuousAt.eventually (hloc _ _ (mem_chart' C hp (nr_ng hp)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1,
        mem_nhdsWithin_of_mem_nhds ((isOpen_nr _ _).mem_nhds (nr_ng hp)),
        self_mem_nhdsWithin] with r hr hr1 hr2
      have : val T (ng r) r = val T (ng p) p := by
        rw [hval T hr2 hr1 (nr_ng hr2)]; simp only [val, hr]
      exact ⟨this, this.symm⟩
    · exact hval T Tile.mem00 (nr_self (some false, some false)) (nr_ng Tile.mem00)
  refine ⟨fun a => s a a, ?_, hs0⟩
  rintro ⟨d, x⟩ _ _ ⟨T, rfl, rfl, rfl⟩
  have := (Equiv.symm_apply_eq _).1 (hconst T (gp_mem _) (nr_self (some (endc d).1, some (endc d).2)))
  change s (T.f (cp (endc d))) (T.f (cp (endc d))) = C.mv (d, T.x) (s (T.f (0, 0)) (T.f (0, 0)))
  rw [show T.f (cp (endc d)) = T.f (gp (some (endc d).1, some (endc d).2)) from rfl, this]
  cases d <;> rfl

end
end Fried.Growth
