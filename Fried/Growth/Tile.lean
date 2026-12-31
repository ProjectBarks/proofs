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

public import Fried.Growth.Tree
public import Fried.Invariance.Flat

/-! Lifts of the cells of a gluing to the universal cover. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function
open Fried.Invariance (Cov Deck pr isCov pr_smul exists_smul above pr_above lift_unique
  exists_lift finite_smul_inter smul_inj LoopLift)

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

lemma Pc_false (R : HalfRealization G S) (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) :
    Pc R false x p = R.pt x p := Pc_eq R false x hp

lemma turnPt_clp (p : Plane) : turnPt (clp p) = clp (turnPt p) := by
  have : ∀ t, 1 - cl t = cl (1 - t) := fun t => by
    simp only [cl, max_def, min_def]; split_ifs <;> linarith
  simp [turnPt, clp, this]

lemma continuous_turnPt : Continuous turnPt := by unfold turnPt; fun_prop

/-- A lift of the oriented cell `x` to the universal cover. -/
structure Tile (R : HalfRealization G S) where
  x : Fr Q
  f : Plane → Cov S
  cont : Continuous f
  proj : ∀ p, pr (f p) = Pc R false x p

variable {R : HalfRealization G S}

namespace Tile

@[fun_prop] lemma continuous (T : Tile R) : Continuous T.f := T.cont

lemma proj' (T : Tile R) {p : Plane} (hp : p ∈ unitSq) : pr (T.f p) = R.pt T.x p := by
  rw [T.proj, Pc_false R _ hp]

lemma ext' {T T' : Tile R} (hx : T.x = T'.x) {p : Plane} (h : T.f p = T'.f p) : T = T' := by
  obtain ⟨x, f, c, pr1⟩ := T
  obtain ⟨x', f', c', pr2⟩ := T'
  simp only at hx h; subst hx
  obtain rfl : f = f' := lift_unique c c' (fun p => by rw [pr1, pr2]) p h
  rfl

lemma exists_mk (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) (u : Cov S) (h : pr u = R.pt x p) :
    ∃ T : Tile R, T.x = x ∧ T.f p = u := by
  obtain ⟨F, h1, h2⟩ := exists_lift ⟨Pc R false x, continuous_Pc R false x⟩ p u
    (by rw [h]; exact (Pc_false R x hp).symm)
  exact ⟨⟨x, F, F.continuous, h2⟩, rfl, h1⟩

/-- The tile over `x` through `u` at `p`. -/
def mk' (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) (u : Cov S) (h : pr u = R.pt x p) : Tile R :=
  (exists_mk x hp u h).choose
@[simp] lemma mk'_x (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) (u : Cov S) (h : pr u = R.pt x p) :
    (mk' (R := R) x hp u h).x = x := (exists_mk x hp u h).choose_spec.1
@[simp] lemma mk'_f (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) (u : Cov S) (h : pr u = R.pt x p) :
    (mk' (R := R) x hp u h).f p = u := (exists_mk x hp u h).choose_spec.2

lemma exists_mem (u : Cov S) : ∃ T : Tile R, ∃ p ∈ unitSq, T.f p = u := by
  obtain ⟨q, p, hp, e⟩ := R.surj (pr u)
  exact ⟨mk' (q, false) hp u e.symm, p, hp, mk'_f _ _ _ _⟩

lemma f_clp (T : Tile R) (p : Plane) : T.f (clp p) = T.f p :=
  congrFun (lift_unique (g₁ := fun p => T.f (clp p)) (by fun_prop) T.cont
    (fun p => by rw [T.proj, T.proj, Pc, Pc, clp_eq (clp_mem p)]) (0, 0)
    (by rw [clp_eq ⟨mem01, mem01⟩])) p

/-- The same tile after a half turn. -/
def turn (T : Tile R) : Tile R where
  x := halfTurn T.x
  f p := T.f (turnPt p)
  cont := T.cont.comp continuous_turnPt
  proj p := by rw [T.proj, Pc, Pc, ← turnPt_clp]; exact (P_turn' R false T.x _).symm

@[simp] lemma turn_x (T : Tile R) : T.turn.x = halfTurn T.x := rfl
@[simp] lemma turn_f (T : Tile R) (p : Plane) : T.turn.f p = T.f (turnPt p) := rfl
@[simp] lemma turn_turn (T : Tile R) : T.turn.turn = T :=
  ext' (halfTurn_halfTurn _) (p := 0) (by simp)

lemma mem00 : ((0, 0) : Plane) ∈ unitSq := ⟨mem01, mem01⟩
lemma mem10 : ((1, 0) : Plane) ∈ unitSq := ⟨mem11, mem01⟩
lemma mem01' : ((0, 1) : Plane) ∈ unitSq := ⟨mem01, mem11⟩
lemma mem11' : ((1, 1) : Plane) ∈ unitSq := ⟨mem11, mem11⟩

/-- The tile to the right. -/
def right (T : Tile R) : Tile R :=
  mk' (G.right T.x) mem00 (T.f (1, 0)) (by rw [T.proj' mem10, pt_right R _ mem01])
/-- The tile above. -/
def up (T : Tile R) : Tile R :=
  mk' (G.up T.x) mem00 (T.f (0, 1)) (by rw [T.proj' mem01', pt_up R _ mem01])

@[simp] lemma right_x (T : Tile R) : T.right.x = G.right T.x := mk'_x _ _ _ _
@[simp] lemma up_x (T : Tile R) : T.up.x = G.up T.x := mk'_x _ _ _ _

lemma f_right (T : Tile R) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : T.f (1, y) = T.right.f (0, y) := by
  have := lift_unique (g₁ := fun y : ℝ => T.f (1, cl y)) (g₂ := fun y => T.right.f (0, cl y))
    (by fun_prop) (by fun_prop) (fun y => by
      rw [T.proj' ⟨mem11, cl_mem y⟩, proj' _ ⟨mem01, cl_mem y⟩, right_x, pt_right R _ (cl_mem y)])
    0 (by rw [cl_eq mem01]; exact (mk'_f _ _ _ _).symm)
  simpa [cl_eq hy] using congrFun this y

lemma f_up (T : Tile R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : T.f (s, 1) = T.up.f (s, 0) := by
  have := lift_unique (g₁ := fun s : ℝ => T.f (cl s, 1)) (g₂ := fun s => T.up.f (cl s, 0))
    (by fun_prop) (by fun_prop) (fun s => by
      rw [T.proj' ⟨cl_mem s, mem11⟩, proj' _ ⟨cl_mem s, mem01⟩, up_x, pt_up R _ (cl_mem s)])
    0 (by rw [cl_eq mem01]; exact (mk'_f _ _ _ _).symm)
  simpa [cl_eq hs] using congrFun this s

lemma turnPt_10 : turnPt (1, 0) = (0, 1) := by simp [turnPt]
lemma turnPt_01 : turnPt (0, 1) = (1, 0) := by simp [turnPt]
lemma turnPt_00 : turnPt (0, 0) = (1, 1) := by simp [turnPt]
lemma turnPt_11 : turnPt (1, 1) = (0, 0) := by simp [turnPt]

lemma right_turn (T : Tile R) : T.right.turn.right = T.turn := by
  refine ext' (by simp [G.right_turn]) (p := (0, 0)) ?_
  rw [← f_right _ mem01, turn_f, turn_f, turnPt_10, turnPt_00, ← f_right _ mem11]

lemma up_turn (T : Tile R) : T.up.turn.up = T.turn := by
  refine ext' (by simp [G.up_turn]) (p := (0, 0)) ?_
  rw [← f_up _ mem01, turn_f, turn_f, turnPt_01, turnPt_00, ← f_up _ mem11]

/-- The tile to the left. -/
def left (T : Tile R) : Tile R := T.turn.right.turn
/-- The tile below. -/
def down (T : Tile R) : Tile R := T.turn.up.turn

@[simp] lemma left_right (T : Tile R) : T.left.right = T := by rw [left, right_turn, turn_turn]
@[simp] lemma down_up (T : Tile R) : T.down.up = T := by rw [down, up_turn, turn_turn]

/-- Translate by a deck transformation. -/
def smul (γ : Deck S) (T : Tile R) : Tile R := ⟨T.x, fun p => γ • T.f p, by fun_prop, T.proj⟩
@[simp] lemma smul_x (γ : Deck S) (T : Tile R) : (T.smul γ).x = T.x := rfl
@[simp] lemma smul_f (γ : Deck S) (T : Tile R) (p : Plane) : (T.smul γ).f p = γ • T.f p := rfl

lemma right_smul (γ : Deck S) (T : Tile R) : (T.smul γ).right = T.right.smul γ :=
  ext' (by simp) (p := (0, 0)) (by rw [← f_right _ mem01, smul_f, smul_f, f_right _ mem01])
lemma up_smul (γ : Deck S) (T : Tile R) : (T.smul γ).up = T.up.smul γ :=
  ext' (by simp) (p := (0, 0)) (by rw [← f_up _ mem01, smul_f, smul_f, f_up _ mem01])

/-- The unturned tile. -/
def base (T : Tile R) : Tile R := if T.x.2 then T.turn else T

lemma base_x (T : Tile R) : T.base.x = (T.x.1, false) := by
  obtain ⟨⟨q, b⟩, f, c, h⟩ := T; cases b <;> rfl

lemma base_f (T : Tile R) (p : Plane) : T.base.f (HalfGluing.unturn T.x p).2 = T.f p := by
  unfold base; split_ifs with h <;> simp [HalfGluing.unturn, h]

end Tile

/-! ### Descent -/

/-- Invariance under the identifications of tiles. -/
structure LInv (R : HalfRealization G S) {Y : Type} (g : Tile R → Plane → Y) : Prop where
  turn : ∀ T : Tile R, ∀ p ∈ unitSq, g T.turn (turnPt p) = g T p
  right : ∀ T : Tile R, ∀ y ∈ Icc (0 : ℝ) 1, g T (1, y) = g T.right (0, y)
  up : ∀ T : Tile R, ∀ s ∈ Icc (0 : ℝ) 1, g T (s, 1) = g T.up (s, 0)

namespace LInv
variable {Y : Type} {g : Tile R → Plane → Y} (hg : LInv R g)
include hg

lemma base (T : Tile R) {p : Plane} (hp : p ∈ unitSq) :
    g T.base (HalfGluing.unturn T.x p).2 = g T p := by
  unfold Tile.base; split_ifs with h
  · simpa [HalfGluing.unturn, h] using hg.turn T p hp
  · simp [HalfGluing.unturn, h]

theorem eq {T T' : Tile R} {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq)
    (h : T.f p = T'.f p') : g T p = g T' p' := by
  let Ψ : Q × Plane → Prop := fun a => a.2 ∈ unitSq ∧
    ∃ T₁ : Tile R, T₁.x = (a.1, false) ∧ T₁.f a.2 = T.f p ∧ g T₁ a.2 = g T p
  have up' : ∀ (x : Fr Q) (r : Plane), r ∈ unitSq → (Ψ (HalfGluing.unturn x r) ↔
      ∃ T₁ : Tile R, T₁.x = x ∧ T₁.f r = T.f p ∧ g T₁ r = g T p) := by
    intro x r hr
    constructor
    · rintro ⟨-, T₁, hx, h1, h2⟩
      obtain ⟨q, _ | _⟩ := x
      · exact ⟨T₁, hx, h1, h2⟩
      · refine ⟨T₁.turn, by rw [Tile.turn_x, hx]; rfl, by simpa [HalfGluing.unturn] using h1, ?_⟩
        have := hg.turn T₁ _ (turnPt_mem hr)
        rw [turnPt_turnPt] at this
        exact this.trans h2
    · rintro ⟨T₁, rfl, h1, h2⟩
      exact ⟨unturn_mem _ hr, T₁.base, T₁.base_x, by rw [T₁.base_f, h1], by rw [hg.base _ hr, h2]⟩
  have key : ∀ a b, Relation.EqvGen G.Glue a b → (Ψ a ↔ Ψ b) := by
    intro a b hab
    induction hab with
    | rel _ _ hab =>
      cases hab with
      | right x y hy =>
        rw [up' x _ ⟨mem11, hy⟩, up' _ _ ⟨mem01, hy⟩]
        constructor
        · rintro ⟨T₁, rfl, h1, h2⟩
          exact ⟨T₁.right, T₁.right_x, by rw [← T₁.f_right hy, h1], by rw [← hg.right _ y hy, h2]⟩
        · rintro ⟨T₁, hx, h1, h2⟩
          rw [← T₁.left_right] at hx h1 h2
          rw [Tile.right_x] at hx
          exact ⟨T₁.left, G.right.injective hx, by rw [T₁.left.f_right hy, h1],
            by rw [hg.right _ y hy, h2]⟩
      | up x s hs =>
        rw [up' x _ ⟨hs, mem11⟩, up' _ _ ⟨hs, mem01⟩]
        constructor
        · rintro ⟨T₁, rfl, h1, h2⟩
          exact ⟨T₁.up, T₁.up_x, by rw [← T₁.f_up hs, h1], by rw [← hg.up _ s hs, h2]⟩
        · rintro ⟨T₁, hx, h1, h2⟩
          rw [← T₁.down_up] at hx h1 h2
          rw [Tile.up_x] at hx
          exact ⟨T₁.down, G.up.injective hx, by rw [T₁.down.f_up hs, h1],
            by rw [hg.up _ s hs, h2]⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have e : R.pt T.x p = R.pt T'.x p' := by rw [← T.proj' hp, ← T'.proj' hp', h]
  have := (key _ _ ((R.eq_iff _ _ _ (unturn_mem T.x hp) _ (unturn_mem T'.x hp')).1 e)).1
    ((up' _ _ hp).2 ⟨T, rfl, rfl, rfl⟩)
  obtain ⟨T₁, hx, h1, h2⟩ := (up' _ _ hp').1 this
  obtain rfl := Tile.ext' hx (h1.trans h)
  exact h2.symm

end LInv

/-! ### Neighborhoods -/

lemma isCompact_sq : IsCompact unitSq := isCompact_Icc.prod isCompact_Icc

variable (R) in
/-- A chosen tile over each cell. -/
def tile0 (q : Q) : Tile R := Tile.mk' (q, false) Tile.mem00 (above _) (pr_above _)

lemma Tile.exists_smul_tile0 (T : Tile R) (hT : T.x.2 = false) :
    ∃ γ : Deck S, (tile0 R T.x.1).smul γ = T := by
  have hx : (tile0 R T.x.1).x = T.x := by rw [tile0, Tile.mk'_x, ← hT]
  obtain ⟨γ, hγ⟩ := exists_smul (u := (tile0 R T.x.1).f 0) (v := T.f 0) (by rw [Tile.proj, Tile.proj, hx])
  exact ⟨γ, Tile.ext' hx hγ⟩

lemma exists_base_mem (u : Cov S) : ∃ T : Tile R, T.x.2 = false ∧ ∃ p ∈ unitSq, T.f p = u := by
  obtain ⟨q, p, hp, e⟩ := R.surj (pr u)
  obtain ⟨T, hx, e'⟩ := Tile.exists_mk (R := R) (q, false) hp u e.symm
  exact ⟨T, by rw [hx], p, hp, e'⟩

/-- A property of points of tiles that holds near every preimage of `u` holds at every
preimage of every point near `u`. -/
lemma eventually_tiles (u : Cov S) (P : Tile R → Plane → Prop)
    (h : ∀ T : Tile R, T.x.2 = false → ∀ p ∈ unitSq, T.f p = u → ∀ᶠ r in 𝓝[unitSq] p, P T r) :
    ∀ᶠ v in 𝓝 u, ∀ T : Tile R, T.x.2 = false → ∀ r ∈ unitSq, T.f r = v → P T r := by
  have := G.finite
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds u
  let F : Q → Set (Deck S) := fun q => {γ | ∃ w ∈ (tile0 R q).f '' unitSq, γ • w ∈ K}
  have hfin : ∀ q, (F q).Finite := fun q =>
    finite_smul_inter (isCompact_sq.image (tile0 R q).cont) hK
  have : ∀ᶠ v in 𝓝 u, ∀ q, ∀ γ ∈ F q, ∀ r ∈ unitSq, ((tile0 R q).smul γ).f r = v →
      P ((tile0 R q).smul γ) r := by
    refine eventually_all.2 fun q => (eventually_all_finite (hfin q)).2 fun γ _ => ?_
    set T := (tile0 R q).smul γ
    have hT : T.x.2 = false := by simp [T, tile0]
    let C : Set Plane := {r ∈ unitSq | ¬ ∀ᶠ r' in 𝓝[unitSq] r, P T r'}
    have hC : IsCompact C := by
      refine isCompact_sq.of_isClosed_subset ?_ fun r hr => hr.1
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro r hr
      by_cases hrs : r ∈ unitSq
      · have : ∀ᶠ r' in 𝓝[unitSq] r, P T r' := by
          by_contra hc; exact hr ⟨hrs, hc⟩
        have h2 := eventually_eventually_nhdsWithin.2 this
        rw [eventually_nhdsWithin_iff] at h2
        exact h2.mono fun r' h' hc => hc.2 (h' hc.1)
      · exact Filter.mem_of_superset (isCompact_sq.isClosed.isOpen_compl.mem_nhds hrs)
          fun r' h' hc => h' hc.1
    have hcl : IsClosed (T.f '' C) := (hC.image T.cont).isClosed
    have hn : u ∉ T.f '' C := by
      rintro ⟨r, ⟨hr, hc⟩, e⟩
      exact hc (h T hT r hr e)
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with v hv r hr e
    by_contra hc
    exact hv ⟨r, ⟨hr, fun hc' => hc (hc'.self_of_nhdsWithin hr)⟩, e⟩
  filter_upwards [this, hKn] with v hv hvK T hT r hr e
  obtain ⟨γ, e'⟩ := T.exists_smul_tile0 hT
  generalize T.x.1 = q at e'
  subst e'
  exact hv _ γ ⟨_, ⟨r, hr, rfl⟩, by rw [← e] at hvK; exact hvK⟩ r hr e

/-- Near `u`, points share a tile with `u` at nearby coordinates. -/
lemma eventually_near (u : Cov S) (P : Tile R → Plane → Plane → Prop)
    (h : ∀ T : Tile R, ∀ p ∈ unitSq, T.f p = u → ∀ᶠ r in 𝓝[unitSq] p, P T p r) :
    ∀ᶠ v in 𝓝 u, ∃ T : Tile R, ∃ p ∈ unitSq, ∃ r ∈ unitSq, T.f p = u ∧ T.f r = v ∧ P T p r := by
  filter_upwards [eventually_tiles u (fun T r => ∃ p ∈ unitSq, T.f p = u ∧ P T p r)
    fun T _ p hp e => (h T p hp e).mono fun r hr => ⟨p, hp, e, hr⟩] with v hv
  obtain ⟨T, hT, r, hr, e⟩ := exists_base_mem (R := R) v
  obtain ⟨p, hp, h1, h2⟩ := hv T hT r hr e
  exact ⟨T, p, hp, r, hr, h1, e, h2⟩

/-- A set whose trace on every tile is relatively open is open. -/
lemma isOpen_of_tiles {W : Set (Cov S)} (h : ∀ T : Tile R, ∀ p ∈ unitSq,
    T.f p ∈ W → ∀ᶠ r in 𝓝[unitSq] p, T.f r ∈ W) : IsOpen W := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  filter_upwards [eventually_near (R := R) u (fun T _ r => T.f r ∈ W)
    fun T p hp e => h T p hp (e ▸ hu)] with v ⟨T, _, _, r, _, _, e, hv⟩
  exact e ▸ hv

end
end Fried.Growth
