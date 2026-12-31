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

public import Fried.Invariance.Faces

/-! Assembling a realization of a gluing out of discs filling its faces. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar norm_polar polar_zero polar_add polar_inj exists_polar sqA sqB sq_spec
  sq_inj sq_cases loc unloc nearI fin4 loc_unloc)
open Fried.Thurston (cplx LocEmb LocDeg)
open Fried.Growth (Fr mem01 mem11 cl cl_mem cl_eq clp clp_mem clp_eq Inv zpow_nat_apply)
open HalfGluing (unturn)

noncomputable section

/-! ### Corner coordinates in a frame -/

/-- Frame coordinates of the corner point `q` of the quarter cell of a dart along axis `k`. -/
def place (k : Bool) (q : Plane) : Plane :=
  if k then (q.2 / 2, 1 - q.1 / 2) else (1 - q.1 / 2, 1 - q.2 / 2)

/-- The point of the unturned cell. -/
def cpos {Q : Type} (d : Dart Q) (q : Plane) : Q × Plane := unturn d.1 (place d.2 q)

lemma cpos_eq {Q : Type} (d : Dart Q) (q : Plane) :
    cpos d q = (d.1.1, loc (corner d) q.1 q.2) := by
  obtain ⟨⟨c, _ | _⟩, _ | _⟩ := d <;> simp [cpos, place, unturn, turnPt, corner, loc] <;>
    constructor <;> ring

lemma cpos_ccw {Q : Type} (d : Dart Q) (b : ℝ) : cpos d (1, b) = cpos (ccw d) (b, 1) := by
  obtain ⟨x, _ | _⟩ := d
  · simp [cpos, place]; norm_num
  · simp only [cpos, place, ccw_true, Bool.false_eq_true, if_false, if_true]
    rw [← Growth.unturn_turn x]; simp [turnPt]; norm_num

lemma cpos_center {Q : Type} {d e : Dart Q} (h : d.1.1 = e.1.1) :
    cpos d (1, 1) = cpos e (1, 1) := by
  rw [cpos_eq, cpos_eq, h]
  have : ∀ i, loc i 1 1 = (1 / 2, 1 / 2) := fun i => by
    rcases fin4 i with rfl | rfl | rfl | rfl <;> norm_num
  exact congrArg _ ((this _).trans (this _).symm)

lemma place_mem (k : Bool) {q : Plane} (h : q ∈ unitSq) : place k q ∈ unitSq := by
  cases k
  exacts [⟨Surface.half_mem' h.1, Surface.half_mem' h.2⟩, ⟨Surface.half_mem h.2, Surface.half_mem' h.1⟩]

/-- Corner coordinates of a polar point. -/
def sqp (ρ θ : ℝ) : Plane := (sqA ρ θ, sqB ρ θ)

lemma sqp_mem {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) : sqp ρ θ ∈ unitSq :=
  have h := sq_spec hρ hθ
  ⟨⟨h.1, h.2.2.1.trans hρ.2⟩, h.2.1, h.2.2.2.1.trans hρ.2⟩

lemma sqp_zero (ρ : ℝ) : sqp ρ 0 = (ρ, 0) := by simp [sqp, sqA, sqB]
lemma sqp_one (ρ : ℝ) : sqp ρ 1 = (0, ρ) := by simp [sqp, sqA, sqB]
lemma sqp_center (θ : ℝ) : sqp 0 θ = (0, 0) := by simp [sqp, sqA, sqB]
lemma sqp_lo {θ : ℝ} (h : θ ≤ 1 / 2) : sqp 1 θ = (1, 2 * θ) := by
  rw [sqp, sqA, sqB, min_eq_left (by linarith), min_eq_right (by linarith)]; simp
lemma sqp_hi {θ : ℝ} (h : 1 / 2 ≤ θ) : sqp 1 θ = (2 - 2 * θ, 1) := by
  rw [sqp, sqA, sqB, min_eq_right (by linarith), min_eq_left (by linarith)]; simp

lemma sqp_ang {q : Plane} (h : q ∈ unitSq) : sqp (max q.1 q.2) (ang q.1 q.2) = q :=
  Prod.ext (sq_ang h.1.1 h.2.1).2.1 (sq_ang h.1.1 h.2.1).2.2

lemma rad_mem {q : Plane} (h : q ∈ unitSq) : max q.1 q.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨h.1.1.trans (le_max_left _ _), max_le h.1.2 h.2.2⟩

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

/-! ### Gluing of corner points -/

variable (G) in
/-- Two corner points are glued. -/
def Gl (d : Dart Q) (q : Plane) (e : Dart Q) (r : Plane) : Prop :=
  Relation.EqvGen G.Glue (cpos d q) (cpos e r)

lemma Gl.refl (d : Dart Q) (q : Plane) : Gl G d q d q := Relation.EqvGen.refl _
lemma Gl.symm {d e : Dart Q} {q r : Plane} (h : Gl G d q e r) : Gl G e r d q := Relation.EqvGen.symm _ _ h
lemma Gl.trans {d e f : Dart Q} {q r s : Plane} (h : Gl G d q e r) (h' : Gl G e r f s) :
    Gl G d q f s := Relation.EqvGen.trans _ _ _ h h'
lemma Gl.of_eq {d e : Dart Q} {q r : Plane} (h : cpos d q = cpos e r) : Gl G d q e r := by
  unfold Gl; rw [h]; exact .refl _

lemma gl_step (d : Dart Q) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    Gl G d (0, ρ) ((gridOf G).step d) (ρ, 0) := by
  obtain ⟨x, _ | _⟩ := d
  · have := Relation.EqvGen.rel _ _ (HalfGluing.Glue.right (G := G) x _ (Surface.half_mem' hρ))
    simpa [Gl, cpos, place, gridOf, Growth.fwd] using this
  · have := Relation.EqvGen.rel _ _ (HalfGluing.Glue.up (G := G) x _ (Surface.half_mem hρ))
    simp only [Gl, cpos, place, Grid.step_true, gridOf, Growth.fwd, Bool.false_eq_true,
      if_false, if_true, zero_div, sub_zero]
    rw [show ((1 : ℝ) - ρ / 2, (1 : ℝ)) = turnPt (ρ / 2, 0) by simp [turnPt], Growth.unturn_turn]
    exact this

lemma gl_center {d e : Dart Q} (h : (gridOf G).rep d = (gridOf G).rep e) :
    Gl G d (0, 0) e (0, 0) :=
  (gridOf G).face_ind (p := fun e => Gl G d (0, 0) e (0, 0))
    (fun e he => he.trans (gl_step e mem01)) h (.refl _ _)

lemma gl_opp (d : Dart Q) : Gl G d (0, 1) ((gridOf G).opp d) (0, 1) := by
  rw [← Grid.ccw_step]
  exact (gl_step d mem11).trans (.of_eq (cpos_ccw _ _))

lemma cpos_half (d : Dart Q) (θ : ℝ) :
    cpos d (sqp 1 θ) = cpos (Drawing.half d θ).1 (sqp 1 (1 / 2 + (Drawing.half d θ).2)) := by
  unfold Drawing.half
  split_ifs with h
  · simp only
    rw [sqp_hi (θ := 1 / 2 + (1 / 2 - θ)) (by linarith), sqp_lo h, cpos_ccw]; congr 2; ring
  · simp only [add_sub_cancel]

/-! ### Normal forms -/

open Classical in
variable (G) in
/-- A normal form of a point on a half edge. -/
def nrmE (e : Dart Q) (t : ℝ) : Dart Q × ℝ × ℝ :=
  if t = 0 then (((e.1.1, false), false), 1, 1 / 2)
  else if t = 1 / 2 then ((gridOf G).canon e, 1, 1) else (e, 1, 1 / 2 + t)

open Classical in
variable (G) in
/-- A normal form of a polar point of a sector. -/
def nrm (d : Dart Q) (ρ θ : ℝ) : Dart Q × ℝ × ℝ :=
  if ρ = 1 then nrmE G (Drawing.half d θ).1 (Drawing.half d θ).2
  else if ρ = 0 then ((gridOf G).rep d, 0, 0)
  else if θ = 1 then ((gridOf G).step d, ρ, 0) else (d, ρ, θ)

lemma gl_nrmE (e : Dart Q) (t : ℝ) :
    Gl G e (sqp 1 (1 / 2 + t)) (nrmE G e t).1 (sqp (nrmE G e t).2.1 (nrmE G e t).2.2) := by
  unfold nrmE
  split_ifs with h0 h1
  · subst h0; rw [add_zero, sqp_lo le_rfl]; norm_num
    exact .of_eq (cpos_center rfl)
  · subst h1; norm_num [sqp_one]
    rcases (gridOf G).canon_cases e with h | h <;> rw [h]
    exacts [.refl _ _, gl_opp e]
  · exact .refl _ _

lemma gl_nrm (d : Dart Q) {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    Gl G d (sqp ρ θ) (nrm G d ρ θ).1 (sqp (nrm G d ρ θ).2.1 (nrm G d ρ θ).2.2) := by
  unfold nrm
  split_ifs with h1 h0 h2
  · subst h1; exact (Gl.of_eq (cpos_half d θ)).trans (gl_nrmE _ _)
  · subst h0; rw [sqp_center, sqp_center]; exact gl_center (Grid.rep_rep _ _).symm
  · subst h2; rw [sqp_one, sqp_zero]; exact gl_step d hρ
  · exact .refl _ _

lemma nrmE_eq {D : Drawing (gridOf G) S} {d e : Dart Q} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (h : D.edge d s = D.edge e t) : nrmE G d s = nrmE G e t := by
  obtain ⟨rfl, h0, h1⟩ := D.half_inj hs ht h
  by_cases z : s = 0
  · simp [nrmE, z, h0 z]
  rcases h1 z with rfl | ⟨rfl, rfl⟩
  · rfl
  · norm_num [nrmE]

/-- The normalized interior polar point. -/
lemma nrm_inner (d : Dart Q) {ρ θ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (nrm G d ρ θ).2.1 = ρ ∧ (nrm G d ρ θ).2.2 ∈ Ico (0 : ℝ) 1 ∧
      (gridOf G).rep (nrm G d ρ θ).1 = (gridOf G).rep d ∧
      polar ((gridOf G).nsec d) (ρ, (gridOf G).idx (nrm G d ρ θ).1 + (nrm G d ρ θ).2.2) =
        polar ((gridOf G).nsec d) (ρ, (gridOf G).idx d + θ) := by
  unfold nrm
  rw [if_neg hρ.2.ne, if_neg hρ.1.ne']
  split_ifs with h
  · subst h
    obtain ⟨m, hm⟩ := (gridOf G).idx_step d
    refine ⟨rfl, ⟨le_rfl, one_pos⟩, Grid.rep_step _ _, ?_⟩
    simp only [hm, add_zero]
    exact polar_add _ ((gridOf G).nsec_pos d) _ _ m
  · exact ⟨rfl, ⟨hθ.1, hθ.2.lt_of_ne h⟩, rfl, rfl⟩

lemma idx_add_mem {G : HalfGluing A B Q} (d : Dart Q) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    ((gridOf G).idx d : ℝ) + θ ∈ Ico (0 : ℝ) ((gridOf G).nsec d) := by
  have : ((gridOf G).idx d : ℝ) + 1 ≤ (gridOf G).nsec d := by
    exact_mod_cast (gridOf G).idx_lt d
  exact ⟨add_nonneg (Nat.cast_nonneg _) hθ.1, by linarith [hθ.2]⟩

lemma idx_add_inj {d e : Dart Q} (h : (gridOf G).rep d = (gridOf G).rep e) {θ θ' : ℝ}
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hθ' : θ' ∈ Ico (0 : ℝ) 1)
    (he : ((gridOf G).idx d : ℝ) + θ = (gridOf G).idx e + θ') : d = e ∧ θ = θ' := by
  have fl : ∀ (n : ℕ) {θ : ℝ}, θ ∈ Ico (0 : ℝ) 1 → ⌊(n : ℝ) + θ⌋₊ = n := fun n θ hθ => by
    rw [Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hθ.1)]
    constructor <;> linarith [hθ.1, hθ.2]
  have hi := congrArg Nat.floor he
  rw [fl _ hθ, fl _ hθ'] at hi
  obtain rfl := (gridOf G).eq_of_idx h hi
  exact ⟨rfl, add_left_cancel he⟩

namespace Fill
variable {D : Drawing (gridOf G) S} (F : Fill D)

/-- The polar point `(ρ, θ)` of the sector of `d`. -/
def sec (d : Dart Q) (ρ θ : ℝ) : S :=
  F.disc ((gridOf G).rep d) (polar ((gridOf G).nsec d) (ρ, (gridOf G).idx d + θ))

lemma sec_one (d : Dart Q) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : F.sec d 1 θ = D.walk d θ :=
  F.bdry d θ hθ

lemma sec_inner {d e : Dart Q} {ρ θ ρ' θ' : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hρ' : ρ' ∈ Icc (0 : ℝ) 1) (h : F.sec d ρ θ = F.sec e ρ' θ') :
    (gridOf G).rep d = (gridOf G).rep e ∧ ρ = ρ' ∧
      polar ((gridOf G).nsec d) (ρ, (gridOf G).idx d + θ) =
        polar ((gridOf G).nsec d) (ρ, (gridOf G).idx e + θ') := by
  obtain ⟨h1, h2⟩ := F.inj d e _ _ ((norm_polar _ hρ.1).trans_lt hρ.2) ((norm_polar _ hρ'.1).trans_le hρ'.2) h
  have hn : (gridOf G).nsec e = (gridOf G).nsec d := by
    rw [← (gridOf G).nsec_rep e, ← h1, Grid.nsec_rep]
  rw [hn] at h2
  obtain ⟨rfl, -⟩ := polar_eq ((gridOf G).nsec_pos d) hρ.1 hρ'.1 h2
  exact ⟨h1, rfl, h2⟩

lemma nrm_eq {d e : Dart Q} {ρ θ ρ' θ' : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hρ' : ρ' ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) (h : F.sec d ρ θ = F.sec e ρ' θ') :
    nrm G d ρ θ = nrm G e ρ' θ' := by
  rcases hρ.2.eq_or_lt with rfl | hlt
  · rcases hρ'.2.eq_or_lt with rfl | hlt'
    · rw [F.sec_one d hθ, F.sec_one e hθ'] at h
      simp only [nrm, if_true]
      exact nrmE_eq (Drawing.half_mem hθ) (Drawing.half_mem hθ') h
    · exact absurd (F.sec_inner ⟨hρ'.1, hlt'⟩ hρ h.symm).2.1 hlt'.ne
  obtain ⟨h1, rfl, h2⟩ := F.sec_inner ⟨hρ.1, hlt⟩ hρ' h
  rcases hρ.1.eq_or_lt with rfl | hpos
  · simp [nrm, h1]
  obtain ⟨a1, a2, a3, a4⟩ := nrm_inner d ⟨hpos, hlt⟩ hθ
  obtain ⟨b1, b2, b3, b4⟩ := nrm_inner e ⟨hpos, hlt⟩ hθ'
  have hn : (gridOf G).nsec e = (gridOf G).nsec d := by
    rw [← (gridOf G).nsec_rep e, ← h1, Grid.nsec_rep]
  have m1 := idx_add_mem (G := G) (nrm G d ρ θ).1 a2
  have m2 := idx_add_mem (G := G) (nrm G e ρ θ').1 b2
  rw [← (gridOf G).nsec_rep, a3, Grid.nsec_rep] at m1
  rw [← (gridOf G).nsec_rep, b3, Grid.nsec_rep, hn] at m2
  rw [hn] at b4
  obtain ⟨c1, c2⟩ := idx_add_inj (a3.trans (h1.trans b3.symm)) a2 b2
    (polar_inj ((gridOf G).nsec_pos d) hpos m1 m2 (a4.trans (h2.trans b4.symm)))
  exact Prod.ext c1 (Prod.ext (a1.trans b1.symm) c2)

lemma sec_step (d : Dart Q) (ρ : ℝ) : F.sec d ρ 1 = F.sec ((gridOf G).step d) ρ 0 := by
  obtain ⟨m, hm⟩ := (gridOf G).idx_step d
  rw [sec, sec, Grid.rep_step, Grid.nsec_step, hm, add_zero, polar_add _ ((gridOf G).nsec_pos d)]

/-- The corner point `q` of the quarter cell of `d`. -/
def quad (d : Dart Q) (q : Plane) : S := F.sec d (max q.1 q.2) (ang q.1 q.2)

lemma quad_sqp (d : Dart Q) {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    F.quad d (sqp ρ θ) = F.sec d ρ θ := congrArg (F.disc _) (secPt_sq _ _ hρ hθ)

lemma quad_step (d : Dart Q) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    F.quad d (0, ρ) = F.quad ((gridOf G).step d) (ρ, 0) := by
  rw [← sqp_one, ← sqp_zero, F.quad_sqp _ hρ mem11, F.quad_sqp _ hρ mem01, sec_step]

lemma quad_ccw (d : Dart Q) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    F.quad d (1, b) = F.quad (ccw d) (b, 1) := by
  have t1 : b / 2 ∈ Icc (0 : ℝ) 1 := Surface.half_mem hb
  have t2 : 1 - b / 2 ∈ Icc (0 : ℝ) 1 := Surface.half_mem' hb
  have e1 : sqp 1 (b / 2) = (1, b) := by rw [sqp_lo (by linarith [hb.2])]; congr 1; ring
  have e2 : sqp 1 (1 - b / 2) = (b, 1) := by rw [sqp_hi (by linarith [hb.2])]; congr 1; ring
  rw [← e1, ← e2, F.quad_sqp _ mem11 t1, F.quad_sqp _ mem11 t2, F.sec_one _ t1, F.sec_one _ t2,
    D.walk_lo _ (by linarith [hb.2]), D.walk_hi _ (by linarith [hb.2])]
  congr 1; ring

lemma quad_center {d e : Dart Q} (h : d.1.1 = e.1.1) : F.quad d (1, 1) = F.quad e (1, 1) := by
  have e1 : sqp 1 (1 / 2) = (1, 1) := by rw [sqp_lo le_rfl]; norm_num
  rw [← e1, F.quad_sqp _ mem11 Growth.half_mem, F.quad_sqp _ mem11 Growth.half_mem,
    F.sec_one _ Growth.half_mem, F.sec_one _ Growth.half_mem, D.walk_hi _ le_rfl,
    D.walk_hi _ le_rfl, sub_self]
  exact D.vert _ _ h

lemma continuousOn_quad (d : Dart Q) : ContinuousOn (F.quad d) unitSq :=
  (F.cont d).comp (continuousOn_secPt _ _) fun q hq => by
    exact mem_closedBall_zero_iff.2 ((norm_secPt _ _ hq.1.1).trans_le (rad_mem hq).2)

end Fill

end
end Fried.Invariance
