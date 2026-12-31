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

public import Fried.Invariance.Assemble

/-! A realization of a gluing from discs filling the faces of a drawing of its core curves. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar norm_polar exists_polar loc unloc nearI fin4 loc_unloc loc_mem)
open Fried.Thurston (cplx LocEmb LocDeg)
open Fried.Growth (Fr mem01 mem11 clp clp_mem clp_eq Inv zpow_nat_apply zpow_succ_apply dev
  core ax base per' fwd)
open Fried.NormalForm (Param)
open HalfGluing (unturn)

noncomputable section

lemma unloc_loc (i : Fin 4) (a b : ℝ) : unloc i (loc i a b) = (a, b) := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp [unloc] <;> constructor <;> ring

lemma unloc_near_mem {p : Plane} (hp : p ∈ unitSq) : unloc (nearI p) p ∈ unitSq := by
  obtain ⟨⟨_, _⟩, _, _⟩ := hp
  unfold nearI; split_ifs <;> simp only [unloc] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma ccw_dartAt {Q : Type} (q : Q) (i : Fin 4) : ccw (dartAt q i) = dartAt q (i + 1) := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rfl

/-- Two quarter cells meeting in a point. -/
lemma loc_eq {i j : Fin 4} {a b a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) (h : loc i a b = loc j a' b') :
    (i = j ∧ a = a' ∧ b = b') ∨ (a = 1 ∧ b = 1 ∧ a' = 1 ∧ b' = 1) ∨
      (j = i + 1 ∧ a = 1 ∧ b' = 1 ∧ a' = b) ∨ (i = j + 1 ∧ a' = 1 ∧ b = 1 ∧ a = b') := by
  by_cases hij : i = j
  · subst hij
    have := congrArg (unloc i) h
    rw [unloc_loc, unloc_loc] at this
    exact .inl ⟨rfl, Prod.mk.inj this⟩
  right
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; obtain ⟨_, _⟩ := ha'; obtain ⟨_, _⟩ := hb'
  rcases fin4 i with rfl | rfl | rfl | rfl <;> rcases fin4 j with rfl | rfl | rfl | rfl <;>
    try exact absurd rfl hij
  all_goals simp only [Surface.loc0, Surface.loc1, Surface.loc2, Surface.loc3, Prod.mk.injEq] at h
  · exact .inr (.inl ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact .inr (.inr ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inr (.inr ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inr (.inl ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact .inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact .inr (.inr ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inr (.inl ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inr (.inl ⟨rfl, by linarith, by linarith, by linarith⟩)
  · exact .inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact .inr (.inr ⟨rfl, by linarith, by linarith, by linarith⟩)

lemma isPreconnected_openDisc : IsPreconnected openDisc := by
  have : openDisc = ofC '' ball (0 : ℂ) 1 := by
    ext w
    exact ⟨fun h => ⟨cplx w, mem_ball_zero_iff.2 h, rfl⟩,
      by rintro ⟨z, hz, rfl⟩; exact mem_ball_zero_iff.1 hz⟩
  rw [this]
  exact isPreconnected_ball.image _ Thurston.continuous_ofC.continuousOn

lemma lowTri_sub : lowTri ⊆ unitSq := fun r hr =>
  ⟨⟨(hr.1.trans hr.2.1).le, hr.2.2.le⟩, hr.1.le, (hr.2.1.trans hr.2.2).le⟩

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

namespace Fill
variable {D : Drawing (gridOf G) S} (F : Fill D)

lemma quad_loc {q : Q} {i j : Fin 4} {r r' : Plane} (hr : r ∈ unitSq) (hr' : r' ∈ unitSq)
    (h : loc i r.1 r.2 = loc j r'.1 r'.2) : F.quad (dartAt q i) r = F.quad (dartAt q j) r' := by
  obtain ⟨a, b⟩ := r; obtain ⟨a', b'⟩ := r'
  rcases loc_eq hr.1 hr.2 hr'.1 hr'.2 h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rfl
  · exact F.quad_center (by simp)
  · rw [← ccw_dartAt]; exact F.quad_ccw _ hr.2
  · rw [← ccw_dartAt]; exact (F.quad_ccw _ hr'.2).symm

/-- The map on cell `q`. -/
def cell (q : Q) (p : Plane) : S := F.quad (dartAt q (nearI p)) (unloc (nearI p) p)

lemma cell_loc (q : Q) (i : Fin 4) {r : Plane} (hr : r ∈ unitSq) :
    F.cell q (loc i r.1 r.2) = F.quad (dartAt q i) r :=
  F.quad_loc (unloc_near_mem (loc_mem i hr.1 hr.2)) hr (loc_unloc _ _)

/-- The value at a corner point. -/
def at' (z : Q × Plane) : S := F.cell z.1 z.2

lemma at_cpos (d : Dart Q) {r : Plane} (hr : r ∈ unitSq) : F.at' (cpos d r) = F.quad d r := by
  rw [cpos_eq, at', F.cell_loc _ _ hr, dartAt_corner]

lemma continuousOn_cell (q : Q) : ContinuousOn (F.cell q) unitSq := by
  have hu : ∀ i, Continuous (unloc i) := Surface.Space.continuous_unloc
  have : unitSq = ⋃ i : Fin 4, unloc i ⁻¹' unitSq := by
    ext p
    refine ⟨fun hp => mem_iUnion.2 ⟨_, unloc_near_mem hp⟩, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [← loc_unloc i p]; exact loc_mem i hi.1 hi.2
  rw [this]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun i => (isClosed_Icc.prod isClosed_Icc).preimage (hu i)) fun i => ?_
  exact ((F.continuousOn_quad (dartAt q i)).comp (hu i).continuousOn fun _ h => h).congr
    fun p hp => by
      conv_lhs => rw [← loc_unloc i p]
      exact F.cell_loc q i hp

/-- The two halves of the side crossed by the edge of `d`. -/
lemma side (d : Dart Q) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    F.at' (cpos d (0, ρ)) = F.at' (cpos ((gridOf G).step d) (ρ, 0)) ∧
      F.at' (cpos (cw d) (ρ, 0)) = F.at' (cpos ((gridOf G).opp d) (0, ρ)) := by
  rw [F.at_cpos _ ⟨mem01, hρ⟩, F.at_cpos _ ⟨hρ, mem01⟩, F.at_cpos _ ⟨hρ, mem01⟩,
    F.at_cpos _ ⟨mem01, hρ⟩]
  refine ⟨F.quad_step d hρ, ?_⟩
  rw [F.quad_step _ hρ, Grid.step_opp]

lemma split01 {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (∃ ρ ∈ Icc (0 : ℝ) 1, y = 1 - ρ / 2) ∨ ∃ ρ ∈ Icc (0 : ℝ) 1, y = ρ / 2 := by
  rcases le_total (1 / 2) y with h | h
  · exact .inl ⟨2 - 2 * y, ⟨by linarith [hy.2], by linarith⟩, by ring⟩
  · exact .inr ⟨2 * y, ⟨by linarith [hy.1], by linarith⟩, by ring⟩

lemma inv : Inv G fun x p => F.at' (unturn x p) where
  turn x p _ := congrArg F.at' (Growth.unturn_turn x p)
  right x y hy := by
    rcases split01 hy with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · simpa [cpos, place, gridOf, fwd] using (F.side (x, false) hρ).1
    · have := (F.side (x, false) hρ).2
      simp only [cpos, place, cw_false, Grid.opp, gridOf, fwd, Bool.false_eq_true, if_false,
        if_true, zero_div, sub_zero] at this
      rwa [show ((0 : ℝ), 1 - ρ / 2) = turnPt (1, ρ / 2) by simp [turnPt],
        show ((1 : ℝ), 1 - ρ / 2) = turnPt (0, ρ / 2) by simp [turnPt],
        Growth.unturn_turn, Growth.unturn_turn] at this
  up x s hs := by
    rcases split01 hs with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have := (F.side (x, true) hρ).2
      simp only [cpos, place, cw_true, Grid.opp, gridOf, fwd, Bool.false_eq_true, if_false,
        if_true, zero_div, sub_zero] at this
      rwa [show (ρ / 2, (1 : ℝ)) = turnPt (1 - ρ / 2, 0) by simp [turnPt],
        Growth.unturn_turn] at this
    · have := (F.side (x, true) hρ).1
      simp only [cpos, place, Grid.step_true, gridOf, fwd, Bool.false_eq_true, if_false,
        if_true, zero_div, sub_zero] at this
      rwa [show ((1 : ℝ) - ρ / 2, (1 : ℝ)) = turnPt (ρ / 2, 0) by simp [turnPt],
        Growth.unturn_turn] at this

lemma cpos_near (q : Q) (p : Plane) : cpos (dartAt q (nearI p)) (unloc (nearI p) p) = (q, p) := by
  rw [cpos_eq, corner_dartAt, dartAt_fst, loc_unloc]

lemma cell_eq_iff (q q' : Q) {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq) :
    F.cell q p = F.cell q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p') := by
  refine ⟨fun h => ?_, fun h => F.inv.eqv h⟩
  have m := unloc_near_mem hp
  have m' := unloc_near_mem hp'
  rw [← cpos_near q p, ← cpos_near q' p']
  unfold cell at h
  generalize dartAt q (nearI p) = d at *
  generalize dartAt q' (nearI p') = e at *
  generalize unloc (nearI p) p = r at *
  generalize unloc (nearI p') p' = r' at *
  have g := gl_nrm (G := G) d (θ := ang r.1 r.2) (rad_mem m)
  have g' := gl_nrm (G := G) e (θ := ang r'.1 r'.2) (rad_mem m')
  rw [F.nrm_eq (rad_mem m) (sq_ang m.1.1 m.2.1).1 (rad_mem m') (sq_ang m'.1.1 m'.2.1).1 h] at g
  rw [sqp_ang m] at g; rw [sqp_ang m'] at g'
  exact g.trans g'.symm

lemma surj_cell (x : S) : ∃ q, ∃ p ∈ unitSq, F.cell q p = x := by
  obtain ⟨d, z, hz, rfl⟩ := F.surj x
  obtain ⟨t, ht, hzt⟩ := exists_polar ((gridOf G).nsec_pos d) z
  have hi : ⌊t⌋₊ < (gridOf G).nsec d := (Nat.floor_lt ht.1).2 ht.2
  have hθ : t - ⌊t⌋₊ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Nat.floor_le ht.1), by linarith [Nat.lt_floor_add_one t]⟩
  have hρ : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hz⟩
  set e := (gridOf G).step^[⌊t⌋₊] ((gridOf G).rep d)
  have hc : (gridOf G).step.SameCycle ((gridOf G).rep d) e := ⟨_, zpow_nat_apply _ _ _⟩
  have hrep : (gridOf G).rep e = (gridOf G).rep d := by rw [← (gridOf G).rep_eq hc, Grid.rep_rep]
  have hn : (gridOf G).nsec e = (gridOf G).nsec d := by
    rw [← (gridOf G).nsec_eq hc, Grid.nsec_rep]
  refine ⟨e.1.1, _, loc_mem (corner e) (sqp_mem hρ hθ).1 (sqp_mem hρ hθ).2, ?_⟩
  rw [F.cell_loc _ _ (sqp_mem hρ hθ), dartAt_corner, F.quad_sqp _ hρ hθ, sec, hrep, hn,
    (gridOf G).idx_iter d hi, add_sub_cancel, hzt]

/-! ### Orientation -/

lemma param_disc (d : Dart Q) :
    Param (fun w => F.disc ((gridOf G).rep d) (cplx w)) openDisc :=
  ⟨isOpen_openDisc, (F.cont d).comp Thurston.continuous_cplx.continuousOn
    fun w hw => mem_closedBall_zero_iff.2 (le_of_lt hw),
    fun w hw w' hw' h => congrArg ofC (F.inj d d _ _ hw (le_of_lt hw') h).2⟩

lemma secPt_mem (d : Dart Q) {r : Plane} (hr : r ∈ lowTri) :
    ofC (secPt ((gridOf G).nsec d) ((gridOf G).idx d) r) ∈ openDisc := by
  change ‖secPt _ _ r‖ < 1
  rw [norm_secPt _ _ (hr.1.trans hr.2.1).le, max_eq_left hr.2.1.le]; exact hr.2.2

lemma param_quad (d : Dart Q) : Param (F.quad d) lowTri :=
  ⟨isOpen_lowTri, (F.continuousOn_quad d).mono lowTri_sub, fun r hr r' hr' h => by
    obtain ⟨-, -, a⟩ := sq_ang (lowTri_sub hr).1.1 hr.1.le
    obtain ⟨-, -, b⟩ := sq_ang (lowTri_sub hr').1.1 hr'.1.le
    have h1 := F.nrm_eq (rad_mem (lowTri_sub hr)) (sq_ang (lowTri_sub hr).1.1 hr.1.le).1
      (rad_mem (lowTri_sub hr')) (sq_ang (lowTri_sub hr').1.1 hr'.1.le).1 h
    have nf : ∀ s ∈ lowTri, nrm G d (max s.1 s.2) (ang s.1 s.2) = (d, s.1, ang s.1 s.2) :=
      fun s hs => by
        rw [nrm, max_eq_left hs.2.1.le, if_neg hs.2.2.ne, if_neg (hs.1.trans hs.2.1).ne',
          if_neg (by linarith [(ang_low hs).2])]
    rw [nf r hr, nf r' hr'] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [max_eq_left hr.2.1.le, h1.2, h1.1] at a
    rw [max_eq_left hr'.2.1.le] at b
    exact Prod.ext h1.1 (a.symm.trans b)⟩

lemma pos_quad (d : Dart Q) : ∃ r ∈ lowTri, S.PositiveAt (F.quad d) lowTri r := by
  obtain ⟨r, hr, hc⟩ := exists_covered (F.param_quad d) (p := (1 / 2, 1 / 4))
    (by norm_num [lowTri])
  obtain ⟨w, hw⟩ := F.pos d
  obtain ⟨E, hE⟩ := locDeg_secPt ((gridOf G).nsec_pos d) ((gridOf G).idx d) hr
  exact ⟨r, hr, (F.param_disc d).pos_comp E (isOpen_lowTri.mem_nhds hr) hE
    (propagate_all (F.param_disc d) isPreconnected_openDisc hw (secPt_mem d hr) hc)
    (Eventually.of_forall fun _ => rfl) (F.param_quad d) hr⟩

lemma param_cell (q : Q) : Param (F.cell q) openSq :=
  ⟨isOpen_Ioo.prod isOpen_Ioo, (F.continuousOn_cell q).mono fun _ => Growth.sq_sub,
    fun p hp p' hp' h => by
      have := (F.cell_eq_iff q q (Growth.sq_sub hp) (Growth.sq_sub hp')).1 h
      have e : Growth.cls G false (q, false) p = Growth.cls G false (q, false) p' :=
        (Growth.inv_cls (G := G) false).eqv this
      have t' : turnPt p ∈ openSq := ⟨Growth.one_sub_mem' hp.1, Growth.one_sub_mem' hp.2⟩
      have t'' : turnPt p' ∈ openSq := ⟨Growth.one_sub_mem' hp'.1, Growth.one_sub_mem' hp'.2⟩
      have hm : ((q, false), p') ∈ Growth.cls G false (q, false) p' := by
        rw [Growth.cls, if_pos hp'.2, Growth.nf_of_open _ _ hp']; exact .inl rfl
      rw [← e, Growth.cls, if_pos hp.2, Growth.nf_of_open _ _ hp, Growth.nf_of_open _ _ t'] at hm
      simpa [halfTurn, eq_comm] using hm⟩

lemma pos_cell (q : Q) (hc : Covered S (D.edge ((q, false), false) 0)) :
    S.PositiveAt (F.cell q) openSq (1 / 2, 1 / 2) := by
  obtain ⟨r, hr, hpos⟩ := F.pos_quad (dartAt q 0)
  have e : ∀ p : Plane, act ((2 : ℝ) • (1 : Mat2)) p + 0 = (2 * p.1, 2 * p.2) := fun p => by
    ext <;> simp [act]
  have hr2 : ((2 : ℝ) * (r.1 / 2), (2 : ℝ) * (r.2 / 2)) = r := by ext <;> simp <;> ring
  let W : Set Plane := (fun p : Plane => ((2 : ℝ) * p.1, (2 : ℝ) * p.2)) ⁻¹' lowTri
  have hW : IsOpen W := isOpen_lowTri.preimage (by fun_prop)
  have hrW : ((r.1 / 2, r.2 / 2) : Plane) ∈ W := by
    change ((2 : ℝ) * (r.1 / 2), (2 : ℝ) * (r.2 / 2)) ∈ lowTri
    rwa [hr2]
  have ho : ((r.1 / 2, r.2 / 2) : Plane) ∈ openSq := by
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  have h1 : S.PositiveAt (F.cell q) openSq (r.1 / 2, r.2 / 2) :=
    (F.param_quad _).pos_affine (M := (2 : ℝ) • (1 : Mat2)) 0 (by simp) (by rwa [e, hr2])
      (mem_of_superset (hW.mem_nhds hrW) fun p hp => by
        have := F.cell_loc q 0 (r := unloc 0 p) (lowTri_sub hp)
        rw [loc_unloc 0 p] at this
        change F.cell q p = F.quad _ _
        rw [e]; exact this)
      (F.param_cell q) ho
  refine propagate_all (F.param_cell q) ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected h1
    ⟨Growth.half_mem', Growth.half_mem'⟩ ?_
  have : F.cell q (1 / 2, 1 / 2) = D.edge ((q, false), false) 0 := by
    have h := F.cell_loc q 2 (r := (1, 1)) ⟨mem11, mem11⟩
    rw [show loc 2 (1, 1).1 (1, 1).2 = (1 / 2, 1 / 2) by norm_num] at h
    rw [h, show ((1, 1) : Plane) = sqp 1 (1 / 2) by rw [sqp_lo le_rfl]; norm_num,
      F.quad_sqp _ mem11 Growth.half_mem, F.sec_one _ Growth.half_mem, D.walk_hi _ le_rfl,
      sub_self]
    rfl
  rwa [this]

/-- The realization assembled from the discs. -/
def realize (hc : ∀ q, Covered S (D.edge ((q, false), false) 0)) : HalfRealization G S where
  cell := F.cell
  continuousOn := F.continuousOn_cell
  surj := F.surj_cell
  eq_iff q q' _ hp _ hp' := F.cell_eq_iff q q' hp hp'
  oriented q := F.pos_cell q (hc q)

variable (hc : ∀ q, Covered S (D.edge ((q, false), false) 0))

lemma P_half (k : Bool) (x : Fr Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    Growth.P (F.realize hc) k x (1 / 2 + t, 1 / 2) = D.edge (x, k) t := by
  have hθ : 1 / 2 + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : unturn x (Growth.sw k (1 / 2 + t, 1 / 2)) = cpos (x, k) (sqp 1 (1 / 2 + t)) := by
    rw [sqp_hi (by linarith [ht.1])]
    cases k <;> simp only [cpos, place, Growth.sw, Bool.false_eq_true, if_false, if_true,
      Prod.swap_prod_mk] <;> congr 1 <;> ext <;> simp only <;> ring
  change F.at' _ = _
  rw [e, F.at_cpos _ (sqp_mem mem11 hθ), F.quad_sqp _ mem11 hθ, F.sec_one _ hθ,
    D.walk_hi _ (by linarith [ht.1]), add_sub_cancel_left]

/-- The core of the realization runs along the edges of the drawing. -/
lemma dev_edge (k : Bool) (x : Fr Q) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dev (F.realize hc) k x (n + 1 / 2 + t, 1 / 2) = D.edge ((fwd G k ^ n) x, k) t := by
  rcases le_total t (1 / 2) with h | h
  · rw [add_assoc, Growth.dev_apply _ _ _ n ⟨by linarith [ht.1], by linarith⟩ Growth.half_mem]
    exact F.P_half hc k _ ⟨ht.1, h⟩
  · rw [show (n : ℝ) + 1 / 2 + t = ((n + 1 : ℤ) : ℝ) + (t - 1 / 2) by push_cast; ring,
      Growth.dev_apply _ _ _ _ ⟨by linarith, by linarith [ht.2]⟩ Growth.half_mem,
      ← Growth.P_turn, show turnPt (t - 1 / 2, 1 / 2) = (1 / 2 + (1 - t), 1 / 2) by
        ext <;> simp [turnPt] <;> ring,
      F.P_half hc k _ ⟨by linarith [ht.2], by linarith⟩, zpow_succ_apply]
    exact (D.opp ((fwd G k ^ n) x, k) _ (Growth.one_sub_mem ht)).trans (by rw [sub_sub_cancel])

end Fill

/-- A loop running once around the core of the cylinder of `x` along `ax v` is in the class
of the core curve of `v`. -/
lemma sameClass_core (R : HalfRealization G S) {v : A ⊕ B} {x : Fr Q}
    (hx : Growth.lab G (ax v) x.1 = v) {c : Loop S} {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hρM : ∀ t, ρ (t + 1) = ρ t + per' G (ax v) x)
    (hc : ∀ t : ℝ, c t = dev R (ax v) x (ρ t, 1 / 2)) : SameClass c (core R v) := by
  have key : ∀ {c : Loop S} {x : Fr Q} {ρ : ℝ → ℝ}, (fwd G (ax v)).SameCycle (base G v) x →
      Continuous ρ → (∀ t, ρ (t + 1) = ρ t + per' G (ax v) x) →
      (∀ t : ℝ, c t = dev R (ax v) x (ρ t, 1 / 2)) → c.Homotopic (core R v) := by
    rintro c x ρ ⟨n, rfl⟩ hρ hρM hc
    rw [← Growth.per'_eq_of_sameCycle ⟨n, rfl⟩] at hρM
    exact Growth.homotopic_reparam (F := fun s => dev R (ax v) (base G v) (s, 1 / 2))
      (by fun_prop) (fun s => Growth.dev_add_per R _ _ s _) (ρ := fun t => ρ t + n)
      (by fun_prop) (by fun_prop) (fun t => by rw [hρM]; ring) (fun t => by ring)
      (fun t => by rw [hc, Growth.dev_add_int]) (Growth.core_apply R v)
  rcases (Growth.cyc_iff _ _ _).2 ((Growth.lab_base v).trans hx.symm) with h | h
  · exact .inl (key h hρ hρM hc)
  · have h' : (fwd G (ax v)).SameCycle (base G v) (halfTurn x) := by
      obtain ⟨n, rfl⟩ := h
      exact ⟨-n, by rw [Growth.zpow_turn, Growth.halfTurn_halfTurn]⟩
    refine .inr ?_
    rw [← Loop.rev_rev c]
    refine homotopic_rev (key (c := Loop.rev c) (ρ := fun t => 1 - ρ (-t)) h' (by fun_prop) (fun t => ?_) fun t => ?_)
    · have := hρM (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      rw [Growth.per'_turn, this]; ring
    · rw [Loop.rev_apply, ← AddCircle.coe_neg, hc, Growth.dev_turn _ _ _ Growth.half_mem]
      norm_num

end
end Fried.Invariance
