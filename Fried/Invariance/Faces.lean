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

public import Fried.Invariance.Sector

/-! A drawing of the graph of a grid, and a filling of its faces by discs. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar polar_zero polar_add polar_inj exists_polar)
open Fried.Thurston (cplx)
open Fried.Growth (cl cl_mem cl_eq cat cat_apply continuous_cat' exists_int_add zpow_succ_apply
  zpow_add_apply zpow_nat_apply mem01 mem11)

noncomputable section

/-- An embedded 4-valent graph with the combinatorics of `Γ`: `edge d` runs along the edge
leaving the center of `d`. -/
structure Drawing {Q : Type} (Γ : Grid Q) (X : Type) [TopologicalSpace X] where
  edge : Dart Q → ℝ → X
  cont : ∀ d, Continuous (edge d)
  opp : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, edge (Γ.opp d) t = edge d (1 - t)
  vert : ∀ d e, d.1.1 = e.1.1 → edge d 0 = edge e 0
  inj : ∀ d e, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, edge d s = edge e t →
    (s = 0 ∧ t = 0 ∧ d.1.1 = e.1.1) ∨ (d = e ∧ s = t) ∨ (e = Γ.opp d ∧ t = 1 - s)

namespace Drawing
variable {Q X : Type} [TopologicalSpace X] {Γ : Grid Q} (D : Drawing Γ X)

lemma edge_one (d : Dart Q) : D.edge d 1 = D.edge (Γ.opp d) 0 := by
  rw [D.opp d 0 mem01, sub_zero]

lemma edge_mid (d : Dart Q) : D.edge (Γ.opp d) (1 / 2) = D.edge d (1 / 2) := by
  rw [D.opp d _ Growth.half_mem]; norm_num

/-- Fibers on half edges. -/
lemma half_inj {d e : Dart Q} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2))
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (h : D.edge d s = D.edge e t) :
    s = t ∧ (s = 0 → d.1.1 = e.1.1) ∧ (s ≠ 0 → e = d ∨ (s = 1 / 2 ∧ e = Γ.opp d)) := by
  rcases D.inj d e s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩ h with
    ⟨rfl, rfl, h'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, fun _ => h', fun h => (h rfl).elim⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => .inl rfl⟩
  · obtain rfl : s = 1 / 2 := by linarith [hs.2, ht.2]
    exact ⟨by norm_num, fun h => by norm_num at h, fun _ => .inr ⟨rfl, rfl⟩⟩

/-- The half edge through the point `θ` of the boundary of the sector of `d`. -/
def half (d : Dart Q) (θ : ℝ) : Dart Q × ℝ :=
  if θ ≤ 1 / 2 then (ccw d, 1 / 2 - θ) else (d, θ - 1 / 2)

lemma half_mem {d : Dart Q} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (half d θ).2 ∈ Icc (0 : ℝ) (1 / 2) := by
  unfold half; split_ifs with h <;> constructor <;> simp only <;> linarith [hθ.1, hθ.2]

lemma half_fst (d : Dart Q) (θ : ℝ) : (half d θ).1.1.1 = d.1.1 := by
  unfold half; split_ifs <;> simp

/-- The boundary of the sector of `d`, counterclockwise around the face. -/
def walk (d : Dart Q) (θ : ℝ) : X := D.edge (half d θ).1 (half d θ).2

lemma walk_lo (d : Dart Q) {θ : ℝ} (h : θ ≤ 1 / 2) : D.walk d θ = D.edge (ccw d) (1 / 2 - θ) := by
  rw [walk, half, if_pos h]
lemma walk_hi (d : Dart Q) {θ : ℝ} (h : 1 / 2 ≤ θ) : D.walk d θ = D.edge d (θ - 1 / 2) := by
  rcases h.eq_or_lt with rfl | h
  · rw [walk_lo D d le_rfl, sub_self]; exact D.vert _ _ (ccw_fst d)
  · rw [walk, half, if_neg (not_le.2 h)]

lemma continuous_walk (d : Dart Q) : Continuous (D.walk d) := by
  have : D.walk d = fun θ => if θ ≤ 1 / 2 then D.edge (ccw d) (1 / 2 - θ) else D.edge d (θ - 1 / 2) := by
    funext θ; unfold walk half; split_ifs <;> rfl
  rw [this]
  refine Continuous.if_le ((D.cont _).comp (by fun_prop)) ((D.cont _).comp (by fun_prop))
    continuous_id continuous_const fun θ h => ?_
  subst h; simp only [Function.comp, sub_self]; exact D.vert _ _ (ccw_fst d)

lemma walk_join (d : Dart Q) : D.walk d 1 = D.walk (Γ.step d) 0 := by
  rw [walk_hi D d (by norm_num), walk_lo D _ (by norm_num), Γ.ccw_step]
  norm_num [D.edge_mid]

/-- The boundary of the face of `d`, with `d` on `[0, 1]`. -/
def loop (d : Dart Q) : ℝ → X := cat fun k => D.walk ((Γ.step ^ k) d)

lemma loop_join (d : Dart Q) (k : ℤ) :
    D.walk ((Γ.step ^ k) d) 1 = D.walk ((Γ.step ^ (k + 1)) d) 0 := by
  rw [zpow_succ_apply, walk_join]

lemma loop_apply (d : Dart Q) (k : ℤ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    D.loop d (k + θ) = D.walk ((Γ.step ^ k) d) θ := cat_apply (D.loop_join d) k hθ

lemma continuous_loop (d : Dart Q) : Continuous (D.loop d) :=
  continuous_cat' (fun k => (D.continuous_walk _).comp Growth.continuous_cl) (D.loop_join d)

lemma loop_add (d : Dart Q) (k : ℤ) (t : ℝ) : D.loop d (t + k) = D.loop ((Γ.step ^ k) d) t := by
  obtain ⟨l, θ, hθ, rfl⟩ := exists_int_add t
  rw [show (l : ℝ) + θ + k = ((l + k : ℤ) : ℝ) + θ by push_cast; ring, loop_apply _ _ _ hθ,
    loop_apply _ _ _ hθ, zpow_add_apply]

lemma loop_per (d : Dart Q) (m : ℤ) (t : ℝ) : D.loop d (t + m * Γ.nsec d) = D.loop d t := by
  have := D.loop_add d (m * Γ.nsec d) t
  rw [Γ.zpow_nsec] at this
  exact_mod_cast this

lemma loop_idx (d : Dart Q) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    D.loop (Γ.rep d) (Γ.idx d + θ) = D.walk d θ := by
  have := D.loop_apply (Γ.rep d) (Γ.idx d) hθ
  rwa [zpow_nat_apply, Grid.iter_idx, Int.cast_natCast] at this

end Drawing

/-- The open unit disc in plane coordinates. -/
def openDisc : Set Plane := {w | ‖cplx w‖ < 1}

lemma isOpen_openDisc : IsOpen openDisc :=
  isOpen_lt Thurston.continuous_cplx.norm continuous_const

/-- Every face of the drawing `D` filled by a positively oriented disc. -/
structure Fill {Q : Type} {Γ : Grid Q} {S : Surface} (D : Drawing Γ S) where
  disc : Dart Q → ℂ → S
  cont : ∀ d, ContinuousOn (disc (Γ.rep d)) (closedBall 0 1)
  bdry : ∀ d, ∀ θ ∈ Icc (0 : ℝ) 1,
    disc (Γ.rep d) (polar (Γ.nsec d) (1, Γ.idx d + θ)) = D.walk d θ
  inj : ∀ d e z w, ‖z‖ < 1 → ‖w‖ ≤ 1 → disc (Γ.rep d) z = disc (Γ.rep e) w →
    Γ.rep d = Γ.rep e ∧ z = w
  surj : ∀ x, ∃ d, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ disc (Γ.rep d) z = x
  pos : ∀ d, ∃ w, S.PositiveAt (fun w => disc (Γ.rep d) (cplx w)) openDisc w

end
end Fried.Invariance
