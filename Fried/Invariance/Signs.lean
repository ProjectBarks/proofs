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

public import Fried.Invariance.Track

/-! Curves of a filling pair in minimal position cross transversally and bound no bigons. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (Fr cl cl_mem cl_eq continuous_cl cat cat_apply continuous_cat'
  exists_int_add mem01 mem11 one_sub_mem one_sub_mem' zpow_succ_apply zpow_add_apply
  zpow_nat_apply halfTurn_halfTurn)
open Fried.NormalForm (Cross Cyc crep coe_crep lift2)

noncomputable section

lemma Grid.zpow_turn {Q : Type} (Γ : Grid Q) (k : Bool) (n : ℤ) (x : Fr Q) :
    (Γ.fwd k ^ n) (halfTurn x) = halfTurn ((Γ.fwd k ^ (-n)) x) := by
  have down : ∀ k' : ℤ, (Γ.fwd k ^ (-k')) x = Γ.fwd k ((Γ.fwd k ^ (-(k' + 1))) x) := fun k' => by
    rw [← zpow_succ_apply]; congr 2; ring
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_succ_apply, ih, Γ.turn, down n, Equiv.symm_apply_apply]
  | pred n ih =>
    apply (Γ.fwd k).injective
    rw [← zpow_succ_apply, sub_add_cancel, ih, Γ.turn,
      show -(-(n : ℤ) - 1) = -(-(n : ℤ)) + 1 by ring, zpow_succ_apply, Equiv.symm_apply_apply]

variable {S : Surface} {A B : Type} (P : FillingPair S A B) (sg : Cross P → Bool)

lemma opp_ne_self (d : Dart (Cross P)) : (gridP P sg).opp d ≠ d := fun h => by
  have h' : halfTurn ((gridP P sg).fwd d.2 d.1) = d.1 := congrArg Prod.fst h
  rw [fwd_gridP] at h'
  exact NormalForm.lift2_ne _ _ d.1 (by rw [← halfTurn_halfTurn ((lift2 _ _) d.1), h'])

/-- The web of the crossing graph. -/
abbrev cweb : Web (Dart (Cross P)) S := (drawn P sg).web (opp_ne_self P sg)

lemma cweb_edge (d : Dart (Cross P)) : (cweb P sg).edge d = cedge P sg d := rfl
lemma cweb_opp (d : Dart (Cross P)) : (cweb P sg).opp d = (gridP P sg).opp d := rfl

/-! ### Tracks -/

/-- The next crossing along the first family. -/
abbrev adv : Equiv.Perm (Fr (Cross P)) := (gridP P sg).fwd false

lemma adv_fwd (q : Cross P) (n : ℤ) :
    (adv P sg ^ n) (q, false) = (((cycK P false).perm ^ n) q, false) := by
  rw [adv, fwd_gridP]; exact zpow_lift2 _ _ n q

lemma adv_bwd (q : Cross P) (n : ℤ) :
    (adv P sg ^ n) (q, true) = (((cycK P false).perm ^ (-n)) q, true) :=
  ((gridP P sg).zpow_turn false n (q, false)).trans (congrArg halfTurn (adv_fwd P sg q _))

lemma adv_snd (x : Fr (Cross P)) (n : ℤ) : ((adv P sg ^ n) x).2 = x.2 := by
  obtain ⟨q, _ | _⟩ := x
  · rw [adv_fwd]
  · rw [adv_bwd]

lemma lab_adv (x : Fr (Cross P)) (n : ℤ) : ((adv P sg ^ n) x).1.a = x.1.a := by
  obtain ⟨q, _ | _⟩ := x
  · rw [adv_fwd]; exact (((cycK P false).sameCycle _ _).1 ⟨n, rfl⟩ |> Sum.inl_injective).symm
  · rw [adv_bwd]; exact (((cycK P false).sameCycle _ _).1 ⟨-n, rfl⟩ |> Sum.inl_injective).symm

/-- The path along the curve through `x` in the direction of `x`. -/
def trk (x : Fr (Cross P)) : ℝ → S := cat fun n => cedge P sg ((adv P sg ^ n) x, false)

lemma trk_join (x : Fr (Cross P)) (n : ℤ) :
    cedge P sg ((adv P sg ^ n) x, false) 1 = cedge P sg ((adv P sg ^ (n + 1)) x, false) 0 := by
  rw [show cedge P sg = (drawn P sg).edge from rfl, Drawing.edge_one]
  exact (drawn P sg).vert _ _ (by rw [zpow_succ_apply]; rfl)

lemma trk_apply (x : Fr (Cross P)) (n : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    trk P sg x (n + u) = cedge P sg ((adv P sg ^ n) x, false) u :=
  cat_apply (trk_join P sg x) n hu

lemma trk_int (x : Fr (Cross P)) (n : ℤ) : trk P sg x n = ((adv P sg ^ n) x).1.pt := by
  rw [← add_zero (n : ℝ), trk_apply P sg x n mem01, cedge_zero]

lemma trk_zero (x : Fr (Cross P)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    trk P sg x u = cedge P sg (x, false) u := by
  simpa using trk_apply P sg x 0 hu

lemma trk_one (x : Fr (Cross P)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    trk P sg x (1 + u) = cedge P sg (adv P sg x, false) u := by
  simpa using trk_apply P sg x 1 hu

lemma trk_neg (x : Fr (Cross P)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    trk P sg x (-u) = cedge P sg (halfTurn x, false) u := by
  have e : (gridP P sg).opp ((adv P sg ^ (-1 : ℤ)) x, false) = (halfTurn x, false) := by
    simp [Grid.opp]
  rw [← e, show cedge P sg = (drawn P sg).edge from rfl, (drawn P sg).opp _ _ hu,
    show -u = ((-1 : ℤ) : ℝ) + (1 - u) by push_cast; ring]
  exact trk_apply P sg x _ (one_sub_mem hu)

lemma continuous_trk (x : Fr (Cross P)) : Continuous (trk P sg x) :=
  continuous_cat' (fun n => ((drawn P sg).cont _).comp continuous_cl) (trk_join P sg x)

lemma trk_per (x : Fr (Cross P)) : Periodic (trk P sg x) (minimalPeriod (adv P sg) x) :=
  fun t => by
    obtain ⟨n, u, hu, rfl⟩ := exists_int_add t
    rw [show (n : ℝ) + u + minimalPeriod (adv P sg) x =
      ((n + 1 * minimalPeriod (adv P sg) x : ℤ) : ℝ) + u by push_cast; ring,
      trk_apply P sg x _ hu, trk_apply P sg x _ hu, zpow_add_apply, zpow_mper]

/-- The track through `x`. -/
def trkPer (x : Fr (Cross P)) : Per S (minimalPeriod (adv P sg) x) :=
  ⟨trk P sg x, continuous_trk P sg x, trk_per P sg x⟩

lemma trk_fwd (q : Cross P) (n : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    trk P sg (q, false) (n + u) = arcPt P false (((cycK P false).perm ^ n) q) u := by
  rw [trk_apply P sg _ n hu, adv_fwd]
  exact congrFun (cedge_f (sg := sg) false _) u

lemma trk_bwd (q : Cross P) (t : ℝ) : trk P sg (q, true) t = trk P sg (q, false) (-t) := by
  obtain ⟨n, u, hu, rfl⟩ := exists_int_add t
  rw [trk_apply P sg _ n hu, adv_bwd, show -((n : ℝ) + u) = ((-n - 1 : ℤ) : ℝ) + (1 - u) by
    push_cast; ring, trk_fwd P sg q _ (one_sub_mem hu)]
  have : ((cycK P false).perm ^ (-n)) q = (cycK P false).next (((cycK P false).perm ^ (-n - 1)) q) := by
    rw [← Cyc.perm_apply, ← zpow_succ_apply, sub_add_cancel]
  have e := cedge_o (sg := sg) false (((cycK P false).perm ^ (-n - 1)) q) u
  rw [opp_fdart, ← this] at e
  exact e

lemma homotopic_trk (q : Cross P) :
    (P.curve (.inl q.a)).Homotopic (trkPer P sg (q, false)).loop := by
  obtain ⟨ρ, hρ, hρM, hρe⟩ := exists_unroll (cycK P false) q
  have hper : minimalPeriod (adv P sg) (q, false) = minimalPeriod (cycK P false).perm q := by
    rw [adv, fwd_gridP]; exact per_lift2 _ _ q
  refine Growth.homotopic_reparam (continuous_trk P sg (q, false)) (trk_per P sg (q, false))
    (ρ := fun t => ρ (t - crep ((cycK P false).pos q))) (by fun_prop) (by fun_prop)
    (fun t => by rw [hper, add_sub_right_comm, hρM]) (fun t => by ring) (fun t => ?_)
    (Per.loop_apply _)
  obtain ⟨n, u, hu, e1, e2⟩ := hρe (t - crep ((cycK P false).pos q))
  rw [add_sub_cancel] at e2
  rw [e1, trk_fwd P sg q n hu, arcPt, ← e2, ← ((cycK P false).sameCycle _ _).1 ⟨n, rfl⟩]; rfl

lemma sameClass_trk (x : Fr (Cross P)) :
    SameClass (P.curve (.inl x.1.a)) (trkPer P sg x).loop := by
  obtain ⟨q, _ | _⟩ := x
  · exact .inl (homotopic_trk P sg q)
  · refine (SameClass.of_homotopic (homotopic_trk P sg q)).trans (.inr ?_)
    have hper : minimalPeriod (adv P sg) (q, true) = minimalPeriod (adv P sg) (q, false) := by
      refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
      simp only [IsPeriodicPt, IsFixedPt, ← zpow_nat_apply, adv_fwd, adv_bwd, Prod.mk.injEq,
        and_true]
      constructor <;> intro h
      · conv_lhs => rw [← h]
        rw [← zpow_add_apply, add_neg_cancel]; rfl
      · conv_lhs => rw [← h]
        rw [← zpow_add_apply, neg_add_cancel]; rfl
    convert ContinuousMap.Homotopic.refl _ using 1
    refine Growth.loop_ext fun t => ?_
    rw [Loop.rev_apply, ← AddCircle.coe_neg, Per.loop_apply, Per.loop_apply]
    change trk P sg _ _ = trk P sg _ _
    rw [trk_bwd, hper, mul_neg, neg_neg]

lemma pt_mem_left (q : Cross P) : q.pt ∈ range (P.curve (.inl q.a)) := ⟨q.s, rfl⟩
lemma pt_mem_right (q : Cross P) : q.pt ∈ range (P.curve (.inr q.b)) := ⟨q.t, q.pt_eq⟩

lemma track (x : Fr (Cross P)) :
    Track (P.curve (.inl x.1.a)) (P.curve (.inr x.1.b)) _ (trkPer P sg x) where
  pos := mper_pos _ x
  cls := sameClass_trk P sg x
  cross t ht := by
    obtain ⟨n, u, hu, rfl⟩ := exists_int_add' t
    obtain ⟨s, hs⟩ := ht
    change _ = trk P sg x _ at hs
    rw [trk_apply P sg x n (Ico_subset_Icc_self hu)] at hs
    refine ⟨n, ?_⟩
    rcases hu.1.eq_or_lt with rfl | h0
    · rw [add_zero]
    obtain ⟨k, q, v, hv, e, c⟩ := cedge_inner (sg := sg) ((adv P sg ^ n) x, false) ⟨h0, hu.2⟩
    obtain rfl : k = false := by
      rcases c with ⟨c, -⟩ | ⟨c, -⟩ <;> simpa [fdart] using (congrArg (fun d : Dart (Cross P) => d.2) c).symm
    rw [e] at hs
    let r : Cross P := ⟨q.a, x.1.b, _, s, hs.symm⟩
    exact ((cycK P false).arc_ne (q := q) (s := r) rfl hv rfl).elim
  mem n := by
    change trk P sg x n ∈ _
    rw [trk_int, ← lab_adv P sg x n]; exact pt_mem_left P _
  inj n m h := by
    change trk P sg x n = trk P sg x m at h
    rw [trk_int, trk_int] at h
    obtain ⟨j, hj⟩ := mper_dvd (adv P sg) (Prod.ext (Cross.pt_injective h)
      ((adv_snd P sg x n).trans (adv_snd P sg x m).symm))
    exact ⟨j, by exact_mod_cast hj⟩

end
end Fried.Invariance
