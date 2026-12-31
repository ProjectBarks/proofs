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

public import Fried.Invariance.Realize

/-! The graph drawn by a filling pair, and the realization it gives once its faces are filled. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Function
open Fried.NormalForm (Cross Cyc gap gap_pos gap_le gap_eq coe_gap add_gap crep coe_crep lift2
  step2_fwd step2_bwd bool_cases Good gluing)
open Fried.Growth (Fr cat cat_apply exists_int_add zpow_succ_apply zpow_nat_apply mem01 mem11
  per' fwd)

noncomputable section

section Cyc
variable {Q L : Type} [Finite Q] (C : Cyc Q L)

lemma perm_symm_next (q : Q) : C.perm.symm (C.next q) = q := C.perm.symm_apply_apply q
lemma next_perm_symm (q : Q) : C.next (C.perm.symm q) = q := C.perm.apply_symm_apply q

lemma lab_prev (q : Q) : C.lab (C.perm.symm q) = C.lab q := by
  rw [← C.lab_next (C.perm.symm q), next_perm_symm]

/-- The position along the arcs, in arc units, of the point at distance `s` after `q`. -/
lemma exists_unroll (q : Q) : ∃ ρ : ℝ → ℝ, Continuous ρ ∧
    (∀ t, ρ (t + 1) = ρ t + minimalPeriod C.perm q) ∧
    ∀ t, ∃ (k : ℤ), ∃ u ∈ Icc (0 : ℝ) 1, ρ t = k + u ∧
      ((crep (C.pos q) + t : ℝ) : UnitAddCircle) = C.arc ((C.perm ^ k) q) u := by
  set N := minimalPeriod C.perm q
  have hN : 0 < N := minimalPeriod_pos_of_mem_periodicPts (C.perm.injective.mem_periodicPts q)
  let p : ℕ → Q := fun k => C.next^[k] q
  have hp : ∀ k : ℕ, (C.perm ^ (k : ℤ)) q = p k := fun k => zpow_nat_apply _ _ _
  have hpN : p N = q := iterate_minimalPeriod (f := C.perm) (x := q)
  let o : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, C.len (p i)
  have o0 : o 0 = 0 := by simp [o]
  have os : ∀ k, o (k + 1) = o k + C.len (p k) := fun k => Finset.sum_range_succ _ _
  have opos : ∀ k, C.pos q + (o k : UnitAddCircle) = C.pos (p k) := fun k => by
    induction k with
    | zero => simp [o0, p]
    | succ k ih =>
      rw [os, AddCircle.coe_add, ← add_assoc, ih]
      simp only [p, iterate_succ_apply']; exact (C.pos_next _).symm
  have omono : StrictMono o := strictMono_nat_of_lt_succ fun k => by
    rw [os]; linarith [C.len_pos (p k)]
  have noper : ∀ k, 0 < k → k < N → p k ≠ q := fun k h0 h1 =>
    not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := C.perm) (x := q) h0.ne' h1
  have ole : ∀ k, k < N → o k + C.len (p k) ≤ 1 := fun k => by
    induction k with
    | zero => intro _; rw [o0, zero_add]; exact C.len_le_one _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [← os] at h1
      have h0 : 0 < o (k + 1) := o0 ▸ omono (Nat.succ_pos k)
      have h2 : o (k + 1) < 1 := h1.lt_of_ne fun e => noper _ (Nat.succ_pos k) hk
        (C.inj _ _ (C.lab_iter _ q) (by rw [← opos, e]; simp))
      have : gap (C.pos (p (k + 1))) (C.pos q) = 1 - o (k + 1) :=
        gap_eq ⟨by linarith, by linarith⟩ (by rw [← opos, add_assoc, ← AddCircle.coe_add]; simp)
      have := C.len_le (q := p (k + 1)) (s := q) (C.lab_iter _ q).symm
      linarith
  have oN : o N = 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have h1 := ole m (by omega)
    rw [← os, ← show N = m + 1 from hm] at h1
    rw [← gap_eq ⟨o0 ▸ omono hN, h1⟩ (opos N), hpN, NormalForm.gap_self]
  let σ : ℝ → ℝ := fun s => ∑ i ∈ Finset.range N, Growth.cl ((s - o i) / C.len (p i))
  have hσ : Continuous σ := by unfold σ; fun_prop
  have σeq : ∀ k < N, ∀ u ∈ Icc (0 : ℝ) 1, σ (o k + u * C.len (p k)) = k + u := by
    intro k hk u hu
    have : ∀ i ∈ Finset.range N, Growth.cl ((o k + u * C.len (p k) - o i) / C.len (p i)) =
        if i < k then 1 else if i = k then u else 0 := by
      intro i _
      have hl := C.len_pos (p i)
      have hu0 := mul_nonneg hu.1 (C.len_pos (p k)).le
      have hu1 := mul_le_of_le_one_left (C.len_pos (p k)).le hu.2
      split_ifs with h h
      · refine Growth.cl_of_one_le ((one_le_div hl).2 ?_)
        have := omono.monotone (Nat.succ_le_of_lt h)
        rw [Nat.succ_eq_add_one, os] at this; linarith
      · subst h
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hl.ne', Growth.cl_eq hu]
      · refine Growth.cl_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hl.le)
        have := omono.monotone (show k + 1 ≤ i by omega)
        rw [os] at this; linarith
    simp only [σ]
    rw [Finset.sum_congr rfl this, Finset.sum_congr rfl fun i _ =>
      (show _ = (if i < k then (1 : ℝ) else 0) + (if i = k then u else 0) by
        split_ifs <;> first | (exfalso; omega) | simp)]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ k, if_pos (Finset.mem_range.2 hk),
      ← Finset.sum_filter, show (Finset.range N).filter (· < k) = Finset.range k by
        ext i; simp; omega]
    simp
  have find : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k < N, ∃ u ∈ Icc (0 : ℝ) 1, s = o k + u * C.len (p k) := by
    intro s hs
    have : ∀ m, s ≤ o m → 0 < m → ∃ k < m, ∃ u ∈ Icc (0 : ℝ) 1, s = o k + u * C.len (p k) := by
      intro m
      induction m with
      | zero => intro _ h; exact absurd h (lt_irrefl _)
      | succ m ih =>
        intro hm _
        by_cases h : s ≤ o m ∧ 0 < m
        · obtain ⟨k, hk, r⟩ := ih h.1 h.2; exact ⟨k, by omega, r⟩
        have h0 : o m ≤ s := by
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · rw [o0]; exact hs.1
          · exact (not_le.1 fun h' => h ⟨h', hm0⟩).le
        rw [os] at hm
        have hl := C.len_pos (p m)
        exact ⟨m, Nat.lt_succ_self m, (s - o m) / C.len (p m),
          ⟨div_nonneg (by linarith) hl.le, (div_le_one hl).2 (by linarith)⟩,
          by rw [div_mul_cancel₀ _ hl.ne']; ring⟩
    exact this N (oN ▸ hs.2) hN
  have σ0 : σ 0 = 0 := by simpa [o0] using σeq 0 hN 0 mem01
  have σ1 : σ 1 = N := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have := σeq m (by omega) 1 mem11
    rw [one_mul, ← os, ← show N = m + 1 from hm, oN] at this
    rw [this, hm]; simp
  let seg : ℤ → ℝ → ℝ := fun m s => m * N + σ s
  have join : ∀ m, seg m 1 = seg (m + 1) 0 := fun m => by simp only [seg, σ0, σ1]; push_cast; ring
  have hper : ∀ m : ℤ, (C.perm ^ (m * N)) q = q := fun m => by
    rw [mul_comm, zpow_mul]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by rw [hp]; exact hpN) m
  refine ⟨cat seg, Growth.continuous_cat' (fun m => by unfold seg; fun_prop) join,
    fun t => ?_, fun t => ?_⟩
  · obtain ⟨m, s, hs, rfl⟩ := exists_int_add t
    rw [show (m : ℝ) + s + 1 = ((m + 1 : ℤ) : ℝ) + s by push_cast; ring, cat_apply join _ hs,
      cat_apply join _ hs]
    simp only [seg]; push_cast; ring
  · obtain ⟨m, s, hs, rfl⟩ := exists_int_add t
    obtain ⟨k, hk, u, hu, rfl⟩ := find s hs
    refine ⟨k + m * N, u, hu, ?_, ?_⟩
    · rw [cat_apply join _ hs]; simp only [seg, σeq k hk u hu]; push_cast; ring
    · rw [Growth.zpow_add_apply, hper, hp, Cyc.arc, ← opos, add_assoc]
      simp only [AddCircle.coe_add, coe_crep, Growth.coe_int, zero_add]

end Cyc

/-! ### The drawing -/

variable {S : Surface} {A B : Type} (P : FillingPair S A B) (sg : Cross P → Bool)

/-- The cyclic order of the crossings along axis `k`. -/
def cycK : Bool → Cyc (Cross P) (A ⊕ B)
  | false => ⟨fun q => .inl q.a, Cross.s, fun _ _ h => Cross.eq_of_left (Sum.inl_injective h)⟩
  | true => ⟨fun q => .inr q.b, Cross.t, fun _ _ h => Cross.eq_of_right (Sum.inr_injective h)⟩

/-- The orientation of the cell of `q` in which the curve along axis `k` runs forward. -/
def dirK : Bool → Cross P → Bool
  | false => fun _ => false
  | true => fun q => !sg q

lemma cycK_curve (k : Bool) (q : Cross P) : P.curve ((cycK P k).lab q) ((cycK P k).pos q) = q.pt := by
  cases k; exacts [rfl, q.pt_eq]

lemma isRight_cycK (k : Bool) (q : Cross P) : ((cycK P k).lab q).isRight = k := by cases k <;> rfl

lemma fwd_gridP (k : Bool) : (gridP P sg).fwd k = lift2 (cycK P k).perm (dirK P sg k) := by
  cases k
  · have : (cycK P false).perm = (Cross.cycA P).perm := by
      ext q : 1
      exact (cycK P false).next_eq (congrArg Sum.inl ((Cross.cycA P).lab_next q))
        ⟨(Cross.cycA P).len_pos q, (Cross.cycA P).len_le_one q⟩ ((Cross.cycA P).pos_next q).symm
        fun s hs d hd => (Cross.cycA P).not_inside (Sum.inl_injective hs) hd
    rw [this]; rfl
  · have : (cycK P true).perm = (Cross.cycB P).perm := by
      ext q : 1
      exact (cycK P true).next_eq (congrArg Sum.inr ((Cross.cycB P).lab_next q))
        ⟨(Cross.cycB P).len_pos q, (Cross.cycB P).len_le_one q⟩ ((Cross.cycB P).pos_next q).symm
        fun s hs d hd => (Cross.cycB P).not_inside (Sum.inr_injective hs) hd
    rw [this]; rfl

variable {P sg}

/-- The dart running forward along the arc after `q`. -/
def fdart (sg : Cross P → Bool) (k : Bool) (q : Cross P) : Dart (Cross P) := ((q, dirK P sg k q), k)

lemma fwd_dirK (k : Bool) (q : Cross P) :
    (gridP P sg).fwd k (q, dirK P sg k q) = ((cycK P k).next q, dirK P sg k ((cycK P k).next q)) := by
  rw [fwd_gridP]; exact step2_fwd _ _ q

lemma fwd_dirK' (k : Bool) (q : Cross P) :
    (gridP P sg).fwd k (q, !dirK P sg k q) =
      ((cycK P k).perm.symm q, !dirK P sg k ((cycK P k).perm.symm q)) := by
  rw [fwd_gridP]; exact step2_bwd _ _ q

lemma dart_cases (d : Dart (Cross P)) :
    d = fdart sg d.2 d.1.1 ∨ d = ((d.1.1, !dirK P sg d.2 d.1.1), d.2) := by
  obtain ⟨⟨q, b⟩, k⟩ := d
  rcases bool_cases b (dirK P sg k q) with rfl | rfl <;> simp [fdart]

lemma opp_fdart (k : Bool) (q : Cross P) :
    (gridP P sg).opp (fdart sg k q) =
      (((cycK P k).next q, !dirK P sg k ((cycK P k).next q)), k) := by
  rw [Grid.opp, fdart, fwd_dirK]; rfl

lemma opp_bdart (k : Bool) (q : Cross P) :
    (gridP P sg).opp ((q, !dirK P sg k q), k) = fdart sg k ((cycK P k).perm.symm q) := by
  rw [Grid.opp]; simp only [fwd_dirK', halfTurn, Bool.not_not]; rfl

lemma dart_cases' (d : Dart (Cross P)) :
    ∃ k q, d = fdart sg k q ∨ d = (gridP P sg).opp (fdart sg k q) := by
  rcases dart_cases (sg := sg) d with h | h
  · exact ⟨_, _, .inl h⟩
  · exact ⟨d.2, (cycK P d.2).perm.symm d.1.1, .inr (by rw [opp_fdart, next_perm_symm]; exact h)⟩

variable (P)

/-- The point at parameter `u` of the arc after `q` along axis `k`. -/
def arcPt (k : Bool) (q : Cross P) (u : ℝ) : S := P.curve ((cycK P k).lab q) ((cycK P k).arc q u)

variable {P}

lemma arcPt_zero (k : Bool) (q : Cross P) : arcPt P k q 0 = q.pt := by
  rw [arcPt, Cyc.arc_zero, cycK_curve]
lemma arcPt_one (k : Bool) (q : Cross P) : arcPt P k q 1 = ((cycK P k).next q).pt := by
  rw [arcPt, Cyc.arc_one, ← (cycK P k).lab_next q, cycK_curve]

lemma arcPt_cross {q r : Cross P} {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (h : arcPt P false q u = arcPt P true r v) : u = 0 ∧ v = 0 ∧ q = r := by
  let c : Cross P := ⟨q.a, r.b, _, _, h⟩
  have z : ∀ (k : Bool) (q : Cross P) {u : ℝ}, u ∈ Ico (0 : ℝ) 1 → (cycK P k).lab c = (cycK P k).lab q →
      (cycK P k).arc q u = (cycK P k).pos c → u = 0 ∧ q = c := fun k q u hu hl e =>
    ((cycK P k).arc_inj hl.symm hu ⟨le_rfl, one_pos⟩ (e.trans ((cycK P k).arc_zero c).symm)).symm
  obtain ⟨rfl, h1⟩ := z false q hu rfl rfl
  obtain ⟨rfl, h2⟩ := z true r hv rfl rfl
  exact ⟨rfl, rfl, h1.trans h2.symm⟩

lemma arcPt_inj {k l : Bool} {q r : Cross P} {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Ico (0 : ℝ) 1) (h : arcPt P k q u = arcPt P l r v) :
    (u = 0 ∧ v = 0 ∧ q = r) ∨ (k = l ∧ q = r ∧ u = v) := by
  have same : ∀ k, arcPt P k q u = arcPt P k r v → k = k ∧ q = r ∧ u = v := fun k h => by
    have hl : (cycK P k).lab q = (cycK P k).lab r := by
      by_contra hne
      exact disjoint_left.1 (P.disjoint _ _ hne (by cases k <;> rfl)) ⟨_, rfl⟩ ⟨_, h.symm⟩
    unfold arcPt at h
    rw [← hl] at h
    exact ⟨rfl, (cycK P k).arc_inj hl hu hv ((P.essential _).1 h)⟩
  cases k <;> cases l
  · exact .inr (same _ h)
  · exact .inl (arcPt_cross hu hv h)
  · obtain ⟨a, b, c⟩ := arcPt_cross hv hu h.symm; exact .inl ⟨b, a, c.symm⟩
  · exact .inr (same _ h)

variable (P sg)

/-- The edge of a dart of the crossing graph. -/
def cedge (d : Dart (Cross P)) (t : ℝ) : S :=
  if d.1.2 = dirK P sg d.2 d.1.1 then arcPt P d.2 d.1.1 t
  else arcPt P d.2 ((cycK P d.2).perm.symm d.1.1) (1 - t)

variable {P sg}

lemma cedge_f (k : Bool) (q : Cross P) : cedge P sg (fdart sg k q) = arcPt P k q := by
  funext t; simp [cedge, fdart]
lemma cedge_o (k : Bool) (q : Cross P) (t : ℝ) :
    cedge P sg ((gridP P sg).opp (fdart sg k q)) t = arcPt P k q (1 - t) := by
  rw [opp_fdart]; simp [cedge, perm_symm_next]

lemma cedge_zero (d : Dart (Cross P)) : cedge P sg d 0 = d.1.1.pt := by
  obtain ⟨k, q, rfl | rfl⟩ := dart_cases' (sg := sg) d
  · rw [cedge_f, arcPt_zero]; rfl
  · rw [cedge_o, sub_zero, arcPt_one, Grid.opp_fst]; simp [fdart, fwd_dirK]

lemma cedge_inner (d : Dart (Cross P)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ k q, ∃ u ∈ Ioo (0 : ℝ) 1, cedge P sg d t = arcPt P k q u ∧
      ((d = fdart sg k q ∧ t = u) ∨ (d = (gridP P sg).opp (fdart sg k q) ∧ t = 1 - u)) := by
  obtain ⟨k, q, rfl | rfl⟩ := dart_cases' (sg := sg) d
  · exact ⟨k, q, t, ht, by rw [cedge_f], .inl ⟨rfl, rfl⟩⟩
  · exact ⟨k, q, 1 - t, Growth.one_sub_mem' ht, cedge_o k q t, .inr ⟨rfl, by ring⟩⟩

lemma cedge_eq_pt {d : Dart (Cross P)} {t : ℝ} {c : Cross P} (ht : t ∈ Ico (0 : ℝ) 1)
    (h : cedge P sg d t = c.pt) : t = 0 ∧ d.1.1 = c := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [cedge_zero] at h; exact ⟨rfl, Cross.pt_injective h⟩
  obtain ⟨k, q, u, hu, e, -⟩ := cedge_inner d ⟨h0, ht.2⟩
  rw [e, ← arcPt_zero false] at h
  rcases arcPt_inj (Ioo_subset_Ico_self hu) ⟨le_rfl, one_pos⟩ h with h | h
  · exact absurd h.1 hu.1.ne'
  · exact absurd h.2.2 hu.1.ne'

variable (P sg) in
/-- The graph drawn by the curves of `P`. -/
def drawn : Drawing (gridP P sg) S where
  edge := cedge P sg
  cont d := by
    unfold cedge arcPt; split_ifs <;> fun_prop
  opp d t _ := by
    obtain ⟨k, q, rfl | rfl⟩ := dart_cases' (sg := sg) d
    · rw [cedge_o, cedge_f]
    · rw [Grid.opp_opp, cedge_o, cedge_f, sub_sub_cancel]
  vert d e h := by rw [cedge_zero, cedge_zero, h]
  inj d e s hs t ht h := by
    rcases hs.1.eq_or_lt with rfl | hs0
    · obtain ⟨rfl, h'⟩ := cedge_eq_pt ht (h.symm.trans (cedge_zero d))
      exact .inl ⟨rfl, rfl, h'.symm⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact absurd (cedge_eq_pt hs (h.trans (cedge_zero e))).1 hs0.ne'
    obtain ⟨k, q, u, hu, e1, c1⟩ := cedge_inner (sg := sg) d ⟨hs0, hs.2⟩
    obtain ⟨l, r, v, hv, e2, c2⟩ := cedge_inner (sg := sg) e ⟨ht0, ht.2⟩
    rw [e1, e2] at h
    rcases arcPt_inj (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self hv) h with h | ⟨rfl, rfl, rfl⟩
    · exact absurd h.1 hu.1.ne'
    right
    rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inr ⟨(Grid.opp_opp _ _).symm, by ring⟩
    · exact .inl ⟨rfl, by linarith⟩

/-- Move a drawing along an equality of grids. -/
def Drawing.cast {Q X : Type} [TopologicalSpace X] {Γ Γ' : Grid Q} (h : Γ = Γ')
    (D : Drawing Γ X) : Drawing Γ' X := h ▸ D

lemma Drawing.cast_edge {Q X : Type} [TopologicalSpace X] {Γ Γ' : Grid Q} (h : Γ = Γ')
    (D : Drawing Γ X) : (D.cast h).edge = D.edge := by subst h; rfl

lemma fwd_gluing (h : Good P sg) (k : Bool) :
    fwd (gluing P h) k = lift2 (cycK P k).perm (dirK P sg k) := by
  rw [← fwd_gridP]; cases k <;> rfl

lemma zpow_lift2 {Q : Type} (σ : Equiv.Perm Q) (d : Q → Bool) (n : ℤ) (q : Q) :
    (lift2 σ d ^ n) (q, d q) = ((σ ^ n) q, d ((σ ^ n) q)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_succ_apply, ih, zpow_succ_apply]; exact step2_fwd _ _ _
  | pred n ih =>
    apply (lift2 σ d).injective
    rw [← zpow_succ_apply, sub_add_cancel, ih, NormalForm.lift2_apply, step2_fwd]
    have := zpow_succ_apply σ (-(n : ℤ) - 1) q
    rw [sub_add_cancel] at this
    rw [← this]

lemma per_lift2 {Q : Type} (σ : Equiv.Perm Q) (d : Q → Bool) (q : Q) :
    minimalPeriod (lift2 σ d) (q, d q) = minimalPeriod σ q := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun n => ?_
  simp only [IsPeriodicPt, IsFixedPt, NormalForm.lift2_iter, Prod.mk.injEq]
  exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩

/-- A filling of the faces of the crossing graph realizes the filling pair. -/
theorem realize_of_fill (h : Good P sg)
    (F : Fill ((drawn P sg).cast (gridOf_gluing h).symm))
    (hc : ∀ q : Cross P, Covered S q.pt) :
    ∃ R : HalfRealization (gluing P h) S, (gluing P h).inter = P.inter ∧
      ∀ v, SameClass (P.curve v) (Growth.core R v) := by
  have hE := (drawn P sg).cast_edge (gridOf_gluing h).symm
  have hc' : ∀ q, Covered S (((drawn P sg).cast (gridOf_gluing h).symm).edge ((q, false), false) 0) :=
    fun q => by rw [hE]; exact (congrArg (Covered S) (cedge_zero (sg := sg) ((q, false), false))).mpr (hc q)
  refine ⟨F.realize hc', NormalForm.gluing_inter P h, fun v => ?_⟩
  obtain ⟨⟨q, b⟩, hq⟩ := Growth.exists_lab (G := gluing P h) v
  generalize hk : Growth.ax v = k at hq
  have hlab : ∀ k q, (cycK P k).lab q = Growth.lab (gluing P h) k q := fun k q => by
    cases k <;> rfl
  obtain ⟨ρ, hρ, hρM, hρe⟩ := exists_unroll (cycK P k) q
  have hper : per' (gluing P h) k (q, dirK P sg k q) = minimalPeriod (cycK P k).perm q := by
    rw [per', fwd_gluing, per_lift2]
  refine sameClass_core _ (x := (q, dirK P sg k q)) (by rw [hk]; exact hq)
    (ρ := fun t => ρ (t - crep ((cycK P k).pos q)) + 1 / 2) (by fun_prop) (fun t => ?_) fun t => ?_
  · rw [hk, hper, add_sub_right_comm, hρM]; ring
  · obtain ⟨n, u, hu, e1, e2⟩ := hρe (t - crep ((cycK P k).pos q))
    rw [add_sub_cancel] at e2
    rw [hk, e1, add_right_comm, F.dev_edge _ _ _ _ hu, hE, fwd_gluing, zpow_lift2]
    change _ = cedge P sg (fdart sg k _) u
    have := Growth.lab_zpow (G := gluing P h) k n (q, dirK P sg k q)
    rw [fwd_gluing, zpow_lift2] at this
    rw [cedge_f, arcPt, ← e2, hlab, ← hq]
    exact congrArg (fun v => P.curve v _) this.symm

end
end Fried.Invariance
