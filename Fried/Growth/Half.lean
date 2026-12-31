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

public import Fried.HalfModel
public import Fried.Growth.Graph

/-! Combinatorics of gluings with half turns and descent of maps from their realizations.
The axis `d = false` is horizontal, `d = true` vertical: in the frame of axis `true` the
coordinates are exchanged, so that every construction along rows serves columns too. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function

noncomputable section

/-- An oriented cell. -/
abbrev Fr (Q : Type) := Q × Bool

@[simp] lemma halfTurn_halfTurn {Q : Type} (x : Fr Q) : halfTurn (halfTurn x) = x := by
  simp [halfTurn]
@[simp] lemma halfTurn_fst {Q : Type} (x : Fr Q) : (halfTurn x).1 = x.1 := rfl
@[simp] lemma halfTurn_ne {Q : Type} (x : Fr Q) : halfTurn x ≠ x := by
  obtain ⟨q, b⟩ := x; simp [halfTurn]
@[simp] lemma turnPt_turnPt (p : Plane) : turnPt (turnPt p) = p := by simp [turnPt]

lemma mem_sq {p : Plane} : p ∈ unitSq ↔ p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := Iff.rfl
lemma one_sub_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩
lemma one_sub_mem' {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩
lemma turnPt_mem {p : Plane} (h : p ∈ unitSq) : turnPt p ∈ unitSq :=
  ⟨one_sub_mem h.1, one_sub_mem h.2⟩
lemma sq_sub {p : Plane} (h : p ∈ openSq) : p ∈ unitSq :=
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
lemma half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
lemma half_mem' : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

/-- Exchange coordinates when `d`. -/
def sw (d : Bool) (p : Plane) : Plane := if d then p.swap else p
@[simp] lemma sw_false (p : Plane) : sw false p = p := rfl
@[simp] lemma sw_true (p : Plane) : sw true p = p.swap := rfl
@[simp] lemma sw_sw (d : Bool) (p : Plane) : sw d (sw d p) = p := by cases d <;> rfl
lemma sw_mem {d : Bool} {p : Plane} : sw d p ∈ unitSq ↔ p ∈ unitSq := by
  cases d; exacts [Iff.rfl, and_comm]
lemma sw_mem' {d : Bool} {p : Plane} : sw d p ∈ openSq ↔ p ∈ openSq := by
  cases d; exacts [Iff.rfl, and_comm]
lemma sw_turnPt (d : Bool) (p : Plane) : sw d (turnPt p) = turnPt (sw d p) := by cases d <;> rfl
@[fun_prop] lemma continuous_sw (d : Bool) : Continuous (sw d) := by
  cases d; exacts [continuous_id, continuous_swap]

/-- Clamp to the unit square. -/
def clp (p : Plane) : Plane := (cl p.1, cl p.2)
@[fun_prop] lemma continuous_clp : Continuous clp := by unfold clp; fun_prop
lemma clp_mem (p : Plane) : clp p ∈ unitSq := ⟨cl_mem _, cl_mem _⟩
lemma clp_eq {p : Plane} (h : p ∈ unitSq) : clp p = p := Prod.ext (cl_eq h.1) (cl_eq h.2)

variable {A B Q : Type}

/-! ### Combinatorics -/

section Comb
variable (G : HalfGluing A B Q)

/-- The next cell along axis `d`. -/
def fwd : Bool → Equiv.Perm (Fr Q)
  | false => G.right
  | true => G.up

/-- The label of the cylinder along axis `d`. -/
def lab : Bool → Q → A ⊕ B
  | false, q => .inl (G.row q)
  | true, q => .inr (G.col q)

variable {G}

lemma fwd_turn (d : Bool) (x : Fr Q) : fwd G d (halfTurn x) = halfTurn ((fwd G d).symm x) := by
  cases d; exacts [G.right_turn x, G.up_turn x]
lemma bwd_turn (d : Bool) (x : Fr Q) : (fwd G d).symm (halfTurn x) = halfTurn (fwd G d x) := by
  rw [Equiv.symm_apply_eq, fwd_turn, Equiv.symm_apply_apply]
lemma fwd_ne (d : Bool) (x : Fr Q) : fwd G d x ≠ halfTurn x := by
  cases d; exacts [G.right_ne x, G.up_ne x]

lemma cyc_iff (d : Bool) (x y : Fr Q) :
    ((fwd G d).SameCycle x y ∨ (fwd G d).SameCycle (halfTurn x) y) ↔ lab G d x.1 = lab G d y.1 := by
  cases d
  · simpa [fwd, lab] using G.sameCycle_right x y
  · simpa [fwd, lab] using G.sameCycle_up x y

@[simp] lemma lab_fwd (d : Bool) (x : Fr Q) : lab G d (fwd G d x).1 = lab G d x.1 :=
  ((cyc_iff d x _).1 (.inl (Equiv.Perm.sameCycle_apply_right.2 .rfl))).symm
@[simp] lemma lab_bwd (d : Bool) (x : Fr Q) : lab G d ((fwd G d).symm x).1 = lab G d x.1 := by
  rw [← lab_fwd d ((fwd G d).symm x), Equiv.apply_symm_apply]

lemma zpow_succ_apply {α : Type} (f : Equiv.Perm α) (k : ℤ) (x : α) : (f ^ (k + 1)) x = f ((f ^ k) x) := by
  rw [add_comm, zpow_add, zpow_one]; rfl

lemma zpow_add_apply {α : Type} (f : Equiv.Perm α) (k l : ℤ) (x : α) :
    (f ^ (k + l)) x = (f ^ k) ((f ^ l) x) := by rw [zpow_add]; rfl

lemma zpow_turn (d : Bool) (k : ℤ) (x : Fr Q) :
    (fwd G d ^ k) (halfTurn x) = halfTurn ((fwd G d ^ (-k)) x) := by
  have down : ∀ k : ℤ, (fwd G d ^ (-k)) x = fwd G d ((fwd G d ^ (-(k + 1))) x) := fun k => by
    rw [← zpow_succ_apply]; congr 2; ring
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_succ_apply, ih, fwd_turn, down k, Equiv.symm_apply_apply]
  | pred k ih =>
    apply (fwd G d).injective
    have := down (-(k : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← zpow_succ_apply, sub_add_cancel, ih, fwd_turn, this, Equiv.symm_apply_apply]

@[simp] lemma lab_zpow (d : Bool) (k : ℤ) (x : Fr Q) : lab G d ((fwd G d ^ k) x).1 = lab G d x.1 :=
  ((cyc_iff d x _).1 (.inl ⟨k, rfl⟩)).symm

lemma not_sameCycle_turn (d : Bool) (x : Fr Q) : ¬ (fwd G d).SameCycle x (halfTurn x) := by
  have := G.finite
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  clear h
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  rcases n with _ | _ | n
  · exact halfTurn_ne x hn.symm
  · exact fwd_ne d x hn
  · refine ih n (by omega) (fwd G d x) ?_
    rw [← bwd_turn, ← hn, iterate_succ_apply', Equiv.symm_apply_apply, iterate_succ_apply]

/-- The length of the cylinder through `x`. -/
def per' (G : HalfGluing A B Q) (d : Bool) (x : Fr Q) : ℕ := minimalPeriod (fwd G d) x

lemma per'_pos (d : Bool) (x : Fr Q) : 0 < per' G d x :=
  have := G.finite
  minimalPeriod_pos_of_mem_periodicPts ((fwd G d).injective.mem_periodicPts x)

lemma iterate_per' (d : Bool) (x : Fr Q) : (fwd G d)^[per' G d x] x = x :=
  iterate_minimalPeriod

lemma zpow_nat_apply {α : Type} (f : Equiv.Perm α) (n : ℕ) (x : α) : (f ^ (n : ℤ)) x = f^[n] x := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]

lemma zpow_mul_per' (d : Bool) (x : Fr Q) (m : ℤ) : (fwd G d ^ (per' G d x * m)) x = x := by
  have h : (fwd G d ^ (per' G d x : ℤ)) x = x := by rw [zpow_nat_apply, iterate_per']
  rw [zpow_mul]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h m

lemma zpow_eq_self_iff (d : Bool) (x : Fr Q) (k : ℤ) :
    (fwd G d ^ k) x = x ↔ (per' G d x : ℤ) ∣ k := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => by rw [hm, zpow_mul_per']⟩
  have hp : (0 : ℤ) < per' G d x := by exact_mod_cast per'_pos d x
  have e := Int.emod_add_mul_ediv k (per' G d x)
  have h0 := Int.emod_nonneg k hp.ne'
  have h1 := Int.emod_lt_of_pos k hp
  rw [← e, zpow_add_apply, zpow_mul_per'] at h
  rw [Int.dvd_iff_emod_eq_zero]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hr] at h h1 ⊢
  rw [zpow_nat_apply] at h
  by_contra hr0
  exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := fwd G d) (x := x) (n := r)
    (by omega) (by unfold per' at h1; omega) h

lemma per'_eq_of_sameCycle {d : Bool} {x y : Fr Q} (h : (fwd G d).SameCycle x y) :
    per' G d x = per' G d y := by
  have := G.finite
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [per', per', Equiv.Perm.coe_pow,
    minimalPeriod_apply_iterate ((fwd G d).injective.mem_periodicPts x)]

lemma per'_turn (d : Bool) (x : Fr Q) : per' G d (halfTurn x) = per' G d x := by
  apply Nat.dvd_antisymm <;> rw [← Int.natCast_dvd_natCast, ← zpow_eq_self_iff]
  · rw [zpow_turn, (zpow_eq_self_iff d x _).2 (dvd_neg.2 dvd_rfl)]
  · have := (zpow_eq_self_iff d (halfTurn x) (-(per' G d (halfTurn x)))).2 (dvd_neg.2 dvd_rfl)
    rw [zpow_turn, neg_neg] at this
    simpa using congrArg halfTurn this

lemma per'_eq_of_lab {d : Bool} {x y : Fr Q} (h : lab G d x.1 = lab G d y.1) :
    per' G d x = per' G d y := by
  rcases (cyc_iff d x y).2 h with h | h
  · exact per'_eq_of_sameCycle h
  · rw [← per'_turn d x, per'_eq_of_sameCycle h]

lemma label_iff (d : Bool) (x : Fr Q) (q : Q) : G.label (lab G d x.1) q ↔ lab G d q = lab G d x.1 := by
  cases d <;> simp [lab, HalfGluing.label]

/-- The cells along one period. -/
lemma iterate_inj (d : Bool) (x : Fr Q) {i j : ℕ} (hi : i < per' G d x) (hj : j < per' G d x)
    (h : ((fwd G d)^[i] x).1 = ((fwd G d)^[j] x).1) : i = j := by
  have hc : ∀ i : ℕ, (fwd G d).SameCycle x ((fwd G d)^[i] x) := fun i =>
    ⟨i, zpow_nat_apply _ _ _⟩
  generalize ha : (fwd G d)^[i] x = a at h
  generalize hb : (fwd G d)^[j] x = b at h
  have hab : a = b := by
    have h1 := hc i; have h2 := hc j
    rw [ha] at h1; rw [hb] at h2
    obtain ⟨q, s⟩ := a; obtain ⟨q', t⟩ := b
    simp only at h
    subst h
    by_contra hne
    have : (q, t) = halfTurn (q, s) := by cases s <;> cases t <;> simp_all [halfTurn]
    exact not_sameCycle_turn d (q, s) (this ▸ h1.symm.trans h2)
  subst hab
  exact iterate_injOn_Iio_minimalPeriod hi hj (ha.trans hb.symm)

lemma exists_iterate {d : Bool} {x : Fr Q} {q : Q} (h : lab G d q = lab G d x.1) :
    ∃ i < per' G d x, ((fwd G d)^[i] x).1 = q := by
  have := G.finite
  have key : ∀ y : Fr Q, (fwd G d).SameCycle x y → ∃ i < per' G d x, (fwd G d)^[i] x = y := by
    rintro y h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n % per' G d x, Nat.mod_lt _ (per'_pos d x), by
      rw [per', iterate_mod_minimalPeriod_eq, Equiv.Perm.coe_pow]⟩
  rcases (cyc_iff d (q, false) x).2 h with h | h
  · obtain ⟨i, hi, e⟩ := key _ h.symm; exact ⟨i, hi, by rw [e]⟩
  · obtain ⟨i, hi, e⟩ := key _ h.symm; exact ⟨i, hi, by rw [e]; rfl⟩

lemma len_lab (d : Bool) (x : Fr Q) : G.len (lab G d x.1) = per' G d x := by
  rw [HalfGluing.len, ← Nat.card_fin (per' G d x)]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨((fwd G d)^[i] x).1, ?_⟩) ⟨?_, ?_⟩)
  · rw [label_iff, ← zpow_nat_apply, lab_zpow]
  · intro i j h; exact Fin.ext (iterate_inj d x i.2 j.2 (congrArg Subtype.val h))
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, e⟩ := exists_iterate ((label_iff d x q).1 hq)
    exact ⟨⟨i, hi⟩, Subtype.ext e⟩

end Comb
end
end Fried.Growth
