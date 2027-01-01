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

public import CriticalFPP.Peierls

/-!
# Lower bounds on connection probabilities

The one-arm probability at criticality is at least `c n^(-(d-1)/2)`, and the two-point
function has a polynomial lower bound.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section ArmB
variable {d : ℕ}

lemma one_arm {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (m : ℕ) (h : 1 ≤ phi d p (2 * m + 1)) :
    1 ≤ (2 * d * (2 * (2 * m + 1) + 1) ^ (d - 1) : ℕ) * u d p m ^ 2 := by
  refine h.trans ((mul_le_of_le_one_left (sum_nonneg fun _ _ => Pb_nonneg _ _) hp.2).trans ?_)
  refine (sum_le_card_nsmul _ _ (u d p m ^ 2) fun q hq => ?_).trans ?_
  · rw [sq, u]; nth_rw 2 [← Pb_arm_tr hp q.1 m]; rw [ ← Pb_indep hp (Arm.loc 0 m) (Arm.loc q.1 m)]
    · refine Pb_mono p fun ω hc => ⟨Arm.of_rch hc ?_, Arm.of_rch (Rch.symm hc) ?_⟩
      · rw [sub_zero, (exit_coord hq).1]; omega
      · rw [supNorm_sub_comm, sub_zero, (exit_coord hq).1]; omega
    · refine edgesIn_disj (disjoint_left.2 fun w h1 h2 => ?_)
      rw [mem_bx0] at h1; rw [mem_bx] at h2
      have := supNorm_tri q.1 w 0
      rw [sub_zero, sub_zero, supNorm_sub_comm q.1, (exit_coord hq).1] at this; omega
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_exits d _) (sq_nonneg _)

/-! ### General isometries -/

def isoF (e : Fin d ≃ Fin d) (ε : Fin d → Bool) (c x : Site d) : Site d :=
  fun k => c k + sg (ε k) * x (e k)

lemma isoF_diff (e : Fin d ≃ Fin d) (ε : Fin d → Bool) (c x y : Site d) (k : Fin d) :
    (isoF e ε c x k - isoF e ε c y k).natAbs = (x (e k) - y (e k)).natAbs := by
  unfold isoF sg; split_ifs <;> omega

def iso (e : Fin d ≃ Fin d) (ε : Fin d → Bool) (c : Site d) : Iso d where
  f := ⟨isoF e ε c, fun y j => sg (ε (e.symm j)) * (y (e.symm j) - c (e.symm j)),
    fun x => by funext j; simp only [isoF, Equiv.apply_symm_apply, sg]; split_ifs <;> ring,
    fun y => by funext k; simp only [isoF, Equiv.symm_apply_apply, sg]; split_ifs <;> ring⟩
  adj x y := by
    simp only [Equiv.coe_fn_mk, Adj, isoF_diff]
    rw [Equiv.sum_comp e fun i => (x i - y i).natAbs]
  nrm x y := by
    refine eq_of_forall_ge_iff fun n => ?_
    simp only [supNorm_le, Pi.sub_apply, Equiv.coe_fn_mk, isoF_diff]
    exact e.forall_congr_right (q := fun i => (x i - y i).natAbs ≤ n)

lemma iso_apply (e : Fin d ≃ Fin d) (ε : Fin d → Bool) (c x : Site d) (k : Fin d) :
    (iso e ε c).f x k = c k + sg (ε k) * x (e k) := rfl

/-! ### Chaining connections -/

/-- The origin is joined to `x` inside some finite set with probability at least `r`. -/
def Good (p : ℝ) (x : Site d) (r : ℝ) : Prop := ∃ U : Finset (Site d), r ≤ Pb p (Cn U 0 x)

lemma Good.mono {p r r' : ℝ} {x : Site d} (h : Good p x r) (hr : r' ≤ r) : Good p x r' :=
  let ⟨U, hU⟩ := h; ⟨U, hr.trans hU⟩

lemma good_zero (p : ℝ) : Good p (0 : Site d) 1 :=
  ⟨∅, by rw [Pb_congr p (f := Cn ∅ 0 0) (g := fun _ => True) fun _ => iff_true_intro ReflTransGen.refl]; simp [Pb]⟩

lemma Pb_cn_iso' {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (σ : Iso d) (U : Finset (Site d)) (x y : Site d) :
    Pb p (Cn (U.image σ.f) (σ.f x) (σ.f y)) = Pb p (Cn U x y) := by
  rw [← Pb_map hp σ.edge_inj (Cn.loc _ x y)]
  exact Pb_congr p fun ω => by rw [Cn, Cn, σ.rch_iff, coe_image]

lemma chain {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (U U' : Finset (Site d)) (x y z : Site d) :
    Pb p (Cn U x y) * Pb p (Cn U' y z) ≤ Pb p (Cn (U ∪ U') x z) := by
  have h1 : U ⊆ U ∪ U' := subset_union_left
  have h2 : U' ⊆ U ∪ U' := subset_union_right
  exact (mul_le_mul (Pb_mono p fun _ => Cn.mono h1) (Pb_mono p fun _ => Cn.mono h2)
    (Pb_nonneg _ _) (Pb_nonneg _ _)).trans ((Pb_harris hp (Cn.loc _ x y) (Cn.loc _ y z)
      (Cn.incr _ _ _) (Cn.incr _ _ _)).trans (Pb_mono p fun _ h => Rch.trans h.1 h.2))

lemma Good.add {p r s : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {x y : Site d} (hx : Good p x r)
    (hy : Good p y s) (hs : 0 ≤ s) : Good p (x + y) (r * s) := by
  obtain ⟨U, hU⟩ := hx
  obtain ⟨U', hU'⟩ := hy
  have := Pb_cn_iso' hp (tr x) U' 0 y
  simp only [tr_apply, zero_add] at this
  rw [add_comm x y]
  rw [← this] at hU'
  exact ⟨_, (mul_le_mul hU hU' hs (Pb_nonneg _ _)).trans (chain hp _ _ _ _ _)⟩

lemma Good.iso {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {x : Site d} (σ : Iso d) (h0 : σ.f 0 = 0)
    (hx : Good p x r) : Good p (σ.f x) r := by
  obtain ⟨U, hU⟩ := hx
  have := Pb_cn_iso' hp σ U 0 x
  rw [h0] at this
  exact ⟨_, hU.trans this.ge⟩

/-- `k` steps in direction `a`. -/
def ax (a : Dir d) (k : ℤ) : Site d := fun i => if i = a.1 then sg a.2 * k else 0

lemma ax_add (a : Dir d) (k l : ℤ) : ax a k + ax a l = ax a (k + l) := by
  funext i; simp only [ax, Pi.add_apply]; split_ifs <;> ring

lemma good_mv {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (a : Dir d) : Good p (ax a 1) p := by
  have : ax a 1 = mv 0 a := by funext i; simp [ax, mv]
  rw [this]
  refine ⟨{0, mv 0 a}, (Pb_one hp (E1 0 a)).ge.trans (Pb_mono p fun ω h => ?_)⟩
  exact Rch.single (adj_mv 0 a) ⟨by simp, by simp⟩ h

lemma good_even {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {m : ℕ} (h : 1 ≤ phi d p m) :
    ∃ a : Dir d, Good p (ax a (m + m)) ((1 / (2 * d * (2 * m + 1) ^ (d - 1) : ℕ)) ^ 2) := by
  set K : ℝ := ((2 * d * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ)
  have hne : (exits d m).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he; simp [phi, he] at h; linarith
  obtain ⟨q, hq, hmax⟩ := exists_max_image _ (fun q => Pb p (Cn (bx 0 m) 0 q.1)) hne
  have hK : (exits d m).card ≤ K := Nat.cast_le.2 (card_exits d m)
  have hK0 : 0 < K := lt_of_lt_of_le (Nat.cast_pos.2 hne.card_pos) hK
  have hq1 : 1 / K ≤ Pb p (Cn (bx 0 m) 0 q.1) := by
    rw [div_le_iff₀' hK0]
    refine h.trans ((mul_le_of_le_one_left (sum_nonneg fun _ _ => Pb_nonneg _ _) hp.2).trans ?_)
    refine (sum_le_card_nsmul _ _ _ hmax).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hK (Pb_nonneg _ _)
  have hc := (exit_coord hq).2
  let σ := iso (Equiv.refl _) (fun k => decide (k ≠ q.2.1)) (ax q.2 (m + m))
  have e1 : σ.f q.1 = q.1 := by
    funext k; rw [iso_apply]; by_cases hk : k = q.2.1
    · subst hk; simp [ax, hc, sg]; split_ifs <;> ring
    · simp [ax, hk, sg]
  have e2 : σ.f 0 = ax q.2 (m + m) := by funext k; simp [σ, iso_apply]
  have := Pb_cn_iso' hp σ (bx 0 m) 0 q.1
  rw [e1, e2, Pb_congr p (f := Cn _ (ax q.2 (m + m)) q.1) (g := Cn _ q.1 (ax q.2 (m + m)))
    fun _ => ⟨Rch.symm, Rch.symm⟩] at this
  rw [sq]
  exact ⟨q.2, _, (mul_le_mul hq1 (hq1.trans this.ge) (by positivity) (Pb_nonneg _ _)).trans
    (chain hp _ _ _ _ _)⟩

end ArmB
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Two
variable {d : ℕ}

lemma Good.rot {p r : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {a : Dir d} (b : Dir d) {k : ℤ}
    (h : Good p (ax a k) r) : Good p (ax b k) r := by
  let σ := Proof.iso (Equiv.swap b.1 a.1) (fun _ => a.2 == b.2) 0
  have := h.iso hp σ (by funext i; simp [σ, iso_apply])
  convert this using 1
  funext i
  rw [iso_apply]
  by_cases hi : i = b.1
  · subst hi
    obtain ⟨_, s⟩ := a; obtain ⟨_, t⟩ := b
    cases s <;> cases t <;> simp [ax, sg]
  · have : Equiv.swap b.1 a.1 i ≠ a.1 := fun e => hi (by
      rw [Equiv.swap_apply_eq_iff] at e; simpa using e)
    simp [ax, hi, this]

/-- A crude bound for the number of exits. -/
def KK (d n : ℕ) : ℝ := 2 * d * (3 * n) ^ d

lemma K_le (hd : 2 ≤ d) {m n : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) :
    ((2 * d * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ) ≤ KK d n := by
  unfold KK; exact_mod_cast Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)))

lemma one_le_KK (hd : 2 ≤ d) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ KK d n := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))

lemma good_ax (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hφ : ∀ n, 1 ≤ phi d p n) {n j : ℕ}
    (hn : 1 ≤ n) (hj : j ≤ n) (b : Dir d) : Good p (ax b j) (p * (1 / KK d n) ^ 2) := by
  have hK := one_le_KK hd hn
  obtain ⟨a, ha⟩ := good_even hp (hφ (j / 2))
  have hK0 : (0 : ℝ) < ((2 * d * (2 * (j / 2) + 1) ^ (d - 1) : ℕ) : ℝ) := by
    have : 0 < d := by omega
    positivity
  have h1 : Good p (ax b ((j / 2 : ℕ) + (j / 2 : ℕ))) ((1 / KK d n) ^ 2) :=
    (ha.rot hp b).mono (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le hK0 (K_le hd (by omega) hn)) 2)
  rw [mul_comm]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [show (j : ℤ) = (j / 2 : ℕ) + (j / 2 : ℕ) by omega]
    exact h1.mono (mul_le_of_le_one_right (by positivity) hp.2)
  · rw [show (j : ℤ) = (j / 2 : ℕ) + (j / 2 : ℕ) + 1 by omega, ← ax_add]
    exact h1.add hp (good_mv hp b) hp.1

lemma good_all (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hφ : ∀ n, 1 ≤ phi d p n) {n : ℕ}
    (hn : 1 ≤ n) {x : Site d} (hx : supNorm x ≤ n) :
    Good p x ((p * (1 / KK d n) ^ 2) ^ d) := by
  have := hp.1
  suffices ∀ s : Finset (Fin d), Good p (fun i => if i ∈ s then x i else 0)
      ((p * (1 / KK d n) ^ 2) ^ s.card) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [card_empty, pow_zero]; exact good_zero (d := d) p
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ]
    have := ih.add hp (good_ax hd hp hφ hn (supNorm_le.1 hx i) (i, decide (0 ≤ x i)))
      (by positivity)
    convert this using 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [ax, hi, sg, abs_eq_max_neg]; split_ifs <;> omega
    · simp [ax, hk]

end Two
end
end CriticalFPP.Proof

