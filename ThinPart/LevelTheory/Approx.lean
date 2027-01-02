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

public import ThinPart.LevelTheory.ExpIndex

@[expose] public section

set_option linter.all false

/-!
# Recognizing exponentials by successive approximation

If every discrepancy `g exp(-y) - 1` of depth `t` agrees with an element `w` of the Lie lattice
up to depth `t + 1`, then `g` is congruent to an exponential. This is the mechanism behind the
index bound of Lemma 6.3 and the identification of `Q j` with congruence subgroups in Lemma 6.2.
-/

namespace LevelTheory

open EC EC.Filt Finset

noncomputable section

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [Algebra ℚ A]

omit [Algebra F A] in
theorem dpow_mem {V : Filt A} {z : A} (hz : z ∈ V.F 2) (i : ℕ) : dpow z i ∈ V.F i := by
  cases i with
  | zero => simpa [dpow] using V.one_mem
  | succ i => exact fact_div_mem (i := i) (V.le (V.pow_mem hz (i + 1)) (by push_cast; omega))

omit [Algebra F A] in
theorem radp_mem {V : Filt A} {z w : A} (hz : z ∈ V.F 2) (hw : w ∈ V.F 0) (j : ℕ) :
    radp z j w ∈ V.F j := by
  have key : ∀ j : ℕ, rad z j w ∈ V.F (2 * j) := fun j => by
    induction j with
    | zero => simpa [rad] using hw
    | succ j ih =>
      rw [rad]
      exact sub_mem (V.mul' ih hz (by push_cast; omega)) (V.mul' hz ih (by push_cast; omega))
  cases j with
  | zero => simpa [radp, rad] using hw
  | succ j => exact fact_div_mem (i := j) (V.le (key (j + 1)) (by push_cast; omega))

omit [Algebra F A] [Algebra ℚ A] in
theorem sum_tri (f : ℕ → ℕ → A) (N : ℕ) :
    ∑ n ∈ range N, ∑ j ∈ range (n + 1), f (n - j) j =
      ∑ i ∈ range N, ∑ j ∈ range (N - i), f i j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1 - i), f i j =
        ∑ i ∈ range N, (∑ j ∈ range (N - i), f i j + f i (N - i)) + f N 0 := by
      rw [sum_range_succ, Nat.add_sub_cancel_left, sum_range_one]
      congr 1
      exact sum_congr rfl fun i hi => by
        rw [show N + 1 - i = N - i + 1 by have := mem_range.1 hi; omega, sum_range_succ]
    have e' : ∑ j ∈ range (N + 1), f (N - j) j = ∑ i ∈ range N, f i (N - i) + f N 0 := by
      rw [sum_range_succ', ← sum_range_reflect]
      congr 1
      · exact sum_congr rfl fun i hi => by
          have := mem_range.1 hi
          congr 1 <;> omega
    rw [sum_range_succ, ih, e, e', sum_add_distrib, add_assoc]

omit [Algebra F A] in
/-- `w exp z ≡ exp z · ∑ (-ad z)^j w / j!` modulo `F K`. -/
theorem mul_texp_approx {V : Filt A} (K : ℕ) {z w : A} (hz : z ∈ V.F 2) (hw : w ∈ V.F 0) :
    texp K z * (∑ j ∈ range (K + 1), radp z j w) - w * texp K z ∈ V.F K := by
  have h1 : w * texp K z = ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1 - i),
      dpow z i * radp z j w := by
    rw [texp, mul_sum]
    simp only [mul_dpow_eq, conv]
    exact sum_tri (fun i j => dpow z i * radp z j w) _
  rw [h1, texp, sum_mul, ← sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  have hi := mem_range.1 hi
  rw [mul_sum, ← sum_range_add_sum_Ico _ (Nat.sub_le (K + 1) i), add_sub_cancel_left]
  refine sum_mem fun j hj => V.mul' (dpow_mem hz i) (radp_mem hz hw j) ?_
  have := mem_Ico.1 hj; omega

omit [Algebra F A] in
theorem texp_sub_texp {V : Filt A} {K K' : ℕ} (hK : K ≤ K') {z : A} (hz : z ∈ V.F 2) :
    texp K' z - texp K z ∈ V.F K := by
  rw [texp, texp, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hK), add_sub_cancel_left]
  exact sum_mem fun i hi => V.le (dpow_mem hz i) (by have := (mem_Ico.1 hi).1; omega)

omit [Algebra F A] in
/-- The discrepancy `g exp(-y) - 1`. -/
def disc (K : ℕ) (g y : A) : A := g * texp K (-y) - 1

omit [Algebra F A] in
/-- Successive approximation. Let `L` be a set of elements of depth at least `2`, containing
`0` and closed under the Baker–Campbell–Hausdorff product. Suppose `g ≡ 1` modulo `F a` and
that every discrepancy of depth `t ∈ [a, T)` agrees modulo `F (t + 1)` with some `w ∈ L` of
depth at least `t - ℓ`. Then `g` is congruent modulo `F T` to the exponential of an element
of `L`. -/
theorem exists_approx {V : Filt A} {K : ℕ} (hK : 2 ≤ K) {L : Set A} (h0 : (0 : A) ∈ L)
    (hL : ∀ y ∈ L, y ∈ V.F 2) (hmul : ∀ w ∈ L, ∀ y ∈ L, lmul K w y ∈ L) {a ℓ T : ℤ}
    (ha : 2 * ℓ + 2 ≤ a) (hℓ : 0 ≤ ℓ) (hT : T ≤ K) {g : A} (hg : g - 1 ∈ V.F a)
    (hstep : ∀ t : ℤ, a ≤ t → t < T → ∀ y ∈ L, disc K g y ∈ V.F t →
      ∃ w ∈ L, w ∈ V.F (t - ℓ) ∧ disc K g y - w ∈ V.F (t + 1)) :
    ∃ y ∈ L, g - texp K y ∈ V.F T := by
  have hg0 : g ∈ V.F 0 := mem0 (V.le hg (by omega))
  have key : ∀ m : ℕ, ∃ y ∈ L, disc K g y ∈ V.F (min T (a + m)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, h0, by simpa [disc, texp_zero] using V.le hg (j := min T (a + (0 : ℕ))) (by omega)⟩
    | succ m ih =>
      obtain ⟨y, hy, hd⟩ := ih
      by_cases hT' : T ≤ a + m
      · exact ⟨y, hy, V.le hd (by push_cast; omega)⟩
      rw [min_eq_right (by omega)] at hd
      obtain ⟨w, hw, hwd, hdiff⟩ := hstep (a + m) (by omega) (by omega) y hy hd
      refine ⟨lmul K w y, hmul w hw y hy, V.le (i := a + m + 1) ?_ (by push_cast; omega)⟩
      have hy2 := hL y hy
      have hw2 := hL w hw
      have hz2 := Filt.lmul_mem hK le_rfl hw2 hy2
      have h1 : g * texp K (-y) - texp K w ∈ V.F (a + m + 1) := by
        have := sub_mem hdiff (V.le (texp_rem hK (by omega) hwd) (j := a + m + 1) (by omega))
        convert this using 1; rw [disc]; abel
      have h2 : g * texp K (-y) * texp K (-w) - 1 ∈ V.F (a + m + 1) := by
        have := add_mem (V.mul' h1 (texp_mem0 (K := K) (neg_mem hw2)) (k := a + m + 1)
          (by omega)) (V.le (texp_mul_neg hK le_rfl hw2) (j := a + m + 1) (by omega))
        convert this using 1; noncomm_ring
      have h3 : texp K (-lmul K w y) - texp K (-y) * texp K (-w) ∈ V.F K := by
        have e : Res.exp (V := V) hK (-lmul K w y) = Res.exp hK (-y) * Res.exp hK (-w) := by
          rw [Res.exp_neg hK hz2, Res.exp_lmul hK hw2 hy2, Res.exp_neg hK hw2,
            Res.exp_neg hK hy2, mul_inv_rev]
        have v1 := Res.val_exp hK (neg_mem hz2)
        have v2 := mul_congr (Res.val_mem _) (texp_mem0 (neg_mem hw2))
          (Res.val_exp hK (neg_mem hy2)) (Res.val_exp hK (neg_mem hw2))
        rw [e] at v1
        exact trans_mem (trans_mem (symm_mem v1) (Res.val_mul _ _)) v2
      have := add_mem (V.mul' hg0 (V.le h3 (j := a + m + 1) (by omega)) (k := a + m + 1)
        (by omega)) h2
      convert this using 1; rw [disc]; noncomm_ring
  obtain ⟨y, hy, hd⟩ := key (T - a).toNat
  rw [min_eq_left (by omega)] at hd
  refine ⟨y, hy, ?_⟩
  have hy2 := hL y hy
  have h2 := V.le (texp_mul_neg hK le_rfl (neg_mem hy2)) hT
  rw [neg_neg] at h2
  have := sub_mem (V.mul' hd (texp_mem0 (K := K) hy2) (k := T) (by omega))
    (V.mul' hg0 h2 (k := T) (by omega))
  convert this using 1; rw [disc]; noncomm_ring

namespace Embed

variable {S : FiltLie F A} {V : Filt A} (E : Embed S V) {j a ℓ : ℤ} {g : A}

/-- Successive approximation for `Embed`, using a truncation `K' ≥ K` of the series. -/
theorem exists_approx' {K' : ℕ} (hK' : E.K ≤ K') (hj : E.j₀ ≤ j) (ha : 2 * ℓ + 2 ≤ a)
    (hℓ : 0 ≤ ℓ) (hg : g - 1 ∈ V.F a)
    (hstep : ∀ t : ℤ, a ≤ t → t < E.K → ∀ y ∈ S.L j, disc K' g y ∈ V.F t →
      ∃ w ∈ S.L j, w ∈ V.F (t - ℓ) ∧ disc K' g y - w ∈ V.F (t + 1)) :
    ∃ y ∈ S.L j, g - texp E.K y ∈ V.F E.K := by
  have hK2 : 2 ≤ K' := E.hK2.trans hK'
  obtain ⟨y, hy, h⟩ := exists_approx hK2 (L := S.L j) (zero_mem _) (fun _ => E.mem2 hj)
    (fun w hw y hy => by
      have := E.κ₁_le_j₀
      have h := E.down₂ hj hj (sub_mem (lmul_mem_lie (L := ratSub E.g) E.lie K'
        (E.le_g _ _ hw) (E.le_g _ _ hy)) (add_mem (E.le_g _ _ hw) (E.le_g _ _ hy)))
        (Filt.lmul_sub hK2 (E.up_ge hj) (E.up_ge hj) (E.up_mem hj hw) (E.up_mem hj hy))
      simpa using add_mem (S.anti (show j ≤ j + j - E.κ₁ by omega) h) (add_mem hw hy))
    ha hℓ (by exact_mod_cast hK') hg hstep
  exact ⟨y, hy, trans_mem h (texp_sub_texp hK' (E.mem2 hj hy))⟩

/-- The class of `g` lies in `Q j` when `g` is congruent to an exponential. -/
theorem mem_Q_of_approx {r : V.Res E.K} (hj : E.j₀ ≤ j) {y : A} (hy : y ∈ S.L j)
    (hr : r.val - g ∈ V.F E.K) (h : g - texp E.K y ∈ V.F E.K) : r ∈ E.Q j :=
  (E.mem_Q hj).2 ⟨y, hy, Res.eq_iff.2 (trans_mem (Res.val_exp E.hK2 (E.mem2 hj hy))
    (symm_mem (trans_mem hr h)))⟩

end Embed

end

end LevelTheory
