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

public import OddDegreeKernel.Prelude

/-! Counting in triangular grids. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Finset

noncomputable section

@[instance_reducible] def decEqFun : DecidableEq (ℕ → ℕ) := fun a b => Classical.propDecidable _

attribute [local instance] decEqFun

/-- The index box. -/
def ibox (m : ℕ) (I : ℕ → ℕ) : Finset (ℕ → ℕ) :=
  ((Fintype.piFinset fun j : Fin m => range (I j)).image fun v i => if h : i < m then v ⟨i, h⟩ else 0)

theorem mem_ibox {m : ℕ} {I v : ℕ → ℕ} :
    v ∈ ibox m I ↔ (∀ j < m, v j < I j) ∧ ∀ j, m ≤ j → v j = 0 := by
  simp only [ibox, mem_image, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun j hj => by simp [hj, hw], fun j hj => by simp [not_lt.2 hj]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => v j, fun j => h1 j j.2, funext fun i => ?_⟩
    split_ifs with h
    · rfl
    · exact (h2 i (not_lt.1 h)).symm

theorem card_ibox (m : ℕ) (I : ℕ → ℕ) : (ibox m I).card = ∏ j ∈ range m, I j := by
  rw [ibox, card_image_of_injective, Fintype.card_piFinset,
    ← Fin.prod_univ_eq_prod_range]
  · simp
  · intro v w h
    funext j
    simpa using congrFun h j

/-- In `range J`, a class modulo `M` has at most `J / M + 1` elements. -/
theorem card_class_le {J M : ℕ} (T : Finset ℕ) (hT : ∀ j ∈ T, j < J)
    (hc : ∀ i ∈ T, ∀ j ∈ T, (M : ℤ) ∣ (i : ℤ) - j) : T.card ≤ J / M + 1 := by
  have := card_le_card_of_injOn (s := T) (t := range (J / M + 1)) (fun j => j / M)
    (fun j hj => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hT j hj).le))) ?_
  · simpa using this
  intro i hi j hj (e : i / M = j / M)
  have hmod : i ≡ j [MOD M] := (Nat.modEq_iff_dvd.2 (hc j hj i hi))
  rw [← Nat.div_add_mod i M, ← Nat.div_add_mod j M, e, hmod]

/-- A grid whose `j`-th value depends on the indices `≥ j`, linearly on the `j`-th. -/
structure Grid (m : ℕ) where
  I : ℕ → ℕ
  val : (ℕ → ℕ) → ℕ → ℤ
  step : ℕ → ℤ
  dep : ∀ v w j, j < m → (∀ i, j ≤ i → i < m → v i = w i) → val v j = val w j
  lin : ∀ v w j, j < m → (∀ i, j < i → i < m → v i = w i) →
    val v j - val w j = step j * ((v j : ℤ) - w j)

/-- Points of one class in the lowest `d` coordinates. -/
theorem Grid.card_le {m M : ℕ} (G : Grid m) (hcop : ∀ j < m, IsCoprime (M : ℤ) (G.step j))
    (d : ℕ) (hd : d ≤ m) (T : Finset (ℕ → ℕ)) (hT : T ⊆ ibox m G.I)
    (hhi : ∀ v ∈ T, ∀ w ∈ T, ∀ i, d ≤ i → i < m → v i = w i)
    (hcl : ∀ v ∈ T, ∀ w ∈ T, ∀ j < d, (M : ℤ) ∣ G.val v j - G.val w j) :
    T.card ≤ ∏ j ∈ range d, (G.I j / M + 1) := by
  induction d generalizing T with
  | zero =>
    rw [prod_range_zero, card_le_one]
    intro v hv w hw
    funext i
    by_cases hi : i < m
    · exact hhi v hv w hw i (Nat.zero_le _) hi
    · rw [(mem_ibox.1 (hT hv)).2 i (not_lt.1 hi), (mem_ibox.1 (hT hw)).2 i (not_lt.1 hi)]
  | succ d ih =>
    rw [prod_range_succ]
    have hdm : d < m := hd
    refine (card_le_mul_card_image (f := fun v => v d) T _ fun a _ =>
      ih (by omega) _ ((filter_subset _ _).trans hT) (fun v hv w hw i hi him => ?_)
        fun v hv w hw j hj => hcl v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 j (by omega)).trans
      (Nat.mul_le_mul_left _ (card_class_le _ ?_ ?_))
    · rcases eq_or_lt_of_le hi with rfl | hi
      · rw [(mem_filter.1 hv).2, (mem_filter.1 hw).2]
      · exact hhi v (mem_filter.1 hv).1 w (mem_filter.1 hw).1 i hi him
    · intro a ha
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      exact (mem_ibox.1 (hT hv)).1 d hdm
    · intro a ha b hb
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
      have := hcl v hv w hw d (Nat.lt_succ_self _)
      rw [G.lin v w d hdm (hhi v hv w hw)] at this
      exact (hcop d hdm).dvd_of_dvd_mul_left this

/-- The number of prefixes. -/
theorem card_prefix_le {m d : ℕ} (I : ℕ → ℕ) (T : Finset (ℕ → ℕ)) (hT : T ⊆ ibox m I) :
    (T.image fun v i => if d ≤ i then v i else 0).card ≤ ∏ j ∈ Ico d m, I j := by
  classical
  have hc := card_ibox m fun j => if d ≤ j then I j else 1
  rw [← prod_filter_mul_prod_filter_not _ (fun j => d ≤ j)] at hc
  have e1 : (range m).filter (fun j => d ≤ j) = Ico d m := by ext; simp; omega
  have e2 : ∏ j ∈ (range m).filter (fun j => d ≤ j), (if d ≤ j then I j else 1) =
      ∏ j ∈ Ico d m, I j := by
    rw [e1]; exact prod_congr rfl fun j hj => ite_eq_left (mem_Ico.1 hj).1
  have e3 : ∏ j ∈ (range m).filter (fun j => ¬ d ≤ j), (if d ≤ j then I j else 1) = 1 :=
    prod_eq_one fun j hj => ite_eq_right (mem_filter.1 hj).2
  rw [e2, e3, mul_one] at hc
  rw [← hc]
  refine card_le_card fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  obtain ⟨h1, h2⟩ := mem_ibox.1 (hT hv)
  refine mem_ibox.2 ⟨fun j hj => ?_, fun j hj => by simp [h2 j hj]⟩
  split_ifs
  · exact h1 j hj
  · exact one_pos

/-- Points in at most `C` classes of the lowest `d` coordinates for each prefix. -/
theorem Grid.card_le_classes {m M d C : ℕ} (G : Grid m)
    (hcop : ∀ j < m, IsCoprime (M : ℤ) (G.step j)) (hd : d ≤ m) (T : Finset (ℕ → ℕ))
    (hT : T ⊆ ibox m G.I)
    (hC : ∀ U ⊆ T, (∀ v ∈ U, ∀ w ∈ U, ∀ i, d ≤ i → i < m → v i = w i) →
      ∃ κ : (ℕ → ℕ) → ℕ, (∀ v ∈ U, κ v < C) ∧
        ∀ v ∈ U, ∀ w ∈ U, κ v = κ w → ∀ j < d, (M : ℤ) ∣ G.val v j - G.val w j) :
    T.card ≤ (∏ j ∈ Ico d m, G.I j) * (C * ∏ j ∈ range d, (G.I j / M + 1)) := by
  classical
  rw [mul_comm]
  refine (card_le_mul_card_image (f := fun v i => if d ≤ i then v i else 0) T _ fun a _ => ?_).trans
    (Nat.mul_le_mul_left _ (card_prefix_le G.I T hT))
  set U := T.filter fun v => (fun i => if d ≤ i then v i else 0) = a
  have hhi : ∀ v ∈ U, ∀ w ∈ U, ∀ i, d ≤ i → i < m → v i = w i := fun v hv w hw i hi _ => by
    have := congrFun ((mem_filter.1 hv).2.trans (mem_filter.1 hw).2.symm) i
    simpa [hi] using this
  obtain ⟨κ, hκ, hκ'⟩ := hC U (filter_subset _ _) hhi
  rw [mul_comm C]
  refine (card_le_mul_card_image (f := κ) U _ fun b _ => G.card_le hcop d hd _
    ((filter_subset _ _).trans ((filter_subset _ _).trans hT))
    (fun v hv w hw => hhi v (mem_filter.1 hv).1 w (mem_filter.1 hw).1)
    fun v hv w hw => hκ' v (mem_filter.1 hv).1 w (mem_filter.1 hw).1
      ((mem_filter.1 hv).2.trans (mem_filter.1 hw).2.symm)).trans
    (Nat.mul_le_mul_left _ ?_)
  simpa using card_le_card (s := U.image κ) (t := range C) fun b hb => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb; exact mem_range.2 (hκ v hv)

/-- `∏_{j ≤ d} (1/M + 1/I j) ≤ 2^d (1/M + 1/J)` when `I 0 ≥ J` and all `I j ≥ 1`. -/
theorem prod_bound {M J : ℝ} (hM : 1 ≤ M) (hJ : 1 ≤ J) (I : ℕ → ℝ) (d : ℕ)
    (hI0 : J ≤ I 0) (hI : ∀ j ≤ d, 1 ≤ I j) :
    ∏ j ∈ range (d + 1), (1 / M + 1 / I j) ≤ 2 ^ d * (1 / M + 1 / J) := by
  have hM0 : 0 < M := by linarith
  have hJ0 : 0 < J := by linarith
  have a : 1 / M ≤ 1 := (div_le_one hM0).2 hM
  have a0 : 0 ≤ 1 / M := by positivity
  have b : ∀ j ≤ d, 1 / I j ≤ 1 := fun j hj => (div_le_one (by linarith [hI j hj])).2 (hI j hj)
  have b0 : ∀ j ≤ d, 0 ≤ 1 / I j := fun j hj => by
    have : 0 < I j := by linarith [hI j hj]
    positivity
  induction d with
  | zero => simpa using one_div_le_one_div_of_le hJ0 hI0
  | succ d ih =>
    rw [prod_range_succ]
    have ih := ih (fun j hj => hI j (by omega)) (fun j hj => b j (by omega))
      (fun j hj => b0 j (by omega))
    have p0 : 0 ≤ ∏ j ∈ range (d + 1), (1 / M + 1 / I j) :=
      prod_nonneg fun j hj => add_nonneg a0 (b0 j (by have := mem_range.1 hj; omega))
    calc _ ≤ (2 ^ d * (1 / M + 1 / J)) * 2 :=
          mul_le_mul ih (by linarith [b (d + 1) le_rfl]) (add_nonneg a0 (b0 _ le_rfl))
            (p0.trans ih)
      _ = _ := by ring

/-- The real form of the count. -/
theorem Grid.count_le {m M d C : ℕ} (G : Grid m) (hM : 1 ≤ M) {J : ℝ} (hJ : 1 ≤ J)
    (hd : d + 1 ≤ m) (hJ0 : J ≤ G.I 0) (hI : ∀ j ≤ d, (1 : ℝ) ≤ G.I j) :
    (((∏ j ∈ Ico (d + 1) m, G.I j) * (C * ∏ j ∈ range (d + 1), (G.I j / M + 1)) : ℕ) : ℝ) ≤
      C * (∏ j ∈ range m, (G.I j : ℝ)) * (2 ^ d * (1 / M + 1 / J)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hI0 : ∀ j ∈ range (d + 1), (0 : ℝ) < G.I j := fun j hj => by
    linarith [hI j (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  push_cast
  rw [← prod_range_mul_prod_Ico _ hd]
  have h1 : ∏ j ∈ range (d + 1), (((G.I j / M : ℕ) : ℝ) + 1) ≤
      (∏ j ∈ range (d + 1), (G.I j : ℝ)) * ∏ j ∈ range (d + 1), (1 / M + 1 / (G.I j : ℝ)) := by
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
    have := hI0 j hj
    rw [mul_add, mul_one_div_cancel this.ne', mul_one_div]
    gcongr; exact Nat.cast_div_le
  have h2 := prod_bound (M := M) (by exact_mod_cast hM) hJ (fun j => G.I j) d hJ0 hI
  calc _ ≤ (∏ j ∈ Ico (d + 1) m, (G.I j : ℝ)) * (C * ((∏ j ∈ range (d + 1), (G.I j : ℝ)) *
        (2 ^ d * (1 / M + 1 / J)))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

/-- `∑_{K ≤ m < M} 1/m² ≤ 1/(K-1)`. -/
theorem sum_inv_sq_le {K : ℕ} (hK : 2 ≤ K) (M : ℕ) :
    ∑ m ∈ Ico K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((K : ℝ) - 1) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have key : ∀ M, K ≤ M → ∑ m ∈ Ico K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤
      1 / ((K : ℝ) - 1) - 1 / ((M : ℝ) - 1) := fun M hM => by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ico_succ_top hM]
      have hM' : (K : ℝ) ≤ M := by exact_mod_cast hM
      have : (1 : ℝ) / (M : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1) - 1 / M := by
        have a : (0 : ℝ) < M - 1 := by linarith
        have b : (0 : ℝ) < M := by linarith
        rw [div_sub_div _ _ a.ne' b.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast; rw [add_sub_cancel_right]; linarith
  rcases le_total K M with h | h
  · refine (key M h).trans ?_
    have hM' : (K : ℝ) ≤ M := by exact_mod_cast h
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · rw [Ico_eq_empty_of_le h, sum_empty]; exact div_nonneg zero_le_one (by linarith)

end

end CountPart.Sv
