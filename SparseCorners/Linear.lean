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

public import SparseCorners.Basic

/-!
# Control of linear averages

A finite form of Host's Proposition 1.
-/

@[expose] public section

section
/-! Control of linear averages by the box quantity. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

theorem eventually_smooth_le (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 * (2 * M / N : ℝ) ^ 2 ≤ η := by
  have h : Tendsto (fun N : ℕ => 2 * (2 * M / N : ℝ) ^ 2) atTop (nhds (2 * 0 ^ 2)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat _).pow 2).const_mul 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  exact (eventually_ge_atTop 1).and (h.eventually (ge_mem_nhds hη))

theorem fejer_eq_avgR (M : ℕ) (F : ℤ → ℝ) :
    fejer M F = avgR M fun r => avgR M fun r' => F ((r' : ℤ) - r) := by
  simp only [fejer, avgR, ← mul_sum, ← mul_assoc, ← pow_two, inv_pow]
  rw [sum_comm]

/-- From an affine bound to `ControlC`. -/
theorem controlC_of_affine {a : ℕ → ℤ}
    (H : ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (S : Sys) (rest : Fac S) (t : G) (f : S.X → ℝ) (Ms : List ℕ),
      rest.length = d → (∀ p ∈ rest, Bdd1 p.2) → Bdd1 f →
      Widths (dirs (rest.map Prod.fst) t) Ms →
      ∀ᶠ N in atTop, nsq S (avg S rest t f a N) ≤
        η + B * box S ((dirs (rest.map Prod.fst) t).zip Ms) f) : ControlC a := by
  intro d η hη
  obtain ⟨B, hB, H⟩ := H d (η / 2) (by positivity)
  refine ⟨η / 2 / (B + 1), by positivity, fun S rest t f Ms hd hr hf hM hbox => ?_⟩
  filter_upwards [H S rest t f Ms hd hr hf hM] with N hN
  have h1 : box S ((dirs (rest.map Prod.fst) t).zip Ms) f * (B + 1) < η / 2 :=
    (lt_div_iff₀ (by positivity)).1 hbox
  have h2 : 0 ≤ box S ((dirs (rest.map Prod.fst) t).zip Ms) f := by
    apply box_nonneg _ hf.bdd
    have := hM.1
    have hne := dirs_ne_nil (rest.map Prod.fst) t
    revert this hne; generalize dirs (rest.map Prod.fst) t = ds
    cases ds <;> cases Ms <;> simp
  nlinarith

theorem linear_affine (d : ℕ) (η : ℝ) (hη : 0 < η) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (S : Sys) (rest : Fac S) (t : G) (f : S.X → ℝ) (Ms : List ℕ),
      rest.length = d → (∀ p ∈ rest, Bdd1 p.2) → Bdd1 f →
      Widths (dirs (rest.map Prod.fst) t) Ms →
      ∀ᶠ N in atTop, ∀ m : ℤ, nsq S (win (term S rest t f) N m) ≤
        η + B * box S ((dirs (rest.map Prod.fst) t).zip Ms) f := by
  induction d generalizing η with
  | zero =>
    refine ⟨2, by norm_num, fun S rest t f Ms hd hr hf hM => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hd
    obtain ⟨M, rfl⟩ := List.length_eq_one_iff.1 hM.1
    have hM1 : 1 ≤ M := hM.2 M (by simp)
    filter_upwards [eventually_smooth_le M hη] with N ⟨hN, hNη⟩ m
    have h := nsq_win_le (N := N) (fun m => bdd1_term (S := S) t hr hf m) hM1 m
    have e : (avgR M fun r => avgR M fun r' => avgR N fun i =>
        ip S (term S [] t f (m + r + i)) (term S [] t f (m + r + i + ((r' : ℤ) - r)))) =
        box S [(t, M)] f := by
      rw [box, fejer_eq_avgR]
      congr 1; funext r; congr 1; funext r'
      rw [← avgR_const hN (box S [] _)]
      congr 1; funext i
      rw [term_nil, term_nil, ip_sh_sh t _ _ hf.bdd hf.bdd, add_sub_cancel_left]; rfl
    rw [e] at h
    change _ ≤ η + 2 * box S [(t, M)] f
    linarith
  | succ d ih =>
    set u := η / 4 with hu
    have hu0 : 0 < u := by positivity
    obtain ⟨B, hB, ih⟩ := ih (u * (η / 4)) (by positivity)
    refine ⟨B / u, by positivity, fun S rest t f Ms hd hr hf hM => ?_⟩
    obtain ⟨⟨s, g⟩, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hd
    simp only [List.map_cons, dirs_cons] at hM ⊢
    obtain ⟨M, Ms, rfl⟩ := List.exists_cons_of_length_eq_add_one hM.1
    have hM1 : 1 ≤ M := hM.2 M (by simp)
    have hg : Bdd1 g := hr _ (List.mem_cons_self ..)
    have hr' : ∀ p ∈ rest, Bdd1 p.2 := fun p hp => hr p (List.mem_cons_of_mem _ hp)
    have hW : ∀ k : ℤ, Widths (dirs ((next S s k rest).map Prod.fst) (t - s)) Ms := fun k =>
      ⟨by rw [next_fst]; simpa using hM.1, fun M hM' => hM.2 M (List.mem_cons_of_mem _ hM')⟩
    have hall : ∀ᶠ N in atTop, ∀ r ∈ range M, ∀ r' ∈ range M, ∀ m : ℤ,
        nsq S (win (term S (next S s ((r' : ℤ) - r) rest) (t - s) (dif S (((r' : ℤ) - r) • t) f)) N m) ≤
          u * (η / 4) + B * box S ((dirs ((rest.map Prod.fst).map (· - s)) (t - s)).zip Ms)
            (dif S (((r' : ℤ) - r) • t) f) := by
      simp only [eventually_all_finset]
      intro r _ r' _
      have := ih S (next S s ((r' : ℤ) - r) rest) (t - s) (dif S (((r' : ℤ) - r) • t) f) Ms (by simp [next, hd])
        (bdd1_next s _ hr') (hf.dif _) (hW _)
      simpa only [next_fst] using this
    filter_upwards [eventually_smooth_le M (half_pos hη), hall] with N ⟨hN, hNη⟩ hall m
    have h := nsq_win_le (N := N) (fun m => bdd1_term (S := S) t hr hf m) hM1 m
    set l := (dirs ((rest.map Prod.fst).map (· - s)) (t - s)).zip Ms
    have hstep : (avgR M fun r => avgR M fun r' => avgR N fun i =>
        ip S (term S ((s, g) :: rest) t f (m + r + i))
          (term S ((s, g) :: rest) t f (m + r + i + ((r' : ℤ) - r)))) ≤
        avgR M fun r => avgR M fun r' => η / 4 + B / u / 2 * box S l (dif S (((r' : ℤ) - r) • t) f) := by
      refine avgR_mono M fun r hrM => avgR_mono M fun r' hrM' => ?_
      set k : ℤ := (r' : ℤ) - r
      have hn := bdd1_next s k hr'
      have hw := fun m => (bdd1_term (t - s) hn (hf.dif (k • t)) m).bdd
      simp only [ip_term s t hg.bdd (fun p hp => (hr' p hp).bdd) hf.bdd]
      rw [← ip_avgF_right N (hg.dif _).bdd fun i => hw _]
      have h1 := ip_le_young (hg.dif (k • s)).bdd (bdd_avgF N fun i : ℕ => hw (m + r + i)) hu0
      have h2 := nsq_le_one (hg.dif (k • s))
      have h3 := hall r (mem_range.2 hrM) r' (mem_range.2 hrM') (m + r)
      refine h1.trans ?_
      have h4 : nsq S (avgF N fun i : ℕ => term S (next S s k rest) (t - s) (dif S (k • t) f) (m + r + i)) / u
          ≤ (u * (η / 4) + B * box S l (dif S (k • t) f)) / u := by
        gcongr; exact h3
      have h5 : (u * (η / 4) + B * box S l (dif S (k • t) f)) / u =
          η / 4 + B / u * box S l (dif S (k • t) f) := by field_simp
      have h6 := mul_le_of_le_one_right hu0.le h2
      rw [h5] at h4
      linarith
    simp only [avgR_add, avgR_cmul, avgR_const hM1] at hstep
    rw [← fejer_eq_avgR M fun k => box S l (dif S (k • t) f)] at hstep
    rw [List.zip_cons_cons, box]
    linarith

theorem linear : LinearC := by
  refine controlC_of_affine fun d η hη => ?_
  obtain ⟨B, hB, H⟩ := linear_affine d η hη
  refine ⟨B, hB, fun S rest t f Ms hd hr hf hM => ?_⟩
  filter_upwards [H S rest t f Ms hd hr hf hM] with N hN
  have : avg S rest t f (fun n => n) N = win (term S rest t f) N 1 := by
    rw [avg_eq_win]; simp only [win]; push_cast; simp only [add_comm]
  rw [this]; exact hN 1

end
end SparseCorners.Core
end

end
