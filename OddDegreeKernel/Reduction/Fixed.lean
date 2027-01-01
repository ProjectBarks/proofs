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

public import OddDegreeKernel.Reduction.Prep
public import OddDegreeKernel.Reduction.Params
import all OddDegreeKernel.Reduction.Prep

/-! The count for one fixed form. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

open Filter Polynomial

/-- Summing over the cells of one basis. -/
lemma sum_cells {ν : ℕ} {β : Type} [DecidableEq β] (Ξ : Finset β) (cells : Finset (β × Cell ν))
    (h : ∀ c ∈ cells, c.1 ∈ Ξ) (f : Cell ν → ℝ) {M : ℝ}
    (hM : ∀ s : Finset (Cell ν), (∀ c ∈ s, ∃ ξ, (ξ, c) ∈ cells) → ∑ c ∈ s, f c ≤ M) :
    ∑ c ∈ cells, f c.2 ≤ Ξ.card * M := by
  rw [← sum_fiberwise_of_maps_to h, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun ξ _ => ?_
  have hinj : Set.InjOn (Prod.snd : β × Cell ν → Cell ν) (cells.filter fun c => c.1 = ξ) := by
    rintro ⟨a, c⟩ ha ⟨b, c'⟩ hb (rfl : c = c')
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    rw [ha.2, hb.2]
  rw [← sum_image hinj]
  refine hM _ fun c hc => ?_
  obtain ⟨⟨a, c⟩, h', rfl⟩ := mem_image.1 hc
  exact ⟨a, (mem_filter.1 h').1⟩

/-- The ratio of the geometric series in the cusp. -/
def cq (ν : ℕ) (θ : ℝ) : ℝ := (2 : ℝ) ^ (-θ / ν)

lemma cq_lt {ν : ℕ} (hν : 1 ≤ ν) {θ : ℝ} (hθ : 0 < θ) : cq ν θ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by linarith) (by exact_mod_cast hν))

lemma sum_cusp_le {ν : ℕ} {θ t : ℝ} (hθ : 0 < θ) (ht : 1 ≤ t) (s : Finset (Cell ν))
    (hs : ∀ c ∈ s, GoodK ν c.k ∧ t < alOf c.k 0) :
    ∑ c ∈ s, alOf c.k 0 ^ (-(2 * θ)) ≤ t ^ (-θ) * (1 - cq ν θ)⁻¹ ^ ν := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : s = ∅ := eq_empty_of_forall_notMem fun c hc => by
      have := (hs c hc).2
      have e : alOf c.k 0 = 1 := by simp [alOf, Cell.k]
      linarith
    subst this
    have : cq 0 θ = 1 := by simp [cq]
    simp [this]; positivity
  have ht0 : 0 < t := by linarith
  calc ∑ c ∈ s, alOf c.k 0 ^ (-(2 * θ)) ≤ ∑ c ∈ s, t ^ (-θ) * ∏ i, cq ν θ ^ c i := by
        refine sum_le_sum fun c hc => ?_
        have := alOf_pos c.k 0
        rw [show -(2 * θ) = -θ + -θ by ring, Real.rpow_add this]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ht0 (hs c hc).2.le (by linarith))
          (rpow_al_le hν hθ (hs c hc).1) (by positivity) (by positivity)
    _ = t ^ (-θ) * ∑ c ∈ s, ∏ i, cq ν θ ^ c i := by rw [mul_sum]
    _ ≤ _ := by
        gcongr
        exact sum_cell_le (by unfold cq; positivity) (cq_lt hν hθ) s

lemma sum_main_le {ν : ℕ} (hν : 2 * ν < n) (s : Finset (Cell ν)) :
    ∑ c ∈ s, (wt n ν c.k)⁻¹ ≤ 2 ^ ν := by
  refine (sum_le_sum fun c _ => inv_wt_le hν c).trans
    ((sum_cell_le (by norm_num) (by norm_num) s).trans (le_of_eq ?_))
  norm_num

/-- The bound in one cell. -/
def cellB (n ν : ℕ) (θ t M Kc : ℝ) (c : Cell ν) : ℝ :=
  if alOf c.k 0 ≤ t then M * (wt n ν c.k)⁻¹ else Kc * alOf c.k 0 ^ (-(2 * θ))

lemma sum_cellB_le {ν : ℕ} (hν : 2 * ν < n) {θ t M Kc : ℝ} (hθ : 0 < θ) (ht : 1 ≤ t)
    (hM : 0 ≤ M) (hK : 0 ≤ Kc) (s : Finset (Cell ν)) (hs : ∀ c ∈ s, GoodK ν c.k) :
    ∑ c ∈ s, cellB n ν θ t M Kc c ≤ M * 2 ^ ν + Kc * (t ^ (-θ) * (1 - cq ν θ)⁻¹ ^ ν) := by
  rw [← sum_filter_add_sum_filter_not s fun c => alOf c.k 0 ≤ t]
  unfold cellB
  gcongr
  · rw [sum_congr rfl fun c hc => if_pos (mem_filter.1 hc).2, ← mul_sum]
    gcongr; exact sum_main_le hν _
  · rw [sum_congr rfl fun c hc => if_neg (mem_filter.1 hc).2, ← mul_sum]
    gcongr
    exact sum_cusp_le hθ ht _ fun c hc =>
      ⟨hs c (mem_filter.1 hc).1, not_le.1 (mem_filter.1 hc).2⟩

/-- The cusp count at one `X`. -/
def CuspAt (n ν d : ℕ) (C θ ε Kc X : ℝ) : Prop :=
  1 ≤ ν → ∀ al : ℕ → ℝ,
      (∀ i < ν, 1 ≤ al i) → (∀ i, i + 1 < ν → al (i + 1) ≤ al i) →
      ∀ S : Finset (Mat n ℤ),
        (∀ M ∈ S, M.IsSymm ∧ M.det = kap n d ∧
          (∀ i j : Fin n, |(M i j : ℝ)| ≤
            cuspC n d C * (cuspScale n ν al i * cuspScale n ν al j * X)) ∧
          Admissible (castM ℚ (Anu n ν)) (castM ℚ M)) →
        S.card * ∏ i ∈ Finset.range ν, (al i ^ (n - 2 - 2 * i))⁻¹ ≤
          Kc * X ^ ((pairs n : ℝ) + ε) * al 0 ^ (-θ)

lemma coneVol_nonneg (E : Set (Mat n ℝ)) : 0 ≤ coneVol E := ENNReal.toReal_nonneg

lemma dens_nonneg {q : ℕ} (Φ : Finset (Mat n (ZMod q))) : 0 ≤ dens Φ := by
  unfold dens; positivity

/-- The constant in the volume of a region. -/
def volC (T : (Fin n → Bool) → Finset (Mat n ℝ)) : ℝ := (∑ ε, ((T ε).card : ℝ)) * chartC n

lemma volC_nonneg (T : (Fin n → Bool) → Finset (Mat n ℝ)) : 0 ≤ volC T :=
  mul_nonneg (by positivity) (chartC_nonneg n)

lemma loss_nonneg (n d : ℕ) : 0 ≤ loss n d := by unfold loss; positivity

/-- Counting through cells. -/
lemma card_le_cells {A : Mat n ℤ} {ν d : ℕ} {Ξ : Finset (Mat n ℚ)} (S : Finset (Mat n ℤ))
    (hS : Set.InjOn (fun B => (A.adjugate * B).charpoly) S) (P : Mat n ℚ → (ℕ → ℕ) → Mat n ℤ → Prop)
    (b : Cell ν → ℝ)
    (hassign : ∀ B ∈ S, ∃ (c : Mat n ℚ × Cell ν) (Tr : Finset (Mat n ℤ)), c.1 ∈ Ξ ∧
      GoodK ν c.2.k ∧ wt n ν c.2.k ≤ loss n d * Tr.card ∧ ∀ B' ∈ Tr,
        P c.1 c.2.k B' ∧ (A.adjugate * B').charpoly = (A.adjugate * B).charpoly)
    (hb : ∀ ξ ∈ Ξ, ∀ c : Cell ν, GoodK ν c.k → ∀ T : Finset (Mat n ℤ),
      (∀ B ∈ T, P ξ c.k B) → T.card * (wt n ν c.k)⁻¹ ≤ b c) :
    ∃ cells : Finset (Mat n ℚ × Cell ν), (∀ c ∈ cells, c.1 ∈ Ξ ∧ GoodK ν c.2.k) ∧
      (S.card : ℝ) ≤ loss n d * ∑ c ∈ cells, b c.2 := by
  classical
  choose! cell Tr hΞ hk hw hTr using hassign
  refine ⟨S.image cell, fun c hc => ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.1 hc; exact ⟨hΞ B hB, hk B hB⟩
  rw [card_eq_sum_card_image cell S, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 hc
  set c := cell B₀
  set S' := S.filter fun B => cell B = c
  have hS' : ∀ B ∈ S', B ∈ S ∧ cell B = c := fun B h => mem_filter.1 h
  have h1 := card_le_trans (n := n) (ν := ν) (d := d) (k := c.2.k) (S := S')
    (T := S'.biUnion Tr) Tr (fun B h => subset_biUnion_of_mem Tr h)
    (fun B h B' h' hne => disjoint_left.2 fun M m m' => hne (hS (hS' B h).1 (hS' B' h').1
      ((hTr B (hS' B h).1 M m).2.symm.trans (hTr B' (hS' B' h').1 M m').2)))
    (fun B h => by rw [← (hS' B h).2]; exact hw B (hS' B h).1)
  refine h1.trans (mul_le_mul_of_nonneg_left (hb c.1 (hΞ B₀ hB₀) c.2 (hk B₀ hB₀) _ ?_)
    (loss_nonneg n d))
  intro M hM
  obtain ⟨B, h, m⟩ := mem_biUnion.1 hM
  rw [← (hS' B h).2]; exact (hTr B (hS' B h).1 M m).1

/-- The cusp count for one form. -/
def CuspFor (n ν d : ℕ) (C θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ᶠ X in atTop, CuspAt n ν d C (2 * θ) ε Kc X

lemma cuspFor {θ : ℝ} {ν d : ℕ} (C : ℝ) (hν : ν ≤ rk n) (hd : d ≠ 0)
    (h : ∀ ν : ℕ, 1 ≤ ν → ν ≤ rk n → ∀ κ : ℤ, κ ≠ 0 → ∀ C ε : ℝ, 0 < ε →
    ∃ K : ℝ, ∀ᶠ X in atTop, ∀ al : ℕ → ℝ,
      (∀ i < ν, 1 ≤ al i) → (∀ i, i + 1 < ν → al (i + 1) ≤ al i) →
      ∀ S : Finset (Mat n ℤ),
        (∀ M ∈ S, M.IsSymm ∧ M.det = κ ∧
          (∀ i j : Fin n, |(M i j : ℝ)| ≤ C * (cuspScale n ν al i * cuspScale n ν al j * X)) ∧
          Admissible (castM ℚ (Anu n ν)) (castM ℚ M)) →
        S.card * ∏ i ∈ Finset.range ν, (al i ^ (n - 2 - 2 * i))⁻¹ ≤
          K * X ^ ((pairs n : ℝ) + ε) * al 0 ^ (-(2 * θ))) : CuspFor n ν d C θ := by
  intro ε hε
  rcases Nat.eq_zero_or_pos ν with rfl | h1
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ h => absurd h (by omega)⟩
  obtain ⟨K, hK⟩ := h ν h1 hν _ (kap_ne (n := n) hd) (cuspC n d C) ε hε
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (0 : ℝ)] with X hK hX _ al ha hb S hS
  refine (hK al ha hb S hS).trans ?_
  have : 0 ≤ al 0 := zero_le_one.trans (ha 0 h1)
  gcongr; exact le_max_left _ _

end
end Inputs.BB
