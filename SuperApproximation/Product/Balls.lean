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

public import SuperApproximation.Product.LarsenPink

/-!
# Balls with small tripling
-/

@[expose] public section

set_option linter.all false

open Filter Shared.Dim Shared.Dim.LP
open Shared (ball)

namespace ProductTheory

noncomputable section

section Balls
variable {G : Type} [Group G] [Fintype G] {X : Set G}

theorem b_split {j k : ℕ} {g : G} (hg : g ∈ ball X (j + k)) :
    ∃ b ∈ ball X j, ∃ c ∈ ball X k, b * c = g := by
  obtain ⟨l, hl, hm, rfl⟩ := hg
  exact ⟨(l.take j).prod, ⟨_, by simp, fun a ha => hm a (List.mem_of_mem_take ha), rfl⟩,
    (l.drop j).prod, ⟨_, by simp; omega, fun a ha => hm a (List.mem_of_mem_drop ha), rfl⟩,
    by rw [← List.prod_append, List.take_append_drop]⟩

/-- Ruzsa's triangle inequality for balls. -/
theorem b_tri (j k : ℕ) :
    X.ncard * (ball X (j + k)).ncard ≤ (ball X (j + 1)).ncard * (ball X (1 + k)).ncard := by
  have : ∀ w, ∃ b c : G, w ∈ ball X (j + k) → b ∈ ball X j ∧ c ∈ ball X k ∧ b * c = w := fun w => by
    by_cases hw : w ∈ ball X (j + k)
    · obtain ⟨b, hb, c, hc, e⟩ := b_split hw
      exact ⟨b, c, fun _ => ⟨hb, hc, e⟩⟩
    · exact ⟨1, 1, fun h => (hw h).elim⟩
  choose b c hbc using this
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun p : G × G => (b p.2 * p.1, p.1⁻¹ * c p.2)) ?_ ?_
    (Set.toFinite _)
  · rintro ⟨x, w⟩ ⟨hx, hw⟩
    exact ⟨b_mul (hbc w hw).1 (b_mem hx), b_mul (b_inv (b_mem hx)) (hbc w hw).2.1⟩
  · rintro ⟨x, w⟩ ⟨-, hw⟩ ⟨x', w'⟩ ⟨-, hw'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain rfl : w = w' := by
      rw [← (hbc w hw).2.2, ← (hbc w' hw').2.2]
      have := congrArg₂ (· * ·) h.1 h.2
      simpa [mul_assoc] using this
    exact Prod.ext (mul_left_cancel h.1) rfl

theorem b_pow (j : ℕ) :
    X.ncard ^ j * (ball X (j + 2)).ncard ≤ (ball X 3).ncard ^ j * (ball X 2).ncard := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := b_tri (X := X) (j + 1) 2
    rw [show j + 1 + 1 = j + 2 by rfl] at h
    calc X.ncard ^ (j + 1) * (ball X (j + 1 + 2)).ncard
        = X.ncard ^ j * (X.ncard * (ball X (j + 1 + 2)).ncard) := by ring
      _ ≤ X.ncard ^ j * ((ball X (j + 2)).ncard * (ball X 3).ncard) := Nat.mul_le_mul_left _ h
      _ = (ball X 3).ncard * (X.ncard ^ j * (ball X (j + 2)).ncard) := by ring
      _ ≤ (ball X 3).ncard * ((ball X 3).ncard ^ j * (ball X 2).ncard) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem b_card_le (j : ℕ) : (ball X j).ncard ≤ Fintype.card G := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)

/-- A generating set whose triple product is not everything grows. -/
theorem lt_card_b (h1 : (1 : G) ∈ X) (hi : ∀ x ∈ X, x⁻¹ ∈ X) (hg : Subgroup.closure X = ⊤)
    (h : (ball X 3).ncard < Fintype.card G) : X.ncard < (ball X 3).ncard := by
  refine Set.ncard_lt_ncard ⟨fun x hx => b_le (by norm_num) (b_mem hx), fun hs => ?_⟩
  have : ∀ g, g ∈ X := gen_ind hi hg (· ∈ X) h1 fun x hx g hg =>
    hs (b_le (by norm_num) (b_mul (b_mem hx) (b_mem hg)))
  have : ball X 3 = Set.univ := Set.eq_univ_of_forall fun g => b_le (by norm_num) (b_mem (this g))
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card] at h
  exact lt_irrefl _ h

theorem card_b_of_full (h : Shared.TripleFull X X X) : (ball X 3).ncard = Fintype.card G := by
  have : ball X 3 = Set.univ := Set.eq_univ_of_forall fun g => by
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h g
    exact b_mul (b_mul (b_mem hx) (b_mem hy)) (b_mem hz)
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]

end Balls

/-- The exponent `1 / (n + 2)`. -/
def dl (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity

theorem tendsto_dl : Tendsto dl atTop (nhds 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp [dl]; ring_nf

section Seq
variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Fintype (G n)] {X : ∀ n, Set (G n)}
  (hX : ∀ n, (1 : G n) ∈ X n ∧ (∀ x ∈ X n, x⁻¹ ∈ X n) ∧ Subgroup.closure (X n) = ⊤)
  (h : ∀ n, ((ball (X n) 3).ncard : ℝ) < min (((X n).ncard : ℝ) ^ (1 + dl n)) (Fintype.card (G n)))
include hX h

theorem card_lt_seq (n : ℕ) : (X n).ncard < (ball (X n) 3).ncard :=
  lt_card_b (hX n).1 (hX n).2.1 (hX n).2.2 (by exact_mod_cast (lt_min_iff.1 (h n)).2)

theorem tendsto_card : Tendsto (fun n => ((X n).ncard : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  set M' := max M 1
  have hM : 1 ≤ M' := le_max_right _ _
  have ht : Tendsto (fun n => M' ^ dl n) atTop (nhds (M' ^ (0 : ℝ))) :=
    tendsto_const_nhds.rpow tendsto_dl (Or.inl (by linarith))
  rw [Real.rpow_zero] at ht
  filter_upwards [ht.eventually_lt_const (show (1 : ℝ) < 1 + 1 / M' by
    have : 0 < 1 / M' := by positivity
    linarith)] with n hn
  by_contra hlt
  have hle : ((X n).ncard : ℝ) ≤ M' := (not_le.1 hlt).le.trans (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ (X n).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨1, (hX n).1⟩
  have h2 : ((X n).ncard : ℝ) + 1 ≤ (ball (X n) 3).ncard := by exact_mod_cast card_lt_seq hX h n
  have h3 := h2.trans_lt (lt_min_iff.1 (h n)).1
  rw [Real.rpow_add (by linarith), Real.rpow_one] at h3
  have h4 : ((X n).ncard : ℝ) ^ dl n ≤ M' ^ dl n :=
    Real.rpow_le_rpow (by linarith) hle (dl_pos n).le
  have h5 : ((X n).ncard : ℝ) * (1 / M') ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; exact hle
  nlinarith

theorem le_card_b {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (j : ℕ) :
    Le U (fun n => ((X n).ncard : ℝ)) (fun n => (ball (X n) j).ncard) 1 := by
  intro ε hε
  have ht : Tendsto (fun n => ((j : ℝ) + 1) * dl n) atTop (nhds (((j : ℝ) + 1) * 0)) :=
    tendsto_dl.const_mul _
  rw [mul_zero] at ht
  filter_upwards [hU (ht.eventually_le_const hε)] with n hn
  set N : ℝ := ((X n).ncard : ℝ)
  have h1 : 1 ≤ N := by
    simp only [N]; exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨1, (hX n).1⟩
  have h0 : 0 < N := by linarith
  have h3 : ((ball (X n) 3).ncard : ℝ) ≤ N ^ (1 + dl n) := (lt_min_iff.1 (h n)).1.le
  have h2 : ((ball (X n) 2).ncard : ℝ) ≤ N ^ (1 + dl n) :=
    le_trans (by exact_mod_cast Set.ncard_le_ncard (b_le (by norm_num)) (Set.toFinite _)) h3
  have hj : ((ball (X n) j).ncard : ℝ) ≤ (ball (X n) (j + 2)).ncard := by
    exact_mod_cast Set.ncard_le_ncard (b_le (Nat.le_add_right j 2)) (Set.toFinite _)
  have hp : N ^ j * (ball (X n) (j + 2)).ncard ≤ ((ball (X n) 3).ncard : ℝ) ^ j *
      (ball (X n) 2).ncard := by
    simp only [N]; exact_mod_cast b_pow (X := X n) j
  refine le_of_mul_le_mul_left (a := N ^ j) ?_ (by positivity)
  calc N ^ j * (ball (X n) j).ncard ≤ N ^ j * (ball (X n) (j + 2)).ncard := by gcongr
    _ ≤ _ := hp
    _ ≤ (N ^ (1 + dl n)) ^ j * N ^ (1 + dl n) := by gcongr
    _ = N ^ j * N ^ (1 + ((j : ℝ) + 1) * dl n) := by
      rw [← Real.rpow_natCast (N ^ (1 + dl n)), ← Real.rpow_mul h0.le, ← Real.rpow_add h0,
        ← Real.rpow_natCast N, ← Real.rpow_add h0]
      congr 1; ring
    _ ≤ N ^ j * N ^ (1 + ε) := by gcongr

end Seq

/-- The final contradiction with Gowers' lemma. -/
theorem gowers_contra {U : Ultrafilter ℕ} {N G : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hG : Tendsto (fun n => (G n : ℝ)) U atTop)
    (hN : ∀ n, 1 ≤ N n ∧ N n ≤ G n)
    (hmix : ∀ n, (G n : ℝ) ^ c * (N n : ℝ) ^ 3 < 8 * (G n : ℝ) ^ 3)
    (h : Le U (fun n => (N n : ℝ)) G 1) : False := by
  have ht := ((tendsto_rpow_atTop (half_pos hc)).comp hG).eventually_gt_atTop 8
  obtain ⟨n, h1, h2⟩ := ((h (c / 6) (by positivity)).and ht).exists
  have hN1 : (1 : ℝ) ≤ N n := by exact_mod_cast (hN n).1
  have hNG : (N n : ℝ) ≤ G n := by exact_mod_cast (hN n).2
  have hN0 : (0 : ℝ) < N n := by linarith
  have hG0 : (0 : ℝ) < G n := by linarith
  rw [Real.rpow_add hN0, Real.rpow_one] at h1
  have h3 : (G n : ℝ) ≤ N n * (G n : ℝ) ^ (c / 6) :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0.le hNG (by positivity)) hN0.le)
  have h4 : (G n : ℝ) ^ 3 ≤ (N n : ℝ) ^ 3 * (G n : ℝ) ^ (c / 2) := by
    have := pow_le_pow_left₀ hG0.le h3 3
    rwa [mul_pow, ← Real.rpow_natCast ((G n : ℝ) ^ (c / 6)), ← Real.rpow_mul hG0.le,
      show c / 6 * ((3 : ℕ) : ℝ) = c / 2 by push_cast; ring] at this
  have h5 : (G n : ℝ) ^ c = (G n : ℝ) ^ (c / 2) * (G n : ℝ) ^ (c / 2) := by
    rw [← Real.rpow_add hG0]; ring_nf
  have h6 := hmix n
  rw [h5] at h6
  have h2' : 8 < (G n : ℝ) ^ (c / 2) := h2
  have hpos : 0 < (N n : ℝ) ^ 3 * (G n : ℝ) ^ (c / 2) := by positivity
  nlinarith

end

end ProductTheory
