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

public import OddDegreeKernel.Reduction.Trans
public import OddDegreeKernel.Reduction.Adm
import all OddDegreeKernel.Reduction.Trans

/-! Sums over dyadic cells and the count in the cusp. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- A dyadic cell. -/
abbrev Cell (ν : ℕ) : Type := Fin ν → ℕ

/-- The exponents of a cell. -/
def Cell.k {ν : ℕ} (c : Cell ν) (i : ℕ) : ℕ := if h : i < ν then c ⟨i, h⟩ else 0

lemma cell_k_eq {ν : ℕ} {k : ℕ → ℕ} (hk : GoodK ν k) : Cell.k (fun i : Fin ν => k i) = k := by
  ext i; unfold Cell.k; split_ifs with h
  · rfl
  · exact (hk.2 i (not_lt.1 h)).symm

lemma sum_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (s : Finset ℕ) :
    ∑ m ∈ s, q ^ m ≤ (1 - q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum s fun _ _ => pow_nonneg h0 _

/-- Geometric sums over cells. -/
lemma sum_cell_le {ν : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (s : Finset (Cell ν)) :
    ∑ c ∈ s, ∏ i, q ^ c i ≤ (1 - q)⁻¹ ^ ν := by
  let box : Finset (Cell ν) := Fintype.piFinset fun i => s.image fun c => c i
  calc ∑ c ∈ s, ∏ i, q ^ c i ≤ ∑ c ∈ box, ∏ i, q ^ c i :=
        sum_le_sum_of_subset_of_nonneg (fun c hc => Fintype.mem_piFinset.2 fun i =>
          mem_image_of_mem _ hc) fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg h0 _
    _ = ∏ i : Fin ν, ∑ m ∈ s.image fun c => c i, q ^ m :=
        (prod_univ_sum (fun i => s.image fun c => c i) fun _ m => q ^ m).symm
    _ ≤ ∏ _i : Fin ν, (1 - q)⁻¹ :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg h0 _) fun _ _ =>
          sum_geom_le h0 h1 _
    _ = _ := by simp

lemma wt_cell {ν : ℕ} (c : Cell ν) : wt n ν c.k = ∏ i : Fin ν, (2 ^ c i : ℝ) ^ (n - 2 - 2 * i) := by
  rw [wt, ← Fin.prod_univ_eq_prod_range]
  simp [alOf, Cell.k]

lemma inv_wt_le {ν : ℕ} (hν : 2 * ν < n) (c : Cell ν) :
    (wt n ν c.k)⁻¹ ≤ ∏ i, (1 / 2 : ℝ) ^ c i := by
  rw [wt_cell, ← prod_inv_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  have := i.2
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (le_self_pow₀ (one_le_pow₀ one_le_two) (by omega))

lemma rpow_al_le {ν : ℕ} (hν : 1 ≤ ν) {θ : ℝ} (hθ : 0 < θ) {c : Cell ν} (hc : GoodK ν c.k) :
    alOf c.k 0 ^ (-θ) ≤ ∏ i, ((2 : ℝ) ^ (-θ / ν)) ^ c i := by
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have hq : (2 : ℝ) ^ (-θ / ν) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hν0.le)
  calc alOf c.k 0 ^ (-θ) = ∏ _i : Fin ν, ((2 : ℝ) ^ (-θ / ν)) ^ c.k 0 := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, alOf, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        congr 1; push_cast; field_simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
        pow_le_pow_of_le_one (by positivity) hq (by simpa [Cell.k] using hc.1 0 i (Nat.zero_le _))

/-- Counting through pairwise disjoint sets of translates. -/
lemma card_le_trans {ν d : ℕ} {k : ℕ → ℕ} {S T : Finset (Mat n ℤ)}
    (Tr : Mat n ℤ → Finset (Mat n ℤ)) (hsub : ∀ B ∈ S, Tr B ⊆ T)
    (hdisj : (S : Set (Mat n ℤ)).PairwiseDisjoint Tr)
    (h : ∀ B ∈ S, wt n ν k ≤ loss n d * (Tr B).card) :
    (S.card : ℝ) ≤ loss n d * (T.card * (wt n ν k)⁻¹) := by
  classical
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (wt_pos ν k)]
  calc (S.card : ℝ) * wt n ν k = ∑ _B ∈ S, wt n ν k := by simp
    _ ≤ ∑ B ∈ S, loss n d * (Tr B).card := sum_le_sum h
    _ = loss n d * (S.biUnion Tr).card := by rw [card_biUnion hdisj]; push_cast; rw [mul_sum]
    _ ≤ _ := by
        unfold loss
        gcongr
        exact biUnion_subset.2 hsub

/-! ### The cusp -/

lemma pb_smul_left (c : ℚ) (P B : Mat n ℚ) : pb (c • P) B = (c * c) • pb P B := by
  simp only [pb, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The determinant of the integral matrices in the cusp. -/
def kap (n d : ℕ) : ℤ := (d : ℤ) ^ n * (d : ℤ) ^ n

lemma kap_ne {d : ℕ} (hd : d ≠ 0) : kap n d ≠ 0 := by unfold kap; positivity

/-- The constant in the cusp bound. -/
def cuspC (n d : ℕ) (C : ℝ) : ℝ := d * d * (n * (n * (C * C)))

lemma cusp_entry {A B Z : Mat n ℤ} {ν d : ℕ} {ξ : Mat n ℚ} (hA : A.det = 1) (hB : Unimod B)
    (hd : d ≠ 0) (hξ : Basis' A ν d ξ) (hZ : castM ℚ Z = (d : ℚ) • ξ) {C X τ : ℝ} (hn : 3 ≤ n)
    (hX : 0 ≤ X) (hτ : τ ≤ 1) {k : ℕ → ℕ} {r : Fin n → ℝ} (hr : Roots τ X r)
    (hred : Red A ν C ξ k r B) (hadm : Admissible (castM ℚ A) (castM ℚ B)) :
    (pb Z B).IsSymm ∧ (pb Z B).det = kap n d ∧
      (∀ i j : Fin n, |((pb Z B) i j : ℝ)| ≤
        cuspC n d C * (cuspScale n ν (alOf k) i * cuspScale n ν (alOf k) j * X)) ∧
      Admissible (castM ℚ (Anu n ν)) (castM ℚ (pb Z B)) := by
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hM : castM ℚ (pb Z B) = ((d : ℚ) * d) • pb ξ (castM ℚ B) := by
    rw [castM_pb, hZ, pb_smul_left]
  refine ⟨isSymm_pb _ hB.1, ?_, fun i j => ?_, ?_⟩
  · have : (Z.det : ℚ) = (d : ℚ) ^ n := by rw [← castM_det, hZ, det_smul, hξ.2.1]; simp
    have : Z.det = (d : ℤ) ^ n := by exact_mod_cast this
    rw [det_pb, this, hB.2, kap]; ring
  · obtain ⟨F, ε, hF, hlen⟩ := hred
    have e : ((pb Z B) i j : ℝ) = d * d * bf (castM ℝ B) (colv (qr ξ) i) (colv (qr ξ) j) := by
      have e' : ((pb Z B) i j : ℚ) = d * d * pb ξ (castM ℚ B) i j := congrFun (congrFun hM i) j
      have e'' : pb (qr ξ) (castM ℝ B) i j = ((pb ξ (castM ℚ B) i j : ℚ) : ℝ) := by
        rw [← qr_castM, ← qr_pb, qr_apply]
      have e3 : bf (castM ℝ B) (colv (qr ξ) i) (colv (qr ξ) j) = pb (qr ξ) (castM ℝ B) i j :=
        (pb_apply _ _ _ _).symm
      rw [e3, e'']
      exact_mod_cast e'
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d * d)]
    refine (mul_le_mul_of_nonneg_left (hF.bf_le (hr.le hX hτ hn) (hlen i) (hlen j))
      (by positivity)).trans (le_of_eq ?_)
    simp only [cuspC, sc]; ring
  · refine admissible_pb hξ.inv (by rw [castM_det, hA]; simp) (by rw [castM_det, hB.2]; simp)
      one_ne_zero (mul_ne_zero hdq hdq) ?_ hM hadm
    rw [one_smul, hξ.1]; rfl

/-- The weighted count in one cusp cell. -/
lemma cusp_cell {A Z : Mat n ℤ} {ν d : ℕ} {ξ : Mat n ℚ} (hA : A.det = 1) (hn : 3 ≤ n)
    (hd : d ≠ 0) (hξ : Basis' A ν d ξ) (hZ : castM ℚ Z = (d : ℚ) • ξ) {C X τ : ℝ}
    (hX : 0 ≤ X) (hτ : τ ≤ 1) {k : ℕ → ℕ} (hk : GoodK ν k) {bound : ℝ}
    (hcount : ∀ S : Finset (Mat n ℤ),
        (∀ M ∈ S, M.IsSymm ∧ M.det = kap n d ∧
          (∀ i j : Fin n, |(M i j : ℝ)| ≤
            cuspC n d C * (cuspScale n ν (alOf k) i * cuspScale n ν (alOf k) j * X)) ∧
          Admissible (castM ℚ (Anu n ν)) (castM ℚ M)) →
        S.card * ∏ i ∈ Finset.range ν, (alOf k i ^ (n - 2 - 2 * i))⁻¹ ≤ bound)
    (T : Finset (Mat n ℤ))
    (hT : ∀ B ∈ T, Unimod B ∧ Admissible (castM ℚ A) (castM ℚ B) ∧
      ∃ r, Roots τ X r ∧ Red A ν C ξ k r B) :
    T.card * (wt n ν k)⁻¹ ≤ bound := by
  classical
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hinj : Function.Injective (pb Z) := fun B B' e => by
    have e' := congrArg (castM ℚ) e
    simp only [castM_pb, hZ, pb_smul_left] at e'
    have := congrArg (pb (binv A ν ξ)) (smul_right_injective _ (mul_ne_zero hdq hdq) e')
    simp only [pb_pb, hξ.inv, pb_one] at this
    exact castM_injective ℚ this
  have := hcount (T.image (pb Z)) fun M hM => by
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hM
    obtain ⟨h1, h2, r, hr, hred⟩ := hT B hB
    exact cusp_entry hA h1 hd hξ hZ hn hX hτ hr hred h2
  rwa [card_image_of_injective _ hinj, prod_inv_distrib] at this

end
end Inputs.BB
