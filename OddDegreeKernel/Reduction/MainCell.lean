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

public import OddDegreeKernel.Reduction.Body
import all OddDegreeKernel.Reduction.Body

/-! The count in one cell of the main body. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- The conclusion of `perturb`. -/
def Pert (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (X : ℝ) (ε : Fin n → Bool) (r : Fin n → ℝ) (M : Mat n ℝ), 0 < X →
    Roots (1 / 8) X r → Mᵀ = M → Bd (δ * X) (M - diagonal fun i => sgn ε i * r i) →
    ∃ g r', Frame (diagonal (sgn ε)) M g ε r' ∧ Bd (rho n) (g - 1) ∧
      ∀ i, |r' i - r i| ≤ 1 / 8 * X

/-- An atlas of charts. -/
structure Atlas (ν : ℕ) (C : ℝ) (T : (Fin n → Bool) → Finset (Mat n ℝ)) : Prop where
  mem : ∀ ε, ∀ G ∈ T ε, pb G (diagonal (sgn ε)) = anu n ν ℝ ∧ Bd C G
  cov : ∀ ε G, pb G (diagonal (sgn ε)) = anu n ν ℝ → Bd C G →
    ∃ G₀ ∈ T ε, Bd (rho n) (G * finv ν ε G₀ - 1)

lemma exists_atlas' (ν : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∃ T, Atlas (n := n) ν C T := by
  choose T h1 h2 using fun ε : Fin n → Bool => exists_atlas ν ε hC
  exact ⟨T, h1, h2⟩

/-- The size of the changes of coordinates, relative to `al 0`. -/
def kC (n : ℕ) (a C : ℝ) : ℝ := m3 n a 1 (n * C) + m3 n C 1 a

lemma kC_nonneg {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) : 0 ≤ kC n a C :=
  add_nonneg (m3_nonneg ha zero_le_one (by positivity)) (m3_nonneg hC zero_le_one ha)

lemma pertC_mul (K t : ℝ) : pertC n (K * t) = pertC n K * t ^ 2 := by unfold pertC m3; ring

/-- The constant in the lower bound for the height. -/
def htC (n : ℕ) (K : ℝ) : ℝ := 1 / (2 * (n * m3 n K 1 K + 1))

lemma htC_pos {K : ℝ} (hK : 0 ≤ K) : 0 < htC n K := by
  have := m3_nonneg (n := n) hK zero_le_one hK; unfold htC; positivity

section
variable {A : Mat n ℤ} {ν d : ℕ} {ξ : Mat n ℚ} {a C X : ℝ} {k : ℕ → ℕ}
  {T : (Fin n → Bool) → Finset (Mat n ℝ)}

lemma bd_lft' (hν : 2 * ν ≤ n) (hk : GoodK ν k) (ha : 0 ≤ a) (hC : 0 ≤ C) (bξ : Bd a (qr ξ))
    (bξi : Bd a (qr (binv A ν ξ))) {ε : Fin n → Bool} {G₀ : Mat n ℝ} (bG : Bd C G₀) :
    Bd (kC n a C * alOf k 0) (lft ν (qr ξ) k ε G₀) ∧
      Bd (kC n a C * alOf k 0) (lfti ν (qr (binv A ν ξ)) k G₀) := by
  have := alOf_pos k 0
  have h1 := m3_nonneg (n := n) ha zero_le_one (by positivity : (0 : ℝ) ≤ n * C)
  have h2 := m3_nonneg (n := n) hC zero_le_one ha
  constructor
  · refine (bd_lft hν hk bξ bG).mono ?_; unfold kC; gcongr; linarith
  · refine (bd_lfti hν hk bξi bG).mono ?_; unfold kC; gcongr; linarith

lemma region_bounds (hn : 5 ≤ n) (hν : 2 * ν ≤ n) (hξ : Basis' A ν d ξ) (hk : GoodK ν k)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (bξ : Bd a (qr ξ)) (bξi : Bd a (qr (binv A ν ξ)))
    (hT : Atlas ν C T) (hX : 0 ≤ X) {t : ℝ} (ht : alOf k 0 ≤ t) :
    (∃ M : ℝ, ∀ B ∈ region ν (qr ξ) k T X, ∀ i j, |B i j| ≤ M) ∧
      ∀ B ∈ region ν (qr ξ) k T X, Unimod B → ∃ i j, htC n (kC n a C) * X / t ^ 2 ≤ |B i j| := by
  have hK := kC_nonneg (n := n) ha hC
  have hal := alOf_pos k 0
  have ht0 : 0 < t := hal.trans_le ht
  have hmem : ∀ B ∈ region ν (qr ξ) k T X, ∃ ε G₀, G₀ ∈ T ε ∧
      pb (lft ν (qr ξ) k ε G₀) B ∈ chart ε X := fun B hB => by
    simp only [region, Set.mem_iUnion] at hB
    obtain ⟨ε, G₀, h, h'⟩ := hB; exact ⟨ε, G₀, h, h'⟩
  constructor
  · refine ⟨m3 n (kC n a C * alOf k 0) (n * (n * (2 * (n * X)) * 2)) (kC n a C * alOf k 0),
      fun B hB => ?_⟩
    obtain ⟨ε, G₀, hG, hc⟩ := hmem B hB
    have := (bd_lft' (ε := ε) hν hk ha hC bξ bξi (hT.mem ε G₀ hG).2).2.pb (bd_chart (by omega) hX hc)
    rwa [pb_pb, lft_mul k hξ.inv_real (hT.mem ε G₀ hG).1, pb_one] at this
  · intro B hB _
    obtain ⟨ε, G₀, hG, hc⟩ := hmem B hB
    by_contra hno
    push Not at hno
    have hpos := htC_pos (n := n) hK
    have hH : 0 ≤ htC n (kC n a C) * X / t ^ 2 := by positivity
    have bB : Bd (htC n (kC n a C) * X / t ^ 2) B := fun i j => (hno i j).le
    have bL : Bd (kC n a C * t) (lft ν (qr ξ) k ε G₀) :=
      (bd_lft' hν hk ha hC bξ bξi (hT.mem ε G₀ hG).2).1.mono (by gcongr)
    have := chart_height hn hX hc (bL.pb bB)
    have hm := m3_nonneg (n := n) hK zero_le_one hK
    have e : (n : ℝ) * (n * (n * (kC n a C * t * (htC n (kC n a C) * X / t ^ 2)) *
        (kC n a C * t))) = n * m3 n (kC n a C) 1 (kC n a C) * htC n (kC n a C) * X := by
      unfold m3; field_simp
    rw [e] at this
    have hlt : (n : ℝ) * m3 n (kC n a C) 1 (kC n a C) * htC n (kC n a C) < 1 / 2 := by
      unfold htC; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    rcases hX.eq_or_lt with h0 | h0
    · obtain ⟨i, j⟩ := (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : Fin n × Fin n)
      have := hno i j; rw [← h0] at this; simp at this; linarith [abs_nonneg (B i j)]
    · nlinarith

lemma mem_region {δ : ℝ} (hn : 3 ≤ n) (hδ : Pert n δ) (hA : A.det = 1) (hν : 2 * ν ≤ n)
    (hξ : Basis' A ν d ξ) (hk : GoodK ν k) (ha : 0 ≤ a) (hC : 0 ≤ C) (bξ : Bd a (qr ξ))
    (bξi : Bd a (qr (binv A ν ξ))) (hT : Atlas ν C T) (hX : 0 < X) {e : ℝ} (he : 0 ≤ e)
    (hsmall : pertC n (kC n a C) * alOf k 0 ^ 2 * e ≤ min δ 1) {r : Fin n → ℝ}
    (hr : Roots (1 / 8) X r) {B : Mat n ℤ} (hB : Unimod B) (hred : Red A ν C ξ k r B)
    {x : Mat n ℝ} (hx : NearOne e x) : act x (castM ℝ B) ∈ region ν (qr ξ) k T X := by
  obtain ⟨F, ε, hF, hlen⟩ := hred
  set G := F⁻¹ * qr ξ * dsci ν k with hGdef
  have hFi : F * F⁻¹ = 1 := mul_nonsing_inv _ hF.isUnit
  have hG : pb G (diagonal (sgn ε)) = anu n ν ℝ := by
    rw [hGdef, ← pb_pb, ← pb_pb, pb_of_inv hFi hF.1, hξ.pb_real,
      pb_of_inv (dsc_mul ν k) (pb_dsc hν k)]
  have bG : Bd C G := fun i j => by
    rw [hGdef, dsci, mul_diagonal, abs_mul, abs_of_pos (one_div_pos.2 (sc_pos ν k j)),
      mul_one_div, div_le_iff₀ (sc_pos ν k j)]
    exact (vbd_norm _ i).trans (hlen j)
  obtain ⟨G₀, hG₀, bgi⟩ := hT.cov ε G hG bG
  obtain ⟨hG0, bG0⟩ := hT.mem ε G₀ hG₀
  obtain ⟨bL, bLi⟩ := bd_lft' hν hk ha hC bξ bξi bG0
  have hL := lft_mul k hξ.inv_real hG0
  have hLA := pb_lft hν k hξ.pb_real hG0
  set L := lft ν (qr ξ) k ε G₀
  set Li := lfti ν (qr (binv A ν ξ)) k G₀
  have hgi : G * finv ν ε G₀ = F⁻¹ * L := by
    simp only [L, lft, hGdef, Matrix.mul_assoc]
  have hg : G * finv ν ε G₀ * (Li * F) = 1 := by
    rw [hgi, Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, mul_eq_one_comm.1 hFi]
  have hgA : pb (G * finv ν ε G₀) (diagonal (sgn ε)) = diagonal (sgn ε) := by
    rw [← pb_pb, hG, pb_of_inv (mul_finv hG0) hG0]
  have hLg : L * (Li * F) = F := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  simp only [region, Set.mem_iUnion]
  refine ⟨ε, G₀, hG₀, ?_⟩
  change pb L (act x (castM ℝ B)) ∈ chart ε X
  rw [act_eq_pb]
  refine pert_step hn hδ hX (mul_nonneg (kC_nonneg ha hC) (alOf_pos k 0).le) he
    (by rw [castM_det, hA]; simp) hL hLA bL bLi hg hgA bgi hr (by rw [hLg]; exact hF.2)
    (by rw [← transpose_one (n := Fin n) (α := ℝ), ← transpose_sub]; exact fun i j => (hx.2 j i).1) (by rw [det_transpose, hx.1]) (castM_symm ℝ hB.1)
    (by rw [castM_det, hB.2]; simp) ?_
  rwa [pertC_mul]

end

end
end Inputs.BB
