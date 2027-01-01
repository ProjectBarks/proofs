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

public import OddDegreeKernel.Reduction.Cusp
public import OddDegreeKernel.Reduction.MainCell
import all OddDegreeKernel.Reduction.Cusp
import all OddDegreeKernel.Reduction.MainCell

/-! Preparation of the points for one fixed form. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

lemma mul_adj {A : Mat n ℤ} (hA : A.det = 1) (B : Mat n ℤ) : A * (A.adjugate * B) = B := by
  rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

lemma Iso.charpoly {A δ : Mat n ℤ} (hA : A.det = 1) (hδ : Iso A δ) (B : Mat n ℤ) :
    (A.adjugate * pb δ B).charpoly = (A.adjugate * B).charpoly := by
  have h1 : δ * A.adjugate * δᵀ * A = 1 := by
    calc δ * A.adjugate * δᵀ * A = δ * A.adjugate * (pb δ A) * δ.adjugate := by
          simp only [pb, Matrix.mul_assoc, hδ.adj.1, Matrix.mul_one]
      _ = 1 := by rw [hδ.2, Matrix.mul_assoc δ, adjugate_mul, hA, one_smul, Matrix.mul_one,
          hδ.adj.1]
  have h2 : δ * A.adjugate * δᵀ = A.adjugate := by
    calc δ * A.adjugate * δᵀ = δ * A.adjugate * δᵀ * (A * A.adjugate) := by
          rw [mul_adjugate, hA, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine (charpoly_eq_of_mul_eq_mul (P := δ) (by rw [hδ.1]; simp) ?_).symm
  conv_lhs => rw [← h2]
  simp only [pb, Matrix.mul_assoc]

lemma det_castQ {A : Mat n ℤ} (hA : A.det = 1) : (castM ℚ A).det ≠ 0 := by
  rw [castM_det, hA]; simp

lemma Iso.adm {A δ B : Mat n ℤ} (hA : A.det = 1) (hB : B.det = 1) (hδ : Iso A δ)
    (h : Admissible (castM ℚ A) (castM ℚ B)) : Admissible (castM ℚ A) (castM ℚ (pb δ B)) :=
  admissible_pb (P := castM ℚ δ) (Q := castM ℚ δ.adjugate) (by rw [← castM_mul, hδ.adj.1, castM_one])
    (det_castQ hA) (det_castQ hB) one_ne_zero one_ne_zero (by rw [one_smul, ← castM_pb, hδ.2])
    (by rw [one_smul, castM_pb]) h

lemma frame_of_charpoly {A B : Mat n ℤ} (hA : Unimod A) (hB : Unimod B) {r : Fin n → ℝ}
    (hr : Function.Injective r)
    (hc : castP ℝ (A.adjugate * B).charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i))) :
    ∃ F ε, Frame (castM ℝ A) (castM ℝ B) F ε r :=
  exists_frame (T := castM ℝ (A.adjugate * B)) (castM_symm ℝ hA.1) (castM_symm ℝ hB.1)
    (by rw [castM_det, hA.2]; simp) (by rw [← castM_mul, mul_adj hA.2]) hr
    (by rw [← hc]; exact charpoly_map _ _)

/-- A point to be counted. -/
def Pt (A : Mat n ℤ) {q : ℕ} (Φ : Finset (Mat n (ZMod q))) (X : ℝ) (B : Mat n ℤ) : Prop :=
  Unimod B ∧ castM (ZMod q) B ∈ Φ ∧ Admissible (castM ℚ A) (castM ℚ B) ∧
    ∃ r : Fin n → ℝ, Roots (1 / 8) X r ∧
      castP ℝ (A.adjugate * B).charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i))

/-- Stability of `Φ`. -/
def Stable (A : Mat n ℤ) {q : ℕ} (Φ : Finset (Mat n (ZMod q))) : Prop :=
  ∀ g B : Mat n ℤ, g.det = 1 → act g A = A → Unimod B →
    castM (ZMod q) B ∈ Φ → castM (ZMod q) (act g B) ∈ Φ

lemma Stable.pb {A δ B : Mat n ℤ} {q : ℕ} {Φ : Finset (Mat n (ZMod q))} (h : Stable A Φ)
    (hδ : Iso A δ) (hB : Unimod B) (hΦ : castM (ZMod q) B ∈ Φ) : castM (ZMod q) (pb δ B) ∈ Φ := by
  have := h δᵀ B (by rw [det_transpose, hδ.1]) (by rw [act_eq_pb, transpose_transpose, hδ.2]) hB hΦ
  rwa [act_eq_pb, transpose_transpose] at this

/-- A reduced point in a cell. -/
def InCell (A : Mat n ℤ) {q : ℕ} (Φ : Finset (Mat n (ZMod q))) (ν : ℕ) (C : ℝ) (X : ℝ)
    (ξ : Mat n ℚ) (k : ℕ → ℕ) (B : Mat n ℤ) : Prop :=
  Unimod B ∧ castM (ZMod q) B ∈ Φ ∧ Admissible (castM ℚ A) (castM ℚ B) ∧
    ∃ r, Roots (1 / 8) X r ∧ Red A ν C ξ k r B

/-- The data fixed with `A`. -/
structure Setup' (A : Mat n ℤ) (ν d : ℕ) (C a : ℝ) (Ξ : Finset (Mat n ℚ))
    (T : (Fin n → Bool) → Finset (Mat n ℝ)) : Prop where
  unimod : Unimod A
  le : ν ≤ rk n
  det : (anu n ν ℝ).det = 1
  d0 : d ≠ 0
  C0 : 0 ≤ C
  a0 : 0 ≤ a
  basis : ∀ ξ ∈ Ξ, Basis' A ν d ξ
  bd : ∀ ξ ∈ Ξ, Bd a (qr ξ) ∧ Bd a (qr (binv A ν ξ))
  atlas : Atlas ν (n * (cayC n * C)) T
  cover : ∀ Ψ, Dom A Ψ → ∃ ξ ∈ Ξ, ∃ γ k, Iso A γ ∧ GoodK ν k ∧
    ∀ j, len Ψ (colv (qr (castM ℚ γ * ξ)) j) ≤ C * sc ν k j

lemma two_rk_lt (hodd : Odd n) : 2 * rk n < n := by
  obtain ⟨m, rfl⟩ := hodd; unfold rk; omega

lemma cayC_nonneg (n : ℕ) : 0 ≤ cayC n := by unfold cayC; positivity

lemma exists_setup' (hodd : Odd n) {A : Mat n ℤ} (hA : Unimod A) {ν : ℕ} (hν : ν ≤ rk n)
    {H : Mat n ℚ} (hH1 : H.det = 1) (hH : act H (castM ℚ A) = castM ℚ (Anu n ν)) :
    ∃ d C a Ξ T, Setup' A ν d C a Ξ T := by
  rw [act_eq_pb] at hH; rw [← det_transpose] at hH1
  obtain ⟨d, C, Ξ, hd, hC, hΞ, hcov⟩ := exists_cover hodd hA
    ((Nat.mul_le_mul_left 2 hν).trans (two_rk_lt hodd).le) hH1 hH
  obtain ⟨-, a, -, ha, hbd⟩ := exists_uniform Ξ
    (fun ξ _ c => Bd c (qr ξ) ∧ Bd c (qr (binv A ν ξ)))
    (fun _ _ _ _ _ _ hc h => ⟨h.1.mono hc, h.2.mono hc⟩) fun ξ _ => by
      obtain ⟨c, -, h⟩ := exists_bd (qr ξ)
      obtain ⟨c', -, h'⟩ := exists_bd (qr (binv A ν ξ))
      exact ⟨1, max c c', one_ne_zero, h.mono (le_max_left _ _), h'.mono (le_max_right _ _)⟩
  have := cayC_nonneg n
  obtain ⟨T, hT⟩ := exists_atlas' (n := n) ν (C := n * (cayC n * C)) (by positivity)
  have hN : (anu n ν ℚ).det = 1 := by
    change (castM ℚ (Anu n ν)).det = 1
    rw [← hH, det_pb, hH1, castM_det, hA.2]; simp
  refine ⟨d, C, a, Ξ, T, hA, hν, by rw [← qr_anu, qr_det, hN]; simp, hd, hC, ha, hΞ, hbd, hT, hcov⟩

namespace Setup'

variable {A : Mat n ℤ} {ν d : ℕ} {C a : ℝ} {Ξ : Finset (Mat n ℚ)}
  {T : (Fin n → Bool) → Finset (Mat n ℝ)}

lemma lt (S : Setup' A ν d C a Ξ T) (hodd : Odd n) : 2 * ν < n :=
  (Nat.mul_le_mul_left 2 S.le).trans_lt (two_rk_lt hodd)

lemma C'0 (S : Setup' A ν d C a Ξ T) : 0 ≤ n * (cayC n * C) := by
  have := S.C0; have := cayC_nonneg n; positivity

/-- Assign each point a cell and its translates. -/
lemma assign (S : Setup' A ν d C a Ξ T) (hodd : Odd n) {q : ℕ} {Φ : Finset (Mat n (ZMod q))}
    (hΦ : Stable A Φ) {X : ℝ} (hX : 0 < X) {B : Mat n ℤ} (hB : Pt A Φ X B) :
    ∃ (c : Mat n ℚ × Cell ν) (Tr : Finset (Mat n ℤ)), c.1 ∈ Ξ ∧ GoodK ν c.2.k ∧
      wt n ν c.2.k ≤ loss n d * Tr.card ∧ ∀ B' ∈ Tr,
        InCell A Φ ν (n * (cayC n * C)) X c.1 c.2.k B' ∧
          (A.adjugate * B').charpoly = (A.adjugate * B).charpoly := by
  obtain ⟨hU, hmem, hadm, r, hr, hc⟩ := hB
  have hinj := hr.inj hX (by norm_num)
  obtain ⟨F, ε, hF⟩ := frame_of_charpoly S.unimod hU hinj hc
  obtain ⟨ξ, hξ, γ, k, hγ, hk, hlen⟩ := S.cover _ (hF.dom S.unimod.2)
  obtain ⟨Tr, hTr, hTrs⟩ := exists_trans (S.lt hodd).le S.d0 (S.basis ξ hξ) hγ hF hinj hlen
  refine ⟨(ξ, fun i => k i), Tr, hξ, ?_⟩
  simp only [cell_k_eq hk]
  refine ⟨hk, hTr, fun B' h => ?_⟩
  obtain ⟨⟨δ, hδ, rfl⟩, hred⟩ := hTrs B' h
  exact ⟨⟨hδ.unimod hU, hΦ.pb hδ hU hmem, hδ.adm S.unimod.2 hU.2 hadm, r, hr, hred⟩,
    hδ.charpoly S.unimod.2 B⟩

end Setup'

end
end Inputs.BB
