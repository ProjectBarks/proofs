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

public import OddDegreeKernel.Reduction.Region
import all OddDegreeKernel.Reduction.Region

/-! Perturbed reduced pairs lie in the region of their cell. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- The change of coordinates of a chart and its inverse. -/
def lft (ν : ℕ) (ξ : Mat n ℝ) (k : ℕ → ℕ) (ε : Fin n → Bool) (G₀ : Mat n ℝ) : Mat n ℝ :=
  ξ * dsci ν k * finv ν ε G₀

def lfti (ν : ℕ) (ξi : Mat n ℝ) (k : ℕ → ℕ) (G₀ : Mat n ℝ) : Mat n ℝ := G₀ * dsc ν k * ξi

lemma lft_mul {ν : ℕ} {ξ ξi G₀ : Mat n ℝ} {ε : Fin n → Bool} (k : ℕ → ℕ) (hξ : ξ * ξi = 1)
    (hG : pb G₀ (diagonal (sgn ε)) = anu n ν ℝ) : lft ν ξ k ε G₀ * lfti ν ξi k G₀ = 1 := by
  have h1 := mul_eq_one_comm.1 (mul_finv hG)
  calc lft ν ξ k ε G₀ * lfti ν ξi k G₀ = ξ * (dsci ν k * (finv ν ε G₀ * G₀) * dsc ν k) * ξi := by
        simp only [lft, lfti, Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, dsci_mul, Matrix.mul_one, hξ]

lemma pb_lft {ν : ℕ} (hν : 2 * ν ≤ n) {A ξ G₀ : Mat n ℝ} {ε : Fin n → Bool} (k : ℕ → ℕ)
    (hξ : pb ξ A = anu n ν ℝ) (hG : pb G₀ (diagonal (sgn ε)) = anu n ν ℝ) :
    pb (lft ν ξ k ε G₀) A = diagonal (sgn ε) := by
  rw [lft, ← pb_pb, ← pb_pb, hξ, pb_of_inv (dsc_mul ν k) (pb_dsc hν k),
    pb_of_inv (mul_finv hG) hG]

/-- A normalized bound `c` for products of three matrices. -/
def m3 (n : ℕ) (a b c : ℝ) : ℝ := n * (n * (a * b) * c)

lemma m3_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ m3 n a b c := by
  unfold m3; positivity

lemma bd_lft {ν : ℕ} (hν : 2 * ν ≤ n) {k : ℕ → ℕ} (hk : GoodK ν k) {ξ G₀ : Mat n ℝ}
    {ε : Fin n → Bool} {a C : ℝ} (hξ : Bd a ξ) (hG : Bd C G₀) :
    Bd (m3 n a 1 (n * C) * alOf k 0) (lft ν ξ k ε G₀) :=
  ((hξ.mul (bd_diagonal (alOf_pos k 0).le (abs_sci_le hν hk))).mul (bd_finv ν ε hG)).mono
    (le_of_eq (by unfold m3; ring))

lemma bd_lfti {ν : ℕ} (hν : 2 * ν ≤ n) {k : ℕ → ℕ} (hk : GoodK ν k) {ξi G₀ : Mat n ℝ}
    {a C : ℝ} (hξ : Bd a ξi) (hG : Bd C G₀) :
    Bd (m3 n C 1 a * alOf k 0) (lfti ν ξi k G₀) :=
  ((hG.mul (bd_diagonal (alOf_pos k 0).le (abs_sc_le hν hk))).mul hξ).mono
    (le_of_eq (by unfold m3; ring))

/-- Perturbation of a diagonal form by a conjugate of a matrix near one. -/
lemma bd_conj_sub {F Fi x : Mat n ℝ} (hF : Fi * F = 1) {a b e : ℝ} (ha : Bd a Fi) (hb : Bd b F)
    (hx : Bd e (x - 1)) : Bd (m3 n a e b) (Fi * x * F - 1) := by
  have : Fi * x * F - 1 = Fi * (x - 1) * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hF]
  rw [this]; exact (ha.mul hx).mul hb

lemma bd_pb_sub {y D : Mat n ℝ} {a c : ℝ} (ha : a ≤ 1) (hy : Bd a (y - 1)) (hD : Bd c D) :
    Bd (3 * m3 n 1 c 1 * a) (pb y D - D) := by
  have e := pb_diff y 1 D D
  rw [pb_one, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero, transpose_one,
    Matrix.one_mul] at e
  have hy2 : Bd 2 y := by
    have := (hy.mono ha).add bd_one
    rw [sub_add_cancel] at this; norm_num at this; exact this
  rw [e]
  exact (((hy.tr.mul hD).mul hy2).add (hD.mul hy)).mono (by
    unfold m3
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : 0 ≤ a := (abs_nonneg _).trans (hy ⟨0, hn⟩ ⟨0, hn⟩)
    have h2 : 0 ≤ c := (abs_nonneg _).trans (hD ⟨0, hn⟩ ⟨0, hn⟩)
    have : (n : ℝ) * (c * a) ≤ n * (n * (c * a)) := le_mul_of_one_le_left (by positivity) h1
    nlinarith)

lemma roots_add {τ τ' X : ℝ} {r r' : Fin n → ℝ} (h : Roots τ X r) (h' : ∀ i, |r' i - r i| ≤ τ' * X)
    (hle : τ + τ' ≤ 1 / 4) (hX : 0 ≤ X) : Roots (1 / 4) X r' := fun i => by
  have := abs_sub_le (r' i) (r i) (X * yr i)
  have : (τ + τ') * X ≤ 1 / 4 * X := by gcongr
  linarith [h i, h' i]

/-- The constant controlling the perturbation. -/
def pertC (n : ℕ) (K : ℝ) : ℝ := m3 n (n * (2 * K)) 1 (n * (K * 2)) * (3 * m3 n 1 n 1 + 1)

lemma pertC_nonneg (K : ℝ) : 0 ≤ pertC n K := by
  unfold pertC m3; ring_nf; positivity

/-- The abstract perturbation step in one chart. -/
lemma pert_step {δ : ℝ} (hn : 3 ≤ n)
    (hδ : ∀ (X : ℝ) (ε : Fin n → Bool) (r : Fin n → ℝ) (M : Mat n ℝ), 0 < X →
      Roots (1 / 8) X r → Mᵀ = M → Bd (δ * X) (M - diagonal fun i => sgn ε i * r i) →
      ∃ g r', Frame (diagonal (sgn ε)) M g ε r' ∧ Bd (rho n) (g - 1) ∧
        ∀ i, |r' i - r i| ≤ 1 / 8 * X)
    {A B L Li g gi x : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} {X K e : ℝ}
    (hX : 0 < X) (hK : 0 ≤ K) (he : 0 ≤ e) (hA : A.det = 1)
    (hL : L * Li = 1) (hLA : pb L A = diagonal (sgn ε)) (bL : Bd K L) (bLi : Bd K Li)
    (hg : gi * g = 1) (hgA : pb gi (diagonal (sgn ε)) = diagonal (sgn ε))
    (bg : Bd (rho n) (gi - 1)) (hr : Roots (1 / 8) X r)
    (hB : pb (L * g) B = diagonal fun i => sgn ε i * r i)
    (hx : Bd e (x - 1)) (hxd : x.det = 1) (hBs : Bᵀ = B) (hBd : B.det = 1)
    (hsmall : pertC n K * e ≤ min δ 1) : pb L (pb x B) ∈ chart ε X := by
  have hF : (gi * Li) * (L * g) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Li, mul_eq_one_comm.1 hL, Matrix.one_mul, hg]
  have b2 : ∀ {M : Mat n ℝ}, Bd (rho n) (M - 1) → Bd 2 M := fun h => by
    have := (h.mono (rho_le n)).add bd_one
    rw [sub_add_cancel] at this; norm_num at this; exact this
  have bg' : Bd (rho n) (g - 1) := by
    rw [right_inv_eq_right_inv hg (mul_ginv hgA)]; exact bd_ginv bg
  set c := m3 n (n * (2 * K)) 1 (n * (K * 2)) with hc
  have hc0 : 0 ≤ c := m3_nonneg (by positivity) zero_le_one (by positivity)
  have hm0 : 0 ≤ m3 n 1 n 1 := m3_nonneg zero_le_one (by positivity) zero_le_one
  have hpert : pertC n K * e = c * e * (3 * m3 n 1 n 1) + c * e := by rw [pertC, ← hc]; ring
  rw [hpert] at hsmall
  have hce : 0 ≤ c * e := by positivity
  have hce' : 0 ≤ c * e * (3 * m3 n 1 n 1) := by positivity
  have hy : Bd (c * e) ((gi * Li) * x * (L * g) - 1) :=
    (bd_conj_sub hF ((b2 bg).mul bLi) (bL.mul (b2 bg')) hx).mono (le_of_eq (by rw [hc]; unfold m3; ring))
  have hdiff := bd_pb_sub (by linarith [min_le_right δ 1]) hy
    (bd_sdiag ε (by positivity) (hr.le hX.le (by norm_num) hn))
  have e1 : pb (L * g) (pb x B) = pb ((gi * Li) * x * (L * g)) (diagonal fun i => sgn ε i * r i) := by
    rw [← hB, pb_pb, pb_pb]
    congr 1
    calc x * (L * g) = (L * g) * (gi * Li) * x * (L * g) := by
          rw [mul_eq_one_comm.1 hF, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [← e1] at hdiff
  obtain ⟨g2, r', hfr, bg2, hr'⟩ := hδ X ε r _ hX hr (isSymm_pb _ (isSymm_pb _ hBs))
    (hdiff.mono (by
      have : c * e * (3 * m3 n 1 n 1) ≤ δ := by linarith [min_le_left δ 1]
      calc 3 * m3 n 1 (n * X) 1 * (c * e) = c * e * (3 * m3 n 1 n 1) * X := by unfold m3; ring
        _ ≤ δ * X := by gcongr))
  have hFA : pb (L * g) A = diagonal (sgn ε) := by rw [← pb_pb, hLA, pb_of_inv hg hgA]
  have hfr0 : Frame (pb (L * g) A) (pb (L * g) (pb x B)) g2 ε r' := by rw [hFA]; exact hfr
  have hprod : ∏ i, r' i = 1 := hfr0.of_pb.prod_eq hA (by rw [det_pb, hxd, hBd]; simp)
  have hfr' : Frame (diagonal (sgn ε)) (pb L (pb x B)) (g * g2) ε r' := by
    rw [← hLA]
    have h3 : Frame (pb g (pb L A)) (pb g (pb L (pb x B))) g2 ε r' := by
      rw [pb_pb g L, pb_pb g L]; exact hfr0
    exact h3.of_pb
  have hinv : ginv ε (g * g2) = ginv ε g2 * gi := by
    refine right_inv_eq_right_inv (mul_ginv hfr'.1) ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc g2, mul_ginv hfr.1, Matrix.one_mul,
      mul_eq_one_comm.1 hg]
  refine mem_chart hfr' ?_ (roots_add hr hr' (by norm_num) hX.le) hprod
  rw [hinv]
  exact nearIso_mul (pb_ginv hfr.1) hgA (bd_ginv bg2) bg

end
end Inputs.BB
