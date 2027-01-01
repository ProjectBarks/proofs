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

public import OddDegreeKernel.DirectCount.Side
import all OddDegreeKernel.DirectCount.Side

/-! # Decomposition of an element in a pair of cells -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz k0 dref InK)

lemma mul_inv1 {F : Mat n ℝ} (h : F.det = 1) : F * F⁻¹ = 1 := mul_nonsing_inv _ (by rw [h]; simp)

lemma inv_mul1 {F : Mat n ℝ} (h : F.det = 1) : F⁻¹ * F = 1 := mul_eq_one_comm.1 (mul_inv1 h)

lemma det_inv1 {F : Mat n ℝ} (h : F.det = 1) : F⁻¹.det = 1 := det_mul_of_inv (mul_inv1 h) h

lemma det_dsci {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) : (dsci (n := n) ν k).det = 1 :=
  det_mul_of_inv (dsc_mul ν k) (det_dsc hν k)

namespace Side

variable (Z : Side n)

/-- The change of coordinates from the cell to the standard coordinates. -/
def L (c : Z.Cl) : Mat n ℝ := qr c.1 * dsci Z.ν c.2.k

/-- Its inverse. -/
def Li (c : Z.Cl) : Mat n ℝ := dsc Z.ν c.2.k * qr (binv Z.A Z.ν c.1)

lemma L_mul (c : Z.Cl) (hc : Z.Ok c) : Z.L c * Z.Li c = 1 := by
  rw [L, Li, Matrix.mul_assoc, ← Matrix.mul_assoc (dsci _ _), dsci_mul, Matrix.one_mul,
    (Z.S.basis _ hc.1).inv_real]

lemma Li_mul (c : Z.Cl) (hc : Z.Ok c) : Z.Li c * Z.L c = 1 := mul_eq_one_comm.1 (Z.L_mul c hc)

lemma det_L (hodd : Odd n) (c : Z.Cl) (hc : Z.Ok c) : (Z.L c).det = 1 := by
  rw [L, det_mul, (Z.S.basis _ hc.1).det_real, det_dsci (Z.S.lt hodd).le, one_mul]

lemma det_Li (hodd : Odd n) (c : Z.Cl) (hc : Z.Ok c) : (Z.Li c).det = 1 :=
  det_mul_of_inv (Z.L_mul c hc) (Z.det_L hodd c hc)

lemma bd_L (hodd : Odd n) (c : Z.Cl) (hc : Z.Ok c) {t : ℝ} (ht : Z.al c ≤ t) :
    Bd (Z.a * t) (Z.L c) ∧ Bd (Z.a * t) (Z.Li c) := by
  obtain ⟨b1, b2⟩ := Z.S.bd _ hc.1
  have hν := (Z.S.lt hodd).le
  refine ⟨bd_mul_diag (fun i => (abs_sci_le hν hc.2 i).trans ht) b1, ?_⟩
  rw [mul_comm]
  exact bd_diag_mul' (fun i => (abs_sc_le hν hc.2 i).trans ht) b2

/-- The bounded part of a reduced frame. -/
lemma exists_core (hodd : Odd n) {c : Z.Cl} (hc : Z.Ok c) {B F : Mat n ℝ} {ε : Fin n → Bool}
    {r : Fin n → ℝ} (hF : Frame (castM ℝ Z.A) B F ε r) (hF1 : F.det = 1) (hin : Z.In c F) :
    ∃ G G' : Mat n ℝ, G.det = 1 ∧ G'.det = 1 ∧ Bd Z.C' G ∧ Bd (n * Z.C') G' ∧
      G * Z.Li c = F⁻¹ ∧ Z.L c * G' = F := by
  have hb := Z.S.basis _ hc.1
  have hν := (Z.S.lt hodd).le
  set G := F⁻¹ * Z.L c with hGdef
  have hG : pb G (diagonal (sgn ε)) = anu n Z.ν ℝ := by
    rw [hGdef, L, ← pb_pb, ← pb_pb, pb_of_inv (mul_inv1 hF1) hF.1, hb.pb_real,
      pb_of_inv (dsc_mul _ _) (pb_dsc hν _)]
  have bG : Bd Z.C' G := fun i j => by
    rw [hGdef, L, ← Matrix.mul_assoc, dsci, mul_diagonal, abs_mul,
      abs_of_pos (one_div_pos.2 (sc_pos _ _ j)), mul_one_div, div_le_iff₀ (sc_pos _ _ j)]
    exact (vbd_norm _ i).trans (hin j)
  have dG : G.det = 1 := by rw [hGdef, det_mul, det_inv1 hF1, Z.det_L hodd c hc, one_mul]
  have e : G * Z.Li c = F⁻¹ := by rw [hGdef, Matrix.mul_assoc, Z.L_mul c hc, Matrix.mul_one]
  refine ⟨G, finv Z.ν ε G, dG, det_mul_of_inv (mul_finv hG) dG, bG, bd_finv _ _ bG, e, ?_⟩
  have : G * Z.Li c * (Z.L c * finv Z.ν ε G) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Z.Li c), Z.Li_mul c hc, Matrix.one_mul, mul_finv hG]
  rw [e] at this
  calc Z.L c * finv Z.ν ε G = F * F⁻¹ * (Z.L c * finv Z.ν ε G) := by
        rw [mul_inv1 hF1, Matrix.one_mul]
    _ = F := by rw [Matrix.mul_assoc, this, Matrix.mul_one]

end Side

/-- The radius of the bounded factors. -/
def radK (Z W : Side n) : ℝ := n * W.C' + eC n * Z.C'

lemma eC_nonneg (n : ℕ) : 0 ≤ eC n := by unfold eC; positivity

/-- An element whose two frames are reduced lies in the corresponding cell of `SLₙ(ℝ)`. -/
lemma inK_of (hdeg : Deg n) (hn : 3 ≤ n) {Z W : Side n} {c : Z.Cl} {l : W.Cl} (hc : Z.Ok c)
    (hl : W.Ok l) {γ F B B' : Mat n ℝ} {ε ε' : Fin n → Bool} {r : Fin n → ℝ} {X : ℝ}
    (hX : 0 < X) (hr : Roots (1 / 8) X r) (hp : ∏ i, r i = 1) (hγ : γ.det = 1)
    (hF : Frame (castM ℝ Z.A) B F ε r) (hF1 : F.det = 1) (hin : Z.In c F)
    (hH : Frame (castM ℝ W.A) B' (dfr γ F r) ε' r) (hin' : W.In l (dfr γ F r)) :
    InK hn (radK Z W) X (W.L l) (Z.Li c) γ := by
  obtain ⟨G, -, dG, -, bG, -, eG, -⟩ := Z.exists_core hdeg.1 hc hF hF1 hin
  obtain ⟨-, G', -, dG', -, bG', -, eG'⟩ :=
    W.exists_core hdeg.1 hl hH (det_dfr hp hγ hF1) hin'
  have h1 : 0 ≤ (n : ℝ) * W.C' := mul_nonneg (Nat.cast_nonneg _) W.S.C'0
  have h2 : 0 ≤ eC n * Z.C' := mul_nonneg (eC_nonneg n) Z.S.C'0
  refine ⟨G', diagonal (ee hn X r) * G, dG', ?_, bG'.mono (le_add_of_nonneg_right h2),
    (bd_diag_mul' (ee_le hn hX hr hp) bG).mono (le_add_of_nonneg_left h1), ?_⟩
  · rw [det_mul, det_diagonal, prod_ee hn hX hp, dG, one_mul]
  · calc γ = dfr γ F r * diagonal (dd r) * F⁻¹ := (eq_dfr hp hF1).symm
      _ = W.L l * G' * (diagonal (dref hn X) * diagonal (ee hn X r)) * (G * Z.Li c) := by
          rw [eG', eG, dref_mul_ee hn hX]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- The hypotheses on the outer factors. -/
lemma outer (hodd : Odd n) {Z W : Side n} {c : Z.Cl} {l : W.Cl} (hc : Z.Ok c) (hl : W.Ok l)
    {t M : ℝ} (ht : Z.al c ≤ t) (ht' : W.al l ≤ t) (hM : Z.a * t ≤ M) (hM' : W.a * t ≤ M) :
    (W.L l).det = 1 ∧ (Z.Li c).det = 1 ∧ Bd M (W.L l) ∧ Bd M (W.L l)⁻¹ ∧ Bd M (Z.Li c) ∧
      Bd M (Z.Li c)⁻¹ := by
  obtain ⟨a1, a2⟩ := Z.bd_L hodd c hc ht
  obtain ⟨b1, b2⟩ := W.bd_L hodd l hl ht'
  rw [inv_eq_right_inv (W.L_mul l hl), inv_eq_right_inv (Z.Li_mul c hc)]
  exact ⟨W.det_L hodd l hl, Z.det_Li hodd c hc, b1.mono hM', b2.mono hM', a2.mono hM, a1.mono hM⟩

end

end DirectPart.A
