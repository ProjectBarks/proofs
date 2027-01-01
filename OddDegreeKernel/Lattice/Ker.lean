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

public import OddDegreeKernel.Lattice.Bump
public import OddDegreeKernel.Reduction.Params
import all OddDegreeKernel.Lattice.Bump

/-! # The kernel count in one cell -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

open MeasureTheory Matrix Finset Filter LayerPart.Sh
open Inputs (Mat pairs)
open Inputs.BB (Bd ev_le_rpow)

noncomputable section

variable {n : ℕ}

/-- An element of `SLₙ(ℝ)` from its matrix. -/
def mkG (M : Mat n ℝ) (h : M.det = 1) : GR n := ⟨M, h⟩

theorem mt_mkG (M : Mat n ℝ) (h : M.det = 1) : mt (mkG M h) = M := rfl

theorem mt_inv' (g : GR n) : mt g⁻¹ = (mt g)⁻¹ := (inv_eq_right_inv (mt_mul_inv g)).symm

/-- The index of the small eigenvalue. -/
def k0 (hn : 3 ≤ n) : Fin n := (Tri.std hn).k

/-- The entries of the reference diagonal. -/
def dref (hn : 3 ≤ n) (X : ℝ) : Fin n → ℝ := dv (k0 hn) (fun _ ↦ 1) √X

theorem hy1 (k : Fin n) : ∀ i, i ≠ k → 1 ≤ |(fun _ : Fin n ↦ (1 : ℝ)) i| := fun _ _ ↦ by simp

theorem dref_ne (hn : 3 ≤ n) {i : Fin n} (h : i ≠ k0 hn) (X : ℝ) : dref hn X i = √X := by
  rw [dref, dv_ne h, mul_one]

theorem dref_self (hn : 3 ≤ n) (X : ℝ) : dref hn X (k0 hn) = (√X ^ (n - 1))⁻¹ := by
  rw [dref, dv_self]; simp

theorem prod_dref (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) : ∏ i, dref hn X i = 1 :=
  prod_dv (hy1 _) (Real.sqrt_pos.2 hX)

/-- `γ` lies in the cell `P₁ B d_X B P₂`. -/
def InK (hn : 3 ≤ n) (R X : ℝ) (P₁ P₂ M : Mat n ℝ) : Prop :=
  ∃ c₁ c₂ : Mat n ℝ, c₁.det = 1 ∧ c₂.det = 1 ∧ Bd R c₁ ∧ Bd R c₂ ∧
    M = P₁ * (c₁ * diagonal (dref hn X) * c₂) * P₂

/-- The kernel count at one `X`. -/
def KerAt (hn : 3 ≤ n) (R C s : ℝ) {q : ℕ} (Ev : Set (GQ n q)) (ε X : ℝ) : Prop :=
  ∀ P₁ P₂ : Mat n ℝ, P₁.det = 1 → P₂.det = 1 → Bd (X ^ s) P₁ → Bd (X ^ s) P₁⁻¹ →
    Bd (X ^ s) P₂ → Bd (X ^ s) P₂⁻¹ → ∀ S : Finset (GZ n),
      (∀ γ ∈ S, red q γ ∈ Ev ∧ InK hn R X P₁ P₂ (mt (inc γ))) →
        (S.card : ℝ) ≤ (C * dens Ev + ε) * X ^ pairs n

/-- The kernel count. -/
def KerCount (hn : 3 ≤ n) (R C s : ℝ) : Prop :=
  ∀ q : ℕ, q ≠ 0 → ∀ (Ev : Set (GQ n q)) (ε : ℝ), 0 < ε → ∀ᶠ X in atTop, KerAt hn R C s Ev ε X

theorem sqrt_pow (n : ℕ) {X : ℝ} (hX : 0 ≤ X) : √X ^ (n * (n - 1)) = X ^ pairs n := by
  rw [← Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, pow_mul, Real.sq_sqrt hX]; rfl

theorem err_le {K t m ε : ℝ} (e : ℕ) (hK : 0 ≤ K) (ht : 0 < t) (hm : t ^ (e + 1) / 2 ≤ m)
    (hε : 2 * K ≤ ε * t) : K * t ^ e / m ≤ ε := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hm)]
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (le_trans (by positivity) hε) ht
  calc K * t ^ e = 2 * K * t ^ e / 2 := by ring
    _ ≤ ε * t * t ^ e / 2 := by gcongr
    _ = ε * (t ^ (e + 1) / 2) := by ring
    _ ≤ ε * m := by gcongr

theorem card_arith {N c Y A E C d ε : ℝ} (hc : 0 < c) (hY : 0 < Y)
    (h : N * (c / Y) ≤ d * A + E) (hC : C = A / c) (hE : E / c ≤ ε) : N ≤ (C * d + ε) * Y := by
  rw [mul_div_assoc', div_le_iff₀ hY] at h
  refine le_of_mul_le_mul_right (h.trans ?_) hc
  rw [div_le_iff₀ hc] at hE
  rw [hC, show (A / c * d + ε) * Y * c = (d * A + ε * c) * Y by field_simp]
  gcongr

/-- The kernel count holds. -/
theorem kerCount (hn : 3 ≤ n) (R : ℝ) : ∃ C s : ℝ, 0 ≤ C ∧ 0 < s ∧ KerCount hn R C s := by
  obtain ⟨r, c, hr, hc, hge⟩ := exists_bump_X (Tri.std hn) hn (hy1 _) (rad n R)
  obtain ⟨K₀, hK₀, hov⟩ := exists_overlap (cc_plat (G := GR n) r)
  have hI := int_plat_pos (G := GR n) hr
  have hV := (lat (n := n)).vol_pos
  set I := ∫ g : GR n, plat r g ∂haar
  set V := (lat (n := n)).I fun _ ↦ 1
  set e := 2 * (n * n)
  set s : ℝ := 1 / 4 / (e + 1)
  have hs : 0 < s := by positivity
  refine ⟨(2 * I) ^ 2 / V / c, s, by positivity, hs, fun q hq Ev ε hε ↦ ?_⟩
  have : NeZero q := ⟨hq⟩
  set K := 2 * ((Fintype.card (GQ n q) : ℝ) * (K₀ * (1 + 1)) * (2 * I)) / c
  have hK : 0 ≤ K := by positivity
  filter_upwards [ev_le_rpow hs (max 1 (2 * K / ε)), eventually_ge_atTop (256 : ℝ),
    (Real.tendsto_sqrt_atTop.eventually (shiftX_m (Tri.std hn) hn (hy1 _)))]
    with X ht hX hm P₁ P₂ d1 d2 b1 b1' b2 b2' S hS
  have ht1 : 1 ≤ X ^ s := (le_max_left _ _).trans ht
  have hX0 : 0 < X := by linarith
  have h16 : 16 ≤ √X := Real.le_sqrt_of_sq_le (by linarith)
  have hm' : (X ^ s) ^ (e + 1) / 2 ≤ (shiftX (Tri.std hn) hn (hy1 _) √X).m := by
    refine le_trans (le_of_eq ?_) hm
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 2
    simp only [s]; push_cast; field_simp; ring
  have g1 : Bd2 (X ^ s) (mkG P₁ d1) := ⟨b1, by rwa [mt_inv']⟩
  have g2 : Bd2 (X ^ s) (mkG P₂ d2) := ⟨b2, by rwa [mt_inv']⟩
  have key := ker_count (shiftX (Tri.std hn) hn (hy1 _) √X) (cc_plat r) (plat_nonneg r)
    (plat_le r) q Ev (mkG P₁ d1) (mkG P₂ d2) (hov _ ht1 _ _ g1 g2) S fun γ hγ ↦ (hS γ hγ).1
  have hlow : (S.card : ℝ) * (c / X ^ pairs n) ≤ ∑ γ ∈ S,
      kavg (shiftX (Tri.std hn) hn (hy1 _) √X) (plat r) ((mkG P₁ d1)⁻¹ * inc γ * (mkG P₂ d2)⁻¹) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun γ hγ ↦ ?_
    obtain ⟨c₁, c₂, e1, e2, f1, f2, eq⟩ := (hS γ hγ).2
    have : inc γ = mkG P₁ d1 * (mkG c₁ e1 * dX (Tri.std hn).k (fun _ ↦ 1) √X * mkG c₂ e2) *
        mkG P₂ d2 := by
      apply sl_ext
      rw [eq, mt_mul, mt_mul, mt_mul, mt_mul, isDg_dX (hy1 _) (Real.sqrt_pos.2 hX0)]; rfl
    rw [this, show ∀ a b c : GR n, a⁻¹ * (a * b * c) * c⁻¹ = b from fun _ _ _ ↦ by group,
      ← sqrt_pow n hX0.le]
    exact hge _ h16 _ (mem_ball_of_bd f1) _ (mem_ball_of_bd f2)
  refine card_arith hc (by positivity) (hlow.trans key) rfl ?_
  have := err_le e hK (by linarith) hm'
    ((div_le_iff₀' hε).1 ((le_max_right _ _).trans ht))
  refine le_trans (le_of_eq ?_) this
  simp only [K, I]; ring

end

end DirectPart.K
