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

public import ThinPart.Shared.Res.Mass
public import ThinPart.Shared.Res.Upper
public import ThinPart.Shared.Residue

@[expose] public section

set_option linter.all false

/-!
# Balanced products of residues
-/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace Shared.Res

open Finset Real Module NumberField Dt Shared.Zf
open scoped Classical

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra F L]

theorem lin_le_A {K : Type} [Field K] [NumberField K] {u : ℝ} (hu : 0 < u) :
    dser (lin K) u ≤ A K u := by
  rw [A_eq hu]; linarith [dser_nonneg (wt_rest (K := K)) u]

/-- **Comparison of logarithmic derivatives.** -/
theorem exists_compare (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
      [IsGalois F L], finrank F L ≤ n → ∀ u, 0 < u →
      A L u ≤ finrank F L * A F u + C * fieldSize L ^ 8 ∧
      finrank F L * A F u ≤ A L u + (finrank F L - 1 / 2) / u + C * fieldSize L ^ 8 := by
  obtain ⟨C₀, hC₀, H₀⟩ := exists_rest_le
  obtain ⟨C₁, hC₁, H₁⟩ := exists_dser_fw_le n
  refine ⟨(n + 1) * (C₀ + C₁), by positivity, fun F L _ _ _ _ _ _ hn u hu => ?_⟩
  set h : ℝ := (finrank F L : ℝ) with hh
  set X := fieldSize L
  have hX : 1 ≤ X := one_le_two.trans (two_le_fieldSize L)
  have hX8 : X ≤ X ^ 8 := le_self_pow₀ hX (by norm_num)
  have hdX : (finrank ℚ L : ℝ) ≤ X ^ 8 := (finrank_le_fieldSize L).trans hX8
  have hh1 : 1 ≤ h := Nat.one_le_cast.2 finrank_pos
  have hhn : h ≤ n := Nat.cast_le.2 hn
  have hdeg : (finrank ℚ L : ℝ) = finrank ℚ F * h := by
    rw [hh, ← Nat.cast_mul, ← finrank_mul_finrank ℚ F L]
  have r1 := (H₀ L u hu).trans (mul_le_mul_of_nonneg_left hdX hC₀)
  have r2 := H₀ F u hu
  have r3 : h * dser (rest F) u ≤ C₀ * X ^ 8 := by
    have := mul_le_mul_of_nonneg_left r2 (show 0 ≤ h by linarith)
    rw [hdeg] at hdX
    have := mul_le_mul_of_nonneg_left hdX hC₀
    linarith
  have hX0 : 0 ≤ X ^ 8 := by positivity
  have c0 : 0 ≤ C₀ * X ^ 8 := by positivity
  have c1 : 0 ≤ C₁ * X ^ 8 := by positivity
  have c2 : 0 ≤ (n : ℝ) * (C₀ * X ^ 8) := by positivity
  constructor
  · have a1 := dser_le (wt_lin (K := L)) ((wt_lin (K := F)).mul (show 0 ≤ h by linarith)) hu
      (lin_le (F := F))
    rw [dser_mul] at a1
    have a2 := mul_le_mul_of_nonneg_left (lin_le_A (K := F) hu) (show 0 ≤ h by linarith)
    have : 0 ≤ (n : ℝ) * (C₁ * X ^ 8) := by positivity
    rw [A_eq hu]
    linarith
  · set η : ℝ := 1 / (4 * (n + 1)) with hη
    have hη0 : 0 < η := by positivity
    have a1 := dser_le ((wt_lin (K := F)).mul (show 0 ≤ h by linarith))
      (Wt.sum univ fun g _ => wt_fw (F := F) (L := L) g) hu (mul_lin_le (F := F))
    rw [dser_mul, dser_sum _ (fun g _ => wt_fw g) hu, ← add_sum_erase _ _ (mem_univ 1),
      show fw (1 : L ≃ₐ[F] L) = lin L from funext fw_one] at a1
    have a2 := sum_le_sum (s := univ.erase (1 : L ≃ₐ[F] L)) fun g hg =>
      H₁ F L g (ne_of_mem_erase hg) u hu
    have hcard : ((univ.erase (1 : L ≃ₐ[F] L)).card : ℝ) = h - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank, Nat.cast_sub finrank_pos, Nat.cast_one]
    rw [sum_const, nsmul_eq_mul, hcard] at a2
    have a3 : (h - 1) * (1 + η) ≤ h - 1 / 2 := by
      have : (h - 1) * η ≤ 1 / 2 := by
        rw [hη, mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have a4 : (h - 1) * ((1 + η) / u) ≤ (h - 1 / 2) / u := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right a3 hu.le
    have a5 : (h - 1) * (C₁ * X ^ 8) ≤ n * (C₁ * X ^ 8) :=
      mul_le_mul_of_nonneg_right (by linarith) c1
    rw [A_eq (K := F) hu]
    linarith [lin_le_A (K := L) hu]

theorem Data.Model.mono {D : Data} {b E E' T : ℝ} (h : D.Model b E T) (hE : E ≤ E') :
    D.Model b E' T := ⟨h.1, fun u hu huT => (h.2 u hu huT).trans (by linarith)⟩

theorem dsc_le : dsc F ≤ dsc L := by
  unfold dsc
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast Int.le_of_dvd (abs_pos.2 (discr_ne_zero L))
    ((abs_dvd_abs _ _).2 (discr_dvd_discr F L))

theorem log_dsc (K : Type) [Field K] [NumberField K] :
    log (dsc K) = log |(discr K : ℝ)| := rfl

theorem log_dsc_le : log (dsc F) ≤ log (dsc L) :=
  log_le_log (one_pos.trans_le one_le_dsc) dsc_le

theorem finrank_le' : (finrank ℚ F : ℝ) ≤ finrank ℚ L :=
  Nat.cast_le.2 (finrank_mul_finrank ℚ F L ▸ Nat.le_mul_of_pos_right _ finrank_pos)

theorem fieldSize_le : fieldSize F ≤ fieldSize L := by
  unfold fieldSize
  have := log_dsc_le (F := F) (L := L)
  have := finrank_le' (F := F) (L := L)
  rw [log_dsc, log_dsc] at *
  linarith

theorem Q_bounds {K : Type} [Field K] [NumberField K] {u W : ℝ} (hu : 0 < u)
    (h : log (zeta K u) ≤ W) :
    0 ≤ (data K).Q u - log u ∧ (data K).Q u - log u ≤ W := by
  have e : (data K).Q u - log u = log (zeta K u) := by
    simp only [data]; rw [log_mul hu.ne' (zeta_pos hu).ne']; ring
  rw [e]
  exact ⟨log_nonneg (one_le_zeta hu), by linarith⟩

/-- A multiple of `log X` is absorbed by any multiple of `X`. -/
theorem exists_log_absorb {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℝ, 1 ≤ X → a * log X ≤ w * X + K := by
  refine ⟨|a * log (a / w)|, abs_nonneg _, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have h := log_le_sub_one_of_pos (show 0 < w / a * X by positivity)
  rw [log_mul (by positivity) hX0.ne', log_div hw.ne' ha.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (w / a * X - 1) = w * X - a := by field_simp
  have e2 : a * log (a / w) = -(a * (log w - log a)) := by rw [log_div ha.ne' hw.ne']; ring
  have := le_abs_self (a * log (a / w))
  linarith

/-- **Two residues in a Galois extension of bounded degree.** -/
theorem exists_abs_sub_le (n : ℕ) {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
      [IsGalois F L], finrank F L ≤ n →
      |log (dedekindZeta_residue L) - log (dedekindZeta_residue F)| ≤
        v * log (dsc L) + C * finrank ℚ L := by
  obtain ⟨c, hc⟩ := exists_model_data
  obtain ⟨C, hC, H⟩ := exists_compare n
  have hv2 : 0 < v / 2 := by positivity
  obtain ⟨C', hC', H'⟩ := exists_log_zeta_le hv2 (by linarith)
  obtain ⟨K, hK0, hKX⟩ := exists_log_absorb (a := (c + 8 : ℕ)) (by positivity) hv2
  set N : ℝ := n + 1 with hN
  have hN1 : 1 ≤ N := by simp [hN]
  have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
  have hK : 0 ≤ log (1152 * N ^ 3) := log_nonneg (by linarith)
  set K₁ : ℝ := 768 * N ^ 3 * (2 * N * (200 + C) + 1 / v) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨log (1152 * N ^ 3) + 9 + C' + K₁ + K, by positivity, fun F L _ _ _ _ _ _ hn => ?_⟩
  set X := fieldSize L
  have hX : 1 ≤ X := one_le_two.trans (two_le_fieldSize L)
  have hXF : 0 ≤ fieldSize F := zero_le_two.trans (two_le_fieldSize F)
  set E₀ := X ^ c
  have hE₀ : 1 ≤ E₀ := one_le_pow₀ hX
  obtain ⟨b, hb⟩ := hc L E₀ le_rfl
  obtain ⟨b', hb'⟩ := hc F E₀ (pow_le_pow_left₀ hXF fieldSize_le c)
  set E := 200 * E₀ + C * X ^ 8 with hE
  have hCX : 0 ≤ C * X ^ 8 := by positivity
  have hE0 : 0 < E := by linarith
  set G := 2 * N * E + 1 / v with hG
  have hNE : E ≤ N * E := le_mul_of_one_le_left hE0.le hN1
  have hv' : 0 < 1 / v := by positivity
  have hG0 : 0 < G := by linarith
  set s := Data.scl N G with hs
  have hs0 : 0 < s := by rw [hs, Data.scl]; positivity
  have hsG : s * G ≤ 1 := by
    rw [hs, Data.scl, div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
  have hsv : s ≤ v := by
    have : s * (1 / v) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hs0.le) hsG
    rwa [mul_one_div, div_le_one hv] at this
  have hsE : E * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show E ≤ G by linarith) hs0.le
    linarith
  have hT : 1 / (16 * N * G) ≤ 1 / (16 * E₀) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : G ≤ N * G := le_mul_of_one_le_left hG0.le hN1
    linarith
  have hl0 : 0 ≤ log (dsc L) := log_nonneg one_le_dsc
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have hls : -log s ≤ v / 2 * log (dsc L) + (K₁ + K + 1) * finrank ℚ L := by
    have p1 : X ^ c ≤ X ^ (c + 8) := pow_le_pow_right₀ hX (by omega)
    have p2 : X ^ 8 ≤ X ^ (c + 8) := pow_le_pow_right₀ hX (by omega)
    have p3 : 1 ≤ X ^ (c + 8) := one_le_pow₀ hX
    have p4 : E ≤ (200 + C) * X ^ (c + 8) := by
      have := mul_le_mul_of_nonneg_left p2 hC
      rw [hE]; change 200 * X ^ c + _ ≤ _; linarith
    have p5 : 768 * N ^ 3 * G ≤ K₁ * X ^ (c + 8) := by
      have := mul_le_mul_of_nonneg_left p4 (show 0 ≤ 2 * N by positivity)
      have := le_mul_of_one_le_right hv'.le p3
      rw [hK₁, mul_assoc (768 * N ^ 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hG]; linarith
    have p6 : -log s = log (768 * N ^ 3 * G) := by rw [hs, Data.scl, one_div, log_inv, neg_neg]
    have p7 := log_le_log (by positivity) p5
    rw [log_mul hK₁0.ne' (by positivity), log_pow] at p7
    have p8 := hKX X hX
    have p9 : X = finrank ℚ L + log (dsc L) + 1 := by rw [log_dsc]; rfl
    have p10 := log_le_sub_one_of_pos hK₁0
    have p11 := le_mul_of_one_le_right (show 0 ≤ K₁ + K + 1 / 2 by linarith) hd
    have p12 : v / 2 * (finrank ℚ L + 1) ≤ 1 / 2 * (finrank ℚ L + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [p9] at p7 p8
    linarith
  set W := v * log (dsc L) + (C' + K₁ + K + 1) * finrank ℚ L with hW
  have hsv2 : s ≤ v / 2 := by
    have : s * (1 / v) * 2 ≤ 1 := by
      rw [hs, Data.scl, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      have : 1 / v ≤ G := by linarith
      nlinarith
    rw [mul_one_div, div_mul_eq_mul_div, div_le_one hv] at this; linarith
  have w1 := Q_bounds (K := L) (W := W) hs0
    (by have := H' L s hs0 hsv2; rw [hW, log_dsc] at *; linarith)
  have w2 := Q_bounds (K := F) (W := W) hs0 (by
    have := H' F s hs0 hsv2
    have := mul_le_mul_of_nonneg_left (log_dsc_le (F := F) (L := L)) hv2.le
    have := mul_le_mul_of_nonneg_left (finrank_le' (F := F) (L := L)) hC'
    rw [hW]; rw [log_dsc, log_dsc] at *; linarith)
  have key := Data.abs_q0_sub_le_of_compare (n := N) (h := finrank F L) (F := G)
    (hb.mono (show 200 * E₀ ≤ E by linarith)) (hb'.mono (show 200 * E₀ ≤ E by linarith))
    (Nat.one_le_cast.2 finrank_pos) ((Nat.cast_le.2 hn).trans (by linarith)) hE0 (by linarith) hT
    (fun u hu _ => by
      change A L u ≤ _ * A F u + E
      linarith [(H F L hn u hu).1])
    (fun u hu _ => by
      change _ * A F u ≤ A L u + _ + E
      linarith [(H F L hn u hu).2]) w1 w2
  rw [← hs] at key
  have := le_mul_of_one_le_right (show 0 ≤ log (1152 * N ^ 3) + 8 by linarith) hd
  change |log (dedekindZeta_residue L) - log (dedekindZeta_residue F)| ≤ _ at key
  rw [hW] at key
  linarith

theorem neg_le_sum {ι : Type*} [Fintype ι] (c : ι → ℤ) (x : ι → ℝ) (y Δ : ℝ)
    (hc : ∑ i, c i = 0) (hx : ∀ i, |y - x i| ≤ Δ) :
    -((∑ i, |c i| : ℤ) * Δ) ≤ ∑ i, (c i : ℝ) * x i := by
  have h0 : ∑ i, (c i : ℝ) * y = 0 := by rw [← sum_mul, ← Int.cast_sum, hc]; simp
  have : ∑ i, -(|(c i : ℝ)| * Δ) ≤ ∑ i, ((c i : ℝ) * x i - c i * y) := sum_le_sum fun i _ => by
    rw [← mul_sub, neg_le]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
  rw [sum_sub_distrib, h0, sub_zero, sum_neg_distrib, ← sum_mul] at this
  push_cast
  exact this

end Shared.Res

namespace Shared

open Finset Real Module NumberField Res Res.Dt

theorem residueC : ResidueC := by
  classical
  intro n B ε hε
  set v := min 1 (ε / (B + 1)) with hvd
  have hv : 0 < v := lt_min one_pos (by positivity)
  obtain ⟨C, hC, H⟩ := exists_abs_sub_le n hv (min_le_left _ _)
  refine ⟨B * C * n, by positivity, fun k L _ _ _ _ _ _ hn c hc hB => ?_⟩
  set Δ := v * log (dsc L) + C * finrank ℚ L with hΔ
  have hl0 : 0 ≤ log (dsc L) := log_nonneg one_le_dsc
  have hΔ0 : 0 ≤ Δ := by positivity
  have key := neg_le_sum c (fun H' => log (dedekindZeta_residue (IntermediateField.fixedField H')))
    (log (dedekindZeta_residue L)) Δ hc fun H' => by
      have : IsGalois (IntermediateField.fixedField H') L :=
        IsGalois.tower_top_of_isGalois k _ L
      exact H _ L ((finrank_mul_finrank k (IntermediateField.fixedField H') L ▸
        Nat.le_mul_of_pos_left _ finrank_pos).trans hn)
  have hpos : ∀ H' : Subgroup (L ≃ₐ[k] L),
      0 < dedekindZeta_residue (IntermediateField.fixedField H') := fun _ =>
    dedekindZeta_residue_pos _
  have hprod : 0 < ∏ H', dedekindZeta_residue (IntermediateField.fixedField H') ^ c H' :=
    prod_pos fun H' _ => zpow_pos (hpos H') _
  have hD : 0 < |(discr L : ℝ)| := one_pos.trans_le one_le_dsc
  rw [← log_le_log_iff (by positivity) hprod, log_prod fun H' _ => (zpow_pos (hpos H') _).ne',
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hD]
  simp only [log_zpow]
  refine le_trans ?_ key
  have h1 : ((∑ H', |c H'| : ℤ) : ℝ) * Δ ≤ B * Δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hΔ0
  have h2 : (B : ℝ) * v ≤ ε := by
    have : v * (B + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 hl0
  have h4 : (finrank ℚ L : ℝ) ≤ n * finrank ℚ k := by
    rw [← finrank_mul_finrank ℚ k L, mul_comm (finrank ℚ k)]
    exact_mod_cast Nat.mul_le_mul_right _ hn
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ B * C by positivity)
  clear key
  rw [hΔ] at h1 ⊢
  simp only [log_dsc] at h1 h3 ⊢
  linarith

end Shared
end
