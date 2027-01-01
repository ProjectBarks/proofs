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

public import OddDegreeKernel.Zeta.Split
import all OddDegreeKernel.Zeta.Split

/-! # Choice of the window and the lower bound -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open NumberField Module Finset Ideal Real

noncomputable section

theorem log_two_pow (m : ℕ) : log ((2 : ℝ) ^ m) = m * log 2 := log_pow _ _

/-- `f D` is at most `C D ^ e`. -/
def PolyB (f : ℝ → ℝ) : Prop := ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ D, 1 ≤ D → 0 ≤ f D ∧ f D ≤ C * D ^ e

theorem PolyB.const {c : ℝ} (hc : 0 ≤ c) : PolyB fun _ => c :=
  ⟨c + 1, 0, by linarith, fun D _ => ⟨hc, by simp⟩⟩

theorem PolyB.id : PolyB fun D => D := ⟨1, 1, le_rfl, fun D hD => ⟨by linarith, by simp⟩⟩

theorem PolyB.add {f g : ℝ → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB fun D => f D + g D := by
  obtain ⟨C, e, hC, hf⟩ := hf
  obtain ⟨C', e', hC', hg⟩ := hg
  refine ⟨C + C', e + e', by linarith, fun D hD => ⟨add_nonneg (hf D hD).1 (hg D hD).1, ?_⟩⟩
  rw [add_mul]
  exact add_le_add ((hf D hD).2.trans (by gcongr; omega)) ((hg D hD).2.trans (by gcongr; omega))

theorem PolyB.mul {f g : ℝ → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB fun D => f D * g D := by
  obtain ⟨C, e, hC, hf⟩ := hf
  obtain ⟨C', e', hC', hg⟩ := hg
  refine ⟨C * C', e + e', one_le_mul_of_one_le_of_one_le hC hC', fun D hD =>
    ⟨mul_nonneg (hf D hD).1 (hg D hD).1, ?_⟩⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hf D hD).2 (hg D hD).2 (hg D hD).1 (by positivity)

theorem PolyB.pow {f : ℝ → ℝ} (hf : PolyB f) (j : ℕ) : PolyB fun D => f D ^ j := by
  obtain ⟨C, e, hC, hf⟩ := hf
  refine ⟨C ^ j, e * j, one_le_pow₀ hC, fun D hD => ⟨pow_nonneg (hf D hD).1 _, ?_⟩⟩
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (hf D hD).1 (hf D hD).2 _

theorem PolyB.mono {f : ℝ → ℝ} (hf : PolyB f) (m₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D, 3 ≤ D → ∃ m : ℕ, m₀ ≤ m ∧ 1 ≤ m ∧ (m : ℝ) ≤ A * log D ∧
      f D ≤ 2 ^ m ∧ log (f D) ≤ m := by
  obtain ⟨C, e, hC, hf⟩ := hf
  have hl2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hlC := log_nonneg hC
  refine ⟨m₀ + 2 * log C + 2 * e + 3, by positivity, fun D hD => ?_⟩
  have hlD : 1 ≤ log D := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = log C + e * log D := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hft : log (C * D ^ e) = t := by
    rw [log_mul (by linarith) (by positivity), log_pow, ht]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = m₀ + ⌈2 * t⌉₊ + 1 := ⟨_, rfl⟩
  have hm1 : (m₀ : ℝ) + 2 * t + 1 ≤ m := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (2 * t)]
  have hm2 : (m : ℝ) ≤ m₀ + 2 * t + 2 := by
    rw [hm]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * t by positivity)]
  have hm00 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  obtain ⟨f0, f1⟩ := hf D (by linarith)
  refine ⟨m, by omega, by omega, ?_, f1.trans ?_, ?_⟩
  · rw [ht] at hm2
    nlinarith
  · rw [← log_le_log_iff (by positivity) (by positivity), hft, log_two_pow]
    nlinarith
  · rcases f0.eq_or_lt with h | h
    · rw [← h, log_zero]; positivity
    · have := log_le_log h f1; linarith

theorem polyB_thr (n : ℕ) : PolyB (thr n) :=
  ((PolyB.const (by positivity)).mul PolyB.id).mul
    (((PolyB.const (by norm_num)).mul ((PolyB.const (Nat.cast_nonneg n)).mul
      (((PolyB.const (by positivity)).mul PolyB.id).pow n))).pow n)

/-- The class number formula, as an upper bound for the residue. -/
theorem residue_mul_sqrt_le (L : Type*) [Field L] [NumberField L] :
    dedekindZeta_residue L * √(dsc L) ≤
      4 ^ finrank ℚ L * (classNumber L * Units.regulator L) := by
  have hs : 0 < √(dsc L) := Real.sqrt_pos.2 (one_pos.trans_le one_le_dsc)
  have hw : (1 : ℝ) ≤ Units.torsionOrder L := by exact_mod_cast Units.torsionOrder_pos L
  have hR : 0 ≤ (classNumber L : ℝ) * Units.regulator L :=
    mul_nonneg (Nat.cast_nonneg _) (Units.regulator_pos L).le
  have hA : (2 : ℝ) ^ InfinitePlace.nrRealPlaces L * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces L
      ≤ 4 ^ finrank ℚ L := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank L, pow_add, pow_mul]
    gcongr
    · norm_num
    · linarith [Real.pi_lt_four]
  have : dedekindZeta_residue L * √(dsc L) =
      2 ^ InfinitePlace.nrRealPlaces L * (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces L *
        (classNumber L * Units.regulator L) / Units.torsionOrder L := by
    rw [dedekindZeta_residue_def, ← dsc]
    field_simp
  rw [this]
  exact (div_le_self (by positivity) hw).trans (mul_le_mul_of_nonneg_right hA hR)

theorem combine {c A B m l s κ h : ℝ} (hc : 0 < c) (hA : 0 < A) (hB : 0 < B) (hm : 0 < m)
    (hml : m ≤ A * l) (hs : 0 ≤ s) (hκ : c / m ≤ κ) (hh : κ * s ≤ B * h) :
    c / (A * B) * s / l ≤ h := by
  have hl : 0 < l := pos_of_mul_pos_right (hm.trans_le hml) hA.le
  have h1 : c / (A * l) ≤ κ := (div_le_div_of_nonneg_left hc.le hm hml).trans hκ
  refine le_of_mul_le_mul_left ?_ hB
  calc B * (c / (A * B) * s / l) = c / (A * l) * s := by field_simp
    _ ≤ κ * s := mul_le_mul_of_nonneg_right h1 hs
    _ ≤ B * h := hh

/-- The coefficient in the uniform bound for the additive errors. -/
def errK (n : ℕ) : ℕ := 1000 * (n + 1) ^ 3 * (n ^ n + 1) ^ 2

theorem err_le {n g : ℕ} {D : ℝ} (hg : 1 ≤ g) (hgG : g ≤ n ^ n) (hD : 1 ≤ D) :
    badE n g D + 2 * autE n g D + 3 ≤ errK n * (1 + log (primB n D)) := by
  have hP : 1 ≤ primB n D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hD
  have hP0 : 0 < primB n D := by linarith
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hgG' : (g : ℝ) ≤ (n ^ n : ℕ) := by exact_mod_cast hgG
  have hl := log_nonneg hP
  have hlg : log g ≤ g := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hl2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  unfold badE autE nodeE basB errK
  rw [log_mul (by norm_num) hP0.ne', log_mul (x := 2 * 2) (by norm_num) (by positivity),
    log_mul (x := (g : ℝ)) (by linarith) (by positivity), log_mul (by norm_num) (by norm_num), log_pow]
  push_cast at hgG' ⊢
  generalize ((n : ℝ) ^ n) = G at *
  generalize log (primB n D) = l at *
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hG : 1 ≤ G := hg1.trans hgG'
  have h1 : (g : ℝ) * (n * n * (log 2 + l)) ≤ G * (n * n * (1 + l)) := by gcongr
  have h2 : (g : ℝ) * (log 2 + log 2 + (log g + n * n * l)) ≤ G * (1 + 1 + (G + n * n * l)) := by
    have : 0 ≤ log g := log_nonneg hg1
    have : 0 ≤ log 2 := log_nonneg one_le_two
    gcongr
    linarith
  have h3 : (n : ℝ) * g * g ≤ n * G * G := by gcongr
  -- Each term is at most `X = (n + 1) ^ 3 * (G + 1) ^ 2 * (1 + l)`.
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (n + 1) ^ 3 * (G + 1) ^ 2 * (1 + l) := ⟨_, rfl⟩
  have hN : (n : ℝ) * n + n + 1 ≤ (n + 1) ^ 3 := by nlinarith [mul_nonneg hn (mul_nonneg hn hn)]
  have hM : G * G + G + 1 ≤ (G + 1) ^ 2 := by nlinarith
  have hGG : 0 ≤ G * G := by positivity
  have hnn : 0 ≤ (n : ℝ) * n := by positivity
  have bound : ∀ u v w : ℝ, 0 ≤ u → u ≤ (n + 1) ^ 3 → 0 ≤ v → v ≤ (G + 1) ^ 2 → 0 ≤ w →
      w ≤ 1 + l → u * v * w ≤ X := fun u v w hu hu' hv hv' hw hw' => by
    rw [hX]; gcongr
  have c1 := bound (n * n) G (1 + l) hnn (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl
  have c2 := bound (n * n) G l hnn (by linarith) (by linarith) (by linarith) hl (by linarith)
  have c3 := bound n (G * G) 1 hn (by linarith) hGG (by linarith) zero_le_one (by linarith)
  have c4 := bound 1 (G * G) 1 zero_le_one (by linarith) hGG (by linarith) zero_le_one
    (by linarith)
  have c5 := bound 1 G 1 zero_le_one (by linarith) (by linarith) (by linarith) zero_le_one
    (by linarith)
  rw [mul_assoc (1000 : ℝ), mul_assoc (1000 : ℝ), ← hX]
  linarith

theorem cntC_pos (n : ℕ) : 0 < cntC n := by unfold cntC multB; positivity

/-- The exponent of the window. -/
def winK (n : ℕ) : ℕ := 16 * n + 64 * n * n ^ n

/-- The constant in the lower bound for the residue. -/
def resC (n : ℕ) : ℝ := 1 / ((2 * winK n + 1) * (2 * winK n) * cntC n)

theorem resC_pos {n : ℕ} (hn : 1 ≤ n) : 0 < resC n := by
  have := cntC_pos n
  have : (0 : ℝ) < winK n := by unfold winK; positivity
  unfold resC; positivity

theorem win_arith {n m l M E : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 8 * n * m ≤ l) (hE : E ≤ m)
    (h : l ≤ 2 * n * (M + E)) : 2 * m ≤ M := by
  have : 2 * n * (4 * m) ≤ 2 * n * (M + E) := by linarith
  have := le_of_mul_le_mul_left this (by linarith)
  linarith

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]

theorem Clo.residue_ge' [IsGalois ℚ K] (c : Clo L K) {m : ℕ} (hm : 1 ≤ m)
    (hthr : thr (finrank ℚ L) (dsc L) ≤ 2 ^ m)
    (hC : badE (finrank ℚ L) (finrank ℚ K) (dsc L) +
      2 * autE (finrank ℚ L) (finrank ℚ K) (dsc L) + 3 ≤ m) :
    resC (finrank ℚ L) / m ≤ dedekindZeta_residue L := by
  have hn : 1 ≤ finrank ℚ L := finrank_pos
  have hg : 1 ≤ finrank ℚ K := finrank_pos
  have hcw : 64 * finrank ℚ L * finrank ℚ K + 16 * finrank ℚ L ≤ winK (finrank ℚ L) := by
    have := Nat.mul_le_mul_left (64 * finrank ℚ L) c.deg
    unfold winK; omega
  have hwm : winK (finrank ℚ L) ≤ winK (finrank ℚ L) * m := Nat.le_mul_of_pos_right _ hm
  have hc0 : 0 < 64 * finrank ℚ L * finrank ℚ K := Nat.mul_pos (by omega) hg
  have hS : 64 * finrank ℚ L * finrank ℚ K ≤ 2 ^ (winK (finrank ℚ L) * m) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨Sp, hSp, hmass⟩ := c.exists_mass hS
  have hl2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hl2' : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast hn
  have hlog : 8 * finrank ℚ L * m ≤
      log (64 * finrank ℚ L * finrank ℚ K * 2 ^ (winK (finrank ℚ L) * m) : ℕ) := by
    have h1 : log ((2 : ℝ) ^ (winK (finrank ℚ L) * m)) ≤
        log (64 * finrank ℚ L * finrank ℚ K * 2 ^ (winK (finrank ℚ L) * m) : ℕ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left _ hc0)
    rw [log_two_pow] at h1
    have h2 : (16 * finrank ℚ L * m : ℝ) ≤ (winK (finrank ℚ L) * m : ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right m (show 16 * finrank ℚ L ≤ winK _ by omega)
    refine le_trans ?_ h1
    have h3 := mul_le_mul h2 hl2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hM : 2 * (m : ℝ) ≤ mass L Sp := win_arith hn0 hm0 hlog hC (by linarith)
  have hR : 64 * finrank ℚ L * finrank ℚ K * 2 ^ (winK (finrank ℚ L) * m) ≤
      2 ^ (2 * winK (finrank ℚ L) * m) := by
    rw [mul_assoc 2, two_mul (winK _ * m), pow_add]
    exact Nat.mul_le_mul_right _ hS
  have hml : m * log 2 ≤ m := mul_le_of_le_one_right (by linarith) hl2'
  have h := residue_ge Sp hthr (one_le_pow₀ one_le_two) (2 * winK (finrank ℚ L) * m)
    (fun q hq => ⟨(hSp q hq).1, by unfold N; exact_mod_cast (hSp q hq).2.trans hR⟩)
    (by rw [log_two_pow]; linarith)
  rw [log_two_pow] at h
  have hc := cntC_pos (finrank ℚ L)
  have hκ := dedekindZeta_residue_pos L
  have hw : (0 : ℝ) < winK (finrank ℚ L) := by exact_mod_cast (show 0 < winK _ by omega)
  rw [resC, div_div, div_le_iff₀ (by positivity)]
  push_cast at h
  generalize (winK (finrank ℚ L) : ℝ) = w at *
  generalize cntC (finrank ℚ L) = C at *
  generalize dedekindZeta_residue L = κ at *
  have h' : (m * log 2 + 2 * w * m * log 2) * (2 * w * m * (C * κ)) ≤
      (m + 2 * w * m) * (2 * w * m * (C * κ)) := by
    have h6 : 0 ≤ 2 * w * m * (C * κ) := by positivity
    exact mul_le_mul_of_nonneg_right
      (add_le_add hml (mul_le_of_le_one_right (by positivity) hl2')) h6
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < m by linarith)
  calc 1 * (m : ℝ) ≤ mass L Sp - m * log 2 := by linarith
    _ ≤ _ := h.trans h'
    _ = _ := by ring

theorem err_arith {t P e l : ℝ} {k : ℕ} (ht : 0 ≤ t) (hP : 1 ≤ P)
    (h1 : t + (3 * P) ^ k ≤ e) (h2 : log (t + (3 * P) ^ k) ≤ l) :
    t ≤ e ∧ k * (1 + log P) ≤ l := by
  have he0 : 0 < (3 * P) ^ k := by positivity
  refine ⟨by linarith, ?_⟩
  have h3 := (log_le_log he0 (le_add_of_nonneg_left ht)).trans h2
  rw [log_pow, log_mul (by norm_num) (by linarith)] at h3
  have h4 : 1 ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]; linarith [exp_one_lt_d9]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left h4 (log P)) (Nat.cast_nonneg k)).trans h3

/-- **Lower bound for class number times regulator of fields of degree `n`.** -/
theorem bound {n : ℕ} (hn : 2 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L],
    finrank ℚ L = n → c * √(dsc L) / log (dsc L) ≤ classNumber L * Units.regulator L := by
  have hpoly : PolyB fun D => thr n D + (3 * primB n D) ^ errK n :=
    (polyB_thr n).add (((PolyB.const (by norm_num)).mul
      ((PolyB.const (by positivity)).mul PolyB.id)).pow _)
  obtain ⟨A, hA, hmaj⟩ := hpoly.mono 1
  have hc := resC_pos (show 1 ≤ n by omega)
  refine ⟨resC n / (A * 4 ^ n), by positivity, fun L _ _ hnL => ?_⟩
  subst hnL
  have hD : 3 ≤ dsc L := by
    have : (3 : ℤ) ≤ |discr L| := abs_discr_gt_two (K := L) hn
    rw [dsc, ← Int.cast_abs]; exact_mod_cast this
  have hD1 : 1 ≤ dsc L := by linarith
  obtain ⟨m, -, hm, hml, h1, h2⟩ := hmaj _ hD
  obtain ⟨ht, hE⟩ := err_arith (thr_pos (L := L)).le
    (Clo.one_le_primB (L := L)) h1 h2
  have hκ : resC (finrank ℚ L) / m ≤ dedekindZeta_residue L :=
    with_clo (L := L) fun K _ _ _ c =>
      c.residue_ge' hm ht ((err_le (finrank_pos (R := ℚ) (M := K)) c.deg hD1).trans hE)
  exact combine hc hA (by positivity) (by exact_mod_cast hm) hml (sqrt_nonneg _) hκ
    (residue_mul_sqrt_le L)
end
end CountPart.Zeta
