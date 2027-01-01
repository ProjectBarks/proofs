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

public import CubicKernel.Base
public import CubicKernel.Zeta.Nodes

@[expose] public section

/-! # Choice of the window and the lower bound -/

set_option linter.all false

namespace CubicKernel.Arith.Zeta

open NumberField Module Finset Ideal Real

noncomputable section

-- `PolyB`, `polyB_thr`, `residue_mul_sqrt_le` and `combine` are copied from
-- the Lean development for quaternion division algebras cited in README.md.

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
    rw [log_mul (by positivity) (by positivity), log_pow, ht]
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

/-- The class number formula, as an upper bound for the residue.
Adapted from the Lean development for quaternion division algebras cited in README.md. -/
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

/-- The total additive error. -/
def errC (H : ℝ) : ℝ := inertC H + 6 * log (18 * H ^ 3) + 5

theorem rmass_ge (e : ℕ) : e * log 2 - 7 / 3 < rmass (Nat.primesLE (2 ^ e)) := by
  have := Det.Primes.log_sub_lt_sum_log_div (m := 2 ^ e) Nat.one_le_two_pow
  rwa [Nat.cast_pow, Nat.cast_ofNat, log_pow] at this

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]

open Classical in
/-- Some set of primes of `L` below `2 ^ (400 m)` carries mass at least `10 m log 2`. -/
theorem Clo.exists_mass (g : Clo L K) {m : ℕ} (hm : 20 ≤ m) (hC : errC g.H ≤ m / 2) :
    ∃ Sp : Finset (Ideal (𝓞 L)), (∀ Q ∈ Sp, Prime Q ∧ N Q ≤ 2 ^ (400 * m)) ∧
      10 * (m * log 2) ≤ mass L Sp := by
  have hl2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hm1 : (20 : ℝ) ≤ m := by exact_mod_cast hm
  have hH := g.one_le_H
  have hV := one_le_nodeV hH
  have hC0 : 0 ≤ inertC g.H := by
    have : 0 ≤ log (2 * nodeV g.H) := log_nonneg (by linarith)
    unfold inertC detC; positivity
  have hC1 : 0 ≤ log (18 * g.H ^ 3) := log_nonneg (by nlinarith [one_le_pow₀ (n := 3) hH])
  unfold errC at hC
  have hbig : 3200 * 4 ≤ 2 ^ (100 * m) :=
    le_trans (by norm_num : 3200 * 4 ≤ 2 ^ 14) (Nat.pow_le_pow_right (by norm_num) (by omega))
  by_cases hex : ∃ p ∈ Nat.primesLE (2 ^ (400 * m)), g.Inert p ∧ 2 ^ (100 * m) < p
  · obtain ⟨R, hR, hi, hlt⟩ := hex
    obtain ⟨Sp, hSp, hsum⟩ := g.exists_mass_split R
    refine ⟨Sp, fun Q hQ => ⟨(hSp Q hQ).1, ?_⟩, ?_⟩
    · have := (hSp Q hQ).2.trans (Nat.mem_primesLE.1 hR).1
      unfold N; exact_mod_cast this
    have h1 := (Det.Primes.log_sub_lt_sum_log_div hi.1.pos).le
    change _ ≤ rmass _ at h1
    have h2 := g.inert_le hi (hbig.trans hlt.le) ((Nat.primesLE R).filter g.Inert)
      (filter_subset _ _) fun p hp => (mem_filter.1 hp).2
    have h3 : log ((2 : ℝ) ^ (100 * m)) ≤ log R := log_le_log (by positivity)
      (by exact_mod_cast hlt.le)
    rw [log_two_pow] at h3
    push_cast at h3
    nlinarith
  · push Not at hex
    obtain ⟨Sp, hSp, hsum⟩ := g.exists_mass_split (2 ^ (400 * m))
    refine ⟨Sp, fun Q hQ => ⟨(hSp Q hQ).1, ?_⟩, ?_⟩
    · have := (hSp Q hQ).2
      unfold N; exact_mod_cast this
    have h1 := rmass_ge (400 * m)
    have h2 := (Det.Primes.sum_log_div_lt_log_add_of_subset
      (s := (Nat.primesLE (2 ^ (400 * m))).filter g.Inert) (n := 2 ^ (100 * m)) (fun p hp =>
        Nat.mem_primesLE.2 ⟨hex p (mem_filter.1 hp).1 (mem_filter.1 hp).2,
          (mem_filter.1 hp).2.1⟩) Nat.one_le_two_pow).le
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h2
    change rmass _ ≤ _ at h2
    push_cast at h1 h2
    nlinarith

theorem cntC_pos (n : ℕ) : 0 < cntC n := by unfold cntC multB; positivity

/-- The constant in the lower bound for the residue. -/
def resC : ℝ := 9 / ((400 + 1) * 400 * cntC 3)

theorem resC_pos : 0 < resC := by
  have := cntC_pos 3; unfold resC; positivity

theorem Clo.residue_ge' (g : Clo L K) {m : ℕ} (hm : 20 ≤ m) (hthr : thr 3 (dsc L) ≤ 2 ^ m)
    (hC : errC g.H ≤ m / 2) : resC / m ≤ dedekindZeta_residue L := by
  obtain ⟨Sp, hSp, hmass⟩ := g.exists_mass hm hC
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hml : 0 < m * log 2 := by positivity
  have h := residue_ge Sp (g.degL ▸ hthr) (one_le_pow₀ one_le_two) (400 * m) hSp
    (by rw [log_two_pow]; linarith)
  rw [log_two_pow, g.degL] at h
  push_cast at h
  have hc := cntC_pos 3
  rw [resC, div_div, div_le_iff₀ (by positivity)]
  generalize cntC 3 = c at *
  generalize dedekindZeta_residue L = κ at *
  refine le_of_mul_le_mul_right ?_ hml
  calc 9 * (m * log 2) ≤ mass L Sp - m * log 2 := by linarith
    _ ≤ _ := h
    _ = _ := by ring

/-- The exponential of twice the additive errors. -/
def errE (D : ℝ) : ℝ :=
  ((2 * nodeV (6 * primB 3 D)) ^ 3 * (18 * (6 * primB 3 D) ^ 3) ^ 6 * exp (detC + 5)) ^ 2

theorem polyB_genH : PolyB fun D => 6 * primB 3 D :=
  (PolyB.const (by norm_num)).mul ((PolyB.const (by positivity)).mul PolyB.id)

theorem polyB_errE : PolyB errE :=
  ((((PolyB.const zero_le_two).mul ((PolyB.const (by norm_num)).mul (polyB_genH.pow 2))).pow 3).mul
    (((PolyB.const (by norm_num)).mul (polyB_genH.pow 3)).pow 6)).mul
    (PolyB.const (exp_pos _).le) |>.pow 2

theorem one_le_genH {D : ℝ} (hD : 1 ≤ D) : 1 ≤ 6 * primB 3 D := by
  unfold primB; norm_num; linarith

theorem errC_le {D : ℝ} (hD : 1 ≤ D) : 2 * errC (6 * primB 3 D) = log (errE D) := by
  have hH := one_le_genH hD
  have hV := one_le_nodeV hH
  unfold errE errC inertC
  generalize nodeV (6 * primB 3 D) = V at *
  generalize 6 * primB 3 D = H at *
  have e1 := log_mul (x := (2 * V) ^ 3 * (18 * H ^ 3) ^ 6) (y := exp (detC + 5))
    (by positivity) (exp_pos _).ne'
  have e2 := log_mul (x := (2 * V) ^ 3) (y := (18 * H ^ 3) ^ 6) (by positivity) (by positivity)
  rw [log_pow, e1, e2, log_pow, log_pow, log_exp]
  push_cast; ring

theorem errE_pos {D : ℝ} (hD : 1 ≤ D) : 0 < errE D := by
  have hH := one_le_genH hD
  have hV := one_le_nodeV hH
  unfold errE; positivity

/-- **Lower bound for class number times regulator of non-Galois cubic fields.** -/
theorem bound : ∃ c : ℝ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = 3 →
    ¬ IsGalois ℚ L → c * √(dsc L) / log (dsc L) ≤ classNumber L * Units.regulator L := by
  obtain ⟨A, hA, hmaj⟩ := ((polyB_thr 3).add polyB_errE).mono 20
  have hc := resC_pos
  refine ⟨resC / (A * 4 ^ 3), by positivity, fun L _ _ h3 hG => ?_⟩
  have hD : 3 ≤ dsc L := by
    have : (3 : ℤ) ≤ |discr L| := abs_discr_gt_two (K := L) (by omega)
    rw [dsc, ← Int.cast_abs]; exact_mod_cast this
  have hD1 : 1 ≤ dsc L := by linarith
  obtain ⟨m, hm, -, hml, h1, h2⟩ := hmaj _ hD
  have ht0 : 0 ≤ thr 3 (dsc L) := by unfold thr primB; positivity
  have he0 := errE_pos hD1
  refine with_clo h3 hG fun K _ _ g hg => ?_
  have hC : errC g.H ≤ m / 2 := by
    have := (log_le_log he0 (le_add_of_nonneg_left ht0)).trans h2
    rw [hg]; linarith [errC_le hD1]
  have hκ := g.residue_ge' hm (by linarith) hC
  have hh := residue_mul_sqrt_le L
  rw [h3] at hh
  exact combine hc hA (by positivity) (by exact_mod_cast (show 0 < m by omega)) hml
    (sqrt_nonneg _) hκ hh

end

end CubicKernel.Arith.Zeta
