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

public import ThinPart.Shared.Tm.Ar
public import ThinPart.OrbitGeom.TCoh

@[expose] public section

set_option linter.all false

/-!
# The cohomology constants are linear in `[k:ℚ] + log ρ`
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real NumberField OrbitGeom.Tor
open LieArith (card_primes_le_log)
open scoped Classical

noncomputable section

theorem clog_le (x : ℕ) : (Nat.clog 2 x : ℝ) ≤ 2 * log x + 1 := by
  rcases le_or_gt x 1 with h | h
  · rw [Nat.clog_of_right_le_one h]; have := log_natCast_nonneg x; push_cast; linarith
  have h1 := Nat.pow_pred_clog_lt_self 2 h
  have h2 := Nat.clog_pos one_lt_two h
  have h3 := log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1.le)
  rw [Nat.cast_pow, log_pow, Nat.pred_eq_sub_one, Nat.cast_sub h2] at h3
  have h4 : (1 : ℝ) ≤ Nat.clog 2 x := Nat.one_le_cast.2 h2
  have h5 := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ log ((2 : ℕ) : ℝ) by
    push_cast; linarith [log_two_gt_d9]) (sub_nonneg.2 h4)
  push_cast at h3 h5
  linarith

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

theorem card_ramS_le : ((ramS k L).card : ℝ) ≤ 2 * lrho k L := by
  have h := card_primes_le_log (differentIdeal_ne_bot (A := 𝓞 k) (B := 𝓞 L))
    ((ramS k L).image (·.asIdeal)) fun q hq => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
      exact ⟨w.prime, (mem_ramS w).1 hw⟩
  rw [card_image_of_injective _ fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext] at h
  have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) (ramS k L).card)
  change _ ≤ lrho k L at h
  linarith

/-- **Bounds for the cohomology constants.** -/
theorem exists_gmb_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n →
      log (gmb k L) ≤ C * (finrank ℚ k + lrho k L) ∧
      (kloss (L ≃ₐ[k] L) (4 * 3 ^ Fintype.card (L ≃ₐ[k] L) * Nat.clog 2 (gmb k L)) : ℝ) ≤
        C * (finrank ℚ k + lrho k L) ∧
      ∀ {ι : Type} [Fintype ι] (F : OrbitGeom.Tor.Fam k L ι) (hF : F.Full),
        log (Fintype.card (L ≃ₐ[k] L) * (F.dev hF).Bd ^ Fintype.card (L ≃ₐ[k] L) : ℕ) ≤
          C * (finrank ℚ k + lrho k L) := by
  set g : ℝ := n * (n + 3)
  set c : ℝ := kdef n * (4 * 3 ^ n)
  set t : ℝ := n * (2 * 3 ^ n)
  have ht : 0 ≤ t := by positivity
  have hc : 0 ≤ c := by positivity
  have hg : 0 ≤ g := by positivity
  refine ⟨g + c * (2 * g + 1) + (n + t * g), by positivity, fun k L _ _ _ _ _ _ hn => ?_⟩
  set s : ℝ := finrank ℚ k + lrho k L with hs
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have r0 := lrho_nonneg (k := k) (L := L)
  have s1 : 1 ≤ s := by linarith
  set G := Fintype.card (L ≃ₐ[k] L) with hG
  have hGn : G ≤ n := by rwa [hG, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hGn' : (G : ℝ) ≤ n := Nat.cast_le.2 hGn
  have lG : log G ≤ n := (log_le_self (Nat.cast_nonneg _)).trans hGn'
  have lG0 : 0 ≤ log G := log_natCast_nonneg _
  have b1 : log (gmb k L) ≤ g * s := by
    rw [gmb, Nat.cast_pow, log_pow]
    have a1 := finrank_le_mul (k := k) (L := L) hn
    have a2 := card_ramS_le (k := k) (L := L)
    have a3 : 0 ≤ n * lrho k L := by positivity
    have a4 : ((finrank ℚ L + (ramS k L).card + 1 : ℕ) : ℝ) ≤ (n + 3) * s := by
      push_cast; rw [hs]; linarith
    calc _ ≤ ((n + 3) * s) * n := mul_le_mul a4 lG lG0 (by positivity)
      _ = _ := by simp only [g]; ring
  have p1 : 0 ≤ g * s := by positivity
  have p2 : 0 ≤ c * (2 * g + 1) * s := by positivity
  have p3 : 0 ≤ (n + t * g) * s := by positivity
  have h3 : (3 : ℝ) ^ G ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hGn
  refine ⟨by linarith, le_trans ?_ (show c * (2 * g + 1) * s ≤ _ by linarith),
    fun F hF => le_trans ?_ (show (n + t * g) * s ≤ _ by linarith)⟩
  · have a1 : kdef G ≤ kdef n := by unfold kdef; gcongr
    have a2 : (kloss (L ≃ₐ[k] L) (4 * 3 ^ G * Nat.clog 2 (gmb k L)) : ℝ) ≤
        c * Nat.clog 2 (gmb k L) := by
      simp only [kloss, c, ← hG, ← mul_assoc]
      push_cast
      gcongr
    have a3 : (Nat.clog 2 (gmb k L) : ℝ) ≤ (2 * g + 1) * s := by linarith [clog_le (gmb k L)]
    exact a2.trans ((mul_le_mul_of_nonneg_left a3 hc).trans_eq (by ring))
  · have a1 : (Fintype.card (L ≃ₐ[k] L) * (F.dev hF).Bd ^ G : ℕ) = G * gmb k L ^ (2 * 3 ^ G * G) := by
      rw [Dev.Bd, Dev.bd, ← pow_mul, ← pow_mul, mul_assoc 2]; rfl
    have a2 : (0 : ℝ) < G := Nat.cast_pos.2 Fintype.card_pos
    have a3 : (0 : ℝ) < gmb k L := Nat.cast_pos.2 gmb_pos
    rw [a1, Nat.cast_mul, log_mul a2.ne' (by rw [Nat.cast_pow]; positivity), Nat.cast_pow, log_pow]
    have a4 : ((2 * 3 ^ G * G : ℕ) : ℝ) ≤ t := by
      simp only [t]; push_cast
      rw [mul_comm (n : ℝ)]; gcongr
    have a5 := mul_le_mul a4 b1 (log_natCast_nonneg _) ht
    have a6 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) s1
    linarith

end

end Shared.Tm
