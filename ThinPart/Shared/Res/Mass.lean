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

public import ThinPart.Shared.Res.Det

@[expose] public section

set_option linter.all false

/-!
# The Dirichlet series of a nontrivial Frobenius class
-/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace Shared.Res

open Finset Real Module NumberField Dt Shared.Zf
open Ideal (absNorm span)
open scoped Classical

variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [Algebra F L]

/-- The part of `f` above `M`. -/
def hi (M : ℝ) (f : ℕ → ℝ) (p : ℕ) : ℝ := if M < p then f p else 0

/-- The part of `f` up to `M`. -/
def lo (M : ℝ) (f : ℕ → ℝ) (p : ℕ) : ℝ := if M < p then 0 else f p

theorem eq_hi_add_lo (M : ℝ) (f : ℕ → ℝ) : f = fun p => hi M f p + lo M f p := by
  funext p; unfold hi lo; split_ifs <;> simp

theorem Wt.hi {c : ℝ} {f : ℕ → ℝ} (h : Wt c f) (M : ℝ) : Wt c (hi M f) := fun p => by
  unfold Res.hi; split_ifs
  · exact h p
  · exact ⟨le_rfl, (h p).1.trans (h p).2⟩

theorem Wt.lo {c : ℝ} {f : ℕ → ℝ} (h : Wt c f) (M : ℝ) : Wt c (lo M f) := fun p => by
  unfold Res.lo; split_ifs
  · exact ⟨le_rfl, (h p).1.trans (h p).2⟩
  · exact h p

/-- The mass of the large primes. -/
theorem mass_hi_le {g : L ≃ₐ[F] L} {θ : 𝓞 L} (hθ : IntermediateField.adjoin ℚ {(θ : L)} = ⊤)
    {W M : ℝ} (hW : 1 ≤ W) (hθW : ∀ v, ab v θ ≤ W) {m : ℕ} (hm : 4 ≤ m)
    (hM1 : 2 * (m : ℝ) ^ 2 * finrank ℚ L ≤ M)
    (hM2 : (4 * (finrank ℚ L * W ^ finrank ℚ L)) ^ finrank ℚ L ≤ M) {R : ℕ}
    (hR : 0 < hi M (gw g (g • θ - θ)) R) :
    cum (fun n => hi M (gw g (g • θ - θ)) n / n) R ≤ (1 + 16 * (1 / m)) * log R +
      2 * (finrank ℚ L * log (2 * (finrank ℚ L * W ^ finrank ℚ L))) + 4 * finrank ℚ L := by
  set d := finrank ℚ L with hdd
  generalize hV : (d * W ^ d : ℝ) = V at hM2 ⊢
  have hd0 : 0 < d := finrank_pos
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd0
  have hV1 : 1 ≤ V := hV ▸ one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hW)
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold hi at hR
  split_ifs at hR with hMR
  swap; · exact absurd hR (lt_irrefl _)
  unfold gw at hR
  split_ifs at hR with hδ
  · exact absurd hR (lt_irrefl _)
  obtain ⟨Q, hQ⟩ : (fset g R).Nonempty := by
    by_contra h
    rw [fw, not_nonempty_iff_eq_empty.1 h, sum_empty] at hR
    exact lt_irrefl _ hR
  obtain ⟨hp, hQa, hF⟩ := mem_fset.1 hQ
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hp.pos
  -- the number of rows
  have hk : 0 < m * d := Nat.mul_pos (by omega) hd0
  have hRm : 2 * m * (m * d) ≤ R := by
    have : ((2 * m * (m * d) : ℕ) : ℝ) ≤ R := by push_cast; linarith
    exact_mod_cast this
  have hS : 2 * m ≤ R / (m * d) := (Nat.le_div_iff_mul_le hk).2 hRm
  have hSR : m * d * (R / (m * d)) ≤ R := Nat.mul_div_le _ _
  have hRS : R ≤ 2 * (m * d) * (R / (m * d)) := by
    have := Nat.lt_mul_div_succ R hk
    generalize R / (m * d) = S at *
    have : 1 ≤ S := by omega
    nlinarith
  generalize R / (m * d) = S at *
  have hSR' : S ≤ R := (Nat.le_mul_of_pos_left _ hk).trans hSR
  have hS' : (2 * m : ℝ) ≤ S := by exact_mod_cast hS
  have hSR'' : (m : ℝ) * d * S ≤ R := by exact_mod_cast hSR
  have hRS' : (R : ℝ) ≤ 2 * (m * d) * S := by exact_mod_cast hRS
  -- the nodes
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_side hd0 hp.pos
  have hT1' : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT1
  have hU1 : (1 : ℝ) ≤ T * V := one_le_mul_of_one_le_of_one_le hT1' hV1
  have hx : ∀ (i : Fin d → Fin T) v, ab v (node θ i) ≤ T * V := hV ▸ ab_node_le hW hθW
  have hUn : ((T : ℝ) * V) ^ d ≤ (2 * V) ^ d * R := by
    have : (T : ℝ) ^ d ≤ 2 ^ d * R := by exact_mod_cast hT3
    rw [mul_pow, mul_pow, mul_right_comm]
    gcongr
  obtain ⟨φ, hφ⟩ := exists_minor_ne_zero (x := node θ (T := T)) (w := fun i => g • node θ i) hp
    hSR' (by simpa using hT2) (prime_of_mem_above hQa) ((mem_above hp.ne_zero).1 hQa).2
    (fun i => hF _) fun i j hij => by
      by_contra hne
      have hne' : node θ i - node θ j ≠ 0 := fun h => hne (node_inj hθ (sub_eq_zero.1 h))
      have h1 : (absNorm Q : ℝ) ≤ nm (node θ i - node θ j) := Nat.cast_le.2
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa using hne'))
          (map_dvd absNorm (Ideal.dvd_span_singleton.2 hij)))
      have h2 : nm (node θ i - node θ j) ≤ (2 * (T * V)) ^ d := nm_le_pow fun v =>
        (ab_sub_le v _ _).trans (by linarith [hx i v, hx j v])
      have h3 : (2 * ((T : ℝ) * V)) ^ d ≤ (4 * V) ^ d * R := by
        rw [mul_pow, show (4 : ℝ) * V = 2 * (2 * V) by ring, mul_pow (2 : ℝ), mul_assoc]
        gcongr
      have h4 : (R : ℝ) ^ 2 ≤ absNorm Q := by exact_mod_cast sq_le_absNorm hQ hδ
      have h5 := mul_lt_mul_of_pos_right (hM2.trans_lt hMR) hR0
      linarith
  have hlog : (d : ℝ) * log (T * V) ≤ log R + d * log (2 * V) := by
    rw [← log_pow, ← log_pow, add_comm, ← log_mul (by positivity) hR0.ne']
    exact log_le_log (by positivity) hUn
  have he : 0 ≤ (d : ℝ) * log (2 * V) :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))
  refine mass_le_of_minor hU1 hx (by positivity) (one_div_le_one_div_of_le (by norm_num) hm')
    ?_ ?_ ?_ he hlog ((wt_gw g _).hi M) (fun p => ?_) (fun p hp' => ?_) hφ
  · rw [one_div_mul_eq_div, le_div_iff₀ hm0]; linarith
  · rw [one_div_mul_eq_div, le_div_iff₀ hm0]; linarith
  · rw [one_div_mul_eq_div, le_div_iff₀ hm0]
    have : (m : ℝ) * d ≤ m * d * S := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · unfold hi gw
    split_ifs <;> simp
  · unfold hi at hp'
    split_ifs at hp' with hMp
    · rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hm0]
      have h1 : 2 * (m : ℝ) ^ 2 * d ≤ p := hM1.trans hMp.le
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) S)
      have h3 := mul_le_mul_of_nonneg_right hRS' hm0.le
      linarith
    · exact absurd hp' (lt_irrefl _)

theorem log_le_self' {x : ℝ} (hx : 1 ≤ x) : log x ≤ x :=
  (log_le_sub_one_of_pos (by linarith)).trans (by linarith)

/-- **The series of a nontrivial Frobenius class.** -/
theorem exists_dser_fw_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (g : L ≃ₐ[F] L), g ≠ 1 →
      ∀ u, 0 < u → dser (fw g) u ≤ (1 + 1 / (4 * (n + 1))) / u + C * fieldSize L ^ 8 := by
  set m : ℕ := 64 * (n + 1) with hmd
  have hm : 4 ≤ m := by omega
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 16 * (1 / (m : ℝ)) = 1 / (4 * (n + 1)) := by
    rw [hmd]; push_cast; field_simp; ring
  refine ⟨1000 * (m : ℝ) ^ 2, by positivity, fun F L _ _ _ _ g hg u hu => ?_⟩
  rw [← ha]
  obtain ⟨θ, hθ, hθW⟩ := exists_prim (L := L)
  set d := finrank ℚ L
  set X := fieldSize L with hX
  have hX2 : 2 ≤ X := two_le_fieldSize L
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 finrank_pos
  have hdX : (d : ℝ) ≤ X := finrank_le_fieldSize L
  set W : ℝ := 2 ^ (d + 2) * dsc L
  have hD := one_le_dsc (L := L)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hD
  have l2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have l20 : 0 ≤ log 2 := log_nonneg one_le_two
  have lW : log W ≤ 2 * X := by
    have : X = d + log (dsc L) + 1 := rfl
    simp only [W]
    rw [log_mul (by positivity) (by linarith), log_pow]
    push_cast
    nlinarith
  set V : ℝ := d * W ^ d with hV
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hW)
  have lV : log V ≤ 3 * X ^ 2 := by
    rw [hV, log_mul (by positivity) (by positivity), log_pow]
    have := log_le_self' hd
    have := mul_le_mul hdX lW (log_nonneg hW) (by linarith)
    nlinarith
  have lV0 := log_nonneg hV1
  set M : ℝ := 2 * (m : ℝ) ^ 2 * d * (4 * V) ^ d with hM
  have hA : (1 : ℝ) ≤ 2 * (m : ℝ) ^ 2 * d := by nlinarith
  have hB : (1 : ℝ) ≤ (4 * V) ^ d := one_le_pow₀ (by linarith)
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA hB
  have lM : log M ≤ 10 * m * X ^ 3 := by
    rw [hM, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, log_pow,
      log_mul (by norm_num) (by positivity), show log 4 = 2 * log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; rfl]
    have h1 := log_le_self' hd
    have h2 := log_le_self' (show (1 : ℝ) ≤ m by linarith)
    have h3 : (d : ℝ) * (2 * log 2 + log V) ≤ X * (4 * X ^ 2) :=
      mul_le_mul hdX (by nlinarith) (by linarith) (by linarith)
    have h4 : X ≤ X ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have h5 : 1 ≤ X ^ 3 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ m by linarith)
    have h7 := mul_le_mul_of_nonneg_right hm' (show (0 : ℝ) ≤ X ^ 3 by linarith)
    push_cast
    linarith
  have lM0 := log_nonneg hM1
  set δ := g • θ - θ
  have hδ : δ ≠ 0 := smul_ne hθ hg
  have hgw := wt_gw g δ
  -- large primes
  have H1 := dser_le_of_mass (hgw.hi M) (l := 1 + 16 * (1 / m))
    (C := 2 * (d * log (2 * V)) + 4 * d) (by positivity)
    (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by linarith)))) (by positivity))
    (fun N _ => mass_le_all (hgw.hi M) (by positivity)
      (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by linarith)))) (by positivity))
      (fun R hR => by
        have := mass_hi_le hθ hW hθW hm (le_mul_of_one_le_right (by linarith) hB)
          (le_mul_of_one_le_left (by linarith) hA) hR
        linarith) N) hu
  have H2 := dser_le_mass (hgw.lo M) (mass_le_crude (Nat.cast_nonneg _) (hgw.lo M) hM1
    fun p hp => by
      unfold lo at hp
      split_ifs at hp with h
      · exact absurd hp (lt_irrefl _)
      · exact not_lt.1 h) hu
  have H3 := dser_le_mass (wt_bw g δ) (mass_bw_le g hδ) hu
  have lδ : log (nm δ) ≤ d * (3 * X) := by
    have h1 : nm δ ≤ (2 * W) ^ d := nm_le_pow fun v =>
      (ab_sub_le v _ _).trans (by rw [ab_smul]; linarith [hθW v, hθW (v.comap (g : L →+* L))])
    have := log_le_log (one_pos.trans_le (one_le_nm hδ)) h1
    rw [log_pow, log_mul two_ne_zero (by linarith)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  rw [fw_eq g δ, dser_add hgw (wt_bw g δ) hu, eq_hi_add_lo M (gw g δ),
    dser_add (hgw.hi M) (hgw.lo M) hu]
  -- bookkeeping
  have hX3 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hX7 : X ≤ X ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have B1 : (d : ℝ) * log (2 * V) ≤ 4 * X ^ 3 := by
    rw [log_mul two_ne_zero (by linarith)]
    have := mul_le_mul hdX (show log 2 + log V ≤ 4 * X ^ 2 by nlinarith) (by linarith)
      (by linarith)
    linarith
  have B2 : (d : ℝ) * log M * (1 + log M) ≤ 200 * m ^ 2 * X ^ 8 := by
    have h5 : 1 ≤ (m : ℝ) * X ^ 3 := one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by linarith))
    have := mul_le_mul (mul_le_mul hdX lM lM0 (by linarith))
      (show 1 + log M ≤ 20 * m * X ^ 3 by linarith) (by linarith) (by positivity)
    have h6 : X ^ 7 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 200 * m ^ 2 by positivity)
    linarith
  have B3 : (d : ℝ) * log (nm δ) ≤ 3 * X ^ 3 := by
    have := mul_le_mul hdX (lδ.trans (mul_le_mul_of_nonneg_right hdX (by linarith)))
      (log_nonneg (one_le_nm hδ)) (by linarith)
    linarith
  have hX8 : 0 ≤ X ^ 8 := by positivity
  have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith) hX8
  linarith

end Shared.Res
end
