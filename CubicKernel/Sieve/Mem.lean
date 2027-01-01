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
public import CubicKernel.Sieve.Fam
public import CubicKernel.Sieve.Gal
public import CubicKernel.Sieve.Tail

@[expose] public section

/-! # Members of the family -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

theorem cub_fg {R : Type*} [CommRing R] (N : ℕ) (P Q : ℤ) (z : R) :
    cub ((fB N P : ℤ) : R) (fC N P Q) ((-1 : ℤ) : R) (1 + N * z) =
      (N : R) ^ 3 * cub ((gA N P Q : ℤ) : R) (gB N P Q) Q z := by
  simp only [cub, fB, fC, gA, gB]; push_cast; ring

theorem dsc_fg (N : ℕ) (P Q : ℤ) :
    dsc (fB N P) (fC N P Q) (-1) = (N : ℤ) ^ 6 * dsc (gA N P Q) (gB N P Q) Q := by
  simp only [dsc, CubicKernel.Core.disc3, fB, fC, gA, gB]; ring

theorem def_fg {N p : ℕ} {P Q : ℤ} (h : Def p (gA N P Q) (gB N P Q) Q) :
    Def p (fB N P) (fC N P Q) (-1) := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨1 + N * r, ?_, ?_⟩
  · have := cub_fg (R := ℤ) N P Q r
    simp only [Int.cast_id] at this
    rw [this]; exact h1.mul_left _
  · convert h2.mul_left ((N : ℤ) ^ 2) using 1; simp only [fB, fC, gA, gB]; ring

theorem noRoot_fg {N : ℕ} (hN : N ≠ 0) {P Q : ℤ} (h : NoRoot (gA N P Q) (gB N P Q) Q) :
    NoRoot (fB N P) (fC N P Q) (-1) := fun x hx => by
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have := cub_fg N P Q ((x - 1) / N)
  rw [mul_div_cancel₀ _ hN', add_sub_cancel, hx] at this
  exact h _ ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hN'))

variable {R : Req} (F : Fam R) {P Q : ℤ}

theorem noRoot_of_mem (hm : F.Mem P Q) : NoRoot (gA F.N P Q) (gB F.N P Q) Q := by
  obtain ⟨p, hp, hi⟩ := F.some_inert
  exact noRoot_of_inert (Nat.prime_of_mem_primeFactors hp) (inert_congr (hm p hp).1 (hm p hp).2 hi)

theorem not_dvd_of_def (hm : F.Mem P Q) {p : ℕ} (hp : p.Prime)
    (h : Def p (gA F.N P Q) (gB F.N P Q) Q) : ¬ p ∣ F.N := fun hd => by
  have hmem : p ∈ F.N.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hd, F.fits.1⟩
  apply F.sep p hmem
  rw [← disc_congr (hm p hmem).1 (hm p hmem).2]
  have := zmod_zero.2 h.dvd_dsc
  rwa [cast_dsc] at this

/-- The real roots of `g`. -/
theorem exists_roots_g {N : ℕ} (hN : N ≠ 0) {X : ℝ} (hX : 100 ≤ X)
    (h : InRegion X (fB N P) (fC N P Q)) :
    ∃ r : Fin 3 → ℝ, Function.Injective r ∧
      ∀ i, cub ((gA N P Q : ℤ) : ℝ) (gB N P Q) Q (r i) = 0 := by
  obtain ⟨r₁, r₂, r₃, ⟨a1, a2, b1, b2, c1, -⟩, hb, hc, hd⟩ := exists_loc hX h
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  let s : Fin 3 → ℝ := ![r₁, r₂, r₃]
  have hs : Function.Injective s := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp [s] at e ⊢ <;> linarith
  refine ⟨fun i => (s i - 1) / N, fun i j e => hs (by simpa [hN'] using e), fun i => ?_⟩
  have := cub_fg N P Q ((s i - 1) / N)
  rw [mul_div_cancel₀ _ hN', add_sub_cancel, Int.cast_neg, Int.cast_one, hb, hc, hd,
    cub_roots] at this
  refine (mul_eq_zero.1 (this.symm.trans ?_)).resolve_left (pow_ne_zero _ hN')
  fin_cases i <;> simp [s]

theorem nonempty_emb {N : ℕ} (hN : N ≠ 0) {X : ℝ} (hX : 100 ≤ X)
    (h : InRegion X (fB N P) (fC N P Q)) (hno : NoRoot (gA N P Q) (gB N P Q) Q)
    {L : Type} [Field L] [NumberField L] {u : 𝓞 L} (hL : IsField N P Q L u) : Nonempty (Emb L) := by
  obtain ⟨r, hr, hroot⟩ := exists_roots_g hN hX h
  exact ⟨Emb.ofRoots hL.1 hno (cub_coe hL.2) r hr hroot⟩

theorem dsc_g_le {N : ℕ} (hN : N ≠ 0) {X : ℝ} (hX : 100 ≤ X)
    (h : InRegion X (fB N P) (fC N P Q)) :
    ((|dsc (gA N P Q) (gB N P Q) Q| : ℤ) : ℝ) ≤ 400 * X ^ 6 := by
  obtain ⟨r₁, r₂, r₃, hl, hb, hc, hd⟩ := exists_loc hX h
  obtain ⟨h0, h1⟩ := disc_le hX hl hb hc hd
  have e : dsc ((fB N P : ℤ) : ℝ) (fC N P Q) (-1) = (N : ℝ) ^ 6 *
      (dsc (gA N P Q) (gB N P Q) Q : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (dsc_fg N P Q)
    rw [cast_dsc] at this
    simpa using this
  rw [e] at h0 h1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hpos : (0 : ℝ) < (dsc (gA N P Q) (gB N P Q) Q : ℤ) :=
    pos_of_mul_pos_right h0 (by positivity)
  rw [Int.cast_abs, abs_of_pos hpos]
  exact (le_mul_of_one_le_left hpos.le hN1).trans h1

/-- Either `(P, Q)` is a member, or it is deficient at a prime outside `N`, or its field has
small discriminant. -/
theorem member_or {X : ℝ} (hX : 100 ≤ X) (hm : F.Mem P Q)
    (h : InRegion X (fB F.N P) (fC F.N P Q)) {M B : ℕ} (hM : 1 ≤ M)
    (hB : 400 * X ^ 6 ≤ (M : ℝ) ^ 2 * (B : ℝ) ^ 4) :
    Member R F.N X P Q ∨
      (∃ p : ℕ, p.Prime ∧ ¬ p ∣ F.N ∧ p < M ∧ Def p (fB F.N P) (fC F.N P Q) (-1)) ∨
      Small X B (fB F.N P, fC F.N P Q) := by
  have hN := F.fits.1
  have hno := noRoot_of_mem F hm
  by_cases hall : ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField F.N P Q L u →
      Maximal u
  · left
    obtain ⟨r, -, hr⟩ := exists_roots_g hN hX h
    refine ⟨h, fun p hp => ?_, fun v hv => ?_, exists_field hno (hr 0), fun L _ _ u hL => ?_⟩
    · have := hm p (Nat.mem_primeFactors.2 ⟨R.inert_prime p hp, F.fits.2.2.1 p hp, hN⟩)
      exact inert_congr this.1 this.2 (F.inert p hp)
    · have hvN : v ∣ F.N := Nat.dvd_of_factorization_pos (by
        rw [F.fits.2.2.2 v hv]; have := R.k0_pos; omega)
      have := hm v (Nat.mem_primeFactors.2 ⟨(R.adm v hv).1, hvN, hN⟩)
      exact split_congr this.1 this.2 (F.split v hv)
    · obtain ⟨E⟩ := nonempty_emb hN hX h hno hL
      obtain ⟨q, hq, r, hr, huniq⟩ := F.some_mixed
      have hc : ∀ z : ZMod q, cub ((gA F.N P Q : ℤ) : ZMod q) (gB F.N P Q) Q z =
          cub ((gA F.N (F.res q).1 (F.res q).2 : ℤ) : ZMod q) (gB F.N (F.res q).1 (F.res q).2)
            (F.res q).2 z := fun z => by
        unfold gA gB; push_cast
        rw [cast_eq_of_dvd (hm q hq).1, cast_eq_of_dvd (hm q hq).2]
      refine ⟨E.totallyReal, not_galois hL.1 hno hL.2 (hall L u hL)
        (Nat.prime_of_mem_primeFactors hq) ⟨r, by simp only [hc]; exact hr, fun z hz =>
          huniq z (by simpa only [hc] using hz)⟩ ?_, hall L u hL⟩
      unfold dsc; rw [disc_congr (hm q hq).1 (hm q hq).2]; exact F.sep q hq
  right
  push Not at hall
  obtain ⟨L, _, _, u, hL, hmax⟩ := hall
  obtain ⟨E⟩ := nonempty_emb hN hX h hno hL
  obtain ⟨p, hp, hdef, hw⟩ := exists_crit E hno hL.2 hmax
  by_cases hpM : p < M
  · exact Or.inl ⟨p, hp, not_dvd_of_def F hm hp hdef, hpM, def_fg hdef⟩
  right
  refine ⟨L, _, _, E, 1 + F.N * u, ⟨h, noRoot_fg hN hno, by rw [cub_fg, hL.2, mul_zero]⟩, ?_⟩
  have h1 : (p : ℝ) ^ 2 * |(discr L : ℝ)| ≤ ((|dsc (gA F.N P Q) (gB F.N P Q) Q| : ℤ) : ℝ) := by
    exact_mod_cast E.discr_le_of_wit hno hL.2 hw
  have h2 := (h1.trans (dsc_g_le hN hX h)).trans hB
  have hM0 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hMp : (M : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by gcongr; exact not_lt.1 hpM
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hMp (abs_nonneg _)).trans h2) hM0

end

end CubicKernel.Arith.Sv
