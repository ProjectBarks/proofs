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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.Iso.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The algebra `(r, β)` is definite at real places -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Iso

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob KernelCore.Ord CubicSupply.Ar CubicSupply.Sup Polynomial Module

section Abs

/-- A quartic `A c⁴ - M c² + N` with `A > 0` takes a positive value at a natural number. -/
theorem exists_quart_pos {A M N : ℝ} (hA : 0 < A) :
    ∃ c : ℕ, 0 < (c : ℝ) ^ 4 * A - (c : ℝ) ^ 2 * M + N := by
  obtain ⟨c, hc⟩ := exists_nat_gt (1 + (|M| + |N|) / A)
  have h0 : 0 ≤ (|M| + |N|) / A := by positivity
  have h1 : (1 : ℝ) ≤ c := by linarith
  have h2 : |M| + |N| < (c : ℝ) * A := by
    rw [← div_lt_iff₀ hA]; linarith
  have hc2 : (c : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
  have h3 : |M| + |N| < (c : ℝ) ^ 2 * A := by nlinarith
  have h4 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by linarith
  refine ⟨c, ?_⟩
  have h5 : (c : ℝ) ^ 2 * (|N| + 0) < (c : ℝ) ^ 2 * ((c : ℝ) ^ 2 * A - M) :=
    mul_lt_mul_of_pos_left (by linarith [le_abs_self M]) (by linarith)
  have h6 : |N| ≤ (c : ℝ) ^ 2 * |N| := le_mul_of_one_le_left (abs_nonneg N) h4
  nlinarith [neg_abs_le N]

/-- The complementary factor of the norm of `(c (w - t))² - β`. -/
def cof (y z b1 b2 : ℂ) (c t : ℝ) : ℝ :=
  ((((c : ℂ) * (y - t)) ^ 2 - b1) * (((c : ℂ) * (z - t)) ^ 2 - b2)).re

theorem cof_eq (y z b1 b2 : ℂ) (c t : ℝ) : cof y z b1 b2 c t =
    c ^ 4 * (((y - t) * (z - t)) ^ 2).re - c ^ 2 * ((y - t) ^ 2 * b2 + (z - t) ^ 2 * b1).re +
      (b1 * b2).re := by
  unfold cof
  rw [show (((c : ℂ) * (y - t)) ^ 2 - b1) * (((c : ℂ) * (z - t)) ^ 2 - b2) =
    ((c ^ 4 : ℝ) : ℂ) * ((y - t) * (z - t)) ^ 2 -
      ((c ^ 2 : ℝ) : ℂ) * ((y - t) ^ 2 * b2 + (z - t) ^ 2 * b1) + b1 * b2 by push_cast; ring]
  rw [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem exists_neg_cof {ρ b0 δ : ℝ} {y z b1 b2 : ℂ} (hb : 0 < b0) (hδ : δ ≠ 0)
    (hyz : (y - ρ) * (z - ρ) = δ) :
    ∃ (c : ℕ) (t : ℚ), (((c : ℝ) * (ρ - t)) ^ 2 - b0) * cof y z b1 b2 c t < 0 := by
  obtain ⟨c, hc⟩ := exists_quart_pos (A := δ ^ 2)
    (M := ((y - ρ) ^ 2 * b2 + (z - ρ) ^ 2 * b1).re) (N := (b1 * b2).re) (by positivity)
  have hpos : 0 < cof y z b1 b2 c ρ := by
    rw [cof_eq, hyz, ← Complex.ofReal_pow, Complex.ofReal_re]; exact hc
  let H : ℝ → ℝ := fun t => (((c : ℝ) * (ρ - t)) ^ 2 - b0) * cof y z b1 b2 c t
  have hH : Continuous H := by unfold H cof; fun_prop
  have hneg : H ρ < 0 := by
    simp only [H, sub_self, mul_zero]
    nlinarith
  obtain ⟨t, ht⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt hH continuous_const) ⟨ρ, hneg⟩
  exact ⟨c, t, ht⟩

/-- `(X + a)² - b`. -/
def qd (a b : ℂ) : ℂ[X] := X ^ 2 + (C (2 * a) * X + C (a ^ 2 - b))

theorem qd_monic (a b : ℂ) : (qd a b).Monic := monic_X_pow_add (by compute_degree!)

theorem qd_eval (a b t : ℂ) : (qd a b).eval t = (t + a) ^ 2 - b := by
  simp only [qd, eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

end Abs

variable {Z : Setup} {I : Invol Z} {L : Type} [Field L] [NumberField L] {f : Cub} {w : 𝓞 L}
  {ψ : L →ₐ[ℚ] Z.D} {j : Z.D} {β : Lˣ}

theorem nrd_sub_sq (Q : QDat I f w ψ j β) (μ : L) :
    nrdQ (ψ μ - j) ^ 2 = Algebra.norm ℚ (μ ^ 2 - β) ^ 2 := by
  have h1 : (ψ μ - j) * (ψ μ + j) = ψ (μ ^ 2 - β) := by
    rw [map_sub, ← Q.sq, map_pow, pow_two, sub_mul, mul_add, mul_add, (Q.cj μ).eq]; abel
  have h2 : I.s * (ψ μ - j) = (ψ μ + j) * I.s := by
    have hanti : j * I.s = -(I.s * j) := Q.anti
    rw [mul_sub, add_mul, (Q.cs μ).eq, hanti]; abel
  have h3 := congrArg nrdQ h2
  rw [map_mul, map_mul, mul_comm] at h3
  rw [sq, ← CubicSupply.Ob.nrd_emb' Q.fld.1 ψ, ← h1, map_mul,
    ← mul_right_cancel₀ (CubicSupply.Ob.nrd_ne (s_ne I)) h3]

theorem nrd_sub (Q : QDat I f w ψ j β) (μ : L) :
    nrdQ (ψ μ - j) = Algebra.norm ℚ (μ ^ 2 - β) := by
  let E := Emb.any Q.fld.1
  let g : ℂ[X] := qd (E.σ 0 μ) (E.σ 0 β) * qd (E.σ 1 μ) (E.σ 1 β) * qd (E.σ 2 μ) (E.σ 2 β)
  have hg : ∀ t : ℚ, g.eval (t : ℂ) = (Algebra.norm ℚ (((t : L) + μ) ^ 2 - β) : ℂ) := fun t => by
    rw [← E.nm_eq]; simp [g, qd_eval, Emb.nm]
  have hp : ∀ t : ℚ, ((chr (j - ψ μ)).map (algebraMap ℚ ℂ)).eval (t : ℂ) =
      (nrdQ (ψ ((t : L) + μ) - j) : ℂ) := fun t => by
    rw [← eq_ratCast (algebraMap ℚ ℂ), eval_map_apply, eval_chr, eq_ratCast, map_add,
      ← eq_ratCast (algebraMap ℚ L), AlgHom.commutes, sub_sub_eq_add_sub]
  have heq : (chr (j - ψ μ)).map (algebraMap ℚ ℂ) = g := by
    refine eq_of_pow_eq ((chr_monic _).map _) (((qd_monic _ _).mul (qd_monic _ _)).mul
      (qd_monic _ _)) two_ne_zero (eq_of_infinite_eval_eq _ _ ?_)
    refine (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono ?_
    rintro _ ⟨t, rfl⟩
    change eval _ _ = eval _ _
    rw [eval_pow, eval_pow, hp, hg, ← Rat.cast_pow, ← Rat.cast_pow, nrd_sub_sq Q]
  have := hp 0
  rw [heq, hg] at this
  simpa using this.symm

theorem norm_sub_nonneg (Q : QDat I f w ψ j β) (μ : L) : 0 ≤ Algebra.norm ℚ (μ ^ 2 - β) := by
  rw [← nrd_sub Q]
  by_cases h : ψ μ - j = 0
  · rw [h, nrdQ_zero]
  · exact (nrdQ_pos h).le

theorem real_neg (Q : QDat I f w ψ j β) (σ : L →+* ℝ) : σ β < 0 := by
  have F := cf_dat Q
  have hne : σ β ≠ 0 := (map_ne_zero σ).2 β.ne_zero
  refine lt_of_le_of_ne (not_lt.1 fun hb => ?_) hne
  let E := Emb.ofFirst F.deg (Complex.ofRealHom.comp σ)
  have h0 : ∀ x, E.σ 0 x = (σ x : ℂ) := fun x => by
    simp only [E, Emb.ofFirst_zero]; rfl
  obtain ⟨ha, hb', -⟩ := E.coeffs F.nr F.rtL
  have hyz : (E.σ 1 w - σ w) * (E.σ 2 w - σ w) =
      ((3 * σ w ^ 2 + 2 * ((-f.a : ℤ) : ℝ) * σ w + f.b : ℝ) : ℂ) := by
    push_cast at ha ⊢
    simp only [Emb.tr, Emb.md, h0] at ha hb'
    linear_combination -2 * (σ w : ℂ) * ha - hb'
  obtain ⟨c, t, ht⟩ := exists_neg_cof (b1 := E.σ 1 β) (b2 := E.σ 2 β) hb (der_map_ne F σ) hyz
  have hn := E.nm_eq (((c : L) * ((w : L) - t)) ^ 2 - β)
  simp only [Emb.nm, h0, map_sub, map_pow, map_mul, map_natCast, map_ratCast] at hn
  have := congrArg Complex.re hn
  rw [mul_assoc] at this
  simp only [Complex.ratCast_re] at this
  have e : (((c : ℝ) * (σ w - t)) ^ 2 - σ β) * cof (E.σ 1 w) (E.σ 2 w) (E.σ 1 β) (E.σ 2 β) c t =
      (Algebra.norm ℚ (((c : L) * ((w : L) - t)) ^ 2 - β) : ℝ) := by
    rw [← this, cof, ← Complex.re_ofReal_mul]
    congr 2
  rw [e] at ht
  exact absurd (norm_sub_nonneg Q _) (not_le.2 (by exact_mod_cast ht))

end

end LayerExclusion.Iso
end
