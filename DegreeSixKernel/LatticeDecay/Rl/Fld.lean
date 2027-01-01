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
public import DegreeSixKernel.LatticeDecay.Rl.Inv
public import DegreeSixKernel.CubicSupply.Box
public import DegreeSixKernel.CubicSupply.FundUnit
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The cubic field and its embeddings -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Rl

open KernelCore LatticeDecay.Ord LatticeDecay.Sh LatticeDecay.Hq DegreeSixKernel NumberField Module
open scoped Quaternion

noncomputable section
section Field

variable {L : Type} [Field L] [NumberField L]

theorem cub_root {f : Cub} {w : 𝓞 L} (h : IsField L f w) :
    (w : L) ^ 3 - f.a * (w : L) ^ 2 + f.b * w - f.c = 0 := by
  have := congrArg (algebraMap (𝓞 L) L) h.2
  simpa [Cub.poly] using this

theorem map_cub {K : Type} [Field K] (φ : L →+* K) {f : Cub} {w : L}
    (h : w ^ 3 - f.a * w ^ 2 + f.b * w - f.c = 0) : CubicSupply.Box.cub (f.a : K) f.b f.c (φ w) = 0 := by
  have := congrArg φ h
  simpa [CubicSupply.Box.cub] using this

/-- `w` is not rational. -/
theorem not_rat {f : Cub} {w : L} {H r α β : ℝ} (hH : 1000 ≤ H)
    (R : CubicSupply.Box.Roots H f.a f.b f.c r α β) (h : w ^ 3 - f.a * w ^ 2 + f.b * w - f.c = 0)
    (q : ℚ) : (q : L) ≠ w := by
  rintro rfl
  have h2 : q ^ 3 - f.a * q ^ 2 + f.b * q - f.c = 0 := by exact_mod_cast h
  have h1 : (q : ℝ) = r := R.eq_of_real hH (by
    have := congrArg (Rat.cast : ℚ → ℝ) h2
    push_cast at this; exact this)
  have hi : IsIntegral ℤ q := by
    refine ⟨f.poly ℤ, ?_, ?_⟩
    · unfold Cub.poly; monicity!
    · rw [← Polynomial.aeval_def]; simpa [Cub.poly] using h2
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have := R.w1; have := R.w2
  simp at h1
  have a1 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have a2 : n < (0 : ℤ) := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
  omega

theorem deg_three {w : L} (h3 : finrank ℚ L = 3) (hw : ∀ q : ℚ, (q : L) ≠ w) :
    (minpoly ℚ w).natDegree = 3 := by
  have hi := IsIntegral.of_finite ℚ w
  have hd := minpoly.degree_dvd hi
  rw [h3] at hd
  refine ((Nat.dvd_prime Nat.prime_three).1 hd).resolve_left fun e ↦ ?_
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 e
  exact hw q (by simpa using hq)

/-- Every element is a quadratic polynomial in a generator. -/
theorem exists_quadQ {w : L} (h3 : finrank ℚ L = 3) (hw : (minpoly ℚ w).natDegree = 3) (y : L) :
    ∃ a b c : ℚ, y = quad w a b c := by
  have hli : LinearIndependent ℚ fun i : Fin 3 ↦ w ^ (i : ℕ) := by
    have := linearIndependent_pow (K := ℚ) w
    rwa [hw] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1
    ((hli.span_eq_top_of_card_eq_finrank (by simp [h3])).ge (Submodule.mem_top (x := y)))
  refine ⟨c 0, c 1, c 2, ?_⟩
  rw [← hc, Fin.sum_univ_three]
  simp [quad, sq]

/-- The embeddings of `L` and the action of units. -/
theorem exists_units {f : Cub} {w : L} {H r α β : ℝ} (hH : 1000 ≤ H)
    (R : CubicSupply.Box.Roots H f.a f.b f.c r α β) (h : w ^ 3 - f.a * w ^ 2 + f.b * w - f.c = 0)
    (hL : CubicSupply.FU.IsCC L) :
    ∃ (σ : L →+* ℝ) (τ : L →+* ℂ), σ w = r ∧ τ w = ⟨α, β⟩ ∧
      ∀ y : L, IsIntegral ℤ y → IsIntegral ℤ y⁻¹ → y ≠ 0 →
        |σ y| * ‖τ y‖ ^ 2 = 1 ∧ ∃ (n : ℤ) (ε : ℝ), |ε| = 1 ∧
          σ y = Real.exp (n * Units.regulator L) * ε := by
  obtain ⟨v, hv, u, hu, hgen, -, -, hlog, -⟩ := hL.exists_fundUnit
  obtain ⟨v', p, hv', hp, hall⟩ := hL.exists_places
  obtain rfl : v = v' := (hall v).resolve_right (InfinitePlace.ne_of_isReal_isComplex hv hp)
  set σ := InfinitePlace.embedding_of_isReal hv
  have hσ : σ w = r := R.eq_of_real hH (by simpa using map_cub σ h)
  obtain ⟨τ, hτ, hτn⟩ : ∃ τ : L →+* ℂ, τ w = ⟨α, β⟩ ∧ ∀ y, ‖τ y‖ = p y := by
    have h0 := map_cub p.embedding h
    have := R.cub_complex (p.embedding w)
    push_cast at this
    rw [this] at h0
    simp only [mul_eq_zero, sub_eq_zero] at h0
    rcases h0 with (e | e) | e
    · exfalso
      have hre : InfinitePlace.IsReal p := by
        refine InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun y ↦ ?_))
        obtain ⟨a, b, c, rfl⟩ := exists_quadQ hL.1 (deg_three hL.1 (not_rat hH R h)) y
        simp [quad, e, Rat.smul_def]
      exact InfinitePlace.not_isReal_iff_isComplex.2 hp hre
    · exact ⟨_, e, InfinitePlace.norm_embedding_eq p⟩
    · exact ⟨ComplexEmbedding.conjugate p.embedding, by rw [ComplexEmbedding.conjugate_coe_eq, e]; apply Complex.ext <;> simp,
        fun y ↦ by rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj,
          InfinitePlace.norm_embedding_eq]⟩
  refine ⟨σ, τ, hσ, hτ, fun y hy hy' hy0 ↦ ?_⟩
  let x : (𝓞 L)ˣ := ⟨⟨y, hy⟩, ⟨y⁻¹, hy'⟩, RingOfIntegers.ext (mul_inv_cancel₀ hy0),
    RingOfIntegers.ext (inv_mul_cancel₀ hy0)⟩
  have hx : (x : L) = y := rfl
  have hexp : ∀ n : ℤ, σ ((u ^ n : (𝓞 L)ˣ) : L) = Real.exp (n * Units.regulator L) := fun n ↦ by
    rw [Units.coe_zpow, map_zpow₀, mul_comm, Real.exp_mul, Real.rpow_intCast, ← hlog, Real.exp_log (one_pos.trans hu)]
  refine ⟨?_, ?_⟩
  · have := CubicSupply.FU.abs_norm_eq hv hp hall (x : L)
    rw [Units.norm, ← CubicSupply.FU.abs_real hv, ← hτn] at this
    simpa [hx] using this.symm
  · obtain ⟨n, e | e⟩ := hgen x
    · exact ⟨n, 1, abs_one, by rw [mul_one, ← hexp, ← e, hx]⟩
    · exact ⟨n, -1, by simp, by rw [← hexp, ← hx, e, CubicSupply.FU.coe_neg, map_neg]; ring⟩

end Field

end

end LatticeDecay.Rl
end
