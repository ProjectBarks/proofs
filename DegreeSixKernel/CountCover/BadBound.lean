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
public import DegreeSixKernel.CountCover.En.Wit
public import DegreeSixKernel.CountCover.Cnt.Main
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The bound for undetected cubics (Proposition 18 of the written proof)

Each undetected member of the family carries a witness whose isometric images lie, modulo the
product of the test primes, in a set of density at most `(1999/2000)^|Q|`. The counting theorem
`Cnt.card_wit_le` with precision parameter `⌈X^(1/100)⌉` then gives the bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace CountCover.En

open Filter Finset
open KernelCore (Cub Req Member TestPrime Detects)

/-- The precision parameter. -/
noncomputable def prec (X : ℝ) : ℕ := ⌈X ^ (1 / 100 : ℝ)⌉₊

theorem eventually_prec (Q0 j : ℕ) : ∀ᶠ X : ℝ in atTop, 1000 ≤ X ^ 2 ∧ 0 < Real.log X ∧
    Q0 ≤ prec X ∧ (prec X : ℝ) ^ 100 ≤ X ^ 2 ∧ X ^ (1 / 1000 : ℝ) ≤ prec X ∧
    Real.log X ^ j ≤ prec X := by
  have hs : (0 : ℝ) < 1 / 100 := by norm_num
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ 100),
    (tendsto_rpow_atTop hs).eventually_ge_atTop (Q0 : ℝ),
    (isLittleO_log_rpow_rpow_atTop (j : ℝ) hs).bound one_pos,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hX hQ hlog hpos
  have h100 : (100 : ℝ) ≤ 2 ^ 100 := by norm_num
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  set t := X ^ (1 / 100 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hX1 hs.le
  have hp1 : t ≤ prec X := Nat.le_ceil t
  have hp2 : (prec X : ℝ) ≤ 2 * t := by
    have : (prec X : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have ht100 : t ^ 100 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hX0]; norm_num
  refine ⟨by nlinarith, hpos, by exact_mod_cast hQ.trans hp1, ?_,
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hp1, ?_⟩
  · calc (prec X : ℝ) ^ 100 ≤ (2 * t) ^ 100 := pow_le_pow_left₀ (by positivity) hp2 _
      _ = 2 ^ 100 * X := by rw [mul_pow, ht100]
      _ ≤ X * X := mul_le_mul_of_nonneg_right hX hX0
      _ = X ^ 2 := (sq X).symm
  · rw [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by linarith)] at hlog
    exact hlog.trans hp1

/-- The bound at one fixed `X`. -/
theorem card_bad_le {A : ℝ} {Q0 : ℕ} (hA : 0 < A)
    (hcount : ∀ (H : ℝ) (Q P : ℕ) [NeZero P], Q0 ≤ Q → (Q : ℝ) ^ 100 ≤ H → P ≤ Q →
      ∀ (B : Finset (Cnt.V6 (ZMod P))) (S : Finset (ℤ × ℤ × ℤ)),
        (∀ f ∈ S, Nonempty (Cnt.Wit H B f)) →
        (S.card : ℝ) ≤ A * H ^ 5 * (B.card / (P : ℝ) ^ 6 + 1 / Q))
    {j : ℕ} {R : Req} {N : ℕ} {X : ℝ} (hH : 1000 ≤ X ^ 2) (hlog : 0 < Real.log X)
    (h0 : Q0 ≤ prec X) (h1 : (prec X : ℝ) ^ 100 ≤ X ^ 2) (h2 : X ^ (1 / 1000 : ℝ) ≤ prec X)
    (h3 : Real.log X ^ j ≤ prec X) (Q : Finset ℕ)
    (hQ : ∀ v ∈ Q, TestPrime v ∧ ¬ v ∣ R.Mf)
    (hP : ((∏ v ∈ Q, v : ℕ) : ℝ) ≤ X ^ (1 / 1000 : ℝ)) (S : Finset Cub)
    (hS : ∀ f ∈ S, Member R N X f ∧ ∀ v ∈ Q, ¬ Detects v f) :
    S.card ≤ A * X ^ 10 * ((1999 / 2000 : ℝ) ^ Q.card + 1 / Real.log X ^ j) := by
  have hp : ∀ v ∈ Q, v.Prime := fun v hv => (hQ v hv).1.1
  have : ∀ v : Q, NeZero (v : ℕ) := fun v => ⟨(hp v v.2).ne_zero⟩
  have hprod : (∏ v : Q, (v : ℕ)) = ∏ v ∈ Q, v := prod_coe_sort Q id
  have : NeZero (∏ v : Q, (v : ℕ)) := ⟨prod_ne_zero_iff.2 fun v _ => (hp v v.2).ne_zero⟩
  have hle : (∏ v : Q, (v : ℕ)) ≤ prec X := by
    rw [hprod]; exact_mod_cast hP.trans h2
  have hc := hcount (X ^ 2) (prec X) _ h0 h1 hle (badSet Q hp) (S.image tri) fun f' hf' => by
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hf'
    obtain ⟨hm, hnd⟩ := hS f hf
    obtain ⟨L, _, _, w, hw⟩ := hm.field
    obtain ⟨hcc, -, -, hd⟩ := hm.props L w hw
    exact nonempty_wit ⟨w, R.irr f hm.cong, hw⟩ R.pos.2.2.2 hd hcc hH hm.box hp
      (fun v hv => (hQ v hv).1.2.2)
      (fun v hv L' _ _ w' hw' hdvd => (hQ v hv).2
        ((hm.props L' w' hw').2.1 v (Nat.mem_primeFactors.2
          ⟨hp v hv, hdvd, (⟨w', R.irr f hm.cong, hw'⟩ : Fld f L').idx_ne_zero⟩))) hnd
  rw [card_image_of_injective _ tri_inj] at hc
  refine hc.trans ?_
  rw [show (X ^ 2) ^ 5 = X ^ 10 by ring]
  have hP0 : (0 : ℝ) < ((∏ v : Q, (v : ℕ) : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
  gcongr
  · rw [div_le_iff₀ (by positivity)]
    exact card_badSet_le Q hp fun v hv => ⟨(hQ v hv).1.2.2, (hQ v hv).1.2.1⟩

end CountCover.En

namespace CountCover

/-- **Proposition 18 of the written proof.** -/
theorem badBound : KernelCore.Contract.BadBound := by
  obtain ⟨A, Q0, hA, hcount⟩ := Cnt.card_wit_le
  refine ⟨1, 1000, 1999 / 2000, one_ne_zero, by norm_num, by norm_num, fun j R N _ => ⟨A, ?_⟩⟩
  filter_upwards [En.eventually_prec Q0 j] with X ⟨hH, hlog, h0, h1, h2, h3⟩ Q hQ hP S hS
  exact En.card_bad_le hA hcount hH hlog h0 h1 h2 h3 Q
    (fun v hv => ⟨(hQ v hv).1, fun h => (hQ v hv).2.2.1 (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h _) _)⟩) hP S hS

end CountCover
end
