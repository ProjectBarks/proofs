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

public import QuaternionKernel.Zeta.Window
public import QuaternionKernel.Contracts

/-!
# A lower bound for class number times regulator of quadratic extensions

`QuaternionKernel.Zeta.zeta` proves `QuaternionKernel.ClassBound` for every number field, with no hypotheses and no
exceptional field. The proof replaces Stark's lemmas by the determinant bound on inert primes
(Green; van Dijk; Banks, arXiv:2610.31402, §7) and a uniform upper bound for ideal counts.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.all false

namespace QuaternionKernel.Zeta

open NumberField Module Real Filter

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

/-- The bound for every quadratic extension of `k`, with no exception. -/
theorem bound (k : Type) [Field k] [NumberField k] :
    ∃ c₅ Q₀ : ℝ, 0 < c₅ ∧ ∀ Qd : ℝ, Q₀ ≤ Qd →
      ∀ (L : Type) [Field L] [NumberField L] [Algebra k L], finrank k L = 2 →
        |(discr L : ℝ)| ≤ Qd →
        c₅ * √|(discr L : ℝ)| / log Qd ≤ classNumber L * Units.regulator L := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (mass_ge (L := k))
  obtain ⟨m₀, hm₀⟩ := pow_unbounded_of_one_lt x₀ one_lt_two
  obtain ⟨A, hA, hmaj⟩ := (polyB_major (k := k)).mono m₀
  have hc := resC_pos (k := k)
  refine ⟨resC k / (A * 4 ^ (finrank ℚ k * 2)), 3, by positivity, fun Qd hQ => ?_⟩
  intro L _ _ _ hdeg hD
  obtain ⟨m, hm, hm1, hml, h1, h2⟩ := hmaj Qd hQ
  obtain ⟨g, hg⟩ := exists_gen' hdeg
  obtain ⟨hW, hthr, hR, hC⟩ := major_spec g hD hg h1 h2
  have hκ := residue_ge' g (genW_nonneg _ (by linarith)) hW hm1 hthr hR hC fun x hx =>
    hx₀ x ((hm₀.le.trans (pow_le_pow_right₀ one_le_two hm)).trans hx)
  have hh := residue_mul_sqrt_le L
  rw [g.finrank_eq'] at hh
  exact combine hc hA (by positivity) (by exact_mod_cast hm1) hml (sqrt_nonneg _) hκ hh

/-- **Lemma 18**, unconditionally. -/
theorem zeta : QuaternionKernel.Contract.Zeta := fun k _ _ => by
  obtain ⟨c₅, Q₀, hc, h⟩ := bound k
  exact ⟨c₅, Q₀, hc, fun Qd hQ => ⟨1, one_ne_zero, fun L _ _ _ _ hdeg _ _ _ hD =>
    h Qd hQ L hdeg hD⟩⟩

end QuaternionKernel.Zeta
