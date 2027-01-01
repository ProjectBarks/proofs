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

public import QuaternionKernel.Mass.Assemble
public import QuaternionKernel.Mass.Discr

/-!
# Combining Lemmas 5, 17 and 18

Lemma 18 is stated for `|disc L|` and translated to `Nm(F)` by `QuadExt.discr_bounds`.
Lemma 17 is stated for any model `L` of `k(√F)`, with a finite set of elements of the
right trace.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real Filter Finset NumberField Module

variable {K : Type} [Field K] [NumberField K]

/-- `|Cl(L)| Reg_L`. -/
noncomputable def hR (L : Type) [Field L] [NumberField L] : ℝ :=
  classNumber L * Units.regulator L

/-- The field `k(√F)` exists. -/
theorem exists_quadExt {F : K} (hF : ¬ IsSquare F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : _root_.Algebra K L) (E : QuadExt K L),
      E.F = F := by
  have : Fact (∀ r : K, r ^ 2 ≠ F + 0 * r) := ⟨fun r h => hF ⟨r, by rw [← sq, h]; ring⟩⟩
  have : NumberField (QuadraticAlgebra K F 0) := NumberField.of_module_finite K _
  refine ⟨QuadraticAlgebra K F 0, inferInstance, inferInstance, inferInstance,
    ⟨F, QuadraticAlgebra.omega, ?_, QuadraticAlgebra.finrank_eq_two _ _, hF⟩, rfl⟩
  rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero,
    ← _root_.Algebra.algebraMap_eq_smul_one]

variable (K) in
/-- Lemma 18 with exponent `q` of `log Qd` and a nonzero exceptional class. -/
def ClsBound (q : ℕ) : Prop :=
  ∃ c₅ Q₀ : ℝ, 0 < c₅ ∧ ∀ Qd : ℝ, Q₀ ≤ Qd → ∃ e : K, e ≠ 0 ∧
    ∀ (L : Type) [Field L] [NumberField L] [_root_.Algebra K L] (E : QuadExt K L),
      ¬ IsSquare (E.F * e) → |(discr L : ℝ)| ≤ Qd →
      c₅ * √|(discr L : ℝ)| / log Qd ^ q ≤ hR L

variable (K) in
/-- The factor `disc(K)² 4^d` between `Nm(F)` and `|disc L|`. -/
noncomputable def discFac : ℝ := (discr K : ℝ) ^ 2 * 4 ^ finrank ℚ K

theorem one_le_discFac : 1 ≤ discFac K := by
  have : (1 : ℝ) ≤ (discr K : ℝ) ^ 2 := by
    exact_mod_cast QuadExt.one_le_sq (discr_ne_zero K)
  exact one_le_mul_of_one_le_of_one_le this (one_le_pow₀ (by norm_num))

/-- Numerical translation from `|disc L|` to `Nm(F)`. -/
theorem translate_bound {c κ δ F D Q : ℝ} {q : ℕ} (hc : 0 < c) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hQ : 2 ≤ Q) (hD : F ≤ 4 ^ finrank ℚ K * D) {m : ℝ}
    (h1 : c * √D / log (discFac K * Q) ^ q ≤ m) :
    κ * (c / (2 ^ finrank ℚ K * (2 * discFac K) ^ q)) * δ * (√F / log Q ^ q) ≤
      κ * δ * m := by
  have hA := one_le_discFac (K := K)
  have hl : 1 / 2 ≤ log Q := by
    have := log_two_gt_d9
    have := log_le_log two_pos hQ
    linarith
  have hl0 : 0 < log Q := by linarith
  have hlA : 0 < log (discFac K * Q) := log_pos (by nlinarith)
  have hle : log (discFac K * Q) ≤ 2 * discFac K * log Q := by
    rw [log_mul (by positivity) (by positivity)]
    have := log_le_sub_one_of_pos (show 0 < discFac K by linarith)
    nlinarith
  have hs : √F ≤ 2 ^ finrank ℚ K * √D := by
    refine (sqrt_le_sqrt hD).trans_eq ?_
    rw [sqrt_mul (by positivity), show (4 : ℝ) ^ finrank ℚ K = (2 ^ finrank ℚ K) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, sqrt_sq (by positivity)]
  calc _ = κ * δ * (c * (√F / 2 ^ finrank ℚ K) / (2 * discFac K * log Q) ^ q) := by
        rw [mul_pow]; ring
    _ ≤ κ * δ * (c * √D / log (discFac K * Q) ^ q) := by
        gcongr
        rw [div_le_iff₀' (by positivity)]; exact hs
    _ ≤ _ := by gcongr

variable {P : Pls K} {J L Γ : Type} {ok : ℕ → J → 𝓞 K → Cfg K → Prop}
  {dens : ℕ → J → ℝ} {fits : L → 𝓞 K → Prop} {clean : Fam P → 𝓞 K → Prop}
  {μ : ℕ → Γ → ℝ} {good : L → Set Γ} {label : Γ → K}

variable (P ok dens fits clean μ good label) in
/-- Lemmas 5 and 17 together: for a clean member and any model `M` of `k(√F)`, a finite set
of good elements of trace `tr t` with mass at least `κ dens |Cl(M)| Reg_M`. -/
def OrbBound : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T in atTop, ∀ (l : L) (j : J) (Φ : Fam P) (z : 𝓞 K),
    ok T j Φ.A Φ.B.cfg → fits l Φ.c → Φ.Mem z → SqFree (Φ.F z) → clean Φ z →
    ∀ (M : Type) [Field M] [NumberField M] [_root_.Algebra K M] (E : QuadExt K M), E.F = Φ.F z →
      ∃ S : Finset Γ, (∀ g ∈ S, g ∈ good l ∧ label g = Φ.tr z) ∧
        κ * dens T j * hR M ≤ ∑ g ∈ S, μ T g

/-- Combining Lemmas 17 and 18. -/
theorem nonempty_orbIn (hμ : Weights μ) {q : ℕ}
    (hc : ClsBound K q) (ho : OrbBound P ok dens fits clean μ good label) :
    Nonempty (OrbIn P ok dens fits clean μ good label) := by
  obtain ⟨c, Q₀, hc, hcl⟩ := hc
  obtain ⟨κ, hκ, ho⟩ := ho
  have hA := one_le_discFac (K := K)
  refine ⟨⟨κ * (c / (2 ^ finrank ℚ K * (2 * discFac K) ^ q)), Q₀, 0, q, by positivity, ?_⟩⟩
  filter_upwards [ho] with T hT Q hQ hQ2
  have hQ' : Q ≤ discFac K * Q := le_mul_of_one_le_left (by linarith) hA
  obtain ⟨e, he, hcl⟩ := hcl _ (hQ.trans hQ')
  refine ⟨e, he, fun l j Φ z hok hfit hm hs hcl' _ hFQ hne => ?_⟩
  obtain ⟨M, _, _, _, E, hE⟩ := exists_quadExt (hm.not_isSquare hs)
  obtain ⟨S, hS, hmass⟩ := hT l j Φ z hok hfit hm hs hcl' M E hE
  obtain ⟨d1, d2⟩ := E.discr_bounds hE hs
  rw [hE] at d1 d2
  have d3 : |(discr M : ℝ)| ≤ discFac K * Q :=
    d2.trans (mul_le_mul_of_nonneg_left hFQ (zero_le_one.trans hA))
  rcases le_or_gt 0 (dens T j) with hd | hd
  · exact (translate_bound (K := K) hc hκ hd hQ2 d1
      (hcl M E (hE ▸ hne) d3)).trans (hmass.trans (hμ.sum_le T S hS))
  · have hl : 0 < log Q := log_pos (by linarith)
    refine le_trans ?_ (hμ.sum_le T ∅ (by simp))
    rw [sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hd.le)
      (by positivity)

end QuaternionKernel.Mass
