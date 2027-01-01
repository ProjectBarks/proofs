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

public import FunctionFieldKernel.Abelian.Asymp
public import FunctionFieldKernel.Crit.Criterion.Mass

/-!
# Proposition 17 over the abstract criterion `Crit`

The tests are those of `Crit`, admissible at the auxiliary scale `k ^ 2`, so that the
test families of `Crit` apply verbatim with `k` constraints.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Real Filter Crit

/-- `kk = ⌈kp X⌉`. -/
noncomputable def kk (kp X : ℝ) : ℕ := ⌈kp * X⌉₊

theorem width_sq (k : ℕ) : width ((k : ℝ) ^ 2) = k := by
  rw [width, sqrt_sq (Nat.cast_nonneg _), Nat.ceil_natCast]

variable {Γ V L : Type} [Group Γ] [MulAction Γ V]

/-- **Proposition 16.** For levels with logarithm at most `ε₁ T`, the good elements have
mass at least `exp(-C₃ (logSize + log T))`. -/
def ExpSupply (M : Model Γ V) (logSize : L → ℝ) (good : L → Set Γ) : Prop :=
  ∃ (ε₁ C₃ : ℝ) (T₁ : ℕ), 0 < ε₁ ∧ 0 ≤ C₃ ∧ ∀ T : ℕ, T₁ ≤ T → ∀ l : L,
    logSize l ≤ ε₁ * T → supplyBound C₃ (logSize l) T ≤ M.mass T (good l)

/-- The conclusion of Proposition 17 for one model and one family of levels. -/
def NoCover (_M : Model Γ V) (logSize : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ kp C₉ c₁₀ : ℝ, 0 < kp → 0 ≤ C₉ → 0 < c₁₀ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (l : L) (H : Subgroup Γ) (m : ℕ) (t : Fin m → Test H),
      logSize l ≤ ε * X → H.Normal → H.FiniteIndex → (H.index : ℝ) ≤ exp (ε * X) →
      (m : ℝ) ≤ exp (ε * X) → (∀ i, (t i).Admissible C₉ c₁₀ ((kk kp X : ℝ) ^ 2)) →
      ¬ Covers (good l) t

/-- **Proposition 17.** -/
theorem noCover (htests : TestStatement) (M : Model Γ V) {logSize : L → ℝ} {good : L → Set Γ}
    (hsup : ExpSupply M logSize good) : NoCover M logSize good := by
  intro kp C₉ c₁₀ hkp hC₉ hc₁₀
  obtain ⟨C₀, C₂, c, hC₀, hC₂, hc, -, hbound⟩ := htests Γ V M
  obtain ⟨ε₁, C₃, T₁, hε₁, hC₃, hgood⟩ := hsup
  obtain ⟨ε, hε, hev⟩ := exists_eps (a := c₁₀ * kp) (b := C₉ * (kp + 1)) (d := 2 * C₉) T₁ hε₁ hC₃
    (by positivity) hC₀.le hC₂.le hc
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (2 * (kp + 1)), eventually_ge_atTop (1 : ℝ)] with
    X ⟨T, hT₁, hT, hεT, U, hU, hlt, hle⟩ hXk hX1 l H m t hl hN hFI hidx hm ht hcov
  have hX0 : 0 < X := by linarith
  have hk1 : kp * X ≤ kk kp X := Nat.le_ceil _
  have hk2 : (kk kp X : ℝ) ≤ (kp + 1) * X := by
    have : (kk kp X : ℝ) < kp * X + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hk0 : (0 : ℝ) < kk kp X := lt_of_lt_of_le (by positivity) hk1
  have hidx1 : (1 : ℝ) ≤ H.index := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have h2 : ∀ i, M.mass T (t i).lift ≤ U := fun i => by
    obtain ⟨hθ, hcard, hη⟩ := ht i
    rw [width_sq] at hθ hcard hη
    refine (hbound H (t i) T hT).trans (hle _ _ _ _ hidx1 hidx
      (by exact_mod_cast Fintype.card_pos) ?_ ?_ (le_trans ?_ hη))
    · exact hcard.trans (by rw [mul_assoc]; gcongr)
    · refine hθ.trans (exp_le_exp.2 ?_)
      rw [neg_mul, neg_mul, mul_assoc]
      gcongr
    · rw [show -(2 * C₉) = (2 : ℕ) * -C₉ by push_cast; ring, rpow_mul hX0.le, rpow_natCast]
      exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
  have h3 : M.mass T (good l) ≤ exp (ε * X) * U := by
    calc M.mass T (good l) ≤ ∑ i, M.mass T (t i).lift := Criterion.mass_le_sum M _ hcov
      _ ≤ ∑ _i : Fin m, U := Finset.sum_le_sum fun i _ => h2 i
      _ = m * U := by simp
      _ ≤ exp (ε * X) * U := mul_le_mul_of_nonneg_right hm hU
  linarith [hgood T hT₁ l (hl.trans hεT), hlt _ hl]

/-- The polynomial form of the criterion used in `Crit`. -/
def PolyNoCover (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ C₁ C₈ C₉ c₁₀ : ℝ, 1 ≤ C₁ → 1 ≤ C₈ → 1 ≤ C₉ → 0 < c₁₀ →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (l : L) (H : Subgroup Γ) (m : ℕ) (t : Fin m → Test H),
        Admissible size C₁ C₈ C₉ c₁₀ X l H m t → ¬ Covers (good l) t

/-- Proposition 17 implies the polynomial criterion, so the results of `Crit` that
assume the latter apply. -/
theorem NoCover.poly {M : Model Γ V} {size : L → ℝ} {good : L → Set Γ}
    (h : NoCover M (fun l => log (max (size l) 1)) good) : PolyNoCover size good := by
  intro C₁ C₈ C₉ c₁₀ h₁ h₈ h₉ h₁₀
  obtain ⟨ε, hε, hev⟩ := h 1 C₉ c₁₀ one_pos (by linarith) h₁₀
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (hev.and
    (eventually_log_le (2 * (C₁ + C₈)) (2 * (C₁ + C₈)) hε))
  refine ⟨max Y₀ 1 ^ 2, fun X hX l H m t ⟨hl, hN, hF, hidx, hm, ht⟩ => ?_⟩
  have hY1 : 1 ≤ max Y₀ 1 := le_max_right _ _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hY1) hX
  have hX0 : 0 < X := by linarith
  set k := width X with hk
  have hks : sqrt X ≤ k := Nat.le_ceil _
  have hk1 : (1 : ℝ) ≤ k := le_trans (one_le_sqrt.2 hX1) hks
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨hno, hlog⟩ := hY₀ k (le_trans (le_max_left _ _) (((le_sqrt (by linarith) hX0.le).2 hX).trans hks))
  have hXk : X ≤ (k : ℝ) ^ 2 := by
    rw [← sq_sqrt hX0.le]; gcongr
  have hlogX : log X ≤ 2 * log k := by
    have := log_le_log hX0 hXk
    rwa [log_pow] at this
  have hlk : 0 ≤ log k := log_nonneg hk1
  have hlX : 0 ≤ log X := log_nonneg hX1
  have bound : ∀ C, 0 ≤ C → C ≤ C₁ + C₈ → X ^ C ≤ exp (ε * k) := fun C hC hC' => by
    rw [rpow_def_of_pos hX0, exp_le_exp]
    have : C * log X ≤ (C₁ + C₈) * (2 * log k) := by gcongr
    nlinarith
  have hkk : kk 1 k = k := by rw [kk, one_mul, Nat.ceil_natCast]
  refine hno l H m t ?_ hN hF (hidx.trans (bound C₈ (by linarith) (by linarith)))
    (hm.trans (bound C₈ (by linarith) (by linarith))) (fun i => ?_)
  · rw [← exp_le_exp, exp_log (by positivity)]
    exact max_le (hl.trans (bound C₁ (by linarith) (by linarith))) (one_le_exp (by positivity))
  · rw [hkk, Test.Admissible, width_sq]; exact ht i

end AbelianLayer
