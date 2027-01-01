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
public import CubicKernel.Windows.Criterion
public import CubicKernel.Windows.InvSet

@[expose] public section

/-!
# The common end of the proofs in Sections 8 and 9

A family of windows indexed by `n`, of size `R = q^n`, with `|P| ≤ C R^d`,
`log |Q| ≤ C R^d` and `|S| ≤ exp (-c R) |B|` for good elements, contradicts the criterion.
-/

namespace CubicKernel.Layers

open Real Filter

/-- A finite quotient of `Γ` that is an extension of `P` by `ker q`. -/
structure Window (Γ : Type) [Group Γ] where
  Q : Type
  P : Type
  [gQ : Group Q]
  [gP : Group P]
  [fQ : Finite Q]
  [fP : Finite P]
  pr : Γ →* Q
  surj : Function.Surjective pr
  q : Q →* P

attribute [instance] Window.gQ Window.gP Window.fQ Window.fP

/-- Every good element `t` commutes with some `s` such that `|S(t,s)| ≤ ε |B|`. -/
def Window.Catches {Γ : Type} [Group Γ] (W : Window Γ) (good : Set Γ) (ε : ℝ) : Prop :=
  ∀ t ∈ good, ∃ s, Commute t s ∧
    (Nat.card (commSet W.q (W.q (W.pr t)) (W.q (W.pr s))) : ℝ) ≤ ε * Nat.card W.q.ker

theorem Window.card_eq {Γ : Type} [Group Γ] (W : Window Γ) (hq : Function.Surjective W.q) :
    Nat.card W.Q = Nat.card W.P * Nat.card W.q.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup W.q.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective W.q hq).toEquiv]

/-- The windows available for one set of good elements. -/
def Windows {Γ : Type} [Group Γ] (good : Set Γ) : Prop :=
  ∃ (q C c : ℝ) (d n₀ : ℕ), 1 < q ∧ 0 < C ∧ 0 < c ∧ ∀ n, n₀ ≤ n →
    ∃ W : Window Γ, Function.Surjective W.q ∧
      (Nat.card W.P : ℝ) ≤ C * (q ^ n) ^ d ∧ log (Nat.card W.Q) ≤ C * (q ^ n) ^ d ∧
      W.Catches good (exp (-c * q ^ n))

/-- Choose the least admissible scale above `L`. -/
theorem exists_scale {q : ℝ} (hq : 1 < q) (n₀ : ℕ) {L : ℝ} (hL : q ^ n₀ ≤ L) :
    ∃ n, n₀ ≤ n ∧ L ≤ q ^ n ∧ q ^ n ≤ q * L := by
  classical
  have hL0 : 0 < L := lt_of_lt_of_le (pow_pos (by linarith) _) hL
  have hex : ∃ n, L ≤ q ^ n := (pow_unbounded_of_one_lt L hq).imp fun _ h => h.le
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    have : q ^ Nat.find hex < q ^ n₀ := pow_lt_pow_right₀ hq (not_le.1 h)
    linarith [Nat.find_spec hex]
  · rcases h : Nat.find hex with _ | m
    · rw [pow_zero]; nlinarith [one_le_pow₀ (n := n₀) hq.le]
    · have := not_le.1 (Nat.find_min hex (show m < Nat.find hex by omega))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left this.le (by linarith)

/-- For large `T`, a family of windows yields a quotient contradicting the criterion. -/
theorem Windows.eventually {Γ : Type} [Group Γ] {good : Set Γ} (h : Windows good) :
    ∃ d : ℕ, ∀ᶠ T in atTop, ∃ (W : Window Γ) (Inv : Set W.Q),
      log (Nat.card W.Q) ≤ T ^ ((d : ℝ) + 1) ∧
      (Nat.card Inv : ℝ) ≤ exp (-T) * Nat.card W.Q ∧ good ⊆ W.pr ⁻¹' Inv := by
  obtain ⟨q, C, c, d, n₀, hq, hC, hc, hW⟩ := h
  refine ⟨d, ?_⟩
  set A := C * (2 * q / c) ^ d with hA
  have hA0 : 0 < A := by positivity
  have hlog := (isLittleO_log_rpow_atTop (r := 1) one_pos).bound
    (c := 1 / (2 * (d + 1) + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop (max 1 A), eventually_ge_atTop (c / 2 * q ^ n₀),
    hlog] with T hT hT2 hlog
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTA : A ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  obtain ⟨n, hn, hL, hL'⟩ := exists_scale hq n₀ (L := 2 * T / c)
    (by rw [le_div_iff₀ hc]; linarith)
  obtain ⟨W, hsurj, hP, hQ, hcat⟩ := hW n hn
  have hR0 : 0 < q ^ n := pow_pos (by linarith) _
  have hbound : C * (q ^ n) ^ d ≤ A * T ^ d := by
    rw [hA, mul_assoc, ← mul_pow]
    gcongr
    calc q ^ n ≤ q * (2 * T / c) := hL'
      _ = _ := by ring
  have hP0 : (0 : ℝ) < Nat.card W.P := by exact_mod_cast Nat.card_pos
  have hP1 : (1 : ℝ) ≤ Nat.card W.P := by exact_mod_cast Nat.card_pos
  refine ⟨W, invSet W.q (exp (-c * q ^ n)), ?_, ?_, fun t ht => ?_⟩
  · rw [rpow_add_one hT0.ne', rpow_natCast]
    calc _ ≤ A * T ^ d := hQ.trans hbound
      _ ≤ T ^ d * T := by rw [mul_comm]; gcongr
  · refine (card_invSet_le W.q (exp_pos _).le).trans ?_
    rw [W.card_eq hsurj]; push_cast
    have hlP : log (Nat.card W.P) ≤ T / 2 := by
      have h1 : log (Nat.card W.P) ≤ log (A * T ^ d) := log_le_log hP0 (hP.trans hbound)
      rw [log_mul hA0.ne' (by positivity), log_pow] at h1
      rw [rpow_one, norm_of_nonneg (log_nonneg hT1), norm_of_nonneg hT0.le] at hlog
      have h2 : ((d : ℝ) + 1) * log T ≤ T / 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlog
        nlinarith [log_nonneg hT1]
      have h3 : log A ≤ log T := log_le_log hA0 hTA
      linarith
    have hcR : 2 * T ≤ c * q ^ n := by rwa [div_le_iff₀' hc] at hL
    have : (Nat.card W.P : ℝ) * exp (-c * q ^ n) ≤ exp (-T) := by
      rw [← exp_log hP0, ← exp_add, exp_le_exp]; linarith
    calc (Nat.card W.P : ℝ) ^ 2 * (exp (-c * q ^ n) * Nat.card W.q.ker)
        = (Nat.card W.P * exp (-c * q ^ n)) * (Nat.card W.P * Nat.card W.q.ker) := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨s, hs, hle⟩ := hcat t ht
    exact mem_invSet W.q (hs.map W.pr) hle

/-- The criterion excludes windows for every member of the family. -/
theorem Criterion.false_of_windows {Γ ι : Type} [Group Γ] {μ : ℝ → Γ →₀ ℝ} {s : Finset ι}
    {good : ι → Set Γ} (hcrit : Criterion μ s good) (h : ∀ v ∈ s, Windows (good v)) : False := by
  classical
  choose! d hd using fun v hv => (h v hv).eventually
  set D := s.sup d
  have hall : ∀ᶠ T in atTop, ∀ v ∈ s, ∃ (W : Window Γ) (Inv : Set W.Q),
      log (Nat.card W.Q) ≤ T ^ ((d v : ℝ) + 1) ∧
      (Nat.card Inv : ℝ) ≤ exp (-T) * Nat.card W.Q ∧ good v ⊆ W.pr ⁻¹' Inv :=
    (eventually_all_finset s).2 hd
  obtain ⟨T, ⟨⟨v, hv, hheavy⟩, hno⟩, hT, hT1⟩ :=
    ((hcrit ((D : ℝ) + 1) (by positivity)).and (hall.and (eventually_ge_atTop (1 : ℝ)))).exists
  obtain ⟨W, Inv, h1, h2, h3⟩ := hT v hv
  refine hno v hv hheavy W.Q W.pr W.surj Inv (h1.trans ?_) h2 h3
  have : d v ≤ D := Finset.le_sup hv
  exact rpow_le_rpow_of_exponent_le hT1 (by gcongr)

end CubicKernel.Layers
