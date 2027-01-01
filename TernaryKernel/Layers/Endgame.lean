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

public import TernaryKernel.Core.Defs
public import TernaryKernel.Layers.InvSet

/-!
# The common end of the proofs in Sections 8 and 9

A family of windows indexed by `n`, of size `R = p^(3n)`, with `|P| ≤ C R^d`,
`log |Q| ≤ C R^d` and `|S| ≤ exp (-c R) |B|` for elements good at depth `lv ≤ 3n`,
contradicts the criterion.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open Real Filter CoreLib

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

theorem map_cm {G H : Type*} [Group G] [Group H] (f : G →* H) (x c : G) :
    f (cm x c) = cm (f x) (f c) := by simp [cm]

theorem cm_conj {G : Type*} [Group G] (k x c : G) :
    cm (k⁻¹ * x * k) (k⁻¹ * c * k) = k⁻¹ * cm x c * k := by simp only [cm]; group

/-- `|S(g,h)|` is unchanged when everything is conjugated. -/
theorem card_commSet_conj_all {Q P : Type*} [Group Q] [Group P] (q : Q →* P) (k c x y : Q) :
    Nat.card (commSet q (k⁻¹ * c * k) (q (k⁻¹ * x * k)) (q (k⁻¹ * y * k))) =
      Nat.card (commSet q c (q x) (q y)) := by
  refine Nat.card_congr ((MulAut.conj k).toEquiv.subtypeEquiv fun z => ?_)
  change z ∈ commSet q _ _ _ ↔ k * z * k⁻¹ ∈ commSet q c _ _
  simp only [commSet, Set.mem_ofPred_eq]
  have e : ∀ a b : Q, q (k * a * k⁻¹) = q b ↔ q a = q (k⁻¹ * b * k) := fun a b => by
    simp only [map_mul, map_inv]
    constructor <;> intro h
    · rw [← h]; group
    · rw [h]; group
  have e2 : cm (k * z * k⁻¹) c = k * cm z (k⁻¹ * c * k) * k⁻¹ := by simp only [cm]; group
  rw [e, e2]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨w, hw, hc⟩
    exact ⟨k * w * k⁻¹, (e _ _).2 hw, hc.conj k⟩
  · rintro ⟨w, hw, hc⟩
    refine ⟨k⁻¹ * w * k, (e _ _).1 (by convert hw using 2; group), ?_⟩
    simpa [mul_assoc] using hc.conj k⁻¹

/-- For every good element `g`, `[g, c]` commutes with some `s` such that
`|S(g,s)| ≤ ε |B|`. -/
def Window.Catches {Γ : Type} [Group Γ] (W : Window Γ) (c : Γ) (good : Set Γ) (ε : ℝ) : Prop :=
  ∀ g ∈ good, ∃ s, Commute (cm g c) s ∧
    (Nat.card (commSet W.q (W.pr c) (W.q (W.pr g)) (W.q (W.pr s))) : ℝ) ≤ ε * Nat.card W.q.ker

theorem Window.card_eq {Γ : Type} [Group Γ] (W : Window Γ) (hq : Function.Surjective W.q) :
    Nat.card W.Q = Nat.card W.P * Nat.card W.q.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup W.q.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective W.q hq).toEquiv]

/-- The windows available for a family of sets of good elements. -/
def Windows {Γ : Type} [Group Γ] (p : ℕ) (c₀ : Γ) (good : ℕ → Set Γ) : Prop :=
  ∃ (C c : ℝ) (d n₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ n, n₀ ≤ n →
    ∃ W : Window Γ, Function.Surjective W.q ∧
      (Nat.card W.P : ℝ) ≤ C * (((p : ℝ) ^ 3) ^ n) ^ d ∧
      log (Nat.card W.Q) ≤ C * (((p : ℝ) ^ 3) ^ n) ^ d ∧
      ∀ lv ≤ 3 * n, W.Catches c₀ (good lv) (exp (-c * ((p : ℝ) ^ 3) ^ n))

/-- A supply of good elements contradicts a family of windows. -/
theorem Windows.false {Γ : Type} [Group Γ] {p : ℕ} (hp : 2 ≤ p) {c₀ : Γ} {good : ℕ → Set Γ}
    (hsup : ∀ (C D : ℝ) (e : ℕ), ∀ᶠ T in atTop, ∃ lv : ℕ,
      C * T ≤ (p : ℝ) ^ lv ∧ NoCover (good lv) (D * ((p : ℝ) ^ lv) ^ e) T)
    (h : Windows p c₀ good) : False := by
  obtain ⟨C, c, d, n₀, hC, hc, hW⟩ := h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set A := C * ((p : ℝ) ^ 3) ^ d with hA
  have hA0 : 0 < A := by positivity
  have hlog := (isLittleO_log_rpow_atTop (r := 1) one_pos).bound
    (c := c / (2 * (d + 1))) (by positivity)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hlog
  set M : ℝ := max (max L₀ A) (max 1 ((p : ℝ) ^ (3 * n₀))) with hM
  obtain ⟨T, ⟨lv, hlv, hno⟩, hT⟩ := ((hsup (max (2 / c) M) A d).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hT0 : 0 < T := by linarith
  have hL : 2 * T ≤ c * (p : ℝ) ^ lv := by
    have : 2 / c * T ≤ (p : ℝ) ^ lv :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le) hlv
    rw [div_mul_eq_mul_div, div_le_iff₀' hc] at this; exact this
  have hM0 : 0 ≤ M := le_trans zero_le_one ((le_max_left _ _).trans (le_max_right _ _))
  have hML : M ≤ (p : ℝ) ^ lv :=
    le_trans ((le_mul_of_one_le_right hM0 hT).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le)) hlv
  have hlow : 3 * n₀ ≤ lv := (pow_le_pow_iff_right₀ hp1).1
    (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hML)
  set n := (lv + 2) / 3 with hn
  have hn1 : lv ≤ 3 * n := by omega
  have hn2 : 3 * n ≤ lv + 3 := by omega
  obtain ⟨W, hsurj, hP, hQ, hcat⟩ := hW n (by omega)
  set R : ℝ := ((p : ℝ) ^ 3) ^ n with hRdef
  have hR1 : (p : ℝ) ^ lv ≤ R := by
    rw [hRdef, ← pow_mul]; exact pow_le_pow_right₀ hp1.le hn1
  have hR : R ≤ (p : ℝ) ^ 3 * (p : ℝ) ^ lv := by
    rw [hRdef, ← pow_mul, ← pow_add, add_comm]
    exact pow_le_pow_right₀ hp1.le hn2
  have hbound : C * R ^ d ≤ A * ((p : ℝ) ^ lv) ^ d := by
    rw [hA, mul_assoc, ← mul_pow]
    gcongr
  have hP0 : (0 : ℝ) < Nat.card W.P := by exact_mod_cast Nat.card_pos
  refine hno W.Q W.pr W.surj (invSet W.q (W.pr c₀) (exp (-c * R))) (hQ.trans hbound) ?_
    fun g hg => ?_
  · refine (card_invSet_le W.q _ (exp_pos _).le).trans ?_
    rw [W.card_eq hsurj]; push_cast
    have hR0 : 0 < R := by positivity
    have hRone : 1 ≤ R := one_le_pow₀ (one_le_pow₀ hp1.le)
    have hAR : A ≤ R := le_trans ((le_max_right _ _).trans (le_max_left _ _)) (hML.trans hR1)
    have hlR := hL₀ R (le_trans ((le_max_left _ _).trans (le_max_left _ _)) (hML.trans hR1))
    rw [rpow_one, norm_of_nonneg (log_nonneg hRone), norm_of_nonneg hR0.le] at hlR
    have hlP : log (Nat.card W.P) ≤ c * R / 2 := by
      have h1 : log (Nat.card W.P) ≤ log (A * R ^ d) := log_le_log hP0 (hP.trans (by
        rw [hA]
        have : (1 : ℝ) ≤ ((p : ℝ) ^ 3) ^ d := one_le_pow₀ (one_le_pow₀ hp1.le)
        gcongr
        exact le_mul_of_one_le_right hC.le this))
      rw [log_mul hA0.ne' (by positivity), log_pow] at h1
      have h2 : ((d : ℝ) + 1) * log R ≤ c * R / 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hlR
        linarith
      have h3 : log A ≤ log R := log_le_log hA0 hAR
      linarith
    have hcR : 2 * T ≤ c * R := hL.trans (mul_le_mul_of_nonneg_left hR1 hc.le)
    have : (Nat.card W.P : ℝ) * exp (-c * R) ≤ exp (-T) := by
      rw [← exp_log hP0, ← exp_add, exp_le_exp]; linarith
    calc (Nat.card W.P : ℝ) ^ 2 * (exp (-c * R) * Nat.card W.q.ker)
        = (Nat.card W.P * exp (-c * R)) * (Nat.card W.P * Nat.card W.q.ker) := by
          ring
      _ ≤ _ := by gcongr
  · obtain ⟨s, hs, hle⟩ := hcat lv hn1 g hg
    have := hs.map W.pr
    rw [map_cm] at this
    exact mem_invSet W.q _ this hle

end LayerLib
