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
public import DegreeSixKernel.CubicSupply.Sup.Crit
public import DegreeSixKernel.KernelCore.Ord.Val
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Choice of the test primes -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

noncomputable section
open Finset Real Filter KernelCore KernelCore.Ord DegreeSixKernel

/-- Every large prime of `d.mov` congruent to `1 mod 4` is allowed and avoids `M`. -/
theorem exists_bound {Z : Setup} (I : Invol Z) (d : Datum) (hram : {v | Z.Ram v}.Finite)
    {M : ℕ} (hM : M ≠ 0) (v₀ : ℕ) : ∃ B : ℕ, ∀ v : Place, B < v.prime → v.prime ∈ d.mov →
      v.prime ≡ 1 [MOD 4] → d.Allowed I v ∧ v₀ < v.prime ∧ ¬ v.prime ∣ M := by
  set E := d.excl.sup id + (hram.toFinset.image Place.prime).sup id
  refine ⟨1000 + v₀ + d.level + I.r.natAbs + M + E, fun v hv hm h4 => ?_⟩
  have hnd : ∀ m : ℕ, m ≠ 0 → m < v.prime → ¬ v.prime ∣ m := fun m h0 h h' =>
    absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h') (not_le.2 h)
  have hr : I.r.natAbs ≠ 0 := Int.natAbs_ne_zero.2 I.neg.ne
  refine ⟨⟨hm, ⟨prime_prime v, by omega, h4⟩, hnd _ d.level_pos (by omega), fun h => ?_,
    fun h => hnd _ hr (by omega) (Int.natCast_dvd.1 h), fun h => ?_⟩, by omega,
    hnd _ hM (by omega)⟩
  · have : v.prime ≤ d.excl.sup id := le_sup (f := id) h
    omega
  · have : v.prime ≤ (hram.toFinset.image Place.prime).sup id :=
      le_sup (f := id) (mem_image_of_mem _ (hram.mem_toFinset.2 h))
    omega

/-- `A log Y` allowed primes above `B` and up to `Y`. -/
theorem exists_places {Mov : Set ℕ} (hA : Abundant Mov) (B : ℕ) (A : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∃ s : Finset Place, A * log Y ≤ s.card ∧
      ∀ v ∈ s, B < v.prime ∧ v.prime ∈ Mov ∧ v.prime ≡ 1 [MOD 4] ∧ (v.prime : ℝ) ≤ Y := by
  classical
  filter_upwards [hA 4 1 (by norm_num) (by norm_num) (A + (B + 1)),
    tendsto_log_atTop.eventually_ge_atTop 1] with Y ⟨S, hS, hS'⟩ hY
  let S' := S.filter fun p => B < p
  have h1 : S.card ≤ S'.card + (B + 1) := by
    have := card_filter_add_card_filter_not (s := S) fun p => B < p
    have h2 : (S.filter fun p => ¬ B < p).card ≤ B + 1 := by
      refine (card_le_card (t := range (B + 1)) fun p hp => ?_).trans (card_range _).le
      have := (mem_filter.1 hp).2; rw [mem_range]; omega
    simp only [S']; omega
  let s := S'.attach.image fun p => placeOf p.1 (hS' p.1 (mem_filter.1 p.2).1).2.1
  have h3 : s.card = S'.card := by
    rw [card_image_of_injective _ fun p q e => Subtype.ext (by
      simpa using congrArg Place.prime e), card_attach]
  refine ⟨s, ?_, fun v hv => ?_⟩
  · rw [h3]
    have : (S.card : ℝ) ≤ S'.card + (B + 1) := by exact_mod_cast h1
    have : (B + 1 : ℝ) ≤ (B + 1) * log Y := le_mul_of_one_le_right (by positivity) hY
    linarith
  · obtain ⟨⟨p, hp⟩, -, rfl⟩ := mem_image.1 hv
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    obtain ⟨a, -, b, c⟩ := hS' p hp1
    rw [prime_placeOf]; exact ⟨hp2, a, b, c⟩

/-- The conditions on the set of test primes at scale `X`. -/
def Fits (R : Req) (N c₀ v₀ j : ℕ) (θ X : ℝ) (s : Finset Place) : Prop :=
  (∀ v ∈ s, TestPrime v.prime ∧ v₀ < v.prime ∧ ¬ v.prime ∣ R.Mf * N * c₀ ∧
    (v.prime : ℝ) ≤ log X) ∧
  ((∏ v ∈ s, v.prime : ℕ) : ℝ) ≤ X ^ (1 / 1000 : ℝ) ∧ θ ^ s.card ≤ 1 / log X ^ j

/-- `C (log T)² ≤ T` eventually. -/
theorem ev_logsq (C : ℝ) : ∀ᶠ T : ℝ in atTop, C * log T ^ 2 ≤ T := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 one_pos).bound
    (show 0 < 1 / (|C| + 1) by positivity), eventually_gt_atTop (1 : ℝ)] with T h hT
  rw [rpow_one, norm_of_nonneg (show 0 ≤ T by linarith), rpow_two,
    norm_of_nonneg (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  nlinarith [le_abs_self C, sq_nonneg (log T)]

theorem exists_sel {Mov : Set ℕ} (hA : Abundant Mov) {ok : Place → Prop} {R : Req}
    {N c₀ v₀ B : ℕ} (j : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hB : ∀ v : Place, B < v.prime → v.prime ∈ Mov → v.prime ≡ 1 [MOD 4] →
      ok v ∧ TestPrime v.prime ∧ v₀ < v.prime ∧ ¬ v.prime ∣ R.Mf * N * c₀)
    (K : ℝ) (n : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ T in atTop, ∃ s : Finset Place, s.Nonempty ∧
      (s.card : ℝ) ≤ K * T ^ (n + 1) ∧ Fits R N c₀ v₀ j θ (exp (K * T ^ (n + 1))) s ∧
      ∀ v ∈ s, ok v ∧ (v.prime : ℝ) ≤ T ^ 2 := by
  have hlθ : 0 < -log θ := neg_pos.2 (log_neg hθ hθ1)
  set A : ℝ := j * (log K + (n + 1)) / -log θ + 1 with hAdef
  have hlK : 0 ≤ log K := log_nonneg hK
  have hA1 : 1 ≤ A := by
    have : 0 ≤ j * (log K + (n + 1)) / -log θ := by positivity
    linarith
  filter_upwards [exists_places hA B (A + 1), ev_logsq (1000 * (A + 1)),
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with T ⟨s₀, hs₀, hs₀'⟩ hsq hlT hT
  set L := K * T ^ (n + 1) with hL
  have hT0 : 0 < T := by linarith
  have hTL : T ≤ L :=
    (le_self_pow₀ hT n.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) hK)
  have hL0 : 0 < L := by linarith
  set m := ⌈A * log T⌉₊ with hm
  have hm1 : A * log T ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ (A + 1) * log T := by
    have := Nat.ceil_lt_add_one (show 0 ≤ A * log T by positivity)
    rw [← hm] at this; linarith
  have hm0 : 0 < m := Nat.ceil_pos.2 (by positivity)
  obtain ⟨s, hss, hcard⟩ := exists_subset_card_eq (s := s₀) (n := m) (by
    exact_mod_cast hm2.trans (by linarith : (A + 1) * log T ≤ s₀.card))
  have hs := fun v hv => hs₀' v (hss hv)
  refine ⟨s, card_pos.1 (hcard ▸ hm0), ?_, ⟨fun v hv => ?_, ?_, ?_⟩, fun v hv => ?_⟩
  · rw [hcard]; nlinarith
  · obtain ⟨a, b, c, d⟩ := hs v hv
    exact ⟨(hB v a b c).2.1, (hB v a b c).2.2.1, (hB v a b c).2.2.2, by
      rw [log_exp]; exact d.trans hTL⟩
  · rw [← exp_mul]
    calc ((∏ v ∈ s, v.prime : ℕ) : ℝ) = ∏ v ∈ s, (v.prime : ℝ) := by push_cast; rfl
      _ ≤ ∏ _v ∈ s, T := prod_le_prod₀ (fun _ _ => by positivity) fun v hv => (hs v hv).2.2.2
      _ = exp (m * log T) := by rw [prod_const, hcard, exp_nat_mul, exp_log hT0]
      _ ≤ _ := by
        rw [exp_le_exp]
        have := mul_le_mul_of_nonneg_right hm2 (show 0 ≤ log T by linarith)
        linarith
  · rw [log_exp, hcard]
    have hlL : log L ≤ (log K + (n + 1)) * log T := by
      rw [hL, log_mul (by positivity) (by positivity), log_pow]; push_cast; nlinarith
    have e : j * (log K + (n + 1)) ≤ A * -log θ := by
      have : j * (log K + (n + 1)) / -log θ ≤ A := by linarith
      rwa [div_le_iff₀ hlθ] at this
    rw [← exp_log hθ, ← exp_nat_mul, ← exp_log hL0, ← exp_nat_mul, one_div, ← exp_neg,
      exp_le_exp]
    have f1 := mul_le_mul_of_nonneg_left hlL (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    have f2 := mul_le_mul_of_nonneg_right e (show 0 ≤ log T by linarith)
    have f3 := mul_le_mul_of_nonneg_right hm1 hlθ.le
    linarith
  · obtain ⟨a, b, c, d⟩ := hs v hv
    exact ⟨(hB v a b c).1, d.trans (le_self_pow₀ hT two_ne_zero)⟩

end

end CubicSupply.Sup
end
