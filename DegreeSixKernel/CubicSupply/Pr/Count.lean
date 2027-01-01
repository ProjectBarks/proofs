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
public import DegreeSixKernel.CubicSupply.Pr.Upper
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Primes in an arithmetic progression inside an interval

`lower`: for a fixed progression and `δ > 0`, every large interval `(lo, hi]` with
`(1 + δ) lo ≤ hi ≤ 2 lo` contains at least `(hi - lo) / (2 φ(q) log hi)` primes.
`upper`: uniformly in the modulus, a set of primes in one class modulo `q` inside `(lo, hi]`
has at most `64 (hi - lo + q) / (φ(q) log (hi - lo))` elements, once `hi - lo` is large and
`q ≤ √(hi - lo)`. -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Pr

open Finset Real Filter

/-- Primes in `(lo, hi]` congruent to `a` modulo `q`. -/
def primesAP (q a lo hi : ℕ) : Finset ℕ := {n ∈ Ioc lo hi | n.Prime ∧ n ≡ a [MOD q]}

theorem mem_primesAP {q a lo hi n : ℕ} :
    n ∈ primesAP q a lo hi ↔ (lo < n ∧ n ≤ hi) ∧ n.Prime ∧ n ≡ a [MOD q] := by
  simp [primesAP]

theorem card_add {q a lo hi : ℕ} (h : lo ≤ hi) :
    #(primesAP q a 0 lo) + #(primesAP q a lo hi) = #(primesAP q a 0 hi) := by
  unfold primesAP
  rw [← card_union_of_disjoint, ← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) h]
  exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)

/-- Two-sided bounds from the prime number theorem. -/
theorem pnt {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      (1 - ε) * x ≤ #(primesAP q a 0 x) * log x * q.totient ∧
        #(primesAP q a 0 x) * log x * q.totient ≤ (1 + ε) * x := by
  have : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have h := ((Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    tendsto_natCast_atTop_atTop).const_mul (q.totient : ℝ)
  rw [mul_inv_cancel₀ hφ.ne'] at h
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 h ε hε).and
    (eventually_gt_atTop 0))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx₀ x hx
  have hx' : (0 : ℝ) < x := by exact_mod_cast h2
  simp only [Function.comp, Nat.floor_natCast, Real.dist_eq, abs_lt] at h1
  have e : (q.totient : ℝ) * ((#{p ∈ Ioc 0 x | p.Prime ∧ p ≡ a [MOD q]} : ℝ) * log x / x) =
      #(primesAP q a 0 x) * log x * q.totient / x := by unfold primesAP; ring
  rw [e] at h1
  constructor
  · rw [← le_div_iff₀ hx']; linarith
  · rw [← div_le_iff₀ hx']; linarith

/-- **Lower bound** for primes of a fixed progression in an interval of relative length `δ`. -/
theorem lower {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ : ℕ, ∀ lo hi : ℕ, x₀ ≤ lo → (1 + δ) * lo ≤ hi → hi ≤ 2 * lo →
      ((hi : ℝ) - lo) / (2 * q.totient * log hi) ≤ #(primesAP q a lo hi) := by
  set ε : ℝ := min (δ / 16) (1 / 8) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ δ / 16 := min_le_left _ _
  have hε2 : ε ≤ 1 / 8 := min_le_right _ _
  obtain ⟨x₀, hx₀⟩ := pnt hq ha hε
  have hlog : ∀ᶠ x : ℕ in atTop, 2 / ε ≤ log x :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 hlog
  refine ⟨max (max x₀ x₁) 1, fun lo hi hx hd h2 => ?_⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hlo : (1 : ℝ) ≤ lo := by exact_mod_cast (le_max_right _ _).trans hx
  have hx0 : x₀ ≤ lo := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx1 : x₁ ≤ lo := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hl1 : 2 ≤ ε * log lo := by
    have := hx₁ lo hx1
    rw [div_le_iff₀ hε] at this; linarith
  have hl0 : 0 < log lo := by
    by_contra h; push Not at h; nlinarith
  have hgap : δ * lo ≤ (hi : ℝ) - lo := by linarith
  have hgap0 : 0 < (hi : ℝ) - lo := lt_of_lt_of_le (by positivity) hgap
  have hle : lo ≤ hi := by exact_mod_cast (by linarith : (lo : ℝ) ≤ hi)
  have h2' : (hi : ℝ) ≤ 2 * lo := by exact_mod_cast h2
  have hlh : log lo ≤ log hi := log_le_log (by linarith) (by linarith)
  have hlh2 : log hi ≤ (1 + ε) * log lo := by
    have := log_le_log (by linarith) h2'
    rw [log_mul two_ne_zero (by linarith)] at this
    have := log_two_lt_d9
    nlinarith
  obtain ⟨-, hA⟩ := hx₀ lo hx0
  obtain ⟨hB, -⟩ := hx₀ hi (hx0.trans hle)
  have hsum : (#(primesAP q a 0 lo) : ℝ) + #(primesAP q a lo hi) = #(primesAP q a 0 hi) := by
    exact_mod_cast card_add hle
  rw [← hsum] at hB
  set P : ℝ := #(primesAP q a 0 lo) * (q.totient : ℝ) with hP
  set D : ℝ := #(primesAP q a lo hi) * (q.totient : ℝ) * log hi with hD
  have hP0 : 0 ≤ P := by positivity
  have hA' : P * log hi ≤ (1 + ε) * ((1 + ε) * lo) := by
    calc P * log hi ≤ P * ((1 + ε) * log lo) := by gcongr
      _ = (1 + ε) * (#(primesAP q a 0 lo) * log lo * q.totient) := by rw [hP]; ring
      _ ≤ _ := by gcongr
  have hB' : (1 - ε) * hi ≤ P * log hi + D := by
    refine hB.trans (le_of_eq ?_); rw [hP, hD]; ring
  have hε3 : 16 * ε * lo ≤ (hi : ℝ) - lo := by nlinarith
  have hε4 : ε * ε * lo ≤ ε * lo := by
    have : 0 ≤ ε * lo := by positivity
    nlinarith
  rw [div_le_iff₀ (by have : 0 < log hi := hl0.trans_le hlh; positivity)]
  have : ((hi : ℝ) - lo) ≤ 2 * D := by nlinarith
  rw [hD] at this; linarith

/-- **Upper bound** with a free sieve level `z`. -/
theorem upper_z {q z : ℕ} (hq : 0 < q) (hz : 1 ≤ z) (a lo hi : ℕ) (hle : lo ≤ hi)
    (T : Finset ℕ) (hT : ∀ n ∈ T, lo < n ∧ n ≤ hi ∧ n.Prime ∧ n ≡ a [MOD q]) :
    (#T : ℝ) ≤ 2 * ((hi : ℝ) - lo + q) / (q.totient * log (z + 1)) + (z : ℝ) ^ 6 + (z + 1) := by
  set b := lo + (a + q - lo % q) % q with hb
  have hb1 : lo ≤ b := Nat.le_add_right _ _
  have hb2 : b ≡ a [MOD q] := by
    have hm := Nat.mod_lt lo hq
    have e : lo + (a + q - lo % q) = a + q * (lo / q + 1) := by
      have := Nat.mod_add_div lo q
      rw [mul_add, mul_one]; omega
    rw [hb, Nat.ModEq, Nat.add_mod_mod, e, Nat.add_mul_mod_self_left]
  set N := (hi - lo) / q + 1 with hN
  have hsub : T ⊆ range (z + 1) ∪
      ({i ∈ range N | (b + q * i).Prime ∧ z < b + q * i}).image fun i => b + q * i := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := hT n hn
    rw [mem_union, mem_range, mem_image]
    by_cases hzn : n ≤ z
    · exact Or.inl (by omega)
    have hbn : b ≤ n := by
      by_contra hc
      have := (Nat.modEq_iff_dvd' (by omega)).1 (h4.trans hb2.symm)
      have := Nat.le_of_dvd (by omega) this
      have := Nat.mod_lt (a + q - lo % q) hq
      omega
    obtain ⟨i, hi'⟩ := (Nat.modEq_iff_dvd' hbn).1 (hb2.trans h4.symm)
    have e : b + q * i = n := by omega
    refine Or.inr ⟨i, mem_filter.2 ⟨mem_range.2 ?_, by rw [e]; exact ⟨h3, by omega⟩⟩, e⟩
    rw [hN, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq, mul_comm]
    omega
  have hc : #T ≤ z + 1 + #{i ∈ range N | (b + q * i).Prime ∧ z < b + q * i} :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by
      rw [card_range]; exact Nat.add_le_add_left card_image_le _))
  have hc' : (#T : ℝ) ≤ z + 1 + #{i ∈ range N | (b + q * i).Prime ∧ z < b + q * i} := by
    exact_mod_cast hc
  have hU := card_primes_gt_le hq hz b N
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hl : 0 < log ((z : ℝ) + 1) := log_pos (by
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz
    linarith)
  have hNq : (N : ℝ) * q ≤ (hi : ℝ) - lo + q := by
    rw [← Nat.cast_sub hle]
    have : N * q ≤ hi - lo + q := by
      rw [hN, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact_mod_cast this
  have : 2 * (N : ℝ) * (q / q.totient) / log (z + 1) ≤
      2 * ((hi : ℝ) - lo + q) / (q.totient * log (z + 1)) := by
    rw [show 2 * (N : ℝ) * (q / q.totient) / log (z + 1) =
      2 * (N * q) / (q.totient * log (z + 1)) by field_simp]
    gcongr
  linarith

theorem exists_root (L : ℕ) (hL : 1 ≤ L) : ∃ z : ℕ, 1 ≤ z ∧ z ^ 16 ≤ L ∧ L < (z + 1) ^ 16 := by
  classical
  have hex : ∃ k : ℕ, L < (k + 1) ^ 16 := ⟨L, (Nat.lt_succ_self L).trans_le
    (Nat.le_self_pow (by norm_num) _)⟩
  obtain ⟨z, hz⟩ : ∃ z, Nat.find hex = z + 1 := by
    rcases h : Nat.find hex with _ | z
    · have := Nat.find_spec hex; rw [h] at this; simp at this; omega
    · exact ⟨z, rfl⟩
  have h1 := Nat.find_spec hex
  have h2 := Nat.find_min hex (m := z) (by omega)
  rw [hz] at h1
  exact ⟨z + 1, by omega, by omega, h1⟩

theorem upper_num {z L q φ t : ℝ} (hz : 4096 ≤ z) (h1 : z ^ 16 ≤ L) (h2 : L < (z + 1) ^ 16)
    (hφ : 0 < φ) (hφq : φ ≤ q) (hqL : q ^ 2 ≤ L)
    (ht : t ≤ 2 * (L + q) / (φ * log (z + 1)) + z ^ 6 + (z + 1)) :
    t ≤ 64 * (L + q) / (φ * log L) := by
  have hz0 : 0 < z := by linarith
  have hq : 0 < q := hφ.trans_le hφq
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) h1
  have hlz : 0 < log (z + 1) := log_pos (by linarith)
  have hlL : 0 < log L := log_pos (lt_of_lt_of_le (one_lt_pow₀ (by linarith) (by norm_num)) h1)
  have hlog : log L ≤ 16 * log (z + 1) := by
    have := log_le_log hL0 h2.le
    rwa [log_pow] at this
  have hlog2 : log L ≤ 16 * (z + 1) := by
    have := log_le_sub_one_of_pos (show 0 < z + 1 by linarith)
    linarith
  have hq8 : q ≤ (z + 1) ^ 8 := by
    refine (pow_le_pow_iff_left₀ hq.le (by positivity) two_ne_zero).1 ?_
    calc _ ≤ L := hqL
      _ ≤ (z + 1) ^ 16 := h2.le
      _ = _ := by ring
  have hmain : 2 * (L + q) / (φ * log (z + 1)) ≤ 32 * (L + q) / (φ * log L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 2 * (L + q) * (φ * log L) ≤ 2 * (L + q) * (φ * (16 * log (z + 1))) := by gcongr
      _ = _ := by ring
  have herr : z ^ 6 + (z + 1) ≤ 32 * (L + q) / (φ * log L) := by
    rw [le_div_iff₀ (by positivity)]
    have h6 : z + 1 ≤ z ^ 6 := by
      calc z + 1 ≤ z ^ 2 := by nlinarith
        _ ≤ z ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hw : z + 1 ≤ 2 * z := by linarith
    calc (z ^ 6 + (z + 1)) * (φ * log L) ≤ (2 * z ^ 6) * ((2 * z) ^ 8 * (16 * (2 * z))) := by
          gcongr
          · linarith
          · exact hφq.trans (hq8.trans (by gcongr))
          · linarith
      _ = 4 * 4096 * z ^ 15 := by ring
      _ ≤ 32 * z * z ^ 15 := by gcongr; linarith
      _ = 32 * z ^ 16 := by ring
      _ ≤ _ := by linarith
  calc t ≤ _ := ht
    _ ≤ 32 * (L + q) / (φ * log L) + 32 * (L + q) / (φ * log L) := by linarith
    _ = _ := by ring

/-- **Brun–Titchmarsh type upper bound**, uniform in the modulus `q ≤ √(hi - lo)`. -/
theorem upper : ∃ L₀ : ℕ, ∀ q a lo hi : ℕ, 0 < q → L₀ ≤ hi - lo → q ^ 2 ≤ hi - lo →
    ∀ T : Finset ℕ, (∀ n ∈ T, lo < n ∧ n ≤ hi ∧ n.Prime ∧ n ≡ a [MOD q]) →
      (#T : ℝ) ≤ 64 * ((hi : ℝ) - lo + q) / (q.totient * log ((hi : ℝ) - lo)) := by
  refine ⟨4096 ^ 16, fun q a lo hi hq hL hqL T hT => ?_⟩
  have hL1 : 1 ≤ hi - lo := le_trans (Nat.one_le_pow _ _ (by norm_num)) hL
  obtain ⟨z, hz, hz1, hz2⟩ := exists_root (hi - lo) hL1
  have hzz : 4096 ≤ z := by
    by_contra h
    exact absurd (hL.trans_lt hz2) (not_lt.2 (Nat.pow_le_pow_left (by omega) _))
  have hle : lo ≤ hi := (Nat.sub_pos_iff_lt.1 hL1).le
  rw [← Nat.cast_sub hle]
  exact upper_num (z := z) (by exact_mod_cast hzz) (by exact_mod_cast hz1)
    (by exact_mod_cast hz2) (by exact_mod_cast Nat.totient_pos.2 hq)
    (by exact_mod_cast Nat.totient_le q) (by exact_mod_cast hqL)
    (by rw [Nat.cast_sub hle]; exact upper_z hq hz a lo hi hle T hT)

end CubicSupply.Pr
end
