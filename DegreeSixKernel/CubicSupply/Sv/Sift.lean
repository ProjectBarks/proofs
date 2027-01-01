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
public import DegreeSixKernel.CubicSupply.Sv.Range
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The sifted family (Lemma 9 and the first two ranges of Proposition 10)

For an absolute `K` and every class `F` whose modulus is divisible by all primes below `K`,
and for large `H`, there are `≫ H⁵ / log² H` members of `F` in the box that are deficient at
no prime `p < k³⁰` outside the modulus, where `k¹⁶ ≤ H / 100 ≤ 2 k¹⁶`. An arbitrary further
set of at most `k⁷⁹` members may be removed. -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sv

open Finset Real Filter CubicSupply.Box CubicSupply.Pr

theorem pow_succ_le (n : ℕ) : ∀ k, k ≤ n + 1 → (n + 1) ^ k * (n + 1 - k) ≤ n ^ k * (n + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pow_succ_le n k (by omega)
    obtain ⟨r, hr⟩ : ∃ r, n + 1 - k = r + 1 := ⟨n - k, by omega⟩
    rw [hr] at ih
    rw [show n + 1 - (k + 1) = r by omega]
    have hn : n = r + k := by omega
    calc (n + 1) ^ (k + 1) * r = (n + 1) ^ k * ((n + 1) * r) := by ring
      _ ≤ (n + 1) ^ k * ((r + 1) * n) := Nat.mul_le_mul_left _ (by subst hn; nlinarith)
      _ = (n + 1) ^ k * (r + 1) * n := by ring
      _ ≤ n ^ k * (n + 1) * n := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- An integral scale. -/
theorem exists_scale {n₀ : ℕ} {X : ℝ} (hX : ((n₀ + 32 : ℕ) : ℝ) ^ 16 ≤ X) :
    ∃ n : ℕ, n₀ + 32 ≤ n ∧ (n : ℝ) ^ 16 ≤ X ∧ X ≤ 2 * (n : ℝ) ^ 16 := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set n := Nat.nthRoot 16 ⌊X⌋₊
  have h1 : n ^ 16 ≤ ⌊X⌋₊ := Nat.pow_nthRoot_le (Or.inl (by norm_num))
  have h2 : ⌊X⌋₊ + 1 ≤ (n + 1) ^ 16 := Nat.lt_pow_nthRoot_add_one (by norm_num) _
  have h3 : n₀ + 32 ≤ n := by
    by_contra hlt
    have : (n + 1) ^ 16 ≤ (n₀ + 32) ^ 16 := Nat.pow_le_pow_left (by omega) _
    have : ((n₀ + 32 : ℕ) : ℝ) ^ 16 < ((n + 1 : ℕ) : ℝ) ^ 16 :=
      hX.trans_lt ((Nat.lt_floor_add_one X).trans_le (by exact_mod_cast h2))
    exact absurd this (not_lt.2 (by exact_mod_cast ‹(n + 1) ^ 16 ≤ _›))
  refine ⟨n, h3, le_trans (by exact_mod_cast h1) (Nat.floor_le hX0), ?_⟩
  have h4 : (n + 1) ^ 16 ≤ 2 * n ^ 16 := by
    have := pow_succ_le n 16 (by omega)
    refine Nat.le_of_mul_le_mul_right (c := n + 1 - 16) (this.trans ?_) (by omega)
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast h2.trans h4)

/-- `t = (A, B, C)` is a member of the class in the box at scale `H`. -/
def Cls.Good (F : Cls) (H : ℝ) (t : ℤ × ℤ × ℤ) : Prop :=
  ∃ s, F.Mem s ∧ F.coef s = t ∧ InBox H t.1 t.2.1 t.2.2

/-- Lower bound for one side. -/
theorem side_lower {c d q a x₀ : ℕ} {l : ℝ} (hd : 0 < d) (hq : 0 < q) (hc : 400 * d ≤ c)
    (hc' : 2 * d * x₀ ≤ c)
    (hlow : ∀ lo hi : ℕ, x₀ ≤ lo → (1 + 1 / 200 : ℝ) * lo ≤ hi → hi ≤ 2 * lo →
      ((hi : ℝ) - lo) / (2 * q.totient * log hi) ≤ #(primesAP q a lo hi))
    (hl : log ((c / d + c / d / 100 : ℕ) : ℝ) ≤ l) :
    (c : ℝ) / (800 * d * q.totient * l) ≤ #(primesAP q a (c / d) (c / d + c / d / 100)) := by
  obtain ⟨s1, -, s3, -, s5⟩ := iv_size hd hc
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hx : x₀ ≤ c / d := by
    have : (x₀ : ℝ) ≤ (c / d : ℕ) := s1.trans' (by
      rw [le_div_iff₀ (by positivity)]
      have : (2 * d * x₀ : ℝ) ≤ c := by exact_mod_cast hc'
      linarith)
    exact_mod_cast this
  have h := hlow _ _ hx s5 (Nat.add_le_add_left (Nat.div_le_self _ _) _ |>.trans (two_mul _).ge)
  rw [Nat.cast_add, add_sub_cancel_left] at h
  rw [Nat.cast_add] at hl
  have h400 : (400 : ℝ) ≤ (c / d : ℕ) := by exact_mod_cast (Nat.le_div_iff_mul_le hd).2 hc
  have hpos : 0 < log (((c / d : ℕ) : ℝ) + (c / d / 100 : ℕ)) :=
    log_pos (by have := Nat.cast_nonneg (α := ℝ) (c / d / 100); linarith)
  have hl0 := hpos.trans_le hl
  refine le_trans ?_ h
  calc (c : ℝ) / (800 * d * q.totient * l) = c / (400 * d) / (2 * q.totient * l) := by
        field_simp; ring
    _ ≤ _ := by gcongr

theorem log_side {c d : ℕ} {H : ℝ} (hH : 2 ≤ H) (hc : (c : ℝ) ≤ H ^ 2) (h1 : 1 ≤ c / d) :
    log ((c / d + c / d / 100 : ℕ) : ℝ) ≤ 3 * log H := by
  have h2 : c / d ≤ c := Nat.div_le_self _ _
  have h3 : ((c / d + c / d / 100 : ℕ) : ℝ) ≤ 2 * c := by
    exact_mod_cast (by omega : c / d + c / d / 100 ≤ 2 * c)
  rw [show 3 * log H = log (H ^ 3) by rw [log_pow]; norm_num]
  refine log_le_log (by exact_mod_cast (by omega : 0 < c / d + c / d / 100)) ?_
  nlinarith

/-- The constant in the lower bound. -/
noncomputable def Cls.cst (F : Cls) : ℝ :=
  1 / (2 * F.M) * (10000 / (2400 * F.Dw * F.qw.totient)) * (9900 / (2400 * F.Dh * F.qh.totient))

theorem Cls.cst_pos (F : Cls) : 0 < F.cst := by
  have : 0 < F.M := F.pos
  have := F.Dw_pos
  have := F.Dh_pos
  have := Nat.totient_pos.2 F.qw_pos
  have := Nat.totient_pos.2 F.qh_pos
  unfold Cls.cst; positivity

/-- **Lemma 9** on the grid. -/
theorem grid_lower (F : Cls) : ∃ u₀ : ℕ, ∀ (u : ℕ) (H : ℝ), u₀ ≤ u → 100 * (u : ℝ) ≤ H →
    F.cst * (u : ℝ) ^ 5 / log H ^ 2 ≤ #((grid F u).set F) ∧
    (((grid F u).hi' : ℝ) - (grid F u).lo') / (2 * F.qh.totient * log (grid F u).hi') ≤
      #((grid F u).Ms F) := by
  obtain ⟨x₁, h₁⟩ := lower F.qw_pos F.copn (δ := 1 / 200) (by norm_num)
  obtain ⟨x₂, h₂⟩ := lower F.qh_pos F.copm (δ := 1 / 200) (by norm_num)
  have hM : 0 < F.M := F.pos
  have hw := F.Dw_pos
  have hh := F.Dh_pos
  have hDw : F.Dw ≤ F.M := Nat.le_mul_of_pos_right _ F.qw_pos
  have hDh : F.Dh ≤ F.M := (Nat.le_mul_of_pos_right _ F.qh_pos).trans F.eq.le
  refine ⟨2 * F.M * (x₁ + x₂ + 1) + 400, fun u H hu hH => ?_⟩
  have hu2 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero _
  have hMu : 2 * F.M ≤ u := by nlinarith
  have hbig : ∀ d x, d ≤ F.M → x ≤ x₁ + x₂ → 2 * d * x ≤ u := fun d x hd hx =>
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) (show x ≤ x₁ + x₂ + 1 by omega)) (by omega)
  have hu' : (400 : ℝ) ≤ u := by exact_mod_cast (by omega : 400 ≤ u)
  have hH2 : 10000 * (u : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
  have hlH : 0 < log H := log_pos (by linarith)
  have c1 : 400 * F.Dw ≤ 10000 * u ^ 2 := by omega
  have c2 : 400 * F.Dh ≤ 9900 * u ^ 2 := by omega
  have d1 : 1 ≤ 10000 * u ^ 2 / F.Dw := (Nat.le_div_iff_mul_le hw).2 (by omega)
  have d2 : 1 ≤ 9900 * u ^ 2 / F.Dh := (Nat.le_div_iff_mul_le hh).2 (by omega)
  have l1 := side_lower hw F.qw_pos c1 ((hbig _ _ hDw le_self_add).trans (by omega)) h₁
    (log_side (H := H) (by linarith) (by push_cast; exact hH2) d1)
  have l2 := side_lower hh F.qh_pos c2 ((hbig _ _ hDh le_add_self).trans (by omega)) h₂
    (log_side (H := H) (by linarith) (by push_cast; nlinarith) d2)
  have hI : (u : ℝ) / (2 * F.M) ≤ (u / F.M : ℕ) := by
    have hM' : (0 : ℝ) < F.M := by exact_mod_cast hM
    rw [div_le_iff₀ (by positivity)]
    have : u ≤ u / F.M * (2 * F.M) := by
      have a := Nat.lt_div_mul_add (a := u) hM
      have b : 2 ≤ u / F.M := (Nat.le_div_iff_mul_le hM).2 hMu
      have c : F.M ≤ u / F.M * F.M := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    exact_mod_cast this
  constructor
  · rw [Grid.card_set]
    push_cast at l1 l2 ⊢
    have := F.cst_pos
    have := Nat.totient_pos.2 F.qw_pos
    have := Nat.totient_pos.2 F.qh_pos
    calc F.cst * (u : ℝ) ^ 5 / log H ^ 2 = u / (2 * F.M) *
          (10000 * u ^ 2 / (800 * F.Dw * F.qw.totient * (3 * log H))) *
          (9900 * u ^ 2 / (800 * F.Dh * F.qh.totient * (3 * log H))) := by
          unfold Cls.cst; field_simp; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hI l1 (by positivity) (by positivity)) l2
          (by positivity) (by positivity)
  · obtain ⟨s1, -, -, -, s5⟩ := iv_size hh c2
    refine h₂ _ _ ?_ s5 (Nat.add_le_add_left (Nat.div_le_self _ _) _ |>.trans (two_mul _).ge)
    have := (hbig _ _ hDh (le_add_self (a := x₂) (b := x₁)))
    exact (Nat.le_div_iff_mul_le hh).2 (by nlinarith)

/-- Numerical bound for the middle range. -/
theorem mid_num {k I L L' : ℝ} (hk : 2 ≤ k) (hI0 : 0 ≤ I) (hI : I ≤ 2 * k ^ 16)
    (hL0 : 0 ≤ L) (hL : L ≤ 400 * k ^ 32) (hL0' : 0 ≤ L') (hL' : L' ≤ 400 * k ^ 32) :
    I * (L * L' * (1 / (k ^ 4 - 1)) + k ^ 30 * (L + L' / k ^ 4 + k ^ 30)) ≤ 10 ^ 7 * k ^ 78 := by
  have hk0 : 0 < k := by linarith
  have h4 : 16 ≤ k ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have e1 : 1 / (k ^ 4 - 1) ≤ 2 / k ^ 4 := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have e0 : 0 ≤ 1 / (k ^ 4 - 1) := div_nonneg zero_le_one (by linarith)
  have p1 : k ^ 76 ≤ k ^ 78 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p2 : k ^ 74 ≤ k ^ 78 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ 2 * k ^ 16 * (400 * k ^ 32 * (400 * k ^ 32) * (2 / k ^ 4) +
        k ^ 30 * (400 * k ^ 32 + 400 * k ^ 32 / k ^ 4 + k ^ 30)) := by gcongr
    _ = 640002 * k ^ 76 + 800 * k ^ 78 + 800 * k ^ 74 := by field_simp; ring
    _ ≤ _ := by have : 0 ≤ k ^ 78 := by positivity
                linarith

/-- The final comparison. -/
theorem final_num {c k l g s m v t : ℝ} (hc : 0 < c) (hk : 1 ≤ k) (hl : 0 < l)
    (hbig : 4 * 10 ^ 7 * l ^ 2 ≤ c * k) (hg : c * k ^ 80 / l ^ 2 ≤ g)
    (hs : s ≤ 2048 * g * (1 / (16385 - 1))) (hm : m ≤ 10 ^ 7 * k ^ 78) (ht : t ≤ k ^ 79)
    (hv : g ≤ v + s + m + t) : c * k ^ 80 / l ^ 2 / 2 ≤ v := by
  have hl2 : 0 < l ^ 2 := by positivity
  have e : 4 * 10 ^ 7 * k ^ 79 ≤ c * k ^ 80 / l ^ 2 := by
    rw [le_div_iff₀ hl2]
    calc 4 * 10 ^ 7 * k ^ 79 * l ^ 2 = 4 * 10 ^ 7 * l ^ 2 * k ^ 79 := by ring
      _ ≤ c * k * k ^ 79 := by gcongr
      _ = _ := by ring
  have e2 : k ^ 78 ≤ k ^ 79 := pow_le_pow_right₀ hk (by norm_num)
  have e3 : 0 ≤ k ^ 79 := by positivity
  generalize c * k ^ 80 / l ^ 2 = w at *
  linarith

end CubicSupply.Sv
end
