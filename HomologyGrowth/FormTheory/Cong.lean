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

public import HomologyGrowth.ReductionTheory.NormOne

@[expose] public section

/-!
# Congruences for powers of `S`-units
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open NumberField IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem finite_quot (N : ℕ) (hN : N ≠ 0) : Finite (𝓞 K ⧸ Ideal.span {(N : 𝓞 K)}) :=
  Ring.HasFiniteQuotients.finiteQuotient (by simpa using hN)

/-- Pigeonhole modulo `N`. -/
theorem pigeon_mod (N : ℕ) (hN : N ≠ 0) (f : ℕ → 𝓞 K) :
    ∃ i j : ℕ, i < j ∧ ∃ u : 𝓞 K, f j - f i = N * u := by
  have := finite_quot (K := K) N hN
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n ↦ Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K)}) (f n))
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, -u, by rw [mul_neg, ← hu, neg_sub]⟩
  · exact ⟨j, i, h, u, hu⟩

/-- `x ∈ O_K[1/p]`. -/
def Loc (p : 𝓞 K) (x : K) : Prop := ∃ (j : ℕ) (y : 𝓞 K), algebraMap (𝓞 K) K y = algebraMap (𝓞 K) K p ^ j * x

theorem Loc.mul {p : 𝓞 K} {x y : K} (hx : Loc p x) (hy : Loc p y) : Loc p (x * y) := by
  obtain ⟨i, a, ha⟩ := hx
  obtain ⟨j, b, hb⟩ := hy
  refine ⟨i + j, a * b, ?_⟩
  rw [map_mul, ha, hb]; ring

theorem Loc.coe (p a : 𝓞 K) : Loc p (algebraMap (𝓞 K) K a) := ⟨0, a, by simp⟩

theorem Loc.pow {p : 𝓞 K} {x : K} (hx : Loc p x) (n : ℕ) : Loc p (x ^ n) := by
  obtain ⟨i, a, ha⟩ := hx
  refine ⟨i * n, a ^ n, ?_⟩
  rw [map_pow, ha]; ring

theorem Loc.sub {p : 𝓞 K} {x y : K} (hx : Loc p x) (hy : Loc p y) : Loc p (x - y) := by
  obtain ⟨i, a, ha⟩ := hx
  obtain ⟨j, b, hb⟩ := hy
  refine ⟨i + j, p ^ j * a - p ^ i * b, ?_⟩
  simp only [map_sub, map_mul, map_pow, ha, hb]; ring

/-- Some power of an element `z` with `z, z⁻¹ ∈ O_K[1/p]` is congruent to `1` modulo `N`. -/
theorem exists_pow_cong {p α β : 𝓞 K} {z : K} (hp : p ≠ 0)
    (hα : algebraMap (𝓞 K) K α = algebraMap (𝓞 K) K p * z)
    (hβ : algebraMap (𝓞 K) K β * z = algebraMap (𝓞 K) K p) (N : ℕ) (hN : N ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ w : K, Loc p w ∧ z ^ k - 1 = N * w := by
  set ι := algebraMap (𝓞 K) K with hι
  have hp' : ι p ≠ 0 := by simpa [hι] using hp
  have hz : z ≠ 0 := by rintro rfl; rw [mul_zero] at hβ; exact hp' hβ.symm
  obtain ⟨m, m', hm, u, hu⟩ := pigeon_mod N hN fun n ↦ p ^ n
  obtain ⟨l, rfl⟩ : ∃ l, m' = m + (l + 1) := ⟨m' - m - 1, by omega⟩
  have hu' : ι p ^ m * ι p ^ (l + 1) - ι p ^ m = N * ι u := by
    have := congrArg ι hu
    simpa only [map_sub, map_mul, map_pow, map_natCast, pow_add] using this
  have hloc : ∀ n, Loc p (z ^ n) := fun n ↦ Loc.pow ⟨1, α, by rw [pow_one]; exact hα⟩ n
  have hinv : Loc p (ι p ^ m)⁻¹ := ⟨m, 1, by rw [map_one, mul_inv_cancel₀ (pow_ne_zero _ hp')]⟩
  have hc : (ι p ^ (l + 1) - 1) = N * (ι u * (ι p ^ m)⁻¹) := by
    have := pow_ne_zero m hp'
    field_simp
    linear_combination hu'
  -- `z ^ ((l+1) * i) ≡ α ^ ((l+1) * i)`
  have key : ∀ i : ℕ, ∃ w : K, Loc p w ∧
      z ^ ((l + 1) * i) - ι α ^ ((l + 1) * i) = N * w := by
    intro i
    induction i with
    | zero => exact ⟨0, ⟨0, 0, by simp⟩, by simp⟩
    | succ i ih =>
      obtain ⟨w, hw, e⟩ := ih
      have h1 := (Loc.coe p (α ^ (l + 1))).mul hw
      rw [map_pow] at h1
      have h2 := ((Loc.coe p u).mul hinv).mul (hloc ((l + 1) * i + (l + 1)))
      refine ⟨_, h1.sub h2, ?_⟩
      rw [Nat.mul_succ, pow_add, pow_add, pow_add]
      have h3 : ι α ^ (l + 1) = ι p ^ (l + 1) * z ^ (l + 1) := by rw [hα, mul_pow]
      linear_combination ι α ^ (l + 1) * e - z ^ ((l + 1) * i) * h3 -
        z ^ ((l + 1) * i) * z ^ (l + 1) * hc
  obtain ⟨i, j, hij, v, hv⟩ := pigeon_mod N hN fun n ↦ α ^ ((l + 1) * n)
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨w1, hw1, e1⟩ := key i
  obtain ⟨w2, hw2, e2⟩ := key (i + (d + 1))
  have hv' : ι α ^ ((l + 1) * (i + (d + 1))) - ι α ^ ((l + 1) * i) = N * ι v := by
    have := congrArg ι hv
    simpa only [map_sub, map_mul, map_pow, map_natCast] using this
  have hzi : Loc p (z ^ ((l + 1) * i))⁻¹ := by
    refine ⟨(l + 1) * i, β ^ ((l + 1) * i), ?_⟩
    change ι _ = ι p ^ _ * _
    rw [← hβ, map_pow, mul_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hz)]
  have h4 := (Loc.coe p (-v))
  rw [map_neg] at h4
  refine ⟨(l + 1) * (d + 1), by positivity, _, hzi.mul ((hw2.sub hw1).sub h4), ?_⟩
  rw [mul_add, pow_add] at e2
  have := pow_ne_zero ((l + 1) * i) hz
  rw [mul_left_comm, eq_inv_mul_iff_mul_eq₀ this]
  linear_combination e2 - e1 + hv'

end

end FormTheory
