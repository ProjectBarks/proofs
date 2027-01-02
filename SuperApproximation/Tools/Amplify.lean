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

public import SuperApproximation.Definitions

/-!
# Amplifying rare events across many coordinates

If an event on a finite set `X` has probability at least `1/m`, a random subsum of `m`
independent samples lies outside a given subgroup with probability at least `1/4`.
Iterating such choices fills a bounded potential in most coordinates.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- The subsum selected by `b`. -/
def bsum {V : Type*} [AddCommGroup V] {m : ℕ} (v : Fin m → V) (b : Fin m → Bool) : V :=
  ∑ i, if b i then v i else 0

section Sample
variable {X V : Type*} [Fintype X] [AddCommGroup V]

/-- Flipping one bit. -/
def flipBit {m : ℕ} (i : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  Function.Involutive.toPerm (fun b => Function.update b i (!b i)) fun b => by
    simp

@[simp] theorem flipBit_self {m : ℕ} (i : Fin m) (b : Fin m → Bool) : flipBit i b i = !b i :=
  Function.update_self ..

@[simp] theorem flipBit_ne {m : ℕ} {i k : Fin m} (h : k ≠ i) (b : Fin m → Bool) :
    flipBit i b k = b k := Function.update_of_ne h ..

@[simp] theorem flipBit_flipBit {m : ℕ} (i : Fin m) (b : Fin m → Bool) :
    flipBit i (flipBit i b) = b := by
  ext k; by_cases hk : k = i <;> simp [hk]

theorem bsum_flip {m : ℕ} (v : Fin m → V) (b : Fin m → Bool) (i : Fin m) (W : AddSubgroup V)
    (hi : v i ∉ W) (h : bsum v b ∈ W) : bsum v (flipBit i b) ∉ W := by
  intro h'
  apply hi
  have key : ∀ b : Fin m → Bool, b i = false → bsum v (flipBit i b) = bsum v b + v i := by
    intro b hb
    have e : ∀ k, (if flipBit i b k then v k else 0) =
        (if b k then v k else 0) + if k = i then v i else 0 := fun k => by
      by_cases hk : k = i
      · subst hk; simp [hb]
      · simp [hk]
    rw [bsum, bsum, sum_congr rfl fun k _ => e k, sum_add_distrib]
    simp
  cases hb : b i
  · rw [key b hb] at h'
    exact (W.add_mem_cancel_left h).1 h'
  · have := key (flipBit i b) (by simp [hb])
    rw [flipBit_flipBit] at this
    rw [this] at h
    exact (W.add_mem_cancel_left h').1 h

theorem two_mul_pow_le {m N B : ℕ} (hm : 0 < m) (h : N ≤ m * B) (hB : B ≤ N) :
    2 * (N - B) ^ m ≤ N ^ m := by
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_of_le' hB
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simp [hm.ne']
  have hC' : (0 : ℝ) < C := Nat.cast_pos.2 hC
  have h1 : (1 : ℝ) ≤ m * (B / C) := by
    rw [mul_div_assoc', le_div_iff₀ hC', one_mul]
    exact_mod_cast (show C ≤ m * B by omega)
  have h2 := one_add_mul_le_pow (a := (B : ℝ) / C) (by
    have : (0 : ℝ) ≤ B / C := by positivity
    linarith) m
  have h3 : (1 + (B : ℝ) / C) ^ m = ((C : ℝ) + B) ^ m / (C : ℝ) ^ m := by
    rw [← div_pow]; congr 1; field_simp
  rw [h3, le_div_iff₀ (by positivity)] at h2
  have : 2 * (C : ℝ) ^ m ≤ ((C : ℝ) + B) ^ m :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h2
  exact_mod_cast this

open Classical in
/-- A random subsum of `m` samples lies outside `W` with probability at least `1/4`. -/
theorem quarter_le_bsum (f : X → V) (W : AddSubgroup V) {m : ℕ} (hm : 0 < m)
    (h : Fintype.card X ≤ m * #{x | f x ∉ W}) :
    (1 / 4 : ℝ) * Fintype.card ((Fin m → X) × (Fin m → Bool)) ≤
      #{ω : (Fin m → X) × (Fin m → Bool) | bsum (fun i => f (ω.1 i)) ω.2 ∉ W} := by
  set B := #{x | f x ∉ W}
  have hC : #{x | f x ∈ W} = Fintype.card X - B := by
    have := card_filter_add_card_filter_not (s := (univ : Finset X)) fun x => f x ∈ W
    rw [card_univ] at this
    exact Nat.eq_sub_of_add_eq this
  have hpow := two_mul_pow_le hm h (card_le_univ _)
  rw [← hC] at hpow
  -- the good samples
  let Gd : Finset (Fin m → X) := {c | ∃ i, f (c i) ∉ W}
  have hbad : #Gd + #{x | f x ∈ W} ^ m = Fintype.card X ^ m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → X)))
      fun c => ∃ i, f (c i) ∉ W
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
    rw [← this]
    congr 1
    have e : ({c | ¬ ∃ i, f (c i) ∉ W} : Finset (Fin m → X)) =
        Fintype.piFinset fun _ => ({x | f x ∈ W} : Finset X) := by
      ext c; simp
    rw [e, Fintype.card_piFinset_const]
  have hGd : Fintype.card X ^ m ≤ 2 * #Gd := by omega
  -- for each good sample half of the bits work
  have hhalf : ∀ c ∈ Gd, 2 ^ m ≤ 2 * #{b : Fin m → Bool | bsum (fun i => f (c i)) b ∉ W} := by
    intro c hc
    obtain ⟨i, hi⟩ := (mem_filter.1 hc).2
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
      fun b => bsum (fun i => f (c i)) b ∉ W
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h1
    have h2 : #{b : Fin m → Bool | ¬ bsum (fun i => f (c i)) b ∉ W} ≤
        #{b : Fin m → Bool | bsum (fun i => f (c i)) b ∉ W} :=
      card_le_card_of_injOn (flipBit i) (fun b hb => mem_filter.2 ⟨mem_univ _,
        bsum_flip _ b i W hi (not_not.1 (mem_filter.1 hb).2)⟩) (flipBit i).injective.injOn
    omega
  have htot : #{ω : (Fin m → X) × (Fin m → Bool) | bsum (fun i => f (ω.1 i)) ω.2 ∉ W} =
      ∑ c : Fin m → X, #{b : Fin m → Bool | bsum (fun i => f (c i)) b ∉ W} := by
    simp only [card_filter, Fintype.sum_prod_type]
  have hsum : #Gd * 2 ^ m ≤
      2 * #{ω : (Fin m → X) × (Fin m → Bool) | bsum (fun i => f (ω.1 i)) ω.2 ∉ W} := by
    rw [htot, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ Gd))
    simpa using sum_le_sum hhalf
  have : Fintype.card ((Fin m → X) × (Fin m → Bool)) ≤
      4 * #{ω : (Fin m → X) × (Fin m → Bool) | bsum (fun i => f (ω.1 i)) ω.2 ∉ W} := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_right (2 ^ m) hGd]
  have := (Nat.cast_le (α := ℝ)).2 this
  push_cast at this ⊢
  linarith

end Sample

/-- Iterating gains: if in each round some choice gains `c` times the weight of the
unfinished coordinates, and the total gain is bounded, then after `T` rounds little weight
is unfinished. -/
theorem iterate_gain {ι : Type*} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {S : ℕ → Type*} (s₀ : S 0)
    (U : ∀ t, S t → Finset ι) (hU : ∀ t s, U t s ⊆ I) (Φ : ∀ t, S t → ℝ) {c M θ : ℝ}
    (hc : 0 ≤ c) (h0 : 0 ≤ Φ 0 s₀) (hM : ∀ t s, Φ t s ≤ M)
    (hstep : ∀ t s, ∃ s', U (t + 1) s' ⊆ U t s ∧
      Φ t s + c * ∑ i ∈ U t s, w i ≤ Φ (t + 1) s')
    (T : ℕ) (hT : M < T * (c * θ)) : ∃ s : S T, ∑ i ∈ U T s, w i ≤ θ := by
  have key : ∀ t, ∃ s : S t, (∑ i ∈ U t s, w i ≤ θ) ∨ t * (c * θ) ≤ Φ t s := by
    intro t
    induction t with
    | zero => exact ⟨s₀, Or.inr (by simpa using h0)⟩
    | succ t ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hsub, hΦ⟩ := hstep t s
      refine ⟨s', ?_⟩
      have hmono : ∑ i ∈ U (t + 1) s', w i ≤ ∑ i ∈ U t s, w i :=
        sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hw i (hU t s hi)
      by_cases hθ : ∑ i ∈ U t s, w i ≤ θ
      · exact Or.inl (hmono.trans hθ)
      · right
        have := hs.resolve_left hθ
        have := mul_le_mul_of_nonneg_left (not_le.1 hθ).le hc
        push_cast; linarith
  obtain ⟨s, hs | hs⟩ := key T
  · exact ⟨s, hs⟩
  · exact absurd (hs.trans (hM T s)) (not_le.2 hT)

end

end Expansion
