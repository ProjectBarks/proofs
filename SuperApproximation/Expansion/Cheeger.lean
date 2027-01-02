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

public import SuperApproximation.Expansion.Walk

/-!
# The discrete Cheeger inequality on Cayley graphs

`cut w A` is the total weight of the edges `(x, s * x)` with `x ∈ A` and `s * x ∉ A`.
`Expands w h` says that `cut w A ≥ h * |A|` whenever `A` has at most half the vertices.
`Gap w c` says that `⟨avg w f, f⟩ ≤ ((∑ s, w s) - c) ‖f‖²` for every `f` of mean zero.

`Expands.gap` and `Gap.expands` are the two directions of Cheeger's inequality.
`Gap.contracts` turns a gap into a contraction in norm when the operator is positive.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G : Type*} [Fintype G] [Group G]

/-- Total weight of the edges leaving `A`. -/
def cut [DecidableEq G] (w : G → ℝ) (A : Finset G) : ℝ :=
  ∑ s, w s * ∑ x, if x ∈ A ∧ s * x ∉ A then 1 else 0

/-- The weighted Cheeger constant is at least `h`. -/
def Expands [DecidableEq G] (w : G → ℝ) (h : ℝ) : Prop :=
  ∀ A : Finset G, 2 * #A ≤ Fintype.card G → h * #A ≤ cut w A

/-- The spectral gap of `avg w` on functions of mean zero is at least `c`. -/
def Gap (w : G → ℝ) (c : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ x, f x = 0 → ip (avg w f) f ≤ ((∑ s, w s) - c) * nsq f

/-- `avg w` contracts the squared norm of mean zero functions by the factor `ρ ^ 2`. -/
def Contracts (w : G → ℝ) (ρ : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ x, f x = 0 → nsq (avg w f) ≤ ρ ^ 2 * nsq f

theorem cut_eq_card [DecidableEq G] (w : G → ℝ) (A : Finset G) :
    cut w A = ∑ s, w s * #{x ∈ A | s * x ∉ A} := by
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [← sum_filter, sum_const, nsmul_one]
  congr 2
  ext x; simp

theorem gap_iff (w : G → ℝ) (c : ℝ) :
    Gap w c ↔ ∀ f : G → ℝ, ∑ x, f x = 0 → 2 * c * nsq f ≤ energy w f := by
  refine forall₂_congr fun f _ => ?_
  rw [energy_eq]
  constructor <;> intro h <;> linarith

theorem Gap.mono {w : G → ℝ} {c c' : ℝ} (h : Gap w c) (hc : c' ≤ c) : Gap w c' :=
  fun f hf => (h f hf).trans (mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg f))

/-- A gap passes to any measure dominating a multiple of the given one. -/
theorem Gap.of_le {u v : G → ℝ} {c a : ℝ} (h : Gap u c) (ha : 0 ≤ a)
    (hle : ∀ s, a * u s ≤ v s) : Gap v (a * c) := by
  rw [gap_iff] at h ⊢
  intro f hf
  calc 2 * (a * c) * nsq f = a * (2 * c * nsq f) := by ring
    _ ≤ a * energy u f := mul_le_mul_of_nonneg_left (h f hf) ha
    _ = energy (fun s => a * u s) f := (energy_smul _ _ _).symm
    _ ≤ energy v f := energy_mono hle f

theorem Expands.mono [DecidableEq G] {w : G → ℝ} {h h' : ℝ} (H : Expands w h) (hh : h' ≤ h) :
    Expands w h' := fun A hA =>
  (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans (H A hA)

theorem Expands.of_le [DecidableEq G] {u v : G → ℝ} {h a : ℝ} (H : Expands u h) (ha : 0 ≤ a)
    (hle : ∀ s, a * u s ≤ v s) : Expands v (a * h) := by
  intro A hA
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (H A hA) ha).trans ?_
  unfold cut
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle s) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-! ### From expansion to a gap -/

section Hard

variable [DecidableEq G]

/-- The coarea inequality, proved by peeling off the lowest layer. -/
theorem Expands.coarea {w : G → ℝ} {h : ℝ} (H : Expands w h) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hsupp : 2 * #{x | 0 < g x} ≤ Fintype.card G) :
    h * ∑ x, g x ≤ ∑ s, w s * ∑ x, max (g x - g (s * x)) 0 := by
  induction hn : #{x | 0 < g x} using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  subst hn
  by_cases hA : ({x | 0 < g x} : Finset G).Nonempty
  swap
  · have : ∀ x, g x = 0 := fun x => le_antisymm (not_lt.1 fun hx => hA ⟨x, by simpa using hx⟩)
      (hg x)
    simp [this]
  set A : Finset G := {x | 0 < g x} with hAdef
  obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image A g hA
  have hmem : ∀ x, x ∈ A ↔ 0 < g x := fun x => by simp [hAdef]
  have hm : 0 < g x₀ := (hmem x₀).1 hx₀
  have hz : ∀ x, x ∉ A → g x = 0 := fun x hx => le_antisymm (not_lt.1 (mt (hmem x).2 hx)) (hg x)
  set g' : G → ℝ := fun x => max (g x - g x₀) 0 with hg'
  have hsub : ({x | 0 < g' x} : Finset G) ⊂ A := by
    rw [ssubset_iff_of_subset]
    · exact ⟨x₀, hx₀, by simp [hg']⟩
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, hg', lt_max_iff, lt_irrefl, or_false,
        sub_pos] at hx
      exact (hmem x).2 (hm.trans hx)
  have hlt := card_lt_card hsub
  have ih' := ih _ hlt g' (fun x => le_max_right _ _) (by omega) rfl
  have hsum : ∑ x, g x = g x₀ * #A + ∑ x, g' x := by
    have : (g x₀ * #A : ℝ) = ∑ x, if x ∈ A then g x₀ else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; simp
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp [hx, hg', hmin x hx]
    · simp [hx, hg', hz x hx, hm.le]
  have hedge : ∀ x y, max (g x - g y) 0 =
      g x₀ * (if x ∈ A ∧ y ∉ A then 1 else 0) + max (g' x - g' y) 0 := by
    intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [hx, hy, hg', max_eq_left (sub_nonneg.2 (hmin x hx)),
        max_eq_left (sub_nonneg.2 (hmin y hy))]
      simp
    · simp only [hx, hy, hg', hz y hy, max_eq_left (sub_nonneg.2 (hmin x hx)),
        max_eq_right (show 0 - g x₀ ≤ 0 by linarith)]
      simp [hg x, hmin x hx]
    · simp only [hx, hy, hg', hz x hx, max_eq_left (sub_nonneg.2 (hmin y hy)),
        max_eq_right (show 0 - g x₀ ≤ 0 by linarith)]
      simp [hg y, hmin y hy]
    · simp [hx, hy, hg', hz x hx, hz y hy]
  calc h * ∑ x, g x = g x₀ * (h * #A) + h * ∑ x, g' x := by rw [hsum]; ring
    _ ≤ g x₀ * cut w A + ∑ s, w s * ∑ x, max (g' x - g' (s * x)) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (H A hsupp) hm.le) ih'
    _ = _ := by
      rw [cut, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [hedge _ (s * _), sum_add_distrib, ← mul_sum]
      ring

/-- The `ℓ²` form of the coarea inequality. -/
theorem Expands.energy_ge {w : G → ℝ} {h : ℝ} (H : Expands w h) (hw : ∀ s, 0 ≤ w s)
    (hh : 0 ≤ h) (g : G → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hsupp : 2 * #{x | 0 < g x} ≤ Fintype.card G) :
    h ^ 2 * nsq g ≤ 4 * (∑ s, w s) * energy w g := by
  have hsupp' : 2 * #{x | 0 < g x ^ 2} ≤ Fintype.card G := by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card fun x hx => ?_)) hsupp
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact (hg x).lt_of_ne fun e => by simp [← e] at hx
  have h1 : h * nsq g ≤ ∑ s, w s * ∑ x, max (g x ^ 2 - g (s * x) ^ 2) 0 :=
    H.coarea (fun x => g x ^ 2) (fun _ => sq_nonneg _) hsupp'
  set D : G → ℝ := fun s => ∑ x, (g x - g (s * x)) ^ 2 with hD
  set E : G → ℝ := fun s => ∑ x, (g x + g (s * x)) ^ 2 with hE
  have hD0 : ∀ s, 0 ≤ D s := fun s => sum_nonneg fun _ _ => sq_nonneg _
  have hE0 : ∀ s, 0 ≤ E s := fun s => sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∀ s, ∑ x, max (g x ^ 2 - g (s * x) ^ 2) 0 ≤ √(D s) * √(E s) := fun s => by
    rw [← Real.sqrt_mul (hD0 s)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sum_mul_sq_le_sq_mul_sq univ (fun x => |g x - g (s * x)|) (fun x => g x + g (s * x))
    simp only [sq_abs] at this
    refine le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => le_max_right _ _)
      (sum_le_sum fun x _ => ?_) 2) this
    refine max_le ?_ (mul_nonneg (abs_nonneg _) (add_nonneg (hg _) (hg _)))
    calc g x ^ 2 - g (s * x) ^ 2 = (g x - g (s * x)) * (g x + g (s * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (hg _) (hg _))
  have h3 : h * nsq g ≤ ∑ s, (√(w s) * √(D s)) * (√(w s) * √(E s)) := by
    refine h1.trans (sum_le_sum fun s _ => ?_)
    calc _ ≤ w s * (√(D s) * √(E s)) := mul_le_mul_of_nonneg_left (h2 s) (hw s)
      _ = _ := by rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw s)]
  have h4 := (pow_le_pow_left₀ (mul_nonneg hh (nsq_nonneg g)) h3 2).trans
    (sum_mul_sq_le_sq_mul_sq _ _ _)
  simp only [mul_pow, Real.sq_sqrt (hw _), Real.sq_sqrt (hD0 _), Real.sq_sqrt (hE0 _)] at h4
  have h5 : ∑ s, w s * D s = energy w g := by
    refine sum_congr rfl fun s _ => ?_
    congr 1
    rw [hD, ← sum_mul_left' s fun x => (g x - g (s⁻¹ * x)) ^ 2]
    exact sum_congr rfl fun x _ => by simp only [inv_mul_cancel_left]; ring
  have h6 : ∑ s, w s * E s ≤ 4 * (∑ s, w s) * nsq g := by
    rw [mul_assoc, sum_mul, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have : E s ≤ 4 * nsq g := by
      calc E s ≤ ∑ x, (2 * g x ^ 2 + 2 * g (s * x) ^ 2) :=
            sum_le_sum fun x _ => by nlinarith [sq_nonneg (g x - g (s * x))]
        _ = 4 * nsq g := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_mul_left' s fun x => g x ^ 2]
          unfold nsq; ring
    calc _ ≤ w s * (4 * nsq g) := mul_le_mul_of_nonneg_left this (hw s)
      _ = _ := by ring
  rw [h5] at h4
  have h7 := h4.trans (mul_le_mul_of_nonneg_left h6 (energy_nonneg hw g))
  rcases (nsq_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun s _ => hw s))
      (energy_nonneg hw g)
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

omit [Group G] [DecidableEq G] in
/-- A median of a function on a nonempty finite type. -/
theorem exists_median [Nonempty G] (f : G → ℝ) :
    ∃ c : ℝ, 2 * #{x | c < f x} ≤ Fintype.card G ∧ 2 * #{x | f x < c} ≤ Fintype.card G := by
  classical
  set T : Finset G := {y | 2 * #{x | f y < f x} ≤ Fintype.card G} with hT
  have hTne : T.Nonempty := by
    obtain ⟨y, -, hy⟩ := exists_max_image univ f univ_nonempty
    refine ⟨y, ?_⟩
    have : ({x | f y < f x} : Finset G) = ∅ :=
      filter_eq_empty_iff.2 fun x hx => not_lt.2 (hy x hx)
    simp [hT, this]
  obtain ⟨y, hy, hmin⟩ := exists_min_image T f hTne
  refine ⟨f y, by simpa [hT] using hy, ?_⟩
  by_cases hB : ({x | f x < f y} : Finset G).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hB]; simp
  obtain ⟨z, hz, hmax⟩ := exists_max_image _ f hB
  have hzy : f z < f y := by simpa using hz
  have hzT : Fintype.card G < 2 * #{x | f z < f x} := by
    by_contra hc
    exact absurd (hmin z (by simpa [hT] using not_lt.1 hc)) (not_le.2 hzy)
  have : #{x | f z < f x} + #{x | f x < f y} ≤ Fintype.card G := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro x h1 h2
      exact absurd (hmax x h2) (not_le.2 (by simpa using h1))
  omega

/-- Cheeger's inequality: expansion `h` gives a gap `h² / (8 W)`, `W` the total weight. -/
theorem Expands.gap {w : G → ℝ} {h : ℝ} (H : Expands w h) (hw : ∀ s, 0 ≤ w s) (hh : 0 ≤ h)
    (hW : 0 < ∑ s, w s) : Gap w (h ^ 2 / (8 * ∑ s, w s)) := by
  rw [gap_iff]
  intro f hf
  obtain ⟨c, hc1, hc2⟩ := exists_median f
  set p : G → ℝ := fun x => max (f x - c) 0 with hp
  set q : G → ℝ := fun x => max (c - f x) 0 with hq
  have h1 := H.energy_ge hw hh p (fun _ => le_max_right _ _) (by simpa [hp] using hc1)
  have h2 := H.energy_ge hw hh q (fun _ => le_max_right _ _) (by simpa [hq] using hc2)
  have h3 : nsq f ≤ nsq p + nsq q := by
    have e : nsq p + nsq q = nsq f + Fintype.card G * c ^ 2 := by
      have : ∀ x, p x ^ 2 + q x ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := fun x => by
        simp only [hp, hq]
        rcases le_total c (f x) with hx | hx
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      simp only [nsq, ← sum_add_distrib, this]
      simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, hf]
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  have h4 : energy w p + energy w q ≤ energy w f := by
    unfold energy
    rw [← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hw s)
    simp only [hp, hq]
    generalize f x = a
    generalize f (s⁻¹ * x) = b
    rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
    · rw [max_eq_left (sub_nonneg.2 ha), max_eq_left (sub_nonneg.2 hb),
        max_eq_right (sub_nonpos.2 ha), max_eq_right (sub_nonpos.2 hb)]
      nlinarith
    · rw [max_eq_left (sub_nonneg.2 ha), max_eq_right (sub_nonpos.2 hb),
        max_eq_right (sub_nonpos.2 ha), max_eq_left (sub_nonneg.2 hb)]
      nlinarith
    · rw [max_eq_right (sub_nonpos.2 ha), max_eq_left (sub_nonneg.2 hb),
        max_eq_left (sub_nonneg.2 ha), max_eq_right (sub_nonpos.2 hb)]
      nlinarith
    · rw [max_eq_right (sub_nonpos.2 ha), max_eq_right (sub_nonpos.2 hb),
        max_eq_left (sub_nonneg.2 ha), max_eq_left (sub_nonneg.2 hb)]
      nlinarith
  have h5 : h ^ 2 * nsq f ≤ 4 * (∑ s, w s) * energy w f := by
    calc _ ≤ h ^ 2 * (nsq p + nsq q) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ ≤ 4 * (∑ s, w s) * (energy w p + energy w q) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [show 2 * (h ^ 2 / (8 * ∑ s, w s)) * nsq f = h ^ 2 * nsq f / (4 * ∑ s, w s) by
    field_simp; ring, div_le_iff₀ (by positivity)]
  linarith

/-! ### From a gap to expansion -/

/-- The easy direction of Cheeger's inequality. -/
theorem Gap.expands {w : G → ℝ} {c : ℝ} (H : Gap w c) (hc : 0 ≤ c) : Expands w (c / 2) := by
  intro A hA
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set a : ℝ := #A / Fintype.card G with ha
  have haN : (Fintype.card G : ℝ) * a = #A := by rw [ha]; field_simp
  have ha2 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ hN]
    have : (2 * #A : ℝ) ≤ Fintype.card G := by exact_mod_cast hA
    linarith
  set χ : G → ℝ := fun x => if x ∈ A then 1 else 0 with hχ
  have hχs : ∑ x, χ x = #A := by simp [hχ]
  have hmean : ∑ x, (χ x - a) = 0 := by rw [sum_sub_distrib, hχs]; simp [haN]
  have H' := (gap_iff w c).1 H _ hmean
  rw [energy_sub_const] at H'
  have hnsq : nsq (fun x => χ x - a) = #A * (1 - a) := by
    have : ∀ x, (χ x - a) ^ 2 = (1 - 2 * a) * χ x + a ^ 2 := fun x => by
      simp only [hχ]; split_ifs <;> ring
    simp only [nsq, this, sum_add_distrib, ← mul_sum, hχs, sum_const, card_univ, nsmul_eq_mul]
    linear_combination a * haN
  have hen : energy w χ = 2 * cut w A := by
    unfold energy cut
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have e1 : ∑ x, (χ x - χ (s⁻¹ * x)) ^ 2 =
        ∑ x, (if x ∈ A ∧ s * x ∉ A then (1 : ℝ) else 0) +
          ∑ x, (if x ∉ A ∧ s * x ∈ A then (1 : ℝ) else 0) := by
      rw [← sum_mul_left' s, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [inv_mul_cancel_left, hχ]
      by_cases h1 : x ∈ A <;> by_cases h2 : s * x ∈ A <;> simp [h1, h2]
    have e2 : ∑ x, (if x ∉ A ∧ s * x ∈ A then (1 : ℝ) else 0) =
        ∑ x, (if x ∈ A ∧ s * x ∉ A then (1 : ℝ) else 0) := by
      have e3 : ∑ x, (χ (s * x) - χ x) = 0 := by
        rw [sum_sub_distrib, sum_mul_left', sub_self]
      rw [← sub_eq_zero, ← sum_sub_distrib]
      refine Eq.trans ?_ e3
      refine sum_congr rfl fun x _ => ?_
      simp only [hχ]
      by_cases h1 : x ∈ A <;> by_cases h2 : s * x ∈ A <;> simp [h1, h2]
    rw [e1, e2]; ring
  rw [hnsq, hen] at H'
  have : 0 ≤ c * #A * (1 / 2 - a) := mul_nonneg (by positivity) (by linarith)
  linarith

end Hard

/-! ### Contraction in norm -/

/-- For a symmetric operator that is positive semidefinite on mean zero functions, a bound
`ρ` on the quadratic form gives a contraction by `ρ` in norm. -/
theorem contracts_of_nonneg {w : G → ℝ} {ρ : ℝ} (hw : IsSymm w) (hρ : 0 ≤ ρ)
    (hpos : ∀ f : G → ℝ, ∑ x, f x = 0 → 0 ≤ ip (avg w f) f)
    (hle : ∀ f : G → ℝ, ∑ x, f x = 0 → ip (avg w f) f ≤ ρ * nsq f) : Contracts w ρ := by
  intro f hf
  set g := avg w f with hg
  have hg0 : ∑ x, g x = 0 := by rw [hg, sum_avg, hf, mul_zero]
  rcases hρ.eq_or_lt with rfl | hρ
  · -- `⟨T (t f - g), t f - g⟩ ≥ 0` for all `t` forces `g = 0`.
    have key : ∀ t : ℝ, 2 * t * nsq g ≤ ip (avg w g) g := fun t => by
      have := hpos (fun x => t * f x - g x) (by
        rw [sum_sub_distrib, ← mul_sum, hf, hg0]; ring)
      rw [avg_sub, avg_smul, ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left,
        ip_smul_left, ip_smul_right, ip_smul_right, ip_avg_symm hw g f, ← hg, ip_self] at this
      have h1 := hle f hf
      rw [← hg] at h1
      nlinarith [mul_nonneg (mul_self_nonneg t) (neg_nonneg.2 (by linarith : ip g f ≤ 0))]
    rcases (nsq_nonneg g).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := key ((ip (avg w g) g + 1) / (2 * nsq g))
      rw [show ∀ t : ℝ, 2 * (t / (2 * nsq g)) * nsq g = t from fun t => by field_simp] at this
      linarith
  · have := hpos (fun x => ρ * f x - g x) (by
      rw [sum_sub_distrib, ← mul_sum, hf, hg0]; ring)
    rw [avg_sub, avg_smul, ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left,
      ip_smul_left, ip_smul_right, ip_smul_right, ip_avg_symm hw g f, ← hg, ip_self] at this
    have h1 := mul_le_mul_of_nonneg_left (hle f hf) (sq_nonneg ρ)
    have h2 := hle g hg0
    rw [← hg] at h1
    refine le_of_mul_le_mul_left ?_ hρ
    linarith

theorem ip_avg_sq_nonneg {w : G → ℝ} (hw : IsSymm w) (f : G → ℝ) :
    ip (avg (avg w w) f) f = nsq (avg w f) := by
  rw [avg_assoc, ip_avg_symm hw, ip_self]

/-- The square of a symmetric probability measure with gap `c` contracts by `1 - c`. -/
theorem Gap.contracts_sq {w : G → ℝ} {c : ℝ} (hw : IsProb w) (hs : IsSymm w)
    (H : Gap (avg w w) c) (hc : c ≤ 1) : Contracts (avg w w) (1 - c) :=
  contracts_of_nonneg hs.sq (by linarith)
    (fun f _ => by rw [ip_avg_sq_nonneg hs]; exact nsq_nonneg _)
    (fun f hf => by simpa [(hw.mul hw).sum_eq] using H f hf)

theorem Contracts.gap {w : G → ℝ} {ρ : ℝ} (hw : IsProb w) (hρ : 0 ≤ ρ) (H : Contracts w ρ) :
    Gap w (1 - ρ) := by
  intro f hf
  rw [hw.sum_eq, sub_sub_cancel]
  have h1 := (ip_sq_le (avg w f) f).trans (mul_le_mul_of_nonneg_right (H f hf) (nsq_nonneg f))
  refine le_of_sq_le_sq ?_ (mul_nonneg hρ (nsq_nonneg f))
  linarith

theorem Contracts.pow [DecidableEq G] {w : G → ℝ} {ρ : ℝ} (H : Contracts w ρ) (n : ℕ) :
    Contracts (cpow w (n + 1)) (ρ ^ (n + 1)) := by
  intro f hf
  induction n with
  | zero => simpa [cpow_one] using H f hf
  | succ n ih =>
    rw [Expansion.cpow_succ, avg_assoc]
    calc _ ≤ ρ ^ 2 * nsq (avg (cpow w (n + 1)) f) := H _ (by rw [sum_avg, hf, mul_zero])
      _ ≤ ρ ^ 2 * ((ρ ^ (n + 1)) ^ 2 * nsq f) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring

/-- Pointwise mixing of a contracting walk. -/
theorem Contracts.cpow_le [DecidableEq G] {w : G → ℝ} {ρ : ℝ} (hw : IsProb w) (hρ : 0 ≤ ρ)
    (H : Contracts w ρ) (n : ℕ) (x : G) : cpow w (n + 1) x ≤ 1 / Fintype.card G + ρ ^ (n + 1) := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set u : ℝ := 1 / Fintype.card G with hu
  have huN : (Fintype.card G : ℝ) * u = 1 := by rw [hu]; field_simp
  have hd := (isProb_dirac : IsProb (dirac : G → ℝ))
  have h0 : ∑ x : G, (dirac x - u) = 0 := by rw [sum_sub_distrib, hd.sum_eq]; simp [huN]
  have h1 := H.pow n _ h0
  have hp := isProb_cpow hw (n + 1)
  rw [avg_sub, avg_dirac, funext (avg_const _ u), hp.sum_eq, one_mul] at h1
  have h2 : nsq (fun x : G => dirac x - u) ≤ 1 := by
    have : ∀ x : G, (dirac x - u) ^ 2 = (1 - 2 * u) * dirac x + u ^ 2 := fun x => by
      unfold dirac; split_ifs <;> ring
    simp only [nsq, this, sum_add_distrib, ← mul_sum, hd.sum_eq, sum_const, card_univ,
      nsmul_eq_mul]
    have : 0 < u := by positivity
    nlinarith
  have h3 : (cpow w (n + 1) x - u) ^ 2 ≤ (ρ ^ (n + 1)) ^ 2 := by
    refine (sq_le_nsq (fun x => cpow w (n + 1) x - u) x).trans (h1.trans ?_)
    exact mul_le_of_le_one_right (sq_nonneg _) h2
  have := le_of_sq_le_sq h3 (by positivity)
  linarith

end

end Expansion
