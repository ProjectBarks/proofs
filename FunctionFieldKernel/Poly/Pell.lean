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

public import FunctionFieldKernel.Poly.Count

/-!
# The Pell equation over `F[T]`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Polynomial Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- One Newton step for square roots at infinity. -/
lemma sqrt_step (h2 : (2 : F) ≠ 0) {D r : F[X]} {m k : ℕ} (hr : r.Monic) (hrd : r.natDegree = m + k)
    (hre : (r * r - D * X ^ (2 * k)).degree < ((m + k : ℕ) : WithBot ℕ)) :
    ∃ r : F[X], r.Monic ∧ r.natDegree = m + (k + 1) ∧
      (r * r - D * X ^ (2 * (k + 1))).degree < ((m + (k + 1) : ℕ) : WithBot ℕ) := by
  set r' := r * X with hr'
  set e := (r * r - D * X ^ (2 * k)) * X ^ 2 with he
  have hr'm : r'.Monic := hr.mul monic_X
  have hr'd : r'.natDegree = m + (k + 1) := by rw [hr', natDegree_mul_X hr.ne_zero, hrd]; rfl
  set c : F := e.coeff (m + (k + 1)) / 2 with hc
  have hC : (C c).degree < r'.degree := by
    rw [degree_eq_natDegree hr'm.ne_zero, hr'd]
    exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
  refine ⟨r' - C c, hr'm.sub_of_left hC, by
    rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hC), hr'd], ?_⟩
  have key : (r' - C c) * (r' - C c) - D * X ^ (2 * (k + 1)) = e - C (2 * c) * r' + C (c * c) := by
    rw [he, hr', C_mul, C_mul, C_ofNat]; ring
  rw [key, degree_lt_iff_coeff_zero]
  intro i hi
  have hci : (C (c * c)).coeff i = 0 := by rw [coeff_C, ite_eq_right (by omega)]
  have hei : ∀ i, m + k + 2 ≤ i → e.coeff i = 0 := fun i hi => by
    rw [he, show i = i - 2 + 2 by omega, coeff_mul_X_pow]
    exact (degree_lt_iff_coeff_zero _ _).1 hre _ (by omega)
  rw [coeff_add, coeff_sub, hci, add_zero, coeff_C_mul]
  rcases hi.eq_or_lt with rfl | hi
  · rw [← hr'd, ← leadingCoeff, hr'm.leadingCoeff, hr'd, hc]; field_simp; ring
  · rw [hei i (by omega), coeff_eq_zero_of_natDegree_lt (p := r') (by omega), mul_zero, sub_self]

/-- The square root of `D` to precision `m`: a monic `r` of degree `m` with `deg (r² - D) < m`. -/
lemma sqrt_base (h2 : (2 : F) ≠ 0) {D : F[X]} {m : ℕ} (hD : D.Monic) (hm : D.natDegree = 2 * m)
    (j : ℕ) (hj : j ≤ m) : ∃ r : F[X], r.Monic ∧ r.natDegree = m ∧
      (r * r - D).degree < ((2 * m - j : ℕ) : WithBot ℕ) := by
  induction j with
  | zero =>
    refine ⟨X ^ m, monic_X_pow m, by simp, ?_⟩
    have e : (X ^ m * X ^ m : F[X]) = X ^ (2 * m) := by rw [← pow_add, two_mul]
    rw [e, Nat.sub_zero, degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_sub, coeff_X_pow]
    rcases hi.eq_or_lt with rfl | hi
    · rw [ite_eq_left rfl, ← hm, ← leadingCoeff, hD.leadingCoeff, sub_self]
    · rw [ite_eq_right hi.ne', coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
  | succ j ih =>
    obtain ⟨r, hr, hrd, hre⟩ := ih (by omega)
    set t := m - (j + 1) with ht
    set e := r * r - D with he
    set c : F := e.coeff (m + t) / 2 with hc
    have hC : (C c * X ^ t).degree < r.degree := by
      rw [degree_eq_natDegree hr.ne_zero, hrd]
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : t < m))
    refine ⟨r - C c * X ^ t, hr.sub_of_left hC, by
      rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hC), hrd], ?_⟩
    have key : (r - C c * X ^ t) * (r - C c * X ^ t) - D =
        e - C (2 * c) * (r * X ^ t) + C (c * c) * X ^ (2 * t) := by
      rw [he, C_mul, C_mul, C_ofNat]; ring
    rw [key, degree_lt_iff_coeff_zero]
    intro i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + t := ⟨i - t, by omega⟩
    have hci : (C (c * c) * X ^ (2 * t)).coeff (i + t) = 0 := by
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    rw [coeff_add, coeff_sub, hci, add_zero, coeff_C_mul, coeff_mul_X_pow]
    rcases (show m ≤ i by omega).eq_or_lt with h | hi
    · subst h
      rw [← hrd, ← leadingCoeff, hr.leadingCoeff, hrd, hc]; field_simp; ring
    · rw [(degree_lt_iff_coeff_zero _ _).1 hre _ (by omega),
        coeff_eq_zero_of_natDegree_lt (p := r) (by omega), mul_zero, sub_self]

/-- Approximate square roots at infinity of a monic polynomial of degree `2m`. -/
lemma approx_sqrt (h2 : (2 : F) ≠ 0) {D : F[X]} {m : ℕ} (hD : D.Monic) (hm : D.natDegree = 2 * m)
    (k : ℕ) : ∃ r : F[X], r.Monic ∧ r.natDegree = m + k ∧
      (r * r - D * X ^ (2 * k)).degree < ((m + k : ℕ) : WithBot ℕ) := by
  induction k with
  | zero =>
    obtain ⟨r, h1, h3, h4⟩ := sqrt_base h2 hD hm m le_rfl
    exact ⟨r, h1, h3, by simpa [show 2 * m - m = m by omega] using h4⟩
  | succ k ih =>
    obtain ⟨r, h1, h3, h4⟩ := ih
    exact sqrt_step h2 h1 h3 h4

/-- A polynomial that is a square in `F(T)` is a square in `F[T]`. -/
lemma isSquare_of_ratFunc {D : F[X]} (h : IsSquare (algebraMap F[X] (RatFunc F) D)) :
    IsSquare D := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := F[X])
    (K := RatFunc F) (x := y) two_pos (by rw [pow_two, ← hy]; exact isIntegral_algebraMap)
  refine ⟨z, IsFractionRing.injective F[X] (RatFunc F) ?_⟩
  rw [map_mul, hz, hy]

lemma isSquare_of_mul_sq {D a b : F[X]} (hb : b ≠ 0) (h : D * (b * b) = a * a) : IsSquare D := by
  have hb' : algebraMap F[X] (RatFunc F) b ≠ 0 := RatFunc.algebraMap_ne_zero hb
  refine isSquare_of_ratFunc ⟨algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b, ?_⟩
  rw [div_mul_div_comm, ← map_mul, ← map_mul, ← h, map_mul, mul_div_cancel_right₀]
  rw [map_mul]; exact mul_ne_zero hb' hb'

/-- A small value of the norm form with `b` of large degree. -/
lemma small_norm (h2 : (2 : F) ≠ 0) {D : F[X]} {m : ℕ} (hD : D.Monic) (hm : D.natDegree = 2 * m)
    (hns : ¬ IsSquare D) (n : ℕ) : ∃ a b : F[X], b ≠ 0 ∧ n ≤ b.natDegree + 2 * m + 1 ∧
      (a * a - D * (b * b)).natDegree ≤ 2 * m + 1 := by
  set N := 3 * n + 3 * m + 4 with hN
  obtain ⟨r, hr, hrd, hre⟩ := approx_sqrt h2 hD hm N
  set e := r * r - D * X ^ (2 * N) with he
  have hed : e.natDegree ≤ m + N := (natDegree_le_iff_coeff_eq_zero).2 fun i hi =>
    (degree_lt_iff_coeff_zero _ _).1 hre i (by omega)
  set W : F[X] := X ^ N
  have hW : W.Monic := monic_X_pow N
  -- the window of coefficients that must vanish
  let win : F[X] → Fin n → F := fun b i => ((b * r) %ₘ W).coeff (N - n + i)
  let := Fintype.ofFinite F
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := low (F := F) (n + 1)) (t := (univ : Finset (Fin n → F))) (f := win)
    (by rw [card_low, card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
        exact Nat.pow_lt_pow_right two_le_qq (Nat.lt_succ_self n)) fun _ _ => mem_univ _
  set b := b₁ - b₂ with hbdef
  set a := (b₁ * r) /ₘ W - (b₂ * r) /ₘ W
  set s := (b₁ * r) %ₘ W - (b₂ * r) %ₘ W with hsdef
  have hb0 : b ≠ 0 := sub_ne_zero.2 hne
  have hbd : b.natDegree ≤ n := Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hb0).2
    (low_sub (mem_low.1 hb₁) (mem_low.1 hb₂)))
  have hsplit : a * W = b * r - s := by
    have h1 := modByMonic_add_div (b₁ * r) W
    have h2 := modByMonic_add_div (b₂ * r) W
    rw [hbdef, hsdef]; linear_combination h1 - h2
  have hsd : s.natDegree ≤ N - n := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    by_cases hiN : i < N
    · have := congrFun heq ⟨i - (N - n), by omega⟩
      simp only [win, show N - n + (i - (N - n)) = i by omega] at this
      rw [hsdef, coeff_sub, this, sub_self]
    · have : s.degree < N := by
        have h1 := degree_modByMonic_lt (b₁ * r) hW
        have h2 := degree_modByMonic_lt (b₂ * r) hW
        rw [degree_X_pow] at h1 h2
        exact low_sub h1 h2
      exact (degree_lt_iff_coeff_zero _ _).1 this i (by omega)
  have hsN : s.degree < N := by
    have h1 := degree_modByMonic_lt (b₁ * r) hW
    have h2 := degree_modByMonic_lt (b₂ * r) hW
    rw [degree_X_pow] at h1 h2
    exact low_sub h1 h2
  have hbr : (b * r).natDegree = b.natDegree + (m + N) := by rw [natDegree_mul hb0 hr.ne_zero, hrd]
  have hsd' : s.natDegree ≤ b.natDegree + (m + N) := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · have := (natDegree_lt_iff_degree_lt hs0).2 hsN; omega
  have hid : (a * a - D * (b * b)) * X ^ (2 * N) = b * b * e - s * (C 2 * (b * r) - s) := by
    have : (X : F[X]) ^ (2 * N) = W * W := by rw [two_mul, pow_add]
    rw [this, he, this, C_ofNat]
    linear_combination (a * W + b * r - s) * hsplit
  have t1 : (b * b * e).natDegree ≤ b.natDegree + b.natDegree + (m + N) := by
    have := natDegree_mul_le (p := b) (q := b)
    have := natDegree_mul_le (p := b * b) (q := e)
    omega
  have t2 : (s * (C 2 * (b * r) - s)).natDegree ≤ (N - n) + (b.natDegree + (m + N)) := by
    have h1 : (C 2 * (b * r)).natDegree ≤ b.natDegree + (m + N) :=
      (natDegree_C_mul_le _ _).trans hbr.le
    have h3 := natDegree_sub_le (C 2 * (b * r)) s
    have h4 := natDegree_mul_le (p := s) (q := C 2 * (b * r) - s)
    omega
  have t3 : (b * b * e - s * (C 2 * (b * r) - s)).natDegree + n ≤ 2 * N + 2 * m + 1 + b.natDegree := by
    have := natDegree_sub_le (b * b * e) (s * (C 2 * (b * r) - s))
    omega
  have hne0 : a * a - D * (b * b) ≠ 0 := fun h0 => hns (isSquare_of_mul_sq hb0 (sub_eq_zero.1 h0).symm)
  rw [← hid, natDegree_mul_X_pow _ hne0] at t3
  exact ⟨a, b, hb0, by omega, by omega⟩

lemma norm_ne_zero {D a b : F[X]} (hns : ¬ IsSquare D) (hb : b ≠ 0) : a * a - D * (b * b) ≠ 0 :=
  fun h0 => hns (isSquare_of_mul_sq hb (sub_eq_zero.1 h0).symm)

/-- Combining two congruent solutions with the same norm. -/
lemma pell_combine {D a₁ b₁ a₂ b₂ M : F[X]} (hns : ¬ IsSquare D) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h₁ : a₁ * a₁ - D * (b₁ * b₁) = M) (h₂ : a₂ * a₂ - D * (b₂ * b₂) = M)
    (ha : M ∣ a₁ - a₂) (hb : M ∣ b₁ - b₂) (hne : b₁.natDegree ≠ b₂.natDegree) :
    ∃ x y : F[X], y ≠ 0 ∧ x * x - D * (y * y) = 1 := by
  have hM : M ≠ 0 := h₁ ▸ norm_ne_zero hns hb₁
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  set x := 1 + a₂ * k - D * b₂ * l with hx
  set y := a₂ * l - b₂ * k with hy
  have ex : x * M = a₁ * a₂ - D * (b₁ * b₂) := by rw [hx]; linear_combination -h₂ - a₂ * hk + D * b₂ * hl
  have ey : y * M = b₁ * a₂ - a₁ * b₂ := by rw [hy]; linear_combination -a₂ * hl + b₂ * hk
  refine ⟨x, y, fun h0 => hne ?_, mul_right_cancel₀ (mul_ne_zero hM hM) ?_⟩
  · rw [h0, zero_mul, eq_comm, sub_eq_zero] at ey
    have : (b₁ * b₁ - b₂ * b₂) * M = 0 := by
      linear_combination (-(b₁ * b₁)) * h₂ + (b₂ * b₂) * h₁ + (b₁ * a₂ + a₁ * b₂) * ey
    have := congrArg natDegree (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hM))
    rw [natDegree_mul hb₁ hb₁, natDegree_mul hb₂ hb₂] at this
    omega
  · linear_combination (x * M + (a₁ * a₂ - D * (b₁ * b₂))) * ex -
      D * (y * M + (b₁ * a₂ - a₁ * b₂)) * ey + (a₂ * a₂ - D * (b₂ * b₂)) * h₁ + M * h₂

lemma dvd_sub_of_res {M : Mon F} {f g : F[X]} (h : f %ₘ (M : F[X]) = g %ₘ (M : F[X])) :
    (M : F[X]) ∣ f - g := by
  have := dvd_sub (res_dvd M g) (res_dvd M f)
  rwa [h, sub_sub_sub_cancel_left] at this

/-- **Pell's equation** over `F[T]`. -/
theorem pell (h2 : (2 : F) ≠ 0) {D : F[X]} {m : ℕ} (hD : D.Monic) (hm : D.natDegree = 2 * m)
    (hns : ¬ IsSquare D) : ∃ x y : F[X], y ≠ 0 ∧ x * x - D * (y * y) = 1 := by
  choose a b hb hbig hsmall using small_norm h2 hD hm hns
  let M : ℕ → F[X] := fun i => a i * a i - D * (b i * b i)
  let key : ℕ → F[X] × F[X] × F[X] := fun i =>
    (M i, a i %ₘ (of (M i) : F[X]), b i %ₘ (of (M i) : F[X]))
  have hM0 : ∀ i, M i ≠ 0 := fun i => norm_ne_zero hns (hb _)
  have hMd : ∀ i, (of (M i)).deg < 2 * m + 2 := fun i => by
    rw [deg, coe_of (hM0 i), natDegree_normalize]; exact Nat.lt_succ_of_le (hsmall _)
  let T : Finset (F[X] × F[X] × F[X]) := low (2 * m + 2) ×ˢ low (2 * m + 2) ×ˢ low (2 * m + 2)
  have hmem : ∀ i, key i ∈ T := fun i => by
    have r1 : ∀ f : F[X], f %ₘ (of (M i) : F[X]) ∈ low (2 * m + 2) := fun f =>
      low_mono (hMd i).le (mem_low.2 (res_lt (of (M i)) f))
    exact mem_product.2 ⟨mem_low.2 ((natDegree_lt_iff_degree_lt (hM0 i)).1
      (Nat.lt_succ_of_le (hsmall _))), mem_product.2 ⟨r1 _, r1 _⟩⟩
  -- for each key, a bound on the degrees of `b`
  let bd : F[X] × F[X] × F[X] → ℕ := fun t => if h : ∃ i, key i = t then (b h.choose).natDegree else 0
  set n := T.sup bd + 2 * m + 2 with hn
  have hex : ∃ i, key i = key n := ⟨n, rfl⟩
  have hle : (b hex.choose).natDegree ≤ T.sup bd := by
    have := le_sup (f := bd) (hmem n)
    simpa only [bd, dite_eq_left hex] using this
  have heq := hex.choose_spec
  have hbn := hbig n
  generalize hex.choose = i at hle heq
  simp only [key, Prod.mk.injEq] at heq
  obtain ⟨e0, e1, e2⟩ := heq
  rw [← e0] at e1 e2
  exact pell_combine hns (hb i) (hb n) rfl e0.symm
    ((assoc (hM0 i)).symm.dvd.trans (dvd_sub_of_res e1))
    ((assoc (hM0 i)).symm.dvd.trans (dvd_sub_of_res e2)) (by omega)

end

end Polys
