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

public import FunctionFieldKernel.ClassNumber.Fibre

/-! The lower bound for class number times regulator of `k[X][√F]`, for any Dedekind domain
isomorphic to `k[X][√F]`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset
open scoped QuadraticAlgebra WithZero nonZeroDivisors

noncomputable section

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {F : k[X]}

section Val

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (ι : k[X] →+* K)
  (hv : ∀ f : k[X], f ≠ 0 → v (ι f) = WithZero.exp (f.natDegree : ℤ))
include hv

/-- The polynomial part of `a / b`. -/
theorem exists_poly_part (a : k[X]) {b : k[X]} (hb : b ≠ 0) :
    ∃ r : k[X], v (ι r - ι a / ι b) < 1 := by
  have hb' : ι b ≠ 0 := fun h => WithZero.exp_ne_zero (by rw [← hv b hb, h, map_zero])
  refine ⟨a / b, ?_⟩
  have e : ι (a / b) - ι a / ι b = -(ι (a % b)) / ι b := by
    rw [eq_div_iff hb', sub_mul, div_mul_cancel₀ _ hb', ← map_mul, ← map_sub, ← map_neg]
    congr 1
    linear_combination EuclideanDomain.mod_add_div a b
  rw [e, map_div₀, Valuation.map_neg, hv b hb, div_lt_one₀ WithZero.exp_pos]
  by_cases h0 : a % b = 0
  · rw [h0, map_zero, map_zero]; exact WithZero.exp_pos
  · rw [hv _ h0, WithZero.exp_lt_exp]; exact_mod_cast natDegree_lt_natDegree h0 (degree_mod_lt a hb)

/-- A constant that is a square up to an error of negative degree is a square. -/
theorem sq_of_const {c : k} (hc : c ≠ 0) {a b : k[X]} (hb : b ≠ 0)
    (h : v (ι (a ^ 2 - C c * b ^ 2)) < v (ι (b ^ 2))) : ∃ g : k[X], g ^ 2 = C c := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero _ hb
  have hcb : C c * b ^ 2 ≠ 0 := mul_ne_zero (C_ne_zero.2 hc) hb2
  have hlt : (a ^ 2 - C c * b ^ 2).degree < (C c * b ^ 2).degree := by
    by_cases h0 : a ^ 2 - C c * b ^ 2 = 0
    · rw [h0, degree_zero]; exact bot_lt_iff_ne_bot.2 (degree_ne_bot.2 hcb)
    · rw [hv _ h0, hv _ hb2, WithZero.exp_lt_exp] at h
      refine degree_lt_degree ?_
      rw [natDegree_C_mul hc]; exact_mod_cast h
  have hl : (a ^ 2).leadingCoeff = (C c * b ^ 2).leadingCoeff := by
    have := leadingCoeff_add_of_degree_lt' hlt
    rwa [add_sub_cancel] at this
  rw [leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow] at hl
  have hlb : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hb
  refine ⟨C (a.leadingCoeff / b.leadingCoeff), ?_⟩
  rw [← C_pow, div_pow, hl, mul_div_cancel_right₀ _ (pow_ne_zero _ hlb)]

end Val

/-- `F` has even degree. -/
theorem Split.even (E : Split F) (hF0 : F ≠ 0) : ∃ m, F.natDegree = 2 * m := by
  have h := Split.v_ρ_sq (E := E)
  rw [E.v_ι _ hF0] at h
  have h0 : E.v E.ρ ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact WithZero.exp_ne_zero h.symm
  rw [← WithZero.exp_log h0, ← WithZero.exp_add, WithZero.exp_inj] at h
  exact ⟨(WithZero.log (E.v E.ρ)).toNat, by omega⟩

/-- A constant with a square root at infinity is a square. -/
theorem Split.deg_pos (E : Split F) (hF : ∀ g : k[X], g ^ 2 ≠ F) : 0 < F.natDegree := by
  have hF0 : F ≠ 0 := fun h => hF 0 (by simp [h])
  by_contra hd
  have hc : F = C (F.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hc0 : F.coeff 0 ≠ 0 := fun h => hF0 (by rw [hc, h, C_0])
  obtain ⟨r, hr⟩ := E.approx 1 0
  simp only [pow_zero, mul_one, map_one, one_mul] at hr
  have hρ : E.v E.ρ = 1 := by rw [Split.v_ρ hF0 (m := 0) (by omega)]; rfl
  have hr1 : E.v (E.ι r) ≤ 1 := by
    have := E.v.map_add_le hr.le hρ.le; rwa [show E.ι r - E.ρ + E.ρ = E.ι r by ring] at this
  have hsum : E.v (E.ι r + E.ρ) ≤ 1 := E.v.map_add_le hr1 hρ.le
  have e : E.ι (r ^ 2 - C (F.coeff 0) * 1 ^ 2) = (E.ι r - E.ρ) * (E.ι r + E.ρ) := by
    rw [← hc, one_pow, mul_one, map_sub, map_pow, ← E.sq]; ring
  obtain ⟨g, hg⟩ := sq_of_const E.v E.ι E.v_ι hc0 (a := r) one_ne_zero (by
    rw [e, map_mul, one_pow, map_one, map_one]
    exact (mul_le_of_le_one_right' hsum).trans_lt hr)
  exact hF g (hg.trans hc.symm)

/-- The regulator of `k[X][√F]`. -/
def reg (F : k[X]) : ℕ := sInf {n | 0 < n ∧ ∃ x y : k[X], y ≠ 0 ∧ IsUnit (x ^ 2 - F * y ^ 2) ∧
  x.natDegree = n}

theorem Split.exists_reg (E : Split F) (h2 : (2 : k) ≠ 0) (hF : ∀ g : k[X], g ^ 2 ≠ F) {m : ℕ}
    (hm : F.natDegree = 2 * m) (hm0 : 0 < m) :
    0 < reg F ∧ ∃ v : QR F, IsUnit (nm v) ∧ E.s v = reg F := by
  obtain ⟨u, hu, hn⟩ := E.exists_pell h2 hF hm
  have hnu : IsUnit (nm u) := hn ▸ isUnit_one
  have hne : ({n | 0 < n ∧ ∃ x y : k[X], y ≠ 0 ∧ IsUnit (x ^ 2 - F * y ^ 2) ∧
      x.natDegree = n} : Set ℕ).Nonempty := ⟨_, (E.exists_oriented h2 hF hm hm0 hu hnu).1,
    u.re, u.im, hu, hnu, rfl⟩
  obtain ⟨hR, x, y, hy, hxy, hx⟩ := Nat.sInf_mem hne
  obtain ⟨-, v, hv⟩ := E.exists_oriented h2 hF hm hm0 (u := ⟨x, y⟩) hy hxy
  exact ⟨hR, v, by rw [reg, ← hx]; exact hv⟩

/-! ### Ideals in a model -/

/-- The ideal of `k[X][√F]` described by `I`. -/
def IsIdl.ideal {I : k[X] × k[X]} (hI : IsIdl F I) : Ideal (QR F) where
  carrier := {w | Mem I w}
  add_mem' := Mem.add
  zero_mem' := by simp [Mem]
  smul_mem' c _ h := h.mul hI c

section Model

variable {O : Type} [CommRing O] [IsDedekindDomain O] (e : QR F ≃+* O)

/-- The same ideal in a model `O`. -/
def IsIdl.model {I : k[X] × k[X]} (hI : IsIdl F I) : (Ideal O)⁰ :=
  ⟨hI.ideal.comap e.symm, mem_nonZeroDivisors_of_ne_zero fun h => by
    have : e (I.1 • 1) ∈ hI.ideal.comap e.symm := by
      rw [Ideal.mem_comap, e.symm_apply_apply]; exact mem_fst I
    rw [h, Ideal.zero_eq_bot, Ideal.mem_bot, map_eq_zero_iff _ e.injective] at this
    exact hI.monic.ne_zero (by simpa using congrArg QuadraticAlgebra.re this)⟩

theorem IsIdl.mem_model {I : k[X] × k[X]} (hI : IsIdl F I) (w : QR F) :
    e w ∈ (hI.model e : Ideal O) ↔ Mem I w := by
  change Mem I (e.symm (e w)) ↔ _
  rw [e.symm_apply_apply]

theorem carries_of_mk0 {I J : k[X] × k[X]} (hI : IsIdl F I) (hJ : IsIdl F J)
    (h : ClassGroup.mk0 (hI.model e) = ClassGroup.mk0 (hJ.model e)) :
    ∃ α β : QR F, Carries I J α β := by
  obtain ⟨x, y, -, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
  obtain ⟨α, rfl⟩ := e.surjective x
  obtain ⟨β, rfl⟩ := e.surjective y
  refine ⟨α, β, fun h => hy (by rw [h, map_zero]), fun u hu => ?_, fun v hv => ?_⟩
  · have hu' : Mem I u := by rcases hu with rfl | rfl <;> simp [Mem]
    have : e α * e u ∈ Ideal.span {e α} * (hI.model e : Ideal O) :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((hI.mem_model e u).2 hu')
    rw [hxy, Ideal.mem_span_singleton_mul] at this
    obtain ⟨v, hv, ev'⟩ := this
    obtain ⟨v, rfl⟩ := e.surjective v
    exact ⟨v, (hJ.mem_model e v).1 hv, e.injective (by rw [map_mul, map_mul, ev'])⟩
  · have : e β * e v ∈ Ideal.span {e β} * (hJ.model e : Ideal O) :=
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((hJ.mem_model e v).2 hv)
    rw [← hxy, Ideal.mem_span_singleton_mul] at this
    obtain ⟨u, hu, eu⟩ := this
    obtain ⟨u, rfl⟩ := e.surjective u
    exact ⟨u, (hI.mem_model e u).1 hu, e.injective (by rw [map_mul, map_mul, eu])⟩

open Classical in
/-- **Class number times regulator.** -/
theorem Split.bound [OddChar k] [Finite (ClassGroup O)] (e : QR F ≃+* O) (E : Split F) (h2 : (2 : k) ≠ 0)
    (hsq : Squarefree F) (hF : ∀ g : k[X], g ^ 2 ≠ F) :
    (qq k : ℝ) ^ (F.natDegree / 2) ≤
      200 * qq k ^ 2 * (F.natDegree + 1) * (Nat.card (ClassGroup O) * reg F) := by
  obtain ⟨m, hm⟩ := E.even hsq.ne_zero
  have hd := E.deg_pos hF
  have hm0 : 0 < m := by omega
  obtain ⟨hR, u, hu, hs⟩ := E.exists_reg h2 hF hm hm0
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h => by rw [natDegree_eq_zero_of_isUnit h] at hd; exact lt_irrefl _ hd) hsq.ne_zero
  have hns : NonSq (AlgebraicClosure k) F :=
    nonSq_of_simple hp hpd fun h => hp.not_isUnit (hsq p (by rwa [← _root_.sq]))
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * (F.natDegree + 20 + 0) := ⟨_, rfl⟩
  obtain ⟨S, hS, hI⟩ := exists_split hns (n := n) (by omega) (hn ▸ weil_small F.natDegree 0)
  have hh : hf2 F = m := by unfold hf2; omega
  have hnm : 2 * hf2 F ≤ n := by omega
  let f : k[X] × k[X] → ClassGroup O := fun I =>
    if h : IsIdl F I then ClassGroup.mk0 (h.model e) else 1
  have hf : ∀ I (h : IsIdl F I), f I = ClassGroup.mk0 (h.model e) := fun I h => dif_pos h
  let _ := Fintype.ofFinite (ClassGroup O)
  have hcard : S.card ≤ reg F * qq k ^ (n - hf2 F + 2) * Fintype.card (ClassGroup O) := by
    refine (card_le_mul_card_image (f := f) S _ fun c hc => ?_).trans
      (Nat.mul_le_mul_left _ (card_le_univ _))
    obtain ⟨I₀, h₀, rfl⟩ := mem_image.1 hc
    have hI₀ := (hI I₀ h₀).1
    refine E.card_fibre_le h2 hF hm hu hR hs hI₀ hnm _ fun I h => ?_
    obtain ⟨hIS, hfe⟩ := mem_filter.1 h
    obtain ⟨a, -, b, -⟩ := hI I hIS
    rw [hf _ a, hf _ hI₀] at hfe
    exact ⟨a, b, carries_of_mk0 e hI₀ a hfe.symm⟩
  rw [← Nat.card_eq_fintype_card] at hcard
  generalize Nat.card (ClassGroup O) = h at *
  generalize reg F = R at *
  have hnat : qq k ^ m * S.card ≤ qq k ^ 2 * (h * R) * qq k ^ n := by
    calc _ ≤ qq k ^ m * (R * qq k ^ (n - hf2 F + 2) * h) := Nat.mul_le_mul_left _ hcard
      _ = (h * R) * qq k ^ (m + (n - hf2 F + 2)) := by rw [pow_add]; ring
      _ = _ := by rw [show m + (n - hf2 F + 2) = 2 + n by omega, pow_add]; ring
  have h' : (qq k : ℝ) ^ m * S.card ≤ qq k ^ 2 * (h * R) * qq k ^ n := by exact_mod_cast hnat
  have hq0 : (0 : ℝ) < qq k := by exact_mod_cast Fintype.card_pos (α := k)
  have hS0 : (0 : ℝ) < S.card := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)] at hS
    exact absurd hS (by simpa using pow_pos hq0 n)
  rw [show F.natDegree / 2 = m by omega]
  refine le_of_mul_le_mul_right (h'.trans ?_) hS0
  have hn' : 4 * (n : ℝ) ≤ 200 * (F.natDegree + 1) := by
    rw [hn]; push_cast; linarith [(Nat.cast_nonneg F.natDegree : (0 : ℝ) ≤ F.natDegree)]
  calc _ ≤ (qq k : ℝ) ^ 2 * (h * R) * (4 * n * S.card) := by gcongr
    _ ≤ (qq k : ℝ) ^ 2 * (h * R) * (200 * (F.natDegree + 1) * S.card) := by gcongr
    _ = _ := by ring

end Model

end

end ClassNumber
