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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local generators of ideals and recovery of the class -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial
open scoped nonZeroDivisors

noncomputable section
/-- Positive integers prime to `b`. -/
def admN (b : ℕ) : Submonoid ℕ where
  carrier := {r | r ≠ 0 ∧ Nat.Coprime r b}
  one_mem' := ⟨one_ne_zero, Nat.coprime_one_left b⟩
  mul_mem' h h' := ⟨mul_ne_zero h.1 h'.1, Nat.Coprime.mul_left h.2 h'.2⟩

/-- Every ideal class of `L` contains an integral ideal meeting `admN b`. -/
theorem exists_ideal_adm {L : Type} [Field L] [NumberField L] {b : ℕ}
    (hb : b ≠ 0) (C : ClassGroup (𝓞 L)) :
    ∃ a : (Ideal (𝓞 L))⁰, ClassGroup.mk0 a = C ∧
      ∃ r ∈ admN b, (r : 𝓞 L) ∈ (a : Ideal (𝓞 L)) := by
  have hb' : (b : 𝓞 L) ≠ 0 := by exact_mod_cast hb
  obtain ⟨a, ha, hcop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime C
    (J := Ideal.span {(b : 𝓞 L)}) (by simpa using hb')
  refine ⟨a, ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq] at hcop
  let J : Ideal ℤ := (a : Ideal (𝓞 L)).under ℤ
  have htop : J ⊔ Ideal.span {(b : ℤ)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have := hP.isPrime
    obtain ⟨Q, hQ, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P _ (le_sup_left.trans hle)
    have hbQ : (b : 𝓞 L) ∈ Q := by
      have : (b : ℤ) ∈ Q.under ℤ := hQu ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      simpa using this
    exact hQp.ne_top (top_le_iff.1 (hcop ▸ sup_le hQ ((Ideal.span_singleton_le_iff_mem _).2 hbQ)))
  obtain ⟨r, hr, t, ht, hrt⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 ht
  have hcr : IsCoprime r (b : ℤ) := ⟨1, t, by rw [one_mul, mul_comm, hrt]⟩
  have hmem : ∀ z ∈ J, (z.natAbs : 𝓞 L) ∈ (a : Ideal (𝓞 L)) := fun z hz ↦ by
    have hz' : (z : 𝓞 L) ∈ (a : Ideal (𝓞 L)) := hz
    rw [← Int.cast_natCast]
    rcases Int.natAbs_eq z with h | h
    · rwa [← h]
    · rw [h, Int.cast_neg, neg_mem_iff] at hz'; exact hz'
  by_cases hr0 : r = 0
  · subst hr0
    have hu : IsUnit (b : ℤ) := isCoprime_zero_left.1 hcr
    have hb1 : b = 1 := by simpa using Int.isUnit_iff_natAbs_eq.1 hu
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.IsIntegral.under_ne_bot ℤ (I := (a : Ideal (𝓞 L))) (nonZeroDivisors.coe_ne_zero a))
    exact ⟨z.natAbs, ⟨by simpa using hz0, by simp [hb1]⟩, hmem z hz⟩
  · exact ⟨r.natAbs, ⟨by simpa using hr0, by simpa using Int.isCoprime_iff_nat_coprime.1 hcr⟩,
      hmem r hr⟩

variable {L : Type} [Field L] [NumberField L]

/-- `z` is integral above `p`. -/
def LI (p : ℕ) (z : L) : Prop := ∃ n : ℕ, ¬ p ∣ n ∧ IsIntegral ℤ ((n : L) * z)

theorem li_of {p : ℕ} (hp : p.Prime) {z : L} (h : IsIntegral ℤ z) : LI p z :=
  ⟨1, hp.not_dvd_one, by simpa using h⟩

theorem li_coe {p : ℕ} (hp : p.Prime) (z : 𝓞 L) : LI p (z : L) :=
  li_of hp (RingOfIntegers.isIntegral_coe z)

theorem LI.mul {p : ℕ} (hp : p.Prime) {x y : L} (hx : LI p x) (hy : LI p y) : LI p (x * y) := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  refine ⟨m * n, hp.not_dvd_mul hm hn, ?_⟩
  rw [show ((m * n : ℕ) : L) * (x * y) = (m * x) * (n * y) by push_cast; ring]
  exact hx.mul hy

theorem LI.add {p : ℕ} (hp : p.Prime) {x y : L} (hx : LI p x) (hy : LI p y) : LI p (x + y) := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  refine ⟨m * n, hp.not_dvd_mul hm hn, ?_⟩
  rw [show ((m * n : ℕ) : L) * (x + y) = n * (m * x) + m * (n * y) by push_cast; ring]
  exact ((isIntegral_natCast n).mul hx).add ((isIntegral_natCast m).mul hy)

theorem li_inv {p n : ℕ} (hn : ¬ p ∣ n) : LI p ((n : L)⁻¹) := by
  have : (n : L) ≠ 0 := by rintro h; rw [Nat.cast_eq_zero.1 h] at hn; exact hn (dvd_zero _)
  exact ⟨n, hn, by rw [mul_inv_cancel₀ this]; exact isIntegral_one⟩

theorem int_of_coprime {m n : ℕ} (h : Nat.Coprime m n) {z : L} (hm : IsIntegral ℤ ((m : L) * z))
    (hn : IsIntegral ℤ ((n : L) * z)) : IsIntegral ℤ z := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e' : (a : L) * m + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) e
  rw [show z = a * (m * z) + b * (n * z) by linear_combination -z * e']
  exact ((isIntegral_intCast a).mul hm).add ((isIntegral_intCast b).mul hn)

theorem isIntegral_of_li {z : L} (h : ∀ p : ℕ, p.Prime → LI p z) : IsIntegral ℤ z := by
  classical
  have ex : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * z) := by
    obtain ⟨n, hn, hz⟩ := h 2 Nat.prime_two
    exact ⟨n, by rintro rfl; exact hn (dvd_zero _), hz⟩
  obtain ⟨h0, hz⟩ := Nat.find_spec ex
  set n := Nat.find ex with hnd
  by_cases h1 : n = 1
  · rwa [h1, Nat.cast_one, one_mul] at hz
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨m, hm, hw⟩ := h p hp
  have hg : Nat.gcd n m ≠ 0 := Nat.gcd_ne_zero_left h0
  have hg0 : ((Nat.gcd n m : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 hg
  have key : ∀ k : ℕ, Nat.gcd n m ∣ k → IsIntegral ℤ ((k : L) * z) →
      IsIntegral ℤ (((k / Nat.gcd n m : ℕ) : L) * ((Nat.gcd n m : ℕ) * z)) := fun k hk hk' => by
    rwa [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hk]
  have := int_of_coprime (Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg))
    (key n (Nat.gcd_dvd_left _ _) hz) (key m (Nat.gcd_dvd_right _ _) hw)
  refine absurd ⟨hg, this⟩ (Nat.find_min ex (lt_of_le_of_ne (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0)) ?_))
  intro e
  exact hm (hpn.trans ((show n = Nat.gcd n m from e.symm) ▸ Nat.gcd_dvd_right n m))

/-- `λ` generates the ideal `a` above `p`. -/
def LGen (a : Ideal (𝓞 L)) (p : ℕ) (l : L) : Prop :=
  l ≠ 0 ∧ (∀ y ∈ a, LI p ((y : L) / l)) ∧ ∃ y ∈ a, (y : L) ≠ 0 ∧ LI p (l / y)

theorem lgen_one {a : Ideal (𝓞 L)} {p r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r)
    (ha : (r : 𝓞 L) ∈ a) : LGen a p 1 := by
  have : (r : L) ≠ 0 := by rintro h; rw [Nat.cast_eq_zero.1 h] at hr; exact hr (dvd_zero _)
  refine ⟨one_ne_zero, fun y _ => by rw [div_one]; exact li_coe hp y, r, ha, ?_⟩
  rw [show ((r : 𝓞 L) : L) = r by simp, one_div]
  exact ⟨this, li_inv hr⟩

theorem exists_lgen (a : (Ideal (𝓞 L))⁰) {p : ℕ} (hp : p.Prime) : ∃ l : L, LGen a p l := by
  obtain ⟨b, hb, r, hr, hrb⟩ := exists_ideal_adm hp.ne_zero (ClassGroup.mk0 a)⁻¹
  obtain ⟨t, ht, hab⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := a) (J := b)).1 (by rw [hb, inv_inv])
  have ht' : (t : L) ≠ 0 := by exact_mod_cast ht
  have hpr : ¬ p ∣ r := fun h => hp.not_dvd_one (hr.2 ▸ Nat.dvd_gcd h dvd_rfl)
  have hr0 : (r : L) ≠ 0 := Nat.cast_ne_zero.2 hr.1
  have hta : t ∈ (a : Ideal (𝓞 L)) := by
    have : t ∈ (a : Ideal (𝓞 L)) * b := hab ▸ Ideal.mem_span_singleton_self t
    exact Ideal.mul_le_left this
  refine ⟨t, ht', fun y hy => ?_, t, hta, ht', by rw [div_self ht']; exact li_of hp isIntegral_one⟩
  have : y * r ∈ Ideal.span {t} := hab ▸ Ideal.mul_mem_mul hy hrb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 this
  have hc' : (y : L) * r = t * c := by exact_mod_cast congrArg (fun x : 𝓞 L => (x : L)) hc
  refine ⟨r, hpr, ?_⟩
  rw [show (r : L) * (y / t) = c by field_simp; linear_combination hc']
  exact RingOfIntegers.isIntegral_coe c

theorem coe_ne {x : 𝓞 L} (hx : x ≠ 0) : (x : L) ≠ 0 := by exact_mod_cast hx

/-- If `φ λ_b / λ_a` is integral everywhere then `φ b ⊆ a`. -/
theorem le_of_lgen {a b : (Ideal (𝓞 L))⁰} {la lb : ℕ → L}
    (ha : ∀ p : ℕ, p.Prime → LGen a p (la p)) (hb : ∀ p : ℕ, p.Prime → LGen b p (lb p))
    {u w : 𝓞 L} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : ∀ p : ℕ, p.Prime → LI p ((u : L) / w * lb p / la p)) :
    Ideal.span {u} * (b : Ideal (𝓞 L)) ≤ Ideal.span {w} * a := by
  obtain ⟨c, hc⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 a)⁻¹
  obtain ⟨t, ht, hac⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := a) (J := c)).1 (by rw [hc, inv_inv])
  have hc0 : (c : Ideal (𝓞 L)) ≠ 0 := nonZeroDivisors.coe_ne_zero c
  have ht' := coe_ne ht
  have hu' := coe_ne hu
  have hw' := coe_ne hw
  rw [← Ideal.dvd_iff_le, ← mul_dvd_mul_iff_right hc0, mul_assoc _ (a : Ideal (𝓞 L)), hac,
    Ideal.dvd_iff_le, Ideal.span_singleton_mul_span_singleton, Ideal.mul_le]
  intro x hx z hz
  obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
  have hint : IsIntegral ℤ ((u : L) * y * z / (w * t)) := isIntegral_of_li fun p hp => by
    obtain ⟨ha0, -, x, hx, hx0, hxa⟩ := ha p hp
    obtain ⟨hb0, hby, -⟩ := hb p hp
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1
      (show x * z ∈ Ideal.span {t} from hac ▸ Ideal.mul_mem_mul hx hz)
    have hd' : (x : L) * z = t * d := congrArg (fun x : 𝓞 L => (x : L)) hd
    have := LI.mul hp (LI.mul hp (LI.mul hp (h p hp) (hby y hy)) hxa) (li_coe hp d)
    rwa [show (u : L) / w * lb p / la p * (y / lb p) * (la p / x) * d = u * y * z / (w * t) by
      field_simp; linear_combination -(y : L) * hd'] at this
  refine Ideal.mem_span_singleton.2 ⟨⟨_, hint⟩, RingOfIntegers.ext ?_⟩
  show (u : L) * y * z = (w : L) * t * ((u : L) * y * z / (w * t))
  rw [mul_div_cancel₀ _ (mul_ne_zero hw' ht')]

theorem mk0_eq_of_lgen {a b : (Ideal (𝓞 L))⁰} {la lb : ℕ → L}
    (ha : ∀ p : ℕ, p.Prime → LGen a p (la p)) (hb : ∀ p : ℕ, p.Prime → LGen b p (lb p))
    {φ : L} (hφ : φ ≠ 0)
    (h : ∀ p : ℕ, p.Prime → LI p (φ * lb p / la p) ∧ LI p (φ⁻¹ * la p / lb p)) :
    ClassGroup.mk0 a = ClassGroup.mk0 b := by
  obtain ⟨u, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) φ
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  have hu0 : u ≠ 0 := by rintro rfl; simp at hφ
  refine ClassGroup.mk0_eq_mk0_iff.2 ⟨w, u, hw0, hu0, le_antisymm ?_ ?_⟩
  · exact le_of_lgen hb ha hw0 hu0 fun p hp => by
      rw [← inv_div (u : L)]; exact (h p hp).2
  · exact le_of_lgen ha hb hu0 hw0 fun p hp => (h p hp).1

/-- A fibre of at least average size. -/
theorem exists_fiber {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] (f : X → Y) :
    ∃ S : Finset X, Fintype.card X ≤ Fintype.card Y * S.card ∧ S.Nonempty ∧
      ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hY : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨f x₀⟩
  have hX : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x₀⟩
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := univ) (t := univ)
    (f := f) (n := (Fintype.card X - 1) / Fintype.card Y) (fun _ _ => mem_univ _) (by
      rw [card_univ, card_univ]
      have := Nat.mul_div_le (Fintype.card X - 1) (Fintype.card Y); omega)
  refine ⟨_, ?_, card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hy), fun x hx x' hx' =>
    (mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm⟩
  have := Nat.lt_mul_div_succ (Fintype.card X - 1) hY
  have := Nat.mul_le_mul_left (Fintype.card Y) (Nat.succ_le_of_lt hy)
  rw [Nat.succ_eq_add_one] at this
  omega

end

end CubicSupply.Ob
end
