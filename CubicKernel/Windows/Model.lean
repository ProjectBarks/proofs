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

public import CubicKernel.Base

@[expose] public section

/-!
# The model action (Section 7, Lemma 14)

`Xi v n` is `((ℤ/v^n)ˣ)²`. A diagonal element `d` of `SL₃` acts through the pair
`ratio d = (d₁/d₂, d₁/d₃)`.
-/

namespace CubicKernel.Layers

open Finset

set_option linter.unusedSectionVars false

/-- The set `Ξ`. -/
abbrev Xi (v n : ℕ) := (ZMod (v ^ n))ˣ × (ZMod (v ^ n))ˣ

/-- `x ≡ 0 mod v^k` for `x ∈ ℤ/v^n`. -/
def Dvd' (v k : ℕ) {n : ℕ} (x : ZMod (v ^ n)) : Prop := ((v ^ k : ℕ) : ZMod (v ^ n)) ∣ x

/-- `x` has valuation exactly `k`. -/
def Exact (v k : ℕ) {n : ℕ} (x : ZMod (v ^ n)) : Prop := Dvd' v k x ∧ ¬ Dvd' v (k + 1) x

variable {v n : ℕ}

theorem Dvd'.trans {k : ℕ} {x y : ZMod (v ^ n)} (hx : Dvd' v k x) (h : x ∣ y) :
    Dvd' v k y := dvd_trans hx h

theorem Dvd'.mono {j k : ℕ} {x : ZMod (v ^ n)} (h : j ≤ k) (hx : Dvd' v k x) : Dvd' v j x :=
  (Nat.cast_dvd_cast (pow_dvd_pow v h)).trans hx

theorem Dvd'.add {k : ℕ} {x y : ZMod (v ^ n)} (hx : Dvd' v k x) (hy : Dvd' v k y) :
    Dvd' v k (x + y) := dvd_add hx hy

theorem Dvd'.sub {k : ℕ} {x y : ZMod (v ^ n)} (hx : Dvd' v k x) (hy : Dvd' v k y) :
    Dvd' v k (x - y) := dvd_sub hx hy

theorem Dvd'.neg {k : ℕ} {x : ZMod (v ^ n)} (hx : Dvd' v k x) : Dvd' v k (-x) := dvd_neg.2 hx

theorem Dvd'.mul_left {k : ℕ} {x : ZMod (v ^ n)} (hx : Dvd' v k x) (y : ZMod (v ^ n)) :
    Dvd' v k (y * x) := dvd_mul_of_dvd_right hx y

theorem Dvd'.mul_right {k : ℕ} {x : ZMod (v ^ n)} (hx : Dvd' v k x) (y : ZMod (v ^ n)) :
    Dvd' v k (x * y) := dvd_mul_of_dvd_left hx y

theorem Dvd'.mul {j k : ℕ} {x y : ZMod (v ^ n)} (hx : Dvd' v j x) (hy : Dvd' v k y) :
    Dvd' v (j + k) (x * y) := by
  unfold Dvd' at *; rw [pow_add, Nat.cast_mul]; exact mul_dvd_mul hx hy

theorem dvd'_zero (x : ZMod (v ^ n)) : Dvd' v 0 x := by simp [Dvd']

theorem dvd'_self_iff {x : ZMod (v ^ n)} : Dvd' v n x ↔ x = 0 := by
  simp [Dvd']

theorem dvd'_natCast_iff {k a : ℕ} (hk : k ≤ n) :
    Dvd' v k (a : ZMod (v ^ n)) ↔ v ^ k ∣ a := by
  constructor
  · intro h
    have := map_dvd (ZMod.castHom (pow_dvd_pow v hk) (ZMod (v ^ k))) h
    rw [map_natCast, map_natCast, ZMod.natCast_self, zero_dvd_iff] at this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  · exact Nat.cast_dvd_cast

variable [hv : Fact v.Prime]

theorem isUnit_of_not_dvd' {x : ZMod (v ^ n)} (hx : ¬ Dvd' v 1 x) : IsUnit x := by
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right _ ((hv.out.coprime_iff_not_dvd.2 fun h => hx ?_).symm)
  exact Nat.cast_dvd_cast (by rwa [pow_one])

theorem not_dvd'_one (hn : 1 ≤ n) : ¬ Dvd' v 1 (1 : ZMod (v ^ n)) := by
  have := dvd'_natCast_iff (v := v) (a := 1) hn
  rw [Nat.cast_one] at this
  rw [this, pow_one]
  exact hv.out.not_dvd_one

theorem not_dvd'_of_isUnit {x : ZMod (v ^ n)} (hx : IsUnit x) (hn : 1 ≤ n) : ¬ Dvd' v 1 x :=
  fun h => not_dvd'_one hn (Dvd'.trans h hx.dvd)

theorem Dvd'.of_mul_left {k : ℕ} {x y : ZMod (v ^ n)} (hy : IsUnit y) (h : Dvd' v k (y * x)) :
    Dvd' v k x := (hy.dvd_mul_left).1 h

theorem Dvd'.of_mul_right {k : ℕ} {x y : ZMod (v ^ n)} (hy : IsUnit y) (h : Dvd' v k (x * y)) :
    Dvd' v k x := (hy.dvd_mul_right).1 h

theorem isUnit_of_dvd'_sub_one {x : ZMod (v ^ n)} (hn : 1 ≤ n) (h : Dvd' v 1 (x - 1)) :
    IsUnit x := isUnit_of_not_dvd' fun h' => not_dvd'_one hn (by simpa using h'.sub h)

theorem isUnit_natCast_of_lt {a : ℕ} (h0 : 0 < a) (ha : a < v) : IsUnit (a : ZMod (v ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2
    ((hv.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt h0 ha)).symm.pow_right _)

/-- `(1 + x)^v - 1 = v x (1 + w)` with `w ≡ 0 mod v`, for `x ≡ 0 mod v` and `v` odd. -/
theorem pow_prime_step {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) {x : ZMod (v ^ n)} (hx : Dvd' v k x) :
    ∃ w, Dvd' v 1 w ∧ (1 + x) ^ v - 1 = (v : ZMod (v ^ n)) * x * (1 + w) := by
  have h3 : 3 ≤ v := by have := hv.out.two_le; omega
  -- binomial expansion
  have hexp : (1 + x) ^ v = ∑ i ∈ range (v + 1), x ^ i * (v.choose i : ZMod (v ^ n)) := by
    rw [add_comm, add_pow]; simp
  have hsum : ∃ w, Dvd' v 1 w ∧ ∑ i ∈ range (v - 1),
      x ^ (i + 2) * (v.choose (i + 2) : ZMod (v ^ n)) = (v : ZMod (v ^ n)) * x * w := by
    have : ∀ i ∈ range (v - 1), ∃ w, Dvd' v 1 w ∧
        x ^ (i + 2) * (v.choose (i + 2) : ZMod (v ^ n)) = (v : ZMod (v ^ n)) * x * w := by
      intro i hi
      rw [mem_range] at hi
      by_cases hlt : i + 2 < v
      · obtain ⟨c, hc⟩ := hv.out.dvd_choose_self (k := i + 2) (by omega) hlt
        exact ⟨x ^ (i + 1) * c, ((hx.mono hk).trans (dvd_pow_self x (by omega))).mul_right _,
          by rw [hc]; push_cast; ring⟩
      · obtain rfl : v = i + 2 := by omega
        obtain ⟨y, hy⟩ := hx.mono hk
        rw [pow_one] at hy
        refine ⟨y * x ^ i, ?_, by
          rw [Nat.choose_self, Nat.cast_one, mul_one]
          linear_combination (x ^ (i + 1)) * hy⟩
        have : Dvd' (i + 2) 1 x := ⟨y, by rw [pow_one, hy]⟩
        exact this.trans (dvd_pow_self x (by omega)) |> Dvd'.mul_left <| y
    choose! w hw hw' using this
    refine ⟨∑ i ∈ range (v - 1), w i, dvd_sum hw, ?_⟩
    rw [mul_sum]; exact sum_congr rfl hw'
  obtain ⟨w, hw, hw'⟩ := hsum
  refine ⟨w, hw, ?_⟩
  have : v + 1 = v - 1 + 2 := by omega
  rw [hexp, this, sum_range_succ', sum_range_succ']
  simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, zero_add,
    Nat.cast_one, mul_one]
  rw [show (∑ i ∈ range (v - 1), x ^ (i + 1 + 1) * (v.choose (i + 1 + 1) : ZMod (v ^ n))) =
    (v : ZMod (v ^ n)) * x * w from hw']
  ring

theorem Exact.of_mul_unit {k : ℕ} {x u : ZMod (v ^ n)} (hx : Exact v k x) (hu : IsUnit u) :
    Exact v k (u * x) := ⟨hx.1.mul_left u, fun h => hx.2 (h.of_mul_left hu)⟩

theorem Exact.pow_prime {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) (hkn : k + 1 < n) {x : ZMod (v ^ n)}
    (hx : Exact v k (x - 1)) : Exact v (k + 1) (x ^ v - 1) := by
  obtain ⟨w, hw, he⟩ := pow_prime_step hv2 hk hx.1
  rw [add_sub_cancel] at he
  rw [he, mul_right_comm]
  have hu : IsUnit (1 + w) := isUnit_of_dvd'_sub_one (by omega) (by simpa using hw)
  obtain ⟨y, hy⟩ := hx.1
  have hyu : IsUnit y := isUnit_of_not_dvd' fun h => hx.2 (by
    rw [hy]; exact (Dvd'.mul (show Dvd' v k _ from dvd_rfl) h))
  have : (v : ZMod (v ^ n)) * (1 + w) * (x - 1) = (1 + w) * y * ((v ^ (k + 1) : ℕ) : _) := by
    rw [hy]; push_cast; ring
  rw [this]
  refine Exact.of_mul_unit ⟨dvd_rfl, fun h => ?_⟩ (hu.mul hyu)
  rw [dvd'_natCast_iff (k := k + 1 + 1) (a := v ^ (k + 1)) (by omega), Nat.pow_dvd_pow_iff_le_right hv.out.one_lt] at h
  exact absurd h (by omega)

theorem Exact.pow_pow {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) {x : ZMod (v ^ n)}
    (hx : Exact v k (x - 1)) (j : ℕ) (hj : k + j < n) : Exact v (k + j) (x ^ v ^ j - 1) := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact (ih (by omega)).pow_prime hv2 (by omega) (by omega)

/-- The order of a principal unit of exact level `k` modulo `v^n` is `v^(n-k)`. -/
theorem orderOf_of_exact {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) (hkn : k < n)
    {u : (ZMod (v ^ n))ˣ} (hu : Exact v k ((u : ZMod (v ^ n)) - 1)) :
    orderOf u = v ^ (n - k) := by
  obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
  rw [hj]
  refine orderOf_eq_prime_pow ?_ ?_
  · intro h
    have := (hu.pow_pow hv2 hk j (by omega)).2
    rw [← Units.val_pow_eq_pow_val, h] at this
    exact this (by simp [Dvd'])
  · obtain ⟨w, -, hw⟩ := pow_prime_step hv2 (by omega) (hu.pow_pow hv2 hk j (by omega)).1
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at hw
    have : Dvd' v n ((u : ZMod (v ^ n)) ^ v ^ (j + 1) - 1) := by
      rw [hw]
      have h1 : Dvd' v 1 (v : ZMod (v ^ n)) := by simp [Dvd']
      have h2 := (h1.mul (hu.pow_pow hv2 hk j (by omega)).1).mul_right (1 + w)
      rwa [show 1 + (k + j) = n by omega] at h2
    rw [dvd'_self_iff, sub_eq_zero] at this
    exact Units.ext (by rwa [Units.val_pow_eq_pow_val])

/-- Cubing is injective on principal units when `v ≠ 3`. -/
theorem eq_one_of_cube {x : ZMod (v ^ n)} (hv3 : 3 < v) (hn : 1 ≤ n) (hx : Dvd' v 1 (x - 1))
    (h : x ^ 3 = 1) : x = 1 := by
  have hu : IsUnit (x ^ 2 + x + 1) := by
    have h3 : IsUnit ((3 : ℕ) : ZMod (v ^ n)) := isUnit_natCast_of_lt (by omega) hv3
    refine isUnit_of_not_dvd' fun h' => not_dvd'_of_isUnit h3 hn ?_
    convert h'.sub (hx.mul_right (x + 2)) using 1; push_cast; ring
  have : (x ^ 2 + x + 1) * (x - 1) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 this)

/-! ## Diagonal elements -/

/-- The pair `(d₁/d₂, d₁/d₃)`. -/
def ratio {G : Type*} [CommGroup G] (d : Fin 3 → G) : G × G := (d 0 / d 1, d 0 / d 2)

theorem ratio_pow {G : Type*} [CommGroup G] (d : Fin 3 → G) (j : ℕ) :
    ratio (d ^ j) = ratio d ^ j := by simp [ratio, div_pow]

/-- The pairs `(d₁/d₂, d₁/d₃)` are those whose product is a cube. -/
theorem exists_ratio_iff {G : Type*} [CommGroup G] (a : G × G) :
    (∃ d : Fin 3 → G, d 0 * d 1 * d 2 = 1 ∧ ratio d = a) ↔ ∃ c, a.1 * a.2 = c ^ 3 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d 0, ?_⟩
    simp only [ratio]
    rw [div_mul_div_comm, div_eq_iff_eq_mul, ← mul_one (d 0 * d 0), ← hd]; simp [pow_succ]; group
  · rintro ⟨c, hc⟩
    refine ⟨![c, c / a.1, c / a.2], ?_, by simp [ratio]⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show c * (c / a.1) * (c / a.2) = c ^ 3 / (a.1 * a.2) by
      simp only [div_eq_mul_inv, pow_succ, pow_zero, one_mul, mul_inv]; ac_rfl, hc, div_self']

/-- The hypotheses on `t` in the definition of `Good_v`. -/
structure GoodT (k : ℕ) (t : Fin 3 → (ZMod (v ^ n))ˣ) : Prop where
  det : t 0 * t 1 * t 2 = 1
  one : ∀ i, Dvd' v 1 ((t i : ZMod (v ^ n)) - 1)
  diff : ∀ i j, i ≠ j → Exact v k ((t i : ZMod (v ^ n)) - (t j : ZMod (v ^ n)))

/-- The hypotheses on `s` in the definition of `Good_v`. -/
def GoodS (s : Fin 3 → (ZMod (v ^ n))ˣ) : Prop :=
  ¬ (Dvd' v 1 (((ratio s).1 : ZMod (v ^ n)) - 1) ∧ Dvd' v 1 (((ratio s).2 : ZMod (v ^ n)) - 1))

theorem coe_div_sub_one (a b : (ZMod (v ^ n))ˣ) :
    ((a / b : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) - 1 = (↑b⁻¹ : ZMod (v ^ n)) * (a - b) := by
  rw [mul_sub, Units.inv_mul, div_eq_mul_inv, Units.val_mul, mul_comm]

theorem GoodT.exact {k : ℕ} {t : Fin 3 → (ZMod (v ^ n))ˣ} (ht : GoodT k t) {i j : Fin 3}
    (hij : i ≠ j) : Exact v k (((t i / t j : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) - 1) := by
  rw [coe_div_sub_one]; exact (ht.diff i j hij).of_mul_unit (Units.isUnit _)

/-- **Lemma 14**, order. -/
theorem GoodT.orderOf_ratio {k : ℕ} (hv7 : 7 ≤ v) (hk : 1 ≤ k) (hkn : k < n)
    {t : Fin 3 → (ZMod (v ^ n))ˣ} (ht : GoodT k t) : orderOf (ratio t) = v ^ (n - k) := by
  have h1 := orderOf_of_exact (by omega) hk hkn (ht.exact (i := 0) (j := 1) (by decide))
  have h2 := orderOf_of_exact (by omega) hk hkn (ht.exact (i := 0) (j := 2) (by decide))
  rw [ratio, Prod.orderOf, h1, h2, Nat.lcm_self]

/-- **Lemma 14**: `t^r ≡ 1 mod v^n`. -/
theorem GoodT.pow_eq_one {k : ℕ} (hv7 : 7 ≤ v) (hk : 1 ≤ k) (hkn : k < n)
    {t : Fin 3 → (ZMod (v ^ n))ˣ} (ht : GoodT k t) : t ^ v ^ (n - k) = 1 := by
  have h := pow_orderOf_eq_one (ratio t)
  rw [ht.orderOf_ratio hv7 hk hkn, ← ratio_pow] at h
  set r := v ^ (n - k)
  simp only [ratio, Prod.mk_eq_one, div_eq_one, Pi.pow_apply] at h
  have hdet : (t 0 ^ r) ^ 3 = 1 := by
    rw [← one_pow (n := r), ← ht.det, mul_pow, mul_pow, ← h.1, ← h.2, pow_succ, pow_two]
  have hone : Dvd' v 1 (((t 0 ^ r : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) - 1) := by
    rw [Units.val_pow_eq_pow_val]
    exact (ht.one 0).trans (by simpa using sub_dvd_pow_sub_pow (t 0 : ZMod (v ^ n)) 1 r)
  have h0 : t 0 ^ r = 1 := Units.ext (eq_one_of_cube (by omega) (by omega) hone
    (by rw [← Units.val_pow_eq_pow_val, hdet]; rfl))
  funext i
  fin_cases i
  · exact h0
  · exact h.1.symm.trans h0
  · exact h.2.symm.trans h0

/-- **Lemma 14**: every orbit of `⟨t⟩` on `Ξ` has `r` elements. -/
theorem GoodT.card_orbit {k : ℕ} (hv7 : 7 ≤ v) (hk : 1 ≤ k) (hkn : k < n)
    {t : Fin 3 → (ZMod (v ^ n))ˣ} (ht : GoodT k t) (x : Xi v n) :
    Nat.card {y : Xi v n // ∃ j : ℤ, y = ratio t ^ j * x} = v ^ (n - k) := by
  rw [← ht.orderOf_ratio hv7 hk hkn, ← Nat.card_zpowers]
  refine Nat.card_congr ⟨fun y => ⟨y.1 / x, ?_⟩, fun z => ⟨z.1 * x, ?_⟩, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := y.2; exact ⟨j, by rw [hj, mul_div_cancel_right]⟩
  · obtain ⟨j, hj⟩ := z.2; exact ⟨j, by rw [← hj]⟩
  · intro y; simp
  · intro z; simp

/-- The number of orbits of `⟨t⟩` on `Ξ`. -/
abbrev Cycles {G : Type*} [CommGroup G] (a : G) := G ⧸ Subgroup.zpowers a

theorem card_Xi (hn : 1 ≤ n) : Nat.card (Xi v n) = (v ^ (n - 1) * (v - 1)) ^ 2 := by
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hv.out hn, sq]

/-- **Lemma 14**: at least `5 v^n` orbits. -/
theorem GoodT.le_card_cycles {k : ℕ} (hv7 : 7 ≤ v) (hk : 1 ≤ k) (hkn : k < n)
    {t : Fin 3 → (ZMod (v ^ n))ˣ} (ht : GoodT k t) :
    5 * v ^ n ≤ Nat.card (Cycles (ratio t)) := by
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (ratio t))
  rw [card_Xi (by omega), Nat.card_zpowers, ht.orderOf_ratio hv7 hk hkn] at h
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hv.out.pos (n - k))
  rw [← h]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (w + 1) ^ (m + 1 - k) ≤ (w + 1) ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  calc 5 * (w + 1) ^ (m + 1) * (w + 1) ^ (m + 1 - k)
      ≤ 5 * (w + 1) ^ (m + 1) * (w + 1) ^ m := by gcongr
    _ = ((w + 1) ^ m) ^ 2 * (5 * (w + 1)) := by ring
    _ ≤ ((w + 1) ^ m) ^ 2 * w ^ 2 := by gcongr; nlinarith
    _ = _ := by ring

/-- Powers of a principal unit are principal units. -/
theorem dvd'_zpow {u : (ZMod (v ^ n))ˣ} (hu : Dvd' v 1 ((u : ZMod (v ^ n)) - 1)) (j : ℤ) :
    Dvd' v 1 (((u ^ j : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) - 1) := by
  have hnat : ∀ (w : (ZMod (v ^ n))ˣ), Dvd' v 1 ((w : ZMod (v ^ n)) - 1) → ∀ m : ℕ,
      Dvd' v 1 (((w ^ m : (ZMod (v ^ n))ˣ) : ZMod (v ^ n)) - 1) := fun w hw m => by
    rw [Units.val_pow_eq_pow_val]
    exact hw.trans (by simpa using sub_dvd_pow_sub_pow (w : ZMod (v ^ n)) 1 m)
  rcases j with m | m
  · simpa using hnat u hu m
  · rw [zpow_negSucc]
    refine hnat _ ?_ _
    have := coe_div_sub_one 1 u
    rw [one_div] at this
    rw [this]
    exact hu.neg.mul_left _ |> fun h => by simpa using h

/-- **Lemma 14**: `s` preserves no orbit of `⟨t⟩`. -/
theorem GoodT.not_mem_zpowers {k : ℕ} (hk : 1 ≤ k) {t s : Fin 3 → (ZMod (v ^ n))ˣ}
    (ht : GoodT k t) (hs : GoodS s) : ratio s ∉ Subgroup.zpowers (ratio t) := by
  rintro ⟨j, hj⟩
  apply hs
  rw [← hj]
  exact ⟨dvd'_zpow ((ht.exact (i := 0) (j := 1) (by decide)).1.mono hk) j,
    dvd'_zpow ((ht.exact (i := 0) (j := 2) (by decide)).1.mono hk) j⟩

theorem GoodT.cycle_ne {k : ℕ} (hk : 1 ≤ k) {t s : Fin 3 → (ZMod (v ^ n))ˣ}
    (ht : GoodT k t) (hs : GoodS s) (x : Xi v n) :
    ((ratio s * x : Xi v n) : Cycles (ratio t)) ≠ x := by
  rw [Ne, QuotientGroup.eq]
  intro h
  apply ht.not_mem_zpowers hk hs
  have := inv_mem h
  have e : ((ratio s * x)⁻¹ * x)⁻¹ = ratio s := by
    rw [mul_inv_rev, inv_inv, mul_comm (ratio s), inv_mul_cancel_left]
  rwa [e] at this

end CubicKernel.Layers
