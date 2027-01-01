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

public import TernaryKernel.Layers.Pre
public import TernaryKernel.Layers.Quad

/-!
# The model action (Section 7, Lemma 12)

`Xi v n` is `((ℤ/v^n)ˣ)²`. The element `t` acts by `torusT lam = (lam, lam⁻¹)`, `s` by
`torusS sig = (sig, sig)` and `c` by `swap e (x₁, x₂) = (e x₂, e⁻¹ x₁)`, where `e = -1` in `PROOF.md`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open Finset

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

/-- Squaring is injective on principal units when `v` is odd. -/
theorem eq_one_of_sq {x : ZMod (v ^ n)} (hv2 : v ≠ 2) (hn : 1 ≤ n) (hx : Dvd' v 1 (x - 1))
    (h : x ^ 2 = 1) : x = 1 := by
  have h3 : 2 < v := by have := hv.out.two_le; omega
  have hu : IsUnit (x + 1) := by
    have h2 : IsUnit ((2 : ℕ) : ZMod (v ^ n)) := isUnit_natCast_of_lt (by omega) h3
    refine isUnit_of_not_dvd' fun h' => not_dvd'_of_isUnit h2 hn ?_
    convert h'.sub hx using 1; push_cast; ring
  have : (x + 1) * (x - 1) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 this)

/-! ## The three actions -/

section Act

variable {U : Type*} [CommGroup U]

/-- The action of `t = diag(lam, lam⁻¹, 1)`. -/
def torusT (lam : U) : U × U := (lam, lam⁻¹)

/-- The action of `s`. -/
def torusS (sig : U) : U × U := (sig, sig)

/-- The action of `c`: `(x₁, x₂) ↦ (e x₂, e⁻¹ x₁)`. -/
def swap (e : U) (x : U × U) : U × U := (e * x.2, e⁻¹ * x.1)

theorem orderOf_torusT (lam : U) : orderOf (torusT lam) = orderOf lam := by
  rw [torusT, Prod.orderOf, orderOf_inv, Nat.lcm_self]

theorem torusT_pow (lam : U) (j : ℕ) : torusT lam ^ j = torusT (lam ^ j) := by
  simp [torusT, inv_pow]

theorem swap_swap (e : U) (x : U × U) : swap e (swap e x) = x := by
  simp [swap]

theorem swap_mul_torusS (e sig : U) (x : U × U) :
    swap e (torusS sig * x) = torusS sig * swap e x := by
  ext <;> simp [swap, torusS, mul_left_comm]

theorem prod_eq_of_cyc_eq [Finite U] {lam : U} {x y : U × U}
    (h : cyc (torusT lam) x = cyc (torusT lam) y) : x.1 * x.2 = y.1 * y.2 := by
  obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
  rw [torusT_pow]
  simp only [torusT, Prod.fst_mul, Prod.snd_mul]
  rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]

theorem cyc_swap_congr [Finite U] {lam e : U} {x y : U × U}
    (h : cyc (torusT lam) x = cyc (torusT lam) y) :
    cyc (torusT lam) (swap e x) = cyc (torusT lam) (swap e y) := by
  obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
  have : swap e (torusT lam ^ j * x) = (torusT lam ^ j)⁻¹ * swap e x := by
    rw [torusT_pow]; ext <;> simp [swap, torusT, mul_left_comm]
  rw [this, cyc, cyc, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2
    (inv_mem (pow_mem (Subgroup.mem_zpowers _) j)), one_mul]

end Act

/-- Reduction of units modulo `v`. -/
def red1 (hn : 1 ≤ n) : (ZMod (v ^ n))ˣ →* (ZMod v)ˣ :=
  Units.map (ZMod.castHom (dvd_pow_self v (by omega)) (ZMod v)).toMonoidHom

theorem red1_eq_one_iff (hn : 1 ≤ n) (u : (ZMod (v ^ n))ˣ) :
    red1 hn u = 1 ↔ Dvd' v 1 ((u : ZMod (v ^ n)) - 1) := by
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  rw [← Units.val_eq_one]
  change ZMod.castHom _ (ZMod v) (u : ZMod (v ^ n)) = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (ZMod.castHom (dvd_pow_self v (Nat.one_le_iff_ne_zero.1 hn)) (ZMod v)), ← map_sub]
  obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective ((u : ZMod (v ^ n)) - 1)
  rw [← ha, dvd'_natCast_iff hn, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]

theorem red1_surjective (hn : 1 ≤ n) : Function.Surjective (red1 (v := v) hn) :=
  ZMod.unitsMap_surjective (dvd_pow_self v (Nat.one_le_iff_ne_zero.1 hn))

theorem red1_eq_of_cyc_eq (hn : 1 ≤ n) {lam : (ZMod (v ^ n))ˣ} (hl : red1 hn lam = 1)
    {x y : Xi v n} (h : cyc (torusT lam) x = cyc (torusT lam) y) : red1 hn x.1 = red1 hn y.1 := by
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  obtain ⟨j, rfl⟩ := exists_pow_of_cyc_eq h
  simp [torusT, hl]

/-- **Lemma 12**, first part: `r = v^(n-k)` is the order of `lam` and of its action. -/
theorem orderOf_lam {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) (hkn : k < n)
    {lam : (ZMod (v ^ n))ˣ} (hl : Exact v k ((lam : ZMod (v ^ n)) - 1)) :
    orderOf lam = v ^ (n - k) ∧ orderOf (torusT lam) = v ^ (n - k) :=
  ⟨orderOf_of_exact hv2 hk hkn hl, by rw [orderOf_torusT, orderOf_of_exact hv2 hk hkn hl]⟩

/-- Every orbit of `⟨t⟩` on `Ξ` has `v^(n-k)` points. -/
theorem card_orbit_lam {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) (hkn : k < n)
    {lam : (ZMod (v ^ n))ˣ} (hl : Exact v k ((lam : ZMod (v ^ n)) - 1)) (x : Xi v n) :
    Nat.card {y : Xi v n // cyc (torusT lam) x = cyc (torusT lam) y} = v ^ (n - k) := by
  rw [← (orderOf_lam hv2 hk hkn hl).2, ← Nat.card_zpowers]
  refine Nat.card_congr ⟨fun y => ⟨x⁻¹ * y.1, QuotientGroup.eq.1 y.2⟩,
    fun z => ⟨x * z.1, QuotientGroup.eq.2 (by simp)⟩, ?_, ?_⟩
  · intro y; simp
  · intro z; simp

/-- If `c` moves the cycle of `x`, the four cycles of the quadruple of `x` are distinct. -/
theorem quad_injective_xi (hv2 : v ≠ 2) (hn : 1 ≤ n) {lam sig e : (ZMod (v ^ n))ˣ}
    (hl1 : red1 hn lam = 1) (hs1 : Dvd' v 1 ((sig : ZMod (v ^ n)) - 1)) (hs : sig ≠ 1) {x : Xi v n} (hx' : red1 hn (e * x.2) ≠ red1 hn x.1) :
    Function.Injective fun p => cyc (torusT lam) (quad (torusS sig) (swap e) x p) := by
  classical
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  have hsig1 : red1 hn sig = 1 := (red1_eq_one_iff hn sig).2 hs1
  have hsq : sig * sig ≠ 1 := fun h => hs (Units.ext (eq_one_of_sq hv2 hn hs1 (by
    rw [sq, ← Units.val_mul, h, Units.val_one])))
  -- invariants of the four cycles
  let pr : Bool → (ZMod (v ^ n))ˣ := fun q => if q then sig * sig * (x.1 * x.2) else x.1 * x.2
  let rd : Bool → (ZMod v)ˣ := fun q => if q then red1 hn (e * x.2) else red1 hn x.1
  have hpr : ∀ p, (quad (torusS sig) (swap e) x p).1 * (quad (torusS sig) (swap e) x p).2 =
      pr p.2 := by
    rintro ⟨_ | _, _ | _⟩ <;> simp only [quad, pr, swap, torusS, Prod.fst_mul,
      Prod.snd_mul, ite_true, Bool.false_eq_true, ite_false]
    · rw [mul_mul_mul_comm]
    · rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_comm]
    · rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_mul_mul_comm, mul_comm x.2]
  have hrd : ∀ p, red1 hn (quad (torusS sig) (swap e) x p).1 = rd p.1 := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [quad, rd, swap, torusS, hsig1]
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
  have e2 := prod_eq_of_cyc_eq h
  have e1 := red1_eq_of_cyc_eq hn hl1 h
  rw [hpr, hpr] at e2
  rw [hrd, hrd] at e1
  congr 1
  · cases p1 <;> cases q1 <;> simp only [rd, ite_true, Bool.false_eq_true, ite_false] at e1 ⊢
    · exact (hx' e1.symm).elim
    · exact (hx' e1).elim
  · cases p2 <;> cases q2 <;> simp only [pr, ite_true, Bool.false_eq_true, ite_false, right_eq_mul, mul_eq_right] at e2 ⊢
    · exact (hsq e2).elim
    · exact (hsq e2).elim

/-- **Lemma 12**, second part: at least `v^n / 32` orbits whose quadruples
`{O, cO, sO, csO}` consist of four orbits each and are pairwise disjoint. -/
theorem exists_quadFamily_xi {k : ℕ} (hv2 : v ≠ 2) (hk : 1 ≤ k) (hkn : k < n)
    {lam sig e : (ZMod (v ^ n))ˣ} (hl : Exact v k ((lam : ZMod (v ^ n)) - 1))
    (hs1 : Dvd' v 1 ((sig : ZMod (v ^ n)) - 1)) (hs : sig ≠ 1) :
    ∃ S : Finset (Xi v n), IsQuadFamily (torusT lam) (torusS sig) (swap e) S ∧
      v ^ n ≤ 32 * S.card := by
  classical
  have hn : 1 ≤ n := by omega
  have : NeZero (v ^ n) := ⟨pow_ne_zero _ hv.out.ne_zero⟩
  have h3 : 3 ≤ v := by have := hv.out.two_le; omega
  have hl1 : red1 hn lam = 1 := (red1_eq_one_iff hn lam).2 (hl.1.mono hk)
  let P : Finset (Xi v n) := univ.filter fun x => red1 hn (e * x.2) ≠ red1 hn x.1
  have hP4 : ∀ x ∈ P, Function.Injective fun p => cyc (torusT lam) (quad (torusS sig) (swap e) x p) :=
    fun x hx => quad_injective_xi hv2 hn hl1 hs1 hs (mem_filter.1 hx).2
  obtain ⟨S, -, hS, hcard⟩ := exists_quadFamily (torusT lam) (torusS sig) (swap e)
    (fun x y h => by simpa [swap_swap] using cyc_swap_congr (e := e) h) P hP4
  refine ⟨S, hS, ?_⟩
  -- counting `P`
  set N := Nat.card (ZMod (v ^ n))ˣ with hN
  have hNv : N = v ^ (n - 1) * (v - 1) := by
    rw [hN, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hv.out hn]
  have hker : N = (v - 1) * Nat.card (red1 (v := v) hn).ker := by
    rw [hN, Subgroup.card_eq_card_quotient_mul_card_subgroup (red1 (v := v) hn).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (red1_surjective hn)).toEquiv,
      Nat.card_eq_fintype_card (α := (ZMod v)ˣ), ZMod.card_units]
  have hkerv : Nat.card (red1 (v := v) hn).ker = v ^ (n - 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < v - 1) (by rw [← hker, hNv, mul_comm])
  let W : Finset (ZMod (v ^ n))ˣ := univ.filter fun w => red1 hn w ≠ 1
  have hW : W.card = v ^ (n - 1) * (v - 2) := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod (v ^ n))ˣ))
      fun w => red1 hn w = 1
    have h2 : (univ.filter fun w : (ZMod (v ^ n))ˣ => red1 hn w = 1).card = v ^ (n - 1) := by
      rw [← hkerv, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    rw [h2, card_univ, ← Nat.card_eq_fintype_card, ← hN, hNv] at h1
    have h4 : v - 1 = v - 2 + 1 := by omega
    rw [h4, mul_add, mul_one] at h1
    change W.card = _
    exact Nat.add_left_cancel (h1.trans (add_comm _ _))
  have hPc : P.card = N * W.card := by
    rw [hN, Nat.card_eq_fintype_card, ← card_univ, ← card_product]
    refine card_nbij' (fun x => (x.1, e * x.2 * x.1⁻¹)) (fun x => (x.1, e⁻¹ * (x.2 * x.1)))
      ?_ ?_ ?_ ?_
    · intro x hx; simpa [P, W, mul_inv_eq_one] using hx
    · intro x hx; simpa [P, W] using hx
    · intro x _; simp
    · intro x _; simp
  rw [hPc, hW, hNv, (orderOf_lam hv2 hk hkn hl).2] at hcard
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcard
  have hr : v ^ (m + 1 - k) ≤ v ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨w, hw⟩ : ∃ w, v = w + 3 := ⟨v - 3, by omega⟩
  have h5 : v ≤ 2 * ((v - 1) * (v - 2)) := by
    rw [hw, show w + 3 - 1 = w + 2 from rfl, show w + 3 - 2 = w + 1 from rfl]; nlinarith
  have hpos : 0 < v ^ m := pow_pos hv.out.pos _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc v ^ (m + 1) * v ^ m = v * (v ^ m * v ^ m) := by ring
    _ ≤ 2 * ((v - 1) * (v - 2)) * (v ^ m * v ^ m) := Nat.mul_le_mul_right _ h5
    _ = 2 * (v ^ m * (v - 1) * (v ^ m * (v - 2))) := by ring
    _ ≤ 2 * (16 * v ^ (m + 1 - k) * S.card) := Nat.mul_le_mul_left _ hcard
    _ ≤ 2 * (16 * v ^ m * S.card) := by gcongr
    _ = 32 * S.card * v ^ m := by ring

end LayerLib
