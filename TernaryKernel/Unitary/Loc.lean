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

public import TernaryKernel.Unitary.Val
public import TernaryKernel.Orbits.Loc

/-! # The unramified quadratic extension of `ℚ_v` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.U3

noncomputable section

open TernaryKernel WithZero OrbitLib
open CoreLib (QA cjQ VDeep SplitsQ)

/-- The order of an element of `ℚ_v`. -/
def od {v : Place} (x : Kv v) : ℤ := -log (Valued.v x)

variable {v : Place} {δ : ℕ}

theorem od_spec {x : Kv v} (hx : x ≠ 0) : Valued.v x = exp (-od x) := by
  rw [od, neg_neg, exp_log (by simpa using hx)]

theorem od_eq {x : Kv v} {k : ℤ} (h : Valued.v x = exp (-k)) : od x = k := by simp [od, h]

theorem vd_iff {x : Kv v} {k : ℤ} (hx : x ≠ 0) : VDeep v k x ↔ k ≤ od x := by
  rw [VDeep, od_spec hx, exp_le_exp, neg_le_neg_iff]

theorem od_mul {x y : Kv v} (hx : x ≠ 0) (hy : y ≠ 0) : od (x * y) = od x + od y :=
  od_eq (by rw [map_mul, od_spec hx, od_spec hy, neg_add, exp_add])

theorem od_unit {x : Kv v} (h : Valued.v x = 1) : od x = 0 := od_eq (by simpa using h)

/-- The hypotheses on the place. -/
class Inr (v : Place) (δ : ℕ) : Prop where
  two : v.prime ≠ 2
  ndvd : ¬ v.prime ∣ δ
  inert : ¬ SplitsQ δ v

variable [Inr v δ]

instance : Fact (∀ r : Kv v, r ^ 2 ≠ -(δ : Kv v) + 0 * r) :=
  ⟨fun r h => Inr.inert (v := v) (δ := δ) ⟨r, by rw [← sq, h]; ring⟩⟩

theorem u_two (δ : ℕ) [Inr v δ] : U0 (2 : Kv v) := valued_two (Inr.two (δ := δ))
theorem u_del : U0 (δ : Kv v) := u0_nat Inr.ndvd

theorem nq_ne {x : QA (Kv v) δ} (hx : x ≠ 0) : nq x ≠ 0 := fun h => by
  have := mul_cj x
  rw [h, sc_zero, mul_eq_zero] at this
  rcases this with h | h
  · exact hx h
  · exact hx (by rw [← cjQ_cjQ x, h, map_zero])

/-- A primitive element has unit norm. -/
theorem nq_unit {x : QA (Kv v) δ} (h0 : QDp 0 x) (h1 : ¬ QDp 1 x) : U0 (nq x) := by
  refine u0_of_not_deep h0.nq fun hn => h1 ?_
  have h2 : U0 (2 : Kv v) := (u_two δ)
  have hδ : U0 (δ : Kv v) := u_del
  by_cases hi : VDeep v 1 x.im
  · refine ⟨?_, hi⟩
    have : VDeep v 1 (x.re * x.re) := by
      have := VDeep.sub hn (VDeep.mul0 (vdeep_natCast (v := v) δ) (VDeep.mul0 h0.2 hi))
      convert this using 1; rw [nq]; ring
    by_contra hr
    have hu := u0_of_not_deep h0.1 hr
    exact (hu.mul hu).not_deep this
  · exfalso
    have hiu := u0_of_not_deep h0.2 hi
    have hne := hiu.ne
    obtain ⟨s, hs, -⟩ := exists_sqrt (c := -(δ : Kv v)) (t := x.re / x.im) hδ.neg.i0
      (I0.div h0.1 hiu) (by
        rw [← vdeep_unit_mul (hiu.mul hiu)]
        convert hn using 1
        rw [nq]; field_simp; ring) (h2.mul (by
          refine u0_of_not_deep (I0.div h0.1 hiu) fun hr => (hδ.mul (hiu.mul hiu)).not_deep ?_
          have := VDeep.sub hn (VDeep.mul0 (VDeep.mul' h0.1 h0.2) hr)
          convert this using 1
          rw [nq]; field_simp; ring))
    exact Inr.inert ⟨s, hs⟩

theorem qdp_scale (k m : ℤ) (x : QA (Kv v) δ) :
    QDp (k + m) (sc ((v.prime : Kv v) ^ k) * x) ↔ QDp m x := by
  rw [QDp, QDp, qa_re_mul, qa_im_mul]
  simp only [sc_re, sc_im, zero_mul, mul_zero, sub_zero, add_zero, vdeep_zpow_mul]

theorem exists_od {x : QA (Kv v) δ} (hx : x ≠ 0) : ∃ k : ℤ, QDp k x ∧ ¬ QDp (k + 1) x := by
  have key : ∀ {a b : Kv v}, a ≠ 0 → (∀ k, VDeep v k a → VDeep v k b) →
      ∃ k : ℤ, (VDeep v k a ∧ VDeep v k b) ∧ ¬ (VDeep v (k + 1) a ∧ VDeep v (k + 1) b) :=
    fun {a b} ha h => ⟨od a, ⟨(vd_iff ha).2 le_rfl, h _ ((vd_iff ha).2 le_rfl)⟩,
      fun h' => by have := (vd_iff ha).1 h'.1; omega⟩
  by_cases hr : x.re = 0
  · have hi : x.im ≠ 0 := fun hi => hx (QuadraticAlgebra.ext hr hi)
    obtain ⟨k, h1, h2⟩ := key (b := x.re) hi fun k _ => by rw [hr]; exact vdeep_zero k
    exact ⟨k, h1.symm, fun h => h2 h.symm⟩
  by_cases hi : x.im = 0
  · exact key hr fun k _ => by rw [hi]; exact vdeep_zero k
  rcases le_total (od x.re) (od x.im) with h | h
  · exact key hr fun k hk => (vd_iff hi).2 (((vd_iff hr).1 hk).trans h)
  · obtain ⟨k, h1, h2⟩ := key (b := x.re) hi fun k hk =>
      (vd_iff hr).2 (((vd_iff hi).1 hk).trans h)
    exact ⟨k, h1.symm, fun h => h2 h.symm⟩

/-- The order in the extension. -/
def oq (x : QA (Kv v) δ) : ℤ := od (nq x) / 2

theorem oq_spec {x : QA (Kv v) δ} (hx : x ≠ 0) :
    od (nq x) = 2 * oq x ∧ QDp (oq x) x ∧ ¬ QDp (oq x + 1) x := by
  obtain ⟨k, h0, h1⟩ := exists_od hx
  set y : QA (Kv v) δ := sc ((v.prime : Kv v) ^ (-k)) * x
  have hy0 : QDp 0 y := by
    have := (qdp_scale (-k) k x).2 h0; rwa [neg_add_cancel] at this
  have hy1 : ¬ QDp 1 y := fun h => h1 (by
    have := (qdp_scale (-k) (k + 1) x).1; rw [show -k + (k + 1) = 1 by ring] at this; exact this h)
  have hu := nq_unit hy0 hy1
  have hp : (v.prime : Kv v) ^ (-k) ≠ 0 := zpow_ne_zero _ prime_ne_zero'
  have e : od (nq x) = 2 * k := by
    have := od_unit hu
    rw [nq_mul, nq_sc, sq, od_mul (mul_ne_zero hp hp) (nq_ne hx), od_mul hp hp,
      od_eq (valued_pow_prime _)] at this
    omega
  have e' : oq x = k := by rw [oq, e]; omega
  rw [e']; exact ⟨e, h0, h1⟩

theorem qdp_iff {x : QA (Kv v) δ} (hx : x ≠ 0) (k : ℤ) : QDp k x ↔ k ≤ oq x :=
  ⟨fun h => by
    by_contra hc
    exact (oq_spec hx).2.2 (h.mono (by omega)), fun h => (oq_spec hx).2.1.mono h⟩

theorem oq_mul {x y : QA (Kv v) δ} (hx : x ≠ 0) (hy : y ≠ 0) : oq (x * y) = oq x + oq y := by
  have h1 := (oq_spec hx).1; have h2 := (oq_spec hy).1; have h3 := (oq_spec (mul_ne_zero hx hy)).1
  rw [nq_mul, od_mul (nq_ne hx) (nq_ne hy)] at h3; omega

theorem oq_of_nq {x : QA (Kv v) δ} {k : ℤ} (h : od (nq x) = 2 * k) : oq x = k := by
  rw [oq, h]; omega

theorem oq_sc {r : Kv v} (hr : r ≠ 0) : oq (sc r : QA (Kv v) δ) = od r :=
  oq_of_nq (by rw [nq_sc, sq, od_mul hr hr]; ring)

theorem sc_ne {r : Kv v} (hr : r ≠ 0) : (sc r : QA (Kv v) δ) ≠ 0 := fun h => hr (congrArg QuadraticAlgebra.re h)

/-- The generator. -/
def thq : QA (Kv v) δ := ⟨0, 1⟩

instance : QF (QA (Kv v) δ) where
  cj := cjQ
  cj_cj := cjQ_cjQ
  th := thq
  cj_th := by ext <;> simp [thq]
  th_ne h := one_ne_zero (congrArg QuadraticAlgebra.im h)
  hv := sc (1 / 2)
  two_hv := by
    rw [show (2 : QA (Kv v) δ) = sc 2 from rfl, sc_mul_sc, show (2 : Kv v) * (1 / 2) = 1 by norm_num]
    rfl

theorem oq_thq : oq (thq : QA (Kv v) δ) = 0 :=
  oq_of_nq (by rw [show nq (thq : QA (Kv v) δ) = δ by simp [nq, thq], od_unit u_del]; rfl)

theorem oq_half : oq (sc (1 / 2) : QA (Kv v) δ) = 0 := by
  have : U0 (1 / 2 : Kv v) := u0_one.div ((u_two δ))
  rw [oq_sc this.ne, od_unit this]

instance : QV (QA (Kv v) δ) where
  ord := oq
  ord_zero := by simp [oq, od, nq]
  ord_mul := oq_mul
  ord_add {x y} h := by
    by_contra hc
    push Not at hc
    have hx : QDp (oq (x + y) + 1) x := by
      by_cases hx : x = 0
      · rw [hx]; exact qdp_zero _
      · exact (qdp_iff hx _).2 (hc.1 hx)
    have hy : QDp (oq (x + y) + 1) y := by
      by_cases hy : y = 0
      · rw [hy]; exact qdp_zero _
      · exact (qdp_iff hy _).2 (hc.2 hy)
    exact (oq_spec h).2.2 (hx.add hy)
  ord_cj x := by rw [show cj x = cjQ x from rfl, oq, oq, nq_cj]
  ord_th := oq_thq
  ord_hv := oq_half
  pi := Units.mk0 (sc (v.prime : Kv v)) (sc_ne prime_ne_zero')
  cj_pi := cj_sc _
  ord_pi := (oq_sc prime_ne_zero').trans (od_eq valued_prime)

theorem dp_qdp {k : ℤ} {x : QA (Kv v) δ} : Dp k x ↔ QDp k x := by
  by_cases hx : x = 0
  · rw [hx]; exact iff_of_true (dp_zero k) (qdp_zero k)
  · rw [dp_iff hx, qdp_iff hx]; rfl

end

end ShellLib.U3
