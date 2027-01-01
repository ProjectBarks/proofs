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

public import FunctionFieldKernel.Algebra.Api
public import FunctionFieldKernel.Defs.InfNorm

/-!
# Instances over every rational function field

For a nonsquare constant `c`, the algebra `(T² + c, ϖ)` ramifies at `T` and splits at `∞`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace WitnessProofs

open KernelCore

noncomputable section

section Build

variable {k : Type} [Field k] [FFld k] {v : Place k}

open KernelCore.Algebra (emb unif pi val_pi pi_ne_zero Splits norm_int_eq_one)

theorem sq_ne_pi (z : Kv v) : Valued.v z ^ 2 ≠ Valued.v (pi v) := by
  intro h
  rw [val_pi] at h
  by_cases hz : Valued.v z = 0
  · rw [hz, zero_pow two_ne_zero] at h; exact WithZero.exp_ne_zero h.symm
  rw [← WithZero.exp_log hz, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
  simp at h; omega

/-- At an odd place, `(a, π)` ramifies when `a` is a nonsquare unit. -/
theorem not_splits_pi (h2 : ‖(2 : Kv v)‖ = 1) {a : Kv v} (ha : ‖a‖ = 1)
    (hsq : ∀ z : Kv v, z ^ 2 ≠ a) : ¬ Splits a (pi v) := by
  rintro ⟨x, y, h⟩
  have ha' : Valued.v a = 1 := le_antisymm (KernelCore.Algebra.nle_one_iff.1 ha.le)
    (not_lt.1 fun h' => (KernelCore.Algebra.nlt_one_iff.2 h').ne ha)
  have hay : Valued.v (a * y ^ 2) = Valued.v y ^ 2 := by rw [map_mul, ha', one_mul, map_pow]
  have hxx : Valued.v (x ^ 2) = Valued.v x ^ 2 := map_pow _ _ _
  have hval := congrArg (Valued.v : Valuation (Kv v) _) h
  rcases lt_trichotomy (Valued.v x) (Valued.v y) with hlt | heq | hgt
  · rw [Valuation.map_sub_eq_of_lt_right _ (by
      rw [hay, hxx]; exact pow_lt_pow_left₀ hlt zero_le two_ne_zero), hay] at hval
    exact sq_ne_pi y hval
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at heq
      subst heq
      exact pi_ne_zero v (by simpa using h.symm)
    have hy2 : Valued.v y ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hy)
    have hx1 : ‖x / y‖ = 1 := by
      have : Valued.v (x / y) = 1 := by rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hy)]
      exact le_antisymm (KernelCore.Algebra.nle_one_iff.2 this.le)
        (not_lt.1 fun h' => (KernelCore.Algebra.nlt_one_iff.1 h').ne this)
    have e : x ^ 2 - a * y ^ 2 = ((x / y) ^ 2 - a) * y ^ 2 := by field_simp
    have hle : ‖(x / y) ^ 2 - a‖ ≤ 1 :=
      KernelCore.Algebra.nsub_le_of (by rw [norm_pow, hx1, one_pow]) ha.le
    rcases hle.lt_or_eq with hlt | heq'
    · obtain ⟨z, hz⟩ := KernelCore.Algebra.exists_sqrt (c := a) (x₀ := x / y)
        (by rwa [norm_mul, h2, hx1, one_mul, one_pow])
      exact hsq z hz
    · have : Valued.v ((x / y) ^ 2 - a) = 1 := le_antisymm (KernelCore.Algebra.nle_one_iff.1 hle)
        (not_lt.1 fun h' => (KernelCore.Algebra.nlt_one_iff.2 h').ne heq')
      rw [e, map_mul, this, one_mul, map_pow] at hval
      exact sq_ne_pi y hval
  · rw [Valuation.map_sub_eq_of_lt_left _ (by
      rw [hay, hxx]; exact pow_lt_pow_left₀ hgt zero_le two_ne_zero), hxx] at hval
    exact sq_ne_pi x hval

theorem exists_split (Q : Alg) (T : Finset (Place Q.k)) : ∃ v, v ∉ T ∧ ¬ Q.Ram v := by
  classical
  have hR : {v : Place Q.k | Q.Ram v}.Finite := KernelCore.Algebra.finiteRam Q
  obtain ⟨v, hv, -⟩ := KernelCore.Algebra.exists_odd_notMem (T ∪ hR.toFinset)
  exact ⟨v, fun h => hv (Finset.mem_union_left _ h),
    fun h => hv (Finset.mem_union_right _ (hR.mem_toFinset.2 h))⟩

end Build

section Rat

variable {k : Type} [Field k] [FFld k] [RatF k]

open KernelCore.Algebra (emb unif pi pi_ne_zero Splits norm_int_eq_one)

/-- The map `F[T] → k`. -/
abbrev pk : Polynomial (Fq k) →+* k :=
  (algebraMap (OInt k) k).comp (RatF.poly (k := k)).toRingHom

theorem prime_ofPoly_X : Prime (ofPoly X : OInt k) :=
  (MulEquiv.prime_iff (RatF.poly (k := k))).2 prime_X

variable (k) in
/-- The place `T`. -/
def placeX : Place k :=
  ⟨Ideal.span {(ofPoly X : OInt k)}, (Ideal.span_singleton_prime prime_ofPoly_X.ne_zero).2
    prime_ofPoly_X, by simpa using prime_ofPoly_X.ne_zero⟩

theorem mem_placeX {f : Polynomial (Fq k)} :
    (ofPoly f : OInt k) ∈ (placeX k).asIdeal ↔ f.coeff 0 = 0 := by
  change (ofPoly f : OInt k) ∈ Ideal.span {(ofPoly X : OInt k)} ↔ _
  rw [Ideal.mem_span_singleton, ← X_dvd_iff]; exact map_dvd_iff RatF.poly

theorem vinf_const {c : Fq k} (hc : c ≠ 0) : vinf k (pk (C c)) = 1 := by
  have := vinf_ofPoly (k := k) (C_ne_zero.2 hc)
  rwa [natDegree_C, Nat.cast_zero, WithZero.exp_zero] at this

theorem norm_two_inf : ‖(2 : Kinf k)‖ = 1 := by
  have h2 : (2 : Fq k) ≠ 0 := Ring.two_ne_zero FFld.odd
  have := vinf_const (k := k) h2
  rw [map_ofNat, map_ofNat] at this
  rw [← map_ofNat (toInf k) 2]
  exact le_antisymm (norm_toInf_le_one_iff.2 this.le)
    (not_lt.1 fun h => (norm_toInf_lt_one_iff.1 h).ne this)

/-- `T² + c` is a square at `∞`. -/
theorem exists_sqrt_inf {c : Fq k} (hc : c ≠ 0) :
    ∃ z : Kinf k, z ^ 2 = toInf k (pk (X ^ 2 + C c)) := by
  have ht : toInf k (tvar k) ≠ 0 := (_root_.map_ne_zero _).2 tvar_ne_zero
  have hc1 : ‖toInf k (pk (C c))‖ = 1 := le_antisymm (norm_toInf_le_one_iff.2 (vinf_const hc).le)
    (not_lt.1 fun h => (norm_toInf_lt_one_iff.1 h).ne (vinf_const hc))
  have h4 : ‖(4 : Kinf k)‖ = 1 := by
    rw [show (4 : Kinf k) = 2 * 2 by norm_num, norm_mul, norm_two_inf, one_mul]
  obtain ⟨z, hz⟩ := KernelCore.Algebra.exists_sqrt_of_near_one
    (c := 1 + toInf k (pk (C c)) / toInf k (tvar k) ^ 2) (by
      rw [add_sub_cancel_left, h4, norm_div, hc1, norm_pow, div_lt_one (by positivity)]
      exact one_lt_pow₀ one_lt_norm_tvar two_ne_zero)
  refine ⟨toInf k (tvar k) * z, ?_⟩
  rw [mul_pow, hz, map_add, map_pow, map_add, map_pow]
  change _ = toInf k (tvar k) ^ 2 + _
  field_simp

variable (k) in
/-- A division algebra over `k` that splits at `∞`. -/
theorem exists_alg : ∃ (a b : k) (h : Aniso a b),
    ¬ (Alg.RamInf { k := k, a := a, b := b, aniso := h }) := by
  let _ : Fintype (Fq k) := Fintype.ofFinite _
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := Fq k) FFld.odd
  have hc0 : c ≠ 0 := by rintro rfl; exact hc ⟨0, by simp⟩
  set v := placeX k
  set f : Polynomial (Fq k) := X ^ 2 + C c with hf
  have hf0 : f.coeff 0 = c := by simp [hf]
  have hfv : (ofPoly f : OInt k) ∉ v.asIdeal := fun h => hc0 (hf0 ▸ mem_placeX.1 h)
  have ha : (pk f : k) ≠ 0 := KernelCore.Algebra.int_ne_zero (x := ofPoly f) fun h => hfv (h ▸ zero_mem _)
  have hb : (unif v : k) ≠ 0 := fun h => pi_ne_zero v (by rw [pi, h, map_zero])
  have h2 := KernelCore.Algebra.two_notMem v
  have hram : ¬ Splits (emb v (pk f)) (pi v) := by
    refine not_splits_pi (by rw [← KernelCore.Algebra.emb_two v]; exact norm_int_eq_one h2)
      (norm_int_eq_one hfv) fun z hz => hc ?_
    obtain ⟨y, hy⟩ := (KernelCore.Algebra.isSquare_emb_iff h2 hfv).1 ⟨z, hz⟩
    obtain ⟨g, rfl⟩ : ∃ g, ofPoly g = y := ⟨_, ofPoly_toPoly y⟩
    have : (ofPoly (g ^ 2 - f) : OInt k) ∈ v.asIdeal := by
      simpa [ofPoly] using hy
    rw [mem_placeX, coeff_sub, sub_eq_zero, hf0, sq, mul_coeff_zero] at this
    exact ⟨_, this.symm⟩
  refine ⟨pk f, unif v, (KernelCore.Algebra.aniso_iff ha hb).2 fun h =>
    hram (KernelCore.Algebra.splits_map _ h), fun hr => ?_⟩
  obtain ⟨z, hz⟩ := exists_sqrt_inf hc0
  exact (KernelCore.Algebra.aniso_iff ((_root_.map_ne_zero _).2 ha) ((_root_.map_ne_zero _).2 hb)).1 hr
    (KernelCore.Algebra.splits_of_sq_left ((_root_.map_ne_zero _).2 ha) hz)

end Rat

theorem instances : Instances := fun k _ _ _ n hn => by
  classical
  obtain ⟨a, b, h, hi⟩ := exists_alg k
  let Q : Alg := { k := k, a := a, b := b, aniso := h }
  obtain ⟨O, hO⟩ := KernelCore.Algebra.existsMaxOrder Q
  obtain ⟨v, -, hv⟩ := exists_split Q ∅
  rcases hn with rfl | rfl
  · exact ⟨a, b, h, O, hO, {v}, Finset.card_singleton v, hi, Finset.singleton_nonempty v,
      fun u hu => by rwa [Finset.mem_singleton.1 hu]⟩
  · obtain ⟨w, hw, hw'⟩ := exists_split Q {v}
    refine ⟨a, b, h, O, hO, {v, w}, Finset.card_pair fun e => hw (by simp [e]), hi,
      Finset.insert_nonempty _ _, fun u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hv
    · rwa [Finset.mem_singleton.1 hu]

end

end WitnessProofs
