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
public import DegreeSixKernel.CubicSupply.Ob.Dual
public import DegreeSixKernel.CubicSupply.Sup.Rts
public import DegreeSixKernel.CubicSupply.Ar.Mk
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The residue class of cubics -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup

noncomputable section
/-! ## Congruences -/

theorem cong_mono {m n : ℕ} {f g : Cub} (h : m ∣ n) (hc : f.Cong n g) : f.Cong m g :=
  ⟨(Int.natCast_dvd_natCast.2 h).trans hc.1, (Int.natCast_dvd_natCast.2 h).trans hc.2.1,
    (Int.natCast_dvd_natCast.2 h).trans hc.2.2⟩

theorem cong_refl (m : ℕ) (f : Cub) : f.Cong m f := by simp [Cub.Cong]

theorem cong_trans {m : ℕ} {f g h : Cub} (h1 : f.Cong m g) (h2 : g.Cong m h) : f.Cong m h := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using dvd_add h1.1 h2.1
  · simpa using dvd_add h1.2.1 h2.2.1
  · simpa using dvd_add h1.2.2 h2.2.2

theorem cong_cv {m : ℕ} {f g : Cub} (h : f.Cong m g) (z : ℤ) : (m : ℤ) ∣ cv f z - cv g z := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  refine ⟨-a * z ^ 2 + b * z - c, ?_⟩
  simp only [cv, cub, Int.cast_id]
  linear_combination -z ^ 2 * ha + z * hb - hc

theorem cong_nh {m : ℕ} {f g : Cub} (h : f.Cong m g) : (m : ℤ) ∣ f.nh - g.nh := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  exact ⟨a + b + c, by unfold Cub.nh; linear_combination ha + hb + hc⟩

theorem cong_dsc {m : ℕ} {f g : Cub} (h : f.Cong m g) :
    (m : ℤ) ∣ dsc (-f.a) f.b (-f.c) - dsc (-g.a) g.b (-g.c) := by
  obtain ⟨ha, hb, hc⟩ := h
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at *
  rw [cast_dsc, cast_dsc]
  push_cast; rw [ha, hb, hc]

theorem cong_zmod {p : ℕ} {f g : Cub} (h : f.Cong p g) (z : ZMod p) : cv f z = cv g z := by
  obtain ⟨ha, hb, hc⟩ := h
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at *
  simp only [cv, Int.cast_neg, ha, hb, hc]

theorem crt_cub {m n : ℕ} (h : Nat.Coprime m n) (f g : Cub) :
    ∃ r : Cub, r.Cong m f ∧ r.Cong n g := by
  have h' : IsCoprime (m : ℤ) n := Nat.isCoprime_iff_coprime.2 h
  obtain ⟨a, ha⟩ := crt h' f.a g.a
  obtain ⟨b, hb⟩ := crt h' f.b g.b
  obtain ⟨c, hc⟩ := crt h' f.c g.c
  exact ⟨⟨a, b, c⟩, ⟨ha.1, hb.1, hc.1⟩, ⟨ha.2, hb.2, hc.2⟩⟩

/-! ## The model at auxiliary primes -/

/-- The cubic with roots `x`, `y`, `z`. -/
def ofR (x y z : ℤ) : Cub := ⟨x + y + z, x * y + x * z + y * z, x * y * z⟩

theorem cv_ofR {R : Type} [CommRing R] (x y z : ℤ) (w : R) :
    cv (ofR x y z) w = (w - x) * (w - y) * (w - z) := by
  simp only [cv, ofR, cub]; push_cast; ring

theorem dsc_ofR (x y z : ℤ) :
    dsc (-(ofR x y z).a) (ofR x y z).b (-(ofR x y z).c) = ((x - y) * (x - z) * (y - z)) ^ 2 :=
  dsc_roots x y z

/-- `(z - (q - 1))(z - q)(z - 1)`. -/
def auxC (q : ℕ) : Cub := ofR ((q : ℤ) - 1) q 1

theorem auxC_c (q : ℕ) : (auxC q).c = q * ((q : ℤ) - 1) := by simp only [auxC, ofR]; ring
theorem auxC_nh (q : ℕ) : (auxC q).nh = q * (2 * ((q : ℤ) + 1)) := by
  simp only [auxC, ofR, Cub.nh]; ring

/-- Small nonzero integers are prime to `p`. -/
theorem ndvd_small {p : ℕ} {z : ℤ} (h0 : z ≠ 0) (h : |z| < p) : ¬ (p : ℤ) ∣ z :=
  fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd h)

theorem aux_facts {p e : ℕ} (hp : 7 < p) (he : 0 < e) :
    (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) ∧ ¬ (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) - 1 ∧
      ¬ (p : ℤ) ∣ 2 * (((p ^ e : ℕ) : ℤ) + 1) ∧
      ¬ (p : ℤ) ∣ dsc (-(auxC (p ^ e)).a) (auxC (p ^ e)).b (-(auxC (p ^ e)).c) := by
  have hq : (p : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ he.ne'
  have key : ∀ z : ℤ, z ≠ 0 → |z| < 8 → ¬ (p : ℤ) ∣ z := fun z h0 h =>
    ndvd_small h0 (by omega)
  have tr : ∀ x z : ℤ, (p : ℤ) ∣ x - z → z ≠ 0 → |z| < 8 → ¬ (p : ℤ) ∣ x :=
    fun x z h h0 h8 hx => key z h0 h8 (by simpa using dvd_sub hx h)
  refine ⟨hq, tr _ (-1) (by simpa using hq) (by norm_num) (by norm_num),
    tr _ 2 (by convert hq.mul_left 2 using 1; ring) (by norm_num) (by norm_num), ?_⟩
  rw [auxC, dsc_ofR]
  refine tr _ 4 ?_ (by norm_num) (by norm_num)
  obtain ⟨t, ht⟩ := hq
  rw [ht]
  exact ⟨t * (t * p - 3) * ((t * p - 2) * (t * p - 1) + 2), by ring⟩

/-! ## Cofactors -/

/-- `D` divides `x` and the quotient is prime to `R`. -/
def Exact (D R : ℕ) (x : ℤ) : Prop := ∃ y : ℤ, x = D * y ∧ IsCoprime y (R : ℤ)

theorem Exact.of_cong {D R : ℕ} {x x' : ℤ} (h : Exact D R x) (hc : (D * R : ℤ) ∣ x' - x) :
    Exact D R x' := by
  obtain ⟨y, rfl, hy⟩ := h
  obtain ⟨t, ht⟩ := hc
  exact ⟨y + R * t, by linear_combination ht, hy.add_mul_left_left t⟩

theorem Exact.one {R : ℕ} {x : ℤ} (h : IsCoprime x (R : ℤ)) : Exact 1 R x := ⟨x, by simp, h⟩

theorem coprime_prime {p : ℕ} (hp : p.Prime) {x : ℤ} (h : ¬ (p : ℤ) ∣ x) :
    IsCoprime x (p : ℤ) :=
  ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).symm

/-- Combine exactness at two coprime moduli. -/
theorem Exact.join {D R D' R' : ℕ} {x : ℤ} (h : Exact D R x) (h' : Exact D' R' x)
    (hc : IsCoprime (D : ℤ) D') (h0 : D' ≠ 0) :
    Exact (D * D') (R * R') x := by
  obtain ⟨y, hy, hyR⟩ := h
  obtain ⟨y', hy', hyR'⟩ := h'
  obtain ⟨z, hz⟩ : (D' : ℤ) ∣ y := hc.symm.dvd_of_dvd_mul_left ⟨y', hy ▸ hy'⟩
  have e : y' = D * z :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 h0) (by rw [← hy', hy, hz]; ring)
  rw [hz] at hyR; rw [e] at hyR'
  refine ⟨z, by rw [hy, hz]; push_cast; ring, ?_⟩
  rw [Nat.cast_mul]
  exact IsCoprime.mul_right hyR.of_mul_left_right
    hyR'.of_mul_left_right

/-- A residue class with prescribed exact divisors of `-c` and `nh`. -/
structure Cls where
  M : ℕ
  R : ℕ
  Dw : ℕ
  Dh : ℕ
  res : Cub
  ne : M ≠ 0 ∧ R ≠ 0 ∧ Dw ≠ 0 ∧ Dh ≠ 0
  dw : Dw * R ∣ M
  dh : Dh * R ∣ M
  supp : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ R
  ew : Exact Dw R (-res.c)
  eh : Exact Dh R res.nh

theorem Cls.ew' (C : Cls) {f : Cub} (h : f.Cong C.M C.res) : Exact C.Dw C.R (-f.c) :=
  C.ew.of_cong (by
    have := (show ((C.Dw : ℤ) * C.R) ∣ C.M by exact_mod_cast C.dw).trans h.2.2
    rw [neg_sub_neg, ← neg_sub]; exact this.neg_right)

theorem Cls.eh' (C : Cls) {f : Cub} (h : f.Cong C.M C.res) : Exact C.Dh C.R f.nh :=
  C.eh.of_cong ((show ((C.Dh : ℤ) * C.R) ∣ C.M by exact_mod_cast C.dh).trans (cong_nh h))

theorem coprime_of_supp {R M : ℕ} {y : ℤ} (hM : M ≠ 0) (hs : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ R)
    (h : IsCoprime y (R : ℤ)) : IsCoprime y (M : ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime] at *
  rw [Int.natAbs_natCast] at *
  by_contra hne
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hne
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h h1 (hs p hp h2))

theorem coprime_nat {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (a : ℤ) b :=
  Nat.isCoprime_iff_coprime.2 h

/-- Add an auxiliary prime. -/
theorem Cls.add (C : Cls) {p e : ℕ} (hp : p.Prime) (h7 : 7 < p) (he : 0 < e)
    (hM : ¬ p ∣ C.M) : ∃ C' : Cls, C'.M = C.M * p ^ (e + 1) ∧ C'.R = C.R * p ∧
      C'.Dw = C.Dw * p ^ e ∧ C'.Dh = C.Dh * p ^ e ∧ C'.res.Cong C.M C.res ∧
      C'.res.Cong (p ^ (e + 1)) (auxC (p ^ e)) := by
  obtain ⟨hM0, hR0, hw0, hh0⟩ := C.ne
  have hcop : Nat.Coprime C.M p := ((hp.coprime_iff_not_dvd).2 hM).symm
  have sub : ∀ a, a ∣ C.M → Nat.Coprime a p := fun a ha => hcop.coprime_dvd_left ha
  obtain ⟨r, hr, hr'⟩ := crt_cub (hcop.pow_right (e + 1)) C.res (auxC (p ^ e))
  obtain ⟨-, h1, h2, -⟩ := aux_facts h7 he
  have hpe : p ^ e * p ∣ p ^ (e + 1) := by rw [pow_succ]
  have hpe' : ((p ^ e : ℕ) : ℤ) * p ∣ ((p ^ (e + 1) : ℕ) : ℤ) := by exact_mod_cast hpe
  have ew : Exact (p ^ e) p (-r.c) := by
    refine Exact.of_cong (x := -(auxC (p ^ e)).c) ⟨-(((p ^ e : ℕ) : ℤ) - 1), ?_,
      (coprime_prime hp h1).neg_left⟩ ?_
    · rw [auxC_c]; ring
    · rw [neg_sub_neg, ← neg_sub]; exact (hpe'.trans hr'.2.2).neg_right
  have eh : Exact (p ^ e) p r.nh :=
    Exact.of_cong (x := (auxC (p ^ e)).nh) ⟨_, auxC_nh _, coprime_prime hp h2⟩
      (hpe'.trans (cong_nh hr'))
  have hp0 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have join : ∀ {D : ℕ} {x : ℤ}, D * C.R ∣ C.M → Exact D C.R x → Exact (p ^ e) p x →
      Exact (D * p ^ e) (C.R * p) x := fun hD a b =>
    a.join b (coprime_nat ((sub _ ((dvd_mul_right _ _).trans hD)).pow_right e))
      hp0
  have dv : ∀ {D : ℕ}, D * C.R ∣ C.M → D * p ^ e * (C.R * p) ∣ C.M * p ^ (e + 1) := fun hD => by
    rw [mul_mul_mul_comm]; exact mul_dvd_mul hD hpe
  refine ⟨⟨C.M * p ^ (e + 1), C.R * p, C.Dw * p ^ e, C.Dh * p ^ e, r,
    ⟨mul_ne_zero hM0 (pow_ne_zero _ hp.ne_zero), mul_ne_zero hR0 hp.ne_zero,
      mul_ne_zero hw0 hp0, mul_ne_zero hh0 hp0⟩, dv C.dw, dv C.dh, fun q hq hd => ?_,
    join C.dw (C.ew' hr) ew, join C.dh (C.eh' hr) eh⟩, rfl, rfl, rfl, rfl, hr, hr'⟩
  rcases hq.dvd_mul.1 hd with hd | hd
  · exact (C.supp q hq hd).mul_right _
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)]; exact dvd_mul_left _ _

theorem Cls.addMany (C : Cls) (A : Finset ℕ) (e : ℕ) (he : 0 < e)
    (hA : ∀ p ∈ A, p.Prime ∧ 7 < p ∧ ¬ p ∣ C.M) :
    ∃ C' : Cls, C.M ∣ C'.M ∧ C'.res.Cong C.M C.res ∧
      (∀ q : ℕ, q.Prime → q ∣ C'.M → q ∣ C.M ∨ q ∈ A) ∧
      ∀ p ∈ A, p ^ (e + 1) ∣ C'.M ∧ C'.res.Cong (p ^ (e + 1)) (auxC (p ^ e)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨C, dvd_rfl, cong_refl _ _, fun _ _ h => Or.inl h, by simp⟩
  | insert p A hp ih =>
    obtain ⟨C', h1, h2, h3, h4⟩ := ih fun q hq => hA q (mem_insert_of_mem hq)
    obtain ⟨hpp, h7, hM⟩ := hA p (mem_insert_self _ _)
    obtain ⟨C'', e1, -, -, -, h5, h6⟩ := C'.add hpp h7 he fun hd =>
      (h3 p hpp hd).elim hM hp
    have d1 : C'.M ∣ C''.M := e1 ▸ dvd_mul_right _ _
    refine ⟨C'', h1.trans d1, cong_trans (cong_mono h1 h5) h2, fun q hq hd => ?_,
      fun q hq => ?_⟩
    · rw [e1] at hd
      rcases hq.dvd_mul.1 hd with hd | hd
      · exact (h3 q hq hd).imp_right mem_insert_of_mem
      · rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hd)]
        exact Or.inr (mem_insert_self _ _)
    · rcases mem_insert.1 hq with rfl | hq
      · exact ⟨e1 ▸ dvd_mul_left _ _, h6⟩
      · exact ⟨(h4 q hq).1.trans d1, cong_trans (cong_mono (h4 q hq).1 h5) (h4 q hq).2⟩

end

end CubicSupply.Ob
end
