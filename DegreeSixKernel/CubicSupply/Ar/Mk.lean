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
public import DegreeSixKernel.CubicSupply.Ar.Tail
public import DegreeSixKernel.CubicSupply.Sv.Main
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The refined residue class attached to a request -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ar

open Finset KernelCore CubicSupply.Sv

/-- The cubic with coefficients `t`. -/
def toCub (t : ℤ × ℤ × ℤ) : Cub := ⟨t.1, t.2.1, t.2.2⟩

theorem crt {m n : ℤ} (h : IsCoprime m n) (x y : ℤ) : ∃ z : ℤ, m ∣ z - x ∧ n ∣ z - y := by
  obtain ⟨s, t, hst⟩ := h
  exact ⟨x * t * n + y * s * m, ⟨s * (y - x), by linear_combination x * hst⟩,
    ⟨t * (x - y), by linear_combination y * hst⟩⟩

theorem coprime_of_dvd {x y m : ℤ} (h : m ∣ x - y) (hy : IsCoprime y m) : IsCoprime x m := by
  obtain ⟨k, hk⟩ := h
  rw [show x = y + m * k by linear_combination hk]
  exact hy.add_mul_left_left k

/-- A natural representative. -/
theorem exists_nat {m : ℕ} (hm : 0 < m) (x : ℤ) : ∃ n : ℕ, (m : ℤ) ∣ (n : ℤ) - x := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine ⟨(x % m).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')]
  exact ⟨-(x / m), by linear_combination Int.emod_add_mul_ediv x m⟩

/-- The second coefficient of the local model `z³ + β z + 1`. -/
def beta (p : ℕ) : ℤ := if p = 31 then -1 else 1

theorem beta_coprime (p : ℕ) (m : ℤ) : IsCoprime (beta p) m := by
  unfold beta; split_ifs
  · exact isCoprime_one_left.neg_left
  · exact isCoprime_one_left

theorem not_def_model {p : ℕ} (hp : p.Prime) {A B C : ℤ} (hA : (p : ℤ) ∣ A)
    (hB : (p : ℤ) ∣ B - beta p) (hC : (p : ℤ) ∣ C + 1) : ¬ Def p (-A) B (-C) := by
  intro h
  have hd := h.dvd_dsc
  have hA' : (A : ZMod p) = 0 := zmod_zero.2 hA
  have hB' : (B : ZMod p) = beta p := sub_eq_zero.1 (by rw [← Int.cast_sub]; exact zmod_zero.2 hB)
  have hC' : (C : ZMod p) = -1 := eq_neg_of_add_eq_zero_left (by exact_mod_cast zmod_zero.2 hC)
  have hd' : ((dsc (-A) B (-C) : ℤ) : ZMod p) = 0 := zmod_zero.2 hd
  rw [cast_dsc] at hd'
  push_cast at hd'
  rw [hA', hB', hC'] at hd'
  unfold beta at hd'
  split_ifs at hd' with h31
  · subst h31
    revert hd'; unfold dsc; decide
  · have : (p : ℤ) ∣ 31 := by
      rw [← zmod_zero]; unfold dsc at hd'; push_cast at hd' ⊢; linear_combination -hd'
    exact h31 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (by exact_mod_cast this))

/-- The primes below `K₀` outside `Mf`. -/
def extra (R : Req) : Finset ℕ := ((range K₀).filter Nat.Prime).filter fun p => ¬ p ∣ R.Mf

/-- The product of the extra primes. -/
def Nof (R : Req) : ℕ := ∏ p ∈ extra R, p

theorem mem_extra {R : Req} {p : ℕ} : p ∈ extra R ↔ p < K₀ ∧ p.Prime ∧ ¬ p ∣ R.Mf := by
  simp [extra, and_assoc]

theorem Nof_pos (R : Req) : 0 < Nof R := prod_pos fun _ h => (mem_extra.1 h).2.1.pos

theorem coprime_Nof {R : Req} {m : ℕ} (h : ∀ p, p.Prime → p ∣ m → p ∣ R.Mf) :
    m.Coprime (Nof R) :=
  Nat.Coprime.prod_right fun p hp =>
    ((mem_extra.1 hp).2.1.coprime_iff_not_dvd.2 fun hd =>
      (mem_extra.1 hp).2.2 (h p (mem_extra.1 hp).2.1 hd)).symm

/-- A unit modulo `N` congruent to `beta p` at each extra prime. -/
theorem exists_eps (R : Req) : ∃ ε : ℤ, IsCoprime ε (Nof R) ∧
    ∀ p ∈ extra R, (p : ℤ) ∣ ε - beta p := by
  have key : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∃ ε : ℤ, IsCoprime ε ((∏ p ∈ S, p : ℕ) : ℤ) ∧ ∀ p ∈ S, (p : ℤ) ∣ ε - beta p := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simpa using isCoprime_one_right, by simp⟩
    | insert q S hq ih =>
      intro hS
      obtain ⟨ε, hε, h⟩ := ih fun p hp => hS p (mem_insert_of_mem hp)
      have hq' := hS q (mem_insert_self _ _)
      have hc : (∏ p ∈ S, p).Coprime q := Nat.Coprime.prod_left fun p hp =>
        (Nat.coprime_primes (hS p (mem_insert_of_mem hp)) hq').2 fun e => hq (e ▸ hp)
      obtain ⟨z, hz1, hz2⟩ := crt (Nat.isCoprime_iff_coprime.2 hc) ε (beta q)
      refine ⟨z, ?_, fun p hp => ?_⟩
      · rw [prod_insert hq, Nat.cast_mul]
        exact (coprime_of_dvd hz2 (beta_coprime q _)).mul_right (coprime_of_dvd hz1 hε)
      · rcases mem_insert.1 hp with rfl | hp
        · exact hz2
        · have := dvd_add ((Int.natCast_dvd_natCast.2 (dvd_prod_of_mem id hp)).trans hz1) (h p hp)
          rwa [sub_add_sub_cancel] at this
  exact key _ fun p hp => (mem_extra.1 hp).2.1

/-- The refined class of a request. -/
theorem exists_cls (R : Req) : ∃ F : Cls, F.Dw = R.Dw ∧ F.Dh = R.Dh ∧
    (∀ p, p.Prime → (p ∣ F.M ↔ p ∣ R.Mf * Nof R)) ∧
    ∀ s, F.Mem s → (toCub (F.coef s)).Cong R.Mf R.res ∧
      ∀ p ∈ extra R, ¬ Def p (-(F.coef s).1) (F.coef s).2.1 (-(F.coef s).2.2) := by
  obtain ⟨hMf, hDw, hDh, -⟩ := R.pos
  have hMf' := Nat.pos_of_ne_zero hMf
  have hDw' := Nat.pos_of_ne_zero hDw
  have hDh' := Nat.pos_of_ne_zero hDh
  have hN := Nof_pos R
  have sw : ∀ p, p.Prime → p ∣ R.Dw → p ∣ R.Mf := fun p hp h =>
    R.supp p hp ((h.mul_right _).mul_right _)
  have sh : ∀ p, p.Prime → p ∣ R.Dh → p ∣ R.Mf := fun p hp h =>
    R.supp p hp ((h.mul_left _).mul_right _)
  have sprod : ∀ {x y : ℕ}, (∀ p, p.Prime → p ∣ x → p ∣ R.Mf) →
      (∀ p, p.Prime → p ∣ y → p ∣ R.Mf) → ∀ p, p.Prime → p ∣ x * y → p ∣ R.Mf :=
    fun hx hy p hp h => ((Nat.Prime.dvd_mul hp).1 h).elim (hx p hp) (hy p hp)
  have sM : ∀ p, p.Prime → p ∣ R.Mf → p ∣ R.Mf := fun _ _ h => h
  obtain ⟨m₁, m₂, e₁, e₂, c₁, c₂⟩ := R.cofac R.res ⟨by simp, by simp, by simp⟩
  obtain ⟨ε, hε, hεp⟩ := exists_eps R
  -- one cofactor
  have side : ∀ (D E : ℕ) (m ε : ℤ), 0 < D → 0 < E → (∀ p, p.Prime → p ∣ D → p ∣ R.Mf) →
      (∀ p, p.Prime → p ∣ E → p ∣ R.Mf) → IsCoprime m R.Mf → IsCoprime ε (Nof R) →
      ∃ n : ℕ, n.Coprime (R.Mf * E * Nof R) ∧ (R.Mf : ℤ) ∣ n - m ∧
        (Nof R : ℤ) ∣ D * n - ε := by
    intro D E m ε hD hE sD sE hm hε
    obtain ⟨i, j, hij⟩ := Nat.isCoprime_iff_coprime.2 (coprime_Nof sD)
    have cDE := coprime_Nof (sprod sM sE)
    obtain ⟨z, hz1, hz2⟩ := crt (Nat.isCoprime_iff_coprime.2 cDE) m (i * ε)
    push_cast at hz1
    have hpos : 0 < R.Mf * E * Nof R := by positivity
    obtain ⟨n, hn⟩ := exists_nat hpos z
    push_cast at hn
    have n1 : (R.Mf : ℤ) ∣ n - m := by
      have := dvd_add (((dvd_mul_right _ _).mul_right _).trans hn) ((dvd_mul_right _ _).trans hz1)
      rwa [sub_add_sub_cancel] at this
    have n2 : (Nof R : ℤ) ∣ D * n - ε := by
      have h3 := dvd_add ((dvd_mul_left _ _).trans hn) hz2
      rw [sub_add_sub_cancel] at h3
      obtain ⟨k, hk⟩ := h3
      exact ⟨D * k - j * ε, by linear_combination (D : ℤ) * hk + ε * hij⟩
    refine ⟨n, Nat.coprime_of_dvd fun p hp hpn hpq => ?_, n1, n2⟩
    have hpn' : (p : ℤ) ∣ n := Int.natCast_dvd_natCast.2 hpn
    have hpu : ¬ IsUnit (p : ℤ) := (Nat.prime_iff_prime_int.1 hp).not_isUnit
    rcases (Nat.Prime.dvd_mul hp).1 hpq with h | h
    · exact hpu ((coprime_of_dvd n1 hm).isUnit_of_dvd' hpn'
        (Int.natCast_dvd_natCast.2 (sprod sM sE p hp h)))
    · exact hpu ((coprime_of_dvd n2 hε).isUnit_of_dvd' (hpn'.mul_left _)
        (Int.natCast_dvd_natCast.2 h))
  obtain ⟨n0, cn, hn1, hn2⟩ := side R.Dw R.Dh m₂ 1 hDw' hDh' sw sh c₂ isCoprime_one_left
  obtain ⟨m0, cm, hm1, hm2⟩ := side R.Dh R.Dw m₁ ε hDh' hDw' sh sw c₁ hε
  have cM := coprime_Nof (sprod (sprod sM sw) sh)
  obtain ⟨z, hz1, hz2⟩ := crt (Nat.isCoprime_iff_coprime.2 cM) R.res.a 0
  have hpos : 0 < R.Mf * R.Dw * R.Dh * Nof R := by positivity
  obtain ⟨a0, ha⟩ := exists_nat hpos z
  push_cast at ha hz1
  rw [sub_zero] at hz2
  have ha1 : (R.Mf : ℤ) ∣ a0 - R.res.a := by
    have := dvd_add ((((dvd_mul_right _ _).mul_right _).mul_right _).trans ha)
      (((dvd_mul_right _ _).mul_right _).trans hz1)
    rwa [sub_add_sub_cancel] at this
  have ha2 : (Nof R : ℤ) ∣ a0 := by
    rw [← sub_add_cancel (a0 : ℤ) z]; exact dvd_add ((dvd_mul_left _ _).trans ha) hz2
  have supp : ∀ p, p.Prime → (p ∣ R.Dw * (R.Mf * R.Dh * Nof R) ↔ p ∣ R.Mf * Nof R) :=
    fun p hp => by
      simp only [Nat.Prime.dvd_mul hp]
      constructor
      · rintro (h | (h | h) | h)
        exacts [Or.inl (sw p hp h), Or.inl h, Or.inl (sh p hp h), Or.inr h]
      · rintro (h | h)
        exacts [Or.inr (Or.inl (Or.inl h)), Or.inr (Or.inr h)]
  let F : Cls :=
    { Dw := R.Dw, qw := R.Mf * R.Dh * Nof R, Dh := R.Dh, qh := R.Mf * R.Dw * Nof R,
      a0 := a0, n0 := n0, m0 := m0, pos := by positivity, eq := by ring,
      supp := fun p hp h => by
        rcases (Nat.Prime.dvd_mul hp).1 ((supp p hp).1 h) with h | h
        · exact ⟨(h.mul_right _).mul_right _, (h.mul_right _).mul_right _⟩
        · exact ⟨h.mul_left _, h.mul_left _⟩,
      copn := cn, copm := cm }
  refine ⟨F, rfl, rfl, supp, fun s hs => ?_⟩
  obtain ⟨g1, g2, g3⟩ := Cls.Mem.congr F hs
  have dM : (R.Mf : ℤ) ∣ F.M := Int.natCast_dvd_natCast.2
    (((dvd_mul_right R.Mf R.Dh).mul_right (Nof R)).mul_left R.Dw)
  have dN : (Nof R : ℤ) ∣ F.M := Int.natCast_dvd_natCast.2
    ((dvd_mul_left (Nof R) (R.Mf * R.Dh)).mul_left R.Dw)
  have tr : ∀ {d x y z : ℤ}, d ∣ x - y → d ∣ y - z → d ∣ x - z := fun h1 h2 => by
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  constructor
  · have A1 := tr (dM.trans g1) ha1
    have C1 : (R.Mf : ℤ) ∣ F.cC s.2.1 - R.res.c := by
      refine tr (dM.trans g3) ?_
      convert (dvd_neg.2 (hn1.mul_left (R.Dw : ℤ))) using 1
      change -((R.Dw * n0 : ℕ) : ℤ) - _ = _
      push_cast; linear_combination e₂
    refine ⟨A1, ?_, C1⟩
    change (R.Mf : ℤ) ∣ F.cB s.1 s.2.1 s.2.2 - R.res.b
    refine tr (dM.trans g2) ?_
    have C0 : (R.Mf : ℤ) ∣ F.cC n0 - R.res.c := by
      convert (dvd_neg.2 (hn1.mul_left (R.Dw : ℤ))) using 1
      change -((R.Dw * n0 : ℕ) : ℤ) - _ = _
      push_cast; linear_combination e₂
    convert dvd_sub (dvd_sub (hm1.mul_left (R.Dh : ℤ)) ha1) C0 using 1
    change ((R.Dh * m0 : ℕ) : ℤ) - 1 - a0 - F.cC n0 - _ = _
    unfold Cub.nh at e₁
    push_cast; linear_combination -e₁
  · intro p hp
    have dp : (p : ℤ) ∣ Nof R := Int.natCast_dvd_natCast.2 (dvd_prod_of_mem id hp)
    have A2 : (p : ℤ) ∣ s.1 := by
      rw [← sub_add_cancel (s.1 : ℤ) a0]; exact dvd_add ((dp.trans dN).trans g1) (dp.trans ha2)
    have C2 : (p : ℤ) ∣ F.cC s.2.1 + 1 := by
      have := dvd_sub ((dp.trans dN).trans g3) (dp.trans hn2)
      rwa [show F.cC s.2.1 + 1 = F.cC s.2.1 - F.cC F.n0 - (R.Dw * n0 - 1) by
        change _ = _ - -((R.Dw * n0 : ℕ) : ℤ) - _; push_cast; ring]
    refine not_def_model (mem_extra.1 hp).2.1 A2 ?_ C2
    change (p : ℤ) ∣ F.cB s.1 s.2.1 s.2.2 - _
    have := dvd_sub (dvd_sub (tr (dp.trans hm2) (hεp p hp)) A2) C2
    have hnh := F.nh s.1 s.2.1 s.2.2
    change _ = ((R.Dh * s.2.2 : ℕ) : ℤ) at hnh
    have k2 : (p : ℤ) ∣ R.Dh * ((s.2.2 : ℤ) - m0) :=
      ((dp.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left (Nof R) (R.Mf * R.Dw)))).trans
        (Nat.modEq_iff_dvd.1 hs.2.2.2.2.symm)).mul_left _
    push_cast at hnh
    rw [show F.cB s.1 s.2.1 s.2.2 - beta p = R.Dh * m0 - beta p - s.1 - (F.cC s.2.1 + 1) +
      R.Dh * ((s.2.2 : ℤ) - m0) by linear_combination hnh]
    exact dvd_add this k2

end CubicSupply.Ar
end
