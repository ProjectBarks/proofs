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

public import SuperApproximation.SumProduct.Place
public import SuperApproximation.Bilinear.BilinearCover

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open VF (red rep)
open Calculus (Homocyclic mulBy mulBy_apply mem_mulBy_range)

/-! # Products of quotients `O / p^a O` are homocyclic -/

theorem range_mulBy_gcd {W : Type*} [AddCommGroup W] {q : ℕ} (hq : ∀ w : W, q • w = 0) (t : ℕ) :
    (mulBy W t).range = (mulBy W (Nat.gcd t q)).range := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_left t q
    refine ⟨c • w, ?_⟩
    simp only [mulBy_apply, smul_smul, ← hc]
  · rintro _ ⟨w, rfl⟩
    refine ⟨(Nat.gcdA t q) • w, ?_⟩
    have h := Nat.gcd_eq_gcd_ab t q
    have h2 : ((Nat.gcd t q : ℤ)) • w = (t : ℤ) • (Nat.gcdA t q • w) +
        Nat.gcdB t q • ((q : ℤ) • w) := by
      rw [h, add_smul, mul_smul, mul_comm (q : ℤ), mul_smul]
    rw [natCast_zsmul, natCast_zsmul, natCast_zsmul, hq, smul_zero, add_zero] at h2
    exact h2.symm

theorem prod_gcd_eq {κ : Type*} (s : Finset κ) (q : κ → ℕ)
    (hq : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j)) (t : ℕ) (ht : t ∣ ∏ i ∈ s, q i) :
    ∏ i ∈ s, Nat.gcd t (q i) = t := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa [eq_comm] using ht
  | insert i s hi ih =>
    rw [prod_insert hi] at ht ⊢
    obtain ⟨t₁, t₂, h1, h2, rfl⟩ := Nat.dvd_mul.1 ht
    have hc : ∀ j ∈ s, Nat.Coprime (q i) (q j) := fun j hj => hq i j fun e => hi (e ▸ hj)
    have c2 : Nat.Coprime t₂ (q i) :=
      Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.prod_left fun j hj => (hc j hj).symm)
    rw [Nat.Coprime.gcd_mul_right_cancel _ c2, Nat.gcd_eq_left h1]
    congr 1
    refine Eq.trans (prod_congr rfl fun j hj => ?_) (ih t₂ h2)
    rw [Nat.Coprime.gcd_mul_left_cancel _ (Nat.Coprime.coprime_dvd_left h1 (hc j hj))]

theorem card_range_pi {κ : Type*} [Fintype κ] (W : κ → Type*) [∀ i, AddCommGroup (W i)]
    (t : ℕ) : Nat.card (mulBy (∀ i, W i) t).range = ∏ i, Nat.card (mulBy (W i) t).range := by
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun v i => ⟨v.1 i, ?_⟩
      invFun := fun v => ⟨fun i => v i, ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · obtain ⟨w, hw⟩ := v.2
    exact ⟨w i, congrFun hw i⟩
  · choose w hw using fun i => (v i).2
    exact ⟨w, funext hw⟩

namespace Pl
variable (P : Pl)

theorem ex_ppow (j : ℕ) : P.V.Ex (P.e * j) ((P.p ^ j : ℕ) : P.L) := by
  have := P.V.ex_pow P.ex_p j
  push_cast; rwa [mul_comm]

theorem nsmul_Q (a t : ℕ) {x : P.L} (hx : P.V.D 0 x) :
    t • (red 0 (P.e * a : ℕ) x : P.V.Q 0 (P.e * a : ℕ)) = red 0 _ ((t : P.L) * x) := by
  rw [← VF.red_nsmul t hx, nsmul_eq_mul]

theorem torsion_Q (a : ℕ) (g : P.V.Q 0 (P.e * a : ℕ)) : (P.p ^ a) • g = 0 := by
  rw [← VF.red_rep g, P.nsmul_Q a _ (VF.rep_mem g),
    VF.red_eq_zero (P.V.mul' (k := 0) (P.V.nat _) (VF.rep_mem g) le_rfl)]
  exact P.V.mul' (P.ex_ppow a).1 (VF.rep_mem g) (by simp)

theorem card_mul_Q {a j : ℕ} (hj : j ≤ a) :
    (P.p ^ j) ^ P.d * Nat.card (mulBy (P.V.Q 0 (P.e * a : ℕ)) (P.p ^ j)).range =
      Nat.card (P.V.Q 0 (P.e * a : ℕ)) := by
  have hle : (P.e * j : ℤ) ≤ P.e * a := by gcongr
  have h0 : (0 : ℤ) ≤ P.e * j := by positivity
  have hmem : ∀ g : P.V.Q 0 (P.e * a : ℕ),
      g ∈ (mulBy (P.V.Q 0 (P.e * a : ℕ)) (P.p ^ j)).range ↔ P.V.D (P.e * j) (rep g) := fun g => by
    change (∃ w, (P.p ^ j) • w = g) ↔ _
    constructor
    · rintro ⟨w, rfl⟩
      rw [← VF.red_rep w, P.nsmul_Q a _ (VF.rep_mem w)]
      have := P.V.mul' (P.ex_ppow j).1 (VF.rep_mem w) (add_zero _).ge
      exact P.V.of_sub (P.V.mono (VF.rep_red (P.V.mono this h0)) hle) this
    · intro h
      have hx := P.ex_ppow j
      have hy : P.V.D 0 (((P.p ^ j : ℕ) : P.L)⁻¹ * rep g) :=
        P.V.mul' (P.V.ex_inv hx).1 h (by simp)
      refine ⟨red 0 _ (((P.p ^ j : ℕ) : P.L)⁻¹ * rep g), ?_⟩
      rw [P.nsmul_Q a _ hy, mul_inv_cancel_left₀ (P.V.ne_zero hx.2), VF.red_rep]
  have h4 := P.card_e a
  rw [← Nat.cast_mul] at h4
  rw [Nat.card_congr (Equiv.subtypeEquivRight hmem),
    VF.card_Q_sub (a := 0) (c := (P.e * a : ℕ)) h0 (by exact_mod_cast hle), h4]
  have := VF.card_Q_shift (V := P.V) 0 ((P.e * (a - j) : ℕ) : ℤ) (P.e * j)
  rw [add_zero, show (P.e * j : ℤ) + ((P.e * (a - j) : ℕ) : ℤ) = (P.e * a : ℕ) by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj]; ring] at this
  rw [this]
  have h3 := P.card_e (a - j)
  rw [← Nat.cast_mul] at h3
  rw [h3, ← pow_mul, ← pow_add, ← add_mul, Nat.add_sub_cancel' hj]

theorem card_mul_Q' (a t : ℕ) :
    Nat.gcd t (P.p ^ a) ^ P.d * Nat.card (mulBy (P.V.Q 0 (P.e * a : ℕ)) t).range =
      Nat.card (P.V.Q 0 (P.e * a : ℕ)) := by
  rw [range_mulBy_gcd (P.torsion_Q a)]
  obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow P.hp.out).1 (Nat.gcd_dvd_right t (P.p ^ a))
  rw [e]; exact P.card_mul_Q hj

end Pl

theorem homocyclic_prod {κ : Type*} [Fintype κ] (P : κ → Pl) (a : κ → ℕ) (d : ℕ)
    (hd : ∀ i, (P i).d = d) (hp : Function.Injective fun i => (P i).p) :
    Homocyclic (∀ i, (P i).V.Q 0 ((P i).e * a i : ℕ)) (∏ i, (P i).p ^ a i) d where
  pos := prod_pos fun i _ => pow_pos (P i).hp.out.pos _
  torsion v := funext fun i => by
    obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun i => (P i).p ^ a i) (mem_univ i)
    rw [Pi.smul_apply, hc, mul_comm _ c, mul_smul, (P i).torsion_Q, smul_zero]; rfl
  card_mul t ht := by
    rw [card_range_pi, Nat.card_pi]
    conv_lhs => enter [1]; rw [← prod_gcd_eq univ (fun i => (P i).p ^ a i)
      (fun i j h => Nat.coprime_pow_primes _ _ (P i).hp.out (P j).hp.out (hp.ne h)) t ht]
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := (P i).card_mul_Q' (a i) t
    rwa [hd i] at this

end

end SumProduct
