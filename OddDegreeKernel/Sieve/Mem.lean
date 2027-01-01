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

public import OddDegreeKernel.Sieve.Tail
public import OddDegreeKernel.Sieve.Fam
import all OddDegreeKernel.Sieve.Tail
import all OddDegreeKernel.Sieve.Fam

/-! The trichotomy for polynomials of the family. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Module NumberField

noncomputable section

variable {n : ℕ} {R : Req n} (F : Fam R) {g : ℤ[X]}

theorem irr_of_mem (hn : Deg n) (hm : F.Mem g) : Irreducible (castP ℚ g) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h5 := hn.2
  have h2 : 2 ∈ F.N.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, F.small 2 Nat.prime_two (by omega), F.fits.1⟩
  refine irrQ hm.1 (p := 2) ?_
  rw [InertMod, hm.2.2.2 2 h2]
  exact F.inert 2 h2 fun h => by have := (R.adm 2 h).2.1; omega

theorem not_dvd_of_def (hm : F.Mem g) {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (h : Def p d g) :
    ¬ p ∣ F.N := fun hdv => by
  have hp : p ∈ F.N.primeFactors := Nat.mem_primeFactors.2 ⟨Fact.out, hdv, F.fits.1⟩
  obtain ⟨h, k, r, hh, rfl, hk, hdeg, hf, -⟩ := h
  have e := castP_def hf
  rw [hm.2.2.2 p hp] at e
  have hh' : (castP (ZMod p) h).Monic := hh.map _
  have hhd : (castP (ZMod p) h).natDegree = h.natDegree := hh.natDegree_map _
  have hnu : ¬ IsUnit (castP (ZMod p) h) := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu; omega
  by_cases hq : p ∈ R.Qv
  · obtain ⟨ρ, hρ, hs⟩ := F.split p hq
    rw [e] at hs
    have hsq : Squarefree (castP (ZMod p) h ^ 2 * castP (ZMod p) k) :=
      hs ▸ (separable_prod_X_sub_C_iff.2 hρ).squarefree
    exact hnu (hsq _ ⟨_, by rw [sq]⟩)
  · have hirr : Irreducible (castP (ZMod p) (F.res p)) := F.inert p hp hq
    rw [e, sq, mul_assoc] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact hnu hu
    · exact hnu (isUnit_of_mul_isUnit_left hu)

/-- An isomorphism between two fields cut out by `g`. -/
theorem nonempty_equiv {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    {u : 𝓞 L} {u' : 𝓞 L'} (hg : g.Monic) (hd : g.natDegree = n) (hi : Irreducible (castP ℚ g))
    (hL : IsField L n g u) (hL' : IsField L' n g u') : Nonempty (L ≃ₐ[ℚ] L') := by
  obtain ⟨φ, -⟩ := exists_emb hg hd hi hL (root_coe hg hd hi hL')
  obtain ⟨ψ, -⟩ := exists_emb hg hd hi hL' (root_coe hg hd hi hL)
  exact ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective₂ φ ψ).1⟩

/-- The threshold for the prime factors of the index. -/
def thr (n : ℕ) (X : ℝ) : ℝ := X ^ ((n : ℝ) - 11 / 10)

theorem pow_le_prod {a : ℝ} (ha : 0 ≤ a) (l : List ℕ) (h : ∀ p ∈ l, a ≤ p) :
    a ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, List.prod_cons, pow_succ', Nat.cast_mul]
    exact mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq])) (by positivity)
      (by positivity)

/-- Either `g` is a member, or it is deficient at a prime below the threshold, or its field
has small discriminant. -/
theorem member_or (hn : Deg n) {η X Y : ℝ} (hX : 1 ≤ X) (hm : F.Mem g)
    (hreg : InRegion n η X (fPoly F.N g)) (A : Loc n F.N X g)
    (hY : (4 * n : ℝ) ^ (n * (n - 1)) * X ^ (n * (n - 1)) ≤ (thr n X ^ rk n) ^ 2 * Y) :
    Member R η F.N X g ∨
      (∃ q d, q.Prime ∧ ¬ q ∣ F.N ∧ (q : ℝ) ≤ thr n X ∧ 1 ≤ d ∧ d + d ≤ n ∧
        Def q d (fPoly F.N g)) ∨ Small n F.N X Y g := by
  have hN := F.fits.1
  have hX0 : 0 < X := by linarith
  have h5 := hn.2
  have hrk : 2 ≤ rk n := by unfold rk; omega
  obtain ⟨hg, hd, -, hres⟩ := id hm
  have hi := irr_of_mem F hn hm
  obtain ⟨hnf, u₀, hL₀⟩ := exists_field hg hd hi (aeval_ofReal (A.z_root hN ⟨0, by omega⟩))
  by_cases hall : ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField L n g u →
      (idx u).primeFactorsList.length ≤ rk n - 1 ∧ ∀ p ∈ (idx u).primeFactors, thr n X < p
  · left
    refine ⟨hg, hd, hreg, fun p hp hq => ?_, fun v hv => ?_, ⟨_, _, hnf, u₀, hL₀⟩,
      fun L _ _ u hL => ⟨totallyReal hg hd hi hL A hN hX0, (hall L u hL).1, fun p hp => ?_⟩⟩
    · rw [InertMod, hres p hp]; exact F.inert p hp hq
    · rw [SplitMod, hres v (mem_of_Qv F.fits hv)]; exact F.split v hv
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have : Fact p.Prime := ⟨hpp⟩
      obtain ⟨d, hd1, -, hD⟩ := def_of_dvd hg hd hi hL (Nat.dvd_of_mem_primeFactors hp)
      have hnd := not_dvd_of_def F hm hd1 hD
      exact ⟨not_le.1 fun h => hnd (F.small p hpp h), hnd, (hall L u hL).2 p hp⟩
  right
  push Not at hall
  obtain ⟨L, _, _, u, hL, hbad⟩ := hall
  have hidx := idx_pos hg hd hi hL
  by_cases hsm : ∃ p ∈ (idx u).primeFactors, (p : ℝ) ≤ thr n X
  · obtain ⟨p, hp, hpt⟩ := hsm
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨d, hd1, hd2, hD⟩ := def_of_dvd hg hd hi hL (Nat.dvd_of_mem_primeFactors hp)
    exact Or.inl ⟨p, d, hpp, not_dvd_of_def F hm hd1 hD, hpt, hd1, hd2, hD.toF⟩
  push Not at hsm
  right
  have hlen : rk n ≤ (idx u).primeFactorsList.length := by
    by_contra h
    obtain ⟨p, hp, hpt⟩ := hbad (by omega)
    exact (hsm p hp).not_ge hpt
  have ht0 : 0 < thr n X := Real.rpow_pos_of_pos hX0 _
  have ht1 : 1 ≤ thr n X := Real.one_le_rpow hX (by
    have : (5 : ℝ) ≤ n := by exact_mod_cast h5
    linarith)
  have hbig : thr n X ^ rk n ≤ idx u := by
    refine (pow_le_pow_right₀ ht1 hlen).trans ?_
    have := pow_le_prod ht0.le (idx u).primeFactorsList fun p hp =>
      (hsm p (Nat.mem_primeFactors_iff_mem_primeFactorsList.2 hp)).le
    rwa [Nat.prod_primeFactorsList hidx.ne'] at this
  have hdisc := (discr_le hg hd hi hL A hN hX0 (by omega) hX).trans hY
  have hpos : 0 < (thr n X ^ rk n) ^ 2 := by positivity
  have hD : (discr L : ℝ) ≤ Y := (le_abs_self _).trans (le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbig 2)
      (abs_nonneg _)).trans hdisc) hpos)
  obtain ⟨φ⟩ := nonempty_equiv hg hd hi hL hL₀
  refine ⟨⟨hg, hd, hi, ⟨A⟩⟩, _, hnf, u₀, hL₀, totallyReal hg hd hi hL₀ A hN hX0, ?_⟩
  rwa [← discr_eq_discr_of_algEquiv L φ]

end

end CountPart.Sv
