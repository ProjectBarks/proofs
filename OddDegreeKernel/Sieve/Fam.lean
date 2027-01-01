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

public import OddDegreeKernel.Sieve.Param
import all OddDegreeKernel.Sieve.Param

/-! The family of residue classes. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Module

noncomputable section

/-- A monic polynomial of degree `n` without term of degree `n-1`. -/
def Dep {R : Type} [CommRing R] (n : ℕ) (f : R[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ f.coeff (n - 1) = 0

theorem Dep.eq {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {f : R[X]} (h : Dep n f) :
    f = X ^ n + low (n - 1) f.coeff := by
  obtain ⟨hm, hd, h0⟩ := h
  ext i
  rw [coeff_add, coeff_X_pow, low_coeff]
  rcases lt_trichotomy i (n - 1) with hi | rfl | hi
  · rw [ite_eq_right (by omega), ite_eq_left hi, zero_add]
  · rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _), h0, add_zero]
  · rw [ite_eq_right (show ¬ i < n - 1 by omega), add_zero]
    split_ifs with e
    · rw [e, ← hd, hm.coeff_natDegree]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem sum_pow_lt {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : ∑ d ∈ Icc 1 m, p ^ d < p ^ (m + 1) := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), pow_succ p (m + 1)]
    have := Nat.mul_le_mul_left (p ^ (m + 1)) hp
    omega

/-- A depressed irreducible polynomial of odd degree `n ≥ 5` over `𝔽_p`. -/
theorem exists_inert {n : ℕ} (hn : Deg n) (p : ℕ) [hp : Fact p.Prime] :
    ∃ f : (ZMod p)[X], Dep n f ∧ Irreducible f := by
  classical
  obtain ⟨⟨r, hr⟩, h5⟩ := hn
  have hn0 : n ≠ 0 := by omega
  let K := GaloisField p n
  have : Fintype K := Fintype.ofFinite K
  have hK : finrank (ZMod p) K = n := GaloisField.finrank p hn0
  let tr := Algebra.trace (ZMod p) K
  have hker : p ^ (n - 1) ≤ (univ.filter fun x : K => tr x = 0).card := by
    have hrange : LinearMap.range tr = ⊤ := LinearMap.range_eq_top.2 (Algebra.trace_surjective _ _)
    have hdim := tr.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, finrank_self, hK] at hdim
    have hc : Fintype.card (LinearMap.ker tr) = p ^ (n - 1) := by
      rw [card_eq_pow_finrank (K := ZMod p), ZMod.card, show finrank (ZMod p) (LinearMap.ker tr) =
        n - 1 by omega]
    rw [← hc, ← Fintype.card_subtype]
    exact le_of_eq (Fintype.card_congr (Equiv.refl _))
  let B : ℕ → Finset K := fun d => ((X : K[X]) ^ p ^ d - X).roots.toFinset
  let bad := (Icc 1 (n / 3)).biUnion B
  have hbad : bad.card < p ^ (n - 1) := by
    have hp2 := hp.out.two_le
    calc bad.card ≤ ∑ d ∈ Icc 1 (n / 3), (B d).card := card_biUnion_le
      _ ≤ ∑ d ∈ Icc 1 (n / 3), p ^ d := sum_le_sum fun d hd => by
        have : 1 < p ^ d := Nat.one_lt_pow (by have := (mem_Icc.1 hd).1; omega) hp.out.one_lt
        exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (FiniteField.X_pow_card_sub_X_natDegree_eq (R := K) this).le)
      _ < p ^ (n / 3 + 1) := sum_pow_lt hp2 _
      _ ≤ _ := Nat.pow_le_pow_right hp.out.pos (by omega)
  obtain ⟨x, hx, hxb⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_le hker)
  have hint : IsIntegral (ZMod p) x := IsIntegral.of_finite _ _
  have hirr := minpoly.irreducible hint
  have hdeg : (minpoly (ZMod p) x).natDegree = n := by
    by_contra hne
    obtain ⟨m, hm⟩ := minpoly.degree_dvd hint
    rw [hK] at hm
    have hpos := minpoly.natDegree_pos hint
    have hm3 : 3 ≤ m := by
      rcases m with _ | _ | _ | m
      · omega
      · omega
      · omega
      · omega
    have hle : (minpoly (ZMod p) x).natDegree ≤ n / 3 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; exact (Nat.mul_le_mul_left _ hm3).trans hm.ge
    refine hxb (mem_biUnion.2 ⟨_, mem_Icc.2 ⟨hpos, hle⟩, ?_⟩)
    have hdv := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (k := ZMod p)).1 dvd_rfl
    obtain ⟨g, hg⟩ := hdv
    have := congrArg (aeval x) hg
    rw [map_mul, minpoly.aeval, zero_mul] at this
    simp only [map_sub, map_pow, aeval_X, Nat.card_zmod] at this
    have h1 : 1 < p ^ (minpoly (ZMod p) x).natDegree := Nat.one_lt_pow hpos.ne' hp.out.one_lt
    refine Multiset.mem_toFinset.2 ((mem_roots (FiniteField.X_pow_card_sub_X_ne_zero (R := K) h1)).2 ?_)
    simpa using this
  refine ⟨_, ⟨minpoly.monic hint, hdeg, ?_⟩, hirr⟩
  have htop : IntermediateField.adjoin (ZMod p) {x} = ⊤ :=
    (Field.primitive_element_iff_minpoly_natDegree_eq _ _).2 (hdeg.trans hK.symm)
  have h1 : finrank (IntermediateField.adjoin (ZMod p) {x}) K = 1 := by
    have := finrank_mul_finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {x}) K
    rw [IntermediateField.adjoin.finrank hint, hdeg, hK] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega) (this.trans (mul_one n).symm)
  have := (mem_filter.1 hx).2
  simp only [tr] at this
  rw [trace_eq_finrank_mul_minpoly_nextCoeff, h1, Nat.cast_one, one_mul, neg_eq_zero,
    nextCoeff_of_natDegree_pos (by omega), hdeg] at this
  exact this

/-- A depressed split polynomial. -/
theorem exists_split {n : ℕ} (hn : Deg n) (p : ℕ) [hp : Fact p.Prime] (hpn : n < p) :
    ∃ f : (ZMod p)[X], Dep n f ∧ ∃ ρ : Fin n → ZMod p, Function.Injective ρ ∧
      f = ∏ i, (X - C (ρ i)) := by
  obtain ⟨⟨r, rfl⟩, h5⟩ := hn
  let ρ : Fin (2 * r + 1) → ZMod p := fun i => ((i.1 : ℤ) - r : ℤ)
  have hinj : Function.Injective ρ := fun i j h => by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 h
    have hi := i.2; have hj := j.2
    have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  have hsum : ∑ i, ρ i = 0 := by
    have : ∑ i : Fin (2 * r + 1), ((i.1 : ℤ) - r) = 0 := by
      have h2 := sum_range_id_mul_two (2 * r + 1)
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_sum,
        Fin.sum_univ_eq_sum_range (fun i => i)]
      have : ∑ i ∈ range (2 * r + 1), i = (2 * r + 1) * r := by
        rw [Nat.add_sub_cancel] at h2; nlinarith
      rw [this]; simp
    simp only [ρ]; rw [← Int.cast_sum, this, Int.cast_zero]
  have hm : (∏ i, (X - C (ρ i))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd : (∏ i, (X - C (ρ i))).natDegree = 2 * r + 1 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
  refine ⟨_, ⟨hm, hd, ?_⟩, ρ, hinj, rfl⟩
  have hroots : (∏ i, (X - C (ρ i))).roots = univ.val.map ρ := by
    have := roots_multiset_prod_X_sub_C (univ.val.map ρ)
    rw [Multiset.map_map] at this; exact this
  have := (show (∏ i, (X - C (ρ i))).Splits from Splits.prod fun _ _ => Splits.X_sub_C _
    ).nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [nextCoeff_of_natDegree_pos (by omega), hd, hroots] at this
  rw [this, neg_eq_zero]; exact hsum

/-- The modulus of the residue classes. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

theorem rad_pos (N : ℕ) : 0 < rad N :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

theorem dvd_rad {N p : ℕ} (h : p ∈ N.primeFactors) : p ∣ rad N := dvd_prod_of_mem _ h

theorem exists_crt (N : ℕ) (f : ℕ → ℤ) : ∃ x : ℤ, ∀ p ∈ N.primeFactors, (p : ℤ) ∣ x - f p := by
  let a : ℕ → ℕ := fun p => (f p % p).toNat
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id N.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  refine ⟨k, fun p hp => ?_⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : (p : ℤ) ∣ (k : ℤ) - a p := (Nat.modEq_iff_dvd.1 (hk p hp).symm)
  have h2 : ((a p : ℕ) : ℤ) = f p % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  rw [h2] at h1
  have h3 : (p : ℤ) ∣ f p % p - f p := (Int.mod_modEq _ _).symm.dvd
  simpa using dvd_add h1 h3

/-- A modulus fitting the request and divisible by every prime below `K`. -/
theorem exists_N {n : ℕ} (R : Req n) (K : ℕ) :
    ∃ N, R.Fits N ∧ ∀ p, p.Prime → p < K → p ∣ N := by
  let S₀ : Finset ℕ := ((range K).filter Nat.Prime ∪ R.inert) \ R.Qv
  have hS₀ : ∀ p ∈ S₀, p.Prime := fun p hp => by
    rcases mem_union.1 (mem_sdiff.1 hp).1 with h | h
    exacts [(mem_filter.1 h).2, R.inert_prime p h]
  obtain ⟨M, hMdef⟩ : ∃ M, M = R.mfix * ∏ p ∈ S₀, p := ⟨_, rfl⟩
  have hM : M ≠ 0 := hMdef ▸ mul_ne_zero R.mfix_pos (prod_ne_zero_iff.2 fun p hp => (hS₀ p hp).ne_zero)
  obtain ⟨V, hVdef⟩ : ∃ V, V = (∏ v ∈ R.Qv, v) ^ R.k0 := ⟨_, rfl⟩
  have hV : V ≠ 0 := hVdef ▸ pow_ne_zero _ (prod_ne_zero_iff.2 fun v hv => (R.adm v hv).1.ne_zero)
  have hMq : ∀ v ∈ R.Qv, ¬ v ∣ M := fun v hv h => by
    obtain ⟨hvp, -, hvi⟩ := R.adm v hv
    rw [hMdef] at h
    rcases hvp.dvd_mul.1 h with h | h
    · exact R.coprime v hv h
    · obtain ⟨p, hp, hd⟩ := (hvp.prime.dvd_finsetProd_iff _).1 h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hvp (hS₀ p hp)).1 hd
      exact (mem_sdiff.1 hp).2 hv
  have hvN : ∀ v ∈ R.Qv, v ∣ M * V := fun v hv => hVdef ▸
    ((dvd_prod_of_mem (fun v => v) hv).trans (dvd_pow_self _ (by have := R.k0_pos; omega))).mul_left _
  have hSN : ∀ p ∈ S₀, p ∣ M * V := fun p hp => hMdef ▸
    ((dvd_prod_of_mem (fun v => v) hp).mul_left _).mul_right _
  refine ⟨M * V, ⟨mul_ne_zero hM hV, hMdef ▸ (dvd_mul_right _ _).mul_right _, fun p hp =>
    hSN p (mem_sdiff.2 ⟨mem_union_right _ hp, fun h => (R.adm p h).2.2 hp⟩), fun v hv => ?_⟩,
    fun p hp hpK => ?_⟩
  · obtain ⟨hvp, -⟩ := R.adm v hv
    have hrest : ¬ v ∣ ∏ w ∈ R.Qv.erase v, w := fun h => by
      obtain ⟨w, hw, hd⟩ := (hvp.prime.dvd_finsetProd_iff _).1 h
      exact (mem_erase.1 hw).1 ((Nat.prime_dvd_prime_iff_eq hvp
        (R.adm w (mem_of_mem_erase hw)).1).1 hd).symm
    have hc : ¬ v ∣ M * (∏ w ∈ R.Qv.erase v, w) ^ R.k0 := fun h =>
      (hvp.dvd_mul.1 h).elim (hMq v hv) fun h => hrest (hvp.dvd_of_dvd_pow h)
    have hNe : M * V = M * (∏ w ∈ R.Qv.erase v, w) ^ R.k0 * v ^ R.k0 := by
      rw [hVdef, ← mul_prod_erase _ (fun v => v) hv]; ring
    have hN := mul_ne_zero hM hV
    rw [hNe] at hN ⊢
    rw [Nat.factorization_mul (left_ne_zero_of_mul hN) (right_ne_zero_of_mul hN),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hc,
      Nat.factorization_pow_self hvp, zero_add]
  · by_cases hv : p ∈ R.Qv
    · exact hvN p hv
    · exact hSN p (mem_sdiff.2 ⟨mem_union_left _ (mem_filter.2 ⟨mem_range.2 hpK, hp⟩), hv⟩)

theorem mem_of_Qv {n : ℕ} {R : Req n} {N : ℕ} (hN : R.Fits N) {v : ℕ} (hv : v ∈ R.Qv) :
    v ∈ N.primeFactors :=
  Nat.mem_primeFactors.2 ⟨(R.adm v hv).1, Nat.dvd_of_factorization_pos (by
    rw [hN.2.2.2 v hv]; have := R.k0_pos; omega), hN.1⟩

/-- The family, with a base point `c₀`. Every prime below `K` divides `N`. -/
theorem exists_fam {n : ℕ} (hn : Deg n) (R : Req n) (K : ℕ) :
    ∃ (F : Fam R) (c₀ : ℕ → ℤ), (∀ p, p.Prime → p < K → p ∣ F.N) ∧
      ∀ c : ℕ → ℤ, (∀ j, (rad F.N : ℤ) ∣ c j - c₀ j) → F.Mem (gOf n F.N c) := by
  classical
  obtain ⟨N, hN, hK⟩ := exists_N R (max K (n + 1))
  have hcls : ∀ p : ℕ, ∃ f : ℤ[X], p ∈ N.primeFactors →
      Dep n (castP (ZMod p) f) ∧ (p ∉ R.Qv → InertMod p f) ∧ (p ∈ R.Qv → SplitMod n p f) :=
    fun p => by
    by_cases hp : p ∈ N.primeFactors
    · have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have lift : ∀ f : (ZMod p)[X], ∃ g : ℤ[X], castP (ZMod p) g = f := fun f =>
        map_surjective _ ZMod.intCast_surjective f
      by_cases hv : p ∈ R.Qv
      · obtain ⟨f, hf, hs⟩ := exists_split hn p (R.adm p hv).2.1
        obtain ⟨g, rfl⟩ := lift f
        exact ⟨g, fun _ => ⟨hf, fun h => absurd hv h, fun _ => hs⟩⟩
      · obtain ⟨f, hf, hs⟩ := exists_inert hn p
        obtain ⟨g, rfl⟩ := lift f
        exact ⟨g, fun _ => ⟨hf, fun _ => hs, fun h => absurd h hv⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose res hres using hcls
  choose c₀ hc₀ using fun j => exists_crt N fun p => (res p).coeff j
  refine ⟨⟨N, hN, fun p hp hpn => hK p hp (by omega), res, fun p hp => (hres p hp).2.1,
    fun v hv => (hres v (mem_of_Qv hN hv)).2.2 hv⟩, c₀, fun p hp h => hK p hp (by omega),
    fun c hc => ⟨(gOf_spec hn.1.pos N c).1, (gOf_spec hn.1.pos N c).2, fPoly_gOf_zero hn.1 N c,
      fun p hp => ?_⟩⟩
  change castP _ (gOf n N c) = castP _ (res p)
  rw [castP_gOf (Nat.dvd_of_mem_primeFactors hp), (hres p hp).1.eq hn.1.pos]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have : (p : ℤ) ∣ c j - (res p).coeff j := by
    simpa using dvd_add ((Int.natCast_dvd_natCast.2 (dvd_rad hp)).trans (hc j)) (hc₀ j p hp)
  rw [castP, coeff_map]
  exact congrArg _ ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2 this).symm

end

end CountPart.Sv
