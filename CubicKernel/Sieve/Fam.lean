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
public import CubicKernel.Interface
public import CubicKernel.Sieve.Family

@[expose] public section

/-! # The family of residue classes -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- The modulus of the residue classes. -/
def rad (N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p

theorem rad_pos (N : ℕ) : 0 < rad N :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

theorem dvd_rad {N p : ℕ} (h : p ∈ N.primeFactors) : p ∣ rad N := dvd_prod_of_mem _ h

theorem gA_mod {N p : ℕ} (h : p ∣ N) (P Q : ℤ) : ((gA N P Q : ℤ) : ZMod p) = 0 := by
  simp [gA, (ZMod.natCast_eq_zero_iff N p).2 h]

theorem gB_mod {N p : ℕ} (h : p ∣ N) (P Q : ℤ) : ((gB N P Q : ℤ) : ZMod p) = P := by
  simp [gB, (ZMod.natCast_eq_zero_iff N p).2 h]

theorem cub_mod {N p : ℕ} (h : p ∣ N) (P Q : ℤ) (z : ZMod p) :
    cub ((gA N P Q : ℤ) : ZMod p) (gB N P Q) Q z = dep (P : ZMod p) Q z := by
  rw [gA_mod h, gB_mod h]; simp [cub, dep]

theorem disc_mod {N p : ℕ} (h : p ∣ N) (P Q : ℤ) :
    CubicKernel.Core.disc3 ((gA N P Q : ℤ) : ZMod p) (gB N P Q) Q = depDisc (P : ZMod p) Q := by
  rw [gA_mod h, gB_mod h]; simp [CubicKernel.Core.disc3, depDisc]

theorem cast_eq_of_dvd {p : ℕ} {x y : ℤ} (h : (p : ℤ) ∣ x - y) : (x : ZMod p) = y :=
  ((ZMod.intCast_eq_intCast_iff_dvd_sub y x p).2 h).symm

theorem inert_congr {N p : ℕ} {P Q P' Q' : ℤ} (hP : (p : ℤ) ∣ P - P') (hQ : (p : ℤ) ∣ Q - Q')
    (h : InertMod p (gA N P' Q') (gB N P' Q') Q') : InertMod p (gA N P Q) (gB N P Q) Q := by
  unfold InertMod gA gB at *
  push_cast at *
  rwa [cast_eq_of_dvd hP, cast_eq_of_dvd hQ]

theorem split_congr {N p : ℕ} {P Q P' Q' : ℤ} (hP : (p : ℤ) ∣ P - P') (hQ : (p : ℤ) ∣ Q - Q')
    (h : SplitMod p (gA N P' Q') (gB N P' Q') Q') : SplitMod p (gA N P Q) (gB N P Q) Q := by
  unfold SplitMod gA gB at *
  push_cast at *
  rwa [cast_eq_of_dvd hP, cast_eq_of_dvd hQ]

theorem disc_congr {N p : ℕ} {P Q P' Q' : ℤ} (hP : (p : ℤ) ∣ P - P') (hQ : (p : ℤ) ∣ Q - Q') :
    CubicKernel.Core.disc3 ((gA N P Q : ℤ) : ZMod p) (gB N P Q) Q =
      CubicKernel.Core.disc3 ((gA N P' Q' : ℤ) : ZMod p) (gB N P' Q') Q' := by
  unfold gA gB
  push_cast
  rw [cast_eq_of_dvd hP, cast_eq_of_dvd hQ]

/-- A common representative of the residue classes. -/
theorem exists_crt {R : Req} (F : Fam R) : ∃ P₀ Q₀ : ℤ, F.Mem P₀ Q₀ := by
  have key : ∀ f : ℕ → ℤ, ∃ x : ℤ, ∀ p ∈ F.N.primeFactors, (p : ℤ) ∣ x - f p := fun f => by
    let a : ℕ → ℕ := fun p => (f p % p).toNat
    obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id F.N.primeFactors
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
  obtain ⟨P₀, hP⟩ := key fun p => (F.res p).1
  obtain ⟨Q₀, hQ⟩ := key fun p => (F.res p).2
  exact ⟨P₀, Q₀, fun p hp => ⟨hP p hp, hQ p hp⟩⟩

theorem mem_add {R : Req} {F : Fam R} {P₀ Q₀ : ℤ} (h : F.Mem P₀ Q₀) (i j : ℤ) :
    F.Mem (P₀ + rad F.N * i) (Q₀ + rad F.N * j) := fun p hp => by
  have hd : (p : ℤ) ∣ rad F.N := Int.natCast_dvd_natCast.2 (dvd_rad hp)
  constructor
  · convert dvd_add (h p hp).1 (hd.mul_right i) using 1; ring
  · convert dvd_add (h p hp).2 (hd.mul_right j) using 1; ring

/-- The class chosen at `p`. -/
def cls (R : Req) (q₀ p : ℕ) : ℤ × ℤ :=
  if hp : p.Prime then
    haveI : Fact p.Prime := ⟨hp⟩
    if p ∈ R.Qv then (-7, 6)
    else if h : p = q₀ ∧ 5 ≤ p then
      let c := Classical.choose_spec (exists_mixed_class (p := p) h.2)
      ((Classical.choose (exists_mixed_class (p := p) h.2)).val,
        (Classical.choose c).val)
    else
      ((Classical.choose (exists_irreducible_class (p := p))).val,
        (Classical.choose (Classical.choose_spec (exists_irreducible_class (p := p)))).val)
  else (0, 0)

theorem cls_split {R : Req} {q₀ p : ℕ} (hp : p.Prime) (hv : p ∈ R.Qv) :
    cls R q₀ p = (-7, 6) := by
  simp [cls, hp, hv]

theorem cls_mixed {R : Req} {p : ℕ} [hp : Fact p.Prime] (hv : p ∉ R.Qv) (h5 : 5 ≤ p) :
    (∃! z : ZMod p, dep ((cls R p p).1 : ZMod p) (cls R p p).2 z = 0) ∧
      depDisc ((cls R p p).1 : ZMod p) (cls R p p).2 ≠ 0 := by
  obtain ⟨e, he, hq, hd⟩ := Classical.choose_spec
    (Classical.choose_spec (exists_mixed_class (p := p) h5))
  simp only [cls, hp.out, ↓reduceDIte, hv, ↓reduceIte, h5, and_self, Int.cast_natCast,
    ZMod.natCast_zmod_val]
  refine ⟨⟨1, by simp [he], fun z hz => ?_⟩, hd⟩
  dsimp only at hz
  rw [he] at hz
  exact sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_right (hq z))

theorem cls_inert {R : Req} {q₀ p : ℕ} [hp : Fact p.Prime] (hv : p ∉ R.Qv) (hq : p ≠ q₀) :
    (∀ z : ZMod p, dep ((cls R q₀ p).1 : ZMod p) (cls R q₀ p).2 z ≠ 0) ∧
      depDisc ((cls R q₀ p).1 : ZMod p) (cls R q₀ p).2 ≠ 0 := by
  have := Classical.choose_spec
    (Classical.choose_spec (exists_irreducible_class (p := p)))
  simpa [cls, hp.out, hv, hq] using this

theorem split_of_cls {N p : ℕ} [Fact p.Prime] (h : p ∣ N) (h7 : 7 ≤ p) :
    SplitMod p (gA N (-7) 6) (gB N (-7) 6) 6 ∧
      CubicKernel.Core.disc3 ((gA N (-7) 6 : ℤ) : ZMod p) (gB N (-7) 6) ((6 : ℤ) : ZMod p) ≠ 0 := by
  obtain ⟨hf, hd, h1, h2, h3⟩ := split_class (p := p) h7
  refine ⟨⟨1, 2, -3, h1, h2, h3, ?_⟩, ?_⟩
  · simp only [cub_mod h]; push_cast; simp [hf]
  · rw [disc_mod h]; push_cast; exact hd

/-- The family, with every prime below `K` dividing `N`. -/
theorem exists_fam (R : Req) (K : ℕ) (hK : 3 ≤ K) :
    ∃ F : Fam R, ∀ p, p.Prime → p < K → p ∣ F.N := by
  classical
  let S₀ : Finset ℕ := ((range K).filter Nat.Prime ∪ R.inert) \ R.Qv
  have hS₀ : ∀ p ∈ S₀, p.Prime := fun p hp => by
    rcases mem_union.1 (mem_sdiff.1 hp).1 with h | h
    exacts [(mem_filter.1 h).2, R.inert_prime p h]
  let M : ℕ := R.mfix * ∏ p ∈ S₀, p
  have hM : M ≠ 0 := mul_ne_zero R.mfix_pos (prod_ne_zero_iff.2 fun p hp => (hS₀ p hp).ne_zero)
  obtain ⟨q₀, hq₀, hq⟩ := Nat.exists_infinite_primes (M + R.Qv.sup id + 5)
  have hqM : ¬ q₀ ∣ M := fun h => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h; omega
  have hqv : q₀ ∉ R.Qv := fun h => by have : q₀ ≤ R.Qv.sup id := le_sup (f := id) h; omega
  have h5 : 5 ≤ q₀ := by omega
  let V : ℕ := (∏ v ∈ R.Qv, v) ^ R.k0
  have hV : V ≠ 0 := pow_ne_zero _ (prod_ne_zero_iff.2 fun v hv => (R.adm v hv).1.ne_zero)
  let N : ℕ := M * q₀ * V
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero hM hq.ne_zero) hV
  have hMq : ∀ v ∈ R.Qv, ¬ v ∣ M * q₀ := fun v hv h => by
    obtain ⟨hvp, -, hvi⟩ := R.adm v hv
    rcases hvp.dvd_mul.1 h with h | h
    · rcases hvp.dvd_mul.1 h with h | h
      · exact R.coprime v hv h
      · obtain ⟨p, hp, hd⟩ := (hvp.prime.dvd_finsetProd_iff _).1 h
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hvp (hS₀ p hp)).1 hd
        exact (mem_sdiff.1 hp).2 hv
    · exact hqv ((Nat.prime_dvd_prime_iff_eq hvp hq).1 h ▸ hv)
  have hvN : ∀ v ∈ R.Qv, v ∣ N := fun v hv =>
    ((dvd_prod_of_mem (fun v => v) hv).trans (dvd_pow_self _ (by have := R.k0_pos; omega))).mul_left _
  have hSN : ∀ p ∈ S₀, p ∣ N := fun p hp =>
    (((dvd_prod_of_mem (fun v => v) hp).mul_left _).mul_right _).mul_right _
  have hiN : ∀ p ∈ R.inert, p ∣ N := fun p hp =>
    hSN p (mem_sdiff.2 ⟨mem_union_right _ hp, fun h => (R.adm p h).2.2 hp⟩)
  have hqN : q₀ ∣ N := (dvd_mul_left _ _).mul_right _
  have h2v : 2 ∉ R.Qv := fun h => by have := (R.adm 2 h).2.1; omega
  have h2N : 2 ∣ N := hSN 2 (mem_sdiff.2 ⟨mem_union_left _ (mem_filter.2
    ⟨mem_range.2 (by omega), Nat.prime_two⟩), h2v⟩)
  have hmem : ∀ p, p.Prime → p ∣ N → p ∈ N.primeFactors := fun p hp h =>
    Nat.mem_primeFactors.2 ⟨hp, h, hN⟩
  have : Fact q₀.Prime := ⟨hq⟩
  refine ⟨⟨N, ⟨hN, ((dvd_mul_right _ _).mul_right _).mul_right _, hiN, fun v hv => ?_⟩,
    cls R q₀, fun p hp => ?_, fun p hp => ?_, fun v hv => ?_, ⟨2, hmem 2 Nat.prime_two h2N, ?_⟩,
    ⟨q₀, hmem q₀ hq hqN, ?_⟩⟩, fun p hp hpK => ?_⟩
  · obtain ⟨hvp, -⟩ := R.adm v hv
    have hrest : ¬ v ∣ ∏ w ∈ R.Qv.erase v, w := fun h => by
      obtain ⟨w, hw, hd⟩ := (hvp.prime.dvd_finsetProd_iff _).1 h
      exact (mem_erase.1 hw).1 ((Nat.prime_dvd_prime_iff_eq hvp
        (R.adm w (mem_of_mem_erase hw)).1).1 hd).symm
    have hVe : V = v ^ R.k0 * (∏ w ∈ R.Qv.erase v, w) ^ R.k0 := by
      simp only [V]; rw [← mul_pow, mul_prod_erase _ (fun v => v) hv]
    have hc : ¬ v ∣ M * q₀ * (∏ w ∈ R.Qv.erase v, w) ^ R.k0 := fun h =>
      (hvp.dvd_mul.1 h).elim (hMq v hv) fun h => hrest (hvp.dvd_of_dvd_pow h)
    have hNe : N = M * q₀ * (∏ w ∈ R.Qv.erase v, w) ^ R.k0 * v ^ R.k0 := by
      simp only [N]; rw [hVe]; ring
    rw [hNe] at hN ⊢
    rw [Nat.factorization_mul (left_ne_zero_of_mul hN) (right_ne_zero_of_mul hN),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hc,
      Nat.factorization_pow_self hvp, zero_add]
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    by_cases hv : p ∈ R.Qv
    · rw [cls_split hpp hv]; exact (split_of_cls hd (R.adm p hv).2.1).2
    rw [disc_mod hd]
    by_cases e : p = q₀
    · subst e; exact (cls_mixed hv h5).2
    · exact (cls_inert hv e).2
  · have : Fact p.Prime := ⟨R.inert_prime p hp⟩
    have hne : p ≠ q₀ := fun e => hqM ((dvd_prod_of_mem (fun v => v)
      (mem_sdiff.2 ⟨mem_union_right _ hp, fun h => (R.adm p h).2.2 hp⟩ : p ∈ S₀)).mul_left _ |>
      fun h => e ▸ h)
    intro z
    rw [cub_mod (hiN p hp)]
    exact (cls_inert (fun h => (R.adm p h).2.2 hp) hne).1 z
  · have : Fact v.Prime := ⟨(R.adm v hv).1⟩
    rw [cls_split (R.adm v hv).1 hv]; exact (split_of_cls (hvN v hv) (R.adm v hv).2.1).1
  · intro z
    rw [cub_mod h2N]
    exact (cls_inert h2v (by omega)).1 z
  · simp only [cub_mod hqN]
    exact (cls_mixed hqv h5).1
  · by_cases hv : p ∈ R.Qv
    · exact hvN p hv
    · exact hSN p (mem_sdiff.2 ⟨mem_union_left _ (mem_filter.2 ⟨mem_range.2 hpK, hp⟩), hv⟩)

end

end CubicKernel.Arith.Sv
