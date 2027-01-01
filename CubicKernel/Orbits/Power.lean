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
public import CubicKernel.Embed.Poly

@[expose] public section

/-! # A fixed odd power of every unit of a monogenic cubic order is congruent to an integer
modulo `m`, when every prime dividing `m` is inert -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.OR

open Polynomial CubicKernel.Layers.EM

/-- `x` is congruent to an integer modulo `m`. -/
def NearInt {R : Type} [CommRing R] (m : ℕ) (x : R) : Prop := ∃ (r : ℤ) (y : R), x = r + m * y

section Gen

variable {R : Type} [CommRing R]

theorem nearInt_one (x : R) : NearInt 1 x := ⟨0, x, by simp⟩

theorem NearInt.mul {m : ℕ} {x y : R} (hx : NearInt m x) (hy : NearInt m y) :
    NearInt m (x * y) := by
  obtain ⟨r, a, rfl⟩ := hx
  obtain ⟨s, b, rfl⟩ := hy
  exact ⟨r * s, r * b + s * a + m * a * b, by push_cast; ring⟩

theorem NearInt.pow {m : ℕ} {x : R} (hx : NearInt m x) (n : ℕ) : NearInt m (x ^ n) := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem NearInt.of_dvd {m n : ℕ} {x : R} (hx : NearInt n x) (h : m ∣ n) : NearInt m x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨r, y, rfl⟩ := hx
  exact ⟨r, k * y, by push_cast; ring⟩

theorem NearInt.crt {m n : ℕ} {x : R} (hc : Nat.Coprime m n) (hm : NearInt m x)
    (hn : NearInt n x) : NearInt (m * n) x := by
  obtain ⟨r, a, ha⟩ := hm
  obtain ⟨s, b, hb⟩ := hn
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h : (α : R) * m + β * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hαβ
  refine ⟨α * m * s + β * n * r, α * b + β * a, ?_⟩
  push_cast
  linear_combination (-x) * h + (α : R) * m * hb + (β : R) * n * ha

theorem add_pow_expand (r t : R) (n : ℕ) :
    ∃ z : R, (r + t) ^ (n + 1) = r ^ (n + 1) + (n + 1) * r ^ n * t + t ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨z * (r + t) + (n + 1) * r ^ n, by rw [pow_succ, hz]; push_cast; ring⟩

theorem NearInt.lift {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) {x : R} (hx : NearInt (p ^ k) x) :
    NearInt (p ^ (k + 1)) (x ^ p) := by
  obtain ⟨r, y, rfl⟩ := hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne_zero
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  obtain ⟨z, hz⟩ := add_pow_expand (r : R) (((p ^ (i + 1) : ℕ) : R) * y) n
  have hn' : (n : R) + 1 = p := by rw [hn]; push_cast; rfl
  rw [hn', ← hn] at hz
  refine ⟨r ^ p, (r : R) ^ n * y + (p : R) ^ i * y ^ 2 * z, ?_⟩
  rw [hz]; push_cast; ring

theorem NearInt.lift_pow {p : ℕ} (hp : p.Prime) {x : R} (hx : NearInt p x) (k : ℕ) :
    NearInt (p ^ (k + 1)) (x ^ p ^ k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ p k, pow_mul]; exact ih.lift hp k.succ_ne_zero

end Gen

/-- In a field with `p³` elements, `(p²+p+1)`-th powers lie in the prime field. -/
theorem exists_intCast_pow {F : Type} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime]
    [CharP F p] (hF : Fintype.card F = p ^ 3) (x : F) :
    ∃ r : ℤ, x ^ (p ^ 2 + p + 1) = r := by
  classical
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp2 := hp.out.two_le
  have hn : 0 < p - 1 := by omega
  set y := x ^ (p ^ 2 + p + 1)
  have hy : y ^ (p - 1) = 1 := by
    rw [← pow_mul, show (p ^ 2 + p + 1) * (p - 1) = Fintype.card F - 1 by
      rw [hF]; zify [hp.out.one_le, Nat.one_le_pow 3 p hp.out.pos]; ring]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  let ι := ZMod.castHom (dvd_refl p) F
  let S : Finset F := (nthRootsFinset (p - 1) (1 : ZMod p)).image ι
  have hsub : S ⊆ nthRootsFinset (p - 1) (1 : F) := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [mem_nthRootsFinset hn] at hw ⊢
    rw [← map_pow, hw, map_one]
  have hS : S.card = p - 1 := by
    rw [Finset.card_image_of_injective _ ι.injective]
    have : nthRootsFinset (p - 1) (1 : ZMod p) = Finset.univ.erase 0 := by
      ext w
      rw [mem_nthRootsFinset hn]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h h0 ↦ ?_, ZMod.pow_card_sub_one_eq_one⟩
      rw [h0, zero_pow hn.ne'] at h; exact zero_ne_one h
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hle : (nthRootsFinset (p - 1) (1 : F)).card ≤ S.card := by
    rw [hS]; exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have : y ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hsub hle]; exact (mem_nthRootsFinset hn _).2 hy
  obtain ⟨w, -, hw⟩ := Finset.mem_image.1 this
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective w
  exact ⟨r, by rw [← hw, map_intCast]⟩

section Res

variable {R : Type} [CommRing R] {a b c : ℤ} {u : R}

/-- Modulo an inert prime, the `(p²+p+1)`-th power is congruent to an integer. -/
theorem nearInt_pow_res {p : ℕ} (hp : p.Prime) (hin : ∀ z : ZMod p, ev a b c z ≠ 0)
    (hu : ev a b c u = 0) (hgen : ∀ y : R, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2)
    (hnt : ¬ (p : R) ∣ 1) (x : R) : NearInt p (x ^ (p ^ 2 + p + 1)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible (pol a b c : (ZMod p)[X])) := ⟨pol_irr hin⟩
  let I : Ideal R := Ideal.span {(p : R)}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hq : ∀ y, q y = 0 ↔ (p : R) ∣ y := fun y ↦ by
    rw [Ideal.Quotient.eq_zero_iff_dvd]
  have : Nontrivial (R ⧸ I) := ⟨⟨1, 0, fun h ↦ hnt ((hq 1).1 (by rw [map_one, h]))⟩⟩
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast q]; exact (hq _).2 dvd_rfl)

  let F := AdjoinRoot (pol a b c : (ZMod p)[X])
  let pb := AdjoinRoot.powerBasis (pol_monic a b c (R := ZMod p)).ne_zero
  have : Module.Finite (ZMod p) F := pb.finite
  have : Finite F := Module.finite_of_finite (ZMod p)
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = p ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim, pol_natDegree]
  let ι : ZMod p →+* R ⧸ I := ZMod.castHom (dvd_refl p) _
  let φ : F →+* R ⧸ I := AdjoinRoot.lift ι (q u) (by
    have := map_ev (a := a) (b := b) (c := c) q u
    rw [hu, map_zero] at this
    rw [← eval_map, map_pol, eval_pol]; exact this.symm)
  have hφ : φ (AdjoinRoot.root _) = q u := AdjoinRoot.lift_root _
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨i, j, k, rfl⟩ := hgen y
    let θ : F := AdjoinRoot.root _
    exact ⟨(i : F) + j * θ + k * θ ^ 2, by
      simp only [θ, map_add, map_mul, map_pow, map_intCast, hφ]; rfl⟩

  obtain
 ⟨z, hz⟩ := hsurj (q x)
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  obtain ⟨r, hr⟩ := exists_intCast_pow hF z
  obtain ⟨y, hy⟩ := (hq (x ^ (p ^ 2 + p + 1) - r)).1 (by
    rw [map_sub, map_pow, ← hz, ← map_pow, hr, map_intCast, map_intCast, sub_self])
  exact ⟨r, y, by rw [← hy]; ring⟩

/-- For each odd `m` there is a fixed odd exponent `e` such that `x ^ e` is congruent to an
integer modulo `m` in every monogenic cubic order in which the primes of `m` are inert. -/
theorem exists_odd_exponent (m : ℕ) (hm : Odd m) : ∃ e : ℕ, Odd e ∧
    ∀ {R : Type} [CommRing R] (a b c : ℤ) (u : R),
      (∀ p ∈ m.primeFactors, ∀ z : ZMod p, ev a b c z ≠ 0) → ev a b c u = 0 →
      (∀ y : R, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2) →
      (∀ p ∈ m.primeFactors, ¬ (p : R) ∣ 1) → ∀ x : R, NearInt m (x ^ e) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => exact ⟨1, odd_one, fun _ _ _ _ _ _ _ _ _ ↦ nearInt_one _⟩
  | prime_pow p k hp hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    have hpo : Odd p := (Nat.odd_mul.1 (by rwa [pow_succ] at hm)).2
    have hmem : p ∈ (p ^ (k + 1)).primeFactors := Nat.mem_primeFactors.2 ⟨hp, dvd_pow_self p k.succ_ne_zero, pow_ne_zero _ hp.ne_zero⟩

    refine ⟨(p ^ 2 + p + 1) * p ^ k, Odd.mul ?_ hpo.pow, ?_⟩
    · exact (hpo.pow.add_odd hpo).add_one
    · intro R _ a b c u hin hu hgen hnt x
      rw [pow_mul]
      exact (nearInt_pow_res hp (hin p hmem) hu hgen (hnt p hmem) x).lift_pow hp k
  | coprime m n _ _ hc ihm ihn =>
    obtain ⟨hm, hn⟩ := Nat.odd_mul.1 hm
    obtain ⟨e, he, He⟩ := ihm hm
    obtain ⟨f, hf, Hf⟩ := ihn hn
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    refine ⟨e * f, he.mul hf, fun a b c u hin hu hgen hnt x ↦ NearInt.crt hc ?_ ?_⟩
    · have hs := Nat.primeFactors_mono (dvd_mul_right m n) (mul_ne_zero hm0 hn0)
      rw [pow_mul]
      exact (He a b c u (fun p h ↦ hin p (hs h)) hu hgen (fun p h ↦ hnt p (hs h)) x).pow f
    · have hs := Nat.primeFactors_mono (dvd_mul_left n m) (mul_ne_zero hm0 hn0)
      rw [mul_comm e, pow_mul]
      exact (Hf a b c u (fun p h ↦ hin p (hs h)) hu hgen (fun p h ↦ hnt p (hs h)) x).pow e

end Res

end CubicKernel.Layers.OR
