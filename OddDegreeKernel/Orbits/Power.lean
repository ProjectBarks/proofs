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

public import OddDegreeKernel.Prelude

/-! # A fixed odd power of every unit of a monogenic order of odd degree is congruent to an integer
modulo `m`, when every prime dividing `m` is inert -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open Polynomial Finset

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

/-- `1 + p + ⋯ + p^(n-1)`. -/
def gsum (p n : ℕ) : ℕ := ∑ i ∈ range n, p ^ i

theorem gsum_pos {p n : ℕ} (hn : 0 < n) : 0 < gsum p n :=
  sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, mem_range.2 hn, by simp⟩

theorem odd_gsum {p n : ℕ} (hp : Odd p) (hn : Odd n) : Odd (gsum p n) := by
  have : ∀ k, Odd (gsum p k) ↔ Odd k := fun k ↦ by
    induction k with
    | zero => simp [gsum]
    | succ k ih =>
      rw [gsum, sum_range_succ, ← gsum, Nat.odd_add, Nat.odd_add_one, ih]
      simp [Nat.not_even_iff_odd.2 (hp.pow (n := k))]
  exact (this n).2 hn

/-- In a field with `p^n` elements, `(1 + p + ⋯ + p^(n-1))`-th powers lie in the prime field. -/
theorem exists_intCast_pow {F : Type} [Field F] [Fintype F] {p n : ℕ} [hp : Fact p.Prime]
    [CharP F p] (hn0 : 0 < n) (hF : Fintype.card F = p ^ n) (x : F) :
    ∃ r : ℤ, x ^ gsum p n = r := by
  classical
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx, (gsum_pos hn0).ne']⟩
  have hp2 := hp.out.two_le
  have hn : 0 < p - 1 := by omega
  set y := x ^ gsum p n
  have hy : y ^ (p - 1) = 1 := by
    rw [← pow_mul, show gsum p n * (p - 1) = Fintype.card F - 1 by
      rw [hF]; exact geom_sum_mul_of_one_le hp.out.one_le n]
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

theorem map_eval₂_int {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A) (q : ℤ[X]) :
    f (q.eval₂ (Int.castRingHom A) x) = q.eval₂ (Int.castRingHom B) (f x) := by
  rw [hom_eval₂, RingHom.ext_int (f.comp (Int.castRingHom A)) (Int.castRingHom B)]

/-- Modulo an inert prime, the `(1 + p + ⋯ + p^(n-1))`-th power is congruent to an integer. -/
theorem nearInt_pow_res {g : ℤ[X]} (hg : g.Monic) {p : ℕ} (hp : p.Prime)
    (hin : Irreducible (g.map (Int.castRingHom (ZMod p)))) (q : ℤ[X]) :
    NearInt p (AdjoinRoot.mk g q ^ gsum p g.natDegree) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible (g.map (Int.castRingHom (ZMod p)))) := ⟨hin⟩
  have hn0 : 0 < g.natDegree := hg.natDegree_map (Int.castRingHom (ZMod p)) ▸ hin.natDegree_pos
  let F := AdjoinRoot (g.map (Int.castRingHom (ZMod p)))
  let pb := AdjoinRoot.powerBasis hin.ne_zero
  have : Module.Finite (ZMod p) F := pb.finite
  have : Finite F := Module.finite_of_finite (ZMod p)
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = p ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, pb.finrank,
      AdjoinRoot.powerBasis_dim, hg.natDegree_map]
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  let θ : F := AdjoinRoot.root _
  obtain ⟨r, hr⟩ := exists_intCast_pow hn0 hF (q.eval₂ (Int.castRingHom F) θ)
  have hθ : g.eval₂ (Int.castRingHom F) θ = 0 := by
    have := AdjoinRoot.eval₂_root (g.map (Int.castRingHom (ZMod p)))
    rwa [eval₂_map, RingHom.ext_int ((AdjoinRoot.of _).comp _)] at this
  have h0 : (q ^ gsum p g.natDegree - C r).eval₂ (Int.castRingHom F) θ = 0 := by
    rw [eval₂_sub, eval₂_pow, hr, eval₂_C]; simp
  set h := (q ^ gsum p g.natDegree - C r) %ₘ g with hh
  have h1 : h.eval₂ (Int.castRingHom F) θ = 0 := by
    have := congrArg (eval₂ (Int.castRingHom F) θ) (modByMonic_add_div (q ^ gsum p g.natDegree - C r) g)
    rwa [eval₂_add, eval₂_mul, hθ, zero_mul, add_zero, h0] at this
  have h2 : h.map (Int.castRingHom (ZMod p)) = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (p := g.map (Int.castRingHom (ZMod p))) ?_ ?_
    · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map,
        RingHom.ext_int ((algebraMap (ZMod p) F).comp _)]
      exact h1
    · rw [hh, map_modByMonic _ hg]
      exact degree_modByMonic_lt _ (hg.map _)
  have h3 : C (p : ℤ) ∣ h := (C_dvd_iff_dvd_coeff _ _).2 fun i ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using congrArg (fun q ↦ q.coeff i) h2
  obtain ⟨h', hh'⟩ := h3
  have h4 : AdjoinRoot.mk g (q ^ gsum p g.natDegree - C r) = AdjoinRoot.mk g h := by
    rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
    exact ⟨(q ^ gsum p g.natDegree - C r) /ₘ g, by
      rw [hh]; linear_combination -(modByMonic_add_div (q ^ gsum p g.natDegree - C r) g)⟩
  rw [hh', map_sub, map_pow, map_mul, sub_eq_iff_eq_add'] at h4
  refine ⟨r, AdjoinRoot.mk g h', ?_⟩
  simpa using h4

/-- For each odd `m` there is a fixed odd exponent `e` such that `x ^ e` is congruent to an
integer modulo `m` in `ℤ[X]/(g)` whenever the primes of `m` are inert. -/
theorem exists_odd_exponent {n : ℕ} (hn : Odd n) (m : ℕ) (hm : Odd m) : ∃ e : ℕ, Odd e ∧
    ∀ g : ℤ[X], g.Monic → g.natDegree = n →
      (∀ p ∈ m.primeFactors, Irreducible (g.map (Int.castRingHom (ZMod p)))) →
      ∀ q : ℤ[X], NearInt m (AdjoinRoot.mk g q ^ e) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hm
  | one => exact ⟨1, odd_one, fun _ _ _ _ _ ↦ nearInt_one _⟩
  | prime_pow p k hp hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    have hpo : Odd p := (Nat.odd_mul.1 (by rwa [pow_succ] at hm)).2
    have hmem : p ∈ (p ^ (k + 1)).primeFactors := Nat.mem_primeFactors.2 ⟨hp, dvd_pow_self p k.succ_ne_zero, pow_ne_zero _ hp.ne_zero⟩
    refine ⟨gsum p n * p ^ k, (odd_gsum hpo hn).mul hpo.pow, ?_⟩
    rintro g hg rfl hin q
    rw [pow_mul]
    exact (nearInt_pow_res hg hp (hin p hmem) q).lift_pow hp k
  | coprime m n _ _ hc ihm ihn =>
    obtain ⟨hm, hn⟩ := Nat.odd_mul.1 hm
    obtain ⟨e, he, He⟩ := ihm hm
    obtain ⟨f, hf, Hf⟩ := ihn hn
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    refine ⟨e * f, he.mul hf, fun g hg hd hin q ↦ NearInt.crt hc ?_ ?_⟩
    · have hs := Nat.primeFactors_mono (dvd_mul_right m n) (mul_ne_zero hm0 hn0)
      rw [pow_mul]
      exact (He g hg hd (fun p h ↦ hin p (hs h)) q).pow f
    · have hs := Nat.primeFactors_mono (dvd_mul_left n m) (mul_ne_zero hm0 hn0)
      rw [mul_comm e, pow_mul]
      exact (Hf g hg hd (fun p h ↦ hin p (hs h)) q).pow e

end Res

end CountPart.OR
