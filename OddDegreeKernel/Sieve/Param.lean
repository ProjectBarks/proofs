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

public import OddDegreeKernel.Sieve.Def
import all OddDegreeKernel.Sieve.Def

/-! Triangular coordinates on the family. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs

noncomputable section

theorem fPoly_monic (N : ℕ) {g : ℤ[X]} (hg : g.Monic) : (fPoly N g).Monic :=
  ((monic_scaleRoots_iff _).2 hg).comp (monic_X_sub_C 1) (by
    rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C]; simp)

theorem fPoly_deg (N : ℕ) (g : ℤ[X]) : (fPoly N g).natDegree = g.natDegree := by
  rw [fPoly, natDegree_comp, natDegree_scaleRoots, show (X - 1 : ℤ[X]) = X - C 1 by simp,
    natDegree_X_sub_C, mul_one]

theorem eval₂_fPoly {R : Type} [CommRing R] (φ : ℤ →+* R) (N : ℕ) (g : ℤ[X]) (z : R) :
    (fPoly N g).eval₂ φ (1 + N * z) = (N : R) ^ g.natDegree * g.eval₂ φ z := by
  rw [fPoly, eval₂_comp]
  have : (X - 1 : ℤ[X]).eval₂ φ (1 + N * z) = φ N * z := by simp
  rw [this, scaleRoots_eval₂_mul]; simp

theorem aeval_fPoly {R : Type} [CommRing R] (N : ℕ) (g : ℤ[X]) (z : R) :
    aeval (1 + N * z) (fPoly N g) = (N : R) ^ g.natDegree * aeval z g :=
  eval₂_fPoly _ N g z

theorem eval_fPoly {R : Type} [CommRing R] (N : ℕ) (g : ℤ[X]) (z : R) :
    (castP R (fPoly N g)).eval (1 + N * z) = (N : R) ^ g.natDegree * (castP R g).eval z := by
  rw [castP, castP, eval_map, eval_map, eval₂_fPoly]

/-- The polynomial with coefficients `c j` for `j < m`. -/
def low {R : Type} [CommRing R] (m : ℕ) (c : ℕ → R) : R[X] := ∑ j ∈ range m, monomial j (c j)

theorem low_coeff {R : Type} [CommRing R] (m : ℕ) (c : ℕ → R) (i : ℕ) :
    (low m c).coeff i = if i < m then c i else 0 := by
  rw [low, finsetSum_coeff]
  split_ifs with h
  · rw [sum_eq_single_of_mem i (mem_range.2 h) fun j _ hj => by
      rw [coeff_monomial, Finsupp.single_eq_of_ne (Ne.symm hj)]]
    simp
  · exact sum_eq_zero fun j hj => by
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by rintro rfl; exact h (mem_range.1 hj))]

theorem map_low {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) (c : ℕ → R) :
    (low m c).map φ = low m fun j => φ (c j) := by
  ext i; rw [coeff_map, low_coeff, low_coeff]; split_ifs <;> simp

/-- `g = z^n + (1 + N z) ∑_{j < n-1} c_j z^j`. -/
def gOf (n N : ℕ) (c : ℕ → ℤ) : ℤ[X] := X ^ n + (1 + C (N : ℤ) * X) * low (n - 1) c

/-- The scaled perturbation. -/
def dOf (n N : ℕ) (c : ℕ → ℤ) : ℤ[X] := low (n - 1) fun j => (N : ℤ) ^ (n - j) * c j

theorem low_mul_deg {m : ℕ} (c : ℕ → ℤ) (a : ℤ[X]) (ha : a.natDegree ≤ 1) :
    (a * low m c).natDegree ≤ m := by
  rw [low, mul_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans (by
    have := natDegree_monomial_le (m := j) (c j); have := mem_range.1 hj; omega)

theorem gOf_spec {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (c : ℕ → ℤ) :
    (gOf n N c).Monic ∧ (gOf n N c).natDegree = n := by
  have h : ((1 + C (N : ℤ) * X) * low (n - 1) c).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    refine lt_of_le_of_lt (low_mul_deg c _ ?_) (by omega)
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact ⟨monic_X_pow n |>.add_of_left (degree_lt_degree h),
    by rw [gOf, natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]⟩

theorem scale_gOf {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (c : ℕ → ℤ) :
    (gOf n N c).scaleRoots N = X ^ n + (1 + X) * dOf n N c := by
  ext i
  rw [coeff_scaleRoots, (gOf_spec hn N c).2]
  simp only [gOf, dOf, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul]
  have hx : ∀ (a : ℤ[X]), (X * a).coeff i = if i = 0 then 0 else a.coeff (i - 1) := fun a => by
    rcases i with _ | i <;> simp
  rw [hx, hx, low_coeff, low_coeff, low_coeff, low_coeff, coeff_X_pow]
  rcases lt_trichotomy i (n - 1) with h | h | h
  · have h' : i ≠ n := by omega
    simp only [h, h', ↓reduceIte, zero_add]
    rcases i with _ | i
    · simp [mul_comm]
    · simp only [show i < n - 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
      rw [show n - i = n - (i + 1) + 1 by omega]; ring
  · obtain rfl : n = i + 1 := by omega
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · simp only [Nat.add_sub_cancel, lt_irrefl, show i ≠ i + 1 by omega, hi.ne', ↓reduceIte,
        show i - 1 < i by omega, zero_add]
      rw [show i + 1 - (i - 1) = 2 by omega, show i + 1 - i = 1 by omega]; ring
  · have a : ¬ i < n - 1 := by omega
    have b : ¬ i - 1 < n - 1 := by omega
    simp only [a, b, ↓reduceIte, ite_self, add_zero]
    split_ifs with e
    · subst e; simp
    · simp

theorem fPoly_gOf {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (c : ℕ → ℤ) :
    fPoly N (gOf n N c) = (X - 1) ^ n + X * (dOf n N c).comp (X - 1) := by
  rw [fPoly, scale_gOf hn]; simp

theorem fPoly_gOf_zero {n : ℕ} (hn : Odd n) (N : ℕ) (c : ℕ → ℤ) :
    (fPoly N (gOf n N c)).coeff 0 = -1 := by
  rw [coeff_zero_eq_eval_zero, fPoly_gOf hn.pos]; simp [hn.neg_one_pow]

/-- Modulo a divisor of `N`, `g` has coefficients `c`. -/
theorem castP_gOf {n N p : ℕ} (hp : p ∣ N) (c : ℕ → ℤ) :
    castP (ZMod p) (gOf n N c) = X ^ n + low (n - 1) fun j => (c j : ZMod p) := by
  have : (N : (ZMod p)[X]) = 0 := by
    rw [← C_eq_natCast, (ZMod.natCast_eq_zero_iff N p).2 hp, C_0]
  simp [castP, gOf, map_low, this]

/-- The effect of one coordinate. -/
def bump (n N j : ℕ) : ℤ[X] := X * (C ((N : ℤ) ^ (n - j)) * (X - 1) ^ j)

theorem fPoly_update {n : ℕ} (hn : 1 ≤ n) (N : ℕ) (c : ℕ → ℤ) {j : ℕ} (hj : j < n - 1) (a : ℤ) :
    fPoly N (gOf n N (Function.update c j (c j + a))) = fPoly N (gOf n N c) + C a * bump n N j := by
  rw [fPoly_gOf hn, fPoly_gOf hn]
  have : dOf n N (Function.update c j (c j + a)) = dOf n N c + monomial j ((N : ℤ) ^ (n - j) * a) := by
    ext i
    rw [dOf, dOf, coeff_add, low_coeff, low_coeff, coeff_monomial, Finsupp.single_apply]
    by_cases e : i = j
    · subst e; simp [hj]; ring
    · simp [Function.update_of_ne e, Ne.symm e]
  rw [this, add_comp, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, bump, C_mul]
  ring

theorem bump_coeff (n N j : ℕ) : (bump n N j).coeff (j + 1) = (N : ℤ) ^ (n - j) := by
  rw [bump, coeff_X_mul, coeff_C_mul]
  have hm : ((X - 1 : ℤ[X]) ^ j).Monic := (monic_X_sub_C (1 : ℤ)).pow j |> fun h => by simpa using h
  have hd : ((X - 1 : ℤ[X]) ^ j).natDegree = j := by
    rw [natDegree_pow, show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  have := hm.coeff_natDegree
  rw [hd] at this; rw [this, mul_one]

theorem bump_coeff_gt (n N j : ℕ) {i : ℕ} (hi : j + 1 < i) : (bump n N j).coeff i = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi)
  rw [bump, add_comm]
  refine natDegree_mul_le.trans (add_le_add natDegree_X_le ((natDegree_C_mul_le _ _).trans ?_))
  refine natDegree_pow_le.trans ?_
  rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]

/-- The coefficient of `x^(j+1)` depends only on the coordinates `≥ j`. -/
theorem coeff_congr {n : ℕ} (hn : 1 ≤ n) (N : ℕ) {c c' : ℕ → ℤ} {j : ℕ}
    (h : ∀ i, j ≤ i → i < n - 1 → c i = c' i) :
    (fPoly N (gOf n N c)).coeff (j + 1) = (fPoly N (gOf n N c')).coeff (j + 1) := by
  rw [fPoly_gOf hn, fPoly_gOf hn]
  simp only [coeff_add, coeff_X_mul, dOf, low, Polynomial.sum_comp, finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rcases le_or_gt j i with hij | hij
  · rw [h i hij (mem_range.1 hi)]
  · have : ∀ a : ℤ, ((monomial i a).comp (X - 1)).coeff j = 0 := fun a =>
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_comp_le.trans (by
        rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
        exact natDegree_monomial_le _)) hij)
    rw [this, this]

/-- Scaling at a fixed degree `e`. -/
def scAt (N e : ℕ) (p : ℤ[X]) : ℤ[X] := low (e + 1) fun i => p.coeff i * (N : ℤ) ^ (e - i)

theorem scAt_coeff (N e : ℕ) (p : ℤ[X]) (i : ℕ) :
    (scAt N e p).coeff i = if i ≤ e then p.coeff i * (N : ℤ) ^ (e - i) else 0 := by
  rw [scAt, low_coeff]; simp [Nat.lt_succ_iff]

theorem scAt_eq (N : ℕ) (p : ℤ[X]) : scAt N p.natDegree p = p.scaleRoots N := by
  ext i; rw [scAt_coeff, coeff_scaleRoots]; split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), zero_mul]

theorem scAt_add (N e : ℕ) (a b : ℤ[X]) : scAt N e (a + b) = scAt N e a + scAt N e b := by
  ext i; simp only [scAt_coeff, coeff_add]; split_ifs <;> ring

theorem scAt_C_mul (N e : ℕ) (a : ℤ) (b : ℤ[X]) : scAt N e (C a * b) = C a * scAt N e b := by
  ext i; simp only [scAt_coeff, coeff_C_mul]; split_ifs <;> ring

theorem scAt_mul (N : ℕ) {a b : ℤ[X]} {e e' : ℕ} (ha : a.natDegree ≤ e) (hb : b.natDegree ≤ e') :
    scAt N (e + e') (a * b) = scAt N e a * scAt N e' b := by
  ext i
  rw [coeff_mul, scAt_coeff]
  have hterm : ∀ x ∈ antidiagonal i, (scAt N e a).coeff x.1 * (scAt N e' b).coeff x.2 =
      a.coeff x.1 * b.coeff x.2 * (N : ℤ) ^ (e + e' - i) := fun x hx => by
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [scAt_coeff, scAt_coeff]
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ e'
      · rw [ite_eq_left h1, ite_eq_left h2,
          show e + e' - i = e - x.1 + (e' - x.2) by omega, pow_add]; ring
      · rw [ite_eq_right h2, coeff_eq_zero_of_natDegree_lt (p := b) (n := x.2) (by omega)]; simp
    · rw [ite_eq_right h1, coeff_eq_zero_of_natDegree_lt (p := a) (n := x.1) (by omega)]; simp
  rw [sum_congr rfl hterm, ← sum_mul, ← coeff_mul]
  split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add ha hb)) (not_le.1 hi)), zero_mul]

theorem scAt_congr {q : ℕ} (N e : ℕ) {a b : ℤ[X]} (hab : castP (ZMod q) a = castP (ZMod q) b) :
    castP (ZMod q) (scAt N e a) = castP (ZMod q) (scAt N e b) := by
  ext i
  have := congrArg (fun p => p.coeff i) hab
  simp only [castP, coeff_map, scAt_coeff] at this ⊢
  split_ifs
  · rw [map_mul, map_mul, this]
  · rfl

/-- Deficiency passes from `g` to `f`. -/
theorem Def.toF {q d N : ℕ} [Fact q.Prime] {g : ℤ[X]} (h : Def q d g) :
    Def q d (fPoly N g) := by
  obtain ⟨h, k, r, hm, rfl, hk, hkd, rfl, hr⟩ := h
  obtain ⟨d, hd⟩ : ∃ d, h.natDegree = d := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, k.natDegree = e := ⟨_, rfl⟩
  rw [hd, he] at hkd
  have hhk : (h ^ 2 * k).natDegree = d + d + e := by
    rw [natDegree_mul (pow_ne_zero _ hm.ne_zero) hk.ne_zero, natDegree_pow, hd, he]; ring
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hrd : r.natDegree ≤ d + d + e := by
    rw [← natDegree_C_mul (a := (q : ℤ)) hq0]
    have : C (q : ℤ) * r = (h ^ 2 * k + C (q : ℤ) * r) - h ^ 2 * k := by ring
    rw [this]; exact (natDegree_sub_le _ _).trans (max_le hkd.ge hhk.le)
  have sh : scAt N d h = h.scaleRoots N := hd ▸ scAt_eq N h
  have sk : scAt N e k = k.scaleRoots N := he ▸ scAt_eq N k
  refine ⟨fPoly N h, fPoly N k, (scAt N (d + d + e) r).comp (X - 1), fPoly_monic N hm,
    fPoly_deg N h, fPoly_monic N hk, ?_, ?_, ?_⟩
  · rw [fPoly_deg, fPoly_deg, ← hkd, hd, he]
  · simp only [fPoly]; rw [← sh, ← sk, ← scAt_eq N (_ + _), ← hkd,
      scAt_add, scAt_C_mul, sq, sq,
      scAt_mul N (e := d + d) (e' := e) (natDegree_mul_le.trans (by omega)) he.le,
      scAt_mul N hd.le hd.le]
    simp
  · obtain ⟨l, hl⟩ := hr
    have hhm : (castP (ZMod q) h).Monic := hm.map _
    have hhd : (castP (ZMod q) h).natDegree = d := (hm.natDegree_map _).trans hd
    have hld : l.natDegree ≤ d + e := by
      rcases eq_or_ne l 0 with rfl | hl0
      · simp
      have := natDegree_map_le (f := Int.castRingHom (ZMod q)) (p := r)
      rw [← castP, hl, hhm.natDegree_mul' hl0, hhd] at this
      omega
    obtain ⟨L, rfl⟩ := map_surjective (Int.castRingHom (ZMod q)) ZMod.intCast_surjective l
    obtain ⟨L', hL', hLL⟩ : ∃ L' : ℤ[X], L'.natDegree ≤ d + e ∧
        L'.map (Int.castRingHom (ZMod q)) = L.map (Int.castRingHom (ZMod q)) := by
      refine ⟨low (d + e + 1) L.coeff, natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_, ?_⟩
      · rw [low_coeff, ite_eq_right (by omega)]
      ext i
      rw [coeff_map, low_coeff]
      split_ifs with hi
      · rw [coeff_map]
      · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    have hL : castP (ZMod q) (h * L') = castP (ZMod q) r := by
      rw [hl, ← hLL, castP, Polynomial.map_mul]; rfl
    have key := scAt_congr N (d + d + e) hL
    rw [show d + d + e = d + (d + e) by ring, scAt_mul N hd.le hL', sh] at key
    rw [show d + d + e = d + (d + e) by ring]; simp only [fPoly]
    simp only [castP, map_comp] at key ⊢
    rw [← key, Polynomial.map_mul, mul_comp]
    exact dvd_mul_right _ _

end

end CountPart.Sv
