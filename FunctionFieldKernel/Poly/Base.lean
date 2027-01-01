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

public import FunctionFieldKernel.Clean.Engine

/-!
# Monic polynomials over a finite field
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs
open scoped Finset Classical

noncomputable section

variable (F : Type) [Field F] [Finite F]

/-- The monoid of monic polynomials. -/
def monicMonoid : Submonoid F[X] where
  carrier := {f | f.Monic}
  mul_mem' := Monic.mul
  one_mem' := monic_one

/-- Monic polynomials. -/
abbrev Mon : Type := monicMonoid F

/-- The cardinality of `F`. -/
abbrev qq : ℕ := Nat.card F

variable {F}

/-- Polynomials of degree less than `n`. -/
def low (n : ℕ) : Finset F[X] :=
  let := Fintype.ofFinite F
  univ.image fun v : Fin n → F => ((degreeLTEquiv F n).symm v : F[X])

namespace Mon

lemma monic (a : Mon F) : (a : F[X]).Monic := a.2

lemma ne (a : Mon F) : (a : F[X]) ≠ 0 := a.monic.ne_zero

def mk (a : F[X]) (ha : a.Monic) : Mon F := ⟨a, ha⟩

@[simp] lemma coe_mk (a : F[X]) (ha : a.Monic) : (mk a ha : F[X]) = a := rfl

/-- The monic associate, or `1` at zero. -/
def of (a : F[X]) : Mon F := if h : a = 0 then 1 else mk (normalize a) (monic_normalize h)

lemma coe_of {a : F[X]} (ha : a ≠ 0) : (of a : F[X]) = normalize a := by
  rw [of, dite_eq_right ha]; rfl

lemma coe_of_monic {a : F[X]} (ha : a.Monic) : (of a : F[X]) = a := by
  rw [coe_of ha.ne_zero, ha.normalize_eq_self]

lemma assoc {a : F[X]} (ha : a ≠ 0) : Associated (of a : F[X]) a := by
  rw [coe_of ha]; exact normalize_associated a

lemma dvd_iff {a b : Mon F} : a ∣ b ↔ (a : F[X]) ∣ b := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨mk c (a.monic.of_mul_monic_left (hc ▸ b.monic)), Subtype.ext hc⟩

lemma ext' {a b : Mon F} (h : (a : F[X]) = b) : a = b := Subtype.ext h

/-- Degree. -/
abbrev deg (a : Mon F) : ℕ := (a : F[X]).natDegree

/-- Norm. -/
def N (a : Mon F) : ℕ := qq F ^ a.deg

lemma deg_mul (a b : Mon F) : (a * b).deg = a.deg + b.deg :=
  natDegree_mul a.ne b.ne

lemma deg_one : (1 : Mon F).deg = 0 := natDegree_one

lemma eq_one {a : Mon F} (h : a.deg = 0) : a = 1 := ext' (eq_one_of_monic_natDegree_zero a.monic h)

lemma deg_le {a b : Mon F} (h : a ∣ b) : a.deg ≤ b.deg := natDegree_le_of_dvd (dvd_iff.1 h) b.ne

/-- Monic irreducibles. -/
def IsP (p : Mon F) : Prop := Prime (p : F[X])

lemma IsP.irr {p : Mon F} (hp : p.IsP) : Irreducible (p : F[X]) := Prime.irreducible hp

lemma IsP.deg_pos {p : Mon F} (hp : p.IsP) : 0 < p.deg := hp.irr.natDegree_pos

lemma exists_p {a : Mon F} (ha : a ≠ 1) : ∃ p : Mon F, p.IsP ∧ p ∣ a := by
  obtain ⟨q, hq, hd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun h => ha (ext' (a.monic.isUnit_iff.1 h))) a.ne
  exact ⟨of q, ((assoc hq.ne_zero).prime_iff).2 hq.prime, dvd_iff.2 ((assoc hq.ne_zero).dvd.trans hd)⟩

lemma IsP.cop {p a : Mon F} (hp : p.IsP) (h : ¬ p ∣ a) : IsCoprime (p : F[X]) a :=
  hp.irr.coprime_iff_not_dvd.2 (mt dvd_iff.2 h)

lemma IsP.eq {p q : Mon F} (hp : p.IsP) (hq : q.IsP) (h : p ∣ q) : p = q :=
  ext' (eq_of_monic_of_associated p.monic q.monic (Prime.associated_of_dvd hp hq (dvd_iff.1 h)))

/-- Coprimality from absence of common monic primes. -/
lemma cop_of {a : Mon F} {b : F[X]} (h : ∀ p : Mon F, p.IsP → p ∣ a → ¬ (p : F[X]) ∣ b) :
    IsCoprime (a : F[X]) b :=
  isCoprime_of_prime_dvd (fun h => a.ne h.1) fun z hz h1 h2 =>
    h (of z) ((assoc hz.ne_zero).prime_iff.2 hz) (dvd_iff.2 ((assoc hz.ne_zero).dvd.trans h1))
      ((assoc hz.ne_zero).dvd.trans h2)

lemma deg_prod (P : Finset (Mon F)) : (∏ p ∈ P, p).deg = ∑ p ∈ P, p.deg := by
  induction P using Finset.induction_on with
  | empty => simp [deg_one]
  | insert p P hp ih => rw [prod_insert hp, sum_insert hp, deg_mul, ih]

lemma coe_prod (P : Finset (Mon F)) : ((∏ p ∈ P, p : Mon F) : F[X]) = ∏ p ∈ P, (p : F[X]) :=
  Submonoid.coe_finsetProd _ _ _

lemma prod_dvd {P : Finset (Mon F)} (hP : ∀ p ∈ P, p.IsP) {x : F[X]}
    (h : ∀ p ∈ P, (p : F[X]) ∣ x) : ((∏ p ∈ P, p : Mon F) : F[X]) ∣ x := by
  rw [coe_prod]
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [prod_insert hp]
    have hp' := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.IsP := fun q hq => hP q (mem_insert_of_mem hq)
    refine IsCoprime.mul_dvd (IsCoprime.prod_right fun q hq => hp'.cop fun hd => hp ?_)
      (h p (mem_insert_self _ _)) (ih hP' fun q hq => h q (mem_insert_of_mem hq))
    rwa [hp'.eq (hP' q hq) hd]

end Mon

open Mon

lemma two_le_qq : 2 ≤ qq F := Finite.one_lt_card

lemma qq_pos : (0 : ℝ) < qq F := by exact_mod_cast (by have := two_le_qq (F := F); omega : 0 < qq F)

lemma log_qq_pos : 0 < log (qq F) := log_pos (by exact_mod_cast two_le_qq (F := F))

lemma mem_low {n : ℕ} {f : F[X]} : f ∈ low n ↔ f.degree < n := by
  let := Fintype.ofFinite F
  rw [low, mem_image, ← mem_degreeLT]
  constructor
  · rintro ⟨v, -, rfl⟩; exact Subtype.property _
  · intro h; exact ⟨degreeLTEquiv F n ⟨f, h⟩, mem_univ _, by simp⟩

lemma card_low (n : ℕ) : #(low (F := F) n) = qq F ^ n := by
  let := Fintype.ofFinite F
  rw [low, card_image_of_injective _ (f := fun v : Fin n → F => ((degreeLTEquiv F n).symm v : F[X]))
    (Subtype.val_injective.comp (degreeLTEquiv F n).symm.injective)]
  simp [qq, Nat.card_eq_fintype_card]

lemma low_mono {m n : ℕ} (h : m ≤ n) : low (F := F) m ⊆ low n := by
  intro f hf; exact mem_low.2 ((mem_low.1 hf).trans_le (by exact_mod_cast h))

lemma low_sub {n : ℕ} {f g : F[X]} (hf : f.degree < n) (hg : g.degree < n) :
    (f - g).degree < n := (degree_sub_le f g).trans_lt (max_lt hf hg)

lemma low_add {n : ℕ} {f g : F[X]} (hf : f.degree < n) (hg : g.degree < n) :
    (f + g).degree < n := (degree_add_le f g).trans_lt (max_lt hf hg)

lemma deg_lt_iff (a : Mon F) (n : ℕ) : a.deg < n ↔ (a : F[X]).degree < n :=
  natDegree_lt_iff_degree_lt a.ne

namespace Mon

/-- Monic polynomials of degree `d`. -/
def ofDeg (d : ℕ) : Finset (Mon F) := (low d).image fun u => of (X ^ d + u)

lemma shift_spec {d : ℕ} {u : F[X]} (hu : u.degree < d) :
    (X ^ d + u).Monic ∧ (X ^ d + u).natDegree = d := by
  have h : u.degree < (X ^ d : F[X]).degree := by rwa [degree_X_pow]
  exact ⟨(monic_X_pow d).add_of_left h, by rw [natDegree_add_eq_left_of_degree_lt h, natDegree_X_pow]⟩

lemma coe_shift {d : ℕ} {u : F[X]} (hu : u ∈ low d) : (of (X ^ d + u) : F[X]) = X ^ d + u :=
  coe_of_monic (shift_spec (mem_low.1 hu)).1

lemma mem_ofDeg {d : ℕ} {a : Mon F} : a ∈ ofDeg d ↔ a.deg = d := by
  rw [ofDeg, mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [deg, coe_shift hu]; exact (shift_spec (mem_low.1 hu)).2
  · rintro rfl
    refine ⟨(a : F[X]) - X ^ a.deg, mem_low.2 ?_, ext' ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_X_pow]
      rcases hm.eq_or_lt with rfl | hm
      · rw [ite_eq_left rfl, ← leadingCoeff, a.monic.leadingCoeff, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt hm, ite_eq_right hm.ne']; simp
    · rw [add_sub_cancel, coe_of_monic a.monic]

lemma shift_inj (d : ℕ) : Set.InjOn (fun u : F[X] => of (X ^ d + u)) (↑(low (F := F) d) : Set F[X]) := fun u hu v hv h => by
  have := congrArg Subtype.val h
  simp only [coe_shift hu, coe_shift hv] at this
  exact add_left_cancel this

lemma card_ofDeg (d : ℕ) : #(ofDeg (F := F) d) = qq F ^ d := by
  rw [ofDeg, card_image_of_injOn (shift_inj d), card_low]

/-- Monic polynomials of degree less than `n`. -/
def lt (n : ℕ) : Finset (Mon F) := (range n).biUnion ofDeg

lemma mem_lt {n : ℕ} {a : Mon F} : a ∈ lt n ↔ a.deg < n := by simp [lt, mem_ofDeg]

lemma N_mul (a b : Mon F) : (a * b).N = a.N * b.N := by rw [N, deg_mul, pow_add]; rfl

lemma N_pos (a : Mon F) : 0 < a.N := pow_pos (by have := two_le_qq (F := F); omega) _

lemma N_cast (a : Mon F) : (a.N : ℝ) = (qq F : ℝ) ^ a.deg := Nat.cast_pow _ _

end Mon

variable (F) in
/-- The least degree `d` with `w ≤ q ^ d`. -/
def lvl (w : ℕ) : ℕ := Nat.find (pow_unbounded_of_one_lt w (two_le_qq (F := F)) |>.imp
  fun _ h => h.le : ∃ d, w ≤ qq F ^ d)

lemma lvl_le {w d : ℕ} : lvl F w ≤ d ↔ w ≤ qq F ^ d := by
  unfold lvl
  rw [Nat.find_le_iff]
  exact ⟨fun ⟨m, hm, h⟩ => h.trans (Nat.pow_le_pow_right (by have := two_le_qq (F := F); omega) hm),
    fun h => ⟨d, le_rfl, h⟩⟩

lemma lt_lvl {w d : ℕ} : d < lvl F w ↔ qq F ^ d < w := by
  rw [← not_le, lvl_le, not_le]

lemma N_lt_iff {a : Mon F} {w : ℕ} : a.N < w ↔ a.deg < lvl F w := lt_lvl.symm

lemma le_N_iff {a : Mon F} {w : ℕ} : w ≤ a.N ↔ lvl F w ≤ a.deg := lvl_le.symm

lemma lvl_mono {v w : ℕ} (h : v ≤ w) : lvl F v ≤ lvl F w := lvl_le.2 (h.trans (lvl_le.1 le_rfl))

lemma lvl_pos {w : ℕ} (hw : 2 ≤ w) : 1 ≤ lvl F w := lt_lvl.2 (by simp; omega)

lemma log_le_lvl (w : ℕ) : log w ≤ lvl F w * log (qq F) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp only [Nat.cast_zero, log_zero]; have := log_qq_pos (F := F); positivity
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast hw) (by exact_mod_cast lvl_le.1 (le_refl (lvl F w)))

lemma lvl_le_log {w : ℕ} (hw : 1 ≤ lvl F w) : ((lvl F w : ℝ) - 1) * log (qq F) ≤ log w := by
  have h := lt_lvl.1 (Nat.sub_lt hw one_pos)
  have := qq_pos (F := F)
  rw [← Nat.cast_one, ← Nat.cast_sub hw, ← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h.le)

variable (F) in
/-- The arithmetic of monic polynomials. -/
def arith : Arith (Mon F) where
  N := Mon.N
  N_pos := N_pos
  N_mul := N_mul
  eq_one a h := eq_one ((Nat.pow_eq_one.1 h).resolve_left (by have := two_le_qq (F := F); omega))
  below n := lt (lvl F n)
  mem_below n a := by rw [mem_lt, N_lt_iff]
  IsP := IsP
  p_dvd p a b hp h := by
    simp only [dvd_iff, Submonoid.coe_mul] at h ⊢; exact Prime.dvd_or_dvd hp h
  p_ne p hp h := Prime.not_dvd_one hp (by rw [h]; exact dvd_rfl)
  exists_p a ha := exists_p ha
  split e a b h := by
    rw [dvd_iff, Submonoid.coe_mul] at h
    obtain ⟨x, y, hx, hy, he⟩ := exists_dvd_and_dvd_of_dvd_mul h
    have hx0 := ne_zero_of_dvd_ne_zero a.ne hx
    have hy0 := ne_zero_of_dvd_ne_zero b.ne hy
    refine ⟨of x, of y, dvd_iff.2 ((assoc hx0).dvd.trans hx), dvd_iff.2 ((assoc hy0).dvd.trans hy),
      ext' (eq_of_monic_of_associated e.monic (of x * of y).monic ?_)⟩
    rw [he]; exact ((assoc hx0).mul_mul (assoc hy0)).symm
  sq_mul p a b hp h := by
    simp only [dvd_iff, Submonoid.coe_mul] at h ⊢
    rw [← sq] at h ⊢
    by_cases ha : (p : F[X]) ∣ a
    · by_cases hb : (p : F[X]) ∣ b
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
      · exact Or.inl (Prime.pow_dvd_of_dvd_mul_right hp _ hb h)
    · exact Or.inr (Or.inl (Prime.pow_dvd_of_dvd_mul_left hp _ ha h))

lemma arith_N (a : Mon F) : (arith F).N a = a.N := rfl

lemma rough_iff {w : ℕ} {a : Mon F} :
    (arith F).Rough w a ↔ ∀ p : Mon F, p.IsP → p ∣ a → lvl F w ≤ p.deg :=
  forall₂_congr fun _ _ => imp_congr_right fun _ => le_N_iff

lemma rsum_eq (S : Finset (Mon F)) : (arith F).rsum S = ∑ a ∈ S, 1 / (qq F : ℝ) ^ a.deg := by
  simp [Arith.rsum, arith_N, N_cast]

end

end Polys
