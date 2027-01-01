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

public import FunctionFieldKernel.Descent.Descent

/-!
# An `{∞, P}`-unit with a pole at `P`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace UnitDescent.Ctx

open Finset Polynomial Polys Polys.Mon UniqueFactorizationMonoid
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F] (Z : Ctx F)

include Z in
lemma nd_two : ¬ Z.P ∣ (2 : F[X]) := by
  rw [← C_ofNat]; exact not_dvd_C Z.hP Z.two

lemma nd_mul {a b : F[X]} (ha : ¬ Z.P ∣ a) (hb : ¬ Z.P ∣ b) : ¬ Z.P ∣ a * b :=
  fun h => (Z.hP.1.prime.dvd_or_dvd h).elim ha hb

lemma nd_congr {a b : F[X]} (h : Z.P ∣ a - b) (hb : ¬ Z.P ∣ b) : ¬ Z.P ∣ a :=
  fun ha => hb (by simpa using dvd_sub ha h)

variable {Z} {r₀ r r' : F[X]}

lemma nd_root (hr : Z.P ∣ r * r - Z.D) : ¬ Z.P ∣ r := fun h => Z.nd_congr hr Z.PD (h.mul_right _)

/-- Lifting a square root modulo powers of `P`. -/
lemma lift (h₀ : Z.P ∣ r₀ * r₀ - Z.D) (n : ℕ) :
    ∃ r : F[X], Z.P ^ (n + 1) ∣ r * r - Z.D ∧ Z.P ∣ r - r₀ := by
  obtain ⟨t, s, hst⟩ := Z.hP.1.coprime_iff_not_dvd.2 (Z.nd_mul Z.nd_two (nd_root h₀))
  induction n with
  | zero => exact ⟨r₀, by rwa [zero_add, pow_one], by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, hc⟩ := ih
    refine ⟨r - s * (r * r - Z.D), ?_, ?_⟩
    · have h1 : Z.P ∣ 1 - 2 * r * s := by
        convert dvd_sub (dvd_mul_left Z.P t) (hc.mul_right (2 * s)) using 1
        linear_combination -hst
      have h3 : Z.P ^ (n + 1 + 1) ∣ (r * r - Z.D) * (r * r - Z.D) :=
        (pow_dvd_pow Z.P (by omega : n + 1 + 1 ≤ n + 1 + (n + 1))).trans
          (by rw [pow_add]; exact mul_dvd_mul hr hr)
      have h4 : Z.P ^ (n + 1 + 1) ∣ (r * r - Z.D) * (1 - 2 * r * s) := by
        rw [pow_succ]; exact mul_dvd_mul hr h1
      convert dvd_add h4 (h3.mul_left (s * s)) using 1; ring
    · convert dvd_sub hc (((dvd_pow_self Z.P n.succ_ne_zero).trans hr).mul_left s) using 1
      ring

/-- Uniqueness of the lift. -/
lemma lift_uniq {n : ℕ} (h₀ : Z.P ∣ r₀ * r₀ - Z.D) (h : Z.P ^ n ∣ r * r - Z.D)
    (h' : Z.P ^ n ∣ r' * r' - Z.D) (hc : Z.P ∣ r - r₀) (hc' : Z.P ∣ r' - r₀) :
    Z.P ^ n ∣ r - r' := by
  have hs : ¬ Z.P ∣ r + r' := Z.nd_congr (by convert dvd_add hc hc' using 1; ring)
    (Z.nd_mul Z.nd_two (nd_root h₀))
  refine ((Z.hP.1.coprime_iff_not_dvd.2 hs).pow_left).dvd_of_dvd_mul_right ?_
  convert dvd_sub h h' using 1; ring

/-- A short vector in the lattice `a ≡ r b mod P^(2n)`. -/
lemma short (r : F[X]) {n e : ℕ} (he : e ≤ n * Z.P.natDegree) : ∃ a b : F[X], (a ≠ 0 ∨ b ≠ 0) ∧
    a.natDegree ≤ n * Z.P.natDegree + e ∧ b.natDegree + e ≤ n * Z.P.natDegree ∧
      Z.P ^ (2 * n) ∣ a - r * b := by
  set B : Mon F := Mon.mk (Z.P ^ (2 * n)) (Z.hP.2.pow _)
  set m := n * Z.P.natDegree with hm
  have hB : B.deg = 2 * m := by
    simp only [B, deg, coe_mk, natDegree_pow, hm]; ring
  obtain ⟨⟨a₁, b₁⟩, h₁, ⟨a₂, b₂⟩, h₂, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := low (F := F) (m + e + 1) ×ˢ low (m - e + 1)) (t := low (2 * m))
    (f := fun p => (p.1 - r * p.2) %ₘ (B : F[X]))
    (by rw [card_product, card_low, card_low, card_low, ← pow_add]
        exact Nat.pow_lt_pow_right two_le_qq (by omega))
    fun _ _ => mem_low.2 (hB ▸ res_lt B _)
  rw [mem_product, mem_low, mem_low] at h₁ h₂
  have le : ∀ (l : ℕ) (f : F[X]), f.degree < (l + 1 : ℕ) → f.natDegree ≤ l := fun l f h => by
    by_cases h0 : f = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).2 h)
  have hle : (b₁ - b₂).natDegree ≤ m - e := le _ _ (low_sub h₁.2 h₂.2)
  refine ⟨a₁ - a₂, b₁ - b₂, ?_, le _ _ (low_sub h₁.1 h₂.1), by omega, ?_⟩
  · by_contra! h
    exact hne (Prod.ext (sub_eq_zero.1 h.1) (sub_eq_zero.1 h.2))
  · have := dvd_sub_of_res heq
    change Z.P ^ (2 * n) ∣ _ at this
    convert this using 1; ring

variable (Z) in
/-- One approximate solution `a ≡ r b mod P^k`. -/
structure Sol (r₀ : F[X]) (n : ℕ) where
  a : F[X]
  b : F[X]
  r : F[X]
  M : F[X]
  k : ℕ
  le : n ≤ k
  pos : 0 < k
  hb : ¬ Z.P ∣ b
  hM : ¬ Z.P ∣ M
  Md : M.natDegree ≤ Z.D.natDegree
  eq : a * a - Z.D * (b * b) = Z.P ^ k * M
  hr : Z.P ^ k ∣ r * r - Z.D
  hc : Z.P ∣ r - r₀
  cong : Z.P ^ k ∣ a - r * b

lemma exists_sol (h₀ : Z.P ∣ r₀ * r₀ - Z.D) {n w : ℕ} (he : Z.D.natDegree = 2 * w)
    (hn : w < n) : Nonempty (Z.Sol r₀ n) := by
  set L := 2 * n + Z.D.natDegree with hL
  obtain ⟨r, hr, hrc⟩ := lift h₀ L
  have hd := Z.hP.1.natDegree_pos
  have hen : n ≤ n * Z.P.natDegree := Nat.le_mul_of_pos_right _ hd
  obtain ⟨a, b, hab, ha, hb, hc⟩ := short (Z := Z) (n := n) (e := w) r (by omega)
  have hP0 := Z.hP.2.ne_zero
  have hb0 : b ≠ 0 := by
    rintro rfl
    have := natDegree_le_of_dvd (by simpa using hc : Z.P ^ (2 * n) ∣ a)
      (hab.resolve_right (not_not.2 rfl))
    rw [natDegree_pow, mul_assoc] at this
    have : 0 < n * Z.P.natDegree := Nat.mul_pos (by omega) hd
    omega
  obtain ⟨j, b', hb', rfl⟩ := WfDvdMonoid.max_power_factor hb0 Z.hP.1
  have hb'0 := right_ne_zero_of_mul hb0
  rw [natDegree_mul (pow_ne_zero _ hP0) hb'0, natDegree_pow] at hb
  have hj : j ≤ n := Nat.le_of_mul_le_mul_right (by omega) hd
  have hPj : Z.P ^ j ≠ 0 := pow_ne_zero _ hP0
  obtain ⟨a', rfl⟩ : Z.P ^ j ∣ a := by
    have := dvd_add ((pow_dvd_pow Z.P (by omega : j ≤ 2 * n)).trans hc)
      ((dvd_mul_right (Z.P ^ j) b').mul_left r)
    rwa [sub_add_cancel] at this
  have hc' : Z.P ^ (2 * n - j) ∣ a' - r * b' := by
    rw [← mul_dvd_mul_iff_left hPj]
    convert (pow_dvd_pow Z.P (by omega : j + (2 * n - j) ≤ 2 * n)).trans hc using 1
    · rw [pow_add]
    · ring
  have hN0 : a' * a' - Z.D * (b' * b') ≠ 0 := norm_ne_zero Z.ns hb'0
  obtain ⟨k, M, hM, e⟩ := WfDvdMonoid.max_power_factor hN0 Z.hP.1
  have hM0 : M ≠ 0 := fun h => hM (h ▸ dvd_zero _)
  have hcop : ∀ i, IsCoprime (Z.P ^ i) M := fun i =>
    (Z.hP.1.coprime_iff_not_dvd.2 hM).pow_left
  have hnk : 2 * n - j ≤ k := by
    have : Z.P ^ (2 * n - j) ∣ a' * a' - Z.D * (b' * b') := by
      convert dvd_add (hc'.mul_right (a' + r * b'))
        (((pow_dvd_pow Z.P (by omega : 2 * n - j ≤ L + 1)).trans hr).mul_right (b' * b')) using 1
      ring
    rw [e] at this
    have := (pow_dvd_iff Z.hP (pow_ne_zero _ hP0) _).1 ((hcop _).dvd_of_dvd_mul_right this)
    rwa [ord_pow, ord_self Z.hP, mul_one] at this
  have ha' : a'.natDegree + j * Z.P.natDegree ≤ n * Z.P.natDegree + w := by
    by_cases h0 : a' = 0
    · rw [h0]; simp; omega
    · rw [natDegree_mul hPj h0, natDegree_pow] at ha; omega
  have hdeg : (a' * a' - Z.D * (b' * b')).natDegree ≤ 2 * (n * Z.P.natDegree) + Z.D.natDegree - 2 * (j * Z.P.natDegree) := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have := natDegree_mul_le (p := a') (q := a'); omega
    · have := natDegree_mul_le (p := b') (q := b')
      have := natDegree_mul_le (p := Z.D) (q := b' * b'); omega
  rw [e, natDegree_mul (pow_ne_zero _ hP0) hM0, natDegree_pow] at hdeg
  have hkL : k ≤ L + 1 := by
    by_contra! hlt
    have h1 : (2 * n + Z.D.natDegree + 1) * Z.P.natDegree ≤ k * Z.P.natDegree :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : Z.D.natDegree ≤ Z.D.natDegree * Z.P.natDegree := Nat.le_mul_of_pos_right _ hd
    rw [add_mul, add_mul, mul_assoc, one_mul] at h1
    omega
  have hrk : Z.P ^ k ∣ r * r - Z.D := (pow_dvd_pow Z.P hkL).trans hr
  have hplus : ¬ Z.P ∣ a' + r * b' := Z.nd_congr
    (by convert (dvd_pow_self Z.P (by omega)).trans hc' using 1; ring)
    (Z.nd_mul (Z.nd_mul Z.nd_two (nd_root (Z := Z) ((dvd_pow_self Z.P (by omega)).trans hr))) hb')
  refine ⟨⟨a', b', r, M, k, by omega, by omega, hb', hM, ?_, e, hrk, hrc, ?_⟩⟩
  · have := Nat.mul_le_mul_right Z.P.natDegree (show 2 * n ≤ k + j by omega)
    rw [add_mul, mul_assoc] at this
    omega
  · refine ((Z.hP.1.coprime_iff_not_dvd.2 hplus).pow_left).dvd_of_dvd_mul_right ?_
    have : Z.P ^ k ∣ a' * a' - Z.D * (b' * b') := e ▸ dvd_mul_right _ _
    convert dvd_sub this (hrk.mul_right (b' * b')) using 1; ring

namespace Sol

variable {n n' : ℕ} (s : Z.Sol r₀ n) (t : Z.Sol r₀ n')

lemma M0 : s.M ≠ 0 := fun h => s.hM (h ▸ dvd_zero _)

lemma ha : ¬ Z.P ∣ s.a := Z.nd_congr ((dvd_pow_self Z.P s.pos.ne').trans s.cong)
  (Z.nd_mul (nd_root ((dvd_pow_self Z.P s.pos.ne').trans s.hr)) s.hb)

/-- Combining two solutions with the same cofactor. -/
lemma combine (hk : s.k < t.k) (eM : s.M = t.M)
    (hca : s.M ∣ s.a - t.a) (hcb : s.M ∣ s.b - t.b) : ∃ α, Z.Good α ∧ 0 < Z.pP α := by
  set x := s.a * t.a - Z.D * (s.b * t.b) with hx
  set y := s.a * t.b - t.a * s.b with hy
  have hP0 := Z.hP.2.ne_zero
  have hM0 := s.M0
  have e2 : t.a * t.a - Z.D * (t.b * t.b) = Z.P ^ t.k * s.M := eM ▸ t.eq
  have eN : Z.nm (x, y) = Z.P ^ (s.k + t.k) * (s.M * s.M) := by
    simp only [nm, hx, hy, pow_add]
    linear_combination (t.a * t.a - Z.D * (t.b * t.b)) * s.eq + (Z.P ^ s.k * s.M) * e2
  have hN0 : Z.nm (x, y) ≠ 0 := by
    rw [eN]; exact mul_ne_zero (pow_ne_zero _ hP0) (mul_ne_zero hM0 hM0)
  have hMx : s.M ∣ x := by
    have : s.M ∣ t.a * t.a - Z.D * (t.b * t.b) := e2 ▸ dvd_mul_left _ _
    rw [hx]; convert dvd_add this (dvd_sub (hca.mul_right t.a) (hcb.mul_right (Z.D * t.b))) using 1
    ring
  have g : Z.Good (x, y) := ⟨hN0, s.k + t.k, int_of hN0 (by
    rw [eN]; exact mul_dvd_mul_left _ (mul_dvd_mul hMx hMx))⟩
  refine ⟨_, g, Nat.pos_of_ne_zero fun h0 => ?_⟩
  have hint := g.int.re
  rw [h0, pow_zero, one_mul, eN] at hint
  have hdx : Z.P ^ (s.k + t.k) ∣ x * x := (dvd_mul_right _ _).trans hint
  have h5 : Z.P ^ (s.k + 1) ∣ x := by
    by_cases hx0 : x = 0
    · rw [hx0]; exact dvd_zero _
    rw [← sq] at hdx
    have := (pow_dvd_iff Z.hP (pow_ne_zero 2 hx0) _).1 hdx
    rw [ord_pow] at this
    exact (pow_dvd_iff Z.hP hx0 _).2 (by have := s.pos; omega)
  have h2 : Z.P ^ (s.k + 1) ∣ s.a * s.a * (t.a * t.a - Z.D * (t.b * t.b)) +
      Z.D * (t.b * t.b) * (s.a * s.a - Z.D * (s.b * s.b)) := by
    convert h5.mul_right (s.a * t.a + Z.D * (s.b * t.b)) using 1; rw [hx]; ring
  have h3 : Z.P ^ (s.k + 1) ∣ s.a * s.a * (t.a * t.a - Z.D * (t.b * t.b)) := by
    rw [e2]; exact ((pow_dvd_pow Z.P hk).mul_right _).mul_left _
  have h4 := dvd_sub h2 h3
  rw [add_sub_cancel_left, s.eq, mul_left_comm, pow_succ, mul_dvd_mul_iff_left
    (pow_ne_zero _ hP0)] at h4
  exact Z.nd_mul (Z.nd_mul Z.PD (Z.nd_mul t.hb t.hb)) s.hM h4

end Sol

/-- Some `{∞, P}`-unit has a pole at `P`. -/
theorem exists_pole (h₀ : Z.P ∣ r₀ * r₀ - Z.D) : ∃ α, Z.Good α ∧ 0 < Z.pP α := by
  obtain ⟨e, he⟩ := Z.even
  let s : ∀ i : ℕ, Z.Sol r₀ (i + e + 1) := fun i =>
    (exists_sol (n := i + e + 1) (w := e) h₀ (by omega) (by omega)).some
  let key : ℕ → F[X] × F[X] × F[X] := fun i =>
    ((s i).M, (s i).a %ₘ (of (s i).M : F[X]), (s i).b %ₘ (of (s i).M : F[X]))
  set d := Z.D.natDegree + 1 with hd
  let T : Finset (F[X] × F[X] × F[X]) := low d ×ˢ low d ×ˢ low d
  have hmem : ∀ i, key i ∈ T := fun i => by
    have hMd : (of (s i).M).deg < d := by
      rw [deg, coe_of (s i).M0, natDegree_normalize]; exact Nat.lt_succ_of_le (s i).Md
    have r1 : ∀ f : F[X], f %ₘ (of (s i).M : F[X]) ∈ low d := fun f =>
      low_mono hMd.le (mem_low.2 (res_lt (of (s i).M) f))
    exact mem_product.2 ⟨mem_low.2 ((natDegree_lt_iff_degree_lt (s i).M0).1
      (Nat.lt_succ_of_le (s i).Md)), mem_product.2 ⟨r1 _, r1 _⟩⟩
  let bd : F[X] × F[X] × F[X] → ℕ := fun t => if h : ∃ i, key i = t then (s h.choose).k else 0
  set n := T.sup bd with hn
  have hex : ∃ i, key i = key n := ⟨n, rfl⟩
  have hle : (s hex.choose).k ≤ n := by
    have := le_sup (f := bd) (hmem n)
    simpa only [bd, dite_eq_left hex] using this
  have heq := hex.choose_spec
  have hbn := (s n).le
  generalize hex.choose = i at hle heq
  simp only [key, Prod.mk.injEq] at heq
  obtain ⟨e0, e1, e2⟩ := heq
  rw [← e0] at e1 e2
  exact (s i).combine (s n) (by omega) e0
    ((assoc (s i).M0).symm.dvd.trans (dvd_sub_of_res e1))
    ((assoc (s i).M0).symm.dvd.trans (dvd_sub_of_res e2))

end

end UnitDescent.Ctx
