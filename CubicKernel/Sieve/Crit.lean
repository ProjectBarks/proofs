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
public import CubicKernel.Sieve.Emb

@[expose] public section

/-! # Dedekind's criterion for cubic orders -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- `(a, b, c)` is deficient at `p`: a multiple root modulo `p` that is a root modulo `p²`. -/
def Def (p : ℕ) (a b c : ℤ) : Prop :=
  ∃ r : ℤ, (p : ℤ) ^ 2 ∣ cub a b c r ∧ (p : ℤ) ∣ 3 * r ^ 2 + 2 * a * r + b

theorem zmod_zero {p : ℕ} {n : ℤ} : (n : ZMod p) = 0 ↔ (p : ℤ) ∣ n :=
  ZMod.intCast_zmod_eq_zero_iff_dvd n p

theorem exists_inv {p : ℕ} [Fact p.Prime] {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    ∃ m : ℤ, (p : ℤ) ∣ m * n - 1 :=
  ⟨((n : ZMod p)⁻¹).val, by
    rw [← zmod_zero]; push_cast
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ (mt zmod_zero.1 h), sub_self]⟩

/-- The properties of the set of `(i, j, k)` with `p ∣ i + j w + k w²`. -/
structure Dv (p : ℕ) (a b c : ℤ) (S : ℤ → ℤ → ℤ → Prop) : Prop where
  add : ∀ {i j k i' j' k'}, S i j k → S i' j' k' → S (i + i') (j + j') (k + k')
  smul : ∀ (m : ℤ) {i j k}, S i j k → S (m * i) (m * j) (m * k)
  mulw : ∀ {i j k}, S i j k → S (-c * k) (i - b * k) (j - a * k)
  zero : ∀ {i j k}, (p : ℤ) ∣ i → (p : ℤ) ∣ j → (p : ℤ) ∣ k → S i j k
  const : ∀ {i}, S i 0 0 → (p : ℤ) ∣ i
  lin : ∀ {r}, S (-r) 1 0 → (p : ℤ) ^ 2 ∣ cub a b c r ∧ (p : ℤ) ∣ 3 * r ^ 2 + 2 * a * r + b
  quad : ∀ {r}, S (r ^ 2 + a * r + b) (a + r) 1 →
    (p : ℤ) ^ 2 ∣ cub a b c r ∧ (p : ℤ) ∣ 3 * r ^ 2 + 2 * a * r + b

namespace Dv

variable {p : ℕ} {a b c : ℤ} {S : ℤ → ℤ → ℤ → Prop} (h : Dv p a b c S)
include h

theorem congr {i j k i' j' k' : ℤ} (hs : S i j k) (hi : (p : ℤ) ∣ i' - i) (hj : (p : ℤ) ∣ j' - j)
    (hk : (p : ℤ) ∣ k' - k) : S i' j' k' := by
  simpa using h.add hs (h.zero hi hj hk)

theorem eq {i j k i' j' k' : ℤ} (hs : S i j k) (hi : i = i') (hj : j = j') (hk : k = k') :
    S i' j' k' := hi ▸ hj ▸ hk ▸ hs

variable [Fact p.Prime]

theorem of_lin {i j : ℤ} (hs : S i j 0) (hj : ¬ (p : ℤ) ∣ j) :
    ∃ r, S (-r) 1 0 ∧ (p : ℤ) ^ 2 ∣ cub a b c r ∧ (p : ℤ) ∣ 3 * r ^ 2 + 2 * a * r + b := by
  obtain ⟨m, hm⟩ := exists_inv hj
  have : S (-(-(m * i))) 1 0 := h.congr (h.smul m hs) (by simp) (by
    convert (dvd_neg.2 hm) using 1; ring) (by simp)
  exact ⟨_, this, h.lin this⟩

/-- Dedekind's criterion for cubics, with a normalized witness. -/
theorem crit {i j k : ℤ} (hs : S i j k) (hn : ¬ ((p : ℤ) ∣ i ∧ (p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) :
    Def p a b c ∧ ((∃ r, S (-r) 1 0) ∨ ∃ r, S (r ^ 2 + a * r + b) (a + r) 1) := by
  have lin : ∀ {i j}, S i j 0 → ¬ (p : ℤ) ∣ j →
      Def p a b c ∧ ((∃ r, S (-r) 1 0) ∨ ∃ r, S (r ^ 2 + a * r + b) (a + r) 1) := fun hs hj => by
    obtain ⟨r, h1, h2⟩ := h.of_lin hs hj
    exact ⟨⟨r, h2⟩, Or.inl ⟨r, h1⟩⟩
  by_cases hk : (p : ℤ) ∣ k
  · have hs' : S i j 0 := h.congr hs (by simp) (by simp) (by simpa using hk)
    by_cases hj : (p : ℤ) ∣ j
    · exact absurd ⟨h.const (h.congr hs' (by simp) (by simpa using hj) (by simp)), hj, hk⟩ hn
    · exact lin hs' hj
  obtain ⟨m, hm⟩ := exists_inv hk
  set r := m * j - a with hr
  set e := m * i - (r ^ 2 + a * r + b) with he
  have hs' : S (r ^ 2 + a * r + b + e) (a + r) 1 := h.congr (h.smul m hs)
    (by rw [he]; simp) (by rw [hr]; simp) (by convert (dvd_neg.2 hm) using 1; ring)
  by_cases hep : (p : ℤ) ∣ e
  · have : S (r ^ 2 + a * r + b) (a + r) 1 := h.congr hs' (by simpa using hep) (by simp) (by simp)
    exact ⟨⟨r, h.quad this⟩, Or.inr ⟨r, this⟩⟩
  · refine lin (i := -e * r - cub a b c r) (j := e) (h.eq (h.add (h.mulw hs') (h.smul (-r) hs'))
      ?_ ?_ ?_) hep <;> (try unfold cub) <;> ring

end Dv

variable {L : Type} [Field L] [NumberField L]

/-- The element of `ℤ[u]` with coordinates `(i, j, k)`. -/
def z3 (u : 𝓞 L) (i j k : ℤ) : 𝓞 L := el u i j k

theorem coe_z3 (u : 𝓞 L) (i j k : ℤ) : ((z3 u i j k : 𝓞 L) : L) = el (u : L) i j k := by
  simp [z3, el]

theorem z3_mulw {a b c : ℤ} {u : 𝓞 L} (hu : cub (a : 𝓞 L) b c u = 0) (i j k : ℤ) :
    z3 u (-c * k) (i - b * k) (j - a * k) = u * z3 u i j k := by
  unfold z3 el; unfold cub at hu; push_cast; linear_combination -(k : 𝓞 L) * hu

theorem dvd_z3 {p : ℤ} (u : 𝓞 L) {i j k : ℤ} (hi : p ∣ i) (hj : p ∣ j) (hk : p ∣ k) :
    (p : 𝓞 L) ∣ z3 u i j k := by
  obtain ⟨i, rfl⟩ := hi; obtain ⟨j, rfl⟩ := hj; obtain ⟨k, rfl⟩ := hk
  exact ⟨z3 u i j k, by unfold z3 el; push_cast; ring⟩

theorem int_dvd_of_dvd' {p n : ℤ} (h : (p : 𝓞 L) ∣ (n : 𝓞 L)) : p ∣ n := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using h
  obtain ⟨y, hy⟩ := h
  have hp' : (p : L) ≠ 0 := Int.cast_ne_zero.2 hp
  have hy' : (n : L) = p * y := by simpa using congrArg (algebraMap (𝓞 L) L) hy
  have h1 : IsIntegral ℤ ((n : ℚ) / p) := by
    rw [← isIntegral_algebraMap_iff (B := L)]
    convert y.isIntegral_coe
    simp only [map_div₀, map_intCast]
    rw [hy']; field_simp
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  refine ⟨q, ?_⟩
  have : (n : ℚ) = p * q := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ q from rfl, hq]; field_simp
  exact_mod_cast this

namespace Emb

variable (E : Emb L) {a b c : ℤ} {u : 𝓞 L}

theorem inv_lin (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) (r : ℤ) :
    E.tr (z3 u (-r) 1 0) = (-(3 * r + a) : ℤ) ∧
      E.md (z3 u (-r) 1 0) = (3 * r ^ 2 + 2 * a * r + b : ℤ) ∧
      E.nm (z3 u (-r) 1 0) = (-cub a b c r : ℤ) := by
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno (cub_coe hu)
  simp only [tr, md, nm] at ha hb hc
  simp only [coe_z3, tr, md, nm, el, cub, map_add, map_mul, map_pow, map_intCast]
  push_cast
  rw [ha, hb, hc]
  refine ⟨by ring, by ring, by ring⟩

theorem inv_quad (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) (r : ℤ) :
    E.tr (z3 u (r ^ 2 + a * r + b) (a + r) 1) = (3 * r ^ 2 + 2 * a * r + b : ℤ) ∧
      E.md (z3 u (r ^ 2 + a * r + b) (a + r) 1) = ((3 * r + a) * cub a b c r : ℤ) ∧
      E.nm (z3 u (r ^ 2 + a * r + b) (a + r) 1) = (cub a b c r ^ 2 : ℤ) := by
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno (cub_coe hu)
  simp only [tr, md, nm] at ha hb hc
  simp only [coe_z3, tr, md, nm, el, cub, map_add, map_mul, map_pow, map_intCast]
  push_cast
  rw [ha, hb, hc]
  refine ⟨by ring, by ring, by ring⟩

include E in
theorem dv {p : ℕ} (hp : p.Prime) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    Dv p a b c fun i j k => ((p : ℤ) : 𝓞 L) ∣ z3 u i j k where
  add h1 h2 := by convert dvd_add h1 h2 using 1; unfold z3 el; push_cast; ring
  smul m i j k h := by convert h.mul_left (m : 𝓞 L) using 1; unfold z3 el; push_cast; ring
  mulw h := by rw [z3_mulw hu]; exact h.mul_left _
  zero := dvd_z3 u
  const h := int_dvd_of_dvd' (by simpa [z3, el] using h)
  lin {r} h := by
    obtain ⟨h1, h2, h3⟩ := E.inv_lin hno hu r
    obtain ⟨-, h2, h3⟩ := E.dvd_inv h h1 h2 h3
    exact ⟨(pow_dvd_pow _ (by norm_num)).trans (dvd_neg.1 h3), (dvd_pow_self _ two_ne_zero).trans h2⟩
  quad {r} h := by
    obtain ⟨h1, h2, h3⟩ := E.inv_quad hno hu r
    obtain ⟨h1, -, h3⟩ := E.dvd_inv h h1 h2 h3
    refine ⟨?_, h1⟩
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    obtain ⟨d, hd⟩ := hpr.dvd_of_dvd_pow ((dvd_pow_self _ three_ne_zero).trans h3)
    rw [hd] at h3 ⊢
    have : (p : ℤ) ^ 2 * p ∣ (p : ℤ) ^ 2 * d ^ 2 := by
      convert h3 using 1 <;> ring
    have := hpr.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero 2 hpr.ne_zero)).1 this)
    rw [pow_two]; exact mul_dvd_mul_left _ this

/-- A witness of nonmaximality at `p`. -/
def Wit (p : ℕ) (a b : ℤ) (u : 𝓞 L) : Prop :=
  (∃ r, ((p : ℤ) : 𝓞 L) ∣ z3 u (-r) 1 0) ∨
    ∃ r, ((p : ℤ) : 𝓞 L) ∣ z3 u (r ^ 2 + a * r + b) (a + r) 1

include E in
theorem crit {p : ℕ} (hp : p.Prime) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0)
    {i j k : ℤ} (hs : ((p : ℤ) : 𝓞 L) ∣ z3 u i j k)
    (hn : ¬ ((p : ℤ) ∣ i ∧ (p : ℤ) ∣ j ∧ (p : ℤ) ∣ k)) : Def p a b c ∧ Wit p a b u :=
  haveI : Fact p.Prime := ⟨hp⟩
  (E.dv hp hno hu).crit hs hn

include E in
theorem dsc_ne (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) : dsc a b c ≠ 0 := by
  intro h0
  have h := E.dl_pow hno (cub_coe hu)
  rw [h0, Int.cast_zero] at h
  have hi := E.v_inj hno (cub_coe hu)
  have h' : (E.σ 0 u - E.σ 1 u) * (E.σ 0 u - E.σ 2 u) * (E.σ 1 u - E.σ 2 u) = 0 := by
    rw [← pow_eq_zero_iff two_ne_zero, ← h]; simp only [dl, det3, map_one, map_pow]; ring
  simp only [mul_eq_zero, sub_eq_zero] at h'
  rcases h' with (h' | h') | h' <;> exact absurd (hi h') (by decide)

include E in
theorem discr_le_of_wit {p : ℕ} (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0)
    (hw : Wit p a b u) : (p : ℤ) ^ 2 * |discr L| ≤ |dsc a b c| := by
  have hD := E.dl_pow hno (cub_coe hu)
  rcases hw with ⟨r, y, hy⟩ | ⟨r, y, hy⟩
  · refine E.discr_le (x := 1) (y := y) (z := u ^ 2) (E.dsc_ne hno hu) ?_
    have hy' : (p : L) * y = el (u : L) ((-r : ℤ) : L) ((1 : ℤ) : L) ((0 : ℤ) : L) := by
      rw [← coe_z3, hy]; simp
    have : (p : ℝ) * E.dl 1 y ((u : L) ^ 2) = E.dl 1 u (u ^ 2) := by
      have : (p : ℝ) * E.dl 1 y ((u : L) ^ 2) = E.dl 1 (p * y) ((u : L) ^ 2) := by
        simp only [dl, det3, map_mul, map_natCast]; ring
      rw [this, hy']; simp only [dl, det3, el, map_add, map_mul, map_pow, map_intCast, map_one]
      push_cast; ring
    rw [← hD, ← this]; push_cast; ring
  · refine E.discr_le (x := 1) (y := u) (z := y) (E.dsc_ne hno hu) ?_
    have hy' : (p : L) * y = el (u : L) ((r ^ 2 + a * r + b : ℤ) : L) ((a + r : ℤ) : L)
        ((1 : ℤ) : L) := by
      rw [← coe_z3, hy]; simp
    have : (p : ℝ) * E.dl 1 u y = E.dl 1 u (u ^ 2) := by
      have : (p : ℝ) * E.dl 1 u y = E.dl 1 u (p * y) := by
        simp only [dl, det3, map_mul, map_natCast]; ring
      rw [this, hy']; simp only [dl, det3, el, map_add, map_mul, map_pow, map_intCast, map_one]
      push_cast; ring
    rw [← hD, ← this]; push_cast; ring

end Emb

/-- `ℤ[u] = O_L`. -/
def Maximal (u : 𝓞 L) : Prop := ∀ y : 𝓞 L, ∃ i j k : ℤ, y = z3 u i j k

/-- If `ℤ[u]` is not maximal there is a witness at some prime. -/
theorem exists_crit (E : Emb L) {a b c : ℤ} {u : 𝓞 L} (hno : NoRoot a b c)
    (hu : cub (a : 𝓞 L) b c u = 0) (hm : ¬ Maximal u) :
    ∃ p : ℕ, p.Prime ∧ Def p a b c ∧ Emb.Wit p a b u := by
  classical
  unfold Maximal at hm
  push Not at hm
  obtain ⟨y, hy⟩ := hm
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ i j k : ℤ, (m : 𝓞 L) * y = z3 u i j k := by
    obtain ⟨i, j, k, h⟩ := exists_el E.deg hno (cub_coe hu) (y : L)
    refine ⟨i.den * j.den * k.den, by positivity, i.num * j.den * k.den, j.num * i.den * k.den,
      k.num * i.den * j.den, RingOfIntegers.coe_injective ?_⟩
    have q : ∀ q : ℚ, (q.num : L) = q * q.den := fun q => by
      exact_mod_cast (Rat.mul_den_eq_num q).symm
    change (((i.den * j.den * k.den : ℕ) : 𝓞 L) * y : 𝓞 L) = ((z3 u _ _ _ : 𝓞 L) : L)
    rw [coe_z3]; push_cast
    unfold el at h ⊢; rw [q i, q j, q k]
    linear_combination (i.den * j.den * k.den : L) * h
  obtain ⟨hm0, i, j, k, hz⟩ := Nat.find_spec hex
  set m := Nat.find hex with hmdef
  have hm1 : m ≠ 1 := by rintro e; rw [e] at hz; exact hy i j k (by simpa using hz)
  obtain ⟨p, hp, m', hm'⟩ := Nat.exists_prime_and_dvd hm1
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun e => by rw [e] at hm'; omega
  refine ⟨p, hp, E.crit hp hno hu (i := i) (j := j) (k := k) ⟨m' * y, ?_⟩ ?_⟩
  · rw [← hz, hm']; push_cast; ring
  rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
  refine Nat.find_min hex (m := m') ?_ ⟨hm'0, i, j, k, ?_⟩
  · change m' < m
    rw [hm']; exact lt_mul_of_one_lt_left hm'0 hp.one_lt
  · apply mul_left_cancel₀ (show (p : 𝓞 L) ≠ 0 from Nat.cast_ne_zero.2 hp.ne_zero)
    rw [← mul_assoc, ← Nat.cast_mul, ← hm', hz]; unfold z3 el; push_cast; ring

/-- A deficient cubic has vanishing discriminant modulo `p`. -/
theorem Def.dvd_dsc {p : ℕ} {a b c : ℤ} (h : Def p a b c) : (p : ℤ) ∣ dsc a b c := by
  obtain ⟨r, h1, h2⟩ := h
  have h1 : (p : ℤ) ∣ cub a b c r := (dvd_pow_self _ two_ne_zero).trans h1
  set A := 3 * r + a
  set B := 3 * r ^ 2 + 2 * a * r + b
  set C := cub a b c r
  have : dsc a b c = B ^ 2 * (A ^ 2 - 4 * B) + C * (18 * A * B - 4 * A ^ 3 - 27 * C) := by
    simp only [dsc, CubicKernel.Core.disc3, A, B, C, cub]; ring
  rw [this]
  exact dvd_add ((h2.trans (dvd_pow_self B two_ne_zero)).mul_right _) (h1.mul_right _)

end

end CubicKernel.Arith.Sv
