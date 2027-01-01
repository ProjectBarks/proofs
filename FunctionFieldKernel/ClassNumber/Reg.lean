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

public import FunctionFieldKernel.ClassNumber.Classes

/-! The degree at one place above infinity of a real quadratic order `k[X][√F]`, Pell's
equation, and the bound for the number of ideals of one class. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset
open scoped QuadraticAlgebra WithZero

noncomputable section

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-- A square root `ρ` of `F` in a valued field extending `(k[X], deg)`, with polynomial
approximations. -/
structure Split (F : k[X]) where
  K : Type
  [fld : Field K]
  v : Valuation K ℤᵐ⁰
  ι : k[X] →+* K
  v_ι : ∀ f : k[X], f ≠ 0 → v (ι f) = WithZero.exp (f.natDegree : ℤ)
  ρ : K
  sq : ρ * ρ = ι F
  approx : ∀ (b : k[X]) (N : ℕ), ∃ r : k[X], v (ι r - ι (b * X ^ N) * ρ) < 1

attribute [instance] Split.fld

variable {F : k[X]}

/-- The embedding `√F ↦ ρ`. -/
def ev {K : Type} [CommRing K] (ι : k[X] →+* K) (ρ : K) (h : ρ * ρ = ι F) : QR F →+* K where
  toFun w := ι w.re + ι w.im * ρ
  map_one' := by simp
  map_mul' x y := by simp; linear_combination (-(ι x.im * ι y.im)) * h
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem ev_apply {K : Type} [CommRing K] (ι : k[X] →+* K) (ρ : K) (h : ρ * ρ = ι F) (w : QR F) :
    ev ι ρ h w = ι w.re + ι w.im * ρ := rfl

theorem ev_smul {K : Type} [CommRing K] (ι : k[X] →+* K) (ρ : K) (h : ρ * ρ = ι F) (c : k[X])
    (w : QR F) : ev ι ρ h (c • w) = ι c * ev ι ρ h w := by
  simp [ev_apply]; ring

theorem ev_star {K : Type} [CommRing K] (ι : k[X] →+* K) (ρ : K) (h : ρ * ρ = ι F) (w : QR F) :
    ev ι ρ h (star w) = ι w.re - ι w.im * ρ := by
  simp [ev_apply]; ring

theorem nm_mul (w z : QR F) : nm (w * z) = nm w * nm z := by simp [nm]; ring
theorem nm_star (w : QR F) : nm (star w) = nm w := by simp [nm]
theorem nm_smul (c : k[X]) (w : QR F) : nm (c • w) = c ^ 2 * nm w := by simp [nm]; ring
theorem nm_one : nm (1 : QR F) = 1 := by simp [nm]

theorem nm_pow (w : QR F) (n : ℕ) : nm (w ^ n) = nm w ^ n := by
  induction n with
  | zero => simp [nm_one]
  | succ n ih => rw [pow_succ, nm_mul, ih, pow_succ]

theorem ne_zero_of_nm {w : QR F} (h : nm w ≠ 0) : w ≠ 0 := by rintro rfl; simp [nm] at h

theorem star_ne {w : QR F} (h : w ≠ 0) : star w ≠ 0 := by simpa using h

theorem two_poly (h2 : (2 : k) ≠ 0) : (2 : k[X]) ≠ 0 := by
  rw [← C_ofNat]; exact C_ne_zero.2 h2

theorem deg_two : (2 : k[X]).natDegree = 0 := by rw [← C_ofNat, natDegree_C]

namespace Split

variable (E : Split F)

/-- `√F ↦ ρ`. -/
def φ : QR F →+* E.K := ev E.ι E.ρ E.sq

/-- The degree of `w` at the chosen place above infinity. -/
def s (w : QR F) : ℤ := WithZero.log (E.v (E.φ w))

theorem φ_smul_one (c : k[X]) : E.φ (c • 1) = E.ι c := by
  rw [φ, ev_smul, map_one, mul_one]

theorem φ_mul_star (w : QR F) : E.φ w * E.φ (star w) = E.ι (nm w) := by
  rw [← map_mul, mul_star_nm, φ_smul_one]

variable {E}

theorem φ_ne (hF : ∀ g : k[X], g ^ 2 ≠ F) {w : QR F} (hw : w ≠ 0) : E.v (E.φ w) ≠ 0 := by
  intro h
  have := congrArg E.v (E.φ_mul_star w)
  rw [map_mul, h, zero_mul, E.v_ι _ (nm_ne_zero hF hw)] at this
  exact WithZero.exp_ne_zero this.symm

theorem s_add (hF : ∀ g : k[X], g ^ 2 ≠ F) {w : QR F} (hw : w ≠ 0) :
    E.s w + E.s (star w) = (nm w).natDegree := by
  rw [s, s, ← WithZero.log_mul (φ_ne hF hw) (φ_ne hF (star_ne hw)), ← map_mul, φ_mul_star,
    E.v_ι _ (nm_ne_zero hF hw), WithZero.log_exp]

theorem s_mul (hF : ∀ g : k[X], g ^ 2 ≠ F) {w z : QR F} (hw : w ≠ 0) (hz : z ≠ 0) :
    E.s (w * z) = E.s w + E.s z := by
  rw [s, s, s, map_mul, map_mul, WithZero.log_mul (φ_ne hF hw) (φ_ne hF hz)]

theorem s_one : E.s 1 = 0 := by simp [s]

theorem s_pow (hF : ∀ g : k[X], g ^ 2 ≠ F) {w : QR F} (hw : w ≠ 0) (n : ℕ) :
    E.s (w ^ n) = n * E.s w := by
  induction n with
  | zero => simp [s_one]
  | succ n ih =>
    have : w ^ n ≠ 0 := ne_zero_of_nm (by rw [nm_pow]; exact pow_ne_zero _ (nm_ne_zero hF hw))
    rw [pow_succ, s_mul hF this hw, ih]; push_cast; ring

theorem v_ι_le {f : k[X]} {A : ℤ} : E.v (E.ι f) ≤ WithZero.exp A ↔ Dl f A := by
  by_cases hf : f = 0
  · simp [hf, Dl]
  · rw [E.v_ι f hf]; simp [Dl, hf]

theorem v_two (h2 : (2 : k) ≠ 0) : E.v (E.ι 2) = 1 := by
  rw [E.v_ι _ (two_poly h2), deg_two]; rfl

theorem v_ρ_sq : E.v E.ρ * E.v E.ρ = E.v (E.ι F) := by rw [← map_mul, E.sq]

theorem v_ρ (hF0 : F ≠ 0) {m : ℕ} (hm : F.natDegree = 2 * m) : E.v E.ρ = WithZero.exp (m : ℤ) := by
  have h := v_ρ_sq (E := E)
  rw [E.v_ι _ hF0, hm] at h
  have h0 : E.v E.ρ ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact WithZero.exp_ne_zero h.symm
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_add, WithZero.exp_inj] at h
  rw [WithZero.exp_inj]; push_cast at h; omega

/-- `sz w` is the larger of the two degrees above infinity. -/
theorem bd_iff_v (h2 : (2 : k) ≠ 0) (hF0 : F ≠ 0) {m : ℕ} (hm : F.natDegree = 2 * m)
    (w : QR F) (A : ℤ) :
    Bd A w ↔ E.v (E.φ w) ≤ WithZero.exp A ∧ E.v (E.φ (star w)) ≤ WithZero.exp A := by
  have hh : hf2 F = m := by unfold hf2; omega
  have e1 : E.φ w = E.ι w.re + E.ι w.im * E.ρ := rfl
  have e2 : E.φ (star w) = E.ι w.re - E.ι w.im * E.ρ := ev_star _ _ _ _
  have him : E.v (E.ι w.im * E.ρ) ≤ WithZero.exp A ↔ Dl w.im (A - m) := by
    rw [map_mul, v_ρ hF0 hm, ← v_ι_le (E := E), ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub]
  rw [Bd, hh, ← v_ι_le (E := E), ← him]
  constructor
  · rintro ⟨a, b⟩; rw [e1, e2]; exact ⟨E.v.map_add_le a b, E.v.map_sub_le a b⟩
  · rintro ⟨a, b⟩
    constructor
    · have := E.v.map_add_le a b
      rwa [e1, e2, show E.ι w.re + E.ι w.im * E.ρ + (E.ι w.re - E.ι w.im * E.ρ) =
        E.ι 2 * E.ι w.re by rw [map_ofNat]; ring, map_mul, v_two h2, one_mul] at this
    · have := E.v.map_sub_le a b
      rwa [e1, e2, show E.ι w.re + E.ι w.im * E.ρ - (E.ι w.re - E.ι w.im * E.ρ) =
        E.ι 2 * (E.ι w.im * E.ρ) by rw [map_ofNat]; ring, map_mul, v_two h2, one_mul] at this

theorem bd_iff_s (h2 : (2 : k) ≠ 0) (hF : ∀ g : k[X], g ^ 2 ≠ F) {m : ℕ}
    (hm : F.natDegree = 2 * m) {w : QR F} (hw : w ≠ 0) (A : ℤ) :
    Bd A w ↔ E.s w ≤ A ∧ E.s (star w) ≤ A := by
  have hF0 : F ≠ 0 := fun h => hF 0 (by simp [h])
  rw [bd_iff_v (E := E) h2 hF0 hm, s, s, WithZero.log_le_iff_le_exp (φ_ne hF hw),
    WithZero.log_le_iff_le_exp (φ_ne hF (star_ne hw))]

/-! ### Pell's equation -/

/-- Elements of bounded norm and arbitrarily large degree. -/
theorem exists_small_nm (E : Split F) (h2 : (2 : k) ≠ 0) (hF : ∀ g : k[X], g ^ 2 ≠ F) {m : ℕ}
    (hm : F.natDegree = 2 * m) (n : ℕ) :
    ∃ w : QR F, w.im ≠ 0 ∧ n ≤ w.im.natDegree + m + 1 ∧ (nm w).natDegree ≤ m + 1 := by
  set N := 2 * n + 2 with hN
  obtain ⟨r, hr⟩ := E.approx 1 N
  rw [one_mul] at hr
  set W : k[X] := X ^ N with hW
  have hWm : W.Monic := monic_X_pow N
  have hW0 : W ≠ 0 := hWm.ne_zero
  have vW : E.v (E.ι W) = WithZero.exp (N : ℤ) := by rw [E.v_ι _ hW0, hW, natDegree_X_pow]
  let win : k[X] → Fin (n + 1) → k := fun b i => ((b * r) %ₘ W).coeff (n + 1 + i)
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := low k (n + 2)) (t := (univ : Finset (Fin (n + 1) → k))) (f := win)
    (by rw [card_low, card_univ, Fintype.card_fun, Fintype.card_fin]
        exact Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.lt_succ_self _)) fun _ _ => mem_univ _
  set b := b₁ - b₂ with hbdef
  set a := (b₁ * r) /ₘ W - (b₂ * r) /ₘ W with hadef
  set t := (b₁ * r) %ₘ W - (b₂ * r) %ₘ W with htdef
  have hb0 : b ≠ 0 := sub_ne_zero.2 hne
  have hbd : b.natDegree ≤ n + 1 := Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hb0).2
    ((degree_sub_le _ _).trans_lt (max_lt (mem_low.1 hb₁) (mem_low.1 hb₂))))
  have hsplit : a * W = b * r - t := by
    have h1 := modByMonic_add_div (b₁ * r) W
    have h3 := modByMonic_add_div (b₂ * r) W
    rw [hbdef, hadef, htdef]; linear_combination h1 - h3
  have ht : E.v (E.ι t) ≤ WithZero.exp (n : ℤ) := by
    rw [v_ι_le]; right
    have : t.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      by_cases hiN : i < N
      · have := congrFun heq ⟨i - (n + 1), by omega⟩
        simp only [win, show n + 1 + (i - (n + 1)) = i by omega] at this
        rw [htdef, coeff_sub, this, sub_self]
      · have c : ∀ b : k[X], ((b * r) %ₘ W).coeff i = 0 := fun b =>
          (degree_lt_iff_coeff_zero _ N).1 (by simpa [hW] using degree_modByMonic_lt (b * r) hWm) i
            (by omega)
        rw [htdef, coeff_sub, c, c, sub_self]
    exact_mod_cast this
  let w : QR F := ⟨a, -b⟩
  have hw : w ≠ 0 := fun h => hb0 (neg_eq_zero.1 (congrArg QuadraticAlgebra.im h))
  have e : E.ι W * E.φ w = E.ι b * (E.ι r - E.ι W * E.ρ) - E.ι t := by
    have := congrArg E.ι hsplit
    simp only [map_mul, map_sub] at this
    change E.ι W * (E.ι a + E.ι (-b) * E.ρ) = _
    rw [map_neg]; linear_combination this
  have hs : E.s w ≤ -n - 1 := by
    have : E.v (E.ι W * E.φ w) ≤ WithZero.exp ((n + 1 : ℕ) : ℤ) := by
      rw [e]
      refine E.v.map_sub_le ?_ (ht.trans (by rw [WithZero.exp_le_exp]; omega))
      rw [map_mul, E.v_ι _ hb0]
      exact (mul_le_of_le_one_right' hr.le).trans (by rw [WithZero.exp_le_exp]; omega)
    rw [map_mul, vW, ← WithZero.exp_log (φ_ne hF hw), ← WithZero.exp_add,
      WithZero.exp_le_exp] at this
    unfold s; omega
  have hF0 : F ≠ 0 := fun h => hF 0 (by simp [h])
  have hs' : E.s (star w) ≤ b.natDegree + m := by
    have h1 : E.v (E.φ w) ≤ WithZero.exp ((b.natDegree + m : ℕ) : ℤ) := by
      rw [← WithZero.log_le_iff_le_exp (φ_ne hF hw)]; unfold s at hs; push_cast; omega
    have h3 : E.v (E.ι (2 * b) * E.ρ) ≤ WithZero.exp ((b.natDegree + m : ℕ) : ℤ) := by
      rw [map_mul, map_mul, map_mul, v_two h2, one_mul, E.v_ι _ hb0, v_ρ hF0 hm,
        ← WithZero.exp_add]; push_cast; rfl
    have h4 : E.φ (star w) = E.φ w + E.ι (2 * b) * E.ρ := by
      rw [φ, ev_star, ev_apply]; simp only [w, map_neg, map_mul, map_ofNat]; ring
    have h5 := E.v.map_add_le h1 h3
    rw [← h4, ← WithZero.log_le_iff_le_exp (φ_ne hF (star_ne hw))] at h5
    unfold s; push_cast at h5; exact h5
  have hsum := s_add (E := E) hF hw
  refine ⟨w, neg_ne_zero.2 hb0, ?_, by omega⟩
  simp only [w, natDegree_neg]; omega

/-- Two congruent elements of equal norm give a unit. -/
theorem pell_combine {x y : QR F} (hM : nm y ≠ 0) (e0 : nm x = nm y)
    (e1 : x.re % nm y = y.re % nm y) (e2 : x.im % nm y = y.im % nm y)
    (hne : x.im.natDegree ≠ y.im.natDegree) : ∃ u : QR F, u.im ≠ 0 ∧ nm u = 1 := by
  set M := nm y with hMdef
  have dvd : ∀ f g : k[X], f % M = g % M → M ∣ f - g := fun f g h =>
    ⟨f / M - g / M, by
      linear_combination EuclideanDomain.mod_add_div g M - EuclideanDomain.mod_add_div f M + h⟩
  obtain ⟨p, hp⟩ := dvd _ _ e1
  obtain ⟨q, hq⟩ := dvd _ _ e2
  let d : QR F := ⟨p, q⟩
  have hd : x = y + M • d := by
    apply QuadraticAlgebra.ext
    · change x.re = y.re + M * p; linear_combination hp
    · change x.im = y.im + M * q; linear_combination hq
  have e : M • (1 + d * star y) = x * star y := by
    rw [smul_add, ← smul_mul_assoc, hd, add_mul, mul_star_nm]
  refine ⟨1 + d * star y, fun h0 => hne ?_, mul_right_cancel₀ (mul_ne_zero hM hM) ?_⟩
  · have e' : (x * star y).im = 0 := by rw [← e, QuadraticAlgebra.im_smul, h0, smul_zero]
    have e3 : (x.im ^ 2 - y.im ^ 2) * M = 0 := by
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at e'
      unfold nm at e0 hMdef
      linear_combination (x.im ^ 2) * hMdef + (y.im ^ 2) * e0 +
        (x.im * y.re + x.re * y.im) * e'
    have := congrArg natDegree (sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_right hM))
    rw [natDegree_pow, natDegree_pow] at this
    omega
  · have := congrArg nm e
    rw [nm_smul, nm_mul, nm_star, e0] at this
    linear_combination this

/-- **Pell's equation.** -/
theorem exists_pell (E : Split F) (h2 : (2 : k) ≠ 0) (hF : ∀ g : k[X], g ^ 2 ≠ F) {m : ℕ}
    (hm : F.natDegree = 2 * m) : ∃ u : QR F, u.im ≠ 0 ∧ nm u = 1 := by
  choose w hw hbig hsmall using exists_small_nm E h2 hF hm
  have hM0 : ∀ i, nm (w i) ≠ 0 := fun i => nm_ne_zero hF fun h => hw i (by rw [h]; rfl)
  let key : ℕ → k[X] × k[X] × k[X] := fun i =>
    (nm (w i), (w i).re % nm (w i), (w i).im % nm (w i))
  let T : Finset (k[X] × k[X] × k[X]) := low k (m + 2) ×ˢ low k (m + 2) ×ˢ low k (m + 2)
  have hmem : ∀ i, key i ∈ T := fun i => by
    have d : (nm (w i)).degree < ((m + 2 : ℕ) : WithBot ℕ) :=
      (natDegree_lt_iff_degree_lt (hM0 i)).1 (Nat.lt_succ_of_le (hsmall i))
    exact mem_product.2 ⟨mem_low.2 d, mem_product.2
      ⟨mem_low.2 ((degree_mod_lt _ (hM0 i)).trans d), mem_low.2 ((degree_mod_lt _ (hM0 i)).trans d)⟩⟩
  classical
  let bd : k[X] × k[X] × k[X] → ℕ := fun t =>
    if h : ∃ i, key i = t then (w h.choose).im.natDegree else 0
  obtain ⟨n, hn⟩ : ∃ n, n = T.sup bd + m + 2 := ⟨_, rfl⟩
  have hex : ∃ i, key i = key n := ⟨n, rfl⟩
  have hle : (w hex.choose).im.natDegree ≤ T.sup bd := by
    have := le_sup (f := bd) (hmem n)
    simpa only [bd, dif_pos hex] using this
  have hbn := hbig n
  obtain ⟨e0, e1, e2⟩ : nm (w hex.choose) = nm (w n) ∧
      (w hex.choose).re % nm (w hex.choose) = (w n).re % nm (w n) ∧
      (w hex.choose).im % nm (w hex.choose) = (w n).im % nm (w n) := by
    simpa only [key, Prod.mk.injEq] using hex.choose_spec
  rw [e0] at e1 e2
  exact pell_combine (hM0 n) e0 e1 e2 (by omega)

end Split

end

end ClassNumber
