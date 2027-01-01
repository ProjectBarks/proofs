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

public import FunctionFieldKernel.ClassNumber.Reg

/-! The number of prime ideals of a fixed degree in one ideal class is at most
`O(R) q^(n - deg F / 2)`, where `R` is the regulator. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset
open scoped QuadraticAlgebra

noncomputable section

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {F : k[X]}

theorem Mem.add {I : k[X] × k[X]} {w v : QR F} (h : Mem I w) (h' : Mem I v) : Mem I (w + v) := by
  unfold Mem at *; convert dvd_add h h' using 1; simp; ring

theorem Mem.mul {I : k[X] × k[X]} (hI : IsIdl F I) {w : QR F} (h : Mem I w) (z : QR F) :
    Mem I (z * w) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨u, hu⟩ := hI.dvd
  refine ⟨(z.re - I.2 * z.im) * s - u * z.im * w.im, ?_⟩
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  linear_combination (z.re - I.2 * z.im) * hs - z.im * w.im * hu

/-- `w I = a I'`, where `a = I.1`. -/
def Tr (I I' : k[X] × k[X]) (w : QR F) : Prop :=
  (∀ u, Mem I u → ∃ z, w * u = I.1 • z) ∧ ∀ z, Mem I' z ↔ ∃ u, Mem I u ∧ w * u = I.1 • z

theorem carries_normal (hF : ∀ g : k[X], g ^ 2 ≠ F) {I I' : k[X] × k[X]} (hI : IsIdl F I)
    (hI' : IsIdl F I') {α β : QR F} (h : Carries I I' α β) : ∃ w : QR F, Tr I I' w := by
  obtain ⟨hβ, h1, h2⟩ := h
  obtain ⟨w, hw', hw⟩ := h1 _ (Or.inl rfl)
  obtain ⟨v, hv, e'⟩ := h1 _ (Or.inr rfl)
  have ha := hI.monic.ne_zero
  have key : ∀ u z, α * u = β * z ↔ w * u = I.1 • z := by
    intro u z
    have e : β * (w * u) = I.1 • (α * u) := by
      rw [← mul_assoc, ← hw, mul_smul_comm, mul_one, smul_mul_assoc]
    constructor
    · intro e'; apply cancel_nm hF hβ; rw [e, e', mul_smul_comm]
    · intro e'; apply cancel_smul ha; rw [← e, e', mul_smul_comm]
  have fwd : ∀ u, Mem I u → ∃ z, Mem I' z ∧ w * u = I.1 • z := by
    rintro u ⟨t, ht⟩
    refine ⟨t • w + u.im • v, (hw'.smul t).add (hv.smul _), ?_⟩
    have eu : u = t • I.1 • 1 + u.im • (⟨I.2, 1⟩ : QR F) := by
      apply QuadraticAlgebra.ext
      · simp; linear_combination ht
      · simp
    rw [smul_add, smul_comm I.1 u.im, ← (key _ _).1 e']
    conv_lhs => rw [eu]
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one, smul_comm t]
  refine ⟨w, fun u hu => (fwd u hu).imp fun _ h => h.2, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨u, hu, e⟩ := h2 z hz; exact ⟨u, hu, (key _ _).1 e⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨v, hv, e'⟩ := fwd u hu
    rwa [cancel_smul ha (e.symm.trans e')]

/-- The coordinates of `I Ī` generate `(I.1)`. -/
theorem dvd_iff_dvd_tr {I : k[X] × k[X]} (hI : IsIdl F I) (g c : k[X]) :
    g ∣ c * I.1 ↔ ∀ x y : QR F, Mem I x → Mem I y →
      g ∣ c * (x * star y).re ∧ g ∣ c * (x * star y).im :=
  ⟨fun h x y hx hy => ⟨h.trans (mul_dvd_mul_left c (dvd_mul_star hI hx hy).1),
    h.trans (mul_dvd_mul_left c (dvd_mul_star hI hx hy).2)⟩,
    fun h => by simpa using (h _ _ (mem_snd I) (mem_fst I)).2⟩

theorem tr_mul_star (w x y : QR F) : w * x * star (w * y) = nm w • (x * star y) := by
  rw [show w * x * star (w * y) = (w * star w) * (x * star y) by rw [star_mul]; ring, mul_star_nm,
    smul_mul_assoc, one_mul]

theorem Tr.deg (hF : ∀ g : k[X], g ^ 2 ≠ F) {I I' : k[X] × k[X]}
    (hI : IsIdl F I) (hI' : IsIdl F I') {w : QR F} (h : Tr I I' w) :
    w ≠ 0 ∧ (nm w).natDegree = I.1.natDegree + I'.1.natDegree := by
  have ha := hI.monic.ne_zero
  have ha' := hI'.monic.ne_zero
  have hw : w ≠ 0 := by
    rintro rfl
    obtain ⟨u, -, e⟩ := (h.2 _).1 (mem_fst I')
    rw [zero_mul] at e
    exact ha' (by simpa [ha] using congrArg QuadraticAlgebra.re e.symm)
  have hN := nm_ne_zero hF hw
  have tr2 : ∀ x y : QR F, I.1 • x * star (I.1 • y) = (I.1 ^ 2) • (x * star y) := by
    intro x y
    rw [← smul_one_mul I.1 x, ← smul_one_mul I.1 y, tr_mul_star, nm_smul, nm_one, mul_one]
  have key : ∀ g, g ∣ nm w * I.1 ↔ g ∣ I.1 ^ 2 * I'.1 := by
    intro g
    have cv : ∀ (c : k[X]) (z : QR F), (g ∣ c * z.re ∧ g ∣ c * z.im) ↔
        (g ∣ (c • z).re ∧ g ∣ (c • z).im) := fun _ _ => Iff.rfl
    rw [dvd_iff_dvd_tr hI, dvd_iff_dvd_tr hI']
    constructor
    · intro H x y hx hy
      obtain ⟨x', hx', e1⟩ := (h.2 _).1 hx
      obtain ⟨y', hy', e2⟩ := (h.2 _).1 hy
      rw [cv, ← tr2, ← e1, ← e2, tr_mul_star]; exact H _ _ hx' hy'
    · intro H x y hx hy
      obtain ⟨x', e1⟩ := h.1 _ hx
      obtain ⟨y', e2⟩ := h.1 _ hy
      rw [cv, ← tr_mul_star, e1, e2, tr2]
      exact H _ _ ((h.2 _).2 ⟨_, hx, e1⟩) ((h.2 _).2 ⟨_, hy, e2⟩)
  have h1 := natDegree_le_of_dvd ((key _).1 dvd_rfl) (mul_ne_zero (pow_ne_zero _ ha) ha')
  have h2 := natDegree_le_of_dvd ((key _).2 dvd_rfl) (mul_ne_zero hN ha)
  rw [natDegree_mul hN ha, natDegree_mul (pow_ne_zero _ ha) ha', natDegree_pow] at h1 h2
  exact ⟨hw, by omega⟩

/-- Multiplying a carrier by a unit. -/
theorem Tr.mul_unit {I I' : k[X] × k[X]} (hI : IsIdl F I) {w u v : QR F} (h : Tr I I' w)
    (huv : u * v = 1) : Tr I I' (w * u) := by
  refine ⟨fun x hx => by rw [mul_assoc]; exact h.1 _ (hx.mul hI u), fun z => ?_⟩
  rw [h.2]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨v * x, hx.mul hI v, by rw [← e, mul_assoc, ← mul_assoc u, huv, one_mul]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨u * x, hx.mul hI u, by rw [← e, mul_assoc]⟩

/-- Two carriers from the same ideal compare their targets. -/
theorem Tr.carries (hF : ∀ g : k[X], g ^ 2 ≠ F) {I I₁ I₂ : k[X] × k[X]} (hI : IsIdl F I)
    {w₁ w₂ : QR F} (hw₁ : w₁ ≠ 0) (h₁ : Tr I I₁ w₁) (h₂ : Tr I I₂ w₂) : Carries I₁ I₂ w₂ w₁ := by
  have ha := hI.monic.ne_zero
  have key : ∀ x z₁ z₂, w₁ * x = I.1 • z₁ → (w₂ * x = I.1 • z₂ ↔ w₂ * z₁ = w₁ * z₂) := by
    intro x z₁ z₂ e
    have : I.1 • (w₂ * z₁) = w₁ * (w₂ * x) := by rw [← mul_smul_comm, ← e]; ring
    constructor
    · intro e2; apply cancel_smul ha; rw [this, e2, mul_smul_comm]
    · intro e2; apply cancel_nm hF hw₁; rw [← this, e2, mul_smul_comm]
  refine ⟨hw₁, fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : Mem I₁ z := by rcases hz with rfl | rfl <;> simp [Mem]
    obtain ⟨x, hx, e⟩ := (h₁.2 _).1 hz'
    obtain ⟨z₂, e2⟩ := h₂.1 _ hx
    exact ⟨z₂, (h₂.2 _).2 ⟨x, hx, e2⟩, (key _ _ _ e).1 e2⟩
  · obtain ⟨x, hx, e2⟩ := (h₂.2 _).1 hz
    obtain ⟨z₁, e⟩ := h₁.1 _ hx
    exact ⟨z₁, (h₁.2 _).2 ⟨x, hx, e⟩, (key _ _ _ e).1 e2⟩

theorem exists_inv {u : QR F} (hu : IsUnit (nm u)) : ∃ v : QR F, u * v = 1 := by
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  exact ⟨c • star u, by rw [mul_smul_comm, mul_star_nm, smul_smul, mul_comm, hc, one_smul]⟩

namespace Split

variable (E : Split F)

/-- A unit of positive degree `R` at the chosen place. -/
theorem exists_oriented (h2 : (2 : k) ≠ 0) (hF : ∀ g : k[X], g ^ 2 ≠ F) {m : ℕ}
    (hm : F.natDegree = 2 * m) (hm0 : 0 < m) {u : QR F} (hu : u.im ≠ 0) (hn : IsUnit (nm u)) :
    0 < u.re.natDegree ∧ ∃ v : QR F, IsUnit (nm v) ∧ E.s v = u.re.natDegree := by
  have hu0 : u ≠ 0 := fun h => hu (by rw [h]; rfl)
  have hsum := s_add (E := E) hF hu0
  rw [natDegree_eq_zero_of_isUnit hn] at hsum
  have hh : hf2 F = m := by unfold hf2; omega
  have hsz : max (E.s u) (E.s (star u)) = sz u := by
    have a := (bd_iff_s (E := E) h2 hF hm hu0 _).1 (bd_sz u)
    have b := sz_le hu0 ((bd_iff_s (E := E) h2 hF hm hu0 _).2 ⟨le_max_left _ _, le_max_right _ _⟩)
    omega
  have him : m ≤ sz u := by
    have := le_max_right u.re.natDegree (u.im.natDegree + hf2 F)
    simp only [sz, hu, if_false]; omega
  have hre : sz u = u.re.natDegree := by
    -- the leading terms cancel in the norm
    by_contra hne
    have hlt : u.re.natDegree < u.im.natDegree + m := by
      simp only [sz, hu, if_false] at hne; omega
    have hF0 : F ≠ 0 := fun h => hF 0 (by simp [h])
    have d1 : (F * u.im ^ 2).natDegree = 2 * (u.im.natDegree + m) := by
      rw [natDegree_mul hF0 (pow_ne_zero _ hu), natDegree_pow]; omega
    have d2 : (u.re ^ 2).degree < (F * u.im ^ 2).degree :=
      degree_lt_degree (by rw [d1, natDegree_pow]; omega)
    have := natDegree_eq_zero_of_isUnit hn
    rw [nm, natDegree_eq_of_degree_eq (degree_sub_eq_right_of_degree_lt d2), d1] at this
    omega
  rw [← hre]
  refine ⟨by omega, ?_⟩
  rcases le_total (E.s u) (E.s (star u)) with h | h
  · exact ⟨star u, by rwa [nm_star], by omega⟩
  · exact ⟨u, hn, by omega⟩

/-- Reduction of a carrier by units. -/
theorem reduce (hF : ∀ g : k[X], g ^ 2 ≠ F) {u : QR F} (hn : IsUnit (nm u)) {R : ℕ} (hR : 0 < R)
    (hs : E.s u = R) {I I' : k[X] × k[X]} (hI : IsIdl F I) {w : QR F} (hw : w ≠ 0)
    (h : Tr I I' w) (t : ℤ) :
    ∃ w' : QR F, w' ≠ 0 ∧ Tr I I' w' ∧ (nm w').natDegree = (nm w).natDegree ∧ t ≤ E.s w' ∧ E.s w' < t + R := by
  obtain ⟨v, huv⟩ := exists_inv hn
  have hu0 : u ≠ 0 := ne_zero_of_nm hn.ne_zero
  have hv : IsUnit (nm v) := isUnit_of_mul_isUnit_right (x := nm u) (by rw [← nm_mul, huv, nm_one]; simp)
  have hv0 : v ≠ 0 := ne_zero_of_nm hv.ne_zero
  have hsv : E.s v = -R := by
    have := s_mul (E := E) hF hu0 hv0; rw [huv, s_one] at this; omega
  have R0 : (0 : ℤ) < R := by exact_mod_cast hR
  have step : ∀ (a b : QR F) (j : ℕ), a * b = 1 → IsUnit (nm a) →
      w * a ^ j ≠ 0 ∧ Tr I I' (w * a ^ j) ∧ (nm (w * a ^ j)).natDegree = (nm w).natDegree ∧
        E.s (w * a ^ j) = E.s w + j * E.s a := by
    intro a b j hab ha
    have h1 : IsUnit (nm (a ^ j)) := by rw [nm_pow]; exact ha.pow j
    have h0 := ne_zero_of_nm h1.ne_zero
    refine ⟨ne_zero_of_nm (by rw [nm_mul]; exact mul_ne_zero (nm_ne_zero hF hw) h1.ne_zero),
      h.mul_unit hI (v := b ^ j) (by rw [← mul_pow, hab, one_pow]), ?_, ?_⟩
    · rw [nm_mul, natDegree_mul (nm_ne_zero hF hw) h1.ne_zero, natDegree_eq_zero_of_isUnit h1,
        add_zero]
    · rw [s_mul hF hw h0, s_pow hF (ne_zero_of_nm ha.ne_zero)]
  have hmod := Int.emod_nonneg (E.s w - t) R0.ne'
  have hmod2 := Int.emod_lt_of_pos (E.s w - t) R0
  have hdiv := Int.emod_add_mul_ediv (E.s w - t) R
  generalize (E.s w - t) % R = r at *
  generalize (E.s w - t) / R = j at *
  rcases le_total 0 j with hj | hj
  · obtain ⟨a, b, c, d⟩ := step v u j.toNat (by rw [mul_comm, huv]) hv
    rw [Int.toNat_of_nonneg hj, hsv] at d
    exact ⟨_, a, b, c, by rw [d]; linarith, by rw [d]; linarith⟩
  · obtain ⟨a, b, c, d⟩ := step u v (-j).toNat huv hn
    rw [Int.toNat_of_nonneg (by omega), hs] at d
    exact ⟨_, a, b, c, by rw [d]; linarith, by rw [d]; linarith⟩

open Classical in
/-- **Fibres.** At most `R q^(n - m + 2)` ideals of degree `n` are equivalent to `I`. -/
theorem card_fibre_le (h2 : (2 : k) ≠ 0) (hF : ∀ g : k[X], g ^ 2 ≠ F) {m : ℕ}
    (hm : F.natDegree = 2 * m) {u : QR F} (hn : IsUnit (nm u)) {R : ℕ} (hR : 0 < R)
    (hs : E.s u = R) {I : k[X] × k[X]} (hI : IsIdl F I) {n : ℕ} (hnm : 2 * hf2 F ≤ n)
    (S : Finset (k[X] × k[X]))
    (hS : ∀ I' ∈ S, IsIdl F I' ∧ I'.1.natDegree = n ∧ ∃ α β : QR F, Carries I I' α β) :
    S.card ≤ R * Fintype.card k ^ (n - hf2 F + 2) := by
  have red : ∀ I' ∈ S, ∃ w : QR F, w ≠ 0 ∧ Tr I I' w ∧ (nm w).natDegree = I.1.natDegree + n ∧
      0 ≤ E.s w ∧ E.s w < R := by
    intro I' h
    obtain ⟨hI', hd, α, β, hc⟩ := hS I' h
    obtain ⟨w, hw⟩ := carries_normal hF hI hI' hc
    obtain ⟨hw0, hwd⟩ := hw.deg hF hI hI'
    obtain ⟨w', a, b, c, d, e⟩ := E.reduce hF hn hR hs hI hw0 hw 0
    exact ⟨w', a, b, by omega, d, by omega⟩
  choose! w hw using red
  let f : k[X] × k[X] → ℕ := fun I' => (E.s (w I')).toNat
  have hmaps : ∀ I' ∈ S, f I' ∈ range R := fun I' h => by
    have := hw I' h; simp only [f, mem_range]; omega
  rw [mul_comm]
  refine (card_le_mul_card_image_of_maps_to (f := f) hmaps _ fun j _ => ?_).trans
    (Nat.mul_le_mul_left _ (card_range R).le)
  rcases (S.filter fun I' => f I' = j).eq_empty_or_nonempty with he | ⟨I₁, h₁⟩
  · simp [he]
  obtain ⟨h₁S, hj₁⟩ := mem_filter.1 h₁
  obtain ⟨a1, b1, c1, d1, -⟩ := hw I₁ h₁S
  have := card_near_le hF (c := 0) (hS I₁ h₁S).1 (by rw [(hS I₁ h₁S).2.1]; exact hnm)
    (S.filter fun I' => f I' = j) fun I₂ h₂ => ?_
  · rw [(hS I₁ h₁S).2.1] at this; simpa using this
  obtain ⟨h₂S, hj₂⟩ := mem_filter.1 h₂
  obtain ⟨a2, b2, c2, d2, -⟩ := hw I₂ h₂S
  have heq : E.s (w I₁) = E.s (w I₂) := by simp only [f] at hj₁ hj₂; omega
  refine ⟨(hS I₂ h₂S).1, w I₂, w I₁, b1.carries hF hI a1 b2, ?_⟩
  have h0 : w I₂ * star (w I₁) ≠ 0 := ne_zero_of_nm (by
    rw [nm_mul, nm_star]; exact mul_ne_zero (nm_ne_zero hF a2) (nm_ne_zero hF a1))
  have s1 := s_add (E := E) hF a1
  have s2 := s_add (E := E) hF a2
  have s3 := s_add (E := E) hF h0
  have s4 := s_mul (E := E) hF a2 (star_ne a1)
  rw [nm_mul, nm_star, natDegree_mul (nm_ne_zero hF a2) (nm_ne_zero hF a1)] at s3
  rw [bd_iff_s (E := E) h2 hF hm h0]
  push_cast at *; omega

end Split

end

end ClassNumber
