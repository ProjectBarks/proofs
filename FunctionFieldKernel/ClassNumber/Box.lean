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

public import FunctionFieldKernel.ClassNumber.Char

/-! Ideals `[a, b + √F]` of `k[X][√F]` and an upper bound for the number of their elements
of bounded size. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace ClassNumber

open Polynomial Finset
open scoped QuadraticAlgebra

noncomputable section

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-- The ring `k[X][√F]`. -/
abbrev QR (F : k[X]) : Type := QuadraticAlgebra k[X] F 0

/-- `deg f ≤ A`, with `deg 0 = -∞`. -/
def Dl (f : k[X]) (A : ℤ) : Prop := f = 0 ∨ (f.natDegree : ℤ) ≤ A

namespace Dl
variable {f g : k[X]} {A B : ℤ}

theorem mono (h : Dl f A) (hAB : A ≤ B) : Dl f B := h.imp_right (·.trans hAB)
theorem zero : Dl (0 : k[X]) A := Or.inl rfl
theorem self (f : k[X]) : Dl f f.natDegree := Or.inr le_rfl
theorem le (h : Dl f A) (hf : f ≠ 0) : (f.natDegree : ℤ) ≤ A := h.resolve_left hf
theorem add (hf : Dl f A) (hg : Dl g A) : Dl (f + g) A := by
  rcases hf with rfl | hf; · simpa
  rcases hg with rfl | hg; · rw [add_zero]; exact Or.inr hf
  exact Or.inr ((Int.ofNat_le.2 (natDegree_add_le f g)).trans (by rw [Nat.cast_max]; exact max_le hf hg))
theorem neg (hf : Dl f A) : Dl (-f) A := by simpa [Dl] using hf
theorem sub (hf : Dl f A) (hg : Dl g A) : Dl (f - g) A := by rw [sub_eq_add_neg]; exact hf.add hg.neg
theorem mul (hf : Dl f A) (hg : Dl g B) : Dl (f * g) (A + B) := by
  by_cases h0 : f = 0; · simp [h0, Dl]
  by_cases h1 : g = 0; · simp [h1, Dl]
  right; rw [natDegree_mul h0 h1]; push_cast; exact add_le_add (hf.le h0) (hg.le h1)
theorem of_mul (hf : f ≠ 0) (h : Dl (f * g) (f.natDegree + B)) : Dl g B := by
  by_cases h1 : g = 0; · exact Or.inl h1
  have := h.le (mul_ne_zero hf h1)
  rw [natDegree_mul hf h1] at this; right; push_cast at this; omega

/-- At most `q^(A+1)` polynomials have degree `≤ A`. -/
theorem card_le (S : Finset k[X]) (h : ∀ f ∈ S, Dl f A) : S.card ≤ Fintype.card k ^ (A + 1).toNat := by
  rw [← card_low]
  refine card_le_card fun f hf => mem_low.2 ?_
  rcases h f hf with rfl | h
  · simp
  · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show f.natDegree < (A + 1).toNat by omega))

theorem card_le_dvd {a : k[X]} (ha : a ≠ 0) (S : Finset k[X]) (h : ∀ f ∈ S, a ∣ f ∧ Dl f A) :
    S.card ≤ Fintype.card k ^ (A - a.natDegree + 1).toNat := by
  rw [← card_image_of_injOn (f := fun f => f / a)]
  · refine card_le _ fun g hg => ?_
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    obtain ⟨⟨g, rfl⟩, h2⟩ := h f hf
    rw [mul_div_cancel_left₀ g ha]
    exact of_mul ha (h2.mono (by omega))
  · intro f hf g hg e
    obtain ⟨f, rfl⟩ := (h f hf).1
    obtain ⟨g, rfl⟩ := (h g hg).1
    simp only [mul_div_cancel_left₀ _ ha] at e
    rw [e]

end Dl

/-- Half the degree, rounded up. -/
def hf2 (F : k[X]) : ℕ := (F.natDegree + 1) / 2

variable {F : k[X]}

/-- `x + y√F` has size at most `A`. -/
def Bd (A : ℤ) (w : QR F) : Prop := Dl w.re A ∧ Dl w.im (A - hf2 F)

/-- The size of `w ≠ 0`. -/
def sz (w : QR F) : ℕ := max w.re.natDegree (if w.im = 0 then 0 else w.im.natDegree + hf2 F)

theorem bd_sz (w : QR F) : Bd (sz w) w := by
  refine ⟨Or.inr (by exact_mod_cast le_max_left _ _), ?_⟩
  by_cases h : w.im = 0
  · exact Or.inl h
  · right; have := le_max_right w.re.natDegree (w.im.natDegree + hf2 F)
    simp only [sz, h, if_false]; omega

theorem sz_le {A : ℤ} {w : QR F} (hw : w ≠ 0) (h : Bd A w) : (sz w : ℤ) ≤ A := by
  have hA : 0 ≤ A := by
    by_cases h0 : w.re = 0
    · have := h.2.le fun h1 => hw (QuadraticAlgebra.ext h0 h1); omega
    · have := h.1.le h0; omega
  have h1 : (w.re.natDegree : ℤ) ≤ A := by
    rcases h.1 with h1 | h1; · simpa [h1]
    · exact h1
  unfold sz; rw [Nat.cast_max]; refine max_le h1 ?_
  split_ifs with h2
  · simpa
  · have := h.2.le h2; push_cast; omega

theorem bd_iff {A : ℤ} {w : QR F} (hw : w ≠ 0) : Bd A w ↔ (sz w : ℤ) ≤ A :=
  ⟨sz_le hw, fun h => ⟨(bd_sz w).1.mono h, (bd_sz w).2.mono (by omega)⟩⟩

namespace Bd
variable {A B : ℤ} {w v : QR F}
theorem mono (h : Bd A w) (hAB : A ≤ B) : Bd B w := ⟨h.1.mono hAB, h.2.mono (by omega)⟩
theorem sub (h : Bd A w) (h' : Bd A v) : Bd A (w - v) := ⟨h.1.sub h'.1, h.2.sub h'.2⟩
theorem conj (h : Bd A w) : Bd A (star w) := ⟨by simpa using h.1, by simpa using h.2.neg⟩
theorem mul (h : Bd A w) (h' : Bd B v) : Bd (A + B) (w * v) := by
  have hF : Dl F (2 * hf2 F) := Or.inr (by unfold hf2; omega)
  refine ⟨(h.1.mul h'.1).add (((hF.mul h.2).mul h'.2).mono (by omega)), ?_⟩
  simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]
  exact ((h.1.mul h'.2).mono (by omega)).add ((h.2.mul h'.1).mono (by omega))
end Bd

theorem sz_smul {c : k[X]} (hc : c ≠ 0) {w : QR F} (hw : w ≠ 0) : sz (c • w) = c.natDegree + sz w := by
  have hcw : c • w ≠ 0 := fun h => hw (by
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp [hc] at h1 h2; exact QuadraticAlgebra.ext h1 h2)
  apply le_antisymm
  · have : Bd (c.natDegree + sz w) (c • w) :=
      ⟨(Dl.self c).mul (bd_sz w).1, ((Dl.self c).mul (bd_sz w).2).mono (by omega)⟩
    exact_mod_cast sz_le hcw this
  · have h := bd_sz (c • w)
    have : Bd ((sz (c • w) : ℤ) - c.natDegree) w :=
      ⟨Dl.of_mul hc (h.1.mono (by omega)), Dl.of_mul hc (h.2.mono (by omega))⟩
    have := sz_le hw this; omega

/-! ### Ideals -/

/-- `w ∈ a k[X] + (b + √F) k[X]`. -/
def Mem (I : k[X] × k[X]) (w : QR F) : Prop := I.1 ∣ w.re - I.2 * w.im

/-- `(a, b)` describes an ideal. -/
structure IsIdl (F : k[X]) (I : k[X] × k[X]) : Prop where
  monic : I.1.Monic
  lt : I.2.degree < I.1.natDegree
  dvd : I.1 ∣ I.2 ^ 2 - F

theorem Mem.sub {I : k[X] × k[X]} {w v : QR F} (h : Mem I w) (h' : Mem I v) : Mem I (w - v) := by
  unfold Mem at *; convert dvd_sub h h' using 1; simp; ring

theorem Mem.smul {I : k[X] × k[X]} {w : QR F} (h : Mem I w) (c : k[X]) : Mem I (c • w) := by
  unfold Mem at *; convert h.mul_left c using 1; simp; ring

theorem dvd_mul_star {I : k[X] × k[X]} (hI : IsIdl F I) {w v : QR F} (h : Mem I w) (h' : Mem I v) :
    I.1 ∣ (w * star v).re ∧ I.1 ∣ (w * star v).im := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  obtain ⟨u, hu⟩ := hI.dvd
  have e1 : w.re = I.2 * w.im + I.1 * s := by linear_combination hs
  have e2 : v.re = I.2 * v.im + I.1 * t := by linear_combination ht
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, e1, e2]
  exact ⟨⟨u * w.im * v.im + I.2 * (w.im * t + v.im * s) + I.1 * s * t, by
    linear_combination w.im * v.im * hu⟩, ⟨t * w.im - s * v.im, by ring⟩⟩

/-- The norm as a polynomial. -/
def nm (w : QR F) : k[X] := w.re ^ 2 - F * w.im ^ 2

theorem mul_star_self (w : QR F) : w * star w = ⟨nm w, 0⟩ := by
  apply QuadraticAlgebra.ext <;> simp [nm] <;> ring

theorem nm_ne_zero (hF : ∀ g : k[X], g ^ 2 ≠ F) {w : QR F} (hw : w ≠ 0) : nm w ≠ 0 := by
  intro h
  unfold nm at h
  rw [sub_eq_zero] at h
  by_cases h0 : w.im = 0
  · rw [h0] at h; exact hw (QuadraticAlgebra.ext (by simpa using h) h0)
  · obtain ⟨g, hg⟩ : w.im ∣ w.re := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨F, by rw [h]; ring⟩
    refine hF g (mul_left_cancel₀ (pow_ne_zero 2 h0) ?_)
    rw [hg] at h; linear_combination h

theorem le_of_dvd_nm (hF : ∀ g : k[X], g ^ 2 ≠ F) {I : k[X] × k[X]} (hI : IsIdl F I) {w : QR F}
    (hw : w ≠ 0) (h : Mem I w) : I.1.natDegree ≤ 2 * sz w := by
  have := (dvd_mul_star hI h h).1
  rw [mul_star_self] at this
  have h2 := ((bd_sz w).mul (bd_sz w).conj).1
  rw [mul_star_self] at h2
  have h3 := h2.le (nm_ne_zero hF hw)
  have h4 := natDegree_le_of_dvd this (nm_ne_zero hF hw)
  simp only at h3 h4; omega

open Classical in
/-- **Upper bound for short elements of an ideal.** If `2A ≥ deg a + 2⌈deg F/2⌉` and
`A ≥ deg a`, an ideal has at most `q^(2A - deg a - ⌈deg F/2⌉ + 2)` elements of size `≤ A`. -/
theorem card_box_le (hF : ∀ g : k[X], g ^ 2 ≠ F) {I : k[X] × k[X]} (hI : IsIdl F I) {A : ℕ}
    (hA : I.1.natDegree ≤ A) (hA2 : I.1.natDegree + 2 * hf2 F ≤ 2 * A) (S : Finset (QR F))
    (hS : ∀ w ∈ S, Mem I w ∧ Bd A w) :
    S.card ≤ Fintype.card k ^ (2 * A - I.1.natDegree - hf2 F + 2) := by
  set a := I.1 with ha
  set n := a.natDegree
  set m := hf2 F
  have ha0 : a ≠ 0 := hI.monic.ne_zero
  have hex : ∃ s, ∃ w : QR F, w ≠ 0 ∧ Mem I w ∧ sz w = s :=
    ⟨_, ⟨a, 0⟩, fun h => ha0 (congrArg QuadraticAlgebra.re h), by simp [Mem, ha], rfl⟩
  obtain ⟨w1, hw1, hm1, hs1⟩ := Nat.find_spec hex
  have hmin : ∀ w : QR F, w ≠ 0 → Mem I w → sz w1 ≤ sz w := fun w h1 h2 =>
    hs1 ▸ Nat.find_min' hex ⟨w, h1, h2, rfl⟩
  have hs1n : sz w1 ≤ n := (hmin ⟨a, 0⟩ (fun h => ha0 (congrArg QuadraticAlgebra.re h))
    (by simp [Mem, ha])).trans (by simp [sz, n])
  have hs1l : n ≤ 2 * sz w1 := le_of_dvd_nm hF hI hw1 hm1
  set s := sz w1 with hs
  let N := nm w1
  have hN : N ≠ 0 := nm_ne_zero hF hw1
  -- elements proportional to `w1`
  have hprop : ∀ w : QR F, (w * star w1).im = 0 → (w * star w1).re • w1 = N • w := by
    intro w h
    have e : w * star w1 = ⟨(w * star w1).re, 0⟩ := QuadraticAlgebra.ext rfl h
    have : (w * star w1) * w1 = w * (w1 * star w1) := by ring
    rw [mul_star_self, e] at this
    rw [← QuadraticAlgebra.C_mul_eq_smul, ← QuadraticAlgebra.C_mul_eq_smul, mul_comm (QuadraticAlgebra.C N)]
    exact this
  have hdeg : ∀ w : QR F, w ≠ 0 → (w * star w1).im = 0 →
      (w * star w1).re ≠ 0 ∧ (w * star w1).re.natDegree + s = N.natDegree + sz w := by
    intro w hw h
    have e := hprop w h
    have h0 : (w * star w1).re ≠ 0 := by
      intro h0; rw [h0, zero_smul] at e
      have h1 := congrArg QuadraticAlgebra.re e
      have h2 := congrArg QuadraticAlgebra.im e
      simp [hN] at h1 h2; exact hw (QuadraticAlgebra.ext h1 h2)
    refine ⟨h0, ?_⟩
    rw [hs, ← sz_smul h0 hw1, e, sz_smul hN hw]
  have hdvd : ∀ w : QR F, Mem I w → (w * star w1).im = 0 → N ∣ (w * star w1).re := by
    intro w hw h
    rw [← EuclideanDomain.mod_eq_zero]
    by_contra hne
    set c := (w * star w1).re / N
    have e : (w - c • w1) * star w1 = ⟨(w * star w1).re % N, 0⟩ := by
      rw [sub_mul, smul_mul_assoc, mul_star_self]
      have := EuclideanDomain.mod_add_div (w * star w1).re N
      apply QuadraticAlgebra.ext
      · change _ - c * N = _
        simp only [c]; linear_combination -this
      · change _ - c * 0 = 0
        simpa using h
    have hw' : w - c • w1 ≠ 0 := fun h0 => hne (by rw [h0, zero_mul] at e; exact (congrArg QuadraticAlgebra.re e).symm)
    have h2 := (hdeg _ hw' (by rw [e])).2
    rw [e] at h2
    have h3 := hmin _ hw' (hw.sub (hm1.smul c))
    have h4 := natDegree_lt_natDegree hne (degree_mod_lt (w * star w1).re hN)
    simp only at h2; omega
  let f : QR F → k[X] := fun w => (w * star w1).im
  have himg : (S.image f).card ≤ Fintype.card k ^ ((A : ℤ) + s - m - n + 1).toNat := by
    refine Dl.card_le_dvd ha0 _ fun g hg => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hg
    exact ⟨(dvd_mul_star hI (hS w hw).1 hm1).2, ((hS w hw).2.mul (bd_sz w1).conj).2⟩
  have hfib : ∀ g ∈ S.image f, (S.filter fun w => f w = g).card ≤ Fintype.card k ^ (A - s + 1) := by
    intro g hg
    obtain ⟨w0, hw0, rfl⟩ := mem_image.1 hg
    have hdiff : ∀ w ∈ S.filter fun w => f w = f w0, ((w - w0) * star w1).im = 0 := by
      intro w hw
      rw [sub_mul, QuadraticAlgebra.im_sub, sub_eq_zero]; exact (mem_filter.1 hw).2
    rw [← card_image_of_injOn (f := fun w => ((w - w0) * star w1).re)]
    · have := Dl.card_le_dvd (A := N.natDegree + (A - s : ℕ)) hN
        ((S.filter fun w => f w = f w0).image fun w => ((w - w0) * star w1).re) ?_
      · refine this.trans_eq ?_; congr 1; omega
      intro g hg
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hg
      have hwS := hS w (mem_filter.1 hw).1
      refine ⟨hdvd _ (hwS.1.sub (hS w0 hw0).1) (hdiff w hw), ?_⟩
      by_cases h0 : w - w0 = 0
      · left; simp [h0]
      · right
        have h2 := (hdeg _ h0 (hdiff w hw)).2
        have h3 := sz_le h0 (hwS.2.sub (hS w0 hw0).2)
        omega
    · intro w hw v hv e
      have e1 := hprop _ (hdiff w hw)
      rw [show ((w - w0) * star w1).re = _ from e, hprop _ (hdiff v hv)] at e1
      have h1 := congrArg QuadraticAlgebra.re e1
      have h2 := congrArg QuadraticAlgebra.im e1
      simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul] at h1 h2
      exact (sub_left_inj.1 (QuadraticAlgebra.ext (mul_left_cancel₀ hN h1) (mul_left_cancel₀ hN h2))).symm
  refine (card_le_mul_card_image S _ hfib).trans ((Nat.mul_le_mul_left _ himg).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end

end ClassNumber
