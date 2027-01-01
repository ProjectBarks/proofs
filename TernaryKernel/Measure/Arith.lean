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

public import TernaryKernel.Shell.Base
public import TernaryKernel.Measure.Cross
public import TernaryKernel.Measure.Idx

/-! # Arithmetic in `ℚ(√-δ)`: norms, bounded integral elements, independent pairs -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel Finset
open scoped Matrix

noncomputable section

section Q

variable {δ : ℕ}

/-- The rational scalar `c` in `ℚ(√-δ)`. -/
abbrev sc (c : ℚ) : QA ℚ δ := algebraMap ℚ (QA ℚ δ) c

theorem sc_re (c : ℚ) : (sc c : QA ℚ δ).re = c := rfl
theorem sc_im (c : ℚ) : (sc c : QA ℚ δ).im = 0 := rfl

theorem sc_inj : Function.Injective (sc (δ := δ)) := (algebraMap ℚ (QA ℚ δ)).injective

theorem sc_nat (n : ℕ) : (sc n : QA ℚ δ) = n := map_natCast _ n

theorem cj_sc (c : ℚ) : cjQ (sc c : QA ℚ δ) = sc c := by ext <;> simp [sc_re, sc_im]

theorem mul_cj (z : QA ℚ δ) : z * cjQ z = sc z.norm := by
  ext <;> simp [qa_re_mul, qa_im_mul, norm_eq, sc_re, sc_im] <;> ring

theorem norm_cj (z : QA ℚ δ) : (cjQ z).norm = z.norm := by simp [norm_eq]

theorem norm_nonneg' (z : QA ℚ δ) : 0 ≤ z.norm := by rw [norm_eq]; nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im, (Nat.cast_nonneg δ : (0:ℚ) ≤ δ)]

theorem eq_zero_of_norm (hδ : 0 < δ) {z : QA ℚ δ} (h : z.norm ≤ 0) : z = 0 := by
  rw [norm_eq] at h
  have hδ' : (1 : ℚ) ≤ δ := by exact_mod_cast hδ
  have h1 : z.re * z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have h2 : z.im * z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  ext
  exacts [mul_self_eq_zero.1 h1, mul_self_eq_zero.1 h2]

theorem abs_le_of_norm (hδ : 0 < δ) {z : QA ℚ δ} {C : ℚ} (hC : 0 ≤ C) (h : z.norm ≤ C * C) :
    |z.re| ≤ C ∧ |z.im| ≤ C := by
  rw [norm_eq] at h
  have hδ' : (1 : ℚ) ≤ δ := by exact_mod_cast hδ
  have key : ∀ x : ℚ, x * x ≤ C * C → |x| ≤ C := fun x hx ↦ by
    rw [← abs_mul_abs_self x] at hx; nlinarith [abs_nonneg x]
  exact ⟨key _ (by nlinarith [mul_self_nonneg z.im]),
    key _ (by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im])⟩

theorem norm_le_of_abs {z : QA ℚ δ} {B : ℚ} (h1 : |z.re| ≤ B) (h2 : |z.im| ≤ B) :
    z.norm ≤ (1 + δ) * (B * B) := by
  rw [norm_eq]
  have a1 : z.re * z.re ≤ B * B := by
    rw [← abs_mul_abs_self z.re]; exact mul_self_le_mul_self (abs_nonneg _) h1
  have a2 : z.im * z.im ≤ B * B := by
    rw [← abs_mul_abs_self z.im]; exact mul_self_le_mul_self (abs_nonneg _) h2
  nlinarith [(Nat.cast_nonneg δ : (0:ℚ) ≤ δ)]

/-- Cancellation of a nonzero rational scalar. -/
theorem sc_cancel {c : ℚ} (hc : c ≠ 0) {x y : QA ℚ δ} (h : sc c * x = sc c * y) : x = y := by
  have := congrArg (sc c⁻¹ * ·) h
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] using this

/-- The inclusion `ℤ[√-δ] → ℚ(√-δ)`. -/
abbrev cz : QA ℤ δ →+* QA ℚ δ := mapQ (Int.castRingHom ℚ)

/-- `z ∈ ℤ[√-δ]`. -/
def IsZ (z : QA ℚ δ) : Prop := ∃ a b : ℤ, z = ⟨a, b⟩

theorem isZ_cz (z : QA ℤ δ) : IsZ (cz z) := ⟨z.re, z.im, rfl⟩

variable (δ) in
/-- The integral elements with coordinates in `[-C, C]`. -/
def zbox (C : ℕ) : Finset (QA ℚ δ) :=
  ((Icc (-(C : ℤ)) C) ×ˢ (Icc (-(C : ℤ)) C)).image fun a ↦ ⟨a.1, a.2⟩

theorem card_zbox (C : ℕ) : (zbox δ C).card ≤ (2 * C + 1) ^ 2 := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, Int.card_Icc, sq]
  congr 2 <;> omega

theorem mem_zbox (hδ : 0 < δ) {z : QA ℚ δ} {C : ℕ} (hz : IsZ z) (h : z.norm ≤ C * C) :
    z ∈ zbox δ C := by
  obtain ⟨h1, h2⟩ := abs_le_of_norm hδ (Nat.cast_nonneg C) h
  obtain ⟨a, b, rfl⟩ := hz
  refine mem_image.2 ⟨(a, b), ?_, rfl⟩
  have h1' : |a| ≤ (C : ℤ) := by
    have : ((|a| : ℤ) : ℚ) ≤ (((C : ℤ)) : ℚ) := by push_cast; exact h1
    exact_mod_cast this
  have h2' : |b| ≤ (C : ℤ) := by
    have : ((|b| : ℤ) : ℚ) ≤ (((C : ℤ)) : ℚ) := by push_cast; exact h2
    exact_mod_cast this
  simpa [abs_le] using And.intro h1' h2'

end Q

/-! ### Vectors -/

variable (Z : Setup)

/-- The form of `Z`. -/
abbrev fm : Form Z.K := form ℚ Z.δ Z.b₁ Z.b₂

/-- Vectors. -/
abbrev Vec : Type := Fin 3 → Z.K

variable {Z}

/-- The squared length of a vector. -/
def nr (u : Vec Z) : ℚ := (u 0).norm + Z.b₁ * (u 1).norm + Z.b₂ * (u 2).norm

theorem h_self_eq (u : Vec Z) : (fm Z).h u u = sc (nr u) := by
  change u 0 * cjQ (u 0) + (Z.b₁ : Z.K) * (u 1 * cjQ (u 1)) + (Z.b₂ : Z.K) * (u 2 * cjQ (u 2)) = _
  simp only [mul_cj, nr, map_add, map_mul, map_natCast]

theorem norm_le_nr (u : Vec Z) (i : Fin 3) : (u i).norm ≤ nr u := by
  have a0 := norm_nonneg' (u 0); have a1 := norm_nonneg' (u 1); have a2 := norm_nonneg' (u 2)
  have b1 : (1 : ℚ) ≤ Z.b₁ := by exact_mod_cast Z.pos.2.1
  have b2 : (1 : ℚ) ≤ Z.b₂ := by exact_mod_cast Z.pos.2.2
  unfold nr
  fin_cases i <;> simp <;> nlinarith

theorem nr_nonneg (u : Vec Z) : 0 ≤ nr u := (norm_nonneg' _).trans (norm_le_nr u 0)

theorem eq_zero_of_nr {u : Vec Z} (h : nr u ≤ 0) : u = 0 :=
  funext fun i ↦ eq_zero_of_norm Z.pos.1 ((norm_le_nr u i).trans h)

/-- The Gram determinant as a rational. -/
def gq (u v : Vec Z) : ℚ := nr u * nr v - ((fm Z).h u v).norm

theorem gd_eq_sc (u v : Vec Z) : gd (fm Z) u v = sc (gq u v) := by
  rw [gd, h_self_eq, h_self_eq, ← τ_h (fm Z) u v]
  change _ - _ * cjQ _ = _
  rw [mul_cj, gq]
  simp only [sc, map_sub, map_mul]

theorem gq_nonneg_and (u v : Vec Z) : 0 ≤ gq u v ∧ (gq u v = 0 →
    ∀ i, sc (nr u) * v i = (fm Z).h v u * u i) := by
  have e := gd_eq (fm Z) u v
  rw [gd_eq_sc] at e
  change _ = (Z.b₁ : Z.K) * (Z.b₂ : Z.K) * (_ * cjQ _) + (Z.b₂ : Z.K) * (_ * cjQ _) +
    (Z.b₁ : Z.K) * (_ * cjQ _) at e
  simp only [mul_cj, ← map_natCast (algebraMap ℚ Z.K), ← map_mul, ← map_add] at e
  have e := sc_inj e
  set x0 := u 1 * v 2 - u 2 * v 1
  set x1 := u 2 * v 0 - u 0 * v 2
  set x2 := u 0 * v 1 - u 1 * v 0
  have a0 := norm_nonneg' x0; have a1 := norm_nonneg' x1; have a2 := norm_nonneg' x2
  have b1 : (1 : ℚ) ≤ Z.b₁ := by exact_mod_cast Z.pos.2.1
  have b2 : (1 : ℚ) ≤ Z.b₂ := by exact_mod_cast Z.pos.2.2
  have c0 : x0.norm ≤ Z.b₁ * Z.b₂ * x0.norm := le_mul_of_one_le_left a0 (by nlinarith)
  have c1 : x1.norm ≤ Z.b₂ * x1.norm := le_mul_of_one_le_left a1 b2
  have c2 : x2.norm ≤ Z.b₁ * x2.norm := le_mul_of_one_le_left a2 b1
  refine ⟨by linarith, fun h i ↦ ?_⟩
  rw [← h_self_eq]
  exact dep_eq (fm Z) (eq_zero_of_norm Z.pos.1 (by linarith)) (eq_zero_of_norm Z.pos.1 (by linarith))
    (eq_zero_of_norm Z.pos.1 (by linarith)) i

theorem norm_h_le (u v : Vec Z) : ((fm Z).h u v).norm ≤ nr u * nr v := by
  have := (gq_nonneg_and u v).1; unfold gq at this; linarith

/-- Among many vectors of bounded length with integral inner products, two are independent. -/
theorem exists_indep {C : ℕ} (S : Finset (Vec Z)) (hS : (2 * C + 1) ^ 2 < S.card)
    (hC : ∀ u ∈ S, nr u ≤ C) (hI : ∀ u ∈ S, ∀ v ∈ S, IsZ ((fm Z).h u v)) :
    ∃ u ∈ S, ∃ v ∈ S, 0 < gq u v := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ S, u ≠ 0 := by
    by_contra h; push Not at h
    have := card_le_one.2 fun a ha b hb ↦ (h a ha).trans (h b hb).symm
    have : 0 < (2 * C + 1) ^ 2 := by positivity
    omega
  have hpos : 0 < nr u := not_le.1 fun h ↦ hu0 (eq_zero_of_nr h)
  refine hS.not_ge ((card_le_card_of_injOn (fun v ↦ (fm Z).h v u) (t := zbox Z.δ C)
    (fun v hv ↦ mem_zbox Z.pos.1 (hI v hv u hu) ?_) fun v hv w hw e ↦ ?_).trans (card_zbox _))
  · push_cast
    exact (norm_h_le v u).trans (mul_le_mul (hC v hv) (hC u hu) hpos.le
      ((nr_nonneg v).trans (hC v hv)))
  · have e' : (fm Z).h v u = (fm Z).h w u := e
    ext i : 1
    refine sc_cancel hpos.ne' ?_
    rw [(gq_nonneg_and u v).2 (le_antisymm (hne u hu v hv) (gq_nonneg_and u v).1),
      (gq_nonneg_and u w).2 (le_antisymm (hne u hu w hw) (gq_nonneg_and u w).1), e']

end

end ShellLib
