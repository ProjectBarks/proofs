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
public import CubicKernel.AbelianQuotients.Norms

@[expose] public section

/-! # The quadric of elements `y` with `h y` conjugate to `y` -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {h x y z : Z.D}

/-! ### Cubic subfields -/

/-- `α x² + β x + γ`. -/
def l3 (x : Z.D) (α β γ : ℚ) : Z.D := α • x ^ 2 + β • x + γ • (1 : Z.D)

theorem l3_eq_zero (hx : NonRat x) {α β γ : ℚ} (e : l3 x α β γ = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have : C α * X ^ 2 + C β * X + C γ = (0 : ℚ[X]) := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero ℚ x hne (p := C α * X ^ 2 + C β * X + C γ)
      (by simpa [l3, Algebra.smul_def] using e)
    have h2 := natDegree_le_natDegree h1
    rw [minpoly_eq_chi hx, chi_natDegree] at h2
    have h3 : (C α * X ^ 2 + C β * X + C γ).natDegree ≤ 2 := by compute_degree
    omega
  have c0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) this
  have c1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) this
  have c2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) this
  simp at c0 c1 c2
  exact ⟨c2, c1, c0⟩

theorem rat_of_sq {q : ℚ} (e : x * x = algebraMap ℚ Z.D q) : ¬ NonRat x := fun hx ↦
  one_ne_zero (l3_eq_zero hx (α := 1) (β := 0) (γ := -q) (by
    rw [l3, sq, e, ← Algebra.algebraMap_eq_smul_one]; simp)).1

theorem commute_l3 (x : Z.D) (α β γ : ℚ) : Commute x (l3 x α β γ) :=
  ((((Commute.refl x).pow_right 2).smul_right α).add_right ((Commute.refl x).smul_right β)).add_right
    ((Commute.one_right x).smul_right γ)

theorem exists_l3 (hx : NonRat x) (hz : Commute x z) : ∃ α β γ, z = l3 x α β γ := by
  obtain ⟨p, rfl⟩ := exists_aeval_of_commute hx hz
  have hd : (p %ₘ chi x).natDegree < 3 := by
    have := natDegree_modByMonic_lt p (chi_monic x) (fun e ↦ by
      have := chi_natDegree x; rw [e] at this; simp at this)
    rwa [chi_natDegree] at this
  refine ⟨(p %ₘ chi x).coeff 2, (p %ₘ chi x).coeff 1, (p %ₘ chi x).coeff 0, ?_⟩
  rw [← aeval_modByMonic_eq_self_of_root (aeval_chi x), aeval_eq_sum_range' hd]
  simp [Finset.sum_range_succ, l3]; abel

theorem nonRat_of_ne_one (hn : nrdQ h = 1) (h1 : h ≠ 1) : NonRat h := by
  rintro ⟨q, rfl⟩
  rw [nrdQ_algebraMap] at hn
  have : q = 1 := by
    have : (q - 1) * ((q + 1 / 2) ^ 2 + 3 / 4) = 0 := by linear_combination hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by positivity))
  exact h1 (by rw [this, map_one])

theorem ne_zero_of_nrd (hn : nrdQ h = 1) : h ≠ 0 := by rintro rfl; simp at hn

theorem exists_not_commute (hx : NonRat x) : ∃ a : Z.D, a * x ≠ x * a := by
  by_contra! H
  obtain ⟨a, ha⟩ := exists_trSum (Z := Z)
  have h1 := ha 1
  simp only [mul_one, trd_one] at h1
  have h2 : trd x • (1 : Z.D) = (3 : ℚ) • x := by
    rw [ha]
    simp only [H, mul_assoc, ← Finset.mul_sum, ← h1, mul_smul_comm, mul_one]
  refine hx ⟨trd x / 3, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ three_ne_zero]

/-- No element of `Dˣ` conjugates `h ≠ 1` to its inverse. -/
theorem eq_zero_of_inv_conj (hn : nrdQ h = 1) (h1 : h ≠ 1) (e : h * z * h = z) : z = 0 := by
  by_contra hz
  have h0 := ne_zero_of_nrd hn
  have e' : z * h = h⁻¹ * z := by
    conv_rhs => rw [← e]
    rw [mul_assoc, inv_mul_cancel_left₀ h0]
  have c : Commute h (z * z) := by
    change h * (z * z) = z * z * h
    rw [mul_assoc z, e', ← mul_assoc z, show z * h⁻¹ = h * z by
      rw [mul_inv_eq_iff_eq_mul₀ h0, e], mul_assoc]
  have c' : Commute h z := by
    by_cases hr : NonRat (z * z)
    · obtain ⟨p, rfl⟩ := exists_aeval_of_commute hr c.symm
      have : Commute (z * z) z := (Commute.refl z).mul_left (Commute.refl z)
      have := Algebra.commute_of_mem_adjoin_singleton_of_commute
        (aeval_mem_adjoin_singleton ℚ (z * z) (p := p)) this.symm
      exact this.symm
    · obtain ⟨q, hq⟩ := not_not.1 hr
      obtain ⟨r, rfl⟩ := not_not.1 (rat_of_sq hq.symm)
      exact (Algebra.commute_algebraMap_right r h)
  rw [c'.eq, mul_assoc] at e
  have e2 : h * h = 1 := mul_left_cancel₀ hz (e.trans (mul_one z).symm)
  exact rat_of_sq (q := 1) (by rw [e2, map_one]) (nonRat_of_ne_one hn h1)

/-! ### The forms -/

/-- `trd (h y) - trd y`. -/
def Lf (h y : Z.D) : ℚ := trd ((h - 1) * y)

/-- The polar form of `trd (y²) - trd ((h y)²)`. -/
def Bf (h y z : Z.D) : ℚ := trd ((z - h * z * h) * y)

/-- `y` lies on the quadric of `h`. -/
def OnQ (h y : Z.D) : Prop := Lf h y = 0 ∧ Bf h y y = 0

theorem Bf_comm (h y z : Z.D) : Bf h y z = Bf h z y := by
  simp only [Bf, sub_mul, map_sub]
  rw [trd_comm z y, trd_comm _ y, ← mul_assoc, ← mul_assoc, trd_comm _ h, ← mul_assoc,
    ← mul_assoc]

theorem Bf_add_left (h y y' z : Z.D) : Bf h (y + y') z = Bf h y z + Bf h y' z := by
  simp [Bf, mul_add]

theorem Bf_sub_left (h y y' z : Z.D) : Bf h (y - y') z = Bf h y z - Bf h y' z := by
  simp [Bf, mul_sub]

theorem Bf_smul_left (h y z : Z.D) (q : ℚ) : Bf h (q • y) z = q * Bf h y z := by simp [Bf]

theorem Bf_sub_right (h y z z' : Z.D) : Bf h y (z - z') = Bf h y z - Bf h y z' := by
  rw [Bf_comm, Bf_sub_left, Bf_comm h z, Bf_comm h z']

theorem Bf_smul_right (h y z : Z.D) (q : ℚ) : Bf h y (q • z) = q * Bf h y z := by
  rw [Bf_comm, Bf_smul_left, Bf_comm]

theorem Lf_sub (h y z : Z.D) : Lf h (y - z) = Lf h y - Lf h z := by simp [Lf, mul_sub]
theorem Lf_add (h y z : Z.D) : Lf h (y + z) = Lf h y + Lf h z := by simp [Lf, mul_add]
theorem Lf_smul (h y : Z.D) (q : ℚ) : Lf h (q • y) = q * Lf h y := by simp [Lf]

theorem onQ_iff (hn : nrdQ h = 1) :
    OnQ h y ↔ trd (h * y) = trd y ∧ mid (h * y) = mid y := by
  have : Bf h y y = trd (y ^ 2) - trd ((h * y) ^ 2) := by
    simp only [Bf, sub_mul, map_sub, sq, mul_assoc]
  rw [OnQ, this, Lf, sub_mul, one_mul, map_sub, sub_eq_zero, sub_eq_zero, mid, mid]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by rw [a, b]⟩
  · rintro ⟨a, b⟩; exact ⟨a, by rw [a] at b; linarith⟩

theorem chi_eq_of_onQ (hn : nrdQ h = 1) (hy : OnQ h y) : chi (h * y) = chi y := by
  obtain ⟨a, b⟩ := (onQ_iff hn).1 hy
  rw [chi, chi, a, b, map_mul, hn, one_mul]

theorem OnQ.smul (hy : OnQ h y) (q : ℚ) : OnQ h (q • y) :=
  ⟨by rw [Lf_smul, hy.1, mul_zero], by rw [Bf_smul_left, Bf_smul_right, hy.2, mul_zero, mul_zero]⟩

theorem onQ_of_conj (hn : nrdQ h = 1) (hx : x ≠ 0) (e : x * y = h * y * x) : OnQ h y := by
  have : h * y = x * y * x⁻¹ := by rw [e, mul_inv_cancel_right₀ hx]
  have s : (x * y * x⁻¹) ^ 2 = x * y ^ 2 * x⁻¹ := by
    simp only [sq, mul_assoc, inv_mul_cancel_left₀ hx]
  rw [onQ_iff hn, this, mid, mid, s]
  have t (w : Z.D) : trd (x * w * x⁻¹) = trd w := by
    rw [trd_comm, inv_mul_cancel_left₀ hx]
  exact ⟨t _, by rw [t, t]⟩

theorem nonRat_of_onQ (hn : nrdQ h = 1) (h1 : h ≠ 1) (hy0 : y ≠ 0) (hy : OnQ h y) : NonRat y := by
  rintro ⟨q, rfl⟩
  have hq : q ≠ 0 := by rintro rfl; simp at hy0
  rw [Algebra.algebraMap_eq_smul_one] at hy
  have := hy.smul q⁻¹
  rw [inv_smul_smul₀ hq] at this
  have e := chi_eq_of_onQ hn this
  rw [mul_one] at e
  obtain ⟨a, b, c⟩ := cubic_inj e
  have c3 := cube_eq_D h
  have c1 := cube_eq_D (1 : Z.D)
  rw [a, b, c] at c3
  simp only [one_pow, trd_one, map_one, one_smul] at c1 c3
  have m : mid (1 : Z.D) = 3 := by norm_num [mid]
  rw [m] at c3
  have : (h - 1) ^ 3 = 0 := by
    have : (h - 1) ^ 3 = h ^ 3 - (3 : ℚ) • h ^ 2 + (3 : ℚ) • h - 1 := by
      rw [show (3 : ℚ) = 2 + 1 by norm_num, add_smul, add_smul, two_smul, two_smul, one_smul,
        one_smul]; noncomm_ring
    rw [this, c3]; abel
  exact h1 (sub_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 this))

/-! ### Stereographic projection -/

/-- Projection onto the kernel of `Lf h` along `e`. -/
def pj (h e w : Z.D) : Z.D := Lf h e • w - Lf h w • e

theorem Lf_pj (h e w : Z.D) : Lf h (pj h e w) = 0 := by rw [pj, Lf_sub, Lf_smul, Lf_smul]; ring

/-- The second intersection of the line `p w` with the quadric. -/
def st (h p w : Z.D) : Z.D := Bf h w w • p - (2 * Bf h w p) • w

theorem onQ_st {p w : Z.D} (hp : OnQ h p) (hw : Lf h w = 0) : OnQ h (st h p w) := by
  refine ⟨by rw [st, Lf_sub, Lf_smul, Lf_smul, hp.1, hw]; ring, ?_⟩
  rw [st, Bf_sub_left, Bf_smul_left, Bf_smul_left, Bf_sub_right, Bf_sub_right, Bf_smul_right,
    Bf_smul_right, Bf_smul_right, Bf_smul_right, hp.2, Bf_comm h p w]; ring

theorem Bf_st (h p w y : Z.D) : Bf h (st h p w) y = Bf h w w * Bf h p y - 2 * Bf h w p * Bf h w y := by
  rw [st, Bf_sub_left, Bf_smul_left, Bf_smul_left]

theorem st_of_onQ (p : Z.D) (hy : OnQ h y) : st h p y = (-(2 * Bf h y p)) • y := by
  rw [st, hy.2, zero_smul, zero_sub, neg_smul]

/-- No point of the quadric off `ℚ(h)`, and no `y` with `x y = h y x`, lies in the radical. -/
theorem exists_Bf_ne {e : Z.D} (hn : nrdQ h = 1) (h1 : h ≠ 1) (he : Lf h e ≠ 0)
    (hz : ∀ μ ν : ℚ, μ ≠ 0 → μ • (z * (1 + h)) + ν • (1 : Z.D) ≠ 0) :
    ∃ w, Bf h (pj h e w) z ≠ 0 := by
  by_contra! H
  have key : Lf h e • (z - h * z * h) - Bf h e z • (h - 1) = 0 := eq_zero_of_trd fun w ↦ by
    have := H w
    rw [pj, Bf_sub_left, Bf_smul_left, Bf_smul_left] at this
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_comm (Bf h e z)]
    exact this
  refine hz _ _ he (eq_zero_of_inv_conj hn h1 (z := Lf h e • (z * (1 + h)) + Bf h e z • 1) ?_)
  rw [eq_comm, ← sub_eq_zero]
  have := congrArg (· * (1 + h)) key
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    zero_mul, mul_assoc] at this ⊢
  linear_combination (norm := module) this

theorem exists_both {f g : Z.D → ℚ} (hf : ∀ u v, f (u + v) = f u + f v)
    (hg : ∀ u v, g (u + v) = g u + g v) (h1 : ∃ u, f u ≠ 0) (h2 : ∃ v, g v ≠ 0) :
    ∃ w, f w ≠ 0 ∧ g w ≠ 0 := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  by_cases a : g u = 0
  · by_cases b : f v = 0
    · exact ⟨u + v, by rwa [hf, b, add_zero], by rwa [hg, a, zero_add]⟩
    · exact ⟨v, b, hv⟩
  · exact ⟨u, hu, a⟩

theorem pj_add (h e u v : Z.D) : pj h e (u + v) = pj h e u + pj h e v := by
  simp only [pj, Lf_add, smul_add, add_smul]; abel

theorem exists_Lf_ne (h1 : h ≠ 1) : ∃ e, Lf h e ≠ 0 := by
  by_contra! H; exact h1 (sub_eq_zero.1 (eq_zero_of_trd H))

end

end CubicKernel.Core.AM
