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

public import FunctionFieldKernel.StrongApprox.Hyp

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace StrongApproximation

open KernelCore KernelCore.Approx
open KernelCore.Algebra (Q sc Bd sc_mul mul_sc sc_smul sq_eq star_eq_sub exists_bd nadd_le
  exists_root_quadratic)

/-! # Expansion under conjugation by a hyperbolic element -/

section Alg

variable {F : Type} [Field F] {a b : F}

/-- A hyperbolic element written through complementary idempotents. -/
structure Idem (s : Q F a b) where
  l : F
  E : Q F a b
  l0 : l ≠ 0
  idem : E * E = E
  eq : s = l • E + l⁻¹ • (1 - E)

namespace Idem

variable {s : Q F a b} (I : Idem s)

theorem EF : I.E * (1 - I.E) = 0 := by rw [mul_sub, mul_one, I.idem, sub_self]
theorem FE : (1 - I.E) * I.E = 0 := by rw [sub_mul, one_mul, I.idem, sub_self]
theorem FF : (1 - I.E) * (1 - I.E) = 1 - I.E := by rw [sub_mul, one_mul, I.EF, sub_zero]

/-- The element `x E + y (1 - E)`. -/
def dg (x y : F) : Q F a b := x • I.E + y • (1 - I.E)

theorem dg_mul (x y x' y' : F) : I.dg x y * I.dg x' y' = I.dg (x * x') (y * y') := by
  simp only [dg, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, I.idem, I.EF, I.FE, I.FF,
    smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm x', mul_comm y']

theorem dg_one : I.dg 1 1 = 1 := by simp [dg]

theorem dg_pow (x y : F) (n : ℕ) : I.dg x y ^ n = I.dg (x ^ n) (y ^ n) := by
  induction n with
  | zero => simp [dg_one]
  | succ n ih => rw [pow_succ, ih, dg_mul, ← pow_succ, ← pow_succ]

theorem dg_E (x y : F) : I.dg x y * I.E = x • I.E := by
  simp [dg, add_mul, I.idem, I.FE]

theorem E_dg (x y : F) : I.E * I.dg x y = x • I.E := by
  simp [dg, mul_add, I.idem, I.EF]

theorem dg_F (x y : F) : I.dg x y * (1 - I.E) = y • (1 - I.E) := by
  simp only [dg, add_mul, smul_mul_assoc, I.EF, I.FF, smul_zero, zero_add]

theorem F_dg (x y : F) : (1 - I.E) * I.dg x y = y • (1 - I.E) := by
  simp only [dg, mul_add, mul_smul_comm, I.FE, I.FF, smul_zero, zero_add]

theorem s_eq : s = I.dg I.l I.l⁻¹ := I.eq

theorem star_eq (hs : nrd s = 1) : star s = I.dg I.l⁻¹ I.l := by
  have h1 : s * star s = 1 := by rw [KernelCore.Algebra.mul_star_self, hs]; rfl
  have h2 : I.dg I.l⁻¹ I.l * s = 1 := by
    rw [congrArg (I.dg I.l⁻¹ I.l * ·) I.s_eq, dg_mul, inv_mul_cancel₀ I.l0, mul_inv_cancel₀ I.l0, dg_one]
  rw [← one_mul (star s), ← h2, mul_assoc, h1, mul_one]

/-- Conjugation by `s ^ n`. -/
def cj (n : ℕ) (y : Q F a b) : Q F a b := s ^ n * y * star s ^ n

theorem up (hs : nrd s = 1) (n : ℕ) (y : Q F a b) :
    I.E * cj (s := s) n y * (1 - I.E) = (I.l ^ 2) ^ n • (I.E * y * (1 - I.E)) := by
  rw [cj, I.star_eq hs]
  rw [congrArg (· ^ n) I.s_eq, dg_pow, dg_pow]
  simp only [← mul_assoc]
  rw [E_dg, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc _ _ (1 - I.E), dg_F,
    mul_smul_comm, smul_smul, ← mul_pow, ← sq]

theorem comm_of (y : Q F a b) (h1 : I.E * y * (1 - I.E) = 0)
    (h2 : (1 - I.E) * y * I.E = 0) : Commute s y := by
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
  have : Commute I.E y := h1.trans h2.symm
  rw [I.eq]
  exact (this.smul_left _).add_left (((Commute.one_left y).sub_left this).smul_left _)

/-- The decomposition of `star s`. -/
def dual (hs : nrd s = 1) : Idem (star s) where
  l := I.l
  E := 1 - I.E
  l0 := I.l0
  idem := I.FF
  eq := by rw [sub_sub_cancel, add_comm]; exact I.star_eq hs

end Idem

/-- The idempotents attached to a root `l` of the characteristic polynomial. -/
def Idem.ofRoot {s : Q F a b} (hs : nrd s = 1) {l : F} (hl : l ^ 2 - trd s * l + 1 = 0)
    (hne : l - l⁻¹ ≠ 0) : Idem s :=
  have l0 : l ≠ 0 := fun h => by simp [h] at hl
  have ht : trd s = l + l⁻¹ := by field_simp; linear_combination -hl
  { l := l
    E := (l - l⁻¹)⁻¹ • (s - sc l⁻¹)
    l0 := l0
    idem := by
      have : (s - sc l⁻¹) * (s - sc l⁻¹) = (l - l⁻¹) • (s - sc l⁻¹) := by
        have e2 : ∀ r : F, (sc r : Q F a b) = r • 1 := fun r => by rw [← sc_mul, mul_one]
        have e3 : (1 : F) = l * l⁻¹ := (mul_inv_cancel₀ l0).symm
        rw [sub_mul, mul_sub, mul_sub, sq_eq, hs, ht, e2, e2, one_smul]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        match_scalars
        · ring
        · linear_combination -e3
      rw [smul_mul_smul_comm, this, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    eq := by
      have e2 : ∀ r : F, (sc r : Q F a b) = r • 1 := fun r => by rw [← sc_mul, mul_one]
      rw [e2]
      rw [show ∀ (x : Q F a b), l • (l - l⁻¹)⁻¹ • (s - x) + l⁻¹ • (1 - (l - l⁻¹)⁻¹ • (s - x)) =
        ((l - l⁻¹) * (l - l⁻¹)⁻¹) • (s - x) + l⁻¹ • 1 from fun x => by module,
        mul_inv_cancel₀ hne, one_smul, sub_add_cancel] }

end Alg

section Loc

variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [NeZero (2 : F)]
  {a b : F}

theorem exists_idem {s : Q F a b} (hs : nrd s = 1) (ht : 1 < ‖trd s‖) :
    ∃ I : Idem s, 1 < ‖I.l‖ := by
  obtain ⟨z, hz⟩ := exists_root_quadratic (t := trd s) (n := 1)
    (by rw [norm_one]; exact one_lt_pow₀ ht two_ne_zero)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have htr : trd s = z + z⁻¹ := by field_simp; linear_combination -hz
  have key : ∀ l : F, l ^ 2 - trd s * l + 1 = 0 → 1 < ‖l‖ → ∃ I : Idem s, 1 < ‖I.l‖ :=
    fun l hl h1 => ⟨Idem.ofRoot hs hl (sub_ne_zero.2 fun e => by
      have : ‖l⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
      rw [← e] at this; linarith), h1⟩
  have hbig : 1 < ‖z‖ ∨ 1 < ‖z⁻¹‖ := by
    rw [htr] at ht; exact lt_max_iff.1 (ht.trans_le (nadd_le _ _))
  exact hbig.elim (key z hz) (key z⁻¹ (by rw [htr]; field_simp; ring))

/-- If some component expands, the conjugates are unbounded. -/
theorem Idem.unbounded {s : Q F a b} (I : Idem s) (hs : nrd s = 1) (hl : 1 < ‖I.l‖)
    {y : Q F a b} (hy : I.E * y * (1 - I.E) ≠ 0) (C : ℝ) :
    ∃ n, ¬ Bd C (Idem.cj (s := s) n y) := by
  obtain ⟨C₁, -, h₁⟩ := exists_bd I.E
  obtain ⟨C₂, -, h₂⟩ := exists_bd (1 - I.E)
  obtain ⟨i, hi⟩ : ∃ i, KernelCore.Algebra.coord (I.E * y * (1 - I.E)) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (KernelCore.Algebra.ext_coord fun i => by simp [h i])
  have hi := norm_pos_iff.2 hi
  have hl2 : 1 < ‖I.l ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ hl two_ne_zero
  set D := KernelCore.Algebra.mulC a b * (KernelCore.Algebra.mulC a b * C₁ * C) * C₂
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D / ‖KernelCore.Algebra.coord (I.E * y * (1 - I.E)) i‖) hl2
  refine ⟨n, fun hb => hn.not_ge ?_⟩
  have := ((h₁.mul hb).mul h₂) i
  rw [I.up hs, KernelCore.Algebra.coord_smul, norm_mul, norm_pow] at this
  exact (le_div_iff₀ hi).2 this

/-- Conjugating by `s` or by `star s` expands every element not commuting with `s`. -/
theorem exists_unbounded {s y : Q F a b} (hs : nrd s = 1) (ht : 1 < ‖trd s‖)
    (hc : ¬ Commute s y) :
    (∀ C, ∃ n, ¬ Bd C (Idem.cj (s := s) n y)) ∨ ∀ C, ∃ n, ¬ Bd C (Idem.cj (s := star s) n y) := by
  obtain ⟨I, hl⟩ := exists_idem hs ht
  by_cases h1 : I.E * y * (1 - I.E) = 0
  · refine Or.inr ((I.dual hs).unbounded (by rw [nrd_star, hs]) hl fun h2 => hc (I.comm_of y h1 ?_))
    change (1 - I.E) * y * (1 - (1 - I.E)) = 0 at h2
    rwa [sub_sub_cancel] at h2
  · exact Or.inl (I.unbounded hs hl h1)

end Loc

end StrongApproximation

end
