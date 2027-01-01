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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CubicSupply.Ar.Alg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The shape of matrices in an eigenbasis of `t` -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

open Matrix CubicSupply.Ar

variable {K : Type} [Field K] {d : ℕ}

/-- `l i` or its inverse `m i`. -/
def pr {R : Type} (l m : Fin 3 → R) (p : Fin 3 × Fin 2) : R := if p.2 = 0 then l p.1 else m p.1

@[simp] theorem pr_zero {R : Type} (l m : Fin 3 → R) (i : Fin 3) : pr l m (i, 0) = l i := rfl
@[simp] theorem pr_one {R : Type} (l m : Fin 3 → R) (i : Fin 3) : pr l m (i, 1) = m i := rfl

theorem map_pr {R S : Type} (φ : R → S) (l m : Fin 3 → R) (p : Fin 3 × Fin 2) :
    φ (pr l m p) = pr (fun i => φ (l i)) (fun i => φ (m i)) p := by
  unfold pr; split_ifs <;> rfl

theorem prod_pr {R : Type} [CommRing R] (g : Fin 3 × Fin 2 → R) :
    ∏ p, g p = (g (0, 0) * g (0, 1)) * (g (1, 0) * g (1, 1)) * (g (2, 0) * g (2, 1)) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]; simp [Fin.prod_univ_two]

theorem pr_mul {R : Type} [CommRing R] {l m : Fin 3 → R} (h : ∀ i, l i * m i = 1)
    (p : Fin 3 × Fin 2) : pr l m p * pr m l p = 1 := by
  unfold pr; split_ifs
  · exact h _
  · rw [mul_comm]; exact h _

theorem pr_add {R : Type} [CommRing R] (l m : Fin 3 → R) (p : Fin 3 × Fin 2) :
    pr l m p + pr m l p = l p.1 + m p.1 := by
  unfold pr; split_ifs
  · rfl
  · rw [add_comm]

theorem pr_flip {R : Type} (l m : Fin 3 → R) (p : Fin 3 × Fin 2) :
    ∃ q : Fin 3 × Fin 2, q.1 = p.1 ∧ q.2 ≠ p.2 ∧ pr l m q = pr m l p := by
  obtain ⟨i, a⟩ := p
  fin_cases a
  · exact ⟨(i, 1), rfl, by simp, rfl⟩
  · exact ⟨(i, 0), rfl, by simp, rfl⟩

/-- Conjugation into the eigenbasis. -/
def cj (A B X : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K := B * X * A

section
variable {A B : Matrix (Fin d) (Fin d) K} (hAB : A * B = 1) (hBA : B * A = 1)
include hAB

theorem cj_mul (X Y : Matrix (Fin d) (Fin d) K) : cj A B (X * Y) = cj A B X * cj A B Y := by
  unfold cj
  rw [show B * X * A * (B * Y * A) = B * X * (A * B) * Y * A by simp only [mul_assoc], hAB,
    mul_one]
  simp only [mul_assoc]

omit hAB in
theorem cj_add (X Y : Matrix (Fin d) (Fin d) K) : cj A B (X + Y) = cj A B X + cj A B Y := by
  simp [cj, Matrix.mul_add, Matrix.add_mul]

omit hAB in
theorem cj_smul (c : K) (X : Matrix (Fin d) (Fin d) K) : cj A B (c • X) = c • cj A B X := by
  simp [cj]

include hBA in
theorem cj_inj : Function.Injective (cj A B) := fun X Y h => by
  have := congrArg (fun Z => A * Z * B) h
  simpa only [cj, ← mul_assoc, hAB, one_mul, mul_assoc _ A B, mul_one] using this

end

theorem dg_add (a b : Fin d → K) : diagonal a + diagonal b = diagonal fun i => a i + b i :=
  diagonal_add a b

theorem dg_smul (c : K) (a : Fin d → K) : c • diagonal a = diagonal fun i => c * a i :=
  (diagonal_smul c a).symm

theorem dg_mul (a b : Fin d → K) : diagonal a * diagonal b = diagonal fun i => a i * b i :=
  diagonal_mul_diagonal a b

theorem dg_inj {a b : Fin d → K} (h : diagonal a = diagonal b) (i : Fin d) : a i = b i :=
  diagonal_injective h ▸ rfl

/-- In an eigenbasis of `T`, the involution swaps paired lines and every polynomial in `W`
acts by scalars on the planes. -/
theorem shape [CharZero K] (σ : Fin 3 × Fin 2 ≃ Fin d) {A B T T' S W E : Matrix (Fin d) (Fin d) K}
    (hAB : A * B = 1) (hBA : B * A = 1) {l m r : Fin 3 → K} {α β γ : K}
    (hlm : ∀ i, l i * m i = 1) (hr : ∀ i, l i + m i = 2 + 4 * r i)
    (hinj : Function.Injective (pr l m))
    (hT : cj A B T = diagonal fun j => pr l m (σ.symm j)) (hT' : T * T' = 1)
    (hW : T + T' = (2 : K) • 1 + (4 : K) • W) (hS : T * S * T = S)
    (hE : E = α • 1 + β • W + γ • (W * W)) :
    cj A B E = diagonal (fun j => el (r (σ.symm j).1) α β γ) ∧
      ∀ p q, cj A B S (σ p) (σ q) ≠ 0 → p.1 = q.1 ∧ p.2 ≠ q.2 := by
  have h1 : cj A B 1 = diagonal fun _ => (1 : K) := by rw [cj, mul_one, hBA]; rfl
  have hT2 : cj A B T' = diagonal fun j => pr m l (σ.symm j) := by
    have e : (diagonal fun j => pr m l (σ.symm j)) * cj A B T = 1 := by
      rw [hT, dg_mul, ← diagonal_one]; congr 1; funext j; rw [mul_comm]; exact pr_mul hlm _
    rw [← one_mul (cj A B T'), ← e, mul_assoc, ← cj_mul hAB, hT', h1]; simp
  have hW2 : cj A B W = diagonal fun j => r (σ.symm j).1 := by
    have e := congrArg (cj A B) hW
    rw [cj_add, cj_add, cj_smul, cj_smul, hT, hT2, h1, dg_add, dg_smul] at e
    have e2 : (4 : K) • cj A B W = (4 : K) • diagonal fun j => r (σ.symm j).1 := by
      rw [← add_right_inj (diagonal fun _ : Fin d => (2 : K) * 1), ← e, dg_smul, dg_add]
      congr 1; funext j; rw [pr_add, hr]; ring
    exact smul_right_injective _ (by norm_num) e2
  refine ⟨?_, fun p q hpq => ?_⟩
  · rw [hE, cj_add, cj_add, cj_smul, cj_smul, cj_smul, cj_mul hAB, h1, hW2, dg_smul, dg_smul,
      dg_mul, dg_smul, dg_add, dg_add]
    congr 1; funext j; unfold el; ring
  · have e := congrFun (congrFun (congrArg (cj A B) hS) (σ p)) (σ q)
    rw [cj_mul hAB, cj_mul hAB, hT, mul_diagonal, diagonal_mul] at e
    simp only [Equiv.symm_apply_apply] at e
    obtain ⟨q', h1, h2, h3⟩ := pr_flip l m q
    have : pr l m p = pr l m q' := by
      rw [h3]
      have h4 := pr_mul hlm q
      apply mul_right_cancel₀ hpq
      linear_combination pr m l q * e - pr l m p * cj A B S (σ p) (σ q) * h4
    obtain rfl := hinj this
    exact ⟨h1, h2⟩

end CubicSupply.Sup
end
