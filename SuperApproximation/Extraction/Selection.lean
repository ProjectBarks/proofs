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

public import SuperApproximation.Extraction.Core
public import SuperApproximation.Extraction.Numerics

/-!
# Selection and sections for an extraction system
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}

/-- The scales attached to an exponent m. -/
theorem scales {m D₁ D₂ b : ℕ} (h₁ : 0 < D₁) (h₂ : 0 < D₂) (hb : 0 < b)
    (hm : D₁ * (D₂ * b) ≤ m) :
    b ≤ m / D₁ / D₂ ∧ D₂ * (m / D₁ / D₂) ≤ m / D₁ ∧ D₁ * (m / D₁) ≤ m ∧
      m ≤ 2 * D₁ * (m / D₁) ∧ m ≤ 4 * (D₁ * D₂) * (m / D₁ / D₂) := by
  have hk : D₂ * b ≤ m / D₁ := (Nat.le_div_iff_mul_le h₁).2 (by linarith)
  have hl : b ≤ m / D₁ / D₂ := (Nat.le_div_iff_mul_le h₂).2 (by linarith)
  have a1 := Nat.mul_div_le m D₁
  have a2 := Nat.mul_div_le (m / D₁) D₂
  have a3 := Nat.lt_mul_div_succ m h₁
  have a4 := Nat.lt_mul_div_succ (m / D₁) h₂
  generalize m / D₁ / D₂ = l at *
  generalize m / D₁ = k at *
  have b2 : k ≤ 2 * D₂ * l := by nlinarith
  have b1 : m ≤ 2 * D₁ * k := by
    have : 1 ≤ k := le_trans (Nat.mul_pos h₂ hb) hk
    nlinarith
  refine ⟨hl, a2, a1, b1, b1.trans ?_⟩
  calc 2 * D₁ * k ≤ 2 * D₁ * (2 * D₂ * l) := Nat.mul_le_mul_left _ b2
    _ = _ := by ring

theorem wsum_coe (J : Finset ℕ) (e : ℕ → ℕ) :
    ∑ i : J, (e i : ℝ) * Real.log i = wsum J e :=
  sum_coe_sort J fun p => (e p : ℝ) * Real.log p

open Classical in
/-- Selection for an extraction system. -/
theorem XSys.select (X : XSys G κ) {q C n : ℕ} {ϑ c : ℝ}
    (hsel : ∀ (I : Finset ℕ) (e : ℕ → ℕ) (l : ℕ → QMat M.n) (a : ℕ → QVec M.n) (b : ℕ → ℤ),
      (∀ p ∈ I, p.Prime ∧ p.Coprime q₀ ∧ M.PrimForm p (l p) (a p)) →
      (∏ p ∈ I, p ^ e p) ≤ q →
      ∀ n : ℕ, C * Real.log q ≤ n →
        walk (gens Ω) n (fun g => ϑ * Real.log q <
          ∑ p ∈ I, (open Classical in
            if DvdS q₀ (p ^ e p) (M.formG (l p) (a p) g - b p) then e p * Real.log p else 0)) ≤
          (q : ℝ) ^ (-c))
    (hq : X.md X.k ≤ q) (hn : C * Real.log q ≤ n) (U : Finset X.I) (f : X.I → Frm M)
    (hf : ∀ i ∈ U, M.PrimForm i (f i).1 (f i).2) :
    walk (gens Ω) n (fun g => ϑ * Real.log q < X.badw U f g) ≤ (q : ℝ) ^ (-c) := by
  let F : ℕ → Frm M := fun p => if h : p ∈ X.J then f ⟨p, h⟩ else 0
  have hF : ∀ i : X.I, F i = f i := fun i => dite_eq_left i.2
  set I := U.map (Function.Embedding.subtype fun p => p ∈ X.J)
  have hI : I ⊆ X.J := fun p hp => by
    obtain ⟨i, -, rfl⟩ := mem_map.1 hp; exact i.2
  refine (walk_mono fun g hg => ?_).trans (hsel I X.k (fun p => (F p).1) (fun p => (F p).2)
    (fun _ => 0) (fun p hp => ?_) ?_ n hn)
  · refine hg.trans_le (le_of_eq ?_)
    rw [sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.Embedding.coe_subtype, hF]
    rfl
  · obtain ⟨i, hi, rfl⟩ := mem_map.1 hp
    refine ⟨(X.hJ i i.2).1, (X.hJ i i.2).1.coprime_iff_not_dvd.2 (X.hq i), ?_⟩
    simp only [Function.Embedding.coe_subtype, hF]
    exact hf i hi
  · exact (Nat.le_of_dvd (X.md_mem X.k).1 (prod_dvd_prod_of_subset _ _ _ hI)).trans hq

/-- The section of an extraction system from a cover in the adjoint model. -/
def LevSec (M : AffModel q₀ d Ω) (κ c₀ : ℕ) : Prop :=
  ∀ (J : Finset ℕ), Primes q₀ J → ∀ (e m : ℕ → ℕ) (e₀ l' : ℕ), l' ∈ moduli q₀ →
      e₀ ∈ moduli q₀ → (∀ p ∈ J, e p + c₀ ≤ m p ∧ p ^ (m p + κ + 16) ∣ l') →
      (∀ r ∈ e₀.primeFactors, r ∈ J → e₀.factorization r ≤ e r) → ∀ (A : Set (gen Ω)) (C : ℕ),
      CoversIn (M.ker e₀) (M.ker l') (ball A C) →
      ∀ x : Fam M.𝔤.D, (∀ p ∈ J, ∀ [Fact p.Prime], Dv (e p + c₀ : ℕ) (x p)) →
        ∃ y ∈ ball A (M.B.factorial * C), ∀ p ∈ J, ∀ [Fact p.Prime], M.Nr p (m p) y (x p)

theorem XSys.sec_of {c₀ : ℕ} (hS : LevSec M κ c₀) (X : XSys G κ) {e₀ l' : ℕ}
    (hl' : l' ∈ moduli q₀) (he₀ : e₀ ∈ moduli q₀)
    (he : ∀ p ∈ X.J, e₀.factorization p + c₀ + κ ≤ X.l p)
    (hd : ∀ p ∈ X.J, p ^ (X.m p + κ + 16) ∣ l') {A : Set (gen Ω)} {C C' : ℕ}
    (hC : CoversIn (M.ker e₀) (M.ker l') (ball A C)) (hC' : M.B.factorial * C ≤ C') :
    X.Sec (ball A C') := fun x hx => by
  obtain ⟨y, hy, h⟩ := hS X.J X.hJ e₀.factorization X.m e₀ l' hl' he₀
    (fun p hp => ⟨by have := he p hp; have := X.hk p hp; have := X.hm p hp; omega, hd p hp⟩)
    (fun _ _ _ => le_rfl)
    A C hC x fun p hp _ => (hx p hp).mono (by have := he p hp; omega)
  exact ⟨y, ball_le hC' hy, h⟩

end

end Shared
