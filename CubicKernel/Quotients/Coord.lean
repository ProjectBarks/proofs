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
public import CubicKernel.Quotients.VT
public import CubicKernel.AbelianQuotients.Main

@[expose] public section

/-! # A V-topology on D is a product topology -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.MPf

noncomputable section

open CubicKernel.Defs CubicKernel.Arith CubicKernel.Core.AM

variable {Z : Setup}

/-- The `i`-th coordinate. -/
abbrev cr (i : Fin 9) (x : Z.D) : ℚ := (ob Z).repr x i

theorem ct_trd (T : VT Z.D) (c : Z.D) : T.Ct fun x ↦ algebraMap ℚ Z.D (trd (c * x)) := by
  obtain ⟨a, ha⟩ := exists_trSum (Z := Z)
  intro P hP
  refine T.mono (T.ct_sum Finset.univ (fun i ↦ T.ct_lr (a i * c) (ob Z i)) P hP) fun x hx ↦ ?_
  simpa only [Algebra.algebraMap_eq_smul_one, ha, mul_assoc] using hx

theorem ct_cr (T : VT Z.D) (i : Fin 9) : T.Ct fun x ↦ algebraMap ℚ Z.D (cr i x) := by
  simpa only [cr, ← trd_dual] using ct_trd T (dual Z i)

/-- The restriction to `ℚ`. -/
def ratT (T : VT Z.D) : VT ℚ := T.comap (algebraMap ℚ Z.D) fun hP ↦ by
  obtain ⟨x, hx, hx0⟩ := T.nz (T.all Finset.univ fun i _ ↦ ct_cr T i _ hP)
  by_contra h
  push Not at h
  refine hx0 ((ob Z).repr.injective (Finsupp.ext fun i ↦ ?_))
  simpa using h _ (hx i (Finset.mem_univ i))

/-- `T` is the topology of `g`. -/
structure IsG (T : VT ℚ) (g : Gau) : Prop where
  coarse : ∀ {W}, T.N W → ∃ c : ℚ, c ≠ 0 ∧ ∀ x, g.U (c * x) → W x
  fine : T.N g.U

theorem isG_of {T : VT ℚ} {g : Gau} {M : ℚ → Prop} (hM : T.N M) {c : ℚ} (hc : c ≠ 0)
    (h : ∀ x, M x → g.U (c * x)) : IsG T g :=
  ⟨Gau.exists_in T hM hc h, T.mono (T.left c⁻¹ hM) fun x hx ↦
    Gau.congr (h _ hx) (by field_simp)⟩

/-- All coordinates lie in a ball. -/
def Box (g : Gau) (c : ℚ) (x : Z.D) : Prop := ∀ i, g.U (c * cr i x)

variable {T : VT Z.D} {g : Gau}

theorem IsG.box (h : IsG (ratT T) g) {P : Z.D → Prop} (hP : T.N P) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x, Box g c x → P x := by
  -- induct over the set of coordinates
  have key : ∀ (s : Finset (Fin 9)) {P : Z.D → Prop}, T.N P →
      ∃ c : ℚ, c ≠ 0 ∧ ∀ x : Z.D, Box g c x → P (∑ i ∈ s, cr i x • ob Z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun hP ↦ ⟨1, one_ne_zero, fun _ _ ↦ by simpa using T.zero hP⟩
    | insert i s hi ih =>
      intro P hP
      obtain ⟨R, hR, hRR⟩ := T.add hP
      obtain ⟨c, hc, h1⟩ := h.coarse (W := fun q ↦ R (algebraMap ℚ Z.D q * ob Z i))
        ⟨_, T.right (ob Z i) hR, fun _ ↦ id⟩
      obtain ⟨d, hd, h2⟩ := ih hR
      obtain ⟨e, he, h3⟩ := Gau.exists_both (g := g) hc hd
      refine ⟨e, he, fun x hx ↦ ?_⟩
      rw [Finset.sum_insert hi, Algebra.smul_def]
      exact hRR _ _ (h1 _ (h3 _ (hx i)).1) (h2 x fun j ↦ (h3 _ (hx j)).2)
  obtain ⟨c, hc, h'⟩ := key Finset.univ hP
  exact ⟨c, hc, fun x hx ↦ by simpa using h' x hx⟩

theorem IsG.near (h : IsG (ratT T) g) (d : Z.D) (c : ℚ) :
    T.N fun x ↦ g.U (c * trd (d * x)) := by
  obtain ⟨R, hR, h'⟩ := h.fine
  exact T.mono (ct_trd T (c • d) _ hR) fun x hx ↦ by
    simpa using h' _ hx

/-! ### Approximate zero divisors -/

/-- The value of the characteristic polynomial. -/
abbrev chiV (x : Z.D) (t : ℚ) : ℚ := t ^ 3 - trd x * t ^ 2 + mid x * t - nrdQ x

theorem chiV_mul (x : Z.D) (t : ℚ) :
    l3 x 0 1 (-t) * l3 x 1 (t - trd x) (t ^ 2 - trd x * t + mid x) =
      algebraMap ℚ Z.D (-chiV x t) := by
  have h := cube_eq_D x
  rw [Algebra.algebraMap_eq_smul_one] at h ⊢
  have e : l3 x 0 1 (-t) * l3 x 1 (t - trd x) (t ^ 2 - trd x * t + mid x) =
      x ^ 3 - trd x • x ^ 2 + mid x • x - (t ^ 3 - trd x * t ^ 2 + mid x * t) • (1 : Z.D) := by
    simp only [l3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← pow_succ',
      ← sq]
    module
  rw [e, h]; module

/-- A functional reading off one coefficient. -/
theorem exists_coef {x : Z.D} (hx : NonRat x) (j : Fin 3) :
    ∃ d : Z.D, ∀ α β γ : ℚ, trd (d * l3 x α β γ) = ![α, β, γ] j := by
  let L : (Fin 3 → ℚ) →ₗ[ℚ] Z.D := Fintype.linearCombination ℚ ![x ^ 2, x, 1]
  have hL : ∀ w, L w = l3 x (w 0) (w 1) (w 2) := fun w ↦ by
    simp [L, Fintype.linearCombination_apply, Fin.sum_univ_three, l3]
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w hw ↦ by
    obtain ⟨h0, h1, h2⟩ := l3_eq_zero hx ((hL w).symm.trans hw)
    ext i; fin_cases i <;> assumption)
  obtain ⟨d, hd⟩ := exists_eq_trd (LinearMap.proj j ∘ₗ R)
  refine ⟨d, fun α β γ ↦ ?_⟩
  rw [← hd, show l3 x α β γ = L ![α, β, γ] from (hL ![α, β, γ]).symm]
  exact congrArg (· j) (LinearMap.congr_fun hR _)

/-- No characteristic polynomial of a noncentral element has approximate roots. -/
theorem IsG.false (h : IsG (ratT T) g) {x : Z.D} (hx : NonRat x)
    (hr : ∀ c : ℚ, c ≠ 0 → ∃ t, g.U (c * chiV x t)) : False := by
  obtain ⟨d₁, h₁⟩ := exists_coef hx 1
  obtain ⟨d₂, h₂⟩ := exists_coef hx 0
  obtain ⟨b, hb⟩ := g.out
  obtain ⟨c, hc, h'⟩ := h.coarse (W := fun q ↦ ∀ y z, algebraMap ℚ Z.D (-q) = y * z →
      (g.U (b * trd (d₁ * y)) ∧ g.U (b * trd (d₂ * y))) ∨
        (g.U (b * trd (d₁ * z)) ∧ g.U (b * trd (d₂ * z))))
    ⟨_, T.neg (T.mul_away (T.and (h.near d₁ b) (h.near d₂ b))), fun q hq ↦ by
      simpa only [map_neg] using hq⟩
  obtain ⟨t, ht⟩ := hr c hc
  rcases h' _ ht _ _ (chiV_mul x t).symm with h3 | h3
  · exact hb (by simpa [h₁] using h3.1)
  · exact hb (by simpa [h₂] using h3.2)

end

end CubicKernel.Core.MPf
