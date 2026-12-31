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

public import Fried.Fields.SAF

/-! The Sah–Arnoux–Fathi invariant of interval exchanges and of the eigenvectors of Penner
matrices. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Fields

open Polynomial IntermediateField Finset Matrix

/-! ### Detecting nonzero elements -/

/-- The functional `a ∧ b ↦ f a * g b - g a * f b`. -/
noncomputable def detW (f g : Module.Dual ℚ ℝ) : Wedge →ₗ[ℚ] ℚ :=
  exteriorPower.pairingDual ℚ ℝ 2 (exteriorPower.ιMulti ℚ 2 ![f, g])

lemma detW_wedge (f g : Module.Dual ℚ ℝ) (a b : ℝ) : detW f g (wedge a b) = f a * g b - g a * f b := by
  rw [detW, wedge_apply, exteriorPower.pairingDual_ιMulti_ιMulti, det_fin_two]
  rfl

lemma detW_saf {V : Type*} [Fintype V] [DecidableEq V] (f g : Module.Dual ℚ ℝ)
    (J : Matrix V V ℚ) (v : V → ℝ) :
    detW f g (saf J v) = (f ∘ v) ⬝ᵥ (J *ᵥ (g ∘ v)) - (g ∘ v) ⬝ᵥ (J *ᵥ (f ∘ v)) := by
  have h : ∀ (f : Module.Dual ℚ ℝ) i, f ((toR J *ᵥ v) i) = (J *ᵥ (f ∘ v)) i := by
    intro f i
    simp only [mulVec, dotProduct, map_sum, toR, map_apply, eq_ratCast, ← Rat.smul_def, map_smul,
      smul_eq_mul, Function.comp_apply]
  simp only [saf, pair, map_sum, detW_wedge, h, sum_sub_distrib]
  rfl

/-! ### Interval exchanges -/

section IET
variable {n : ℕ}

/-- The translation applied to interval `i` by the interval exchange with lengths `l` that
moves interval `i` to position `π i`. -/
noncomputable def ietShift (π : Equiv.Perm (Fin n)) (l : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, if π j < π i then l j else 0) - ∑ j, if j < i then l j else 0

/-- The Sah–Arnoux–Fathi invariant of an interval exchange, as in Strenner §1. -/
noncomputable def ietSAF (π : Equiv.Perm (Fin n)) (l : Fin n → ℝ) : Wedge :=
  ∑ i, wedge (l i) (ietShift π l i)

/-- Veech's intersection form of the permutation `π`. -/
def ietForm (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (if π j < π i then 1 else 0) - (if j < i then 1 else 0)

lemma ietForm_skew (π : Equiv.Perm (Fin n)) : (ietForm π)ᵀ = - ietForm π := by
  ext i j
  simp only [ietForm, transpose_apply, of_apply, Matrix.neg_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rcases lt_trichotomy (π i) (π j) with h' | h' | h'
    · simp [h, h.not_gt, h', h'.not_gt]
    · exact absurd (π.injective h') h.ne
    · simp [h, h.not_gt, h', h'.not_gt]
  · simp
  · rcases lt_trichotomy (π i) (π j) with h' | h' | h'
    · simp [h, h.not_gt, h', h'.not_gt]
    · exact absurd (π.injective h') h.ne'
    · simp [h, h.not_gt, h', h'.not_gt]

/-- The invariant of an interval exchange is the cohomological invariant of its lengths. -/
theorem ietSAF_eq_saf (π : Equiv.Perm (Fin n)) (l : Fin n → ℝ) :
    ietSAF π l = saf (ietForm π) l := by
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp only [ietShift, mulVec, dotProduct, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [toR, ietForm, map_apply, of_apply, map_sub, apply_ite (algebraMap ℚ ℝ), map_one,
    map_zero, sub_mul, ite_mul, one_mul, zero_mul]

/-- The criterion for self-similar interval exchanges. -/
theorem ietSAF_eq_zero {π : Equiv.Perm (Fin n)} {l : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : Aᵀ * ietForm π * A = ietForm π) {lam c : ℝ} (hl : 1 < lam) (hi : IsIntegral ℚ lam)
    (h : traceField lam = ℚ⟮lam⟯) (hv : toR A *ᵥ l = c • l)
    (hc : c = lam ∨ c = -lam ∨ c = lam⁻¹ ∨ c = -lam⁻¹) : ietSAF π l = 0 := by
  rw [ietSAF_eq_saf]; exact saf_eq_zero_of_stretch hA hl hi h hv hc

end IET

/-- The invariant is not identically zero: the exchange of two intervals of lengths `1` and
`√2` has nonzero invariant. -/
theorem ietSAF_example : ietSAF (Equiv.swap (0 : Fin 2) 1) ![1, Real.sqrt 2] ≠ 0 := by
  have hirr : Real.sqrt 2 ∉ (ℚ ∙ (1 : ℝ)) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨g, hg, hg1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hirr inferInstance
  have hg1' : g 1 = 0 := by
    have : g 1 ∈ (ℚ ∙ (1 : ℝ)).map g := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rwa [hg1, Submodule.mem_bot] at this
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ (one_ne_zero (α := ℝ))
  intro h
  have := congrArg (detW f g) h
  rw [map_zero, ietSAF_eq_saf, detW_saf] at this
  simp [ietForm, dotProduct, mulVec, Fin.sum_univ_two, hg1'] at this
  exact mul_ne_zero hf hg (by linarith)

/-! ### Penner matrices -/

section Penner
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The sign of a curve of a bipartite pair. -/
def side : A ⊕ B → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)

/-- The adjacency matrix over `ℚ`. -/
def adjQ (Ω : Matrix A B ℕ) : Matrix (A ⊕ B) (A ⊕ B) ℚ := (bipartiteAdj Ω).map (Nat.cast : ℕ → ℚ)

/-- The algebraic intersection form `[[0, Ω], [-Ωᵀ, 0]]` of a bipartite pair of curves whose
crossings all have the same sign. -/
def interForm (Ω : Matrix A B ℕ) : Matrix (A ⊕ B) (A ⊕ B) ℚ :=
  Matrix.of fun u t => side u * adjQ Ω u t

lemma interForm_eq (Ω : Matrix A B ℕ) :
    interForm Ω = fromBlocks 0 (Ω.map (Nat.cast : ℕ → ℚ)) (-(Ω.map (Nat.cast : ℕ → ℚ))ᵀ) 0 := by
  ext (u | u) (t | t) <;> simp [interForm, side, adjQ, bipartiteAdj]

/-- The Penner matrix over `ℚ`. -/
def pennerQ (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) : Matrix (A ⊕ B) (A ⊕ B) ℚ :=
  (penner (bipartiteAdj Ω) w).map (Nat.cast : ℕ → ℚ)

lemma toR_pennerQ (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) :
    toR (pennerQ Ω w) = (penner (bipartiteAdj Ω) w).map (fun k : ℕ => (k : ℝ)) := by
  ext i j; simp [toR, pennerQ]

lemma adjQ_symm (Ω : Matrix A B ℕ) (u t : A ⊕ B) : adjQ Ω u t = adjQ Ω t u := by
  rcases u with u | u <;> rcases t with t | t <;> simp [adjQ, bipartiteAdj]

lemma interForm_skew (Ω : Matrix A B ℕ) (u t : A ⊕ B) : interForm Ω t u = - interForm Ω u t := by
  rcases u with u | u <;> rcases t with t | t <;> simp [interForm, side, adjQ, bipartiteAdj]

lemma interForm_self (Ω : Matrix A B ℕ) (u : A ⊕ B) : interForm Ω u u = 0 := by
  rcases u with u | u <;> simp [interForm, side, adjQ, bipartiteAdj]

lemma interForm_mulVec (Ω : Matrix A B ℕ) (x : A ⊕ B → ℚ) (v : A ⊕ B) :
    (interForm Ω *ᵥ x) v = side v * (adjQ Ω *ᵥ x) v := by
  simp only [interForm, mulVec, dotProduct, mul_sum, mul_assoc, of_apply]

lemma vecMul_interForm (Ω : Matrix A B ℕ) (x : A ⊕ B → ℚ) (v : A ⊕ B) :
    (x ᵥ* interForm Ω) v = - (side v * (adjQ Ω *ᵥ x) v) := by
  rw [← interForm_mulVec, ← mulVec_transpose]
  have : (interForm Ω)ᵀ = - interForm Ω := by ext u t; exact interForm_skew Ω u t
  rw [this, neg_mulVec, Pi.neg_apply]

/-- One twist, over `ℚ`. -/
def twistQ (Ω : Matrix A B ℕ) (v : A ⊕ B) : Matrix (A ⊕ B) (A ⊕ B) ℚ :=
  1 + Matrix.of fun u t => if u = v then adjQ Ω v t else 0

lemma twistQ_mulVec (Ω : Matrix A B ℕ) (v : A ⊕ B) (x : A ⊕ B → ℚ) :
    twistQ Ω v *ᵥ x = x + Pi.single v ((adjQ Ω *ᵥ x) v) := by
  rw [twistQ, add_mulVec, one_mulVec]
  congr 1
  funext u
  by_cases hu : u = v
  · subst hu; simp [mulVec, dotProduct]
  · simp [mulVec, dotProduct, hu]

lemma eq_of_form {V : Type*} [Fintype V] [DecidableEq V] {M N : Matrix V V ℚ}
    (h : ∀ x y : V → ℚ, x ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ (N *ᵥ y)) : M = N := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

lemma form_conj {V : Type*} [Fintype V] (M J : Matrix V V ℚ) (x y : V → ℚ) :
    x ⬝ᵥ ((Mᵀ * J * M) *ᵥ y) = (M *ᵥ x) ⬝ᵥ (J *ᵥ (M *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec, dotProduct_comm]

lemma twistQ_preserves (Ω : Matrix A B ℕ) (v : A ⊕ B) :
    (twistQ Ω v)ᵀ * interForm Ω * twistQ Ω v = interForm Ω := by
  refine eq_of_form fun x y => ?_
  rw [form_conj, twistQ_mulVec, twistQ_mulVec, add_dotProduct, mulVec_add, dotProduct_add,
    dotProduct_add, single_dotProduct, single_dotProduct, dotProduct_mulVec x _ (Pi.single v _),
    dotProduct_single, interForm_mulVec, interForm_mulVec, vecMul_interForm, mulVec_single]
  have hd : adjQ Ω v v = 0 := by rcases v with v | v <;> simp [adjQ, bipartiteAdj]
  simp [hd]
  ring

lemma pennerQ_cons (Ω : Matrix A B ℕ) (v : A ⊕ B) (w : List (A ⊕ B)) :
    pennerQ Ω (v :: w) = pennerQ Ω w * twistQ Ω v := by
  have : penner (bipartiteAdj Ω) (v :: w) = penner (bipartiteAdj Ω) w *
      ((1 : Matrix (A ⊕ B) (A ⊕ B) ℕ) + Matrix.of fun u t => if u = v then bipartiteAdj Ω v t else 0) := by
    simp [penner]
  rw [pennerQ, this, pennerQ]
  refine (Matrix.map_mul (f := Nat.castRingHom ℚ)).trans ?_
  congr 1
  ext u t
  simp [twistQ, adjQ, Matrix.one_apply, apply_ite (Nat.cast : ℕ → ℚ)]

/-- Penner matrices preserve the algebraic intersection form. -/
theorem pennerQ_preserves (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) :
    (pennerQ Ω w)ᵀ * interForm Ω * pennerQ Ω w = interForm Ω := by
  induction w with
  | nil =>
    have : pennerQ Ω [] = 1 := Matrix.map_one _ Nat.cast_zero Nat.cast_one
    simp [this]
  | cons v w ih =>
    rw [pennerQ_cons, transpose_mul]
    calc _ = (twistQ Ω v)ᵀ * ((pennerQ Ω w)ᵀ * interForm Ω * pennerQ Ω w) * twistQ Ω v := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [ih, twistQ_preserves]

end Penner

/-! ### Powers -/

lemma exists_isConj_pow {x : ℝ} (hx : IsIntegral ℚ x) {k : ℕ} {w : ℂ} (hw : IsConj (x ^ k) w) :
    ∃ z, IsConj x z ∧ z ^ k = w := by
  have := adjoin.finiteDimensional hx
  let a : ℚ⟮x⟯ := AdjoinSimple.gen ℚ x
  obtain ⟨φ, hφ⟩ := exists_algHom_of_splits_of_aeval (F := ℚ) (K := ℂ) (y := w) (x := a ^ k)
    (fun s => ⟨IsIntegral.of_finite ℚ s, IsAlgClosed.splits _⟩)
    (by rw [IntermediateField.minpoly_eq]; simpa [a, IsConj] using hw)
  exact ⟨φ a, isConj_map φ a, by rw [← map_pow, hφ]⟩

/-- If `x` is bi-Perron with no conjugate equal to `±1/x`, no power `x^k` is conjugate to
`x^(-k)`. -/
theorem not_isConj_inv_pow {x : ℝ} (hx : IsBiPerron x) (hmu : mu x = x)
    (h : traceField x = ℚ⟮x⟯) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsConj (x ^ k) (((x ^ k)⁻¹ : ℝ) : ℂ) := by
  intro hc
  have hi : IsIntegral ℚ x := hx.2.1.tower_top
  have h0 : 0 < x := by linarith [hx.1]
  have hne : x ≠ x⁻¹ := (ne_inv_of_one_lt (by rw [abs_of_pos h0]; exact hx.1)).1
  obtain ⟨z, hz, e⟩ := exists_isConj_pow hi hc
  have hn : ‖z‖ = x⁻¹ := by
    have := congrArg norm e
    rw [norm_pow, ← inv_pow, Complex.ofReal_pow, norm_pow, norm_ofReal_of_pos (inv_pos.2 h0)] at this
    exact (pow_left_inj₀ (norm_nonneg _) (inv_pos.2 h0).le (by omega)).1 this
  have hzx : z ≠ x := by
    rintro rfl
    rw [norm_ofReal_of_pos h0] at hn; exact hne hn
  rcases hx.2.2.2 z hz hzx with rfl | rfl | ⟨h1, _⟩
  · exact not_isConj_inv hi hne h hz
  · rw [mu, ite_eq_left hz] at hmu
    nlinarith [hx.1]
  · exact lt_irrefl _ (hn ▸ h1)

/-- For a stretch factor `x` as produced for Remark 6.2 and any Penner matrix `M` (for instance
that of `f^k`), every eigenvector of `M` with eigenvalue `x^k` or `x^(-k)` has vanishing
Sah–Arnoux–Fathi invariant for the intersection form of the curves. -/
theorem saf_penner_eq_zero {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) {x : ℝ} (hx : IsBiPerron x) (hmu : mu x = x)
    (h : traceField x = ℚ⟮x⟯) {k : ℕ} (hk : 1 ≤ k) {v : A ⊕ B → ℝ} {c : ℝ}
    (hv : toR (pennerQ Ω w) *ᵥ v = c • v) (hc : c = x ^ k ∨ c = (x ^ k)⁻¹) :
    saf (interForm Ω) v = 0 := by
  have hn := not_isConj_inv_pow hx hmu h hk
  have hi : IsIntegral ℚ (x ^ k) := (hx.2.1.pow k).tower_top
  have h1 : 1 < x ^ k := one_lt_pow₀ hx.1 (by omega)
  have h0 : 0 < x ^ k := by linarith
  have ht := traceField_eq hi h0.ne' hn
  rcases hc with rfl | rfl
  · exact saf_eq_zero (pennerQ_preserves Ω w) hv hi h0.ne' hn
  · exact saf_eq_zero_of_stretch (pennerQ_preserves Ω w) h1 hi ht hv (Or.inr (Or.inr (Or.inl rfl)))

end Fried.Fields
