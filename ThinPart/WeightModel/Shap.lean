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

public import ThinPart.WeightModel.RepDef

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith

noncomputable section

/-! # The combinatorial contravariant form

The pairing of words in the cyclic module of highest weight `lam` depends only on the Cartan
matrix `C` and `lam`. A canonical invertible maximal minor fixes the dimension, the depth and
a denominator of that module as functions of `C` and `lam` alone. -/

variable {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (lam : Fin r → ℤ)

/-- The weight of `f_w v`. -/
def wwt : Wd r → Fin r → ℤ
  | [] => lam
  | j :: w => wwt w - C j

/-- The expansion of `e_i f_w v`. -/
def raise (i : Fin r) : Wd r → List (ℤ × Wd r)
  | [] => []
  | j :: w => (if i = j then [(wwt C lam w i, w)] else []) ++
      (raise i w).map fun p => (p.1, j :: p.2)

/-- The coefficient of `v` in `e_u f_w v`. -/
def shap : Wd r → Wd r → ℤ
  | [], w => if w = [] then 1 else 0
  | i :: u, w => ((raise C lam i w).map fun p => p.1 * shap u p.2).sum

/-- The step of the grading by height. -/
def gst : ℤ := C.det * C.det

/-- A coweight in coroot coordinates taking the value `gst C` on every simple root. -/
def gμ : Fin r → ℤ := C.det • (C.adjugate *ᵥ fun _ => 1)

theorem C_gμ : C *ᵥ gμ C = gst C • fun _ => 1 := by
  rw [gμ, gst, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul]

theorem row_gμ (j : Fin r) : C j ⬝ᵥ gμ C = gst C := by
  have := congrFun (C_gμ C) j
  simpa [mulVec] using this

theorem wwt_gμ (w : Wd r) : wwt C lam w ⬝ᵥ gμ C = lam ⬝ᵥ gμ C - gst C * w.length := by
  induction w with
  | nil => simp [wwt]
  | cons j w ih => rw [wwt, sub_dotProduct, ih, row_gμ, List.length_cons]; push_cast; ring

theorem raise_spec {i : Fin r} {w : Wd r} {p : ℤ × Wd r} (hp : p ∈ raise C lam i w) :
    wwt C lam p.2 = wwt C lam w + C i ∧ p.2.length + 1 = w.length ∧
      (i :: p.2).Perm w := by
  induction w generalizing p with
  | nil => simp [raise] at hp
  | cons j w ih =>
    simp only [raise, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · split_ifs at hp with h
      · subst h; simp only [List.mem_singleton] at hp; subst hp
        exact ⟨by simp [wwt], rfl, List.Perm.refl _⟩
      · simp at hp
    · obtain ⟨h1, h2, h3⟩ := ih hq
      refine ⟨by simp only [wwt, h1]; abel, by simp [h2], ?_⟩
      exact (List.Perm.swap _ _ _).trans (h3.cons _)

/-- The pairing respects weights and multisets. -/
theorem shap_spec {u w : Wd r} (h : shap C lam u w ≠ 0) : u.Perm w := by
  induction u generalizing w with
  | nil =>
    simp only [shap] at h; split_ifs at h with e
    · subst e; rfl
    · exact absurd rfl h
  | cons i u ih =>
    simp only [shap] at h
    obtain ⟨p, hp, hne⟩ : ∃ p ∈ raise C lam i w, p.1 * shap C lam u p.2 ≠ 0 := by
      by_contra! hc
      exact h (List.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact hc p hp)
    exact ((ih (right_ne_zero_of_mul hne)).cons i).trans (raise_spec C lam hp).2.2

theorem wwt_eq (w : Wd r) : wwt C lam w = lam - (w.map fun j => C j).sum := by
  induction w with
  | nil => simp [wwt]
  | cons j w ih => rw [wwt, ih, List.map_cons, List.sum_cons]; abel

theorem wwt_perm {u w : Wd r} (h : u.Perm w) : wwt C lam u = wwt C lam w := by
  rw [wwt_eq, wwt_eq, (h.map _).sum_eq]

/-! ### The canonical minor -/

/-- A minor of the pairing. -/
def grm {n : ℕ} (u w : Fin n → Wd r) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b => shap C lam (u a) (w b)

/-- An invertible minor with nonzero diagonal. -/
def Good {n : ℕ} (p : (Fin n → Wd r) × (Fin n → Wd r)) : Prop :=
  (grm C lam p.1 p.2).det ≠ 0 ∧ ∀ a, shap C lam (p.1 a) (p.2 a) ≠ 0

/-- The rank of the pairing. -/
def rk : ℕ := sSup {n | ∃ p : (Fin n → Wd r) × (Fin n → Wd r), Good C lam p}

/-- The canonical minor. -/
def sel : (Fin (rk C lam) → Wd r) × (Fin (rk C lam) → Wd r) := Classical.epsilon (Good C lam)

/-- The Gram matrix of the canonical minor. -/
def G0 : Matrix (Fin (rk C lam)) (Fin (rk C lam)) ℤ := grm C lam (sel C lam).1 (sel C lam).2

/-- The depth of the canonical minor. -/
def dep : ℕ := univ.sup fun a => ((sel C lam).2 a).length

theorem le_dep (a : Fin (rk C lam)) : ((sel C lam).2 a).length ≤ dep C lam :=
  le_sup (f := fun a => ((sel C lam).2 a).length) (mem_univ a)

variable {C lam}

theorem exists_good {n : ℕ} {u w : Fin n → Wd r} (h : (grm C lam u w).det ≠ 0) :
    ∃ u', Good C lam (u', w) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∏ i, grm C lam u w (σ i) i ≠ 0 := by
    by_contra! hc
    exact h (by rw [det_apply']; exact sum_eq_zero fun σ _ => by rw [hc, mul_zero])
  refine ⟨u ∘ σ, ?_, fun a => prod_ne_zero_iff.1 hσ a (mem_univ a)⟩
  change ((grm C lam u w).submatrix σ id).det ≠ 0
  rw [det_permute]
  exact mul_ne_zero (by simp) h

theorem good_zero : Good C lam (n := 0) (Fin.elim0, Fin.elim0) := ⟨by simp, fun a => a.elim0⟩

theorem good_sel {N : ℕ} (hN : ∀ n (p : (Fin n → Wd r) × (Fin n → Wd r)), Good C lam p → n ≤ N) :
    Good C lam (sel C lam) :=
  Classical.epsilon_spec (p := fun p => Good C lam p)
    (Nat.sSup_mem (s := {n | ∃ p : (Fin n → Wd r) × (Fin n → Wd r), Good C lam p})
      ⟨0, _, good_zero⟩ ⟨N, fun n ⟨p, hp⟩ => hN n p hp⟩)

theorem le_rk {N : ℕ} (hN : ∀ n (p : (Fin n → Wd r) × (Fin n → Wd r)), Good C lam p → n ≤ N)
    {n : ℕ} {p : (Fin n → Wd r) × (Fin n → Wd r)} (hp : Good C lam p) : n ≤ rk C lam :=
  le_csSup ⟨N, fun n ⟨p, hp⟩ => hN n p hp⟩ ⟨p, hp⟩

theorem sel_perm (h : Good C lam (sel C lam)) (a : Fin (rk C lam)) :
    ((sel C lam).1 a).Perm ((sel C lam).2 a) := shap_spec C lam (h.2 a)

/-! ### Uniform bounds -/

/-- Any function of Cartan matrices of bounded size and entries is bounded. -/
theorem exists_bound (D : ℕ) (f : ∀ r, Matrix (Fin r) (Fin r) ℤ → ℕ) :
    ∃ N, ∀ r ≤ D, ∀ C : Matrix (Fin r) (Fin r) ℤ, (∀ i j, |C i j| ≤ 4) → f r C ≤ N := by
  have hfin : ∀ r, {C : Matrix (Fin r) (Fin r) ℤ | ∀ i j, |C i j| ≤ 4}.Finite := fun r =>
    (Set.Finite.pi' (t := fun _ : Fin r => {x : Fin r → ℤ | ∀ j, x j ∈ Set.Icc (-4 : ℤ) 4})
      fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _).subset
      fun C hC i j => abs_le.1 (hC i j)
  choose N hN using fun r => ((hfin r).image (f r)).bddAbove
  exact ⟨(range (D + 1)).sup N, fun r hr C hC =>
    (hN r ⟨C, hC, rfl⟩).trans (le_sup (f := N) (mem_range.2 (Nat.lt_succ_of_le hr)))⟩

end

end WeightModel.HW
