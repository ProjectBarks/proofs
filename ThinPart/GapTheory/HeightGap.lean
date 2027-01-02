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

public import ThinPart.GapTheory.UnitaryLaw
public import ThinPart.GapTheory.WordEscape

@[expose] public section

set_option linter.all false

/-!
# The arithmetic Margulis lemma through almost laws

Following Chen–Hurtado–Lee (arXiv:2110.15404).  Let `tr : Γ → 𝓞 K` be the trace in a
representation of dimension `n` which is unitary at all infinite places outside a set `S` of
total degree at most `s`, and controlled by a length function at the places of `S`.  If the
defect `tr(t(v) u) - tr u` of the almost law `t = lawFor n` is nonzero at a tuple of elements of
length at most `R`, then `[K : ℚ] ≤ gapConst n s c₀ c₁ * (1 + R)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open NumberField InfinitePlace Module Real CTree
open scoped Pointwise

/-- The almost law used for dimension `n`. -/
noncomputable def lawFor (n : ℕ) : CTree :=
  Classical.choose (exists_unitary_law n (ε := 1 / 2) (by norm_num))

theorem lawFor_spec (n : ℕ) : (lawFor n).vars.Nodup ∧ (lawFor n).Pos ∧
    ∀ (a u : UG n) (v : ℕ → UG n),
      ‖(((lawFor n).eval a v * u : UG n) : Matrix (Fin n) (Fin n) ℂ).trace -
        (u : Matrix (Fin n) (Fin n) ℂ).trace‖ ≤ 1 / 2 :=
  Classical.choose_spec (exists_unitary_law n (ε := 1 / 2) (by norm_num))

theorem map_defect {G H K K' : Type*} [Group G] [Group H] [Sub K] [Sub K'] (t : CTree)
    (f : G →* H) (tr : G → K) (tr' : H → K') (e : K → K') (he : ∀ x y, e (x - y) = e x - e y)
    (htr : ∀ g, tr' (f g) = e (tr g)) (v : ℕ → G) :
    t.defect tr' (fun i => f (v i)) = e (t.defect tr v) := by
  simp only [defect, val, he, ← htr, map_mul, map_eval]

/-! ### Lengths of words -/

/-- A symmetric subadditive length function. -/
structure WLen (G : Type*) [Group G] where
  len : G → ℝ
  nonneg : ∀ g, 0 ≤ len g
  one : len 1 = 0
  inv : ∀ g, len g⁻¹ = len g
  mul : ∀ g h, len (g * h) ≤ len g + len h

theorem WLen.evalW_le {G : Type*} [Group G] (l : WLen G) {a : G} {v : ℕ → G} {R : ℝ}
    (ha : l.len a ≤ R) (hv : ∀ i, l.len (v i) ≤ R) (w : List Letter) :
    l.len (evalW a v w) ≤ w.length * R := by
  induction w with
  | nil => simp [l.one]
  | cons p w ih =>
    have hp : l.len (evalL a v p) ≤ R := by
      obtain ⟨o, b⟩ := p
      cases o <;> cases b <;> simp [evalL, l.inv, ha, hv]
    rw [evalW_cons, List.length_cons]
    push_cast
    linarith [l.mul (evalL a v p) (evalW a v w)]

/-! ### The product formula -/

variable {K : Type*} [Field K] [NumberField K]

/-- A nonzero algebraic integer that is at most `1/2` outside `S` and at most `exp M` on `S`
forces the degree to be small. -/
theorem degree_le_of_small {α : 𝓞 K} (hα : α ≠ 0) (S : Finset (InfinitePlace K)) {s M : ℝ}
    (hS : ((∑ w ∈ S, mult w : ℕ) : ℝ) ≤ s) (hM : 0 ≤ M)
    (hin : ∀ w ∈ S, w (α : K) ≤ exp M) (hout : ∀ w ∉ S, w (α : K) ≤ 1 / 2) :
    (finrank ℚ K : ℝ) ≤ s * (1 + 2 * M) := by
  classical
  have h1 : (1 : ℝ) ≤ ∏ w : InfinitePlace K, w (α : K) ^ mult w := by
    rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
    have : (1 : ℤ) ≤ |Algebra.norm ℤ α| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
    exact_mod_cast this
  set s' : ℕ := ∑ w ∈ S, mult w
  set r' : ℕ := ∑ w ∈ Sᶜ, mult w
  have hsum : s' + r' = finrank ℚ K := by rw [← sum_mult_eq (K := K)]; exact Finset.sum_add_sum_compl _ _
  have h2 : ∏ w : InfinitePlace K, w (α : K) ^ mult w ≤ exp M ^ s' * (1 / 2) ^ r' := by
    rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
    gcongr with w hw w hw
    · exact hin w hw
    · exact hout w (Finset.mem_compl.1 hw)
  have h3 : (2 : ℝ) ^ r' ≤ exp (s' * M) := by
    rw [exp_nat_mul]
    have := h1.trans h2
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul] at this
    exact this
  have h4 : (r' : ℝ) * log 2 ≤ s' * M := by
    rw [← log_pow]; exact (log_le_iff_le_exp (by positivity)).2 h3
  have h5 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have h6 : (r' : ℝ) ≤ 2 * (s' * M) := by nlinarith [(Nat.cast_nonneg r' : (0 : ℝ) ≤ r')]
  have h7 : (s' : ℝ) * M ≤ s * M := by gcongr
  rw [← hsum]; push_cast
  linarith

/-! ### The gap -/

/-- Traces of a group in a number field, unitary outside the places in `S`. -/
structure ArithTrace (K Γ : Type*) [Field K] [NumberField K] [Group Γ] (n : ℕ) where
  tr : Γ → 𝓞 K
  S : Finset (InfinitePlace K)
  unitary : ∀ w ∉ S, ∃ φ : Γ →* UG n,
    ∀ g, ((φ g : UG n) : Matrix (Fin n) (Fin n) ℂ).trace = w.embedding (tr g : K)

/-- The constant of the gap. -/
noncomputable def gapConst (n : ℕ) (s c₀ c₁ : ℝ) : ℝ :=
  s * (1 + 2 * (1 + |c₀| + |c₁| * ((lawFor n).len + 1)))

theorem gapConst_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (c₀ c₁ : ℝ) : 0 ≤ gapConst n s c₀ c₁ := by
  unfold gapConst; positivity

/-- **Arithmetic Margulis lemma.** -/
theorem ArithTrace.degree_le {Γ : Type*} [Group Γ] {n : ℕ} (D : ArithTrace K Γ n) (l : WLen Γ)
    {s c₀ c₁ R : ℝ} (hS : ((∑ w ∈ D.S, mult w : ℕ) : ℝ) ≤ s) (hR : 0 ≤ R)
    (hbd : ∀ w ∈ D.S, ∀ g, w (D.tr g : K) ≤ exp (c₀ + c₁ * l.len g))
    {v : ℕ → Γ} (hv : ∀ i, l.len (v i) ≤ R) (hne : (lawFor n).defect D.tr v ≠ 0) :
    (finrank ℚ K : ℝ) ≤ gapConst n s c₀ c₁ * (1 + R) := by
  set t := lawFor n
  set W : ℝ := (t.len : ℝ) + 1
  have hW : 0 ≤ W := by positivity
  have hl1 : l.len (t.val v * v 1) ≤ W * R := by
    have := l.evalW_le (hv 0) (fun c => hv (c + 2)) t.word
    rw [evalW_word, length_word] at this
    have := l.mul (t.val v) (v 1)
    have := hv 1
    unfold val at *; simp only [W]; linarith
  have hl2 : l.len (v 1) ≤ W * R := by
    have : (0 : ℝ) ≤ t.len * R := by positivity
    have := hv 1; simp only [W]; linarith
  set M : ℝ := 1 + |c₀| + |c₁| * (W * R)
  have hb : ∀ w ∈ D.S, ∀ g, l.len g ≤ W * R → w (D.tr g : K) ≤ exp (M - 1) := by
    intro w hw g hg
    refine (hbd w hw g).trans (exp_le_exp.2 ?_)
    have : c₁ * l.len g ≤ |c₁| * (W * R) :=
      (mul_le_mul_of_nonneg_right (le_abs_self c₁) (l.nonneg g)).trans
        (mul_le_mul_of_nonneg_left hg (abs_nonneg _))
    simp only [M]; linarith [le_abs_self c₀]
  have key := degree_le_of_small hne D.S hS (M := M) (by positivity) ?_ ?_
  · refine key.trans ?_
    have hs : 0 ≤ s := le_trans (Nat.cast_nonneg _) hS
    unfold gapConst
    rw [mul_assoc]
    gcongr
    have h0 := abs_nonneg c₀
    have h1 : 0 ≤ |c₁| * W := by positivity
    change 1 + 2 * (1 + |c₀| + |c₁| * (W * R)) ≤ (1 + 2 * (1 + |c₀| + |c₁| * W)) * (1 + R)
    nlinarith [mul_nonneg h0 hR]
  · intro w hw
    rw [← norm_embedding_eq]
    have e : ((t.defect D.tr v : 𝓞 K) : K) = (D.tr (t.val v * v 1) : K) - D.tr (v 1) := by
      simp [defect]
    rw [e, map_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_embedding_eq, norm_embedding_eq]
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    calc _ ≤ exp (M - 1) + exp (M - 1) := add_le_add (hb w hw _ hl1) (hb w hw _ hl2)
      _ = 2 * exp (M - 1) := by ring
      _ ≤ exp 1 * exp (M - 1) := by gcongr
      _ = exp M := by rw [← exp_add]; ring_nf
  · intro w hw
    obtain ⟨φ, hφ⟩ := D.unitary w hw
    rw [← norm_embedding_eq]
    have := map_defect t φ D.tr (fun g => ((g : UG n) : Matrix (Fin n) (Fin n) ℂ).trace)
      (fun x => w.embedding (x : K)) (fun x y => by simp) hφ v
    rw [← this]
    exact (lawFor_spec n).2.2 _ _ _

end GapTheory
