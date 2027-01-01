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

public import QuaternionKernel.Crit.Contracts
public import QuaternionKernel.Crit.Gap.Graph
public import QuaternionKernel.Crit.Gap.Energy

/-!
# Lemma 13: the spectral gap on induced representations

The proof follows the written one, with two shortcuts. Distances between points joined by a
fixed path are compared with the one-step Dirichlet energy directly, which replaces the lower
bound on a power of the kernel. The drop `‖Ψ‖² - ‖W Ψ‖²` is compared with that energy through
the variance of each row and the holding probability, which replaces the spectral theorem.
-/

@[expose] public section

namespace Crit.Gap

open Relation

/-- The edges of the walk. -/
def Adj {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V) (x y : V) : Prop :=
  0 < M.kernel x y

theorem eqvGen_of_reflTransGen {V : Type} {A : V → V → Prop} {x y : V}
    (h : ReflTransGen A x y) : EqvGen A x y := by
  induction h with
  | refl => exact EqvGen.refl _
  | tail _ h ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ h)

/-- Displacement of an arbitrary nonzero vector. -/
theorem displacing_of_ne_zero {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {σ : URep G E} {η : ℝ} (hσ : Displacing σ η) {T : Set G}
    (hT : Subgroup.closure T = ⊤) (v : E) : ‖v‖ = 0 ∨ ∃ s ∈ T, η * ‖v‖ ≤ ‖σ s v - v‖ := by
  by_cases hv : ‖v‖ = 0
  · exact Or.inl hv
  have hn : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' hv
  obtain ⟨s, hs, hle⟩ := hσ T hT (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hv])
  refine Or.inr ⟨s, hs, ?_⟩
  rw [map_smul, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hn.le), inv_mul_eq_div, le_div_iff₀ hn] at hle
  exact hle

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)

theorem adj_smul (g : Γ) (x y : V) (h : Adj M x y) : Adj M (g • x) (g • y) := by
  unfold Adj at *; rwa [M.kernel_smul]

/-- `C` is a comparison constant for the model: an equivariant function for an `η`-displacing
representation of a subgroup of index `n` that jumps by at most `δ` across edges satisfies
`η ‖Ψ x‖ ≤ C n δ` everywhere. -/
def CompConst (C : ℝ) : Prop := ∀ {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H : Subgroup Γ) [H.FiniteIndex] (σ : URep H E) (η δ : ℝ)
    (Ψ : V → E), 0 ≤ η → η ≤ 1 → 0 ≤ δ → Displacing σ η → Equivariant σ Ψ →
    (∀ a b, Adj M a b → ‖Ψ a - Ψ b‖ ≤ δ) → ∀ x, η * ‖Ψ x‖ ≤ C * H.index * δ

/-- Explicit comparison constant: if `S` generates `Γ` and every `s • b` with `s ∈ S` and
`b ∈ base` is within `L` steps of `b`, then `5 L` works. -/
theorem compConst_of_walks {S : Set Γ} (hS : Subgroup.closure S = ⊤) {L : ℝ} (hL : 0 ≤ L)
    (hLS : ∀ b ∈ M.base, ∀ s ∈ S, ∃ k : ℕ, Walk (Adj M) k b (s • b) ∧ (k : ℝ) ≤ L) :
    CompConst M (4 * L + L) := by
  intro E _ _ H _ σ η δ Ψ hη0 hη1 hδ hσ hΨ hjump x
  obtain ⟨b, hb, g, rfl⟩ := M.exists_mem_base x
  exact component_bound_explicit (o := b) (F := {b}) (adj_smul M) hL hS (hLS b hb)
    (fun a ha => ⟨0, by rw [Set.mem_singleton_iff.1 ha]; exact Walk.refl b, by simpa using hL⟩)
    H Ψ hδ hη0 hη1 (fun h hh x => by rw [hΨ ⟨h, hh⟩, LinearIsometryEquiv.norm_map])
    (fun h hh x y => dist_smul hΨ hh x y) hjump
    (fun T hT => (displacing_of_ne_zero hσ hT (Ψ b)).imp_right fun ⟨s, hs, hle⟩ =>
      ⟨s, hs, by rwa [hΨ]⟩) ⟨b, rfl, g, rfl⟩

/-- Every model has a comparison constant. -/
theorem global_bound : ∃ C : ℝ, 0 ≤ C ∧ CompConst M C := by
  have hloc : ∀ x, {y | Adj M x y ∨ Adj M y x}.Finite := fun x =>
    (M.supp x).finite_toSet.subset fun y hy => M.mem_supp x y (by
      rcases hy with h | h
      · exact h.ne'
      · rw [M.kernel_symm]; exact h.ne')
  have hfin : ∃ F : Set V, F.Finite ∧ ∀ x, ∃ a ∈ F, ∃ g : Γ, g • a = x :=
    ⟨M.base, M.base.finite_toSet, M.exists_mem_base⟩
  have hconn : ∀ (o : V) (g : Γ), EqvGen (Adj M) o (g • o) := fun o g =>
    eqvGen_of_reflTransGen (M.reachable o g)
  choose C hC0 hC using fun o => component_bound.{_, _, 0} (adj_smul M) hloc (finite_trans M)
    hfin o (hconn o)
  refine ⟨∑ b ∈ M.base, C b, Finset.sum_nonneg fun b _ => hC0 b, ?_⟩
  intro E _ _ H _ σ η δ Ψ hη0 hη1 hδ hσ hΨ hjump x
  obtain ⟨b, hb, g, rfl⟩ := M.exists_mem_base x
  refine (hC b H Ψ δ η hδ hη0 hη1 (fun h hh x => by rw [hΨ ⟨h, hh⟩, LinearIsometryEquiv.norm_map])
    (fun h hh x y => dist_smul hΨ hh x y) hjump (fun T hT => ?_) _ (hconn b g)).trans ?_
  · exact (displacing_of_ne_zero hσ hT (Ψ b)).imp_right fun ⟨s, hs, hle⟩ =>
      ⟨s, hs, by rwa [hΨ]⟩
  · have : C b ≤ ∑ b ∈ M.base, C b := Finset.single_le_sum (fun b _ => hC0 b) hb
    gcongr

/-- The constant in the Poincaré inequality. -/
noncomputable def poincareConst (κ C : ℝ) : ℝ :=
  M.base.card * (C ^ 2 * ((∑ b ∈ M.base, (stabCard Γ b : ℝ)) / κ))

/-- The explicit constant `c` of Lemma 13, in terms of a lower bound `κ ∈ (0, 1]` on the
nonzero entries of the kernel and a comparison constant `C`. -/
noncomputable def gapConst (κ C : ℝ) : ℝ := 1 / (2 * (poincareConst M κ C * (4 / κ) + 1))

variable {M}

theorem poincareConst_nonneg {κ : ℝ} (hκ : 0 < κ) (C : ℝ) : 0 ≤ poincareConst M κ C := by
  unfold poincareConst; positivity

theorem gapConst_pos {κ : ℝ} (hκ : 0 < κ) (C : ℝ) : 0 < gapConst M κ C := by
  have := poincareConst_nonneg (M := M) hκ C
  unfold gapConst; positivity

/-- The Poincaré inequality: `η² ‖Ψ‖² ≤ K n³ 𝓔(Ψ)`. -/
theorem poincare {κ C : ℝ} (hκ : 0 < κ) (hmin : ∀ x y, 0 < M.kernel x y → κ ≤ M.kernel x y)
    (hC : CompConst M C) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (H : Subgroup Γ) [H.FiniteIndex] (σ : URep H E) {η : ℝ}
    {Ψ : V → E} (hη0 : 0 < η) (hη1 : η ≤ 1) (hσ : Displacing σ η) (hΨ : Equivariant σ Ψ) :
    η ^ 2 * M.indNormSq H Ψ ≤
      poincareConst M κ C * (H.index : ℝ) ^ 3 * integ M H (energy M Ψ) := by
  unfold poincareConst
  set A : ℝ := (∑ b ∈ M.base, (stabCard Γ b : ℝ)) / κ with hA
  have hA0 : 0 ≤ A := by positivity
  set D := integ M H (energy M Ψ) with hD
  have hD0 : 0 ≤ D := integ_nonneg (energy_nonneg M Ψ)
  have hjump : ∀ a b, Adj M a b → ‖Ψ a - Ψ b‖ ≤ Real.sqrt (A * D) := by
    intro a b hab
    refine (Real.le_sqrt (norm_nonneg _) (by positivity)).2 ?_
    have h1 : κ * ‖Ψ a - Ψ b‖ ^ 2 ≤ energy M Ψ a :=
      (mul_le_mul_of_nonneg_right (hmin a b hab) (sq_nonneg _)).trans
        (le_row M (f := fun y => ‖Ψ a - Ψ y‖ ^ 2) fun _ => sq_nonneg _)
    have h2 := le_integ (M := M) (inv_energy (M := M) hΨ) (energy_nonneg M Ψ) a
    rw [hA, div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm]
    exact h1.trans h2
  have hpt := hC H σ η _ Ψ hη0.le hη1 (Real.sqrt_nonneg _) hσ hΨ hjump
  have hsq : ∀ x, η ^ 2 * ‖Ψ x‖ ^ 2 ≤ C ^ 2 * A * (H.index : ℝ) ^ 2 * D := by
    intro x
    have := pow_le_pow_left₀ (by positivity) (hpt x) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at this
    linarith
  rw [indNormSq_eq, ← integ_mul_left]
  refine (integ_le (by positivity) hsq).trans_eq ?_
  ring

/-- From a gap in the squared norm to a gap in the norm. -/
theorem sqrt_gap {N N' K η n : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hn : 1 ≤ n) (hdrop : N' ≤ N) (h : η ^ 2 * N ≤ K * n ^ 3 * (N - N')) :
    Real.sqrt N' ≤ (1 - 1 / (2 * (K + 1)) * η ^ 2 / n ^ 3) * Real.sqrt N := by
  set a := η ^ 2 / ((K + 1) * n ^ 3) with ha
  have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ hn
  have hden : 0 < (K + 1) * n ^ 3 := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hden]
    nlinarith
  have hgap : N' ≤ (1 - a) * N := by
    have : a * N ≤ N - N' := by
      rw [ha, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [mul_nonneg (sub_nonneg.2 hdrop) (zero_le_one.trans hn3)]
    linarith
  have e : 1 / (2 * (K + 1)) * η ^ 2 / n ^ 3 = a / 2 := by rw [ha]; field_simp
  rw [e, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hN]
  nlinarith [mul_nonneg (sq_nonneg a) hN]

/-- **Lemma 13 with an explicit constant.** -/
theorem gap_explicit {κ C : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hmin : ∀ x y, 0 < M.kernel x y → κ ≤ M.kernel x y) (hC : CompConst M C)
    (H : Subgroup Γ) [H.FiniteIndex] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {σ : URep H E} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hσ : Displacing σ η) :
    M.NormLE σ (1 - gapConst M κ C * η ^ 2 / (H.index : ℝ) ^ 3) := by
  intro Ψ hΨ
  have hn : (1 : ℝ) ≤ H.index := by exact_mod_cast Subgroup.index_pos (H := H)
  have hE := integ_energy_le (M := M) hκ hκ1 (fun x => hmin x x (M.kernel_self_pos x)) hΨ
  have hP' := poincare hκ hmin hC H σ hη0 hη1 hσ hΨ
  have hK := poincareConst_nonneg (M := M) hκ C
  have hD0 : 0 ≤ integ M H (energy M Ψ) := integ_nonneg (energy_nonneg M Ψ)
  have hN : 0 ≤ M.indNormSq H Ψ := by
    rw [indNormSq_eq]; exact integ_nonneg fun _ => sq_nonneg _
  unfold gapConst
  generalize poincareConst M κ C = K at *
  generalize M.indNormSq H Ψ = N at *
  generalize M.indNormSq H (M.act Ψ) = N' at *
  generalize integ M H (energy M Ψ) = D at *
  have h4 : 0 < 4 / κ := by positivity
  refine sqrt_gap hN (mul_nonneg hK h4.le) hη0 hη1 hn ?_ ?_
  · have := (mul_nonneg_iff_of_pos_left h4).1 (hD0.trans hE)
    linarith
  · refine hP'.trans ?_
    calc K * (H.index : ℝ) ^ 3 * D ≤ K * (H.index : ℝ) ^ 3 * (4 / κ * (N - N')) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hK (by positivity))
      _ = _ := by ring

/-- **Lemma 13.** -/
theorem gap : Crit.Contract.Gap := by
  intro Γ V _ _ M
  obtain ⟨κ, hκ, hκ1, hmin⟩ := exists_kernel_min M
  obtain ⟨C, -, hC⟩ := global_bound M
  exact ⟨gapConst M κ C, gapConst_pos hκ C, fun H _ _ _ _ _ _ _ hη0 hη1 hσ =>
    gap_explicit hκ hκ1 hmin hC H hη0 hη1 hσ⟩

end Crit.Gap
