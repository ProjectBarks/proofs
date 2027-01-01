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

public import FunctionFieldKernel.Crit.Criterion.PointTest

/-!
# Point tests on elementary abelian groups of prime exponent

For a surjection onto a finite abelian group `Q` of exponent dividing `l ≥ 1`, the event
`{1}` gives a test with `θ = 1 / |Q|`, `fn = 1_{1} - θ` and `η = 1 / l`. On every
irreducible constituent each translation acts by an `l`-th root of unity `ζ`, and
`|ζ - 1| ≥ 1 / l` when `ζ ≠ 1`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CharTests

open Crit Crit.Criterion Finset

variable {Q : Type} [CommGroup Q] [Fintype Q]

omit [Fintype Q] in
theorem rtrans_rtrans (s t : Q) (f : Q → ℂ) : rtrans s (rtrans t f) = rtrans (s * t) f := by
  funext x; simp [rtrans, mul_assoc]

omit [Fintype Q] in
theorem rtrans_one (f : Q → ℂ) : rtrans 1 f = f := by
  funext x; simp [rtrans]

/-- Right translation as a linear map. -/
def rtransL (s : Q) : (Q → ℂ) →ₗ[ℂ] (Q → ℂ) := LinearMap.funLeft ℂ ℂ (· * s)

omit [Fintype Q] in
/-- On an irreducible constituent every translation acts by a scalar. -/
theorem exists_smul_of_constituent [Finite Q] {fn : Q → ℝ} {U : Submodule ℂ (Q → ℂ)}
    (hU : IsConstituent fn U) (g : Q) : ∃ ζ : ℂ, ∀ f ∈ U, rtrans g f = ζ • f := by
  obtain ⟨-, hinv, hne, hirr⟩ := hU
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hne
  let T : Module.End ℂ U := (rtransL g).restrict (hinv g)
  obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hζ.exists_hasEigenvector
  let W : Submodule ℂ (Q → ℂ) := U ⊓ LinearMap.ker (rtransL g - ζ • LinearMap.id)
  have hW : ∀ f, f ∈ W ↔ f ∈ U ∧ rtrans g f = ζ • f := fun f => by
    simp only [W, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]; rfl
  have hvW : (v : Q → ℂ) ∈ W := (hW _).2 ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩
  have hWinv : Invariant W := by
    intro s f hf
    obtain ⟨hfU, hf⟩ := (hW f).1 hf
    refine (hW _).2 ⟨hinv s f hfU, ?_⟩
    rw [rtrans_rtrans, mul_comm, ← rtrans_rtrans, hf]; rfl
  rcases hirr W inf_le_left hWinv with h | h
  · rw [h] at hvW
    exact absurd (Subtype.ext ((Submodule.mem_bot ℂ).1 hvW)) hv.2
  · exact ⟨ζ, fun f hf => ((hW f).1 (h ▸ hf)).2⟩

/-- A nontrivial `l`-th root of unity is at distance at least `1 / l` from `1`. -/
theorem inv_le_norm_sub_one {l : ℕ} (hl : 0 < l) {ζ : ℂ} (hζ : ζ ^ l = 1) (h1 : ζ ≠ 1) :
    1 / (l : ℝ) ≤ ‖ζ - 1‖ := by
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hl.ne'
  have hsum : ∑ j ∈ range l, ζ ^ j = 0 := by
    rw [geom_sum_eq h1, hζ, sub_self, zero_div]
  have hpow : ∀ j : ℕ, ‖1 - ζ ^ j‖ ≤ j * ‖ζ - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : 1 - ζ ^ (j + 1) = (1 - ζ ^ j) + ζ ^ j * (1 - ζ) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hn, one_pow, one_mul, norm_sub_rev 1 ζ]
      push_cast; linarith
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have key : (l : ℝ) ≤ l * (l * ‖ζ - 1‖) := by
    calc (l : ℝ) = ‖∑ j ∈ range l, (1 - ζ ^ j)‖ := by
          rw [sum_sub_distrib, hsum]; simp
      _ ≤ ∑ j ∈ range l, ‖1 - ζ ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range l, (l : ℝ) * ‖ζ - 1‖ := sum_le_sum fun j hj =>
          (hpow j).trans (by gcongr; exact_mod_cast (mem_range.1 hj).le)
      _ = _ := by simp
  rw [div_le_iff₀ hl', mul_comm]
  exact le_of_mul_le_mul_left (by linarith) hl'

omit [CommGroup Q] in
theorem l2norm_smul_sub (ζ : ℂ) (f : Q → ℂ) : l2norm (ζ • f - f) = ‖ζ - 1‖ * l2norm f := by
  have e : ζ • f - f = (ζ - 1) • f := by rw [sub_smul, one_smul]
  rw [e, l2norm_eq, l2norm_eq, WithLp.toLp_smul, norm_smul]

/-- Constituents of a mean-zero function on a group of exponent dividing `l` are
`1/l`-displacing. -/
theorem displacing_of_pow_eq_one {l : ℕ} (hl : 0 < l) (hexp : ∀ g : Q, g ^ l = 1)
    {fn : Q → ℝ} (hfn : ∑ x, fn x = 0) : ConstituentsDisplacing fn (1 / l) := by
  intro U hU S hS f hf hf0
  choose ζ hζ using exists_smul_of_constituent hU
  have hpow : ∀ (g : Q) (j : ℕ), rtrans (g ^ j) f = ζ g ^ j • f := by
    intro g j
    induction j with
    | zero => simp [rtrans_one]
    | succ j ih =>
      rw [pow_succ, ← rtrans_rtrans, hζ g f hf, pow_succ', mul_smul, ← ih]; rfl
  have hroot : ∀ g, ζ g ^ l = 1 := fun g => by
    have := hpow g l
    rw [hexp, rtrans_one] at this
    exact smul_left_injective ℂ hf0 (show ζ g ^ l • f = (1 : ℂ) • f by rw [one_smul, ← this])
  by_cases hall : ∀ s ∈ S, ζ s = 1
  · exfalso
    let K : Subgroup Q :=
      { carrier := {g | rtrans g f = f}
        one_mem' := rtrans_one f
        mul_mem' := fun {a b} ha hb => by
          change rtrans (a * b) f = f
          rw [← rtrans_rtrans, show rtrans b f = f from hb]; exact ha
        inv_mem' := fun {a} ha => by
          change rtrans a⁻¹ f = f
          conv_lhs => rw [← show rtrans a f = f from ha]
          rw [rtrans_rtrans, inv_mul_cancel, rtrans_one] }
    have hK : (⊤ : Subgroup Q) ≤ K := hS ▸ (Subgroup.closure_le K).2 fun s hs => by
      change rtrans s f = f
      rw [hζ s f hf, hall s hs, one_smul]
    obtain ⟨g, hg⟩ := exists_disp_ge f (sum_eq_zero_of_mem_span hfn (hU.1 hf))
    have : rtrans g f = f := hK (Subgroup.mem_top g)
    have h0 : disp f g = 0 := by simp [disp, this, l2norm]
    linarith [l2norm_pos hf0]
  · push Not at hall
    obtain ⟨s, hs, h1⟩ := hall
    refine ⟨s, hs, ?_⟩
    rw [hζ s f hf, l2norm_smul_sub]
    exact mul_le_mul_of_nonneg_right (inv_le_norm_sub_one hl (hroot s) h1) (l2norm_nonneg _)

/-- The point test attached to a surjection onto a group of exponent dividing `l`. -/
noncomputable def pointTest [DecidableEq Q] {Γ : Type} [Group Γ] {H : Subgroup Γ}
    (hom : H →* Q) (hhom : Function.Surjective hom) {l : ℕ} (hl : 0 < l)
    (hexp : ∀ g : Q, g ^ l = 1) : Test H where
  Q := Q
  hom := hom
  hom_surjective := hhom
  event := {1}
  θ := 1 / Fintype.card Q
  θ_nonneg := by positivity
  fn := pointFn
  fn_mem x := by
    have h1 := inv_card_le_one (Q := Q)
    have h0 : 0 ≤ 1 / (Fintype.card Q : ℝ) := by positivity
    unfold pointFn
    split_ifs <;> constructor <;> linarith
  majorize x := by
    by_cases hx : x = 1 <;> simp [pointFn, hx]
  η := 1 / l
  η_pos := by positivity
  η_le_one := (div_le_one (by positivity)).2 (by exact_mod_cast hl)
  displacing := displacing_of_pow_eq_one hl hexp sum_pointFn

end CharTests
