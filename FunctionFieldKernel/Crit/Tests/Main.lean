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

public import FunctionFieldKernel.Crit.Contracts
public import FunctionFieldKernel.Crit.Tests.Induced
public import FunctionFieldKernel.Crit.Tests.Regular

/-!
# Lemma 14

For a model `M` and the gap of Lemma 13, `μ_T(Γ) ≤ 1` and for every test
`μ_T(Ev~) ≤ θ + √([Γ : H] |Q|) exp (-c η² T / [Γ : H]³)`.

The proof applies the gap directly to the section `x ↦ ∑_{h • b = x} σ h v` of the
representation induced from each irreducible constituent, and glues the resulting bounds on
the average `∑ h, kpow T b (h • b) • σ h` over the orthogonal decomposition.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Tests

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open Classical

noncomputable section

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)
  {H : Subgroup Γ} [H.FiniteIndex]

/-- The elements of `H` in the support of `μ_T`. -/
def subSupp (H : Subgroup Γ) (T : ℕ) : Finset H := (muSupp M T).subtype (· ∈ H)

theorem mem_subSupp {T : ℕ} {h : H} : h ∈ subSupp M H T ↔ (h : Γ) ∈ muSupp M T :=
  Finset.mem_subtype

/-- The bound on the average at one base point, on the whole span of the translates. -/
theorem sum_at_le (t : Test H) {r : ℝ} (hr : 0 ≤ r)
    (hgap : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : URep H E), Displacing σ t.η → M.NormLE σ r)
    (T : ℕ) {b : V} (hb : b ∈ M.base) :
    ∑ h ∈ preimageFinset (finite_stab_sub M H b) (powSupp M T b),
        kpow M.kernel T b (h • b) * t.fn (t.hom h) ≤
      stabCard Γ b * (Real.sqrt (H.index * Fintype.card t.Q) * r ^ T) := by
  set σ : URep H (EuclideanSpace ℂ t.Q) := (reg t.Q).comp t.hom
  set s := preimageFinset (finite_stab_sub M H b) (powSupp M T b)
  set w : H → ℂ := fun h => kpow M.kernel T b (h • b)
  set R : ℝ := stabCard Γ b * Real.sqrt H.index * r ^ T
  have hR : 0 ≤ R := by positivity
  have key := norm_le_of_irreducible (reg t.Q) (average σ s w)
    (fun W hW v hv => by
      rw [average_apply]
      exact W.sum_mem fun h _ => W.smul_mem _ (hW (t.hom h) v hv))
    hR (stable_up_translateSpan t.fn) (fun W hle hW v hv => ?_) (vec t.fn) (vec_mem t.fn)
  · have hval : average σ s w (vec t.fn) 1 =
        ((∑ h ∈ s, kpow M.kernel T b (h • b) * t.fn (t.hom h) : ℝ) : ℂ) := by
      rw [average_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp [σ, w, vec]
    refine le_trans ?_ ((PiLp.norm_apply_le _ 1).trans (key.trans
      ((mul_le_mul_of_nonneg_left (norm_vec_le t.fn_mem) hR).trans (le_of_eq ?_))))
    · rw [hval, Complex.norm_real]; exact le_abs_self _
    · rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  · have := norm_avgAt_le M hr
      (hgap W _ (displacing_restrict t.hom t.hom_surjective t.displacing hle hW)) T hb ⟨v, hv⟩
    have e : ((avgAt M (hW.2.1.restrict.comp t.hom) T b ⟨v, hv⟩ : W) : EuclideanSpace ℂ t.Q) =
        average σ s w v := by
      rw [average_apply, avgAt, Submodule.coe_sum]
      rfl
    rw [← e]
    exact this

theorem sum_mu_fn_le (t : Test H) {r : ℝ} (hr : 0 ≤ r)
    (hgap : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : URep H E), Displacing σ t.η → M.NormLE σ r) (T : ℕ) :
    ∑ h ∈ subSupp M H T, M.mu T h * t.fn (t.hom h) ≤
      Real.sqrt (H.index * Fintype.card t.Q) * r ^ T := by
  rw [sum_mu_mul M Subtype.val (fun _ _ => rfl) (finite_stab_sub M H) T _
    fun h hh => (mem_subSupp M).mpr (mem_muSupp M hh)]
  set K := Real.sqrt (H.index * Fintype.card t.Q) * r ^ T
  calc _ ≤ ∑ b ∈ M.base, wt M b * stabCard Γ b * K := Finset.sum_le_sum fun b hb => by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_at_le M t hr hgap T hb) (wt_nonneg M b)
    _ = K := by rw [← Finset.sum_mul, sum_wt, one_mul]

theorem mass_lift_le (t : Test H) (T : ℕ) :
    M.mass T t.lift ≤ t.θ + ∑ h ∈ subSupp M H T, M.mu T h * t.fn (t.hom h) := by
  have hsub : ∀ F : Γ → ℝ, ∑ h ∈ subSupp M H T, F h = ∑ g ∈ muSupp M T with g ∈ H, F g :=
    fun F => Finset.sum_subtype_eq_sum_filter F
  have e : M.mass T t.lift = ∑ h ∈ subSupp M H T,
      t.event.indicator (fun _ => (1 : ℝ)) (t.hom h) * M.mu T h := by
    rw [mass_eq, Finset.sum_filter, ← Finset.sum_subset (Finset.filter_subset (· ∈ H) _), ← hsub]
    · refine Finset.sum_congr rfl fun h _ => ?_
      by_cases he : t.hom h ∈ t.event
      · rw [ite_eq_left (show (h : Γ) ∈ t.lift from ⟨h.2, he⟩), Set.indicator_of_mem he, one_mul]
      · rw [ite_eq_right (show (h : Γ) ∉ t.lift from fun ⟨_, h'⟩ => he h'),
          Set.indicator_of_notMem he, zero_mul]
    · intro g _ hg
      exact ite_eq_right fun ⟨h, _⟩ => hg (Finset.mem_filter.mpr ⟨‹_›, h⟩)
  have htot : ∑ h ∈ subSupp M H T, M.mu T h ≤ 1 := by
    refine le_trans ?_ (mass_univ_le_one M T)
    rw [hsub (M.mu T), mass_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by simpa using (Finset.mem_filter.mp hg).1)
      fun g _ _ => mu_nonneg M T g
  rw [e]
  calc _ ≤ ∑ h ∈ subSupp M H T, (t.θ * M.mu T h + M.mu T h * t.fn (t.hom h)) :=
        Finset.sum_le_sum fun h _ => by
          have := mul_le_mul_of_nonneg_right (t.majorize (t.hom h)) (mu_nonneg M T h)
          linarith
    _ = t.θ * ∑ h ∈ subSupp M H T, M.mu T h + ∑ h ∈ subSupp M H T, M.mu T h * t.fn (t.hom h) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith [t.θ_nonneg]

/-- **Lemma 14**, assuming Lemma 13. Both constants `C₀` and `C₂` are `1`. -/
theorem tests (h : Crit.Contract.Gap) : Crit.Contract.Tests := by
  intro Γ V _ _ M
  obtain ⟨c, hc, hgap⟩ := h Γ V M
  refine ⟨1, 1, min c 1, one_pos, one_pos, lt_min hc one_pos,
    fun T _ => mass_univ_le_one M T, fun H _ _ t T _ => ?_⟩
  have hn : (1 : ℝ) ≤ H.index := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  set a := min c 1 * t.η ^ 2 / (H.index : ℝ) ^ 3 with ha
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    calc min c 1 * t.η ^ 2 ≤ 1 * 1 ^ 2 := by
          gcongr
          · exact min_le_right _ _
          · exact t.η_pos.le
          · exact t.η_le_one
      _ ≤ _ := by rw [one_pow, one_mul]; exact one_le_pow₀ hn
  have hgap' : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : URep H E), Displacing σ t.η → M.NormLE σ (1 - a) := by
    intro E _ _ _ σ hσ Ψ hΨ
    refine (hgap H E σ t.η t.η_pos t.η_le_one hσ Ψ hΨ).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    rw [ha]; gcongr; exact min_le_left _ _
  have h1 := mass_lift_le M t T
  have h2 := sum_mu_fn_le M t (sub_nonneg.mpr ha1) hgap' T
  have h3 := mul_le_mul_of_nonneg_left (one_sub_pow_le_exp ha1 T)
    (Real.sqrt_nonneg ((H.index : ℝ) * Fintype.card t.Q))
  have e : -min c 1 * t.η ^ 2 / (H.index : ℝ) ^ 3 * T = -(a * T) := by rw [ha]; ring
  rw [e, one_mul, one_mul]
  linarith

end

end Crit.Tests
