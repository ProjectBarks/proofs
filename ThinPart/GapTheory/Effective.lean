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

public import ThinPart.GapTheory.EnvLabels
public import ThinPart.GapTheory.Schur

@[expose] public section

set_option linter.all false

/-!
# The effective reduction (Theorem 2.8 and Corollary 2.9)

Combines the enveloping algebras, the abstract reduction and the growth from an `L²` gap into
the form used by the assembly.  The constants depend only on the height `J`, the word length
`n`, the step `r` of the averaging operator and its gap `δ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open MeasureTheory Set Pointwise Module Real
open scoped ENNReal

/-- The constant `C` of Theorem 2.8. -/
noncomputable def redConst (J n : ℕ) (δ : ℝ) : ℝ := max ((n : ℝ) * (1 + 4 * J)) (J * exp δ) + 1

/-- The exponent `δ'` of Theorem 2.8. -/
noncomputable def redExp (r δ : ℝ) : ℝ := δ / (r + 1)

theorem one_le_redConst (J n : ℕ) (δ : ℝ) : 1 ≤ redConst J n δ := by
  have : (0 : ℝ) ≤ max ((n : ℝ) * (1 + 4 * J)) (J * exp δ) := le_max_of_le_left (by positivity)
  unfold redConst; linarith

theorem redConst_pos (J n : ℕ) (δ : ℝ) : 0 < redConst J n δ := one_pos.trans_le (one_le_redConst J n δ)

theorem redExp_pos {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) : 0 < redExp r δ := by
  unfold redExp; positivity

theorem scale_le_redConst (J n : ℕ) (δ : ℝ) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    n * (R + 4 * J * L) ≤ redConst J n δ * (R + L) := by
  have h1 : (n : ℝ) * (1 + 4 * J) ≤ redConst J n δ :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h2 : R + 4 * J * L ≤ (1 + 4 * J) * (R + L) := by
    have : (0 : ℝ) ≤ 4 * J * R := by positivity
    nlinarith
  calc (n : ℝ) * (R + 4 * J * L) ≤ n * ((1 + 4 * J) * (R + L)) := by gcongr
    _ = n * (1 + 4 * J) * (R + L) := by ring
    _ ≤ _ := by gcongr

theorem factor_le_redConst (J n : ℕ) {r δ L : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hL : 0 ≤ L) :
    J * exp (-δ) ^ ⌊L / (r + 1)⌋₊ ≤ redConst J n δ * exp (-redExp r δ * L) := by
  have h1 : (J : ℝ) * exp δ ≤ redConst J n δ :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have h2 : L / (r + 1) ≤ ⌊L / (r + 1)⌋₊ + 1 := (Nat.lt_floor_add_one _).le
  calc (J : ℝ) * exp (-δ) ^ ⌊L / (r + 1)⌋₊ ≤ J * exp (δ + -redExp r δ * L) := by
        rw [← exp_nat_mul]; gcongr
        have : redExp r δ * L = δ * (L / (r + 1)) := by unfold redExp; ring
        nlinarith
    _ = J * exp δ * exp (-redExp r δ * L) := by rw [exp_add]; ring
    _ ≤ _ := by gcongr

section Core

variable {Γ X Z : Type*} [Group Γ] [PDist X] [MeasurableSpace X] [MulAction Γ X]
  [PartialOrder Z] [OrderTop Z] [MulAction Γ Z] [Countable Γ] [NbhdMeas X]

theorem thinSet_mono {R R' : ℝ} (h : R ≤ R') : thinSet Γ (X := X) R ⊆ thinSet Γ R' :=
  fun _ ⟨g, hg, hd⟩ => ⟨g, hg, hd.trans h⟩

theorem trace_mono (ν : Measure X) {W W' : Set Γ} (hW : W ⊆ W') {R R' : ℝ} (h : R ≤ R') :
    trace ν W R ≤ trace ν W' R' := by
  refine lintegral_mono fun x => tsum_le_tsum fun g => ?_
  exact indicator_le_indicator_of_subset (s := {y : X | g ∈ W ∧ dst y (g • y) ≤ R}) (t := {y : X | g ∈ W' ∧ dst y (g • y) ≤ R'})
    (fun y hy => ⟨hW hy.1, hy.2.trans h⟩) (fun _ => zero_le) x

theorem trace_empty (ν : Measure X) (R : ℝ) : trace ν (∅ : Set Γ) R = 0 := by
  simp [trace, count]

/-- The reduction in exponential form with an arbitrary bound `t` for the volume of the points
at which the envelope at scale `R + 4 J L` is full. -/
theorem reduction_exp_of_le (ν : Measure X) (hν : ν univ ≠ ∞) (E : Envelopes Γ Z)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (K : GapOp Γ ν E.Proper r (ENNReal.ofReal (exp (-δ))))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (n : ℕ) {t : ℝ≥0∞}
    (ht : ν {x | E.env (short Γ (R + 4 * E.height * L) x) = ⊤} ≤ t) :
    ν (thinSet Γ R) ≤ t +
      ENNReal.ofReal (redConst E.height n δ * exp (-redExp r δ * L)) * ν univ := by
  have hexp := K.familyExpands hiso E.countable_proper hν ENNReal.ofReal_ne_top hr
    (lt_add_one r) hL
  refine (reduction_of_le ν E hiso hmeas hfin hR hL.le ht hexp).trans (add_le_add le_rfl ?_)
  gcongr
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (factor_le_redConst _ _ hr hδ hL.le)

/-- The reduction in exponential form, for abstract envelopes of height `J` and an operator
of step `r` contracting squared `L²` norms by `exp (-δ)`. -/
theorem reduction_exp (ν : Measure X) (hν : ν univ ≠ ∞) (E : Envelopes Γ Z)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (K : GapOp Γ ν E.Proper r (ENNReal.ofReal (exp (-δ))))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) {n : ℕ} {W : Set Γ}
    (hgood : ∀ x : X, E.env (short Γ (R + 4 * E.height * L) x) = ⊤ →
      ∃ g ∈ short Γ (R + 4 * E.height * L) x ^ n, g ∈ W) :
    ν (thinSet Γ R) ≤ trace ν W (redConst E.height n δ * (R + L)) +
      ENNReal.ofReal (redConst E.height n δ * exp (-redExp r δ * L)) * ν univ := by
  refine reduction_exp_of_le ν hν E hiso hmeas hfin hr hδ K hR hL n ?_
  refine (measure_le_trace ν hmeas (W := W) (R := n * (R + 4 * E.height * L)) fun x hx => ?_).trans
    (trace_mono ν subset_rfl (scale_le_redConst _ _ _ hR hL.le))
  obtain ⟨g, hg, hgW⟩ := hgood x hx
  exact ⟨g, hgW, dst_smul_pow_le hiso (fun _ h => h) n g hg⟩

end Core

section Algebra

variable {F Γ A V W' : Type*} [Field F] [Group Γ] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [AddCommGroup V] [Module F V] [AddCommGroup W'] [Module F W']

/-- The `N`-th powers of elements of `H` commute. -/
def PowCommute (N : ℕ) (H : Subgroup Γ) : Prop := ∀ g ∈ H, ∀ h ∈ H, g ^ N * h ^ N = h ^ N * g ^ N

/-- A group with an abelian subgroup of index at most `a` has commuting `a!`-th powers. -/
theorem powCommute_of_index_le {H B : Subgroup Γ} {a : ℕ}
    (hab : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) (h0 : B.relIndex H ≠ 0) (ha : B.relIndex H ≤ a) :
    PowCommute a.factorial H := by
  intro g hg h hh
  set B' := B.subgroupOf H
  have : B'.FiniteIndex := ⟨h0⟩
  have hdvd : B'.normalCore.index ∣ a.factorial :=
    B'.index_normalCore_dvd_factorial_index.trans (Nat.factorial_dvd_factorial ha)
  obtain ⟨k, hk⟩ := hdvd
  have key : ∀ x : H, ((x ^ a.factorial : H) : Γ) ∈ B := fun x => by
    rw [hk, pow_mul]
    exact B'.normalCore_le (pow_mem (B'.normalCore.pow_index_mem x) k)
  simpa using hab _ (key ⟨g, hg⟩) _ (key ⟨h, hh⟩)

/-- A certificate that a group whose envelope is full has noncommuting `N`-th powers. -/
structure NonCommCert (ρ : Γ →* A) (N : ℕ) (W' : Type*) [AddCommGroup W'] [Module F W'] where
  b : A →ₗ[F] A →ₗ[F] W'
  zero : ∀ g h : Γ, g ^ N * h ^ N = h ^ N * g ^ N → b (ρ g) (ρ h) = 0
  nonzero : ∃ g h : Γ, b (ρ g) (ρ h) ≠ 0

theorem NonCommCert.env_ne_top {ρ : Γ →* A} {N : ℕ} (c : NonCommCert (F := F) ρ N W')
    {S : Set Γ} (hS : PowCommute N (Subgroup.closure S)) : env F ρ S ≠ envTop F ρ := by
  intro htop
  obtain ⟨g₀, h₀, hne⟩ := c.nonzero
  obtain ⟨g, hg, h, hh, hgh⟩ := exists_of_bilinear htop c.b hne
  have hle : Submonoid.closure S ≤ (Subgroup.closure S).toSubmonoid :=
    Submonoid.closure_le.2 Subgroup.subset_closure
  exact hgh (c.zero g h (hS g (hle hg) h (hle hh)))

variable {X : Type*} [PDist X] [MeasurableSpace X] [MulAction Γ X] [Countable Γ] [NbhdMeas X]
  {ρ : Γ →* A} {J : ℕ} {hJ : finrank F (envTop F ρ) ≤ J} {ν : Measure X}

/-- **Theorem 2.8.**  `ℓ` is a linear form whose nonvanishing at `ρ g` makes `g` good. -/
theorem effective_reduction (hν : ν univ ≠ ∞)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (K : GapOp Γ ν (envelopes ρ J hJ).Proper r (ENNReal.ofReal (exp (-δ))))
    (ℓ : A →ₗ[F] V) {g₀ : Γ} (hg₀ : ℓ (ρ g₀) ≠ 0) {W : Set Γ} (hW : ∀ g, ℓ (ρ g) ≠ 0 → g ∈ W)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) :
    ν (thinSet Γ R) ≤ trace ν W (redConst J J δ * (R + L)) +
      ENNReal.ofReal (redConst J J δ * exp (-redExp r δ * L)) * ν univ := by
  refine reduction_exp ν hν (envelopes ρ J hJ) hiso hmeas hfin hr hδ K hR hL (n := J) ?_
  intro x hx
  obtain ⟨g, hg, hne⟩ := exists_pow_of_linear (one_mem_short (by positivity) x) hJ
    (envelopes_env_eq_top.1 hx) ℓ hg₀
  exact ⟨g, hg, hW g hne⟩

/-- **Theorem 2.8, second part.**  If short elements generate groups with commuting `N`-th
powers, the trace term is absent. -/
theorem effective_reduction_of_powCommute (hν : ν univ ≠ ∞)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (K : GapOp Γ ν (envelopes ρ J hJ).Proper r (ENNReal.ofReal (exp (-δ))))
    {N : ℕ} (c : NonCommCert (F := F) ρ N W') {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (hcomm : ∀ x : X, PowCommute N (Subgroup.closure (short Γ (redConst J J δ * (R + L)) x))) :
    ν (thinSet Γ R) ≤ ENNReal.ofReal (redConst J J δ * exp (-redExp r δ * L)) * ν univ := by
  have := reduction_exp ν hν (envelopes ρ J hJ) hiso hmeas hfin hr hδ K hR hL (n := J)
    (W := ∅) ?_
  · rwa [trace_empty, zero_add] at this
  intro x hx
  exfalso
  have hJ1 : 1 ≤ J := by
    obtain ⟨g₀, h₀, hne⟩ := c.nonzero
    by_contra hlt
    have hb : envTop F ρ = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    have e1 : ρ g₀ = 0 := (Submodule.mem_bot F).1 (hb ▸ mem_envTop g₀)
    exact hne (by simp [e1])
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hle : R + 4 * (J : ℝ) * L ≤ redConst J J δ * (R + L) :=
    (le_mul_of_one_le_left (by positivity) hJ1').trans (scale_le_redConst J J δ hR hL.le)
  have hsub := Subgroup.closure_mono (short_mono (Γ := Γ) hle x)
  exact c.env_ne_top (fun g hg h hh => hcomm x g (hsub hg) h (hsub hh))
    (envelopes_env_eq_top.1 hx)

/-- The scale `η` of Corollary 2.9, for a Margulis constant `ε`. -/
noncomputable def corScale (J : ℕ) (δ ε : ℝ) : ℝ := ε / (2 * redConst J J δ)

theorem corScale_pos (J : ℕ) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < corScale J δ ε := by
  have := redConst_pos J J δ; unfold corScale; positivity

/-- **Corollary 2.9.**  `d` is the degree and `ε` the constant of the arithmetic Margulis
lemma. -/
theorem degree_bound (hν : ν univ ≠ ∞)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (K : GapOp Γ ν (envelopes ρ J hJ).Proper r (ENNReal.ofReal (exp (-δ))))
    {N : ℕ} (c : NonCommCert (F := F) ρ N W') {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d)
    (hM : ∀ x : X, PowCommute N (Subgroup.closure (short Γ (ε * d) x))) :
    ν (thinSet Γ (corScale J δ ε * d)) ≤
      ENNReal.ofReal (redConst J J δ * exp (-(redExp r δ * corScale J δ ε) * d)) * ν univ := by
  have hη := corScale_pos J δ hε
  have hC := redConst_pos J J δ
  have e1 : redConst J J δ * (corScale J δ ε * d + corScale J δ ε * d) = ε * d := by
    unfold corScale; field_simp; ring
  have e2 : -(redExp r δ * corScale J δ ε) * d = -redExp r δ * (corScale J δ ε * d) := by ring
  rw [e2]
  exact effective_reduction_of_powCommute hν hiso hmeas hfin hr hδ K c (by positivity)
    (by positivity) (by rwa [e1])

end Algebra

end GapTheory
