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

public import QuaternionKernel.Criterion.Weight
public import QuaternionKernel.Crit.Gap.Transport

/-!
# A measured space with a cocompact action and an invariant Markov kernel

`Space Γ X` packages one connected component of the walk: a measure, an invariant
pseudometric for which `Γ` acts properly and cocompactly, a cutoff `χ` whose translates sum
to `1`, and a symmetric invariant Markov kernel of bounded range.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

/-- One component of a continuous walk. -/
structure Space (Γ X : Type) [Group Γ] [MulAction Γ X] [MeasurableSpace X] where
  ν : Measure X
  sfinite : SFinite ν
  smul_meas : ∀ g : Γ, Measurable fun x : X => g • x
  smul_pres : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) ν ν
  /-- An invariant pseudometric. -/
  d : X → X → ℝ
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  d_smul : ∀ (g : Γ) x y, d (g • x) (g • y) = d x y
  o : X
  proper : ∀ R : ℝ, {g : Γ | d o (g • o) ≤ R}.Finite
  /-- The cutoff. -/
  χ : X → ℝ
  χ_meas : Measurable χ
  χ_nonneg : ∀ x, 0 ≤ χ x
  χ_int : Integrable χ ν
  χ_sum : ∀ x, ∑ᶠ g : Γ, χ (g⁻¹ • x) = 1
  R₀ : ℝ
  χ_supp : ∀ x, χ x ≠ 0 → d o x ≤ R₀
  vol_pos : 0 < ∫ x, χ x ∂ν
  /-- The one-step kernel. -/
  k : X → X → ℝ
  k_meas : Measurable (Function.uncurry k)
  k_nonneg : ∀ x y, 0 ≤ k x y
  k_symm : ∀ x y, k x y = k y x
  k_smul : ∀ (g : Γ) x y, k (g • x) (g • y) = k x y
  k_int : ∀ x, Integrable (k x) ν
  k_sum : ∀ x, ∫ y, k x y ∂ν = 1
  R₁ : ℝ
  k_supp : ∀ x y, k x y ≠ 0 → d x y ≤ R₁

namespace Space

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X] (Z : Space Γ X)

/-! ### The action -/

def eqv (g : Γ) : X ≃ᵐ X where
  toEquiv := MulAction.toPerm g
  measurable_toFun := Z.smul_meas g
  measurable_invFun := Z.smul_meas g⁻¹

theorem integral_smul' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Γ) (f : X → F) :
    ∫ x, f (g • x) ∂Z.ν = ∫ x, f x ∂Z.ν :=
  (Z.smul_pres g).integral_comp (Z.eqv g).measurableEmbedding f

/-- Translate of a function. -/
def tr (g : Γ) (f : X → ℝ) : X → ℝ := fun x => f (g⁻¹ • x)

theorem tr_tr (g h : Γ) (f : X → ℝ) : tr g (tr h f) = tr (g * h) f := by
  funext x; simp [tr, mul_smul]

theorem tr_one (f : X → ℝ) : tr (1 : Γ) f = f := by funext x; simp [tr]

theorem integral_tr (g : Γ) (f : X → ℝ) : ∫ x, tr g f x ∂Z.ν = ∫ x, f x ∂Z.ν :=
  Z.integral_smul' g⁻¹ f

theorem wt_tr {f : X → ℝ} (hf : Wt Z.ν f) (g : Γ) : Wt Z.ν (tr g f) :=
  ⟨fun _ => hf.nonneg _,
    ((Z.smul_pres g⁻¹).integrable_comp_emb (Z.eqv g⁻¹).measurableEmbedding).2 hf.int⟩

theorem wm_tr (g : Γ) (p f : X → ℝ) : wm Z.ν (tr g p) f = wm Z.ν p fun x => f (g • x) := by
  rw [wm, wm, ← Z.integral_smul' g]
  simp [tr]

/-! ### Geometry -/

theorem d_nonneg (x y : X) : 0 ≤ Z.d x y := by
  have := Z.d_tri x y x; rw [Z.d_self, Z.d_comm y x] at this; linarith

theorem d_inv (g : Γ) (x y : X) : Z.d x (g⁻¹ • y) = Z.d (g • x) y := by
  rw [← Z.d_smul g, smul_inv_smul]

theorem d_le {x y z : X} {a b : ℝ} (h1 : Z.d x y ≤ a) (h2 : Z.d y z ≤ b) : Z.d x z ≤ a + b :=
  (Z.d_tri x y z).trans (add_le_add h1 h2)

theorem d_le' {x y z : X} {a b : ℝ} (h1 : Z.d x y ≤ a) (h2 : Z.d z y ≤ b) : Z.d x z ≤ a + b :=
  Z.d_le h1 ((Z.d_comm y z).trans_le h2)

theorem exists_near (x : X) : ∃ g : Γ, Z.d (g • Z.o) x ≤ Z.R₀ := by
  by_contra h
  have : ∑ᶠ g : Γ, Z.χ (g⁻¹ • x) = 0 := finsum_eq_zero_of_forall_eq_zero fun g => by
    by_contra hg
    exact h ⟨g, Z.d_inv g _ _ ▸ Z.χ_supp _ hg⟩
  rw [Z.χ_sum] at this; exact one_ne_zero this

theorem finite_near (x : X) (R : ℝ) : {g : Γ | Z.d (g • Z.o) x ≤ R}.Finite := by
  obtain ⟨g₀, h₀⟩ := Z.exists_near x
  refine ((Z.proper (R + Z.R₀)).image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, by simp⟩
  change Z.d Z.o ((g₀⁻¹ * g) • Z.o) ≤ _
  rw [mul_smul, Z.d_inv, add_comm]
  exact Z.d_le' h₀ hg

/-- The group elements whose orbit point lies within `R` of `x`. -/
def near (x : X) (R : ℝ) : Finset Γ := (Z.finite_near x R).toFinset

theorem mem_near {x : X} {R : ℝ} {g : Γ} : g ∈ Z.near x R ↔ Z.d (g • Z.o) x ≤ R :=
  Set.Finite.mem_toFinset _

theorem card_near_le (x : X) (R : ℝ) : (Z.near x R).card ≤ (Z.near Z.o (R + Z.R₀)).card := by
  obtain ⟨g₀, h₀⟩ := Z.exists_near x
  refine card_le_card_of_injOn (g₀⁻¹ * ·) (fun g hg => ?_) (mul_right_injective _).injOn
  rw [mem_coe, mem_near] at hg ⊢
  rw [mul_smul, Z.d_comm, Z.d_inv, add_comm]
  exact Z.d_le' h₀ hg

/-! ### Tame weights -/

/-- A bounded measurable weight supported in a ball. -/
structure Tame (f : X → ℝ) : Prop where
  wt : Wt Z.ν f
  meas : Measurable f
  bdd : ∃ C, ∀ x, f x ≤ C
  supp : ∃ R, ∀ x, f x ≠ 0 → Z.d Z.o x ≤ R

variable {Z}

theorem Tame.bdd' {f : X → ℝ} (hf : Z.Tame f) : Bdd f :=
  let ⟨C, hC⟩ := hf.bdd
  ⟨hf.meas.stronglyMeasurable, C, fun x => by rw [Real.norm_of_nonneg (hf.wt.nonneg x)]; exact hC x⟩

theorem Tame.tr_supp {f : X → ℝ} {R : ℝ} (hR : ∀ x, f x ≠ 0 → Z.d Z.o x ≤ R) {g : Γ} {x : X}
    (h : tr g f x ≠ 0) : Z.d (g • Z.o) x ≤ R := Z.d_inv g _ _ ▸ hR _ h

/-- On a ball, only finitely many translates of a tame weight are nonzero. -/
theorem Tame.local_fin {f : X → ℝ} (hf : Z.Tame f) (z : X) (R : ℝ) :
    ∃ F : Finset Γ, ∀ g x, Z.d z x ≤ R → tr g f x ≠ 0 → g ∈ F :=
  let ⟨S, hS⟩ := hf.supp
  ⟨Z.near z (S + R), fun _ _ hx hg => Z.mem_near.2 (Z.d_le' (Tame.tr_supp hS hg) hx)⟩

theorem Tame.finite {f : X → ℝ} (hf : Z.Tame f) (x : X) :
    (Function.support fun g : Γ => tr g f x).Finite :=
  let ⟨_, hS⟩ := hf.supp
  (Z.finite_near x _).subset fun _ hg => Tame.tr_supp hS hg

/-- The periodization of a tame weight is bounded. -/
theorem Tame.per_le {f : X → ℝ} (hf : Z.Tame f) :
    ∃ C, 0 ≤ C ∧ ∀ (F : Finset Γ) x, ∑ g ∈ F, tr g f x ≤ C := by
  classical
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨S, hS⟩ := hf.supp
  refine ⟨(Z.near Z.o (S + Z.R₀)).card * max C 0, by positivity, fun F x => ?_⟩
  calc ∑ g ∈ F, tr g f x = ∑ g ∈ F with g ∈ Z.near x S, tr g f x := by
        refine (sum_filter_of_ne fun g _ hg => Z.mem_near.2 (Tame.tr_supp hS hg)).symm
    _ ≤ ∑ _g ∈ F with _g ∈ Z.near x S, max C 0 :=
        sum_le_sum fun g _ => (hC _).trans (le_max_left _ _)
    _ ≤ ((Z.near x S).card : ℝ) * max C 0 := by
        rw [sum_const, nsmul_eq_mul]; gcongr; exact fun g hg => (mem_filter.1 hg).2
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Z.card_near_le x S)) (le_max_right _ _)

variable (Z)

theorem χ_le_one (x : X) : Z.χ x ≤ 1 := by
  classical
  have hfin : (Function.support fun g : Γ => Z.χ (g⁻¹ • x)).Finite :=
    (Z.finite_near x _).subset fun g hg => Tame.tr_supp Z.χ_supp hg
  rw [← Z.χ_sum x, finsum_eq_sum_of_support_subset (s := insert 1 hfin.toFinset) _
    (fun g hg => mem_insert_of_mem (hfin.mem_toFinset.2 hg))]
  simpa using single_le_sum (f := fun g : Γ => Z.χ (g⁻¹ • x)) (fun _ _ => Z.χ_nonneg _)
    (mem_insert_self 1 hfin.toFinset)

theorem tame_χ : Z.Tame Z.χ :=
  ⟨⟨Z.χ_nonneg, Z.χ_int⟩, Z.χ_meas, ⟨1, Z.χ_le_one⟩, ⟨_, Z.χ_supp⟩⟩

/-! ### The operator -/

theorem wt_k (x : X) : Wt Z.ν (Z.k x) := ⟨Z.k_nonneg x, Z.k_int x⟩

/-- One step on scalar functions. -/
def step (f : X → ℝ) (x : X) : ℝ := wm Z.ν (Z.k x) f

theorem step_tr (g : Γ) (f : X → ℝ) : Z.step (tr g f) = tr g (Z.step f) := by
  funext x
  simp only [step, wm, tr]
  rw [← Z.integral_smul' g]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [inv_smul_smul]
  rw [← Z.k_smul g⁻¹, inv_smul_smul]

theorem meas_step_uncurry {f : X → ℝ} (hf : Measurable f) :
    Measurable fun p : X × X => Z.k p.1 p.2 * f p.2 := Z.k_meas.mul (hf.comp measurable_snd)

theorem meas_step {f : X → ℝ} (hf : Measurable f) : Measurable (Z.step f) :=
  have := Z.sfinite
  (StronglyMeasurable.integral_prod_right (f := fun x y => Z.k x y * f y)
    (Z.meas_step_uncurry hf).stronglyMeasurable).measurable

theorem step_le {f : X → ℝ} (hf : Bdd f) {C : ℝ} (hC : ∀ x, f x ≤ C) (x : X) : Z.step f x ≤ C := by
  have := wm_mono (Z.wt_k x) hf (Bdd.const C) fun y _ => hC y
  rwa [wm_const, Z.k_sum, one_mul] at this

theorem bdd_step {f : X → ℝ} (hf : Bdd f) : Bdd (Z.step f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine ⟨(Z.meas_step hf.meas.measurable).stronglyMeasurable, C, fun x => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  have : ∀ y, ‖Z.k x y * f y‖ ≤ Z.k x y * C := fun y => by
    rw [norm_mul, Real.norm_of_nonneg (Z.k_nonneg x y)]
    exact mul_le_mul_of_nonneg_left (hC y) (Z.k_nonneg x y)
  refine (integral_mono ((Z.wt_k x).mul hf).norm ((Z.k_int x).mul_const C) this).trans_eq ?_
  rw [integral_mul_const, Z.k_sum, one_mul]

theorem exists_of_step_ne {f : X → ℝ} {x : X} (h : Z.step f x ≠ 0) :
    ∃ y, Z.k x y ≠ 0 ∧ f y ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h (integral_eq_zero_of_ae (ae_of_all _ fun y => ?_))
  by_cases hy : Z.k x y = 0
  · simp [hy]
  · simp [hc y hy]

variable {Z}

theorem Tame.step {f : X → ℝ} (hf : Z.Tame f) : Z.Tame (Z.step f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨S, hS⟩ := hf.supp
  have hsupp : ∀ x, Z.step f x ≠ 0 → Z.d Z.o x ≤ S + Z.R₁ := fun x hx =>
    let ⟨y, hk, hy⟩ := Z.exists_of_step_ne hx
    Z.d_le' (hS y hy) (Z.k_supp x y hk)
  have hle := Z.step_le hf.bdd' hC
  have h0 : ∀ x, 0 ≤ Z.step f x := fun x => wm_nonneg (Z.wt_k x) hf.wt.nonneg
  refine ⟨⟨h0, ?_⟩, Z.meas_step hf.meas, ⟨C, hle⟩, ⟨_, hsupp⟩⟩
  -- domination by finitely many translates of the cutoff
  obtain ⟨F, hF⟩ := Z.tame_χ.local_fin Z.o (S + Z.R₁)
  have hdom := (Wt.sum F fun g _ => Z.wt_tr Z.tame_χ.wt g).int.const_mul C
  refine hdom.mono' (Z.meas_step hf.meas).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (h0 x)]
  by_cases hx : Z.step f x = 0
  · rw [hx]
    exact mul_nonneg ((hf.wt.nonneg x).trans (hC x)) (sum_nonneg fun g _ => Z.χ_nonneg _)
  · have : ∑ g ∈ F, tr g Z.χ x = 1 := by
      rw [← Z.χ_sum x]
      exact (finsum_eq_sum_of_support_subset _ fun g hg => hF g x (hsupp x hx) hg).symm
    rw [this, mul_one]; exact hle x

/-- The operator preserves integrals of tame weights. -/
theorem Tame.integral_step {f : X → ℝ} (hf : Z.Tame f) :
    ∫ x, Z.step f x ∂Z.ν = ∫ x, f x ∂Z.ν := by
  have := Z.sfinite
  have hn : ∀ x y, ‖Z.k x y * f y‖ = Z.k x y * f y := fun x y =>
    Real.norm_of_nonneg (mul_nonneg (Z.k_nonneg x y) (hf.wt.nonneg y))
  have hcol : ∀ y, ∫ x, Z.k x y * f y ∂Z.ν = f y := fun y => by
    simp only [integral_mul_const, Z.k_symm _ y, Z.k_sum, one_mul]
  have hint : Integrable (Function.uncurry fun x y => Z.k x y * f y) (Z.ν.prod Z.ν) := by
    refine (integrable_prod_iff' (Z.meas_step_uncurry hf.meas).aestronglyMeasurable).2
      ⟨ae_of_all _ fun y => ?_, ?_⟩
    · simp only [Z.k_symm _ y]; exact (Z.k_int y).mul_const _
    · simpa only [Function.uncurry_apply_pair, hn, hcol] using hf.wt.int
  rw [show Z.step f = fun x => ∫ y, Z.k x y * f y ∂Z.ν from rfl, integral_integral_swap hint]
  simp only [hcol]

end Space

end

end QuaternionKernel.Criterion
