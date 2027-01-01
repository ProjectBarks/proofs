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

public import QuaternionKernel.Criterion.Space

/-!
# Integration over `H \ X` through the cutoff

`I H F = ∑_{H g} ∫ χ(g⁻¹ x) F(x) dx`. One step of the walk preserves it.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset Crit.Gap

noncomputable section

set_option linter.unusedSectionVars false

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

/-- Invariance under `H`. -/
def InvH (H : Subgroup Γ) (F : X → ℝ) : Prop := ∀ h ∈ H, ∀ x, F (h • x) = F x

theorem wm_congr {ν : Measure X} {p f g : X → ℝ} (h : ∀ x, p x ≠ 0 → f x = g x) :
    wm ν p f = wm ν p g :=
  integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : p x = 0
    · simp [hx]
    · simp [h x hx])

theorem wm_fsum {ν : Measure X} {p : X → ℝ} (hp : Wt ν p) {ι : Type} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    wm ν p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, wm ν p (f i) := by
  simp only [wm, mul_sum]
  exact integral_finsetSum s fun i hi => hp.mul (hf i hi)

theorem Bdd.sum {F : Type} [NormedAddCommGroup F] {ι : Type} (s : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ s, Bdd (f i)) : Bdd fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.const (X := X) (0 : F)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Bdd.mul {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x * g x :=
  let ⟨_, hC⟩ := hf.bdd; let ⟨_, hD⟩ := hg.bdd
  ⟨hf.meas.mul hg.meas, _, fun x => by
    rw [norm_mul]; exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩

namespace Space

variable (Z : Space Γ X)

theorem bdd_tr (Z : Space Γ X) {f : X → ℝ} (hf : Bdd f) (g : Γ) : Bdd (tr g f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.comp_measurable (Z.smul_meas g⁻¹), C, fun _ => hC _⟩

theorem bdd_pull (Z : Space Γ X) {f : X → ℝ} (hf : Bdd f) (g : Γ) : Bdd fun x => f (g • x) := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.meas.comp_measurable (Z.smul_meas g), C, fun _ => hC _⟩

theorem step_pull (g : Γ) (f : X → ℝ) (x : X) :
    Z.step (fun y => f (g • y)) x = Z.step f (g • x) := by
  have := congrFun (Z.step_tr g⁻¹ f) x
  rwa [show tr g⁻¹ f = fun y => f (g • y) by funext y; simp [tr],
    show tr g⁻¹ (Z.step f) x = Z.step f (g • x) by simp [tr]] at this

/-- Integral over `H \ X`. -/
def I (H : Subgroup Γ) (F : X → ℝ) : ℝ := csum H fun g => wm Z.ν (tr g Z.χ) F

theorem leftInv_cell {H : Subgroup Γ} {F : X → ℝ} (hF : InvH H F) :
    LeftInv H fun g => wm Z.ν (tr g Z.χ) F := fun h hh g => by
  simp only [wm_tr, mul_smul, hF h hh]

variable {Z}

theorem Tame.mul {f F : X → ℝ} (hf : Z.Tame f) (hF : Bdd F) (h0 : ∀ x, 0 ≤ F x) :
    Z.Tame fun x => f x * F x := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hF.bdd
  obtain ⟨S, hS⟩ := hf.supp
  refine ⟨⟨fun x => mul_nonneg (hf.wt.nonneg x) (h0 x), hf.wt.mul hF⟩,
    hf.meas.mul hF.meas.measurable, ⟨C * D, fun x => ?_⟩,
    ⟨S, fun x hx => hS x (left_ne_zero_of_mul hx)⟩⟩
  exact mul_le_mul (hC x) ((le_abs_self _).trans (hD x)) (h0 x) ((hf.wt.nonneg x).trans (hC x))

variable (Z)

/-- On the support of a tame weight the cutoff translates over a fixed finite set sum to `1`. -/
theorem exists_cover {f : X → ℝ} (hf : Z.Tame f) :
    ∃ A : Finset Γ, ∀ x, f x ≠ 0 → ∑ a ∈ A, tr a Z.χ x = 1 := by
  obtain ⟨S, hS⟩ := hf.supp
  obtain ⟨A, hA⟩ := Z.tame_χ.local_fin Z.o S
  exact ⟨A, fun x hx => (finsum_eq_sum_of_support_subset _
    fun g hg => hA g x (hS x hx) hg).symm.trans (Z.χ_sum x)⟩

theorem integral_eq_sum_cells {f : X → ℝ} (hf : Z.Tame f) {A : Finset Γ}
    (hA : ∀ x, f x ≠ 0 → ∑ a ∈ A, tr a Z.χ x = 1) :
    ∫ x, f x ∂Z.ν = ∑ a ∈ A, wm Z.ν (tr a Z.χ) f := by
  rw [← wm_sum A (fun a _ => Z.wt_tr Z.tame_χ.wt a) hf.bdd', wm]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : f x = 0
  · simp [hx]
  · simp [hA x hx]

/-- A symmetric finite set of group elements covering one step from the base cell. -/
theorem exists_dom : ∃ A : Finset Γ, (∀ a ∈ A, a⁻¹ ∈ A) ∧
    ∀ x y, Z.χ x ≠ 0 → Z.k x y ≠ 0 → ∑ a ∈ A, tr a Z.χ y = 1 := by
  classical
  obtain ⟨A, hA⟩ := Z.tame_χ.local_fin Z.o (Z.R₀ + Z.R₁)
  refine ⟨A ∪ A.image (·⁻¹), fun a ha => ?_, fun x y hx hy => ?_⟩
  · simp only [mem_union, mem_image] at ha ⊢
    rcases ha with ha | ⟨c, hc, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact Or.inl (by simpa using hc)
  · exact (finsum_eq_sum_of_support_subset _ fun g hg => mem_union_left _
      (hA g y (Z.d_le (Z.χ_supp x hx) (Z.k_supp x y hy)) hg)).symm.trans (Z.χ_sum y)

/-- **Mass transport.** One step preserves the integral over `H \ X`. -/
theorem I_step {H : Subgroup Γ} [H.FiniteIndex] {F : X → ℝ} (hF : Bdd F) (h0 : ∀ x, 0 ≤ F x)
    (hinv : InvH H F) : Z.I H (Z.step F) = Z.I H F := by
  obtain ⟨A, hAi, hA⟩ := Z.exists_dom
  -- the piece of `F` in the cell of `g`
  let q : Γ → X → ℝ := fun g y => Z.χ y * F (g • y)
  have hq : ∀ g, Z.Tame (q g) := fun g => Z.tame_χ.mul (Z.bdd_pull hF g) fun _ => h0 _
  let c : Γ → Γ → ℝ := fun a g => wm Z.ν (tr a⁻¹ Z.χ) (Z.step (q g))
  have hc : ∀ a, LeftInv H (c a) := fun a h hh g => by
    simp only [c, q, mul_smul, hinv h hh]
  have h1 : ∀ g, wm Z.ν (tr g Z.χ) (Z.step F) = ∑ a ∈ A, c a (g * a) := fun g => by
    have e : ∀ a, c a (g * a) = wm Z.ν Z.χ (Z.step fun y => tr a Z.χ y * F (g • y)) :=
      fun a => by
        simp only [c, wm_tr]
        congr 1; funext x
        rw [← Z.step_pull]
        congr 1; funext y; simp [q, tr, mul_smul]
    simp only [e]
    rw [wm_tr, ← wm_fsum Z.tame_χ.wt A fun a _ =>
      Z.bdd_step ((Z.bdd_tr Z.tame_χ.bdd' a).mul (Z.bdd_pull hF g))]
    refine wm_congr fun x hx => ?_
    rw [← Z.step_pull]
    simp only [step]
    rw [← wm_fsum (Z.wt_k x) A fun a _ => (Z.bdd_tr Z.tame_χ.bdd' a).mul (Z.bdd_pull hF g)]
    refine wm_congr fun y hy => ?_
    rw [← sum_mul, hA x y hx hy, one_mul]
  have h2 : ∀ g, wm Z.ν (tr g Z.χ) F = ∑ a ∈ A, c a g := fun g => by
    rw [wm_tr]
    change ∫ x, q g x ∂Z.ν = _
    rw [← (hq g).integral_step]
    rw [Z.integral_eq_sum_cells (hq g).step (A := A) fun x hx => ?_]
    · exact sum_nbij' (·⁻¹) (·⁻¹) hAi hAi (by simp) (by simp) fun a _ => by simp [c]
    obtain ⟨y, hk, hy⟩ := Z.exists_of_step_ne hx
    exact hA y x (left_ne_zero_of_mul hy) (Z.k_symm y x ▸ hk)
  unfold I
  simp only [h1, h2, csum_sum]
  exact sum_congr rfl fun a _ => csum_mul_right (hc a) a

open Classical in
/-- The indicator of `H` has coset sum `1`. -/
theorem csum_ind (H : Subgroup Γ) [H.FiniteIndex] :
    csum H (fun g => if g ∈ H then (1 : ℝ) else 0) = 1 := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [csum_eq_sum, sum_eq_single ((1 : Γ) : Γ ⧸ H)]
  · rw [ite_eq_left]
    simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : Γ) : Γ ⧸ H))
  · intro c _ hc
    rw [ite_eq_right]
    intro h
    refine hc ?_
    rw [← QuotientGroup.out_eq' c, QuotientGroup.eq]
    simpa using h
  · simp

open Classical in
theorem leftInv_ind (H : Subgroup Γ) : LeftInv H fun g => if g ∈ H then (1 : ℝ) else 0 :=
  fun h hh g => by simp [H.mul_mem_cancel_left hh]

open Classical in
/-- Unfolding: the integral over `H \ X` of the `H`-periodization of `p` is `∫ p`. -/
theorem I_per {H : Subgroup Γ} [H.FiniteIndex] {p : X → ℝ} (hp : Z.Tame p) {F : X → ℝ}
    (hF : ∀ (x : X) (B : Finset Γ), (∀ g, tr g p x ≠ 0 → g ∈ B) →
      F x = ∑ g ∈ B, if g ∈ H then tr g p x else 0) :
    Z.I H F = ∫ x, p x ∂Z.ν := by
  obtain ⟨A, hA⟩ := hp.local_fin Z.o Z.R₀
  let ind : Γ → ℝ := fun g => if g ∈ H then 1 else 0
  have h1 : ∀ g, wm Z.ν (tr g Z.χ) F = ∑ a ∈ A, wm Z.ν Z.χ (tr a p) * ind (g * a) := fun g => by
    have e : ∀ a, wm Z.ν Z.χ (tr a p) * ind (g * a) = wm Z.ν Z.χ fun x => ind (g * a) * tr a p x :=
      fun a => by rw [wm_cmul, mul_comm]
    simp only [e]
    rw [wm_tr, ← wm_fsum Z.tame_χ.wt A fun a _ => (Z.bdd_tr hp.bdd' a).cmul _]
    refine wm_congr fun x hx => ?_
    have et : ∀ a, tr (g * a) p (g • x) = tr a p x := fun a => by simp [tr, mul_smul]
    rw [hF _ (A.image (g * ·)) fun b hb => mem_image.2 ⟨g⁻¹ * b, hA _ x (Z.χ_supp x hx) ?_, by simp⟩,
      sum_image (mul_right_injective g).injOn]
    · refine sum_congr rfl fun a _ => ?_
      rw [et]; simp only [ind]; split_ifs <;> simp
    · rwa [← et, mul_inv_cancel_left]
  have h2 : ∫ x, p x ∂Z.ν = ∑ a ∈ A, wm Z.ν Z.χ (tr a p) := by
    have : ∑ a ∈ A, wm Z.ν Z.χ (tr a p) = ∑ a ∈ A.image (·⁻¹), wm Z.ν (tr a Z.χ) p := by
      rw [sum_image inv_injective.injOn]
      refine sum_congr rfl fun a _ => ?_
      rw [wm_tr]; rfl
    rw [this]
    refine Z.integral_eq_sum_cells hp fun x hx => ?_
    refine (finsum_eq_sum_of_support_subset _ fun b hb => ?_).symm.trans (Z.χ_sum x)
    refine mem_image.2 ⟨b⁻¹, hA _ (b⁻¹ • x) (Z.χ_supp _ hb) ?_, inv_inv b⟩
    simpa [tr] using hx
  unfold I
  simp only [h1, csum_sum, h2]
  refine sum_congr rfl fun a _ => ?_
  rw [csum_mul_left, csum_mul_right (f := ind) (leftInv_ind H), csum_ind, mul_one]

end Space

end

end QuaternionKernel.Criterion
