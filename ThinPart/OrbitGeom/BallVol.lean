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

public import ThinPart.OrbitGeom.PathBound

@[expose] public section

set_option linter.all false

/-!
# Exponential volume growth in the adjoint group

The adjoint group is a closed subset of the space of matrices. For a left-invariant measure
finite on compact sets, the set of elements `g` such that `g` and `g⁻¹` have entries at most
`exp r` has measure at most `exp (C (r + 1))`. The same holds for balls of the Riemannian
distance.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Matrix Finset ThinPart MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise

variable {n : ℕ} {c : Bracket n ℝ}

/-! ### Topology of the adjoint group -/

theorem one_mem_autSet : (1 : GL (Fin n) ℝ) ∈ autSet c := preserves_one (c := c)

theorem subset_component {s : Set (GL (Fin n) ℝ)} (hs : IsPreconnected s) (h1 : 1 ∈ s)
    (hsub : s ⊆ autSet c) : s ⊆ connectedComponentIn (autSet c) 1 :=
  hs.subset_connectedComponentIn h1 hsub

/-- The identity component of the automorphism group, as a subgroup. -/
noncomputable def component (c : Bracket n ℝ) : Subgroup (GL (Fin n) ℝ) where
  carrier := connectedComponentIn (autSet c) 1
  one_mem' := mem_connectedComponentIn one_mem_autSet
  mul_mem' {a b} ha hb := by
    refine subset_component (s := image2 (· * ·) (connectedComponentIn (autSet c) 1)
      (connectedComponentIn (autSet c) 1))
      ?_ ⟨1, mem_connectedComponentIn one_mem_autSet, 1,
        mem_connectedComponentIn one_mem_autSet, mul_one _⟩ ?_ ⟨a, ha, b, hb, rfl⟩
    · rw [← image_prod]
      exact (isPreconnected_connectedComponentIn.prod
        isPreconnected_connectedComponentIn).image _ continuous_mul.continuousOn
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact (autGroup c).mul_mem (connectedComponentIn_subset _ _ hx)
        (connectedComponentIn_subset _ _ hy)
  inv_mem' {a} ha :=
    subset_component (isPreconnected_connectedComponentIn.image _ continuous_inv.continuousOn)
      ⟨1, mem_connectedComponentIn one_mem_autSet, inv_one⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact (autGroup c).inv_mem (connectedComponentIn_subset _ _ hx))
      ⟨a, ha, rfl⟩

theorem adjointGroup_eq : AdjointGroup c = component c := Subgroup.closure_eq (component c)

theorem mem_adjointGroup {g : GL (Fin n) ℝ} :
    g ∈ AdjointGroup c ↔ g ∈ connectedComponentIn (autSet c) 1 := by
  rw [adjointGroup_eq]; rfl

theorem isPreconnected_adjointGroup : IsPreconnected (univ : Set (AdjointGroup c)) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe,
    adjointGroup_eq]
  exact isPreconnected_connectedComponentIn

theorem preserves_iff (g : Mat n ℝ) : PreservesBracket c g ↔
    ∀ i j, g *ᵥ c i j = br c (g *ᵥ Pi.single i 1) (g *ᵥ Pi.single j 1) := by
  refine ⟨fun h i j => by rw [← br_single c i j]; exact h _ _, fun h x y => ?_⟩
  have : (brL c).compr₂ g.mulVecLin = (brL c).compl₁₂ g.mulVecLin g.mulVecLin :=
    LinearMap.ext_basis (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) fun i j => by
      simpa [br_single] using h i j
  simpa using LinearMap.congr_fun (LinearMap.congr_fun this x) y

theorem continuous_br {X : Type*} [TopologicalSpace X] {f g : X → Vec n ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => br c (f x) (g x) := by
  simp only [← ad_mulVec]; exact (continuous_ad.comp hf).matrix_mulVec hg

theorem isClosed_preserves : IsClosed {g : Mat n ℝ | PreservesBracket c g} := by
  simp only [preserves_iff, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
    (continuous_id.matrix_mulVec continuous_const)
    (continuous_br (continuous_id.matrix_mulVec continuous_const)
      (continuous_id.matrix_mulVec continuous_const))

theorem isClosed_autSet : IsClosed (autSet c) := isClosed_preserves.preimage Units.continuous_val

theorem isClosed_adjointGroup : IsClosed (AdjointGroup c : Set (GL (Fin n) ℝ)) := by
  rw [adjointGroup_eq]
  change IsClosed (connectedComponentIn (autSet c) 1)
  rw [connectedComponentIn_eq_image one_mem_autSet]
  exact isClosed_autSet.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

theorem continuous_kinv : Continuous (kinv c) :=
  (continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul continuous_const

/-- The adjoint group is closed in the space of matrices. -/
theorem isClosedEmbedding_mat (hc : IsSemisimple c) :
    IsClosedEmbedding (mat : AdjointGroup c → Mat n ℝ) := by
  let S : Set (Mat n ℝ) := {g | g * kinv c g = 1 ∧ kinv c g * g = 1}
  have hS : IsClosed S :=
    (isClosed_eq (continuous_id.matrix_mul continuous_kinv) continuous_const).inter
      (isClosed_eq (continuous_kinv.matrix_mul continuous_id) continuous_const)
  let lift : S → GL (Fin n) ℝ := fun g => ⟨g.1, kinv c g.1, g.2.1, g.2.2⟩
  have hlift : Continuous lift := Units.continuous_iff.2
    ⟨continuous_subtype_val, continuous_kinv.comp continuous_subtype_val⟩
  have hmem : ∀ g : AdjointGroup c, mat g ∈ S := fun g => by
    simp only [S, mem_ofPred_eq, kinv_mat hc]; exact ⟨mat_mul_inv g, mat_inv_mul g⟩
  have hemb : IsEmbedding (mat : AdjointGroup c → Mat n ℝ) := by
    have h1 : IsEmbedding fun g : AdjointGroup c => (⟨mat g, hmem g⟩ : S) := by
      refine IsEmbedding.of_comp (continuous_mat.subtype_mk _) hlift ?_
      have : (lift ∘ fun g : AdjointGroup c => (⟨mat g, hmem g⟩ : S)) = Subtype.val :=
        funext fun g => Units.ext rfl
      rw [this]; exact IsEmbedding.subtypeVal
    exact IsEmbedding.subtypeVal.comp h1
  refine ⟨hemb, ?_⟩
  have : range (mat : AdjointGroup c → Mat n ℝ) = (↑) '' (lift ⁻¹' AdjointGroup c) := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨_, hmem x⟩, ?_, rfl⟩
      have : lift ⟨_, hmem x⟩ = x := Units.ext rfl
      rw [Set.mem_preimage, this]; exact x.2
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨lift x, hx⟩, rfl⟩
  rw [this]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_adjointGroup.preimage hlift)

/-- All entries of `A` are at most `b` in absolute value. -/
def EntLe (A : Mat n ℝ) (b : ℝ) : Prop := ∀ i j, |A i j| ≤ b

theorem EntLe.mono {A : Mat n ℝ} {a b : ℝ} (h : EntLe A a) (hab : a ≤ b) : EntLe A b :=
  fun i j => (h i j).trans hab

theorem EntLe.mul {A B : Mat n ℝ} {a b : ℝ} (hA : EntLe A a) (hB : EntLe B b) :
    EntLe (A * B) (n * (a * b)) := fun i j => by
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |A i k * B k j| ≤ ∑ _k : Fin n, a * b := sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = _ := by simp

theorem entLe_of_norm {A : Mat n ℝ} {b : ℝ} (h : ∀ u : Vec n ℝ, ‖A *ᵥ u‖ ≤ b * ‖u‖) :
    EntLe A b := fun i j => by
  have := (norm_le_pi_norm _ i).trans (h (Pi.single j 1))
  simpa [Pi.norm_single] using this

theorem EntLe.norm_le {A : Mat n ℝ} {b : ℝ} (hb : 0 ≤ b) (h : EntLe A b) (u : Vec n ℝ) :
    ‖A *ᵥ u‖ ≤ n * b * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |A i j * u j| ≤ ∑ _j : Fin n, b * ‖u‖ := sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (h i j) (norm_le_pi_norm u j) (abs_nonneg _) hb
    _ = _ := by simp [mul_assoc]

theorem isClosed_entLe {X : Type*} [TopologicalSpace X] {f : X → Mat n ℝ} (hf : Continuous f)
    (b : ℝ) : IsClosed {x | EntLe (f x) b} := by
  simp only [EntLe, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le (hf.matrix_elem i j).abs continuous_const

theorem isCompact_entLe (hc : IsSemisimple c) (b : ℝ) :
    IsCompact {g : AdjointGroup c | EntLe (mat g) b} := by
  have : IsCompact {A : Mat n ℝ | EntLe A b} := by
    have h : IsCompact (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Icc (-b) b) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have e : {A : Mat n ℝ | EntLe A b} =
        (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Icc (-b) b) := by
      ext A; exact ⟨fun hA i _ j _ => abs_le.1 (hA i j), fun hA i j => abs_le.2 (hA i trivial j trivial)⟩
    rwa [e]
  exact (isClosedEmbedding_mat hc).isCompact_preimage this

/-! ### Volume growth -/

variable (c) in
/-- Elements `g` such that `g` and `g⁻¹` have entries at most `exp r`. -/
def entBall (r : ℝ) : Set (AdjointGroup c) :=
  {g | EntLe (mat g) (Real.exp r) ∧ EntLe (mat g⁻¹) (Real.exp r)}

/-- Covering a set by translates of `U` through a finite code. -/
theorem measure_le_of_code {G κ : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (S U : Set G) (F : Finset κ) (code : G → κ)
    (hF : ∀ g ∈ S, code g ∈ F) (hU : ∀ g ∈ S, ∀ h ∈ S, code g = code h → g⁻¹ * h ∈ U) :
    μ S ≤ F.card * μ U := by
  classical
  let rep : κ → G := fun k => if h : ∃ g ∈ S, code g = k then h.choose else 1
  have hsub : S ⊆ ⋃ k ∈ F, (fun x => (rep k)⁻¹ * x) ⁻¹' U := fun g hg => by
    refine mem_iUnion₂.2 ⟨code g, hF g hg, ?_⟩
    have h : ∃ x ∈ S, code x = code g := ⟨g, hg, rfl⟩
    have : rep (code g) = h.choose := dite_eq_left h
    change (rep (code g))⁻¹ * g ∈ U
    rw [this]; exact hU _ h.choose_spec.1 g hg h.choose_spec.2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simp [measure_preimage_mul]

/-- **Exponential growth.** -/
theorem exists_measure_entBall_le (hc : IsSemisimple c) (μ : Measure (AdjointGroup c))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → μ (entBall c r) ≤ ENNReal.ofReal (Real.exp (C * (r + 1))) := by
  let U : Set (AdjointGroup c) := {g | EntLe (mat g) (n + 1)}
  have hU : μ U ≠ ∞ := (isCompact_entLe hc _).measure_lt_top.ne
  set V := (μ U).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨V + 4 * (n * n) + 1, by positivity, fun r hr => ?_⟩
  set N : ℕ := ⌈Real.exp (2 * r)⌉₊ with hN
  have hN1 : Real.exp (2 * r) ≤ N := Nat.le_ceil _
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN1
  have hN2 : (N : ℝ) ≤ Real.exp (2 * r) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  let δ : ℝ := Real.exp r / N
  have hδ : 0 < δ := by positivity
  let F : Finset (Fin n × Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let code : AdjointGroup c → Fin n × Fin n → ℤ := fun g p => ⌊mat g p.1 p.2 / δ⌋
  have hcov := measure_le_of_code μ (entBall c r) U F code (fun g hg => ?_)
    fun g hg h hh he => ?_
  · refine hcov.trans ?_
    have hcard : (F.card : ℝ) = (2 * N + 1) ^ (n * n) := by
      simp only [F, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ,
        Fintype.card_prod, Fintype.card_fin]
      rw [show ((N : ℤ) + 1 - -N).toNat = 2 * N + 1 by omega]; push_cast; rfl
    rw [← ENNReal.ofReal_toReal hU, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      hcard]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 1 ≤ Real.exp (2 * r) := Real.one_le_exp (by positivity)
    have e2 : 2 * (N : ℝ) + 1 ≤ Real.exp (2 * r + 4) := by
      rw [Real.exp_add]
      have := Real.add_one_le_exp 4
      nlinarith
    calc (2 * (N : ℝ) + 1) ^ (n * n) * V ≤ Real.exp (2 * r + 4) ^ (n * n) * Real.exp V := by
          gcongr; linarith [Real.add_one_le_exp V]
      _ ≤ _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; push_cast
          nlinarith [mul_nonneg hV hr, mul_nonneg (mul_self_nonneg (n : ℝ)) hr]
  · refine Fintype.mem_piFinset.2 fun p => ?_
    have h := abs_le.1 (hg.1 p.1 p.2)
    have e : Real.exp r / δ = N := by simp only [δ]; field_simp
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor, le_div_iff₀ hδ]
      have : (N : ℝ) * δ = Real.exp r := by rw [← e, div_mul_cancel₀ _ hδ.ne']
      push_cast; linarith
    · rw [Int.floor_le_iff, div_lt_iff₀ hδ]
      have : (N : ℝ) * δ = Real.exp r := by rw [← e, div_mul_cancel₀ _ hδ.ne']
      push_cast; linarith
  · have hdiff : EntLe (mat h - mat g) δ := fun i j => by
      have e : ⌊mat g i j / δ⌋ = ⌊mat h i j / δ⌋ := congrFun he (i, j)
      have := Int.abs_sub_lt_one_of_floor_eq_floor e.symm
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at this
      exact this.le
    have hprod := hg.2.mul hdiff
    rw [Matrix.mul_sub, mat_inv_mul, ← mat_mul] at hprod
    have hle : Real.exp r * δ ≤ 1 := by
      simp only [δ]
      rw [← mul_div_assoc, ← Real.exp_add, ← two_mul, div_le_one hNpos]; exact hN1
    intro i j
    have h1 := hprod i j
    rw [Matrix.sub_apply] at h1
    have h2 : |(1 : Mat n ℝ) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
    have h3 : (n : ℝ) * (Real.exp r * δ) ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) hle
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

/-- Balls of the Riemannian distance grow at most exponentially. -/
theorem exists_measure_ball_le (hc : IsSemisimple c) {K : Subgroup (AdjointGroup c)}
    {Q : Mat n ℝ} (hK : IsMaxCompact K) (hQ : IsInvMetric c K Q) (μ : Measure (AdjointGroup c))
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : AdjointGroup c) (r : ℝ), 0 ≤ r →
      μ {h | ThinPart.dist c K Q g h ≤ ENNReal.ofReal r} ≤
        ENNReal.ofReal (Real.exp (C * (r + 1))) := by
  obtain ⟨C, hC, hle⟩ := exists_norm_le_of_dist_le hc hK hQ
  obtain ⟨D, hD, hvol⟩ := exists_measure_entBall_le hc μ
  refine ⟨D * (C + 1), by positivity, fun g r hr => ?_⟩
  have hsub : {h | ThinPart.dist c K Q g h ≤ ENNReal.ofReal r} ⊆
      (fun x => g⁻¹ * x) ⁻¹' entBall c (C * (r + 1)) := fun h hh => by
    refine ⟨entLe_of_norm fun u => (hle g h r hr hh u).1, ?_⟩
    simpa using entLe_of_norm fun u => (hle g h r hr hh u).2
  refine (measure_mono hsub).trans ?_
  rw [measure_preimage_mul]
  refine (hvol _ (by positivity)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  nlinarith [mul_nonneg hD.le hr]

end OrbitGeom
