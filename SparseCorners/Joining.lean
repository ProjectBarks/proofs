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

public import SparseCorners.Basic

/-!
# `L²` tools and relatively independent joinings
-/

@[expose] public section

section
/-! Generic toolkit: bounded measurable functions, their classes in `L²`, Koopman operators,
orthogonal projections and the mean ergodic theorem. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Bounded measurable real functions. -/
def Bdd (f : X → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

namespace Bdd
variable {f g : X → ℝ}

theorem const (c : ℝ) : Bdd (fun _ : X => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf.2; obtain ⟨b, hb⟩ := hg.2
  exact ⟨hf.1.add hg.1, a + b, fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x - g x) := by
  obtain ⟨a, ha⟩ := hf.2; obtain ⟨b, hb⟩ := hg.2
  exact ⟨hf.1.sub hg.1, a + b, fun x => (abs_sub _ _).trans (add_le_add (ha x) (hb x))⟩

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf.2; obtain ⟨b, hb⟩ := hg.2
  refine ⟨hf.1.mul hg.1, a * b, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))

theorem smul (c : ℝ) (hf : Bdd f) : Bdd (fun x => c * f x) := (const c).mul hf

theorem comp {φ : Y → X} (hf : Bdd f) (hφ : Measurable φ) : Bdd (fun y => f (φ y)) :=
  ⟨hf.1.comp hφ, hf.2.imp fun _ h y => h _⟩

theorem ind {s : Set X} (hs : MeasurableSet s) : Bdd (s.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator hs, 1, fun x => by by_cases h : x ∈ s <;> simp [h]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem memLp (hf : Bdd f) (μ : Measure X) [IsFiniteMeasure μ] : MemLp f 2 μ :=
  MemLp.of_bound hf.1.aestronglyMeasurable hf.2.choose (Eventually.of_forall hf.2.choose_spec)

theorem integrable (hf : Bdd f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose (Eventually.of_forall hf.2.choose_spec)

end Bdd

/-- Real `L²`. -/
abbrev L2 (μ : Measure X) := Lp ℝ 2 μ

/-- The class of a function in `L²` (zero if it is not square integrable). -/
def L (μ : Measure X) (f : X → ℝ) : L2 μ :=
  open Classical in if h : MemLp f 2 μ then h.toLp f else 0

/-- Inner product in `L²`. -/
abbrev ip {μ : Measure X} (u v : L2 μ) : ℝ := inner ℝ u v

section
variable {μ : Measure X} {ν : Measure Y}

theorem coe_L_of {f : X → ℝ} (hf : MemLp f 2 μ) : (L μ f : X → ℝ) =ᵐ[μ] f := by
  unfold L; rw [dite_eq_left hf]; exact hf.coeFn_toLp

theorem L_coe (u : L2 μ) : L μ u = u := Lp.ext (coe_L_of (Lp.memLp u))

theorem L_congr {f g : X → ℝ} (h : f =ᵐ[μ] g) : L μ f = L μ g := by
  by_cases hf : MemLp f 2 μ
  · exact Lp.ext ((coe_L_of hf).trans (h.trans (coe_L_of (hf.ae_eq h)).symm))
  · have hg : ¬ MemLp g 2 μ := fun hg => hf (hg.ae_eq h.symm)
    unfold L; rw [dite_eq_right hf, dite_eq_right hg]

theorem ip_def (u v : L2 μ) : ip u v = ∫ x, u x * v x ∂μ := by
  unfold ip; rw [L2.inner_def]; simp [mul_comm]

theorem norm_sq (u : L2 μ) : ‖u‖ ^ 2 = ip u u := (real_inner_self_eq_norm_sq u).symm

theorem ip_comm (u v : L2 μ) : ip u v = ip v u := real_inner_comm _ _

theorem ext_ip {u v : L2 μ} (h : ∀ w, ip w u = ip w v) : u = v := ext_inner_left ℝ h

theorem ip_L_of {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ip (L μ f) (L μ g) = ∫ x, f x * g x ∂μ := by
  rw [ip_def]; apply integral_congr_ae
  filter_upwards [coe_L_of hf, coe_L_of hg] with x h1 h2; rw [h1, h2]

theorem ip_L_left_of {f : X → ℝ} (hf : MemLp f 2 μ) (v : L2 μ) :
    ip (L μ f) v = ∫ x, f x * v x ∂μ := by
  rw [ip_def]; apply integral_congr_ae
  filter_upwards [coe_L_of hf] with x h1; rw [h1]

/-- Koopman operator. -/
def K {φ : Y → X} (hφ : MeasurePreserving φ ν μ) : L2 μ →L[ℝ] L2 ν :=
  (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).toContinuousLinearMap

theorem coe_K {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (u : L2 μ) :
    (K hφ u : Y → ℝ) =ᵐ[ν] fun y => u (φ y) := Lp.coeFn_compMeasurePreserving u hφ

@[simp] theorem norm_K {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (u : L2 μ) :
    ‖K hφ u‖ = ‖u‖ := Lp.norm_compMeasurePreserving u hφ

@[simp] theorem ip_K {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (u v : L2 μ) :
    ip (K hφ u) (K hφ v) = ip u v := (Lp.compMeasurePreservingₗᵢ ℝ φ hφ).inner_map_map u v

theorem norm_K_le {φ : Y → X} (hφ : MeasurePreserving φ ν μ) : ‖K hφ‖ ≤ 1 :=
  (K hφ).opNorm_le_bound zero_le_one fun u => by simp

theorem K_L_of {φ : Y → X} (hφ : MeasurePreserving φ ν μ) {f : X → ℝ} (hf : MemLp f 2 μ) :
    K hφ (L μ f) = L ν (fun y => f (φ y)) := by
  apply Lp.ext
  filter_upwards [coe_K hφ (L μ f), hφ.quasiMeasurePreserving.ae_eq_comp (coe_L_of hf),
    coe_L_of (f := fun y => f (φ y)) (hf.comp_measurePreserving hφ)] with y h1 h2 h3
  rw [h1, h3]; exact h2

theorem K_K {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {φ : Y → X} {ψ : Z → Y}
    (hφ : MeasurePreserving φ ν μ) (hψ : MeasurePreserving ψ ρ ν) (u : L2 μ) :
    K hψ (K hφ u) = K (hφ.comp hψ) u := (Lp.compMeasurePreserving_comp_apply u hφ hψ).symm

theorem K_congr {φ ψ : Y → X} (hφ : MeasurePreserving φ ν μ) (hψ : MeasurePreserving ψ ν μ)
    (h : ∀ y, φ y = ψ y) (u : L2 μ) : K hφ u = K hψ u := by
  obtain rfl : φ = ψ := funext h; rfl

theorem K_id (u : L2 μ) : K (MeasurePreserving.id μ) u = u :=
  Lp.compMeasurePreserving_id_apply u

theorem K_iterate {T : X → X} (hT : MeasurePreserving T μ μ) (n : ℕ) (u : L2 μ) :
    (K hT)^[n] u = K (hT.iterate n) u := by
  induction n with
  | zero => exact (K_id u).symm
  | succ n ih => rw [Function.iterate_succ_apply', ih, K_K]; rfl

theorem integral_comp {φ : Y → X} (hφ : MeasurePreserving φ ν μ) {f : X → ℝ}
    (hf : Measurable f) : ∫ y, f (φ y) ∂ν = ∫ x, f x ∂μ := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable]

/-! ### Projections -/

/-- Orthogonal projection onto the closure of a subspace. -/
def pr (S : Submodule ℝ (L2 μ)) : L2 μ →L[ℝ] L2 μ := S.topologicalClosure.starProjection

theorem pr_mem (S : Submodule ℝ (L2 μ)) (u : L2 μ) : pr S u ∈ S.topologicalClosure :=
  Submodule.starProjection_apply_mem _ _

theorem pr_mem' {S : Submodule ℝ (L2 μ)} (hS : IsClosed (S : Set (L2 μ))) (u : L2 μ) :
    pr S u ∈ S := by
  have := pr_mem S u; rwa [hS.submodule_topologicalClosure_eq] at this

theorem ip_sub_pr {S : Submodule ℝ (L2 μ)} (u : L2 μ) {w : L2 μ} (hw : w ∈ S) :
    ip (u - pr S u) w = 0 :=
  Submodule.starProjection_inner_eq_zero u w (S.le_topologicalClosure hw)

theorem ip_pr_left {S : Submodule ℝ (L2 μ)} (u : L2 μ) {w : L2 μ} (hw : w ∈ S) :
    ip (pr S u) w = ip u w := by
  have := ip_sub_pr u hw; unfold ip at *; rw [inner_sub_left] at this; linarith

theorem ip_pr_right {S : Submodule ℝ (L2 μ)} (u : L2 μ) {w : L2 μ} (hw : w ∈ S) :
    ip w (pr S u) = ip w u := by rw [ip_comm, ip_pr_left u hw, ip_comm]

theorem ip_pr_comm (S : Submodule ℝ (L2 μ)) (u v : L2 μ) : ip (pr S u) v = ip u (pr S v) :=
  Submodule.inner_starProjection_left_eq_right _ u v

theorem pr_self {S : Submodule ℝ (L2 μ)} {u : L2 μ} (hu : u ∈ S) : pr S u = u :=
  Submodule.starProjection_eq_self_iff.2 (S.le_topologicalClosure hu)

theorem pr_eq {S : Submodule ℝ (L2 μ)} {u v : L2 μ} (hv : v ∈ S)
    (h : ∀ w ∈ S, ip (u - v) w = 0) : pr S u = v := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (S.le_topologicalClosure hv)
  intro w hw
  have hc : IsClosed {w : L2 μ | ip (u - v) w = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact closure_minimal (fun w hw => h w hw) hc hw

theorem norm_pr_le (S : Submodule ℝ (L2 μ)) (u : L2 μ) : ‖pr S u‖ ≤ ‖u‖ :=
  Submodule.norm_starProjection_apply_le _ u

theorem norm_sub_pr_le {S : Submodule ℝ (L2 μ)} (u : L2 μ) {w : L2 μ} (hw : w ∈ S) :
    ‖u - pr S u‖ ≤ ‖u - w‖ := by
  have h0 := ip_sub_pr u hw
  have h2 : ip (u - pr S u) (pr S u) = 0 :=
    Submodule.starProjection_inner_eq_zero u _ (pr_mem S u)
  have : ‖u - w‖ ^ 2 = ‖u - pr S u‖ ^ 2 + ‖pr S u - w‖ ^ 2 := by
    have e : u - w = (u - pr S u) + (pr S u - w) := by abel
    rw [e, norm_add_sq_real]
    have : inner ℝ (u - pr S u) (pr S u - w) = 0 := by
      unfold ip at h0 h2; rw [inner_sub_right, h0, h2, sub_zero]
    rw [this]; ring
  nlinarith [norm_nonneg (u - w), norm_nonneg (u - pr S u), sq_nonneg ‖pr S u - w‖]

/-! ### Fixed points and the mean ergodic theorem -/

/-- Fixed points of an operator. -/
def fix (U : L2 μ →L[ℝ] L2 μ) : Submodule ℝ (L2 μ) := U.eqLocus (1 : L2 μ →L[ℝ] L2 μ)

@[simp] theorem mem_fix {U : L2 μ →L[ℝ] L2 μ} {u : L2 μ} : u ∈ fix U ↔ U u = u := Iff.rfl

theorem isClosed_fix (U : L2 μ →L[ℝ] L2 μ) : IsClosed (fix U : Set (L2 μ)) :=
  isClosed_eq U.continuous continuous_id

/-- Cesàro mean of an operator. -/
def ces (U : L2 μ →L[ℝ] L2 μ) (N : ℕ) (u : L2 μ) : L2 μ :=
  (N : ℝ)⁻¹ • ∑ n ∈ range N, U^[n] u

theorem tendsto_ces (U : L2 μ →L[ℝ] L2 μ) (hU : ‖U‖ ≤ 1) (u : L2 μ) :
    Tendsto (fun N => ces U N u) atTop (𝓝 (pr (fix U) u)) := by
  have h := U.tendsto_birkhoffAverage_orthogonalProjection hU u
  have e : pr (fix U) u = ((U.eqLocus (1 : L2 μ →L[ℝ] L2 μ)).orthogonalProjectionOnto u : L2 μ) := by
    apply pr_eq (Submodule.coe_mem _)
    intro w hw
    exact Submodule.starProjection_inner_eq_zero u w hw
  rw [e]; exact h

theorem pr_fix_apply {T : X → X} (hT : MeasurePreserving T μ μ) (u : L2 μ) :
    pr (fix (K hT)) (K hT u) = pr (fix (K hT)) u := by
  apply ext_ip; intro w
  rw [← ip_pr_comm, ← ip_pr_comm]
  have hfix : K hT (pr (fix (K hT)) w) = pr (fix (K hT)) w := pr_mem' (isClosed_fix _) w
  conv_lhs => rw [← hfix]
  exact ip_K hT _ _

end

section
variable {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ}

theorem coe_L (hf : Bdd f) : (L μ f : X → ℝ) =ᵐ[μ] f := coe_L_of (hf.memLp μ)

theorem ip_L (hf : Bdd f) (hg : Bdd g) : ip (L μ f) (L μ g) = ∫ x, f x * g x ∂μ :=
  ip_L_of (hf.memLp μ) (hg.memLp μ)

theorem L_add (hf : Bdd f) (hg : Bdd g) : L μ (fun x => f x + g x) = L μ f + L μ g := by
  apply Lp.ext
  filter_upwards [coe_L (μ := μ) (hf.add hg), coe_L hf, coe_L hg, Lp.coeFn_add (L μ f) (L μ g)]
    with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]

theorem L_sub (hf : Bdd f) (hg : Bdd g) : L μ (fun x => f x - g x) = L μ f - L μ g := by
  apply Lp.ext
  filter_upwards [coe_L (μ := μ) (hf.sub hg), coe_L hf, coe_L hg, Lp.coeFn_sub (L μ f) (L μ g)]
    with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3]

theorem L_smul (c : ℝ) (hf : Bdd f) : L μ (fun x => c * f x) = c • L μ f := by
  apply Lp.ext
  filter_upwards [coe_L (μ := μ) (hf.smul c), coe_L hf, Lp.coeFn_smul c (L μ f)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]

theorem L_zero : L μ (fun _ => 0) = 0 := by
  apply Lp.ext
  filter_upwards [coe_L (μ := μ) (Bdd.const 0), Lp.coeFn_zero ℝ 2 μ] with x h1 h2
  rw [h1, h2]; rfl

theorem L_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    L μ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L_zero
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, Bdd (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [L_add (hf i (mem_insert_self _ _)) (Bdd.sum s h'), ih h']

theorem K_L {ν : Measure Y} {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (hf : Bdd f) :
    K hφ (L μ f) = L ν (fun y => f (φ y)) := K_L_of hφ (hf.memLp μ)

theorem norm_sq_L (hf : Bdd f) : ‖L μ f‖ ^ 2 = ∫ x, f x * f x ∂μ := by
  rw [norm_sq, ip_L hf hf]

theorem integral_eq_ip (hf : Bdd f) : ∫ x, f x ∂μ = ip (L μ f) (L μ fun _ => 1) := by
  rw [ip_L hf (Bdd.const 1)]; simp

theorem norm_L_le {C : ℝ} (hf : Bdd f) (hC : ∀ x, |f x| ≤ C) [IsProbabilityMeasure μ] :
    ‖L μ f‖ ≤ |C| := by
  have : ‖L μ f‖ ^ 2 ≤ |C| ^ 2 := by
    rw [norm_sq_L hf, sq_abs]
    calc ∫ x, f x * f x ∂μ ≤ ∫ _, C ^ 2 ∂μ := by
          apply integral_mono ((hf.mul hf).integrable μ) (integrable_const _)
          intro x; have := hC x
          nlinarith [abs_le.1 this, abs_nonneg (f x)]
      _ = C ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 this

end

end

end SparseCorners.Decomp
end


section
/-! More `L²` tools: indicators, multiplication, adjoints, ergodic projections. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Indicator of a set. -/
def ind (s : Set X) : X → ℝ := s.indicator fun _ => (1 : ℝ)

theorem bdd_ind {s : Set X} (hs : MeasurableSet s) : Bdd (ind s) := Bdd.ind hs

theorem ind_apply (s : Set X) (x : X) [Decidable (x ∈ s)] : ind s x = if x ∈ s then 1 else 0 := by
  unfold ind; split_ifs with h <;> simp [h]

theorem integral_ind {μ : Measure X} {s : Set X} (hs : MeasurableSet s) :
    ∫ x, ind s x ∂μ = μ.real s := by
  unfold ind; rw [integral_indicator hs]; simp

theorem ind_mul_ind (s t : Set X) (x : X) : ind s x * ind t x = ind (s ∩ t) x := by
  unfold ind; by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [h, h']

theorem ind_preimage (φ : Y → X) (s : Set X) (y : Y) : ind s (φ y) = ind (φ ⁻¹' s) y := rfl

theorem ind_univ : ind (Set.univ : Set X) = fun _ => 1 := by funext x; simp [ind]

section
variable {μ : Measure X} {ν : Measure Y}

theorem integrable_L2 [IsFiniteMeasure μ] (u : L2 μ) : Integrable u μ :=
  (Lp.memLp u).integrable one_le_two

theorem ip_ind [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) (u : L2 μ) :
    ip (L μ (ind s)) u = ∫ x in s, u x ∂μ := by
  rw [ip_L_left_of ((bdd_ind hs).memLp μ), ← integral_indicator hs]
  congr 1; funext x; unfold ind; by_cases h : x ∈ s <;> simp [h]

theorem eq_zero_of_ind [IsFiniteMeasure μ] {u : L2 μ}
    (h : ∀ s, MeasurableSet s → ip (L μ (ind s)) u = 0) : u = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (integrable_L2 u).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
    rw [← ip_ind hs, h s hs]

theorem ext_ind [IsFiniteMeasure μ] {u v : L2 μ}
    (h : ∀ s, MeasurableSet s → ip (L μ (ind s)) u = ip (L μ (ind s)) v) : u = v := by
  rw [← sub_eq_zero]; apply eq_zero_of_ind; intro s hs
  have := h s hs; unfold ip at *; rw [inner_sub_right, this, sub_self]

/-- Closed subspaces containing all indicators are everything. -/
theorem mem_of_ind [IsFiniteMeasure μ] {S : Submodule ℝ (L2 μ)} (hS : IsClosed (S : Set (L2 μ)))
    (h : ∀ s, MeasurableSet s → L μ (ind s) ∈ S) (u : L2 μ) : u ∈ S := by
  have : u - pr S u = 0 := eq_zero_of_ind fun s hs => by rw [ip_comm]; exact ip_sub_pr u (h s hs)
  rw [sub_eq_zero] at this; rw [this]; exact pr_mem' hS u

theorem eq_of_ind [IsFiniteMeasure μ] (A B : L2 μ →L[ℝ] L2 ν)
    (h : ∀ s, MeasurableSet s → A (L μ (ind s)) = B (L μ (ind s))) (u : L2 μ) : A u = B u :=
  mem_of_ind (S := A.eqLocus B) (isClosed_eq A.continuous B.continuous) h u

theorem ip_eq_of_ind [IsFiniteMeasure μ] (A B : L2 μ →L[ℝ] ℝ)
    (h : ∀ s, MeasurableSet s → A (L μ (ind s)) = B (L μ (ind s))) (u : L2 μ) : A u = B u :=
  mem_of_ind (S := A.eqLocus B) (isClosed_eq A.continuous B.continuous) h u

/-- The functional `v ↦ ⟨w, A v⟩`. -/
def fn (w : L2 ν) (A : L2 μ →L[ℝ] L2 ν) : L2 μ →L[ℝ] ℝ := (innerSL ℝ w).comp A

@[simp] theorem fn_apply (w : L2 ν) (A : L2 μ →L[ℝ] L2 ν) (v : L2 μ) : fn w A v = ip w (A v) := rfl

theorem continuous_ip_right (w : L2 μ) : Continuous fun v : L2 μ => ip w v :=
  continuous_const.inner continuous_id

theorem tendsto_ip {ι : Type*} {l : Filter ι} (w : L2 μ) {v : ι → L2 μ} {v₀ : L2 μ}
    (h : Tendsto v l (𝓝 v₀)) : Tendsto (fun i => ip w (v i)) l (𝓝 (ip w v₀)) :=
  ((continuous_ip_right w).tendsto _).comp h

/-! ### Multiplication by a bounded function -/

theorem memLp_mul {f : X → ℝ} (hf : Bdd f) (u : L2 μ) : MemLp (fun x => f x * u x) 2 μ := by
  obtain ⟨C, hC⟩ := hf.2
  refine ((Lp.memLp u).const_mul C).of_le (hf.1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (abs_nonneg _)

theorem coe_mulL {f : X → ℝ} (hf : Bdd f) (u : L2 μ) :
    (L μ (fun x => f x * u x) : X → ℝ) =ᵐ[μ] fun x => f x * u x := coe_L_of (memLp_mul hf u)

/-- Multiplication by a bounded function. -/
def mulOp {f : X → ℝ} (hf : Bdd f) : L2 μ →L[ℝ] L2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => L μ fun x => f x * u x
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [coe_mulL hf (u + v), coe_mulL hf u, coe_mulL hf v, Lp.coeFn_add u v,
          Lp.coeFn_add (L μ fun x => f x * u x) (L μ fun x => f x * v x)] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [coe_mulL hf (c • u), coe_mulL hf u, Lp.coeFn_smul c u,
          Lp.coeFn_smul c (L μ fun x => f x * u x)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    hf.2.choose fun u => Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [coe_mulL hf u] with x h
      change ‖(L μ fun x => f x * u x) x‖ ≤ _
      rw [h, norm_mul]; exact mul_le_mul_of_nonneg_right (hf.2.choose_spec x) (norm_nonneg _))

theorem coe_mulOp {f : X → ℝ} (hf : Bdd f) (u : L2 μ) :
    (mulOp hf u : X → ℝ) =ᵐ[μ] fun x => f x * u x := coe_mulL hf u

theorem mulOp_L [IsFiniteMeasure μ] {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    mulOp hf (L μ g) = L μ fun x => f x * g x := by
  apply Lp.ext
  filter_upwards [coe_mulOp hf (L μ g), coe_L hg, coe_L (hf.mul hg)] with x h1 h2 h3
  rw [h1, h2, h3]

theorem ip_mulOp {f : X → ℝ} (hf : Bdd f) (u v : L2 μ) : ip (mulOp hf u) v = ip u (mulOp hf v) := by
  rw [ip_def, ip_def]; apply integral_congr_ae
  filter_upwards [coe_mulOp hf u, coe_mulOp hf v] with x h1 h2; rw [h1, h2]; ring

theorem K_mulOp {φ : Y → X} (hφ : MeasurePreserving φ ν μ) {f : X → ℝ} (hf : Bdd f) (u : L2 μ) :
    K hφ (mulOp hf u) = mulOp (hf.comp hφ.measurable) (K hφ u) := by
  apply Lp.ext
  filter_upwards [coe_K hφ (mulOp hf u), hφ.quasiMeasurePreserving.ae_eq_comp (coe_mulOp hf u),
    coe_mulOp (hf.comp hφ.measurable) (K hφ u), coe_K hφ u] with y h1 h2 h3 h4
  rw [h1, h3, h4]; exact h2

theorem mulOp_congr {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) (h : f =ᵐ[μ] g) (u : L2 μ) :
    mulOp hf u = mulOp hg u := by
  apply Lp.ext
  filter_upwards [coe_mulOp hf u, coe_mulOp hg u, h] with x h1 h2 h3; rw [h1, h2, h3]

/-! ### Adjoint of a Koopman operator -/

def adj {φ : Y → X} (hφ : MeasurePreserving φ ν μ) : L2 ν →L[ℝ] L2 μ :=
  ContinuousLinearMap.adjoint (K hφ)

theorem ip_adj {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (u : L2 ν) (v : L2 μ) :
    ip (adj hφ u) v = ip u (K hφ v) := ContinuousLinearMap.adjoint_inner_left _ _ _

theorem ip_adj' {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (u : L2 ν) (v : L2 μ) :
    ip v (adj hφ u) = ip (K hφ v) u := ContinuousLinearMap.adjoint_inner_right _ _ _

theorem adj_K {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (v : L2 μ) : adj hφ (K hφ v) = v :=
  ext_ip fun w => by rw [ip_adj', ip_K]

theorem K_inj {φ : Y → X} (hφ : MeasurePreserving φ ν μ) {u v : L2 μ} (h : K hφ u = K hφ v) :
    u = v := by rw [← adj_K hφ u, h, adj_K]

/-! ### Ergodic projection -/

/-- Projection onto the functions fixed by `T`. -/
def P {T : X → X} (hT : MeasurePreserving T μ μ) : L2 μ →L[ℝ] L2 μ := pr (fix (K hT))

variable {T : X → X} (hT : MeasurePreserving T μ μ)

theorem tendsto_P (u : L2 μ) : Tendsto (fun N => ces (K hT) N u) atTop (𝓝 (P hT u)) :=
  tendsto_ces _ (norm_K_le hT) u

theorem K_P (u : L2 μ) : K hT (P hT u) = P hT u := pr_mem' (isClosed_fix _) u

theorem P_K (u : L2 μ) : P hT (K hT u) = P hT u := pr_fix_apply hT u

theorem P_self {u : L2 μ} (h : K hT u = u) : P hT u = u := pr_self h

theorem P_P (u : L2 μ) : P hT (P hT u) = P hT u := P_self hT (K_P hT u)

theorem ip_P (u v : L2 μ) : ip (P hT u) v = ip u (P hT v) := ip_pr_comm _ u v

theorem ip_P_left {u : L2 μ} (h : K hT u = u) (v : L2 μ) : ip u (P hT v) = ip u v :=
  ip_pr_right v h

theorem K_iterate_fix {u : L2 μ} (h : K hT u = u) (n : ℕ) : (K hT)^[n] u = u :=
  Function.iterate_fixed h n

theorem P_iterate (n : ℕ) (u : L2 μ) : P hT ((K hT)^[n] u) = P hT u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', P_K, ih]

/-- An operator intertwining two Koopman operators intertwines their ergodic projections. -/
theorem intertwine_P {T' : Y → Y} (hT' : MeasurePreserving T' ν ν) (A : L2 μ →L[ℝ] L2 ν)
    (h : ∀ u, A (K hT u) = K hT' (A u)) (u : L2 μ) : A (P hT u) = P hT' (A u) := by
  have hi : ∀ n, A ((K hT)^[n] u) = (K hT')^[n] (A u) := fun n =>
    Function.Semiconj.iterate_right h n u
  refine tendsto_nhds_unique ((A.continuous.tendsto _).comp (tendsto_P hT u)) ?_
  refine (tendsto_P hT' (A u)).congr fun N => ?_
  simp [ces, hi]

theorem P_mem {S : Submodule ℝ (L2 μ)} (hS : IsClosed (S : Set (L2 μ)))
    (h : ∀ u ∈ S, K hT u ∈ S) {u : L2 μ} (hu : u ∈ S) : P hT u ∈ S := by
  have hi : ∀ n, (K hT)^[n] u ∈ S := fun n => by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply']; exact h _ ih
  exact hS.mem_of_tendsto (tendsto_P hT u)
    (Eventually.of_forall fun N => S.smul_mem _ (S.sum_mem fun n _ => hi n))

theorem ip_ces (w u : L2 μ) (N : ℕ) :
    ip w (ces (K hT) N u) = (N : ℝ)⁻¹ * ∑ n ∈ range N, ip w ((K hT)^[n] u) := by
  unfold ip ces; rw [real_inner_smul_right, inner_sum]

theorem mem_fix_iff {u : L2 μ} : K hT u = u ↔ ∀ᵐ x ∂μ, u (T x) = u x := by
  constructor
  · intro h; have := coe_K hT u; rw [h] at this; exact this.symm
  · intro h; exact Lp.ext ((coe_K hT u).trans h)

theorem K_L_eq_iff [IsFiniteMeasure μ] {f : X → ℝ} (hf : Bdd f) :
    K hT (L μ f) = L μ f ↔ ∀ᵐ x ∂μ, f (T x) = f x := by
  rw [K_L hT hf]
  constructor
  · intro h
    have := coe_L (μ := μ) (hf.comp hT.measurable)
    rw [h] at this; exact this.symm.trans (coe_L hf)
  · exact L_congr

end

end

end SparseCorners.Decomp
end


section
/-! Closures of algebras of bounded functions in `L²` and boundedness of projections. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- An algebra of bounded functions. -/
structure Alg (A : Submodule ℝ (X → ℝ)) : Prop where
  bdd : ∀ f ∈ A, Bdd f
  one : (fun _ => (1 : ℝ)) ∈ A
  mul : ∀ f ∈ A, ∀ g ∈ A, (fun x => f x * g x) ∈ A

theorem Alg.const {A : Submodule ℝ (X → ℝ)} (hA : Alg A) (c : ℝ) : (fun _ => c) ∈ A := by
  convert A.smul_mem c hA.one using 1; funext x; simp

theorem Alg.poly {A : Submodule ℝ (X → ℝ)} (hA : Alg A) {f : X → ℝ} (hf : f ∈ A)
    (p : Polynomial ℝ) : (fun x => p.eval (f x)) ∈ A := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hA.const a
  | add p q hp hq => simp only [Polynomial.eval_add]; exact A.add_mem hp hq
  | monomial n a ih =>
    convert hA.mul _ ih _ hf using 1; funext x; simp; ring

/-- The image of an algebra in `L²`. -/
def img (μ : Measure X) [IsFiniteMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A) :
    Submodule ℝ (L2 μ) where
  carrier := {u | ∃ f ∈ A, L μ f = u}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, A.add_mem hf hg, L_add (hA.bdd f hf) (hA.bdd g hg)⟩
  zero_mem' := ⟨_, A.zero_mem, L_zero⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨_, A.smul_mem c hf, L_smul c (hA.bdd f hf)⟩

/-- Its closure. -/
def cl (μ : Measure X) [IsFiniteMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A) :
    Submodule ℝ (L2 μ) := (img μ hA).topologicalClosure

theorem isClosed_cl [IsFiniteMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A) :
    IsClosed (cl μ hA : Set (L2 μ)) := Submodule.isClosed_topologicalClosure _

theorem L_mem_cl [IsFiniteMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A) {f : X → ℝ}
    (hf : f ∈ A) : L μ f ∈ cl μ hA := Submodule.le_topologicalClosure _ ⟨f, hf, rfl⟩

theorem cl_induction [IsFiniteMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A)
    {p : L2 μ → Prop} (hp : IsClosed {u | p u}) (h : ∀ f ∈ A, p (L μ f)) {u : L2 μ}
    (hu : u ∈ cl μ hA) : p u :=
  closure_minimal (t := {u | p u}) (by rintro _ ⟨f, hf, rfl⟩; exact h f hf) hp hu

theorem exists_near [IsFiniteMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A) {u : L2 μ}
    (hu : u ∈ cl μ hA) {ε : ℝ} (hε : 0 < ε) : ∃ f ∈ A, ‖u - L μ f‖ < ε := by
  obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := Metric.mem_closure_iff.1 hu ε hε
  exact ⟨f, hf, by rwa [← dist_eq_norm]⟩

/-! ### Clamping -/

def clamp (C t : ℝ) : ℝ := max (-C) (min C t)

theorem abs_clamp_le {C : ℝ} (hC : 0 ≤ C) (t : ℝ) : |clamp C t| ≤ C :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clamp_zero {C : ℝ} (hC : 0 ≤ C) : clamp C 0 = 0 := by
  unfold clamp; rw [min_eq_right hC, max_eq_right (by linarith)]

theorem clamp_lip (C : ℝ) : LipschitzWith 1 (clamp C) :=
  (LipschitzWith.id.const_min C).const_max (-C)

theorem clamp_ineq {C a : ℝ} (ha : |a| ≤ C) (b : ℝ) :
    (a - clamp C b) ^ 2 + (b - clamp C b) ^ 2 ≤ (a - b) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  unfold clamp
  rcases le_total b C with h | h
  · rw [min_eq_right h]
    rcases le_total b (-C) with h' | h'
    · rw [max_eq_left h']; nlinarith
    · rw [max_eq_right h']; simp
  · rw [min_eq_left h, max_eq_right (by linarith)]; nlinarith

def clampL {C : ℝ} (hC : 0 ≤ C) (u : L2 μ) : L2 μ := (clamp_lip C).compLp (clamp_zero hC) u

theorem coe_clampL {C : ℝ} (hC : 0 ≤ C) (u : L2 μ) :
    (clampL hC u : X → ℝ) =ᵐ[μ] fun x => clamp C (u x) := (clamp_lip C).coeFn_compLp _ u

theorem continuous_clampL {C : ℝ} (hC : 0 ≤ C) : Continuous (clampL (μ := μ) hC) :=
  (clamp_lip C).continuous_compLp (clamp_zero hC)

theorem bdd_clamp {C : ℝ} (hC : 0 ≤ C) {f : X → ℝ} (hf : Measurable f) :
    Bdd fun x => clamp C (f x) :=
  ⟨(clamp_lip C).continuous.measurable.comp hf, C, fun x => abs_clamp_le hC _⟩

theorem clampL_L [IsFiniteMeasure μ] {C : ℝ} (hC : 0 ≤ C) {f : X → ℝ} (hf : Bdd f) :
    clampL hC (L μ f) = L μ fun x => clamp C (f x) := by
  apply Lp.ext
  filter_upwards [coe_clampL hC (L μ f), coe_L hf, coe_L (bdd_clamp hC hf.1)] with x h1 h2 h3
  rw [h1, h2, h3]

theorem K_clampL {C : ℝ} (hC : 0 ≤ C) {φ : Y → X} (hφ : MeasurePreserving φ ν μ) (u : L2 μ) :
    K hφ (clampL hC u) = clampL hC (K hφ u) := by
  apply Lp.ext
  filter_upwards [coe_K hφ (clampL hC u), hφ.quasiMeasurePreserving.ae_eq_comp (coe_clampL hC u),
    coe_clampL hC (K hφ u), coe_K hφ u] with y h1 h2 h3 h4
  rw [h1, h3, h4]; exact h2

theorem clampL_mem_cl [IsProbabilityMeasure μ] {A : Submodule ℝ (X → ℝ)} (hA : Alg A) {C : ℝ}
    (hC : 0 ≤ C) {u : L2 μ} (hu : u ∈ cl μ hA) : clampL hC u ∈ cl μ hA := by
  refine cl_induction hA (p := fun u => clampL hC u ∈ cl μ hA)
    ((isClosed_cl hA).preimage (continuous_clampL hC)) (fun f hf => ?_) hu
  have hfb := hA.bdd f hf
  obtain ⟨M, hM⟩ := hfb.2
  rw [clampL_L hC hfb, ← SetLike.mem_coe, ← (isClosed_cl hA).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-|M|) |M| (clamp C)
    (clamp_lip C).continuous.continuousOn (ε / 2) (by positivity)
  have hpa := hA.poly hf p
  have hpb := hA.bdd _ hpa
  refine ⟨_, L_mem_cl hA hpa, ?_⟩
  rw [dist_eq_norm, ← L_sub (bdd_clamp hC hfb.1) hpb]
  have := norm_L_le (μ := μ) (C := ε / 2) ((bdd_clamp hC hfb.1).sub hpb) fun x => by
    rw [abs_sub_comm]
    exact (hp _ (abs_le.1 ((hM x).trans (le_abs_self M)))).le
  rw [abs_of_pos (by positivity)] at this
  linarith

theorem norm_sq_sub (u v : L2 μ) : ‖u - v‖ ^ 2 = ∫ x, (u x - v x) ^ 2 ∂μ := by
  rw [norm_sq, ip_def]; apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x h; rw [h, Pi.sub_apply, sq]

theorem integrable_sq_sub (u v : L2 μ) : Integrable (fun x => (u x - v x) ^ 2) μ :=
  ((Lp.memLp u).sub (Lp.memLp v)).integrable_sq

/-- The projection of a bounded function onto a clamp-closed subspace is bounded. -/
theorem exists_bdd_pr [IsFiniteMeasure μ] {W : Submodule ℝ (L2 μ)} {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ u ∈ W.topologicalClosure, clampL hC u ∈ W) {f : X → ℝ} (hf : Bdd f)
    (hfC : ∀ x, |f x| ≤ C) : ∃ g, Bdd g ∧ L μ g = pr W (L μ f) := by
  set w := pr W (L μ f)
  set c := clampL hC w
  have h1 := norm_sub_pr_le (L μ f) (hW w (pr_mem W _))
  have h2 : ‖L μ f - c‖ ^ 2 + ‖w - c‖ ^ 2 ≤ ‖L μ f - w‖ ^ 2 := by
    rw [norm_sq_sub, norm_sq_sub, norm_sq_sub,
      ← integral_add (integrable_sq_sub _ _) (integrable_sq_sub _ _)]
    refine integral_mono_ae ((integrable_sq_sub _ _).add (integrable_sq_sub _ _))
      (integrable_sq_sub _ _) ?_
    filter_upwards [coe_L (μ := μ) hf, coe_clampL hC w] with x e1 e2
    change (_ - (clampL hC w) x) ^ 2 + (_ - (clampL hC w) x) ^ 2 ≤ _
    rw [e1, e2]; exact clamp_ineq (hfC x) _
  have h3 : ‖L μ f - w‖ ^ 2 ≤ ‖L μ f - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 : w = c := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    nlinarith [norm_nonneg (w - c)]
  refine ⟨_, bdd_clamp hC (Lp.stronglyMeasurable w).measurable, ?_⟩
  change L μ (fun x => clamp C (w x)) = w
  conv_rhs => rw [h4]
  exact Lp.ext ((coe_L (bdd_clamp hC (Lp.stronglyMeasurable w).measurable)).trans
    (coe_clampL hC w).symm)

end

end SparseCorners.Decomp
end


section
/-! The relatively independent self-joining over the invariant σ-algebra of `T`. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset ProbabilityTheory

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {T : X → X}

/-- The ergodic projection is conditional expectation given the invariant σ-algebra. -/
theorem P_ae_eq_condExp (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Bdd f) :
    (P hT (L μ f) : X → ℝ) =ᵐ[μ] μ[f | MeasurableSpace.invariants T] := by
  set u := P hT (L μ f)
  have hu : ∀ᵐ x ∂μ, u (T x) = u x := (mem_fix_iff hT).1 (K_P hT _)
  let g : X → ℝ := fun x => limsup (fun n : ℕ => u (T^[n] x)) atTop
  have hinv : ∀ x, g (T x) = g x := fun x => by
    simp only [g, ← Function.iterate_succ_apply]
    exact limsup_nat_add (fun n : ℕ => u (T^[n] x)) 1
  have hg : Measurable[MeasurableSpace.invariants T] g :=
    MeasurableSpace.measurable_invariants_dom.2
      ⟨Measurable.limsup fun n => (Lp.stronglyMeasurable u).measurable.comp (hT.measurable.iterate n),
        fun s _ => by ext x; simp [hinv]⟩
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, u (T^[n] x) = u x := by
    have h1 : ∀ᵐ x ∂μ, ∀ n : ℕ, u (T (T^[n] x)) = u (T^[n] x) :=
      ae_all_iff.2 fun n => (hT.iterate n).quasiMeasurePreserving.ae hu
    filter_upwards [h1] with x hx n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hx n, ih]
  have hug : (u : X → ℝ) =ᵐ[μ] g := by
    filter_upwards [hall] with x hx
    simp only [g, hx, limsup_const]
  refine ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T)
    (hf.integrable μ) (fun s _ _ => (integrable_L2 u).integrableOn) (fun s hs _ => ?_)
    ⟨g, hg.stronglyMeasurable, hug⟩
  obtain ⟨hs, hTs⟩ := MeasurableSpace.measurableSet_invariants.1 hs
  have hfix : K hT (L μ (ind s)) = L μ (ind s) := by
    rw [K_L hT (bdd_ind hs)]
    simp only [ind_preimage, hTs]
  rw [← ip_ind hs, ip_P_left hT hfix, ip_ind hs]
  exact setIntegral_congr_ae hs ((coe_L hf).mono fun x hx _ => hx)

variable (μ T) in
/-- The conditional kernel given the invariants of `T`. -/
def ker : Kernel X X :=
  (condExpKernel μ (MeasurableSpace.invariants T)).comap id
    (measurable_id'' (MeasurableSpace.invariants_le T))

instance : IsMarkovKernel (ker μ T) := by unfold ker; infer_instance

variable (μ T) in
/-- The relatively independent joining. -/
def join : Measure (X × X) := μ ⊗ₘ ker μ T

instance : IsProbabilityMeasure (join μ T) := by unfold join; infer_instance

variable (hT : MeasurePreserving T μ μ)

theorem integral_join {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    ∫ z, f z.1 * g z.2 ∂join μ T = ip (L μ f) (P hT (L μ g)) := by
  have hi := ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).integrable (join μ T)
  unfold join at hi ⊢
  rw [Measure.integral_compProd hi, ip_L_left_of (hf.memLp μ)]
  apply integral_congr_ae
  filter_upwards [P_ae_eq_condExp hT hg, condExp_ae_eq_integral_condExpKernel
    (MeasurableSpace.invariants_le T) (hg.integrable μ)] with x h1 h2
  rw [h1, h2, integral_const_mul]; rfl

theorem bdd_prod {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd fun z : X × X => f z.1 * g z.2 :=
  (hf.comp measurable_fst).mul (hg.comp measurable_snd)

theorem ind_prod (s t : Set X) : ind (s ×ˢ t) = fun z => ind s z.1 * ind t z.2 := by
  funext z; unfold ind; by_cases h : z.1 ∈ s <;> by_cases h' : z.2 ∈ t <;> simp [h, h']

theorem measure_eq_of_ind {Y : Type*} [MeasurableSpace Y] {ν ν' : Measure Y}
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {s : Set Y} (hs : MeasurableSet s)
    (h : ∫ x, ind s x ∂ν = ∫ x, ind s x ∂ν') : ν s = ν' s := by
  rw [integral_ind hs, integral_ind hs] at h
  exact (measureReal_eq_measureReal_iff).1 h

omit [StandardBorelSpace X] in
theorem eq_zero_of_rect {Y : Type} [MeasurableSpace Y] {ν : Measure (X × Y)} [IsFiniteMeasure ν]
    {F : L2 ν} (h : ∀ s t, MeasurableSet s → MeasurableSet t → ∫ z in s ×ˢ t, F z ∂ν = 0) :
    F = 0 := by
  have hF := integrable_L2 F
  have hu : ∫ z, F z ∂ν = 0 := by simpa using h _ _ .univ .univ
  refine eq_zero_of_ind fun s hs => ?_
  rw [ip_ind hs]
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs => obtain ⟨s, hs, t, ht, rfl⟩ := hs; exact h s t hs ht
  | compl t ht ih => rw [setIntegral_compl ht hF, hu, ih, sub_zero]
  | iUnion f hd hf ih => rw [integral_iUnion hf hd hF.integrableOn]; simp [ih]

include hT

theorem mp_fst : MeasurePreserving Prod.fst (join μ T) μ := by
  refine ⟨measurable_fst, ?_⟩
  have : IsFiniteMeasure ((join μ T).map Prod.fst) := inferInstance
  ext s hs
  apply measure_eq_of_ind hs
  rw [integral_map measurable_fst.aemeasurable (bdd_ind hs).1.aestronglyMeasurable,
    integral_eq_ip (bdd_ind hs)]
  have := integral_join hT (bdd_ind hs) (Bdd.const 1)
  simp only [mul_one] at this
  rw [this, P_self hT (K_L hT (Bdd.const 1))]

theorem mp_snd : MeasurePreserving Prod.snd (join μ T) μ := by
  refine ⟨measurable_snd, ?_⟩
  ext s hs
  apply measure_eq_of_ind hs
  rw [integral_map measurable_snd.aemeasurable (bdd_ind hs).1.aestronglyMeasurable,
    integral_eq_ip (bdd_ind hs), ip_comm]
  have := integral_join hT (Bdd.const 1) (bdd_ind hs)
  simp only [one_mul] at this
  rw [this, ip_P_left hT (K_L hT (Bdd.const 1))]

theorem ip_join (u v : L2 μ) : ip (K (mp_fst hT) u) (K (mp_snd hT) v) = ip u (P hT v) := by
  have key : ∀ u : L2 μ, (∀ g, Bdd g → ip (K (mp_fst hT) u) (K (mp_snd hT) (L μ g)) =
      ip u (P hT (L μ g))) → ip (K (mp_fst hT) u) (K (mp_snd hT) v) = ip u (P hT v) := by
    intro u h
    exact ip_eq_of_ind (fn (K (mp_fst hT) u) (K (mp_snd hT))) (fn u (P hT))
      (fun s hs => h _ (bdd_ind hs)) v
  apply key; intro g hg
  rw [ip_comm, ip_comm u]
  refine ip_eq_of_ind (fn (K (mp_snd hT) (L μ g)) (K (mp_fst hT)))
    (fn (P hT (L μ g)) (ContinuousLinearMap.id ℝ _)) (fun s hs => ?_) u
  simp only [fn_apply, ContinuousLinearMap.id_apply]
  rw [ip_comm, ip_comm (P hT _), ← integral_join hT (bdd_ind hs) hg, K_L _ (bdd_ind hs), K_L _ hg,
    ip_L ((bdd_ind hs).comp measurable_fst) (hg.comp measurable_snd)]

/-- A product map preserving the pairing preserves the joining. -/
theorem mp_join {A B : X → X} (hA : MeasurePreserving A μ μ) (hB : MeasurePreserving B μ μ)
    (h : ∀ u v, ip (K hA u) (P hT (K hB v)) = ip u (P hT v)) :
    MeasurePreserving (Prod.map A B) (join μ T) (join μ T) := by
  have hm : Measurable (Prod.map A B) := hA.measurable.prodMap hB.measurable
  refine ⟨hm, Measure.ext_prod fun {s t} hs ht => measure_eq_of_ind (hs.prod ht) ?_⟩
  rw [integral_map hm.aemeasurable (bdd_ind (hs.prod ht)).1.aestronglyMeasurable, ind_prod]
  change ∫ z, ind s (A z.1) * ind t (B z.2) ∂join μ T = _
  rw [integral_join hT ((bdd_ind hs).comp hA.measurable) ((bdd_ind ht).comp hB.measurable),
    integral_join hT (bdd_ind hs) (bdd_ind ht), ← K_L hA (bdd_ind hs), ← K_L hB (bdd_ind ht), h]

theorem mp_join_diag {A : X → X} (hA : MeasurePreserving A μ μ) (h : ∀ x, A (T x) = T (A x)) :
    MeasurePreserving (Prod.map A A) (join μ T) (join μ T) := by
  refine mp_join hT hA hA fun u v => ?_
  rw [← intertwine_P hT hT (K hA) (fun w => by rw [K_K, K_K]; exact K_congr _ _ (fun x => (h x).symm) w), ip_K]

theorem mp_join_right {A B : X → X} (hA : MeasurePreserving A μ μ) (hB : MeasurePreserving B μ μ)
    (h : ∀ x, A (T x) = T (A x)) (hB' : ∀ v, P hT (K hB v) = P hT (K hA v)) :
    MeasurePreserving (Prod.map A B) (join μ T) (join μ T) := by
  refine mp_join hT hA hB fun u v => ?_
  rw [hB', ← intertwine_P hT hT (K hA) (fun w => by rw [K_K, K_K]; exact K_congr _ _ (fun x => (h x).symm) w), ip_K]

theorem snd_eq_fst {w : L2 μ} (hw : K hT w = w) : K (mp_snd hT) w = K (mp_fst hT) w := by
  have : ‖K (mp_fst hT) w - K (mp_snd hT) w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_K, norm_K]
    have := ip_join hT w w
    unfold ip at this; rw [this, P_self hT hw, real_inner_self_eq_norm_sq]; ring
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))).symm

/-- Host's Lemma 3: a function on the joining fixed by `id × T` depends on the first
coordinate only. -/
theorem exists_fst (hR : MeasurePreserving (Prod.map id T) (join μ T) (join μ T))
    {F : L2 (join μ T)} (hF : K hR F = F) : ∃ w, K (mp_fst hT) w = F := by
  refine ⟨adj (mp_fst hT) F, ?_⟩
  have hfst : ∀ w, K hR (K (mp_fst hT) w) = K (mp_fst hT) w := fun w => by
    rw [K_K]
  have hsnd : ∀ w, K hR (K (mp_snd hT) w) = K (mp_snd hT) (K hT w) := fun w => by
    rw [K_K, K_K]
  rw [eq_comm, ← sub_eq_zero]
  set D := F - K (mp_fst hT) (adj (mp_fst hT) F)
  have hD : K hR D = D := by simp only [D, map_sub, hF, hfst]
  have hD0 : ∀ w, ip D (K (mp_fst hT) w) = 0 := fun w => by
    simp only [D]; unfold ip; rw [inner_sub_left]
    change ip F _ - ip _ _ = 0
    rw [ip_K, ip_adj, sub_self]
  refine eq_zero_of_rect fun s t hs ht => ?_
  rw [← ip_ind (hs.prod ht), ip_comm]
  have h1 := (bdd_ind hs).comp (measurable_fst (β := X))
  let A := (mulOp h1).comp (K (mp_snd hT))
  have hA : ∀ w, K hR (A w) = A (K hT w) := fun w => by
    simp only [A, ContinuousLinearMap.comp_apply]
    rw [K_mulOp, hsnd]
  have e : L (join μ T) (ind (s ×ˢ t)) = A (L μ (ind t)) := by
    simp only [A, ContinuousLinearMap.comp_apply]
    rw [K_L _ (bdd_ind ht), mulOp_L _ ((bdd_ind ht).comp measurable_snd), ind_prod]
  rw [e, ← ip_P_left hR hD, ← intertwine_P hT hR A fun w => (hA w).symm]
  simp only [A, ContinuousLinearMap.comp_apply]
  rw [snd_eq_fst hT (K_P hT _), ← K_mulOp _ (bdd_ind hs), hD0]

end

end SparseCorners.Decomp
end

end
