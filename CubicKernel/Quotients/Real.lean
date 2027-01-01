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

public import CubicKernel.Base
public import CubicKernel.Quotients.Core
public import CubicKernel.Quotients.Short
public import CubicKernel.Group.SL3

@[expose] public section

/-! # The real points of D in lattice coordinates -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.MPf

noncomputable section

open CubicKernel.Defs CubicKernel.Arith TensorProduct

abbrev V9 := Fin 9 → ℝ

variable (Z : Setup)

/-- A real splitting. -/
def ψR : ℝ ⊗[ℚ] Z.D ≃ₐ[ℝ] M3 ℝ := (nonempty_real_split Z.rank).some

/-- The embedding into real matrices. -/
def toR : Z.D →ₐ[ℚ] M3 ℝ :=
  ((ψR Z).toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight

/-- Lattice coordinates on real matrices. -/
def cR : M3 ℝ ≃ₗ[ℝ] V9 := (ψR Z).toLinearEquiv.symm.trans ((ob Z).baseChange ℝ).equivFun

variable {Z}

theorem cR_toR (x : Z.D) (i : Fin 9) : cR Z (toR Z x) i = cr i x := by
  simp [cR, toR]

theorem cR_lat (w : Fin 9 → ℤ) : cR Z (toR Z (lat Z w)) = castV w := by
  ext i; rw [cR_toR, cr, repr_lat]; simp [castV]

/-- Size of a real matrix. -/
def sz (Z : Setup) (A : M3 ℝ) : ℝ := ‖cR Z A‖

theorem cont_cR : Continuous (cR Z) := (cR Z).toLinearMap.continuous_of_finiteDimensional

theorem cont_cR' : Continuous (cR Z).symm :=
  (cR Z).symm.toLinearMap.continuous_of_finiteDimensional

theorem bd_sz {W : Type} [NormedAddCommGroup W] (f : M3 ℝ → W) (hf : Continuous f) (C : ℝ) :
    ∃ C', ∀ A, sz Z A ≤ C → ‖f A‖ ≤ C' := by
  obtain ⟨C', h⟩ := (isCompact_closedBall (0 : V9) C).exists_bound_of_continuousOn
    (hf.comp (cont_cR' (Z := Z))).continuousOn
  exact ⟨C', fun A hA ↦ by simpa using h (cR Z A) (mem_closedBall_zero_iff.2 hA)⟩

theorem bd_sz' (f : M3 ℝ → M3 ℝ) (hf : Continuous f) (C : ℝ) :
    ∃ C', ∀ A, sz Z A ≤ C → sz Z (f A) ≤ C' := bd_sz (fun A ↦ cR Z (f A)) (cont_cR.comp hf) C

theorem bd_mul (C C' : ℝ) : ∃ C'', ∀ A B, sz Z A ≤ C → sz Z B ≤ C' → sz Z (A * B) ≤ C'' := by
  have hc : Continuous fun p : V9 × V9 ↦ cR Z ((cR Z).symm p.1 * (cR Z).symm p.2) :=
    cont_cR.comp ((cont_cR'.comp continuous_fst).mul
      (cont_cR'.comp continuous_snd))
  obtain ⟨C'', h⟩ := ((isCompact_closedBall (0 : V9) C).prod
    (isCompact_closedBall (0 : V9) C')).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C'', fun A B hA hB ↦ by
    simpa [sz] using h (cR Z A, cR Z B) ⟨mem_closedBall_zero_iff.2 hA,
      mem_closedBall_zero_iff.2 hB⟩⟩

theorem finite_sz (C : ℝ) : {x : Z.D | x ∈ Z.O ∧ sz Z (toR Z x) ≤ C}.Finite :=
  ((finite_castV_le C).image (lat Z)).subset fun x ⟨hx, hC⟩ ↦ by
    obtain ⟨w, rfl⟩ := exists_lat hx
    exact ⟨w, by rwa [sz, cR_lat] at hC, rfl⟩

/-! ### `SL₃(ℝ)` -/

variable (Z) in
/-- `Γ → SL₃(ℝ)`. -/
def toSL : Z.Gamma →* SL3 ℝ where
  toFun g := ⟨toR Z (Z.elt g), by rw [det_rep', nrdQ_val, map_one]⟩
  map_one' := Subtype.ext (map_one (toR Z))
  map_mul' g h := Subtype.ext (map_mul (toR Z) _ _)

variable (Z) in
/-- Left multiplication in lattice coordinates. -/
def lm : SL3 ℝ →* (V9 →ₗ[ℝ] V9) where
  toFun g := (cR Z).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (g : M3 ℝ) ∘ₗ (cR Z).symm.toLinearMap
  map_one' := LinearMap.ext fun v ↦ by simp
  map_mul' g h := LinearMap.ext fun v ↦ by simp [mul_assoc]

theorem det_lm (g : SL3 ℝ) : LinearMap.det (lm Z g) = 1 := by
  have : g ∈ (LinearMap.det.comp (lm Z)).toHomUnits.ker :=
    (Abelianization.commutator_subset_ker _ : _ ≤ _) ((CubicKernel.Layers.sl3_commutator_eq_top (F := ℝ)).ge trivial)
  simpa using congrArg Units.val (MonoidHom.mem_ker.1 this)

theorem exists_short_lat (g : SL3 ℝ) :
    ∃ y ∈ Z.O, y ≠ 0 ∧ sz Z ((g : M3 ℝ) * toR Z y) ≤ 2 := by
  obtain ⟨w, hw, h⟩ := exists_short (lm Z g) (det_lm g)
  refine ⟨lat Z w, lat_mem w, fun e ↦ hw (lat_inj (e.trans (map_zero _).symm)), ?_⟩
  unfold sz; simpa [lm, ← cR_lat (Z := Z)] using h

theorem exists_gen : ∃ s : ℝ, ∀ H : Subgroup (SL3 ℝ),
    (∀ u : SL3 ℝ, sz Z (u : M3 ℝ) ≤ s → u ∈ H) → H = ⊤ := by
  have hc : ∀ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, Continuous fun c : ℝ ↦
      cR Z ((CubicKernel.Layers.tv p.2 c : SL3 ℝ) : M3 ℝ) := fun p ↦
    (Continuous.comp (cont_cR (Z := Z)) (f := fun c : ℝ ↦ (1 : M3 ℝ) + c • Matrix.single p.1.1 p.1.2 (1 : ℝ))
      (by fun_prop)).congr fun c ↦ by simp [CubicKernel.Layers.mat_tv]
  choose s hs using fun p ↦ (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc p).continuousOn
  obtain ⟨S, hS⟩ := Finite.exists_le s
  refine ⟨S, fun H hH ↦ CubicKernel.Layers.eq_top_of_tv_mem fun i j hij c ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  have hn0 : (0 : ℝ) < n := (abs_nonneg c).trans_lt hn
  have : c = n * (c / n) := by field_simp
  rw [this, CubicKernel.Layers.tv_nsmul]
  refine pow_mem (hH _ ((hs ⟨(i, j), hij⟩ _ ?_).trans (hS _))) n
  refine abs_le.1 ?_
  rw [abs_div, Nat.abs_cast, div_le_one hn0]
  exact hn.le

end

end CubicKernel.Core.MPf
