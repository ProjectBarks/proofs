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

public import CubicKernel.Algebra.Exists
public import CubicKernel.Algebra.Subfield
public import CubicKernel.Approx.Approx
public import CubicKernel.Group.Bridge
public import CubicKernel.AbelianQuotients.Main

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended. Nothing in the proof
depends on this module.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CubicKernel.Sanity
open CubicKernel.Defs TensorProduct CubicKernel.Core
noncomputable section

section
variable {D : Type} [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D] [FiniteDimensional ℚ D]

theorem G_indep (φ ψ : Splitting D) : G φ = G ψ := by
  ext g
  change (φ g).det = 1 ↔ (ψ g).det = 1
  rw [CubicKernel.Arith.det_eq_det φ ψ]

theorem nrd_rat [CubicKernel.Arith.IsCubic D] (φ : Splitting D) (x : D) : nrd φ x = algebraMap ℚ _ (CubicKernel.Arith.nrdQ x) :=
  CubicKernel.Arith.nrd_eq φ x

theorem nrd_scalar [CubicKernel.Arith.IsCubic D] (φ : Splitting D) (a : ℚ) : nrd φ (algebraMap ℚ D a) = (a : AlgebraicClosure ℚ) ^ 3 := by
  rw [CubicKernel.Arith.nrd_eq, CubicKernel.Arith.nrdQ_algebraMap]; simp

theorem nrd_field [CubicKernel.Arith.IsCubic D] (φ : Splitting D) {L : Type} [Field L] [Algebra ℚ L] (f : L →ₐ[ℚ] D)
    (hL : Module.finrank ℚ L = 3) (y : L) : nrd φ (f y) = algebraMap ℚ _ (Algebra.norm ℚ y) := by
  rw [CubicKernel.Arith.nrd_eq, CubicKernel.Arith.nrdQ_emb f hL]

theorem GA_indep [CubicKernel.Arith.IsCubic D] (φ ψ : Splitting D) (S : Finset Place) : GA φ S = GA ψ S := by
  ext g
  change nrdBase φ (Adeles S) g = 1 ↔ nrdBase ψ (Adeles S) g = 1
  rw [CubicKernel.Arith.nrdBase_eq_one_iff, CubicKernel.Arith.nrdBase_eq_one_iff]

theorem ram_div (h : Module.finrank ℚ D = 9) (v : Place) (hv : Ramifies D v) (x : Kv v ⊗[ℚ] D) (hx : x ≠ 0) : IsUnit x :=
  (CubicKernel.Arith.baseChange_dichotomy h (Kv v)).elim (fun e => (hv.false e.some).elim) fun d => d x hx

theorem real_split (h : Module.finrank ℚ D = 9) :
    Nonempty ((ℝ ⊗[ℚ] D) ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) := CubicKernel.Arith.nonempty_real_split h

theorem order_tauceti (Λ : Subalgebra ℤ D) : IsOrder Λ.toSubmodule ↔ TauCeti.IntegralOrder.IsOrder ℚ Λ :=
  CubicKernel.Arith.isOrder_toSubmodule

theorem gamma_def [CubicKernel.Arith.IsCubic D] (φ : Splitting D) {O : Submodule ℤ D} (hO : IsOrder O) (g : G φ) :
    g ∈ arith φ hO ∅ ↔ val g ∈ O := by
  refine ⟨fun h => CubicKernel.Layers.inOS_empty.1 h.1, fun h => ⟨CubicKernel.Layers.inOS_empty.2 h, CubicKernel.Layers.inOS_empty.2 ?_⟩⟩
  have := CubicKernel.Arith.inv_mem_of_nrdQ hO h ((CubicKernel.Arith.mem_G_iff φ g).1 g.2)
  rwa [show val g⁻¹ = (val g)⁻¹ from Units.val_inv_eq_inv_val _]
end

section
variable {D : Type} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D] (φ : Splitting D)
  {O : Submodule ℤ D} (hO : IsOrder O) (S : Finset Place)

theorem ga_t2 (hO : IsOrder O) : T2Space (GA φ S) := CubicKernel.Layers.t2_GA hO

theorem cong_finite {n : ℕ} (hn : n ≠ 0) : (CubicKernel.Layers.cong φ hO S n).FiniteIndex := CubicKernel.Layers.finiteIndex_cong hn

theorem kernel_iff : kernel φ hO S = ⊥ ↔ CubicKernel.Layers.CSP φ hO S := ⟨CubicKernel.Layers.csp_of_kernel_eq_bot, CubicKernel.Layers.kernel_eq_bot⟩

theorem kernel_to_csp (h : kernel φ hO ∅ = ⊥) : CongruenceSubgroupProperty φ hO :=
  CubicKernel.Layers.congruenceSubgroupProperty (CubicKernel.Layers.csp_of_kernel_eq_bot h)

theorem csp_to_kernel (h : CongruenceSubgroupProperty φ hO) : kernel φ hO ∅ = ⊥ := by
  refine CubicKernel.Layers.kernel_eq_bot fun H hH => ?_
  obtain ⟨n, hn, hle⟩ := h H hH
  exact ⟨n, by omega, fun g ⟨y, hy, e⟩ => hle g ⟨y, CubicKernel.Layers.inOS_empty.1 hy, e⟩⟩
end

/-! The hypotheses are satisfiable and the group is infinite. -/

theorem gamma_infinite (Z : Setup) : Infinite Z.Gamma := by
  obtain ⟨g, hg, hinf⟩ := CubicKernel.Arith.exists_infOrd (Z := Z)
  have hm : g ∈ arith Z.φ Z.maxO.1 ∅ := ((CubicKernel.Arith.orders Z).mem_gamma g).2 ⟨val g, hg, by simp⟩
  refine Infinite.of_injective (fun n : ℕ => (⟨g, hm⟩ : Z.Gamma) ^ n) fun a b e => ?_
  have e' : g ^ a = g ^ b := by simpa using congrArg Subtype.val e
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · apply hinf (b - a) (by omega)
    rw [← mul_right_inj (g ^ a), ← pow_add, Nat.add_sub_cancel' h.le, mul_one, e']
  · apply hinf (a - b) (by omega)
    rw [← mul_right_inj (g ^ b), ← pow_add, Nat.add_sub_cancel' h.le, mul_one, e']

theorem inhabited : ∃ (Z : Setup) (v : Place), ¬ Ramifies Z.D v ∧ Infinite Z.Gamma := by
  obtain ⟨⟨D, _, _, hc, h⟩, hall⟩ := CubicKernel.Arith.existsAlg
  have : FiniteDimensional ℚ D := Module.finite_of_finrank_pos (by omega)
  obtain ⟨⟨φ⟩, O, hO⟩ := hall D h
  let Z : Setup := ⟨D, h, φ, O, hO⟩
  obtain ⟨v, hv⟩ := CubicKernel.Core.AM.exists_split Z
  exact ⟨Z, v, hv, gamma_infinite Z⟩

theorem dense (Z : Setup) (S : Finset Place) : DenseRange (toGA Z.φ S) :=
  CubicKernel.Layers.denseRange_toGA (CubicKernel.Arith.orders Z) (CubicKernel.Arith.approx Z (CubicKernel.Arith.orders Z))

end

end CubicKernel.Sanity
