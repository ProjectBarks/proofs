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

public import OddDegreeKernel.Inputs
public import TauCeti.Algebra.CentralSimple.Real
public import TauCeti.Algebra.CentralSimple.SkolemNoether
public import TauCeti.RingTheory.IntegralOrder.Maximal
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
public import TauCeti.RingTheory.Semisimple.Trace.Form
import all TauCeti.Algebra.Algebra.Opposite
import all TauCeti.Algebra.Algebra.Subalgebra.Lattice
import all TauCeti.Algebra.Algebra.Subalgebra.MaximalCommutative
import all TauCeti.Algebra.Algebra.Subalgebra.Separable
import all TauCeti.Algebra.Central.BaseChange
import all TauCeti.Algebra.Central.Matrix
import all TauCeti.Algebra.Central.Quaternion
import all TauCeti.Algebra.Central.TensorProduct
import all TauCeti.Algebra.CentralSimple.Bimodule
import all TauCeti.Algebra.CentralSimple.Centralizer.Basic
import all TauCeti.Algebra.CentralSimple.Centralizer.Simple
import all TauCeti.Algebra.CentralSimple.Degree
import all TauCeti.Algebra.CentralSimple.MaximalSubfield.Separable
import all TauCeti.Algebra.CentralSimple.Real
import all TauCeti.Algebra.CentralSimple.SeparablyClosed
import all TauCeti.Algebra.CentralSimple.SkolemNoether
import all TauCeti.Algebra.CentralSimple.Splitting
import all TauCeti.Algebra.CentralSimple.Subfield
import all TauCeti.Algebra.CentralSimple.TensorProduct
import all TauCeti.Algebra.CentralSimple.Wedderburn
import all TauCeti.Algebra.Matrix.BaseChange
import all TauCeti.Algebra.Module.Lattice
import all TauCeti.Algebra.Module.LocalizedModule.Submodule
import all TauCeti.Algebra.MonoidAlgebra.Basis
import all TauCeti.Algebra.MonoidAlgebra.Trace
import all TauCeti.Algebra.Quaternion.Basic
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.Algebra.Subalgebra.Center
import all TauCeti.Algebra.Subalgebra.Centralizer
import all TauCeti.Algebra.TensorProduct.BaseChange
import all TauCeti.Algebra.TensorProduct.Module
import all TauCeti.Algebra.TensorProduct.Mul
import all TauCeti.FieldTheory.IsSepClosed
import all TauCeti.FieldTheory.Separable.Adjoin
import all TauCeti.FieldTheory.Separable.Tower
import all TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import all TauCeti.LinearAlgebra.End.Centralizer
import all TauCeti.LinearAlgebra.Matrix.ToLin
import all TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral
import all TauCeti.LinearAlgebra.TensorProduct.Basic
import all TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import all TauCeti.LinearAlgebra.Trace.Basic
import all TauCeti.RepresentationTheory.GroupAlgebra.Average
import all TauCeti.RingTheory.IntegralClosure.TensorProduct
import all TauCeti.RingTheory.IntegralOrder.Basic
import all TauCeti.RingTheory.IntegralOrder.LeftOrder
import all TauCeti.RingTheory.IntegralOrder.Maximal
import all TauCeti.RingTheory.IntegralOrder.Overorder
import all TauCeti.RingTheory.Semisimple.DoubleCentralizer
import all TauCeti.RingTheory.Semisimple.EndAlgebra
import all TauCeti.RingTheory.Semisimple.IsotypicEnd
import all TauCeti.RingTheory.Semisimple.SimpleArtinian
import all TauCeti.RingTheory.Semisimple.Trace.Form
import all TauCeti.RingTheory.SimpleModule.Basic
import all TauCeti.RingTheory.SimpleRing.FiniteDimensional
import all TauCeti.RingTheory.Trace.Regular

/-!
Splittings of a central division algebra, independence of the reduced norm from the
splitting, splitting over `ℝ` in odd degree, and existence of maximal orders.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Ord

open Inputs TensorProduct NumberField OddDegreeKernel

noncomputable section

variable {k D : Type} [Field k] [DivisionRing D] [Algebra k D] {n : ℕ}

theorem eq_of_sq_eq_sq {m n : ℕ} (h : m ^ 2 = n ^ 2) : m = n :=
  Nat.pow_left_injective two_ne_zero h

/-- The scalar extension of a `k`-algebra map `D → Mₙ(K)`. -/
def extendHom {K : Type} [Field K] [Algebra k K] (φ : D →ₐ[k] Matrix (Fin n) (Fin n) K) :
    K ⊗[k] D →ₐ[K] Matrix (Fin n) (Fin n) K :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) φ fun c _ ↦ Algebra.commutes c _

@[simp] theorem extendHom_tmul {K : Type} [Field K] [Algebra k K]
    (φ : D →ₐ[k] Matrix (Fin n) (Fin n) K) (c : K) (x : D) : extendHom φ (c ⊗ₜ x) = c • φ x := by
  rw [Algebra.smul_def]; rfl

/-- The `k`-algebra map `D → Mₙ(K)` underlying an isomorphism `K ⊗ D ≃ Mₙ(K)`. -/
def restrictHom {K : Type} [Field K] [Algebra k K]
    (e : K ⊗[k] D ≃ₐ[K] Matrix (Fin n) (Fin n) K) : D →ₐ[k] Matrix (Fin n) (Fin n) K :=
  (e.toAlgHom.restrictScalars k).comp Algebra.TensorProduct.includeRight

section CSA

variable [Algebra.IsCentral k D] [FiniteDimensional k D]

theorem neZero_of_finrank (h : Module.finrank k D = n ^ 2) : NeZero n :=
  ⟨by rintro rfl; exact Module.finrank_pos.ne' (h.trans (by simp))⟩

theorem extendHom_bijective (h : Module.finrank k D = n ^ 2) {K : Type} [Field K] [Algebra k K]
    (φ : D →ₐ[k] Matrix (Fin n) (Fin n) K) : Function.Bijective (extendHom φ) := by
  have := neZero_of_finrank h
  have hi : Function.Injective (extendHom φ) := (extendHom φ).toRingHom.injective
  refine ⟨hi, ?_⟩
  have hr : Module.finrank K (K ⊗[k] D) = Module.finrank K (Matrix (Fin n) (Fin n) K) := by
    rw [Module.finrank_baseChange, h, Module.finrank_matrix]; simp [sq]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := (extendHom φ).toLinearMap)).1 hi

/-- A map `D → Mₙ(K)` identifies `K ⊗ D` with `Mₙ(K)`. -/
def extendEquiv (h : Module.finrank k D = n ^ 2) {K : Type} [Field K] [Algebra k K]
    (φ : D →ₐ[k] Matrix (Fin n) (Fin n) K) : K ⊗[k] D ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
  AlgEquiv.ofBijective (extendHom φ) (extendHom_bijective h φ)

@[simp] theorem extendEquiv_tmul (h : Module.finrank k D = n ^ 2) {K : Type} [Field K]
    [Algebra k K] (φ : D →ₐ[k] Matrix (Fin n) (Fin n) K) (c : K) (x : D) :
    extendEquiv h φ (c ⊗ₜ x) = c • φ x :=
  extendHom_tmul φ c x

/-- Two maps `D → Mₙ(K)` are conjugate. -/
theorem exists_conj [NeZero n] {K : Type} [Field K] [Algebra k K]
    (φ ψ : D →ₐ[k] Matrix (Fin n) (Fin n) K) :
    ∃ u : (Matrix (Fin n) (Fin n) K)ˣ, ∀ x, ψ x = (u : Matrix (Fin n) (Fin n) K) * φ x * ((u⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether K (extendHom φ) (extendHom ψ)
  exact ⟨u, fun x ↦ by simpa using hu (1 ⊗ₜ x)⟩

theorem det_eq_det [NeZero n] {K : Type} [Field K] [Algebra k K]
    (φ ψ : D →ₐ[k] Matrix (Fin n) (Fin n) K) (x : D) : (ψ x).det = (φ x).det := by
  obtain ⟨u, hu⟩ := exists_conj φ ψ
  rw [hu, Matrix.det_units_conj]

theorem trace_eq_trace [NeZero n] {K : Type} [Field K] [Algebra k K]
    (φ ψ : D →ₐ[k] Matrix (Fin n) (Fin n) K) (x : D) : (ψ x).trace = (φ x).trace := by
  obtain ⟨u, hu⟩ := exists_conj φ ψ
  rw [hu, Matrix.trace_units_conj]

theorem charpoly_eq_charpoly [NeZero n] {K : Type} [Field K] [Algebra k K]
    (φ ψ : D →ₐ[k] Matrix (Fin n) (Fin n) K) (x : D) : (ψ x).charpoly = (φ x).charpoly := by
  obtain ⟨u, hu⟩ := exists_conj φ ψ
  rw [hu, Matrix.charpoly_mul_comm, Units.inv_mul_cancel_left]

/-- Every central division algebra of degree `n` has a splitting. -/
theorem nonempty_splitting (h : Module.finrank k D = n ^ 2) :
    Nonempty (D →ₐ[k] Matrix (Fin n) (Fin n) (AlgebraicClosure k)) := by
  have := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed k
    (AlgebraicClosure k) D
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq h] at this
  exact ⟨restrictHom this.some⟩

/-- In odd degree, `ℝ ⊗ D ≃ Mₙ(ℝ)`. -/
theorem nonempty_real_split [Algebra k ℝ] (hn : Odd n) (h : Module.finrank k D = n ^ 2) :
    Nonempty (ℝ ⊗[k] D ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨m, hm, E, _, _, _, _, hrank, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℝ (ℝ ⊗[k] D)
  rw [Module.finrank_baseChange, h] at hrank
  have h1 : Module.finrank ℝ E = 1 := by
    rcases TauCeti.nonempty_algEquiv_real_or_quaternion E with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
    · rw [d.toLinearEquiv.finrank_eq, Module.finrank_self]
    · rw [d.toLinearEquiv.finrank_eq, Quaternion.finrank_eq_four] at hrank
      exact absurd (hrank ▸ hn.pow) (by simp [Nat.not_odd_iff_even, parity_simps])
  rw [h1, mul_one] at hrank
  obtain rfl := eq_of_sq_eq_sq hrank
  let d : ℝ ≃ₐ[ℝ] E := AlgEquiv.ofBijective (Algebra.ofId ℝ E)
    ((Algebra.finrank_eq_one_iff_bijective_algebraMap).1 h1)
  exact ⟨e.trans d.symm.mapMatrix⟩

end CSA

section Orders

variable {D : Type} [DivisionRing D] [Algebra ℚ D]

/-! ## Orders -/

/-- An order as a `ℤ`-subalgebra. -/
def toSubalg {O : Submodule ℤ D} (hO : IsOrder O) : Subalgebra ℤ D :=
  O.toSubalgebra hO.one_mem fun x y hx hy ↦ hO.mul_mem x hx y hy

theorem isOrder_toSubmodule {Λ : Subalgebra ℤ D} :
    IsOrder Λ.toSubmodule ↔ TauCeti.IntegralOrder.IsOrder ℚ Λ := by
  rw [TauCeti.IntegralOrder.isOrder_iff]
  exact ⟨fun h ↦ ⟨.of_fg h.fg, h.span⟩, fun h ↦
    ⟨Module.Finite.iff_fg.1 h.1, Λ.one_mem, fun x hx y hy ↦ Λ.mul_mem hx hy, h.2⟩⟩

theorem isMaxOrder_toSubmodule {Λ : Subalgebra ℤ D}
    (h : TauCeti.IntegralOrder.IsMaximalOrder ℚ Λ) : IsMaxOrder Λ.toSubmodule :=
  ⟨isOrder_toSubmodule.2 h.1, fun _ hO hle ↦
    h.2 (y := toSubalg hO) (isOrder_toSubmodule.1 hO) hle⟩

/-- Every finite-dimensional division algebra over `ℚ` has a maximal order. -/
theorem exists_isMaxOrder [FiniteDimensional ℚ D] : ∃ O : Submodule ℤ D, IsMaxOrder O := by
  let b := Module.finBasis ℚ D
  let L : Submodule ℤ D := Submodule.span ℤ (Set.range b)
  have : L.IsFullLattice ℚ :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ (Submodule.fg_span (Set.finite_range _))
      span_eq_top := by rw [Submodule.span_span_of_tower, b.span_eq] }
  obtain ⟨Γ, -, hΓ⟩ := (L.leftOrder_isOrder (F := ℚ)).exists_le_isMaximalOrder
    TauCeti.nondegenerate_regularTraceForm
  exact ⟨_, isMaxOrder_toSubmodule hΓ⟩

/-- Elements of an order are integral over `ℤ`. -/
theorem isIntegral_of_mem {O : Submodule ℤ D} (hO : IsOrder O) {x : D} (hx : x ∈ O) :
    IsIntegral ℤ x :=
  IsIntegral.of_mem_of_fg (toSubalg hO) hO.fg x hx

end Orders

end

end LayerPart.Ord
