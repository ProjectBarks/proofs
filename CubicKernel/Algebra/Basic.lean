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
public import CubicKernel.Defs

@[expose] public section

/-!
# Basic facts on cubic division algebras over `ℚ`

Existence of a splitting and of a maximal order, the dichotomy for scalar extensions, and the
splitting over `ℝ`.
-/

open TensorProduct CubicKernel.Defs

set_option linter.unusedSectionVars false

namespace CubicKernel.Arith

noncomputable section

/-- `3 × 3` matrices. -/
abbrev M3 (K : Type) := Matrix (Fin 3) (Fin 3) K

theorem eq_three_of_sq {n : ℕ} (h : 9 = n ^ 2) : n = 3 := by
  have : n < 4 := by nlinarith
  interval_cases n <;> simp_all

/-- A central simple algebra of dimension 9 is a matrix algebra or a division algebra. -/
theorem dichotomy (K A : Type) [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] [FiniteDimensional K A] (h : Module.finrank K A = 9) :
    Nonempty (A ≃ₐ[K] M3 K) ∨ ∀ x : A, x ≠ 0 → IsUnit x := by
  obtain ⟨n, hn, E, _, _, _, _, hrank, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing K A
  rw [h] at hrank
  have h3 : n * TauCeti.Algebra.deg K E = 3 :=
    eq_three_of_sq (by rw [hrank, ← TauCeti.Algebra.deg_sq K E]; ring)
  rcases (Nat.dvd_prime Nat.prime_three).1 (Dvd.intro _ h3) with rfl | rfl
  · right
    intro x hx
    have hx' : e x 0 0 ≠ 0 := by
      intro h0
      apply hx
      apply e.injective
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h0, map_zero]
      rfl
    have hu : IsUnit (e x) := by
      refine ⟨⟨e x, Matrix.of fun _ _ ↦ (e x 0 0)⁻¹, ?_, ?_⟩, rfl⟩ <;> ext i j <;>
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
        simp [Matrix.mul_apply, hx']
    simpa using hu.map e.symm
  · left
    have h1 : Module.finrank K E = 1 := by simpa using hrank.symm
    have hs : Function.Surjective (algebraMap K E) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).1 h1 |>.2
    let d : K ≃ₐ[K] E := AlgEquiv.ofBijective (Algebra.ofId K E) ⟨(algebraMap K E).injective, hs⟩
    exact ⟨e.trans d.symm.mapMatrix⟩

variable {D : Type} [DivisionRing D] [Algebra ℚ D]

/-- The scalar extension of a `ℚ`-algebra map `D → M₃(K)`. -/
def extendHom {K : Type} [Field K] [Algebra ℚ K] (φ : D →ₐ[ℚ] M3 K) : K ⊗[ℚ] D →ₐ[K] M3 K :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) φ fun k _ ↦ Algebra.commutes k _

@[simp] theorem extendHom_tmul {K : Type} [Field K] [Algebra ℚ K] (φ : D →ₐ[ℚ] M3 K)
    (k : K) (x : D) : extendHom φ (k ⊗ₜ x) = k • φ x := by
  rw [Algebra.smul_def]; rfl

/-- The `ℚ`-algebra map `D → M₃(K)` underlying an isomorphism `K ⊗ D ≃ M₃(K)`. -/
def restrictHom {K : Type} [Field K] [Algebra ℚ K] (e : K ⊗[ℚ] D ≃ₐ[K] M3 K) : D →ₐ[ℚ] M3 K :=
  (e.toAlgHom.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight

section CSA

variable [Algebra.IsCentral ℚ D] [FiniteDimensional ℚ D]

theorem extendHom_bijective (h : Module.finrank ℚ D = 9) {K : Type} [Field K] [Algebra ℚ K]
    (φ : D →ₐ[ℚ] M3 K) : Function.Bijective (extendHom φ) := by
  have hi : Function.Injective (extendHom φ) := (extendHom φ).toRingHom.injective
  refine ⟨hi, ?_⟩
  have hr : Module.finrank K (K ⊗[ℚ] D) = Module.finrank K (M3 K) := by
    rw [Module.finrank_baseChange, h, Module.finrank_matrix]; simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := (extendHom φ).toLinearMap)).1 hi

/-- A map `D → M₃(K)` identifies `K ⊗ D` with `M₃(K)`. -/
def extendEquiv (h : Module.finrank ℚ D = 9) {K : Type} [Field K] [Algebra ℚ K]
    (φ : D →ₐ[ℚ] M3 K) : K ⊗[ℚ] D ≃ₐ[K] M3 K :=
  AlgEquiv.ofBijective (extendHom φ) (extendHom_bijective h φ)

@[simp] theorem extendEquiv_tmul (h : Module.finrank ℚ D = 9) {K : Type} [Field K] [Algebra ℚ K]
    (φ : D →ₐ[ℚ] M3 K) (k : K) (x : D) : extendEquiv h φ (k ⊗ₜ x) = k • φ x :=
  extendHom_tmul φ k x

/-- Two maps `D → M₃(K)` are conjugate. -/
theorem exists_conj {K : Type} [Field K] [Algebra ℚ K]
    (φ ψ : D →ₐ[ℚ] M3 K) : ∃ u : (M3 K)ˣ, ∀ x, ψ x = (u : M3 K) * φ x * ↑u⁻¹ := by
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether K (extendHom φ) (extendHom ψ)
  exact ⟨u, fun x ↦ by simpa using hu (1 ⊗ₜ x)⟩

/-- The determinant does not depend on the splitting. -/
theorem det_eq_det {K : Type} [Field K] [Algebra ℚ K]
    (φ ψ : D →ₐ[ℚ] M3 K) (x : D) : (ψ x).det = (φ x).det := by
  obtain ⟨u, hu⟩ := exists_conj φ ψ
  rw [hu, Matrix.det_units_conj]

theorem trace_eq_trace {K : Type} [Field K] [Algebra ℚ K]
    (φ ψ : D →ₐ[ℚ] M3 K) (x : D) : (ψ x).trace = (φ x).trace := by
  obtain ⟨u, hu⟩ := exists_conj φ ψ
  rw [hu, Matrix.trace_units_conj]

/-- Every cubic division algebra over `ℚ` has a splitting. -/
theorem nonempty_splitting (h : Module.finrank ℚ D = 9) : Nonempty (Splitting D) := by
  have := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed ℚ
    (AlgebraicClosure ℚ) D
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 3) h] at this
  exact ⟨restrictHom this.some⟩

/-- For every extension `K` of `ℚ`, either `K ⊗ D ≃ M₃(K)` or `K ⊗ D` is a division algebra. -/
theorem baseChange_dichotomy (h : Module.finrank ℚ D = 9) (K : Type) [Field K] [Algebra ℚ K] :
    Nonempty (K ⊗[ℚ] D ≃ₐ[K] M3 K) ∨ ∀ x : K ⊗[ℚ] D, x ≠ 0 → IsUnit x :=
  dichotomy K _ (by rw [Module.finrank_baseChange, h])

/-- `ℝ ⊗ D ≃ M₃(ℝ)`. -/
theorem nonempty_real_split (h : Module.finrank ℚ D = 9) :
    Nonempty (ℝ ⊗[ℚ] D ≃ₐ[ℝ] M3 ℝ) := by
  obtain ⟨n, hn, E, _, _, _, _, hrank, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing ℝ (ℝ ⊗[ℚ] D)
  rw [Module.finrank_baseChange, h] at hrank
  have h1 : Module.finrank ℝ E = 1 := by
    rcases TauCeti.nonempty_algEquiv_real_or_quaternion E with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
    · rw [d.toLinearEquiv.finrank_eq, Module.finrank_self]
    · rw [d.toLinearEquiv.finrank_eq, Quaternion.finrank_eq_four] at hrank
      omega
  rw [h1, mul_one] at hrank
  obtain rfl := eq_three_of_sq hrank
  let d : ℝ ≃ₐ[ℝ] E := AlgEquiv.ofBijective (Algebra.ofId ℝ E)
    ((Algebra.finrank_eq_one_iff_bijective_algebraMap).1 h1)
  exact ⟨e.trans d.symm.mapMatrix⟩

end CSA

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

end

end CubicKernel.Arith
