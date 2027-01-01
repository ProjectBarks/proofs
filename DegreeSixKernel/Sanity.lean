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

public import DegreeSixKernel.Defs
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Data.Finset.Sum
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended. Nothing in the proof
depends on this module.
-/

@[expose] public section

open NumberField IsDedekindDomain TensorProduct DegreeSixKernel
open scoped Quaternion

set_option linter.all false

namespace DegreeSixKernel.Sanity

noncomputable section

/-! ## 1. Universes and hypotheses -/

/-- Every finite-dimensional division algebra over `ℚ`, in any universe, has a copy in
`Type`. -/
theorem small_algebra.{v} (D : Type v) [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    ∃ (D' : Type) (_ : DivisionRing D'), Nonempty (D ≃+* D') := by
  have : Small.{0} D := small_of_injective (Module.finBasis ℚ D).equivFun.injective
  exact ⟨Shrink.{0} D, inferInstance, ⟨(Shrink.ringEquiv D).symm⟩⟩

/-- The `ℚ`-algebra structure is unique. -/
theorem alg_unique {D : Type} [DivisionRing D] (a b : Algebra ℚ D) : a = b := Subsingleton.elim a b

variable {D : Type} [DivisionRing D] [Algebra ℚ D] {n : ℕ}

/-- The instance `FiniteDimensional ℚ D` is implied by `finrank ℚ D = 36`. -/
theorem finite_of_rank (h : Module.finrank ℚ D = 6 ^ 2) : FiniteDimensional ℚ D :=
  Module.finite_of_finrank_pos (by rw [h]; norm_num)

/-! ## 2. The condition at the real place -/

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- `Quaternionic D` says that `D ⊗ ℝ` is `M₃(ℍ)`. -/
theorem quat_swap : Quaternionic D ↔ Nonempty (D ⊗[ℚ] ℝ ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℍ[ℝ]) :=
  ⟨fun ⟨e⟩ => ⟨(Algebra.TensorProduct.commRight ℚ ℝ D).symm.trans e⟩,
    fun ⟨e⟩ => ⟨(Algebra.TensorProduct.commRight ℚ ℝ D).trans e⟩⟩

/-! ## 3. Local division algebras -/

/-- For a nontrivial ring, invertibility of every nonzero element is equivalent to carrying
a division ring structure that extends the ring structure. -/
theorem div_iff {R : Type} [r : Ring R] [Nontrivial R] :
    (∀ x : R, x ≠ 0 → IsUnit x) ↔ ∃ d : DivisionRing R, d.toRing = r := by
  constructor
  · intro h
    exact ⟨DivisionRing.ofIsUnitOrEqZero fun x => (eq_or_ne x 0).symm.imp_left (h x), rfl⟩
  · rintro ⟨d, rfl⟩ x hx
    exact hx.isUnit

theorem aniso_iff [FiniteDimensional ℚ D] (v : Place) :
    Anisotropic D v ↔ ∃ d : DivisionRing (Kv v ⊗[ℚ] D),
      d.toRing = (inferInstance : Ring (Kv v ⊗[ℚ] D)) := by
  have : Nontrivial (Kv v ⊗[ℚ] D) := Module.nontrivial_of_finrank_pos (R := Kv v)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  exact div_iff

theorem isUnit_transfer {A B : Type} [Ring A] [Ring B] (e : A ≃+* B) :
    (∀ x : A, x ≠ 0 → IsUnit x) ↔ ∀ x : B, x ≠ 0 → IsUnit x := by
  constructor
  · intro h x hx
    have := (h (e.symm x) (by simpa using hx)).map e
    simpa using this
  · intro h x hx
    have := (h (e x) (by simpa using hx)).map e.symm
    simpa using this

theorem aniso_swap (v : Place) :
    Anisotropic D v ↔ ∀ x : D ⊗[ℚ] Kv v, x ≠ 0 → IsUnit x :=
  isUnit_transfer (Algebra.TensorProduct.comm ℚ (Kv v) D).toRingEquiv

/-- `Anisotropic D v` is the statement that `ℚ_p ⊗ D` is a division algebra for Mathlib's
`ℚ_[p]`, `p` the prime of `v`. -/
theorem aniso_padic (v : Place) [Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime] :
    Anisotropic D v ↔
      ∀ x : ℚ_[Rat.HeightOneSpectrum.primesEquiv v] ⊗[ℚ] D, x ≠ 0 → IsUnit x :=
  isUnit_transfer (Algebra.TensorProduct.congr
    (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv
    (AlgEquiv.refl : D ≃ₐ[ℚ] D)).toRingEquiv

/-- A place at which `D_v` is a matrix algebra of size `r ≥ 2` over any division ring is
admissible in `S`. -/
theorem admissible_of_matrix (v : Place) {r : ℕ} (hr : 2 ≤ r) {E : Type} [DivisionRing E]
    (e : Kv v ⊗[ℚ] D ≃+* Matrix (Fin r) (Fin r) E) : ¬ Anisotropic D v := by
  intro h
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let A : Matrix (Fin r) (Fin r) E := Matrix.single i j 1
  have hA : A ≠ 0 := fun h0 => by
    have := congrFun (congrFun h0 i) j
    simp [A] at this
  have hsq : A * A = 0 := Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have hu : IsUnit A := by simpa using (h (e.symm A) (by simpa using hA)).map e
  exact hA (hu.mul_left_cancel (hsq.trans (mul_zero A).symm))

/-! ## 4. Places and `S` -/

/-- Places correspond to prime numbers. -/
theorem places_primes : Function.Bijective (fun v : Place => (⟨v.prime,
    Rat.HeightOneSpectrum.prime_natGenerator v⟩ : Nat.Primes)) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).bijective

/-- `ℚ` has exactly one archimedean place, and it is real. -/
theorem one_real : (∀ w w' : InfinitePlace ℚ, w = w') ∧ Rat.infinitePlace.IsReal :=
  ⟨fun _ _ => Subsingleton.elim _ _, Rat.isReal_infinitePlace⟩

abbrev V : Type := InfinitePlace ℚ ⊕ Place

def full (S : Finset Place) : Finset V :=
  ({Rat.infinitePlace} : Finset (InfinitePlace ℚ)).disjSum S

theorem full_S (T : Finset V) (hT : Sum.inl Rat.infinitePlace ∈ T) : full T.toRight = T := by
  ext (w | v)
  · rw [Subsingleton.elim w Rat.infinitePlace]; simp [full, hT]
  · simp [full]

theorem hyp_iff (S : Finset Place) :
    ((∀ v, Sum.inr v ∈ full S → ¬ Anisotropic D v) ↔ ∀ v ∈ S, ¬ Anisotropic D v) ∧
    ((∃ v, Sum.inr v ∈ full S) ↔ S.Nonempty) := by
  simp [full, Finset.Nonempty]

theorem out_iff (S : Finset Place) (x : V) :
    x ∉ full S ↔ ∃ v : Out S, x = Sum.inr v.1 := by
  rcases x with w | v
  · rw [Subsingleton.elim w Rat.infinitePlace]; simp [full]
  · simp [full]

/-! ## 5. Orders and `O ⊗ ℤ_S` -/

section Order
variable (S : Finset Place)

def subalg {O : Submodule ℤ D} (hO : IsOrder O) : Subalgebra ℤ D :=
  { O with
    one_mem' := hO.one_mem
    mul_mem' := fun {x y} hx hy => hO.mul_mem x hx y hy
    algebraMap_mem' := fun z => by
      simpa using O.smul_mem z hO.one_mem }

theorem isOrder_iff (Λ : Subalgebra ℤ D) :
    IsOrder Λ.toSubmodule ↔
      Module.Finite ℤ Λ ∧ Submodule.span ℚ (Λ : Set D) = ⊤ := by
  constructor
  · intro h
    exact ⟨Module.Finite.iff_fg.2 h.fg, h.span⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Module.Finite.iff_fg.1 h1, Λ.one_mem, fun x hx y hy => Λ.mul_mem hx hy, h2⟩

theorem isMaxOrder_iff (Λ : Subalgebra ℤ D) :
    IsMaxOrder Λ.toSubmodule ↔
      Maximal (fun Λ' : Subalgebra ℤ D =>
        Module.Finite ℤ Λ' ∧ Submodule.span ℚ (Λ' : Set D) = ⊤) Λ := by
  constructor
  · intro h
    exact ⟨(isOrder_iff Λ).1 h.1, fun Λ' h' hle => h.2 ((isOrder_iff Λ').2 h') hle⟩
  · intro h
    exact ⟨(isOrder_iff Λ).2 h.1, fun O hO hle =>
      h.2 (y := subalg hO) ((isOrder_iff (subalg hO)).1 hO) hle⟩

theorem supp_one : SuppIn S 1 :=
  ⟨one_ne_zero, fun v hv =>
    absurd (Nat.dvd_one.1 hv) (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one⟩

theorem supp_mul {s t : ℕ} (hs : SuppIn S s) (ht : SuppIn S t) : SuppIn S (s * t) :=
  ⟨mul_ne_zero hs.1 ht.1, fun v hv =>
    ((Rat.HeightOneSpectrum.prime_natGenerator v).dvd_mul.1 hv).elim (hs.2 v) (ht.2 v)⟩

/-- `ℤ_S = ℤ[1/p : p ∈ S]`. -/
def ZS : Subalgebra ℤ ℚ where
  carrier := {c | ∃ m : ℕ, SuppIn S m ∧ ∃ z : ℤ, (m : ℚ) * c = z}
  mul_mem' := by
    rintro a b ⟨m, hm, z, hz⟩ ⟨l, hl, w, hw⟩
    refine ⟨m * l, supp_mul S hm hl, z * w, ?_⟩
    push_cast; rw [← hz, ← hw]; ring
  add_mem' := by
    rintro a b ⟨m, hm, z, hz⟩ ⟨l, hl, w, hw⟩
    refine ⟨m * l, supp_mul S hm hl, l * z + m * w, ?_⟩
    push_cast; rw [← hz, ← hw]; ring
  algebraMap_mem' z := ⟨1, supp_one S, z, by simp⟩

theorem cast_ne {m : ℕ} (hm : m ≠ 0) : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm

theorem inv_mem {m : ℕ} (hm : SuppIn S m) : (m : ℚ)⁻¹ ∈ ZS S :=
  ⟨m, hm, 1, by rw [mul_inv_cancel₀ (cast_ne hm.1)]; simp⟩

theorem nsmul_eq (m : ℕ) (x : D) : (m : ℤ) • x = (m : ℚ) • x := by
  rw [natCast_zsmul, Nat.cast_smul_eq_nsmul]

/-- The image of `O ⊗ ℤ_S` in `D`. -/
def ext (O : Submodule ℤ D) : Submodule (ZS S) D := Submodule.span (ZS S) (O : Set D)

/-- `InOS` is exactly membership in the `ℤ_S`-span of `O`. -/
theorem inOS_iff (O : Submodule ℤ D) (x : D) : InOS O S x ↔ x ∈ ext S O := by
  constructor
  · rintro ⟨m, hm, hx⟩
    have := (ext S O).smul_mem ⟨_, inv_mem S hm⟩ (Submodule.subset_span hx)
    rwa [Subalgebra.smul_def, nsmul_eq, inv_smul_smul₀ (cast_ne hm.1)] at this
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, supp_one S, by simpa using hx⟩
    | zero => exact ⟨1, supp_one S, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hx⟩ := hx
      obtain ⟨t, ht, hy⟩ := hy
      refine ⟨s * t, supp_mul S hs ht, ?_⟩
      rw [smul_add]
      refine add_mem ?_ ?_
      · rw [mul_comm, Nat.cast_mul, mul_smul]; exact O.smul_mem _ hx
      · rw [Nat.cast_mul, mul_smul]; exact O.smul_mem _ hy
    | smul c x _ hx =>
      obtain ⟨s, hs, hx⟩ := hx
      obtain ⟨t, ht, r, e⟩ := c.2
      refine ⟨t * s, supp_mul S ht hs, ?_⟩
      have : ((t * s : ℕ) : ℤ) • (c • x) = r • (s : ℤ) • x := by
        rw [Subalgebra.smul_def, nsmul_eq, nsmul_eq, ← Int.cast_smul_eq_zsmul ℚ r, ← e,
          smul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [this]; exact O.smul_mem _ hx

/-- With no prime inverted, `O_S = O`. -/
theorem inOS_empty (O : Submodule ℤ D) (x : D) : InOS O ∅ x ↔ x ∈ O := by
  constructor
  · rintro ⟨m, ⟨hm, h⟩, hx⟩
    have : m = 1 := by
      by_contra h1
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
      let v : Place := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
      have hv : v.prime = p := congrArg Subtype.val
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)
      exact absurd (h v (hv ▸ hd)) (by simp)
    simpa [this] using hx
  · intro hx; exact ⟨1, supp_one ∅, by simpa using hx⟩

theorem mem_arith_iff {φ : Splitting D n} {O : Submodule ℤ D} (hO : IsOrder O)
    (g : G φ) : g ∈ arith φ hO S ↔ val g ∈ ext S O ∧ (val g)⁻¹ ∈ ext S O := by
  rw [← inOS_iff S, ← inOS_iff S]
  have : val g⁻¹ = (val g)⁻¹ := Units.val_inv_eq_inv_val _
  rw [← this]; rfl

end Order

/-! ## 6. The completion -/

section Compl
variable [FiniteDimensional ℚ D] (φ : Splitting D n) {O : Submodule ℤ D} (hO : IsOrder O)
  (S : Finset Place)

def toGhat : G φ →* Ghat φ hO S :=
  (diag φ hO S).codRestrict _ fun g => Subgroup.le_topologicalClosure _ ⟨g, rfl⟩

theorem theta_natural (g : G φ) : theta φ hO S (toGhat φ hO S g) = toGA φ S g := rfl

theorem continuous_theta : Continuous (theta φ hO S) := continuous_fst.comp continuous_subtype_val

theorem dense_toGhat : DenseRange (toGhat φ hO S) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Set.range_comp]
  exact x.2

/-- Centrality: every element of the kernel commutes with every element of `Ghat`. -/
theorem central_iff : kernel φ hO S ≤ Subgroup.center (Ghat φ hO S) ↔
    ∀ c ∈ kernel φ hO S, ∀ e : Ghat φ hO S, e * c = c * e :=
  ⟨fun h c hc e => Subgroup.mem_center_iff.1 (h hc) e,
    fun h c hc => Subgroup.mem_center_iff.2 (h c hc)⟩

/-! ## 7. The metaplectic kernel -/

open Cohomology

theorem mem_M_iff (f : cocycles (GA φ S)) :
    (QuotientAddGroup.mk f : H2 (GA φ S)) ∈ Metaplectic φ S ↔
      ∃ b : G φ → AddCircle (1 : ℝ),
        ∀ g h : G φ, f.1 (toGA φ S g, toGA φ S h) = b g + b h - b (g * h) := by
  rw [AddMonoidHom.mem_ker]
  change (QuotientAddGroup.mk (restrictCocycles (B := Discrete (G φ)) (toGA φ S)
    continuous_of_discreteTopology f) : H2 (Discrete (G φ))) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b, -, e⟩
    exact ⟨b, fun g h => congrFun e (g, h)⟩
  · rintro ⟨b, e⟩
    exact ⟨b, continuous_of_discreteTopology, funext fun p => e p.1 p.2⟩

theorem H2_zero_iff (f : cocycles (GA φ S)) :
    (QuotientAddGroup.mk f : H2 (GA φ S)) = 0 ↔
      ∃ b : GA φ S → UnitAddCircle, Continuous b ∧ ∀ g h, f.1 (g, h) = b g + b h - b (g * h) := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact exists_congr fun b => and_congr_right fun _ =>
    ⟨fun e g h => congrFun e (g, h), fun e => funext fun p => e p.1 p.2⟩

@[instance_reducible] def triv (A : Type) : SMul A UnitAddCircle := ⟨fun _ x => x⟩

theorem cocycle_iff (f : GA φ S × GA φ S → UnitAddCircle) :
    f ∈ cocycles (GA φ S) ↔ Continuous f ∧
      @groupCohomology.IsCocycle₂ (GA φ S) UnitAddCircle _ _ (triv _) f := Iff.rfl

theorem coboundary_iff (f : G φ × G φ → UnitAddCircle) :
    (∃ b : G φ → UnitAddCircle, f = coboundary b) ↔
      @groupCohomology.IsCoboundary₂ (G φ) UnitAddCircle _ _ (triv _) f := by
  refine exists_congr fun b => ?_
  have e : ∀ g h, b h - b (g * h) + b g = coboundary b (g, h) := fun g h => by
    simp only [coboundary]; abel
  constructor
  · rintro rfl g h; exact e g h
  · intro h; funext p; exact ((e p.1 p.2).symm.trans (h p.1 p.2)).symm

def dualEquiv : PontryaginDual (Multiplicative (Metaplectic φ S)) ≃
    (Multiplicative (Metaplectic φ S) →* Circle) where
  toFun χ := (χ : Multiplicative (Metaplectic φ S) →ₜ* Circle).toMonoidHom
  invFun χ := (⟨χ, continuous_of_discreteTopology⟩ :
    Multiplicative (Metaplectic φ S) →ₜ* Circle)
  left_inv _ := rfl
  right_inv _ := rfl

end Compl

end

end DegreeSixKernel.Sanity
