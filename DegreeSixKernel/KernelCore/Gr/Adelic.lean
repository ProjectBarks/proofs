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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Gr.Order
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The adelic algebra and its compact open subgroup
-/

set_option autoImplicit false

namespace KernelCore.Gr

open DegreeSixKernel Module TensorProduct Filter Topology Set

noncomputable section

variable {D : Type} [DivisionRing D] [Algebra ℚ D] {O : Submodule ℤ D} {S : Finset Place}

/-- The inclusion `D → A_S ⊗ D`. -/
abbrev inc (S : Finset Place) : D →ₐ[ℚ] DA D S := Algebra.TensorProduct.includeRight

theorem inc_zsmul (n : ℕ) (x : D) : inc S ((n : ℤ) • x) = (n : Adeles S) • inc S x := by
  rw [natCast_zsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

instance : ContinuousAdd (DA D S) := IsModuleTopology.toContinuousAdd (Adeles S) _

namespace Frame

variable (F : Frame O)

/-- Coordinates on `A_S ⊗ D`. -/
def co (S : Finset Place) : DA D S ≃L[Adeles S] (Fin F.n → Adeles S) where
  toLinearEquiv := (F.b.baseChange (Adeles S)).equivFun
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    (F.b.baseChange (Adeles S)).equivFun.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap
    (F.b.baseChange (Adeles S)).equivFun.symm.toLinearMap

theorem co_inc (x : D) (i : Fin F.n) :
    F.co S (inc S x) i = algebraMap ℚ (Adeles S) (F.b.repr x i) := by
  change (F.b.baseChange (Adeles S)).repr (1 ⊗ₜ x) i = _
  rw [Basis.baseChange_repr_tmul, Algebra.algebraMap_eq_smul_one]

theorem sum_co (x : DA D S) : ∑ i, F.co S x i • inc S (F.b i) = x := by
  conv_rhs => rw [← (F.b.baseChange (Adeles S)).sum_repr x]
  simp only [Basis.baseChange_apply]; rfl

theorem continuous_co (i : Fin F.n) : Continuous fun x : DA D S => F.co S x i :=
  (continuous_apply i).comp (F.co S).continuous

theorem t2 (F : Frame O) : T2Space (DA D S) := (F.co S).toHomeomorph.isEmbedding.t2Space

theorem inNOS_iff (n : ℕ) (hn : n ≠ 0) (x : D) :
    InNOS O S n x ↔ ∀ i, F.co S (inc S x) i ∈ nZhat S n := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [co_inc, algebraMap_mem_nZhat hn]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hn']
    exact (F.inOS_iff y).1 hy i
  · intro h
    refine ⟨(n : ℚ)⁻¹ • x, (F.inOS_iff _).2 fun i => ?_, ?_⟩
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact h i
    · rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]

theorem inOS_iff_co (x : D) : InOS O S x ↔ ∀ i, F.co S (inc S x) i ∈ Zhat S := by
  simp only [co_inc, algebraMap_mem_Zhat, F.inOS_iff]

variable (S) in
/-- `Ô`, the closure of `O` in `A_S ⊗ D`. -/
def Ohat : AddSubgroup (DA D S) where
  carrier := {x | ∀ i, F.co S x i ∈ Zhat S}
  add_mem' hx hy i := by rw [map_add]; exact add_mem (hx i) (hy i)
  zero_mem' i := by rw [map_zero]; exact zero_mem _
  neg_mem' hx i := by rw [map_neg]; exact neg_mem (hx i)

theorem mem_Ohat {x : DA D S} : x ∈ F.Ohat S ↔ ∀ i, F.co S x i ∈ Zhat S := Iff.rfl

theorem inc_mem_Ohat {x : D} : inc S x ∈ F.Ohat S ↔ InOS O S x := (F.inOS_iff_co x).symm

theorem smul_mem_Ohat {a : Adeles S} (ha : a ∈ Zhat S) {x : DA D S} (hx : x ∈ F.Ohat S) :
    a • x ∈ F.Ohat S := fun i => by rw [map_smul]; exact mul_mem ha (hx i)

theorem mul_mem_Ohat (hO : IsOrder O) {x y : DA D S} (hx : x ∈ F.Ohat S) (hy : y ∈ F.Ohat S) :
    x * y ∈ F.Ohat S := by
  rw [← F.sum_co x, ← F.sum_co y, Finset.sum_mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [smul_mul_smul_comm, ← map_mul]
  exact F.smul_mem_Ohat (mul_mem (hx i) (hy j))
    (F.inc_mem_Ohat.2 (inOS_of_mem (hO.mul_mem _ (F.b_mem i) _ (F.b_mem j))))

theorem one_mem_Ohat (hO : IsOrder O) : (1 : DA D S) ∈ F.Ohat S :=
  F.inc_mem_Ohat.2 (inOS_of_mem hO.one_mem)

/-- `Ô` as a submonoid. -/
def OhatM (hO : IsOrder O) (S : Finset Place) : Submonoid (DA D S) where
  carrier := F.Ohat S
  mul_mem' := F.mul_mem_Ohat hO
  one_mem' := F.one_mem_Ohat hO

theorem Ohat_eq : (F.Ohat S : Set (DA D S)) = F.co S ⁻¹' univ.pi fun _ => Zhat S := by
  ext x; simp [mem_Ohat]

theorem isOpen_Ohat : IsOpen (F.Ohat S : Set (DA D S)) := by
  rw [Ohat_eq]; exact (isOpen_set_pi finite_univ fun _ _ => isOpen_Zhat).preimage
    (F.co S).continuous

theorem isCompact_Ohat : IsCompact (F.Ohat S : Set (DA D S)) := by
  rw [Ohat_eq]
  exact (F.co S).toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Zhat)

/-- `n Ô`. -/
def nOhat (S : Finset Place) (n : ℕ) : Set (DA D S) := {x | ∀ i, F.co S x i ∈ nZhat S n}

theorem inc_mem_nOhat {n : ℕ} (hn : n ≠ 0) {x : D} : inc S x ∈ F.nOhat S n ↔ InNOS O S n x :=
  (F.inNOS_iff n hn x).symm

theorem isOpen_nOhat {n : ℕ} (hn : n ≠ 0) : IsOpen (F.nOhat S n) := by
  have : F.nOhat S n = F.co S ⁻¹' univ.pi fun _ => nZhat S n := by ext x; simp [nOhat]
  rw [this]; exact (isOpen_set_pi finite_univ fun _ _ => isOpen_nZhat hn).preimage
    (F.co S).continuous

theorem zero_mem_nOhat (n : ℕ) : (0 : DA D S) ∈ F.nOhat S n := fun i => by
  rw [map_zero]; exact zero_mem_nZhat n

theorem nOhat_subset_of_dvd {m n : ℕ} (h : m ∣ n) : F.nOhat S n ⊆ F.nOhat S m :=
  fun _ hx i => nZhat_subset_of_dvd h (hx i)

theorem exists_nOhat_subset (F : Frame O) {U : Set (DA D S)} (hU : U ∈ 𝓝 (0 : DA D S)) :
    ∃ n : ℕ, n ≠ 0 ∧ F.nOhat S n ⊆ U := by
  have : (F.co S).symm ⁻¹' U ∈ 𝓝 (0 : Fin F.n → Adeles S) :=
    (F.co S).symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [nhds_pi, Filter.mem_pi'] at this
  obtain ⟨_, t, ht, hsub⟩ := this
  choose n hn hnt using fun i => exists_nZhat_subset (ht i)
  refine ⟨(∏ i, n i), Finset.prod_ne_zero_iff.2 fun i _ => hn i, fun x hx => ?_⟩
  have : F.co S x ∈ (F.co S).symm ⁻¹' U :=
    hsub fun i _ => hnt i (nZhat_subset_of_dvd (Finset.dvd_prod_of_mem n (Finset.mem_univ i))
      (hx i))
  simpa using this

end Frame

/-! ## Closedness of `G(A_S)` -/

/-- The coordinate of `A ⊗ E` along a functional on `E`. -/
def coordE {E : Type} [AddCommGroup E] [Module ℚ E] (l : E →ₗ[ℚ] ℚ) :
    Adeles S ⊗[ℚ] E →ₗ[ℚ] Adeles S :=
  (TensorProduct.rid ℚ (Adeles S)).toLinearMap ∘ₗ l.lTensor (Adeles S)

@[simp] theorem coordE_tmul {E : Type} [AddCommGroup E] [Module ℚ E] (l : E →ₗ[ℚ] ℚ)
    (a : Adeles S) (e : E) : coordE l (a ⊗ₜ e) = l e • a := rfl

theorem eq_of_coordE {E : Type} [AddCommGroup E] [Module ℚ E] {x y : Adeles S ⊗[ℚ] E}
    (h : ∀ l, coordE l x = coordE l y) : x = y := by
  classical
  let b := Basis.ofVectorSpace ℚ E
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  have key : ∀ z : Adeles S ⊗[ℚ] E, TensorProduct.equivFinsuppOfBasisRight b z i = coordE (b.coord i) z := by
    intro z
    induction z with
    | tmul a e => simp
    | add z w hz hw => simp [hz, hw]
  rw [key, key, h]

/-- Maps into `A ⊗ E` that are finite sums of continuous multiples of constants. -/
def Tame {X E : Type} [TopologicalSpace X] [CommRing E] [Algebra ℚ E]
    (f : X → Adeles S ⊗[ℚ] E) : Prop :=
  ∃ (k : ℕ) (g : Fin k → X → Adeles S) (e : Fin k → E), (∀ i, Continuous (g i)) ∧
    ∀ x, f x = ∑ i, g i x ⊗ₜ e i

namespace Tame

variable {X E : Type} [TopologicalSpace X] [CommRing E] [Algebra ℚ E]
  {f f' : X → Adeles S ⊗[ℚ] E}

theorem of_fintype {κ : Type} [Fintype κ] (g : κ → X → Adeles S) (e : κ → E)
    (hg : ∀ i, Continuous (g i)) (hf : ∀ x, f x = ∑ i, g i x ⊗ₜ e i) : Tame f :=
  ⟨_, fun i => g ((Fintype.equivFin κ).symm i), fun i => e ((Fintype.equivFin κ).symm i),
    fun _ => hg _, fun x => (hf x).trans
      ((Fintype.equivFin κ).symm.sum_comp fun i => g i x ⊗ₜ e i).symm⟩

theorem const (e : E) : Tame (S := S) fun _ : X => (1 : Adeles S) ⊗ₜ[ℚ] e :=
  of_fintype (κ := Unit) (fun _ _ => 1) (fun _ => e) (fun _ => continuous_const) (by simp)

theorem add (h : Tame f) (h' : Tame f') : Tame fun x => f x + f' x := by
  obtain ⟨k, g, e, hg, hf⟩ := h
  obtain ⟨k', g', e', hg', hf'⟩ := h'
  exact of_fintype (Sum.elim g g') (Sum.elim e e') (Sum.rec hg hg') (by simp [hf, hf'])

theorem mul (h : Tame f) (h' : Tame f') : Tame fun x => f x * f' x := by
  obtain ⟨k, g, e, hg, hf⟩ := h
  obtain ⟨k', g', e', hg', hf'⟩ := h'
  refine of_fintype (κ := Fin k × Fin k') (fun p x => g p.1 x * g' p.2 x)
    (fun p => e p.1 * e' p.2) (fun p => (hg _).mul (hg' _)) fun x => ?_
  simp only [hf, hf', Finset.sum_mul_sum, Fintype.sum_prod_type,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem sub (h : Tame f) (h' : Tame f') : Tame fun x => f x - f' x := by
  have e : (1 : Adeles S) ⊗ₜ[ℚ] (-1 : E) = -1 := by rw [tmul_neg]; rfl
  simpa [sub_eq_add_neg, e] using h.add ((const (-1 : E)).mul h')

theorem continuous (h : Tame f) (l : E →ₗ[ℚ] ℚ) : Continuous fun x => coordE l (f x) := by
  obtain ⟨k, g, e, hg, hf⟩ := h
  simp only [hf, map_sum, coordE_tmul, Algebra.smul_def]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (hg i)

theorem isClosed_eq_one (h : Tame f) : IsClosed {x | f x = 1} := by
  have : {x | f x = 1} = ⋂ l, {x | coordE l (f x) = coordE l 1} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun e _ => by rw [e], eq_of_coordE⟩
  rw [this]
  exact isClosed_iInter fun l => isClosed_eq (h.continuous l) continuous_const

end Tame

theorem tame_entry (F : Frame O) {dg : ℕ} (φ : Splitting D dg) (r s : Fin dg) :
    Tame (S := S) fun x : DA D S => φ.baseChange (Adeles S) x r s := by
  refine Tame.of_fintype (fun i x => F.co S x i) (fun i => φ (F.b i) r s) F.continuous_co
    fun x => ?_
  conv_lhs => rw [← F.sum_co x]
  rw [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : φ.baseChange (Adeles S) (F.co S x i ⊗ₜ F.b i) =
      Matrix.scalar (Fin dg) (F.co S x i ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ)) *
        (Algebra.TensorProduct.includeRight :
          AlgebraicClosure ℚ →ₐ[ℚ] Adeles S ⊗[ℚ] AlgebraicClosure ℚ).mapMatrix (φ (F.b i)) := rfl
  rw [show F.co S x i • inc S (F.b i) = F.co S x i ⊗ₜ F.b i by simp [smul_tmul'], e,
    Matrix.scalar_apply, Matrix.diagonal_mul]
  simp

theorem Tame.sum {X E κ : Type} [TopologicalSpace X] [CommRing E] [Algebra ℚ E]
    (t : Finset κ) {f : κ → X → Adeles S ⊗[ℚ] E} (h : ∀ i ∈ t, Tame (f i)) :
    Tame fun x => ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Tame.const (S := S) (X := X) (0 : E)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Tame.prod {X E κ : Type} [TopologicalSpace X] [CommRing E] [Algebra ℚ E]
    (t : Finset κ) {f : κ → X → Adeles S ⊗[ℚ] E} (h : ∀ i ∈ t, Tame (f i)) :
    Tame fun x => ∏ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [← Algebra.TensorProduct.one_def] using Tame.const (S := S) (X := X) (1 : E)
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isClosed_nrdBase (F : Frame O) {dg : ℕ} (φ : Splitting D dg) :
    IsClosed {x : DA D S | nrdBase φ (Adeles S) x = 1} := by
  have : Tame (S := S) fun x : DA D S => nrdBase φ (Adeles S) x := by
    change Tame fun x : DA D S => (φ.baseChange (Adeles S) x).det
    simp only [Matrix.det_apply']
    refine Tame.sum _ fun σ _ => ?_
    have hc := Tame.const (S := S) (X := DA D S) (((Equiv.Perm.sign σ : ℤ)) : AlgebraicClosure ℚ)
    rw [show (1 : Adeles S) ⊗ₜ[ℚ] (((Equiv.Perm.sign σ : ℤ)) : AlgebraicClosure ℚ) =
      (((Equiv.Perm.sign σ : ℤ)) : Adeles S ⊗[ℚ] AlgebraicClosure ℚ) from
      map_intCast (Algebra.TensorProduct.includeRight :
        AlgebraicClosure ℚ →ₐ[ℚ] Adeles S ⊗[ℚ] AlgebraicClosure ℚ) _] at hc
    exact hc.mul (Tame.prod _ fun i _ => tame_entry F φ (σ i) i)
  exact this.isClosed_eq_one

end

end KernelCore.Gr
end
