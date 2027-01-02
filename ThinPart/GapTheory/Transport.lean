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

public import ThinPart.Library
import all ThinPart.Library
import all TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import all TauCeti.CategoryTheory.Exact.Equivalence
import all TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RepresentationTheory.Induction.Conjugate
import all TauCeti.Topology.Algebra.Group.Profinite.Generation
public import ThinPart.GapTheory.CartanWalk

@[expose] public section

set_option linter.all false

/-!
# Transporting Cartan families to derived representations

A `Transport ρ τ` is a Lie algebra map `D` compatible with transposition, exponentials and
conjugation.  It carries Cartan families of `ρ` to Cartan families of `τ`.  Instances: tensor
powers, the contragredient, direct sums, and conjugation on the space of all matrices.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Submodule
open NormedSpace (exp)

variable {G n m m' ι : Type*} [Group G] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype m'] [DecidableEq m'] [Fintype ι]

/-- A derived representation `τ` of `ρ`. -/
structure Transport (ρ : G →* Matrix n n ℝ) (τ : G →* Matrix m m ℝ) where
  D : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ
  map_brk : ∀ X Y, D (brk X Y) = brk (D X) (D Y)
  map_transpose : ∀ X, (D X)ᵀ = D Xᵀ
  map_exp : ∀ (g : G) (X : Matrix n n ℝ), ρ g = exp X → τ g = exp (D X)
  intertwine : ∀ (g : G) (X Y : Matrix n n ℝ), ρ g * X = Y * ρ g → τ g * D X = D Y * τ g

namespace Transport

variable {ρ : G →* Matrix n n ℝ} {τ : G →* Matrix m m ℝ} {τ' : G →* Matrix m' m' ℝ}

theorem conjLin_eq' (T : Transport ρ τ) (g : G) (X : Matrix n n ℝ) :
    conjLin τ g (T.D X) = T.D (conjLin ρ g X) :=
  conjLin_eq (T.intertwine g _ _ (rep_mul_eq_conj ρ g X))

/-- The identity transport. -/
def refl (ρ : G →* Matrix n n ℝ) : Transport ρ ρ :=
  ⟨LinearMap.id, fun _ _ => rfl, fun _ => rfl, fun _ _ h => h, fun _ _ _ h => h⟩

/-- Composition of transports. -/
def comp (T' : Transport τ τ') (T : Transport ρ τ) : Transport ρ τ' where
  D := T'.D ∘ₗ T.D
  map_brk X Y := by simp only [LinearMap.comp_apply, T.map_brk, T'.map_brk]
  map_transpose X := by simp only [LinearMap.comp_apply, T.map_transpose, T'.map_transpose]
  map_exp g X h := T'.map_exp g _ (T.map_exp g X h)
  intertwine g X Y h := T'.intertwine g _ _ (T.intertwine g X Y h)

end Transport

/-- Transport of a Cartan family. -/
def CartanFam.map {ρ : G →* Matrix n n ℝ} {τ : G →* Matrix m m ℝ} (C : CartanFam ι ρ)
    (T : Transport ρ τ) : CartanFam ι τ where
  A i := T.D (C.A i)
  symm i := by rw [T.map_transpose, C.symm]
  gen3 := C.gen3.map _ T.map_brk
  ex := C.ex
  ex_spec i t := by rw [T.map_exp _ _ (C.ex_spec i t), map_smul]
  conj g i := by rw [T.conjLin_eq']; exact map_mem_lieSpan _ T.map_brk (C.conj g i)

/-! ### Tensor powers -/

/-- Transport to a tensor power. -/
def Transport.tensor (ρ : G →* Matrix n n ℝ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Transport ρ ((tpowHom κ).comp ρ) where
  D := tder κ
  map_brk := tder_brk
  map_transpose := tder_transpose
  map_exp g X h := by rw [MonoidHom.comp_apply, h, tpowHom_mexp]
  intertwine g X Y h := tpowHom_mul_tder h

/-! ### The contragredient -/

/-- The contragredient representation. -/
def dualRep (ρ : G →* Matrix n n ℝ) : G →* Matrix n n ℝ where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp [transpose_mul]

theorem dualRep_apply (ρ : G →* Matrix n n ℝ) (g : G) : dualRep ρ g = (ρ g⁻¹)ᵀ := rfl

/-- Transport to the contragredient. -/
def Transport.dual (ρ : G →* Matrix n n ℝ) : Transport ρ (dualRep ρ) where
  D := -(transposeLinearEquiv n n ℝ ℝ).toLinearMap
  map_brk X Y := by simp [brk, transpose_mul]
  map_transpose X := rfl
  map_exp g X h := by
    rw [dualRep_apply, rep_inv_eq h, ← Matrix.exp_transpose]; rfl
  intertwine g X Y h := by
    have e : conjLin ρ g X = Y := conjLin_eq h
    have e2 : ρ g⁻¹ * Y = X * ρ g⁻¹ := by
      rw [← e, conjLin_apply, ← mul_assoc, ← mul_assoc, rep_inv_mul, one_mul]
    change (ρ g⁻¹)ᵀ * -Xᵀ = -Yᵀ * (ρ g⁻¹)ᵀ
    rw [mul_neg, neg_mul, ← transpose_mul, ← transpose_mul, e2]

/-! ### Direct sums -/

/-- The direct sum of two representations. -/
def sumRep (τ : G →* Matrix m m ℝ) (τ' : G →* Matrix m' m' ℝ) : G →* Matrix (m ⊕ m') (m ⊕ m') ℝ where
  toFun g := fromBlocks (τ g) 0 0 (τ' g)
  map_one' := by simp
  map_mul' g h := by simp [fromBlocks_multiply]

/-- Block diagonal embedding. -/
def blockDiag : Matrix m m ℝ × Matrix m' m' ℝ →ₐ[ℝ] Matrix (m ⊕ m') (m ⊕ m') ℝ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by simp [fromBlocks_multiply]
  map_zero' := fromBlocks_zero
  map_add' p q := by simp [fromBlocks_add]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, ← fromBlocks_one, fromBlocks_smul]

theorem blockDiag_apply (X : Matrix m m ℝ) (Y : Matrix m' m' ℝ) :
    blockDiag (X, Y) = fromBlocks X 0 0 Y := rfl

theorem mexp_blockDiag (X : Matrix m m ℝ) (Y : Matrix m' m' ℝ) :
    exp (fromBlocks X 0 0 Y) = fromBlocks (exp X) 0 0 (exp Y) := by
  have hc : Continuous fun p : Matrix m m ℝ × Matrix m' m' ℝ => blockDiag p :=
    (blockDiag (m := m) (m' := m')).toLinearMap.continuous_of_finiteDimensional
  have h1 := ((hasSum_mexp X).prodMk (hasSum_mexp Y)).map
    (blockDiag (m := m) (m' := m')).toRingHom.toAddMonoidHom hc
  refine (hasSum_mexp _).unique ?_
  convert h1 using 1
  · funext k
    change _ = blockDiag _
    rw [← blockDiag_apply, ← map_pow, ← map_smul]; rfl
  · rfl

/-- Transport to a direct sum. -/
def Transport.sum {ρ : G →* Matrix n n ℝ} {τ : G →* Matrix m m ℝ} {τ' : G →* Matrix m' m' ℝ}
    (T : Transport ρ τ) (T' : Transport ρ τ') : Transport ρ (sumRep τ τ') where
  D := blockDiag.toLinearMap ∘ₗ T.D.prod T'.D
  map_brk X Y := by
    change blockDiag (T.D _, T'.D _) = blockDiag (T.D X, T'.D X) * blockDiag (T.D Y, T'.D Y) -
      blockDiag (T.D Y, T'.D Y) * blockDiag (T.D X, T'.D X)
    rw [← map_mul, ← map_mul, ← map_sub, T.map_brk, T'.map_brk]; rfl
  map_transpose X := by
    change (fromBlocks (T.D X) 0 0 (T'.D X))ᵀ = fromBlocks (T.D Xᵀ) 0 0 (T'.D Xᵀ)
    rw [fromBlocks_transpose, T.map_transpose, T'.map_transpose]; simp
  map_exp g X h := by
    change fromBlocks (τ g) 0 0 (τ' g) = exp (fromBlocks (T.D X) 0 0 (T'.D X))
    rw [mexp_blockDiag, T.map_exp g X h, T'.map_exp g X h]
  intertwine g X Y h := by
    change fromBlocks (τ g) 0 0 (τ' g) * fromBlocks (T.D X) 0 0 (T'.D X) =
      fromBlocks (T.D Y) 0 0 (T'.D Y) * fromBlocks (τ g) 0 0 (τ' g)
    simp [fromBlocks_multiply, T.intertwine g X Y h, T'.intertwine g X Y h]

/-! ### Conjugation on matrices -/

variable (n) in
/-- Flattening a matrix. -/
def flat : Matrix n n ℝ ≃ₗ[ℝ] (n × n → ℝ) where
  toFun X p := X p.1 p.2
  invFun v := of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (n) in
/-- Endomorphisms of the space of matrices as matrices. -/
noncomputable def opMat : Module.End ℝ (Matrix n n ℝ) →ₐ[ℝ] Matrix (n × n) (n × n) ℝ :=
  (LinearMap.toMatrixAlgEquiv' (R := ℝ) (n := n × n)).toAlgHom.comp
    ((flat n).conjAlgEquiv ℝ).toAlgHom

theorem opMat_mulVec (f : Module.End ℝ (Matrix n n ℝ)) (X : Matrix n n ℝ) :
    opMat n f *ᵥ flat n X = flat n (f X) := by
  change LinearMap.toMatrixAlgEquiv' ((flat n).conj f) *ᵥ _ = _
  exact LinearMap.toMatrix'_mulVec _ _

theorem opMat_ext {M N : Matrix (n × n) (n × n) ℝ}
    (h : ∀ X : Matrix n n ℝ, M *ᵥ flat n X = N *ᵥ flat n X) : M = N :=
  ext_iff_mulVec.2 fun v => h ((flat n).symm v)

theorem opMat_apply (f : Module.End ℝ (Matrix n n ℝ)) (p q : n × n) :
    opMat n f p q = f (single q.1 q.2 1) p.1 p.2 := by
  have : flat n (single q.1 q.2 1) = Pi.single q 1 := by
    funext r
    change single q.1 q.2 (1 : ℝ) r.1 r.2 = _
    by_cases h : r = q
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, single_apply_of_ne]
      rintro ⟨h1, h2⟩; exact h (Prod.ext h1.symm h2.symm)
  have := congrFun (opMat_mulVec f (single q.1 q.2 1)) p
  rw [‹flat n _ = _›, mulVec_single_one] at this
  exact this

/-- Left multiplication. -/
def lmul (X : Matrix n n ℝ) : Module.End ℝ (Matrix n n ℝ) := LinearMap.mulLeft ℝ X
/-- Right multiplication. -/
def rmul (X : Matrix n n ℝ) : Module.End ℝ (Matrix n n ℝ) := LinearMap.mulRight ℝ X

theorem lmul_apply (X Y : Matrix n n ℝ) : lmul X Y = X * Y := rfl
theorem rmul_apply (X Y : Matrix n n ℝ) : rmul X Y = Y * X := rfl

/-- Left multiplication as an algebra map. -/
noncomputable def lmulHom : Matrix n n ℝ →ₐ[ℝ] Matrix (n × n) (n × n) ℝ :=
  (opMat n).comp (Algebra.lmul ℝ (Matrix n n ℝ))

theorem lmulHom_mulVec (X Y : Matrix n n ℝ) : lmulHom X *ᵥ flat n Y = flat n (X * Y) :=
  opMat_mulVec _ Y

/-- Right multiplication by `Xᵀ` as an algebra map. -/
noncomputable def rmulTHom : Matrix n n ℝ →ₐ[ℝ] Matrix (n × n) (n × n) ℝ :=
  (opMat n).comp
    { toFun := fun X => rmul Xᵀ
      map_one' := by ext Y : 1; simp [rmul_apply]
      map_mul' := fun X Z => by ext Y : 1; simp [rmul_apply, transpose_mul, mul_assoc]
      map_zero' := by ext Y : 1; simp [rmul_apply]
      map_add' := fun X Z => by ext Y : 1; simp [rmul_apply, mul_add]
      commutes' := fun c => by
        ext Y : 1; simp [rmul_apply, Algebra.algebraMap_eq_smul_one] }

theorem rmulTHom_mulVec (X Y : Matrix n n ℝ) : rmulTHom X *ᵥ flat n Y = flat n (Y * Xᵀ) :=
  opMat_mulVec _ Y

/-- The adjoint action on all matrices. -/
noncomputable def adMat : Matrix n n ℝ →ₗ[ℝ] Matrix (n × n) (n × n) ℝ :=
  lmulHom.toLinearMap - rmulTHom.toLinearMap ∘ₗ (transposeLinearEquiv n n ℝ ℝ).toLinearMap

theorem adMat_apply (X : Matrix n n ℝ) : adMat X = lmulHom X - rmulTHom Xᵀ := rfl

theorem adMat_mulVec (X Y : Matrix n n ℝ) : adMat X *ᵥ flat n Y = flat n (brk X Y) := by
  rw [adMat_apply, sub_mulVec, lmulHom_mulVec, rmulTHom_mulVec, transpose_transpose]; rfl

theorem commute_lmul_rmul (X Y : Matrix n n ℝ) : Commute (lmulHom X) (rmulTHom Y) :=
  opMat_ext fun Z => by
    simp only [← mulVec_mulVec, lmulHom_mulVec, rmulTHom_mulVec, mul_assoc]

/-- The conjugation representation on all matrices. -/
noncomputable def conjRep (ρ : G →* Matrix n n ℝ) : G →* Matrix (n × n) (n × n) ℝ where
  toFun g := lmulHom (ρ g) * rmulTHom (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by
    rw [_root_.mul_inv_rev, map_mul ρ g, map_mul ρ h⁻¹, transpose_mul, map_mul lmulHom,
      map_mul rmulTHom, mul_assoc, mul_assoc, ← mul_assoc (lmulHom (ρ h)),
      (commute_lmul_rmul (ρ h) _).eq, mul_assoc]

theorem conjRep_mulVec (ρ : G →* Matrix n n ℝ) (g : G) (Y : Matrix n n ℝ) :
    conjRep ρ g *ᵥ flat n Y = flat n (conjLin ρ g Y) := by
  change (lmulHom (ρ g) * rmulTHom (ρ g⁻¹)ᵀ) *ᵥ _ = _
  rw [← mulVec_mulVec, rmulTHom_mulVec, lmulHom_mulVec, transpose_transpose, conjLin_apply,
    mul_assoc]

theorem lmulHom_apply (X : Matrix n n ℝ) (p q : n × n) :
    lmulHom X p q = if q.2 = p.2 then X p.1 q.1 else 0 := by
  change opMat n (lmul X) p q = _
  rw [opMat_apply, lmul_apply]
  split_ifs with h
  · rw [← h, mul_single_apply_same, mul_one]
  · simp [Matrix.mul_apply, h]

theorem rmulTHom_apply (X : Matrix n n ℝ) (p q : n × n) :
    rmulTHom X p q = if q.1 = p.1 then X p.2 q.2 else 0 := by
  change opMat n (rmul Xᵀ) p q = _
  rw [opMat_apply, rmul_apply]
  split_ifs with h
  · rw [← h, single_mul_apply_same, one_mul]; rfl
  · simp [Matrix.mul_apply, h]

/-- Transport to the conjugation representation. -/
noncomputable def Transport.conj (ρ : G →* Matrix n n ℝ) : Transport ρ (conjRep ρ) where
  D := adMat
  map_brk X Y := opMat_ext fun Z => by
    rw [show brk (adMat X) (adMat Y) = adMat X * adMat Y - adMat Y * adMat X from rfl,
      sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [adMat_mulVec, ← map_sub]
    congr 1; simp only [brk]; noncomm_ring
  map_transpose X := by
    ext p q
    simp only [transpose_apply, adMat_apply, Matrix.sub_apply, lmulHom_apply, rmulTHom_apply,
      transpose_transpose]
    simp only [eq_comm (a := p.2), eq_comm (a := p.1)]
  map_exp g X h := by
    change lmulHom (ρ g) * rmulTHom (ρ g⁻¹)ᵀ = _
    rw [rep_inv_eq h, h, ← Matrix.exp_transpose, transpose_neg, map_mexp, map_mexp,
      map_neg rmulTHom, ← Matrix.exp_add_of_commute _ _ (commute_lmul_rmul X Xᵀ).neg_right,
      adMat_apply, sub_eq_add_neg]
  intertwine g X Y h := opMat_ext fun Z => by
    simp only [← mulVec_mulVec, adMat_mulVec, conjRep_mulVec, conjLin_brk, conjLin_eq h]

/-- A subspace of matrices as a subspace of vectors. -/
def flatSub (W : Submodule ℝ (Matrix n n ℝ)) : Submodule ℝ (n × n → ℝ) :=
  W.map (flat n).toLinearMap

theorem flat_mem_flatSub {W : Submodule ℝ (Matrix n n ℝ)} {X : Matrix n n ℝ} :
    flat n X ∈ flatSub W ↔ X ∈ W := by
  simp [flatSub]

theorem pres_adMat_iff {X : Matrix n n ℝ} {W : Submodule ℝ (Matrix n n ℝ)} :
    Pres (adMat X) (flatSub W) ↔ ∀ Y ∈ W, brk X Y ∈ W := by
  constructor
  · intro h Y hY
    have := h _ (flat_mem_flatSub.2 hY)
    rwa [adMat_mulVec, flat_mem_flatSub] at this
  · rintro h _ ⟨Y, hY, rfl⟩
    change adMat X *ᵥ flat n Y ∈ _
    rw [adMat_mulVec, flat_mem_flatSub]; exact h Y hY

theorem carries_conjRep_iff {ρ : G →* Matrix n n ℝ} {g : G}
    {W W' : Submodule ℝ (Matrix n n ℝ)} :
    Carries (conjRep ρ) g (flatSub W) (flatSub W') ↔ ∀ Y, conjLin ρ g Y ∈ W' ↔ Y ∈ W := by
  constructor
  · intro h Y
    have := h (flat n Y)
    rwa [conjRep_mulVec, flat_mem_flatSub, flat_mem_flatSub] at this
  · intro h v
    obtain ⟨Y, rfl⟩ := (flat n).surjective v
    rw [conjRep_mulVec, flat_mem_flatSub, flat_mem_flatSub]; exact h Y

theorem CartanFam.moves_conj_iff {ρ : G →* Matrix n n ℝ} (C : CartanFam ι ρ)
    {W : Submodule ℝ (Matrix n n ℝ)} :
    (C.map (Transport.conj ρ)).Moves (flatSub W) ↔ ∃ i, ∃ Y ∈ W, brk (C.A i) Y ∉ W := by
  change (∃ i, ¬ Pres (adMat (C.A i)) (flatSub W)) ↔ _
  simp [pres_adMat_iff]

theorem measurable_conjRep [MeasurableSpace G] [MeasurableInv G] {ρ : G →* Matrix n n ℝ}
    (hρ : ∀ i j, Measurable fun x => ρ x i j) (p q : n × n) :
    Measurable fun x => conjRep ρ x p q := by
  have e : ∀ x, conjRep ρ x p q = ρ x p.1 q.1 * ρ x⁻¹ q.2 p.2 := fun x => by
    change (opMat n (lmul (ρ x)) * opMat n (rmul (ρ x⁻¹)ᵀᵀ)) p q = _
    rw [← map_mul, opMat_apply, transpose_transpose]
    change (ρ x * (Matrix.single q.1 q.2 (1 : ℝ) * ρ x⁻¹)) p.1 p.2 = _
    rw [← mul_assoc, Matrix.mul_apply, Finset.sum_eq_single q.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk; simp [Matrix.mul_apply, Ne.symm hk]
    · simp
  simp only [e]
  exact (hρ _ _).mul ((hρ _ _).comp measurable_inv)

theorem measurable_tpowHom [MeasurableSpace G] {ρ : G →* Matrix n n ℝ}
    (hρ : ∀ i j, Measurable fun x => ρ x i j) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f f' : κ → n) : Measurable fun x => (tpowHom κ).comp ρ x f f' :=
  Finset.measurable_fun_prod _ fun i _ => hρ (f i) (f' i)

/-- Left multiplication on all matrices. -/
noncomputable def leftRep (ρ : G →* Matrix n n ℝ) : G →* Matrix (n × n) (n × n) ℝ :=
  (lmulHom (n := n)).toRingHom.toMonoidHom.comp ρ

/-- Transport to left multiplication. -/
noncomputable def Transport.left (ρ : G →* Matrix n n ℝ) : Transport ρ (leftRep ρ) where
  D := lmulHom.toLinearMap
  map_brk X Y := by
    change lmulHom (X * Y - Y * X) = lmulHom X * lmulHom Y - lmulHom Y * lmulHom X
    rw [map_sub, map_mul, map_mul]
  map_transpose X := by
    ext p q
    change lmulHom X q p = lmulHom Xᵀ p q
    simp only [lmulHom_apply, transpose_apply, eq_comm (a := p.2)]
  map_exp g X h := by change lmulHom (ρ g) = _; rw [h, map_mexp]; rfl
  intertwine g X Y h := by
    change lmulHom (ρ g) * lmulHom X = lmulHom Y * lmulHom (ρ g)
    rw [← map_mul, ← map_mul, h]

theorem pres_lmulHom_iff {X : Matrix n n ℝ} {W : Submodule ℝ (Matrix n n ℝ)} :
    Pres (lmulHom X) (flatSub W) ↔ ∀ Y ∈ W, X * Y ∈ W := by
  constructor
  · intro h Y hY
    have := h _ (flat_mem_flatSub.2 hY)
    rwa [lmulHom_mulVec, flat_mem_flatSub] at this
  · rintro h _ ⟨Y, hY, rfl⟩
    change lmulHom X *ᵥ flat n Y ∈ _
    rw [lmulHom_mulVec, flat_mem_flatSub]; exact h Y hY

theorem measurable_leftRep [MeasurableSpace G] {ρ : G →* Matrix n n ℝ}
    (hρ : ∀ i j, Measurable fun x => ρ x i j) (p q : n × n) :
    Measurable fun x => leftRep ρ x p q := by
  change Measurable fun x => lmulHom (ρ x) p q
  simp only [lmulHom_apply]
  by_cases h : q.2 = p.2
  · simp only [h, ite_true]; exact hρ _ _
  · simp only [h, ite_false]; exact measurable_const

end GapTheory
