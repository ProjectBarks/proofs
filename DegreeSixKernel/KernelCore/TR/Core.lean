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
public import DegreeSixKernel.KernelCore.DT.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Transfer of a homomorphism through a Galois splitting field. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.TR

open TensorProduct KernelCore.DT KernelCore.DT.Flt Module

noncomputable section
variable {k K D : Type} [Field k] [Field K] [Algebra k K] [DivisionRing D] [Algebra k D]
  {f n : ℕ}

/-! ### The regular representation -/

/-- Scalar matrices. -/
abbrev up (f : ℕ) : Mx f k →ₐ[k] Mx f D := (Algebra.ofId k D).mapMatrix

/-- `K ⊗ D → M_f(D)`. -/
def rep (b : Basis (Fin f) k K) : K ⊗[k] D →ₐ[k] Mx f D :=
  Algebra.TensorProduct.lift ((up f).comp (Algebra.leftMulMatrix b)) (Matrix.scalarAlgHom _ k)
    fun c x ↦ by
      change up f _ * Matrix.scalar _ x = Matrix.scalar _ x * up f _
      ext i j
      simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact Algebra.commutes _ _

theorem rep_tmul (b : Basis (Fin f) k K) (c : K) (x : D) :
    rep b (c ⊗ₜ x) = up f (Algebra.leftMulMatrix b c) * Matrix.scalar _ x := rfl

theorem rep_apply (b : Basis (Fin f) k K) (c : K) (x : D) (i j : Fin f) :
    rep b (c ⊗ₜ x) i j = Algebra.leftMulMatrix b c i j • x := by
  rw [rep_tmul, Matrix.scalar_apply, Matrix.mul_diagonal, Algebra.smul_def]; rfl

/-- The Galois action on `K ⊗ D`. -/
abbrev gal (σ : K ≃ₐ[k] K) : K ⊗[k] D →ₐ[k] K ⊗[k] D :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k D)

/-- The matrix of `σ`. -/
def gm (b : Basis (Fin f) k K) (σ : K ≃ₐ[k] K) : Mx f k := LinearMap.toMatrix b b σ.toLinearMap

theorem gm_mul (b : Basis (Fin f) k K) (σ : K ≃ₐ[k] K) : gm b σ * gm b σ.symm = 1 := by
  rw [gm, gm, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_one b]
  congr 1; ext x; simp

theorem gm_comm (b : Basis (Fin f) k K) (σ : K ≃ₐ[k] K) (c : K) :
    gm b σ * Algebra.leftMulMatrix b c = Algebra.leftMulMatrix b (σ c) * gm b σ := by
  rw [gm, Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_mul,
    ← LinearMap.toMatrix_mul]
  congr 1; ext x; simp

theorem rep_gal (b : Basis (Fin f) k K) (σ : K ≃ₐ[k] K) (w : K ⊗[k] D) :
    up f (gm b σ) * rep b w = rep b (gal σ w) * up f (gm b σ) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul, rep_tmul, rep_tmul, ← mul_assoc, ← map_mul, gm_comm,
      map_mul, mul_assoc, mul_assoc]
    congr 1
    ext i j
    simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact Algebra.commutes _ _

/-! ### Continuity -/

section Cont
variable {A : Type} [DivisionRing A] [Algebra k A]

variable (k) in
/-- Every linear map `K → A` is continuous. -/
def Cont (G : Flt K) (F : Flt A) : Prop :=
  ∀ φ : K →ₗ[k] A, ∃ b, ∀ a c, G.sm (a + b) c → F.sm a (φ c)

theorem Cont.hom {G : Flt K} {F : Flt A} (h : Cont k G F) (φ : Mx n K →ₐ[k] Mx f A) :
    ∃ b, ∀ a X, G.mnr (a + b) X → F.mnr a (φ X) := by
  choose b hb using fun p : (Fin n × Fin n) × (Fin f × Fin f) ↦
    h ((Matrix.entryLinearMap k A p.2.1 p.2.2).comp
      (φ.toLinearMap.comp (Matrix.singleLinearMap k p.1.1 p.1.2)))
  refine ⟨Finset.univ.sup b, fun a X hX i j ↦ ?_⟩
  rw [← map_one φ, ← map_sub, Matrix.matrix_eq_sum_single (X - 1), map_sum, Matrix.sum_apply]
  refine F.sum _ fun s _ ↦ ?_
  rw [map_sum, Matrix.sum_apply]
  exact F.sum _ fun t _ ↦ hb ((s, t), (i, j)) (a + 1) _
    (G.mono (by have := Finset.le_sup (f := b) (Finset.mem_univ ((s, t), (i, j))); omega)
      (hX s t))

/-- Linear maps between filtrations with the same natural uniformizer are continuous if the
unit ball of the source is controlled by finitely many elements. -/
theorem cont_of {G : Flt K} {F : Flt A} (m : ℕ) (hG : G.π = m) (hF : F.π = m) {ι : Type}
    [Fintype ι] (s : ι → K) (b : ℕ)
    (hs : ∀ c, G.sm 0 c → ∃ a : ι → k, (m : K) ^ b * c = ∑ i, a i • s i ∧
      ∀ i x, F.sm 0 x → F.sm 0 (a i • x)) : Cont k G F := fun φ ↦ by
  obtain ⟨d, hd⟩ := F.exists_bd_all fun i ↦ φ (s i)
  rw [hF] at hd
  have key (r : ℕ) (c : K) : φ ((m : K) ^ r * c) = (m : A) ^ r * φ c := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  have h0 (c : K) (hc : G.sm 0 c) : F.sm 0 (F.π ^ (d + b) * φ c) := by
    obtain ⟨a, ha, ha'⟩ := hs c hc
    rw [hF, pow_add, mul_assoc, ← key, ha, map_sum, Finset.mul_sum]
    refine F.sum _ fun i _ ↦ ?_
    rw [map_smul, mul_smul_comm]; exact ha' i _ (hd i)
  refine ⟨d + b, fun a c hc ↦ ?_⟩
  have := F.sm_scale (k := a) (h0 _ (G.sm_rescale (k := 0) (by rwa [zero_add])))
  rwa [hF, ← key, ← hG, mul_inv_cancel_left₀ (G.π_pow_ne _)] at this

end Cont

/-! ### Factorization -/

variable {G : Flt K} {F : Flt D} {Q : Type} [CommGroup Q]

theorem hom_pow (θ : Hom G Q) {x : K} (hx : G.nr (θ.k₀ + 1) x) (r : ℕ) :
    G.nr (θ.k₀ + 1) (x ^ r) ∧ θ.φ (x ^ r) = θ.φ x ^ r := by
  induction r with
  | zero => exact ⟨by simpa using G.nr_one _, by rw [pow_zero, pow_zero, θ.one]⟩
  | succ r ih => exact ⟨by rw [pow_succ]; exact G.nr_mul ih.1 hx,
      by rw [pow_succ, pow_succ, θ.mul ih.1 hx, ih.2]⟩

/-- A homomorphism on `Dˣ` near `1`, transferred to `K ⊗ D`, factors through the determinant
by a Galois-invariant homomorphism. -/
theorem exists_factor (hc : Cont k G F) (hc' : Cont k G G) (b : Basis (Fin f) k K)
    (e : K ⊗[k] D ≃ₐ[K] Mx (n + 1) K) (σ : K ≃ₐ[k] K)
    (hσ : ∀ w, (e (gal σ w)).det = σ (e w).det) (H : Hom F Q) :
    ∃ (θ : Hom G Q) (j : ℕ), θ.k₀ ≤ j ∧ (∀ w, G.mnr j (e w) →
      G.nr (j + 1) (e w).det ∧ H.det (rep b w) = θ.φ (e w).det) ∧
      ∀ a, G.nr (θ.k₀ + 1) a → θ.φ (σ a) = θ.φ a := by
  let φ : Mx (n + 1) K →ₐ[k] Mx f D := (rep b).comp (e.symm.toAlgHom.restrictScalars k)
  let ψ : Mx (n + 1) K →ₐ[k] Mx (n + 1) K :=
    (e.toAlgHom.restrictScalars k).comp ((gal σ).comp (e.symm.toAlgHom.restrictScalars k))
  obtain ⟨c, hnr⟩ := hc.hom φ
  obtain ⟨c', hnr'⟩ := hc'.hom ψ
  obtain ⟨k₁, -, h₁⟩ := H.det_mul f
  let M : MHom G (n + 1) Q :=
    { ψ := fun X ↦ H.det (φ X)
      k₀ := k₁ + c
      mul := fun hX hY ↦ by rw [map_mul]; exact h₁ _ _ (hnr _ _ hX) (hnr _ _ hY)
      conj := fun g g' h h' ↦ by
        obtain ⟨k, hk⟩ := H.det_conj (g := φ g) (g' := φ g')
          (by rw [← map_mul, h, map_one]) (by rw [← map_mul, h', map_one])
        exact ⟨k + c, fun X hX ↦ by rw [map_mul, map_mul]; exact hk _ (hnr _ _ hX)⟩ }
  obtain ⟨k₂, hk₂, h₂⟩ := M.factor
  have h₂' : ∀ w, G.mnr k₂ (e w) → H.det (rep b w) = M.top (e w).det := fun w hw ↦ by
    have := h₂ _ hw
    rw [piv_eq_det hw] at this
    simpa [M, φ] using this
  have g1 : up (D := D) f (gm b σ) * up f (gm b σ.symm) = 1 := by rw [← map_mul, gm_mul, map_one]
  have g2 : up (D := D) f (gm b σ.symm) * up f (gm b σ) = 1 := by
    rw [← map_mul, show gm b σ.symm * gm b σ = 1 from gm_mul b σ.symm, map_one]
  obtain ⟨k₃, h₃⟩ := H.det_conj g1 g2
  refine ⟨⟨M.top, k₂ + k₃ + c + c', fun ha hb ↦ M.top_mul (G.nr_mono (by omega) ha)
    (G.nr_mono (by omega) hb)⟩, k₂ + k₃ + c + c', le_rfl,
    fun w hw ↦ ⟨?_, h₂' w (hw.mono (by omega))⟩, fun a ha ↦ ?_⟩
  · rw [← piv_eq_det hw]; exact hw.piv
  · have hd : G.mnr (k₂ + k₃ + c + c') (dg a (1 : Mx n K)) := mnr_dg.2 ⟨ha, mnr_one⟩
    have hdet : (dg a (1 : Mx n K)).det = a := by simp [det_dg]
    have h4 := h₃ _ (hnr _ _ (hd.mono (show k₃ + c ≤ _ by omega)))
    have h5 := h₂' (gal σ (e.symm (dg a 1))) (hnr' _ _ (hd.mono (show k₂ + c' ≤ _ by omega)))
    change H.det (up f (gm b σ) * rep b (e.symm _) * _) = M.top a at h4
    rw [rep_gal, mul_assoc, g1, mul_one, h5, hσ, AlgEquiv.apply_symm_apply, hdet] at h4
    exact h4

/-! ### The compositum -/

section Comp
variable {L E : Type} [Field L] [Algebra k L] [Field E] [Algebra L E] [Algebra K E]
  [Algebra k E] [IsScalarTower k L E] [IsScalarTower k K E] [FiniteDimensional L E]

theorem map_smul_emb (q : k) (c : K) :
    algebraMap K E (q • c) = algebraMap k L q • algebraMap K E c := by
  rw [algebraMap_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply]

theorem exists_basis (b : Basis (Fin f) k K)
    (hE : IntermediateField.adjoin L (Set.range (algebraMap K E)) = ⊤)
    (hf : finrank L E = f) : ∃ bE : Basis (Fin f) L E, ∀ i, bE i = algebraMap K E (b i) := by
  let v : Fin f → E := fun i ↦ algebraMap K E (b i)
  have hK : ∀ c : K, algebraMap K E c ∈ Submodule.span L (Set.range v) := fun c ↦ by
    rw [← b.sum_repr c, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul_emb (L := L)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : Submodule.span L (Set.range v) = Submodule.span L (Set.range (algebraMap K E)) :=
    le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
      (Submodule.span_le.2 (by rintro _ ⟨c, rfl⟩; exact hK c))
  have htop : ⊤ ≤ Submodule.span L (Set.range v) := by
    rw [hspan]
    have : Algebra.adjoin L (Set.range (algebraMap K E)) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x, hE]; rfl
    have h2 := Algebra.adjoin_eq_span L (Set.range (algebraMap K E))
    rw [this, Algebra.top_toSubmodule] at h2
    rw [h2]
    refine Submodule.span_mono ?_
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx; obtain ⟨d, rfl⟩ := hy
      exact ⟨c * d, map_mul _ _ _⟩
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v htop (by simp [hf]), fun i ↦ by simp [v]⟩

variable (b : Basis (Fin f) k K) (bE : Basis (Fin f) L E) (hb : ∀ i, bE i = algebraMap K E (b i))
  (j : L →ₐ[k] D)

/-- The image of `z ∈ E` in `K ⊗ D`. -/
def emb (z : E) : K ⊗[k] D := ∑ i, b i ⊗ₜ j (bE.repr z i)

theorem emb_sub (z w : E) : emb b bE j (z - w) = emb b bE j z - emb b bE j w := by
  simp [emb, tmul_sub, Finset.sum_sub_distrib]

theorem repr_emb (hb : ∀ i, bE i = algebraMap K E (b i)) (c : K) (s : Fin f) :
    bE.repr (algebraMap K E c) s = algebraMap k L (b.repr c s) := by
  have key : algebraMap K E c = ∑ l, algebraMap k L (b.repr c l) • bE l := by
    conv_lhs => rw [← b.sum_repr c]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hb, map_smul_emb (L := L)]
  rw [key, bE.repr_sum_self]

include hb in
theorem rep_emb (z : E) : rep b (emb b bE j z) = (Algebra.leftMulMatrix bE z).map j := by
  have h1 : Algebra.leftMulMatrix bE z = ∑ i, bE.repr z i • Algebra.leftMulMatrix bE (bE i) := by
    conv_lhs => rw [← bE.sum_repr z]
    simp only [map_sum, map_smul]
  ext s t
  rw [emb, map_sum, Matrix.sum_apply, Matrix.map_apply, h1, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : Algebra.leftMulMatrix bE (bE i) s t =
      algebraMap k L (Algebra.leftMulMatrix b (b i) s t) := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, hb,
      ← map_mul, repr_emb b bE hb]
  rw [rep_apply, Matrix.smul_apply, h2, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul]

include hb in
theorem emb_one : emb b bE j 1 = 1 := by
  have h : ∀ i, (b i ⊗ₜ[k] j (bE.repr 1 i)) = (b.repr 1 i • b i) ⊗ₜ 1 := fun i ↦ by
    rw [← map_one (algebraMap K E), repr_emb b bE hb, j.commutes,
      Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']
  simp only [emb, h, ← sum_tmul, b.sum_repr]; rfl

end Comp

end
end KernelCore.TR
end
