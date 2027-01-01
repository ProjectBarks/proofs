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

public import OddDegreeKernel.Orders.Level
import all OddDegreeKernel.Orders.Level

/-!  # Matrix models at split places and at infinity -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Ord

open Inputs OddDegreeKernel NumberField TensorProduct Module WithZero Polynomial LayerPart.Ord

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Matrices with deep entries -/

/-- Every entry of `A` has depth at least `n`. -/
def MDp {d : ℕ} (v : Place) (n : ℤ) (A : Mat d (Kv v)) : Prop := ∀ i j, VDeep v n (A i j)

/-- The ring of integral matrices. -/
def matO (v : Place) (d : ℕ) : Subring (Mat d (Kv v)) where
  carrier := {A | ∀ i j, VDeep v 0 (A i j)}
  mul_mem' ha hb i j := by
    rw [Matrix.mul_apply]; exact vdeep_sum _ fun l _ ↦ vd_mul0 (ha i l) (hb l j)
  one_mem' i j := by
    rw [Matrix.one_apply]; split_ifs
    exacts [vdeep_one, vdeep_null _]
  add_mem' ha hb i j := vd_add (ha i j) (hb i j)
  zero_mem' _ _ := vdeep_null _
  neg_mem' ha i j := vd_neg (ha i j)

theorem sum_single {d : ℕ} {K : Type} [CommRing K] (A : Mat d K) :
    ∑ p : Fin d × Fin d, A p.1 p.2 • Matrix.single p.1 p.2 (1 : K) = A := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and]

theorem exists_dp_of_mdp (f : Mat Z.n (Kv v) →ₗ[Kv v] Z.Dv v) :
    ∃ k : ℕ, ∀ A, (∀ i j, VDeep v 0 (A i j)) → Dp v (-k) (f A) := by
  obtain ⟨m, hm⟩ := exists_dp_all fun p : Fin Z.n × Fin Z.n ↦ f (Matrix.single p.1 p.2 1)
  refine ⟨m, fun A hA ↦ ?_⟩
  rw [← sum_single A, map_sum]
  refine dp_sum _ fun p _ ↦ ?_
  rw [map_smul]
  exact (hm p).smul0 (hA p.1 p.2)

/-- The action of `D_v` on `k_v^n` through `e`. -/
def lact (e : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)) : Z.Dv v →ₐ[Kv v] End (Kv v) (Fin Z.n → Kv v) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp e.toAlgHom

theorem lact_apply (e : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)) (x : Z.Dv v) (w : Fin Z.n → Kv v) :
    lact e x w = (e x).mulVec w := rfl

theorem exists_lact_eq (e : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)) (w : Fin Z.n → Kv v) :
    ∃ x, lact e x (Pi.single 0 1) = w :=
  ⟨e.symm (Matrix.of fun i _ ↦ w i), by
    rw [lact_apply, AlgEquiv.apply_symm_apply, Matrix.mulVec_single_one]; rfl⟩

/-- `O ⊗ O_v` lies in the preimage of `Mₙ(O_v)` under some isomorphism. -/
theorem exists_le_model (e : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)) :
    ∃ e' : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v), ∀ x, Dp v 0 x → e' x ∈ matO v Z.n := by
  let c : Z.Dv v →ₗ[Kv v] (Fin Z.n → Kv v) :=
    LinearMap.applyₗ (Pi.single 0 1) ∘ₗ (lact e).toLinearMap
  have hc : ∀ x, c x = lact e x (Pi.single 0 1) := fun _ ↦ rfl
  have hL : IsLat v ((dpG (Z := Z) v 0).map c.toAddMonoidHom) :=
    { smul := by
        rintro r _ hr ⟨x, hx, rfl⟩
        exact ⟨r • x, Dp.smul0 hr hx, map_smul c r x⟩
      full := fun w ↦ by
        obtain ⟨x, rfl⟩ := exists_lact_eq e w
        obtain ⟨m, hm⟩ := exists_pw_smul x
        exact ⟨_, pw_ne m, _, hm, map_smul c _ x⟩
      bdd := fun f ↦ by
        obtain ⟨m, h⟩ := exists_dp_linear (f ∘ₗ c)
        refine ⟨_, pw_ne m, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have := (vdeep_mul_of_eq (valued_pw (v := v) m)).2 (h 0 x hx)
        simpa using this }
  obtain ⟨b, hb⟩ := hL.exists_basis (Pi.basisFun (Kv v) (Fin Z.n))
  refine ⟨(e.trans Matrix.toLinAlgEquiv').trans (LinearMap.toMatrixAlgEquiv b), fun x hx i j ↦ ?_⟩
  change VDeep v 0 (LinearMap.toMatrix b b (lact e x) i j)
  rw [LinearMap.toMatrix_apply]
  have hj : b j ∈ (dpG (Z := Z) v 0).map c.toAddMonoidHom := (hb _).2 fun l ↦ by
    rw [Basis.repr_self, Finsupp.single_apply]; split_ifs
    exacts [vdeep_one, vdeep_null _]
  obtain ⟨y, hy, hyj⟩ := hj
  refine (hb _).1 ⟨x * y, Dp.mul' hx hy, ?_⟩ i
  rw [← hyj]
  change lact e (x * y) _ = lact e x (lact e y _)
  rw [map_mul]; rfl

theorem exists_model_equiv (e : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)) :
    ∃ e' : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v), ∀ (n : ℕ) x, Dp v n x ↔ MDp v n (e' x) := by
  obtain ⟨e', he'⟩ := exists_le_model e
  obtain ⟨D, h2⟩ := exists_dp_of_mdp e'.symm.toLinearMap
  have h0 : ∀ x, Dp v 0 x ↔ e' x ∈ matO v Z.n := fun x ↦ ⟨he' x, fun hx ↦
    dp_of_overorder ((matO v Z.n).comap e'.toRingEquiv.toRingHom) D he'
      (fun y hy ↦ by simpa using h2 _ hy) hx⟩
  refine ⟨e', fun n x ↦ ?_⟩
  rw [dp_of_eq (valued_pw n), h0, map_smul]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ (vdeep_of_eq (valued_pw n)).symm

/-! ## The model -/

/-- The induced isomorphism `G_v ≃ SLₙ(k_v)`. -/
def modelEquiv (ψ : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)) : Z.Gv v ≃* SLn Z.n (Kv v) where
  toFun g := ⟨ψ (Z.lval g), by rw [det_algEquiv, nrdB_lval]⟩
  invFun A := mkGv (ψ.symm A) (by rw [← det_algEquiv ψ, AlgEquiv.apply_symm_apply]; exact A.2)
  left_inv g := lval_inj (ψ.symm_apply_apply _)
  right_inv A := Subtype.ext (ψ.apply_symm_apply _)
  map_mul' g h := Subtype.ext (map_mul ψ _ _)

def mkModel (ψ : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v))
    (h : ∀ (n : ℕ) x, Dp v n x ↔ MDp v n (ψ x)) : MatModel Z v where
  ψ := ψ
  charpoly x f hx := by rw [hasChar_iff.1 hx]; exact charpoly_rep (restrictHom ψ) x
  mem n x := h n x
  e := modelEquiv ψ
  e_eq _ := rfl
  mem_K n g := by
    change _ ↔ Dp v n _
    rw [h, map_sub, map_one]; rfl

theorem nonempty_model (hv : ¬ Z.Ram v) : Nonempty (MatModel Z v) := by
  obtain ⟨e⟩ := not_isEmpty_iff.1 hv
  obtain ⟨ψ, h⟩ := exists_model_equiv e
  exact ⟨mkModel ψ h⟩

theorem ram_of_an' (hv : Anisotropic Z.D v) : Z.Ram v := ⟨fun e ↦ by
  have h01 : (0 : Fin Z.n) ≠ ⟨1, by have := Z.five_le; omega⟩ := by simp [Fin.ext_iff]
  have hne : Matrix.single (0 : Fin Z.n) (0 : Fin Z.n) (1 : Kv v) ≠ 0 := fun h ↦ by
    simpa using congrFun (congrFun h 0) 0
  have hu := (hv (e.symm _) (by simpa using hne)).map e
  rw [AlgEquiv.apply_symm_apply, Matrix.isUnit_iff_isUnit_det] at hu
  exact hu.ne_zero (Matrix.det_eq_zero_of_row_eq_zero ⟨1, by have := Z.five_le; omega⟩
    fun j ↦ by simp [Matrix.single_apply, h01])⟩

theorem exists_real (Z : Setup) :
    ∃ ψ : Z.D →ₐ[ℚ] Mat Z.n ℝ, ∀ x f, Z.HasChar x f → (ψ x).charpoly = castQ ℝ f :=
  ⟨restrictHom (nonempty_real_split Z.odd Z.rank).some, fun x f hx ↦ by
    rw [hasChar_iff.1 hx]; exact charpoly_rep _ x⟩

end

end LayerPart.Ord
