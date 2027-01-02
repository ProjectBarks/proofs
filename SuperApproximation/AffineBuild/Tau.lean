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

public import SuperApproximation.AffineBuild.Congruence
public import SuperApproximation.AffineBuild.Vectors

/-!
# The affine homomorphism

The cocycle `v` of `SumProduct.AA.VecOut'` is recovered from `Ad g` and `Ad g⁻¹` by the Casimir
operator, so `g ↦ (σ g, v g)` is a polynomial homomorphism. Its differential is
`y ↦ (f (π y), φ' y)`.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open ProductTheory (ev MVan mdir tan cst)
open ModelSetup.PO
open SumProduct.AA (VecOut')

namespace ModelSetup.AB

noncomputable section

/-! ### Affine blocks -/

section Blk
variable {n : ℕ} {K : Type} [CommRing K]

/-- The block matrix `[[r, 0], [v, s]]`. -/
def afb (r : K) (s : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j => Fin.cases (Fin.cases r (fun _ => 0) j)
    (fun i => Fin.cases (v i) (fun j => s i j) j) i

variable (r r' : K) (s s' : Matrix (Fin n) (Fin n) K) (v v' : Fin n → K)

@[simp] theorem afb_zz : afb r s v 0 0 = r := rfl
@[simp] theorem afb_zs (j : Fin n) : afb r s v 0 j.succ = 0 := rfl
@[simp] theorem afb_sz (i : Fin n) : afb r s v i.succ 0 = v i := rfl
@[simp] theorem afb_ss (i j : Fin n) : afb r s v i.succ j.succ = s i j := rfl

theorem afb_mul : afb r s v * afb r' s' v' = afb (r * r') (s * s') (r' • v + s *ᵥ v') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct, mul_comm r']

theorem afb_add : afb r s v + afb r' s' v' = afb (r + r') (s + s') (v + v') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem afb_sub : afb r s v - afb r' s' v' = afb (r - r') (s - s') (v - v') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem afb_smul (c : K) : c • afb r s v = afb (c * r) (c • s) (c • v) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem afb_one : afb (1 : K) (1 : Matrix (Fin n) (Fin n) K) 0 = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]

theorem afb_zero : afb (0 : K) (0 : Matrix (Fin n) (Fin n) K) 0 = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem afb_sum {ι : Type} (t : Finset ι) (w : ι → Fin n → K) :
    ∑ i ∈ t, afb 0 0 (w i) = afb 0 0 (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [afb_zero]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, ih, afb_add, add_zero, add_zero]

theorem afb_map {K' : Type} [CommRing K'] (f : K →+* K') :
    (afb r s v).map f = afb (f r) (s.map f) fun i => f (v i) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- The linear block. -/
def afM (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => X i.succ j.succ

/-- The vector block. -/
def afV (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Fin n → K := fun i => X i.succ 0

@[simp] theorem afM_afb : afM (afb r s v) = s := rfl
@[simp] theorem afV_afb : afV (afb r s v) = v := rfl

theorem afM_one : afM (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 1 := by rw [← afb_one]; rfl
theorem afV_one : afV (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) = 0 := by rw [← afb_one]; rfl
theorem afM_sub (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : afM (X - Y) = afM X - afM Y := rfl
theorem afV_sub (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : afV (X - Y) = afV X - afV Y := rfl
theorem afM_add (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : afM (X + Y) = afM X + afM Y := rfl
theorem afV_add (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : afV (X + Y) = afV X + afV Y := rfl

end Blk

variable {d e n : ℕ}

/-- `s ↦ [[0, 0], [0, s]]`. -/
def inM (n : ℕ) : QMat n →ₗ[ℚ] QMat (n + 1) where
  toFun s := afb 0 s 0
  map_add' x y := by rw [afb_add, add_zero, add_zero]
  map_smul' c x := by rw [afb_smul, mul_zero, smul_zero]; rfl

/-- `v ↦ [[0, 0], [v, 0]]`. -/
def inV (n : ℕ) : QVec n →ₗ[ℚ] QMat (n + 1) where
  toFun v := afb 0 0 v
  map_add' x y := by rw [afb_add, add_zero, add_zero]
  map_smul' c x := by rw [afb_smul, mul_zero, smul_zero]; rfl

theorem inM_apply (s : QMat n) : inM n s = afb 0 s 0 := rfl
theorem inV_apply (v : QVec n) : inV n v = afb 0 0 v := rfl

theorem afV_mul_inV (X : QMat (n + 1)) (v : QVec n) : afV (X * afb 0 0 v) = afM X *ᵥ v := by
  ext i; simp [afV, afM, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct]

theorem afV_inM_mul (s : QMat n) (X : QMat (n + 1)) : afV (afb 0 s 0 * X) = s *ᵥ afV X := by
  ext i; simp [afV, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct]

/-! ### More on polynomial maps -/

theorem kv_add (F G : KM ℚ d e) (g : QMat d) : kv (F + G) g = kv F g + kv G g := by
  ext i j; simp [kv]

theorem kv_sub (F G : KM ℚ d e) (g : QMat d) : kv (F - G) g = kv F g - kv G g := by
  ext i j; simp [kv]

theorem kd_sub (F G : KM ℚ d e) (g v : QMat d) : kd (F - G) g v = kd F g v - kd G g v := by
  ext i j; exact ProductTheory.mdir_sub _ _ _ _

theorem kv_sum {ι : Type} (t : Finset ι) (F : ι → KM ℚ d e) (g : QMat d) :
    kv (∑ i ∈ t, F i) g = ∑ i ∈ t, kv (F i) g :=
  map_sum (ev g).mapMatrix F t

/-- The polynomial map `g ↦ Λ (Ad g)`. -/
def opK (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) : KM ℚ d e := opM 0 Λ (Λ 1)

theorem kv_opK (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) {g : GL (Fin d) ℚ}
    (hg : (g : QMat d).det = 1) : kv (opK Λ) g = Λ (cj g) := by
  rw [opK, kv_opM _ _ _ hg, LinearMap.zero_apply, zero_add, map_sub, add_sub_cancel]

theorem kv_opK_one (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) : kv (opK Λ) 1 = Λ 1 := by
  rw [← cj_one]; exact kv_opK Λ (g := 1) (by simp)

theorem kd_opK (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (y : QMat d) :
    kd (opK Λ) 1 y = Λ (bB d y) := by
  rw [opK, kd_opM, LinearMap.zero_apply, zero_add]

/-- The polynomial map `g ↦ Λ (Ad g⁻¹)`. -/
def opK' (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) : KM ℚ d e :=
  kc (opK Λ) (Matrix.adjugate (ProductTheory.gen (Fin d) ℚ : KM ℚ d d))

theorem kv_opK' (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) {g : GL (Fin d) ℚ}
    (hg : (g : QMat d).det = 1) (hg' : ((g⁻¹ : GL (Fin d) ℚ) : QMat d).det = 1) :
    kv (opK' Λ) g = Λ (cj g⁻¹) := by
  rw [opK', kv_kc, ← kv_opK Λ hg']
  congr 1
  change (Matrix.adjugate _).map (ev _) = _
  rw [map_adj, ProductTheory.ev_gen]
  calc (g : QMat d).adjugate = (g : QMat d).adjugate * ((g : QMat d) * ((g⁻¹ : GL (Fin d) ℚ) : QMat d)) := by
        rw [Units.mul_inv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, hg, one_smul, Matrix.one_mul]

/-- A homomorphism given by a linear function of `Ad g`. -/
def PHom.ofK {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (ρ : Γ →* GL (Fin e) ℚ)
    (h : ∀ g : Γ, Λ (cj g) = mrep ρ g) : PHom Γ e :=
  ⟨ρ, opK Λ, fun g => (kv_opK Λ (det_eq_one hc g.2)).trans (h g), hc⟩

theorem PHom.D_ofK {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (ρ : Γ →* GL (Fin e) ℚ) h (y : QMat d) :
    (PHom.ofK hc Λ ρ h).D y = Λ (bB d y) := kd_opK Λ y

/-! ### The Casimir operator -/

theorem cas_mulVec (𝔤 : LieModel) (f : QVec 𝔤.D →ₗ[ℚ] QMat n) (w : QVec n) :
    ∑ i, f (eb i) *ᵥ f (yb 𝔤 i) *ᵥ w = casimir 𝔤 f *ᵥ w := by
  rw [← casB_fmul, casB, sum_mulVec]
  exact sum_congr rfl fun i _ => mulVec_mulVec _ _ _

theorem cas_cancel {𝔤 : LieModel} {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (hc : (casimir 𝔤 f).det ≠ 0)
    (w : QVec n) : ∑ i, ((casimir 𝔤 f)⁻¹ * f (eb i)) *ᵥ f (yb 𝔤 i) *ᵥ w = w := by
  simp only [← mulVec_mulVec]
  rw [← mulVec_sum, cas_mulVec, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hc), one_mulVec]

theorem eq_of_f {𝔤 : LieModel} {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (hc : (casimir 𝔤 f).det ≠ 0)
    {w w' : QVec n} (h : ∀ x, f x *ᵥ w = f x *ᵥ w') : w = w' := by
  rw [← cas_cancel hc w, ← cas_cancel hc w']
  simp only [h]

/-! ### The homomorphism -/

/-- An affine homomorphism with prescribed differential. -/
structure Tau (Γ : Subgroup (GL (Fin d) ℚ)) (σ : Γ →* GL (Fin n) ℚ) (v : Γ → QVec n)
    (f : QMat d →ₗ[ℚ] QMat n) (φ : QMat d →ₗ[ℚ] QVec n) where
  P : PHom Γ (n + 1)
  M_eq : ∀ g, P.M g = affMat (mrep σ g) (v g)
  D_M : ∀ x ∈ lieQ Γ, blkM n (P.D x) = f x
  D_V : ∀ x ∈ lieQ Γ, blkV n (P.D x) = φ x

section Tau
variable {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}
  {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec 𝔤.D →ₗ[ℚ] QMat n}

/-- The polynomial map of the linear part. -/
def tauM (V : VecOut' Γ 𝔤 π φ f) : KM ℚ d (n + 1) := opM 0 (inM n ∘ₗ V.A) 1

/-- The polynomial map of the vector part. -/
def tauV (V : VecOut' Γ 𝔤 π φ f) (s : QVec 𝔤.D →ₗ[ℚ] QMat d) : KM ℚ d (n + 1) :=
  ∑ i, (cst (inM n ((casimir 𝔤 f)⁻¹ * f (eb i))) : KM ℚ d (n + 1)) *
    (tauM V * opK' (inV n ∘ₗ V.φ' ∘ₗ evAt (s (yb 𝔤 i))) - cst (inV n (V.φ' (s (yb 𝔤 i)))))

theorem nonempty_tau (H : VecIn Γ 𝔤 π φ f) (V : VecOut' Γ 𝔤 π φ f) :
    Nonempty (Tau Γ V.σ V.v (f ∘ₗ π) V.φ') := by
  have hc := H.sys.conn
  let s := H.sys.σ
  have hs : ∀ y, s y ∈ lieQ Γ := H.sys.σ_mem
  have hπ : ∀ y, π (s y) = y := H.sys.π_σ
  have hM : ∀ g : Γ, kv (tauM V) ((g : GL (Fin d) ℚ) : QMat d) = afb 1 (mrep V.σ g) 0 := fun g => by
    rw [tauM, kv_opM _ _ _ (det_eq_one hc g.2), LinearMap.zero_apply, zero_add,
      LinearMap.comp_apply, V.lin, inM_apply, ← afb_one, afb_add, add_zero, add_zero,
      add_sub_cancel]; rfl
  have hV : ∀ g : Γ, kv (tauV V s) ((g : GL (Fin d) ℚ) : QMat d) = afb 0 0 (V.v g) := fun g => by
    rw [tauV, kv_sum, ← cas_cancel V.cas (V.v g), ← afb_sum]
    refine sum_congr rfl fun i _ => ?_
    have hx := hs (yb 𝔤 i)
    have e1 : AdQ g (AdQ ((g⁻¹ : Γ) : GL (Fin d) ℚ) (s (yb 𝔤 i))) = s (yb 𝔤 i) := by
      rw [← AdQ_mul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, AdQ_one]
    have e2 : V.φ' (AdQ g (AdQ ((g⁻¹ : Γ) : GL (Fin d) ℚ) (s (yb 𝔤 i)))) = mrep V.σ g *ᵥ _ - _ :=
      V.v_spec g _ (AdQ_mem (g⁻¹).2 hx)
    rw [e1, hπ] at e2
    rw [kv_mul, kv_sub, kv_mul, kv_cst, kv_cst, hM,
      kv_opK' _ (det_eq_one hc g.2) (det_eq_one hc (inv_mem g.2))]
    change afb 0 _ 0 * (afb 1 _ 0 * afb 0 0 (V.φ' (AdQ ((g⁻¹ : Γ) : GL (Fin d) ℚ) _)) -
      afb 0 0 _) = _
    rw [afb_mul, afb_sub, afb_mul, e2]
    simp
  have hF : ∀ g : Γ, kv (tauM V + tauV V s) ((g : GL (Fin d) ℚ) : QMat d) =
      affMat (mrep V.σ g) (V.v g) := fun g => by
    rw [kv_add, hM, hV, afb_add, add_zero, add_zero, zero_add]; rfl
  have v1 : V.v 1 = 0 := by simpa using V.v_mul 1 1
  let τ : Γ →* GL (Fin (n + 1)) ℚ := MonoidHom.toHomUnits
    { toFun := fun g => affMat (mrep V.σ g) (V.v g)
      map_one' := by rw [map_one, v1]; exact afb_one
      map_mul' := fun g h => by
        change afb 1 _ _ = afb 1 _ _ * afb 1 _ _
        rw [afb_mul, map_mul, V.v_mul, mul_one, one_smul]; rfl }
  let P : PHom Γ (n + 1) := ⟨τ, _, hF, hc⟩
  have hDM : ∀ x ∈ lieQ Γ, blkM n (P.D x) = f (π x) := fun x hx => by
    have := PHom.kd_eq (Γ := Γ) (F := kc (kAff (inM n ∘ₗ blkM n) 0) P.F)
      (G := opM 0 (inM n ∘ₗ V.A) (inM n 1)) (fun g => by
        rw [kv_kc, kv_kAff, P.ev_F, kv_opM _ _ _ (det_eq_one hc g.2), add_zero,
          LinearMap.zero_apply, zero_add, LinearMap.comp_apply _ V.A, ← map_add, V.lin, add_sub_cancel]; rfl) hx
    rw [kd_kc, P.kv_one, kd_kAff, kd_opM, LinearMap.zero_apply, zero_add,
      LinearMap.comp_apply, LinearMap.comp_apply, V.diff x hx] at this
    exact congrArg (blkM n) this
  refine ⟨⟨P, fun _ => rfl, hDM, fun y hy => eq_of_f V.cas fun z => ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := H.sys.surj z
  have := PHom.kd_eq (Γ := Γ) (F := opK (inV n ∘ₗ V.φ' ∘ₗ evAt x))
    (G := kc (kAff (inV n ∘ₗ blkV n) 0) (P.F * cst (inV n (V.φ' x)) -
      opK (inM n ∘ₗ f ∘ₗ π ∘ₗ evAt x) * P.F)) (fun g => by
        rw [kv_kc, kv_kAff, add_zero, kv_sub, kv_mul, kv_mul, kv_cst, P.ev_F,
          kv_opK _ (det_eq_one hc g.2), kv_opK _ (det_eq_one hc g.2)]
        change afb 0 0 (V.φ' (AdQ g x)) = afb 0 0 (afV (afb 1 (mrep V.σ g) (V.v g) *
          afb 0 0 (V.φ' x) - afb 0 (f (π (AdQ g x))) 0 * afb 1 (mrep V.σ g) (V.v g)))
        rw [afb_mul, afb_mul, afb_sub, afV_afb, V.v_spec g x hx]
        simp) hy
  rw [kd_kc, kv_sub, kv_mul, kv_mul, kv_cst, P.kv_one, kd_kAff, kd_sub, kd_mul,
    kd_mul, kv_cst, kd_cst, P.kv_one, kd_opK, kd_opK, kv_opK_one] at this
  change afb 0 0 (V.φ' (bq y x)) = afb 0 0 (afV (P.D y * afb 0 0 (V.φ' x) + 1 * 0 -
    (afb 0 (f (π (bq y x))) 0 * 1 + afb 0 (f (π x)) 0 * P.D y))) at this
  have h2 := congrArg afV this
  rw [mul_zero, add_zero, mul_one, afV_afb, afV_afb, afV_sub, afV_add, afV_mul_inV,
    afV_inM_mul, afV_afb, zero_add, V.φ'_lie y hy x hx,
    show afM (P.D y) = f (π y) from hDM y hy, sub_right_inj] at h2
  exact h2.symm

end Tau

end

end ModelSetup.AB
