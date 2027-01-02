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

public import SuperApproximation.Calculus.Lattice
public import SuperApproximation.Adjoint.Algebra

/-!
# The algebra of the adjoint model over `ℚ_p`
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV LieModel pexp plog)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {p D : ℕ} [hp : Fact p.Prime]

/-! ### Transfer of identities -/

theorem vec_ind {W : Type*} [AddCommGroup W] [Module ℚ_[p] W] (f g : PVec p D →ₗ[ℚ_[p]] W)
    (h : ∀ x, f (vp p x) = g (vp p x)) (x : PVec p D) : f x = g x :=
  LinearMap.congr_fun (extV_eq h) x

theorem mat_ind {W : Type*} [AddCommGroup W] [Module ℚ_[p] W] (f g : PMat p D →ₗ[ℚ_[p]] W)
    (h : ∀ x, f (tp p x) = g (tp p x)) (x : PMat p D) : f x = g x :=
  LinearMap.congr_fun (extM_eq h) x

/-- `y ↦ y *ᵥ x`. -/
def evAt (x : PVec p D) : PMat p D →ₗ[ℚ_[p]] PVec p D where
  toFun y := y *ᵥ x
  map_add' _ _ := add_mulVec ..
  map_smul' _ _ := smul_mulVec ..

@[simp] theorem evAt_apply (x : PVec p D) (y : PMat p D) : evAt x y = y *ᵥ x := rfl

theorem tp_list_prod (l : List (QMat D)) : tp p l.prod = (l.map (tp p)).prod := map_list_prod _ _

theorem tp_ofFn_prod {R : ℕ} (f : Fin R → QMat D) :
    tp p (List.ofFn f).prod = (List.ofFn fun l => tp p (f l)).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl

theorem tp_ne_zero {x : QMat D} (h : x ≠ 0) : tp p x ≠ 0 := fun e =>
  h (tp_inj (p := p) (by rw [e, map_zero]))

theorem tp_nsmul (n : ℕ) (x : QMat D) : tp p ((n : ℚ) • x) = (n : ℚ_[p]) • tp p x := by
  rw [tp_smul]; simp

theorem bilin_mem_spanP {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]
    (B : PMat p D →ₗ[ℚ_[p]] PMat p D →ₗ[ℚ_[p]] W) {S T : Set (QMat D)} {R : Submodule ℚ_[p] W}
    (h : ∀ x ∈ S, ∀ y ∈ T, B (tp p x) (tp p y) ∈ R)
    {x y : PMat p D} (hx : x ∈ spanP S) (hy : y ∈ spanP T) : B x y ∈ R :=
  bilin_mem_span B (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact h a ha b hb) hx hy

/-! ### Exponentials and subspaces -/

/-- A linear map intertwining multiplication by `x` and by `y` intertwines the exponentials. -/
theorem intertwine_pexp {x y z : PMat p D} (hx : Dp 2 x) (hy : Dp 2 y) (h : z * x = y * z) :
    z * pexp x = pexp y * z := by
  obtain ⟨i, hi⟩ := Dp.exists_bound z
  have hpow : ∀ k : ℕ, z * x ^ k = y ^ k * z := fun k => SemiconjBy.pow_right h k
  have ht : ∀ K, z * texp K x = texp K y * z := fun K => by
    simp only [texp, dpow, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hpow]
  refine Dp.eq_of_sub fun K => ?_
  have h1 := hi.mul (pexp_sub_texp hx (K - i).toNat)
  have h2 := (pexp_sub_texp hy (K - i).toNat).mul hi
  rw [mul_sub, ht] at h1
  rw [sub_mul] at h2
  exact (h1.mono (by omega)).trans (h2.symm.mono (by omega))

theorem commute_pexp {x z : PMat p D} (hx : Dp 2 x) (h : z * x = x * z) :
    z * pexp x = pexp x * z := intertwine_pexp hx hx h

theorem commute_plog {g z : PMat p D} (hg : Dp 2 (g - 1)) (h : z * g = g * z) :
    z * plog g = plog g * z := by
  obtain ⟨i, hi⟩ := Dp.exists_bound z
  have h' : SemiconjBy z (g - 1) (g - 1) := by
    unfold SemiconjBy; rw [mul_sub, sub_mul, h, mul_one, one_mul]
  have ht : ∀ K, z * tlog K g = tlog K g * z := fun K => by
    simp only [tlog_eq, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, (h'.pow_right _).eq]
  refine Dp.eq_of_sub fun K => ?_
  have h1 := hi.mul (plog_sub_tlog hg (K - i).toNat)
  have h2 := (plog_sub_tlog hg (K - i).toNat).mul hi
  rw [mul_sub, ht] at h1
  rw [sub_mul] at h2
  exact (h1.mono (by omega)).trans (h2.symm.mono (by omega))

/-- Conjugation commutes with the logarithm. -/
theorem plog_conj {g g' h : PMat p D} (h1 : g * g' = 1) (h2 : g' * g = 1) (mg : Dp 0 g)
    (mg' : Dp 0 g') (hh : Dp 2 (h - 1)) : plog (g * h * g') = g * plog h * g' := by
  have e := intertwine_pexp (z := g) (y := g * plog h * g') (dp_plog le_rfl hh)
    (((mg.mul (dp_plog le_rfl hh)).mul mg').mono (by omega))
    (by rw [mul_assoc, mul_assoc, h2, mul_one])
  rw [pexp_plog hh] at e
  rw [e, mul_assoc, h1, mul_one, plog_pexp (((mg.mul (dp_plog le_rfl hh)).mul mg').mono (by omega))]

theorem dp_conj {g g' h : PMat p D} {a : ℤ} (h1 : g * g' = 1) (mg : Dp 0 g) (mg' : Dp 0 g')
    (hh : Dp a (h - 1)) : Dp a (g * h * g' - 1) := by
  have : g * h * g' - 1 = g * (h - 1) * g' := by rw [mul_sub, sub_mul, mul_one, h1]
  rw [this]; exact ((mg.mul hh).mul mg').mono (by omega)

/-- If `z x = 0` then `z (exp x - 1) = 0`. -/
theorem mul_pexp_sub_one {x z : PMat p D} (hx : Dp 2 x) (h : z * x = 0) : z * (pexp x - 1) = 0 := by
  rw [mul_sub, intertwine_pexp (y := 0) hx (Dp.zero 2) (by rw [h, zero_mul]), pexp_zero]; simp

/-! ### The model over `ℚ_p` -/

variable (p) (𝔤 : LieModel)

/-- `ad` over `ℚ_p`. -/
def adq : PVec p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D := bcVM 𝔤.ad
/-- `un` over `ℚ_p`. -/
def unq : PMat p 𝔤.D →ₗ[ℚ_[p]] PVec p 𝔤.D := bcMV (un 𝔤)
/-- `ad 𝔤` over `ℚ_p`. -/
def Vq : Submodule ℚ_[p] (PMat p 𝔤.D) := LinearMap.range (adq p 𝔤)
/-- `E` over `ℚ_p`. -/
def Env : Submodule ℚ_[p] (PMat p 𝔤.D) := spanP 𝔤.E
/-- The centroid of the `i`-th factor over `ℚ_p`. -/
def Zq (i : Fin 𝔤.r) : Submodule ℚ_[p] (PMat p 𝔤.D) := spanP (Set.range (𝔤.sc i))
/-- The action of `y` on `ad 𝔤`. -/
def apq (y X : PMat p 𝔤.D) : PMat p 𝔤.D := adq p 𝔤 (y *ᵥ unq p 𝔤 X)

variable {p 𝔤}

@[simp] theorem adq_vp (x : QVec 𝔤.D) : adq p 𝔤 (vp p x) = tp p (𝔤.ad x) := bcVM_vp ..
@[simp] theorem unq_tp (x : QMat 𝔤.D) : unq p 𝔤 (tp p x) = vp p (un 𝔤 x) := bcMV_tp ..

@[simp] theorem unq_adq (x : PVec p 𝔤.D) : unq p 𝔤 (adq p 𝔤 x) = x :=
  vec_ind (unq p 𝔤 ∘ₗ adq p 𝔤) LinearMap.id (fun x => by simp) x

theorem adq_mem (x : PVec p 𝔤.D) : adq p 𝔤 x ∈ Vq p 𝔤 := ⟨x, rfl⟩

theorem adq_unq {X : PMat p 𝔤.D} (h : X ∈ Vq p 𝔤) : adq p 𝔤 (unq p 𝔤 X) = X := by
  obtain ⟨x, rfl⟩ := h; rw [unq_adq]

theorem Vq_eq : 𝔤.adP p = Vq p 𝔤 := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, rfl⟩; exact ⟨vp p x, adq_vp x⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_of_vp (S := (𝔤.adP p).comap (adq p 𝔤)) (fun x => by
      rw [Submodule.mem_comap, adq_vp]; exact Submodule.subset_span ⟨x, rfl⟩) x

theorem adq_br (x y : PVec p 𝔤.D) : adq p 𝔤 (adq p 𝔤 x *ᵥ y) = br (adq p 𝔤 x) (adq p 𝔤 y) := by
  let B : PMat p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D :=
    LinearMap.mul ℚ_[p] _ - (LinearMap.mul ℚ_[p] _).flip
  have h1 : ∀ x : QVec 𝔤.D, adq p 𝔤 (tp p (𝔤.ad x) *ᵥ y) = B (tp p (𝔤.ad x)) (adq p 𝔤 y) :=
    fun x => vec_ind (adq p 𝔤 ∘ₗ (tp p (𝔤.ad x)).mulVecLin) (B (tp p (𝔤.ad x)) ∘ₗ adq p 𝔤)
      (fun y => by simp [B, tp_mulVec, 𝔤.jacobi]) y
  exact vec_ind (adq p 𝔤 ∘ₗ evAt y ∘ₗ adq p 𝔤) (B.flip (adq p 𝔤 y) ∘ₗ adq p 𝔤)
    (fun x => by simpa using h1 x) x

theorem Vq_lie : ∀ x ∈ Vq p 𝔤, ∀ y ∈ Vq p 𝔤, br x y ∈ Vq p 𝔤 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [← adq_br]; exact adq_mem _

theorem dp_adq {i : ℤ} {x : PVec p 𝔤.D} (hx : Dv i x) : Dp i (adq p 𝔤 x) := by
  change Dp i (∑ a, x a • tp p (𝔤.ad (Pi.single a 1)))
  refine Dp.sum fun a _ => (ds_smul_dp (hx a) (dp_tp_int (𝔤.ad_int _ fun b => ?_))).mono (by omega)
  rw [Pi.single_apply]; split_ifs <;> simp

/-! #### The action -/

@[simp] theorem apq_adq (y : PMat p 𝔤.D) (x : PVec p 𝔤.D) :
    apq p 𝔤 y (adq p 𝔤 x) = adq p 𝔤 (y *ᵥ x) := by rw [apq, unq_adq]
theorem apq_mem (y X : PMat p 𝔤.D) : apq p 𝔤 y X ∈ Vq p 𝔤 := adq_mem _
theorem apq_mul (y z X : PMat p 𝔤.D) : apq p 𝔤 (y * z) X = apq p 𝔤 y (apq p 𝔤 z X) := by
  simp [apq]
theorem apq_one {X : PMat p 𝔤.D} (h : X ∈ Vq p 𝔤) : apq p 𝔤 1 X = X := by
  rw [apq, one_mulVec, adq_unq h]
theorem apq_add (y z X : PMat p 𝔤.D) : apq p 𝔤 (y + z) X = apq p 𝔤 y X + apq p 𝔤 z X := by
  simp [apq, add_mulVec]
theorem apq_sub (y z X : PMat p 𝔤.D) : apq p 𝔤 (y - z) X = apq p 𝔤 y X - apq p 𝔤 z X := by
  simp [apq, sub_mulVec]
theorem apq_add' (y X Y : PMat p 𝔤.D) : apq p 𝔤 y (X + Y) = apq p 𝔤 y X + apq p 𝔤 y Y := by
  simp [apq, mulVec_add]
theorem apq_sub' (y X Y : PMat p 𝔤.D) : apq p 𝔤 y (X - Y) = apq p 𝔤 y X - apq p 𝔤 y Y := by
  simp [apq, mulVec_sub]
theorem apq_smul (r : ℚ_[p]) (y X : PMat p 𝔤.D) : apq p 𝔤 (r • y) X = r • apq p 𝔤 y X := by
  simp [apq, smul_mulVec]
theorem apq_smul' (r : ℚ_[p]) (y X : PMat p 𝔤.D) : apq p 𝔤 y (r • X) = r • apq p 𝔤 y X := by
  simp [apq, mulVec_smul]
@[simp] theorem apq_zero (X : PMat p 𝔤.D) : apq p 𝔤 0 X = 0 := by simp [apq]
@[simp] theorem apq_zero' (y : PMat p 𝔤.D) : apq p 𝔤 y 0 = 0 := by simp [apq]
theorem apq_sum {ι : Type*} (s : Finset ι) (y : ι → PMat p 𝔤.D) (X : PMat p 𝔤.D) :
    apq p 𝔤 (∑ k ∈ s, y k) X = ∑ k ∈ s, apq p 𝔤 (y k) X := by simp [apq, sum_mulVec]
theorem apq_sum' {ι : Type*} (s : Finset ι) (y : PMat p 𝔤.D) (X : ι → PMat p 𝔤.D) :
    apq p 𝔤 y (∑ k ∈ s, X k) = ∑ k ∈ s, apq p 𝔤 y (X k) := by simp [apq, mulVec_sum]
theorem apq_eq_br {X Y : PMat p 𝔤.D} (hX : X ∈ Vq p 𝔤) (hY : Y ∈ Vq p 𝔤) :
    apq p 𝔤 X Y = br X Y := by
  obtain ⟨x, rfl⟩ := hX; obtain ⟨y, rfl⟩ := hY; rw [apq_adq, adq_br]

/-- The action as a bilinear map. -/
def apB : PMat p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D :=
  LinearMap.mk₂ ℚ_[p] (apq p 𝔤) apq_add apq_smul apq_add' apq_smul'

theorem ext_apq {y z : PMat p 𝔤.D} (h : ∀ X ∈ Vq p 𝔤, apq p 𝔤 y X = apq p 𝔤 z X) : y = z :=
  mat_ext fun v => by
    have := congrArg (unq p 𝔤) (h _ (adq_mem v)); simpa using this

theorem unif_apq (𝔤 : LieModel) : Unif fun c p _ => ∀ i j y X, Dp i y → Dp j X →
    Dp (i + j - c) (apq p 𝔤 y X) :=
  (unif_MV (un 𝔤)).imp fun c p _ h i j y X hy hX => (dp_adq (Dv.mulVec' hy (h j X hX))).mono
    (by omega)

/-! #### Enveloping algebra and center -/

theorem tp_mem_Env {y : QMat 𝔤.D} (h : y ∈ 𝔤.E) : tp p y ∈ Env p 𝔤 := tp_mem_spanP h

theorem Env_mul {y z : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) (hz : z ∈ Env p 𝔤) : y * z ∈ Env p 𝔤 :=
  bilin_mem_spanP (LinearMap.mul ℚ_[p] _) (fun a ha b hb => by
    change tp p a * tp p b ∈ _; rw [← map_mul]; exact tp_mem_Env (𝔤.mul_mem_E ha hb)) hy hz

theorem Env_one : (1 : PMat p 𝔤.D) ∈ Env p 𝔤 := map_one (tp p) ▸ tp_mem_Env 𝔤.one_mem_E

theorem Vq_le_Env : Vq p 𝔤 ≤ Env p 𝔤 := by
  rw [← Vq_eq]; exact Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact tp_mem_Env (ad_mem_E x))

theorem tp_mem_Zq {i : Fin 𝔤.r} (a : 𝔤.K i) : tp p (𝔤.sc i a) ∈ Zq p 𝔤 i := tp_mem_spanP ⟨a, rfl⟩

theorem Zq_le_Env (i : Fin 𝔤.r) : Zq p 𝔤 i ≤ Env p 𝔤 :=
  spanP_le (by rintro _ ⟨a, rfl⟩; exact tp_mem_Env (sc_mem_E a))

theorem Env_comm {i : Fin 𝔤.r} {y z : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) (hz : z ∈ Zq p 𝔤 i) :
    y * z = z * y := by
  have := bilin_mem_spanP (R := ⊥) (LinearMap.mul ℚ_[p] _ - (LinearMap.mul ℚ_[p] _).flip)
    (by
      rintro a ha _ ⟨s, rfl⟩
      change tp p a * tp p _ - tp p _ * tp p a = 0
      rw [← map_mul, ← map_mul, ha i s, sub_self]) hy hz
  exact sub_eq_zero.1 this

theorem Zq_mul {i : Fin 𝔤.r} {y z : PMat p 𝔤.D} (hy : y ∈ Zq p 𝔤 i) (hz : z ∈ Zq p 𝔤 i) :
    y * z ∈ Zq p 𝔤 i :=
  bilin_mem_spanP (LinearMap.mul ℚ_[p] _) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change tp p _ * tp p _ ∈ _
    rw [← map_mul, ← 𝔤.sc_mul]; exact tp_mem_Zq _) hy hz

theorem idem_mul_Zq {i : Fin 𝔤.r} {z : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 i) :
    tp p (idem 𝔤 i) * z = z :=
  (spanP_le (T := LinearMap.eqLocus (LinearMap.mulLeft ℚ_[p] (tp p (idem 𝔤 i))) LinearMap.id)
    (by rintro _ ⟨a, rfl⟩; change tp p _ * tp p _ = tp p _; rw [← map_mul, idem_mul_sc])) hz

theorem Zq_mul_Zq {i j : Fin 𝔤.r} (h : i ≠ j) {y z : PMat p 𝔤.D} (hy : y ∈ Zq p 𝔤 i)
    (hz : z ∈ Zq p 𝔤 j) : y * z = 0 :=
  bilin_mem_spanP (R := ⊥) (LinearMap.mul ℚ_[p] _) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    change tp p _ * tp p _ = 0
    rw [← map_mul, sc_mul_sc h, map_zero]) hy hz

theorem sum_idem : ∑ i, tp p (idem 𝔤 i) = 1 := by rw [← map_sum, 𝔤.sc_sum, map_one]

/-- Bracket with a central multiple. -/
theorem br_apq {i : Fin 𝔤.r} {z X Y : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 i) (hX : X ∈ Vq p 𝔤)
    (hY : Y ∈ Vq p 𝔤) : br (apq p 𝔤 z X) Y = apq p 𝔤 z (br X Y) := by
  rw [← apq_eq_br (apq_mem _ _) hY, ← apq_eq_br hX hY, ← apq_mul]
  congr 1
  obtain ⟨x, rfl⟩ := hX
  have h1 : ∀ a : 𝔤.K i, adq p 𝔤 (tp p (𝔤.sc i a) *ᵥ x) = tp p (𝔤.sc i a) * adq p 𝔤 x := fun a =>
    vec_ind (adq p 𝔤 ∘ₗ (tp p (𝔤.sc i a)).mulVecLin)
      (LinearMap.mulLeft ℚ_[p] (tp p (𝔤.sc i a)) ∘ₗ adq p 𝔤)
      (fun x => by simp [tp_mulVec, ← map_mul, 𝔤.sc_ad]) x
  rw [apq, unq_adq]
  exact (spanP_le (T := LinearMap.eqLocus (adq p 𝔤 ∘ₗ evAt x)
    (LinearMap.mulRight ℚ_[p] (adq p 𝔤 x))) (by rintro _ ⟨a, rfl⟩; exact h1 a)) hz

/-! #### Frames over `ℚ_p` -/

namespace Frame
variable {i : Fin 𝔤.r} (F : Frame i)

def cfq (a : Fin F.n) : PVec p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D := bcVM (F.cf a)

@[simp] theorem cfq_vp (a : Fin F.n) (x : QVec 𝔤.D) : F.cfq a (vp p x) = tp p (F.cf a x) :=
  bcVM_vp ..

theorem cfq_mem (a : Fin F.n) (x : PVec p 𝔤.D) : F.cfq a x ∈ Zq p 𝔤 i :=
  mem_of_vp (S := (Zq p 𝔤 i).comap (F.cfq a)) (fun x => by
    rw [Submodule.mem_comap, cfq_vp]; exact tp_mem_Zq _) x

theorem reconq (x : PVec p 𝔤.D) :
    ∑ a, F.cfq a x *ᵥ vp p (F.b a) = tp p (idem 𝔤 i) *ᵥ x := by
  have := vec_ind (∑ a, evAt (vp p (F.b a)) ∘ₗ F.cfq a) (tp p (idem 𝔤 i)).mulVecLin
    (fun x => by simp [tp_mulVec, ← vp_sum, F.recon']) x
  simpa using this

theorem cfq_b (a c : Fin F.n) :
    F.cfq a (vp p (F.b c)) = if a = c then tp p (idem 𝔤 i) else 0 := by
  rw [cfq_vp, cf_b]; split_ifs <;> simp

theorem uq_mulVec (a c : Fin F.n) (x : PVec p 𝔤.D) :
    tp p (F.u a c) *ᵥ x = F.cfq c x *ᵥ vp p (F.b a) :=
  vec_ind (tp p (F.u a c)).mulVecLin (evAt (vp p (F.b a)) ∘ₗ F.cfq c)
    (fun x => by simp [tp_mulVec, u_mulVec]) x

theorem cfq_Zq {z : PMat p 𝔤.D} (hz : z ∈ Zq p 𝔤 i) (a : Fin F.n) (x : PVec p 𝔤.D) :
    F.cfq a (z *ᵥ x) = z * F.cfq a x := by
  have h1 : ∀ s : 𝔤.K i, F.cfq a (tp p (𝔤.sc i s) *ᵥ x) = tp p (𝔤.sc i s) * F.cfq a x := fun s =>
    vec_ind (F.cfq a ∘ₗ (tp p (𝔤.sc i s)).mulVecLin)
      (LinearMap.mulLeft ℚ_[p] (tp p (𝔤.sc i s)) ∘ₗ F.cfq a)
      (fun x => by simp [tp_mulVec, ← map_mul, cf_sc]) x
  exact (spanP_le (T := LinearMap.eqLocus (F.cfq a ∘ₗ evAt x)
    (LinearMap.mulRight ℚ_[p] (F.cfq a x))) (by rintro _ ⟨s, rfl⟩; exact h1 s)) hz

theorem expandq {y : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) :
    tp p (idem 𝔤 i) * y = ∑ a, ∑ c, F.cfq a (y *ᵥ vp p (F.b c)) * tp p (F.u a c) := by
  have := (spanP_le (T := LinearMap.eqLocus (LinearMap.mulLeft ℚ_[p] (tp p (idem 𝔤 i)))
    (∑ a, ∑ c, LinearMap.mulRight ℚ_[p] (tp p (F.u a c)) ∘ₗ F.cfq a ∘ₗ evAt (vp p (F.b c))))
    (fun y hy => by
      change tp p _ * tp p y = _
      rw [← map_mul, F.expand hy]; simp [tp_mulVec])) hy
  simpa using (show tp p (idem 𝔤 i) * y = _ from this)

theorem uq_mul (a c a' c' : Fin F.n) :
    tp p (F.u a c) * tp p (F.u a' c') = if c = a' then tp p (F.u a c') else 0 := by
  rw [← map_mul, u_mul_u]; split_ifs <;> simp

theorem sum_uq : ∑ a, tp p (F.u a a) = tp p (idem 𝔤 i) := by rw [← map_sum, sum_u]

end Frame

end

end Calculus.Ad
