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

public import ThinPart.LieArith.Rational
public import ThinPart.LieArith.CongLat

@[expose] public section

set_option linter.all false

/-!
# The adjoint action of the cover group

Every element of `coverGroup ρ` normalizes the image of `ρ`. Consequently every element of a
congruence subgroup has a unique adjoint image over `k`, and this image is an automorphism of
the Lie algebra. For the exponential of a nilpotent `ρ x` the adjoint image is `exp (ad x)`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix Polynomial ThinPart

noncomputable section

/-! ### Exponentials of nilpotents -/

section Exp

variable {F : Type} [Field F] [CharZero F]

theorem pow_card_eq_zero {m : ℕ} {A : Mat m F} (hA : IsNilpotent A) : A ^ m = 0 := by
  have h : A.charpoly = X ^ Fintype.card (Fin m) :=
    sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  simpa [h] using aeval_self_charpoly A

theorem nilExp_eq {m : ℕ} {A : Mat m F} (hA : IsNilpotent A) :
    nilExp A = IsNilpotent.exp A := by
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ m) (pow_card_eq_zero hA)), nilExp]
  refine sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul F]; simp

/-- The exponential as a unit. -/
def expU {A : Type*} [Ring A] [Module ℚ A] {a : A} (ha : IsNilpotent a) : Aˣ :=
  ⟨IsNilpotent.exp a, IsNilpotent.exp (-a), ha.exp_mul_exp_neg_self, ha.exp_neg_mul_exp_self⟩

@[simp] theorem coe_expU {A : Type*} [Ring A] [Module ℚ A] {a : A} (ha : IsNilpotent a) :
    (expU ha : A) = IsNilpotent.exp a := rfl

/-- Intertwining passes to exponentials. -/
theorem exp_intertwine {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Module ℚ V] [Module ℚ W]
    {f : End F V} {g : End F W} (hf : IsNilpotent f) (hg : IsNilpotent g) (T : V →ₗ[F] W)
    (h : ∀ v, g (T v) = T (f v)) (v : V) : IsNilpotent.exp g (T v) = T (IsNilpotent.exp f v) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  have hp : ∀ i v, (g ^ i) (T v) = T ((f ^ i) v) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => intro v; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, h, ih]
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left a b) ha),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right a b) hb)]
  simp [LinearMap.sum_apply, hp, map_rat_smul]

theorem exp_toLin {m : ℕ} {A : Mat m F} (hA : IsNilpotent A) :
    IsNilpotent.exp (toLinAlgEquiv' A) = toLinAlgEquiv' (IsNilpotent.exp A) :=
  (hA.map_exp toLinAlgEquiv').symm

variable {m : ℕ}

variable (F) in
/-- Right multiplication. -/
def rmulHom : (Mat m F)ᵐᵒᵖ →ₐ[F] End F (Mat m F) :=
  AlgHom.ofLinearMap
    { toFun := fun a => LinearMap.mulRight F a.unop
      map_add' := fun a b => by ext; simp [mul_add]
      map_smul' := fun r a => by ext; simp }
    (by ext; simp) fun a b => by ext; simp [mul_assoc]

/-- Left minus right multiplication. -/
def commOp (a : Mat m F) : End F (Mat m F) :=
  Algebra.lmul F (Mat m F) a + rmulHom F (MulOpposite.op (-a))

theorem commOp_apply (a b : Mat m F) : commOp (F := F) a b = a * b - b * a := by
  simp [commOp, rmulHom, sub_eq_add_neg]

theorem isNilpotent_op {a : Mat m F} (ha : IsNilpotent a) : IsNilpotent (MulOpposite.op a) :=
  let ⟨i, hi⟩ := ha; ⟨i, by rw [← MulOpposite.op_pow, hi]; rfl⟩

theorem commute_lmul_rmul (a : Mat m F) (b : (Mat m F)ᵐᵒᵖ) :
    Commute (Algebra.lmul F (Mat m F) a) (rmulHom F b) := by
  ext x; simp [rmulHom, mul_assoc]

theorem isNilpotent_commOp {a : Mat m F} (ha : IsNilpotent a) : IsNilpotent (commOp (F := F) a) :=
  (commute_lmul_rmul _ _).isNilpotent_add (ha.map _) ((isNilpotent_op ha.neg).map _)

theorem exp_commOp {a : Mat m F} (ha : IsNilpotent a) (b : Mat m F) :
    IsNilpotent.exp (commOp (F := F) a) b = IsNilpotent.exp a * b * IsNilpotent.exp (-a) := by
  have h1 := isNilpotent_op ha.neg
  unfold commOp
  rw [IsNilpotent.exp_add_of_commute (commute_lmul_rmul _ _) (ha.map _) (h1.map _),
    ← ha.map_exp, ← h1.map_exp]
  have : (IsNilpotent.exp (MulOpposite.op (-a))).unop = IsNilpotent.exp (-a) := by
    obtain ⟨i, hi⟩ := ha.neg
    rw [IsNilpotent.exp_eq_sum hi, IsNilpotent.exp_eq_sum (k := i)
      (by rw [← MulOpposite.op_pow, hi]; rfl)]
    simp
  change IsNilpotent.exp a * (b * (IsNilpotent.exp (MulOpposite.op (-a))).unop) = _
  rw [this, mul_assoc]

/-- If `ρ` intertwines `M` with commutation by a nilpotent `a`, then `M` is nilpotent and
`exp a` is intertwined with `exp M`. -/
theorem exp_mul_eq_of_comm {D : ℕ} {ρ : Vec D F →ₗ[F] Mat m F} (hρ : Function.Injective ρ)
    {M : Mat D F} {a : Mat m F} (ha : IsNilpotent a) (h : ∀ y, ρ (M *ᵥ y) = a * ρ y - ρ y * a) :
    IsNilpotent M ∧ ∀ y, IsNilpotent.exp a * ρ y = ρ (IsNilpotent.exp M *ᵥ y) *
      IsNilpotent.exp a := by
  have h' : ∀ y, commOp (F := F) a (ρ y) = ρ (toLinAlgEquiv' M y) := fun y => by
    rw [commOp_apply]; exact (h y).symm
  have hc := isNilpotent_commOp (F := F) ha
  have hM : IsNilpotent (toLinAlgEquiv' M) := by
    obtain ⟨i, hi⟩ := hc
    refine ⟨i, LinearMap.ext fun y => hρ ?_⟩
    have hp : ∀ i y, (commOp (F := F) a ^ i) (ρ y) = ρ ((toLinAlgEquiv' M ^ i) y) := fun i => by
      induction i with
      | zero => simp
      | succ i ih => intro y; rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, h', ih]
    rw [← hp, hi]; simp
  have hM' : IsNilpotent M := by simpa using hM.map toLinAlgEquiv'.symm
  refine ⟨hM', fun y => ?_⟩
  have := exp_intertwine hM hc ρ h' y
  rw [exp_commOp ha, exp_toLin hM'] at this
  change _ = ρ (IsNilpotent.exp M *ᵥ y) at this
  rw [← this, mul_assoc, ha.exp_neg_mul_exp_self, mul_one]

/-- The exponential of a nilpotent derivation of a bilinear bracket preserves it. -/
theorem preserves_exp {D : ℕ} {c : Bracket D F} (hc : IsSemisimple c) {x : Vec D F}
    (hx : IsNilpotent (ad c x)) : PreservesBracket c (IsNilpotent.exp (ad c x)) := by
  refine preserves_of_mul_ad fun y => ?_
  refine (exp_mul_eq_of_comm (ρ := adL c) (ad_injective hc) hx fun z => ?_).2 y
  rw [ad_mulVec]; exact ad_br hc x z

end Exp


/-! ### Extension of scalars -/

section Ext

variable {k : Type} [Field k] {D m : ℕ} (ρ : Vec D k →ₗ[k] Mat m k) (F : Type) [Field F]
  [Algebra k F]

/-- `extendRep` as a linear map. -/
def extL : Vec D F →ₗ[F] Mat m F :=
  Fintype.linearCombination F fun i => (ρ (Pi.single i 1)).map (algebraMap k F)

theorem extL_apply (x : Vec D F) : extL ρ F x = extendRep ρ F x := rfl

theorem rep_eq_sum (x : Vec D k) : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp

theorem extL_comp (x : Vec D k) :
    extL ρ F (algebraMap k F ∘ x) = (ρ x).map (algebraMap k F) := by
  rw [rep_eq_sum ρ x]
  ext a b
  simp only [extL_apply, extendRep, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum,
    Function.comp_apply, smul_eq_mul, map_mul]

theorem extL_single (i : Fin D) :
    extL ρ F (Pi.single i 1) = (ρ (Pi.single i 1)).map (algebraMap k F) := by
  rw [← comp_single (algebraMap k F), extL_comp]

variable {ρ}

theorem extL_br {c : Bracket D k} (hρ : IsFaithfulRep c ρ) (x y : Vec D F) :
    extL ρ F (br (c.map (algebraMap k F)) x y) =
      extL ρ F x * extL ρ F y - extL ρ F y * extL ρ F x := by
  let L := extL ρ F
  let B1 := (brL (c.map (algebraMap k F))).compr₂ L
  let B2 := ((LinearMap.mul F (Mat m F)) - (LinearMap.mul F (Mat m F)).flip).compl₁₂ L L
  have : B1 = B2 := (Pi.basisFun F (Fin D)).ext fun i => (Pi.basisFun F (Fin D)).ext fun j => by
    change L (br _ _ _) = L _ * L _ - L _ * L _
    simp only [L, Pi.basisFun_apply, ← comp_single (algebraMap k F), br_map, extL_comp, hρ.2]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
  exact LinearMap.congr_fun₂ this x y

/-- A left inverse of an injective representation, extended to `F`. -/
theorem exists_extL_leftInv (hρ : Function.Injective ρ) :
    ∃ π : Mat m k →ₗ[k] Vec D k, ∃ πF : Mat m F →ₗ[F] Vec D F,
      (∀ x, π (ρ x) = x) ∧ (∀ x, πF (extL ρ F x) = x) ∧
      ∀ A, πF (A.map (algebraMap k F)) = algebraMap k F ∘ π A := by
  obtain ⟨π, hπ⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hρ)
  let πF : Mat m F →ₗ[F] Vec D F :=
    { toFun := fun A => ∑ p : Fin m × Fin m,
        A p.1 p.2 • (algebraMap k F ∘ π (single p.1 p.2 1))
      map_add' := fun A B => by simp [add_smul, sum_add_distrib]
      map_smul' := fun r A => by simp [smul_sum, mul_smul] }
  have h1 : ∀ A, πF (A.map (algebraMap k F)) = algebraMap k F ∘ π A := fun A => by
    conv_rhs => rw [matrix_eq_sum_single A]
    ext i
    simp only [πF, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, map_sum,
      Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_apply, smul_eq_mul, map_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have : π (single a b (A a b)) = A a b • π (single a b 1) := by
      rw [← map_smul, smul_single, smul_eq_mul, mul_one]
    rw [this, Pi.smul_apply, smul_eq_mul, map_mul]
  have h0 : ∀ x, π (ρ x) = x := LinearMap.congr_fun hπ
  have h2 : πF ∘ₗ extL ρ F = LinearMap.id := (Pi.basisFun F (Fin D)).ext fun i => by
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, extL_single, h1, h0, comp_single]; rfl
  exact ⟨π, πF, h0, LinearMap.congr_fun h2, h1⟩

theorem extL_injective (hρ : Function.Injective ρ) : Function.Injective (extL ρ F) :=
  let ⟨_, _, _, h, _⟩ := exists_extL_leftInv F hρ
  Function.LeftInverse.injective h

end Ext

/-! ### The normalizer -/

section Norm

variable {F : Type} [Field F] {D m : ℕ} (σ : Vec D F →ₗ[F] Mat m F)

/-- `u` conjugates the image of `σ` into itself. -/
def Normalizes (u : (Mat m F)ˣ) : Prop := ∀ x, ∃ y, σ y = cju u (σ x)

/-- The normalizer of the image of `σ`. -/
def normalizer : Subgroup (Mat m F)ˣ where
  carrier := {u | Normalizes σ u ∧ Normalizes σ u⁻¹}
  one_mem' := ⟨fun x => ⟨x, by simp [cju]⟩, fun x => ⟨x, by simp [cju]⟩⟩
  mul_mem' := by
    have key : ∀ u v, Normalizes σ u → Normalizes σ v → Normalizes σ (u * v) :=
      fun u v hu hv x => by
        obtain ⟨y, hy⟩ := hv x
        obtain ⟨z, hz⟩ := hu y
        exact ⟨z, by rw [hz, hy, cju_mul_left]⟩
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨key _ _ hu hv, by rw [_root_.mul_inv_rev]; exact key _ _ hv' hu'⟩
  inv_mem' := fun h => ⟨h.2, by rw [inv_inv]; exact h.1⟩

variable {σ}

/-- The action of a normalizing element on the source of `σ`. -/
theorem exists_adj_of_normalizes (hσ : Function.Injective σ) {u : (Mat m F)ˣ}
    (hu : Normalizes σ u) : ∃ g : Mat D F, ∀ x, σ (g *ᵥ x) = cju u (σ x) := by
  obtain ⟨π, hπ⟩ := σ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hσ)
  refine ⟨LinearMap.toMatrix' (π ∘ₗ (cjuHom u).toLinearMap ∘ₗ σ), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hu x
  rw [LinearMap.toMatrix'_mulVec]
  change σ (π (cju u (σ x))) = _
  have : π (σ y) = y := LinearMap.congr_fun hπ y
  rw [← hy, this]

theorem preserves_of_adj {c : Bracket D F} (hσ : Function.Injective σ)
    (hbr : ∀ x y, σ (br c x y) = σ x * σ y - σ y * σ x) {u : (Mat m F)ˣ} {g : Mat D F}
    (hg : ∀ x, σ (g *ᵥ x) = cju u (σ x)) : PreservesBracket c g := fun x y => hσ (by
  rw [hg, hbr, hbr, hg, hg, ← cju_mul, ← cju_mul]; simp [cju, mul_sub, sub_mul])

theorem isUnit_of_adj (hσ : Function.Injective σ) {u : (Mat m F)ˣ} {g : Mat D F}
    (hg : ∀ x, σ (g *ᵥ x) = cju u (σ x)) : IsUnit g :=
  mulVec_injective_iff_isUnit.1 fun x y h => hσ (by
    rw [← cju_inv_cju u (A := σ x), ← cju_inv_cju u (A := σ y), ← hg, ← hg, h])

theorem cju_expU [CharZero F] {a : Mat m F} (ha : IsNilpotent a) (b : Mat m F) :
    cju (expU ha) b = IsNilpotent.exp a * b * IsNilpotent.exp (-a) := rfl

end Norm


/-! ### The cover group -/

section Cover

variable {k : Type} [Field k] [CharZero k] {D m : ℕ} {c : Bracket D k}
  {ρ : Vec D k →ₗ[k] Mat m k}

/-- The exponential of `ρ x` acts on the image of `ρ` as the exponential of `ad x`. -/
theorem exp_adj {F : Type} [Field F] [CharZero F] {c : Bracket D F} {σ : Vec D F →ₗ[F] Mat m F}
    (hσ : Function.Injective σ) (hbr : ∀ x y, σ (br c x y) = σ x * σ y - σ y * σ x)
    {x : Vec D F} (hx : IsNilpotent (σ x)) :
    IsNilpotent (ad c x) ∧
      ∀ y, σ (IsNilpotent.exp (ad c x) *ᵥ y) = cju (expU hx) (σ y) := by
  obtain ⟨h1, h2⟩ := exp_mul_eq_of_comm hσ hx (M := ad c x) fun y => by rw [ad_mulVec, hbr]
  exact ⟨h1, fun y => ((cju_eq_iff _).2 (h2 y)).symm⟩

theorem coverGroup_le_normalizer (hρ : IsFaithfulRep c ρ) :
    coverGroup ρ ≤ normalizer (extL ρ (AlgebraicClosure k)) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro u ⟨x, hx, hu⟩
  have key : ∀ x, (hx : IsNilpotent (extL ρ (AlgebraicClosure k) x)) →
      Normalizes (extL ρ (AlgebraicClosure k)) (expU hx) := fun x hx y =>
    ⟨_, (exp_adj (extL_injective _ hρ.1) (extL_br _ hρ) hx).2 y⟩
  obtain rfl : u = expU hx := Units.ext (hu.trans (nilExp_eq hx))
  have hx' : IsNilpotent (extL ρ (AlgebraicClosure k) (-x)) := by rw [map_neg]; exact hx.neg
  refine ⟨key x hx, ?_⟩
  have : (expU hx)⁻¹ = expU hx' := Units.ext (by
    change IsNilpotent.exp (-_) = IsNilpotent.exp _; rw [map_neg]; rfl)
  rw [this]; exact key _ hx'

theorem isAdjointImage_unique (hρ : Function.Injective ρ) {h : Mat m k} (hh : IsUnit h)
    {g g' : Mat D k} (hg : IsAdjointImage ρ h g) (hg' : IsAdjointImage ρ h g') : g = g' :=
  toLin'.injective (LinearMap.ext fun x => hρ (hh.mul_left_inj.1 ((hg x).symm.trans (hg' x))))

/-- **Existence of adjoint images.** A matrix over `k` lying in `coverGroup ρ` has an adjoint
image over `k`, which is an invertible automorphism of the Lie algebra. -/
theorem exists_isAdjointImage (hρ : IsFaithfulRep c ρ) {h : Mat m k}
    {u : GL (Fin m) (AlgebraicClosure k)} (hu : u ∈ coverGroup ρ)
    (e : (u : Mat m (AlgebraicClosure k)) = h.map (algebraMap k _)) :
    ∃ g : (Mat D k)ˣ, IsAdjointImage ρ h g ∧ PreservesBracket c (g : Mat D k) := by
  let ι := algebraMap k (AlgebraicClosure k)
  have hinj : Function.Injective fun A : Mat m k => A.map ι :=
    Matrix.map_injective ι.injective
  obtain ⟨π, πF, h0, h1, h2⟩ := exists_extL_leftInv (AlgebraicClosure k) hρ.1
  have hdet : IsUnit h.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have := (isUnit_iff_isUnit_det _).1 u.isUnit
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at this
    exact not_isUnit_zero this
  let v : (Mat m k)ˣ := (isUnit_iff_isUnit_det _ |>.2 hdet).unit
  have hv : (v : Mat m k) = h := rfl
  have hmap : ∀ A, (cju v A).map ι = cju u (A.map ι) := fun A => by
    symm; rw [cju_eq_iff, e, ← Matrix.map_mul, ← Matrix.map_mul, show h * A = cju v A * h from (cju_eq_iff v).1 rfl]
  let g : Mat D k := LinearMap.toMatrix' (π ∘ₗ (cjuHom v).toLinearMap ∘ₗ ρ)
  have hg : ∀ x, ρ (g *ᵥ x) = cju v (ρ x) := fun x => by
    obtain ⟨y, hy⟩ := (coverGroup_le_normalizer hρ hu).1 (ι ∘ x)
    rw [extL_comp, ← hmap] at hy
    have : y = ι ∘ π (cju v (ρ x)) := by rw [← h2, ← hy, h1]
    rw [this, extL_comp] at hy
    simp only [g, LinearMap.toMatrix'_mulVec]
    exact hinj hy
  exact ⟨(isUnit_of_adj hρ.1 hg).unit, fun x => (cju_eq_iff v).1 (hg x).symm,
    preserves_of_adj hρ.1 hρ.2 hg⟩

theorem exists_isAdjointImage_of_mem (hρ : IsFaithfulRep c ρ) {N : ℕ} {h : Mat m k}
    (hh : h ∈ congruenceSet ρ N) :
    ∃ g : (Mat D k)ˣ, IsAdjointImage ρ h g ∧ PreservesBracket c (g : Mat D k) :=
  let ⟨_, hu, e⟩ := hh.1; exists_isAdjointImage hρ hu e

/-- Any adjoint image of an element of a congruence subgroup is an automorphism. -/
theorem preserves_of_isAdjointImage (hρ : IsFaithfulRep c ρ) {N : ℕ} {h : Mat m k}
    (hh : h ∈ congruenceSet ρ N) {g : Mat D k} (hg : IsAdjointImage ρ h g) :
    IsUnit g ∧ PreservesBracket c g := by
  obtain ⟨g', hg', hp⟩ := exists_isAdjointImage_of_mem hρ hh
  have : IsUnit h := (isUnit_iff_isUnit_det _).2 (by rw [det_of_mem_congruenceSet hh]; simp)
  obtain rfl := isAdjointImage_unique hρ.1 this hg hg'
  exact ⟨g'.isUnit, hp⟩

/-! ### Unipotent elements over `k` -/

theorem isAdjointImage_exp (hρ : IsFaithfulRep c ρ) {x : Vec D k} (hx : IsNilpotent (ρ x)) :
    IsNilpotent (ad c x) ∧
      IsAdjointImage ρ (IsNilpotent.exp (ρ x)) (IsNilpotent.exp (ad c x)) :=
  let ⟨h1, h2⟩ := exp_adj hρ.1 hρ.2 hx
  ⟨h1, fun y => (cju_eq_iff (expU hx)).1 (h2 y).symm⟩

theorem exp_mem_coverGroup {x : Vec D k} (hx : IsNilpotent (ρ x)) :
    ∃ u ∈ coverGroup ρ, (u : Mat m (AlgebraicClosure k)) =
      (IsNilpotent.exp (ρ x)).map (algebraMap k _) := by
  have hx' : IsNilpotent (extL ρ (AlgebraicClosure k) (algebraMap k _ ∘ x)) := by
    rw [extL_comp]; exact hx.map (algebraMap k _).mapMatrix
  refine ⟨expU hx', Subgroup.subset_closure ⟨_, hx', (nilExp_eq hx').symm⟩, ?_⟩
  rw [coe_expU, extL_comp]
  exact (hx.map_exp (algebraMap k (AlgebraicClosure k)).mapMatrix).symm

/-- A common natural denominator for the entries of a matrix. -/
theorem exists_nat_smul_mem_intMat [NumberField k] (A : Mat m k) :
    ∃ d : ℕ, 0 < d ∧ (d : k) • A ∈ intMat k m := by
  classical
  obtain ⟨d, hd, h⟩ := exists_integral_multiples ℤ ℚ
    (univ.image fun p : Fin m × Fin m => A p.1 p.2)
  refine ⟨d.natAbs, Int.natAbs_pos.2 hd, mem_intMat.2 fun i j => ?_⟩
  have := h _ (mem_image_of_mem _ (mem_univ (i, j)))
  rw [Matrix.smul_apply, smul_eq_mul]
  rw [zsmul_eq_mul] at this
  rcases Int.natAbs_eq d with e | e
  · rwa [e, Int.cast_natCast] at this
  · rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at this
    simpa using this.neg

theorem isNilpotent_smul' {F : Type} [Field F] {A : Mat m F} (hA : IsNilpotent A) (r : F) :
    IsNilpotent (r • A) := let ⟨i, hi⟩ := hA; ⟨i, by rw [_root_.smul_pow, hi, smul_zero]⟩

/-- A suitable multiple of a nilpotent element of `k^D` exponentiates into the congruence
subgroup. -/
theorem exists_exp_mem_congruenceSet [NumberField k] {x : Vec D k} (hx : IsNilpotent (ρ x))
    {N : ℕ} (hN : 0 < N) : ∃ t : ℕ, 0 < t ∧ ∀ s : ℤ,
      IsNilpotent.exp (ρ (((t : k) * s) • x)) ∈ congruenceSet ρ N := by
  obtain ⟨d, hd, hint⟩ := exists_nat_smul_mem_intMat (ρ x)
  refine ⟨N * m.factorial * d, by positivity, fun s => ?_⟩
  have hs : IsNilpotent (ρ ((((N * m.factorial * d : ℕ) : k) * s) • x)) := by
    rw [map_smul]; exact isNilpotent_smul' hx _
  refine ⟨exp_mem_coverGroup hs, ?_⟩
  have key : ∃ B ∈ intMat k m, IsNilpotent.exp (ρ ((((N * m.factorial * d : ℕ) : k) * s) • x))
      - 1 = (N : k) • B := by
    refine ⟨∑ i ∈ range m, (((m.factorial / (i + 1).factorial : ℕ) : k) *
      ((N * m.factorial : ℕ) : k) ^ i * (s : k) ^ (i + 1)) • ((d : k) • ρ x) ^ (i + 1), ?_, ?_⟩
    · refine sum_mem fun i _ => ?_
      have h1 : IsIntegral ℤ ((((m.factorial / (i + 1).factorial : ℕ) : k) *
          ((N * m.factorial : ℕ) : k) ^ i * (s : k) ^ (i + 1))) :=
        ((isIntegral_natCast _).mul ((isIntegral_natCast _).pow _)).mul
          ((isIntegral_intCast _).pow _)
      exact (intMat k m).smul_mem (pow_mem hint _) (⟨_, h1⟩ : NumberField.RingOfIntegers k)
    · rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ m) (pow_card_eq_zero hs)),
        sum_range_succ', smul_sum]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        add_sub_cancel_right]
      refine sum_congr rfl fun i hi => ?_
      have hdvd := Nat.factorial_dvd_factorial (Nat.succ_le_of_lt (mem_range.1 hi))
      rw [← Rat.cast_smul_eq_qsmul k, map_smul, _root_.smul_pow, _root_.smul_pow, smul_smul, smul_smul,
        smul_smul, Nat.cast_div hdvd (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
      congr 1
      push_cast
      ring
  obtain ⟨B, hB, e⟩ := key
  intro i j
  exact ⟨⟨B i j, mem_intMat.1 hB i j⟩, by rw [e]; rfl⟩

end Cover

end

end LieArith
