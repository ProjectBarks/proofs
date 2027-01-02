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

public import SuperApproximation.AffineBuild.Flag
public import SuperApproximation.AffineBuild.Interface
public import SuperApproximation.AffineBuild.Hom

/-!
# The reductive quotient of a group with connected perfect closure

The homomorphism `g ↦ diag(δ g, Ad g on R ⧸ [R, R])`, where `δ` is a semisimplification and
`R` its kernel on the Lie algebra. Its image has semisimple Lie algebra, and coordinates on
that Lie algebra make the action on `R ⧸ [R, R]` integral.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open ProductTheory (ev MVan mdir tan cst)
open Expansion.Alg (bk)
open ModelSetup.PO

namespace ModelSetup.AB

noncomputable section

/-! ### Block diagonal matrices -/

section Blk
variable {a b : ℕ} {K : Type} [CommRing K]

/-- The block diagonal matrix `diag(x, y)`. -/
def dg2 (x : Matrix (Fin a) (Fin a) K) (y : Matrix (Fin b) (Fin b) K) :
    Matrix (Fin (a + b)) (Fin (a + b)) K :=
  (fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The first block. -/
def bl1 (X : Matrix (Fin (a + b)) (Fin (a + b)) K) : Matrix (Fin a) (Fin a) K :=
  X.submatrix (Fin.castAdd b) (Fin.castAdd b)

/-- The second block. -/
def bl2 (X : Matrix (Fin (a + b)) (Fin (a + b)) K) : Matrix (Fin b) (Fin b) K :=
  X.submatrix (Fin.natAdd a) (Fin.natAdd a)

variable (x x' : Matrix (Fin a) (Fin a) K) (y y' : Matrix (Fin b) (Fin b) K)

@[simp] theorem bl1_dg2 : bl1 (dg2 x y) = x := by ext i j; simp [bl1, dg2]
@[simp] theorem bl2_dg2 : bl2 (dg2 x y) = y := by ext i j; simp [bl2, dg2]

theorem dg2_mul : dg2 x y * dg2 x' y' = dg2 (x * x') (y * y') := by
  rw [dg2, dg2, submatrix_mul_equiv, fromBlocks_multiply]; simp [dg2]

theorem dg2_add : dg2 x y + dg2 x' y' = dg2 (x + x') (y + y') := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [dg2]

theorem dg2_sub : dg2 x y - dg2 x' y' = dg2 (x - x') (y - y') := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [dg2]

theorem dg2_one : dg2 (1 : Matrix (Fin a) (Fin a) K) (1 : Matrix (Fin b) (Fin b) K) = 1 := by
  rw [dg2, fromBlocks_one, submatrix_one_equiv]

theorem dg2_zero : dg2 (0 : Matrix (Fin a) (Fin a) K) (0 : Matrix (Fin b) (Fin b) K) = 0 := by
  rw [dg2, fromBlocks_zero]; rfl

theorem dg2_bq : dg2 x y * dg2 x' y' - dg2 x' y' * dg2 x y =
    dg2 (x * x' - x' * x) (y * y' - y' * y) := by
  rw [dg2_mul, dg2_mul, dg2_sub]

end Blk

variable {d e a b : ℕ}

/-- The first block, linearly. -/
def bl1L (a b : ℕ) : QMat (a + b) →ₗ[ℚ] QMat a where
  toFun := bl1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second block, linearly. -/
def bl2L (a b : ℕ) : QMat (a + b) →ₗ[ℚ] QMat b where
  toFun := bl2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `x ↦ diag(x, 0)`. -/
def in1 (a b : ℕ) : QMat a →ₗ[ℚ] QMat (a + b) where
  toFun x := dg2 x 0
  map_add' x y := by rw [dg2_add, add_zero]
  map_smul' c x := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [dg2]

/-- `y ↦ diag(0, y)`. -/
def in2 (a b : ℕ) : QMat b →ₗ[ℚ] QMat (a + b) where
  toFun y := dg2 0 y
  map_add' x y := by rw [dg2_add, add_zero]
  map_smul' c x := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [dg2]

theorem in1_add_in2 (x : QMat a) (y : QMat b) : in1 a b x + in2 a b y = dg2 x y := by
  change dg2 x 0 + dg2 0 y = _
  rw [dg2_add, add_zero, zero_add]

/-! ### Coordinates on a quotient -/

/-- Coordinates on `R ⧸ N`. -/
structure QCo (R N : Submodule ℚ (QMat d)) where
  n : ℕ
  φ : QMat d →ₗ[ℚ] QVec n
  ι : QVec n →ₗ[ℚ] QMat d
  ι_mem : ∀ w, ι w ∈ R
  φ_ι : ∀ w, φ (ι w) = w
  ker : ∀ x ∈ R, φ x = 0 ↔ x ∈ N

theorem nonempty_qco (R N : Submodule ℚ (QMat d)) : Nonempty (QCo R N) := by
  let N' := N.comap R.subtype
  let B := (Module.finBasis ℚ (R ⧸ N')).equivFun
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (B.toLinearMap ∘ₗ N'.mkQ)
  have h : ∀ x : R, φ x = B (N'.mkQ x) := LinearMap.congr_fun hφ
  obtain ⟨ι, h1, h2⟩ := exists_sec (L := R) (π := φ) fun w => by
    obtain ⟨x, hx⟩ := N'.mkQ_surjective (B.symm w)
    exact ⟨x, x.2, by rw [h, hx, LinearEquiv.apply_symm_apply]⟩
  exact ⟨⟨_, φ, ι, h1, h2, fun x hx => by
    rw [h ⟨x, hx⟩, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl⟩⟩

namespace QCo
variable {R N : Submodule ℚ (QMat d)} (C : QCo R N)

theorem sub_ι_mem {x : QMat d} (hx : x ∈ R) : x - C.ι (C.φ x) ∈ N :=
  (C.ker _ (sub_mem hx (C.ι_mem _))).1 (by rw [map_sub, C.φ_ι, sub_self])

/-- The matrix of the operator induced by `T`. -/
def op : Module.End ℚ (QMat d) →ₗ[ℚ] QMat C.n where
  toFun T := LinearMap.toMatrix' (C.φ ∘ₗ T ∘ₗ C.ι)
  map_add' T T' := by rw [LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' c T := by rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul]; rfl

theorem op_mulVec (T : Module.End ℚ (QMat d)) (w : QVec C.n) : C.op T *ᵥ w = C.φ (T (C.ι w)) :=
  LinearMap.toMatrix'_mulVec (C.φ ∘ₗ T ∘ₗ C.ι) w

theorem op_one : C.op 1 = 1 := mat_ext_mulVec fun w => by rw [op_mulVec, one_mulVec]; exact C.φ_ι w

theorem op_apply {T : Module.End ℚ (QMat d)} (hT : ∀ x ∈ R, x ∈ N → T x ∈ R ∧ T x ∈ N)
    {x : QMat d} (hx : x ∈ R) : C.op T *ᵥ C.φ x = C.φ (T x) := by
  obtain ⟨h1, h2⟩ := hT _ (sub_mem hx (C.ι_mem _)) (C.sub_ι_mem hx)
  have := (C.ker _ h1).2 h2
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [op_mulVec, this]

theorem op_mul {T T' : Module.End ℚ (QMat d)} (hT : ∀ x ∈ R, x ∈ N → T x ∈ R ∧ T x ∈ N)
    (hT' : ∀ x ∈ R, T' x ∈ R) : C.op (T * T') = C.op T * C.op T' := mat_ext_mulVec fun w => by
  rw [← mulVec_mulVec, op_mulVec, op_mulVec _ T', C.op_apply hT (hT' _ (C.ι_mem w))]; rfl

theorem op_eq_zero {T : Module.End ℚ (QMat d)} (h : ∀ x ∈ R, T x ∈ R ∧ T x ∈ N) : C.op T = 0 :=
  mat_ext_mulVec fun w => by
    rw [op_mulVec, zero_mulVec]; exact (C.ker _ (h _ (C.ι_mem w)).1).2 (h _ (C.ι_mem w)).2

end QCo

/-! ### The differential of a polynomial homomorphism -/

theorem cj_mul {g h : GL (Fin d) ℚ} : cj (g * h) = cj g * cj h := LinearMap.ext (AdQ_mul g h)

/-- The operator `T ↦ T x`. -/
def evAt (x : QMat d) : Module.End ℚ (QMat d) →ₗ[ℚ] QMat d := LinearMap.applyₗ x

namespace PHom
variable {Γ : Subgroup (GL (Fin d) ℚ)} (P : PHom Γ e)

theorem kd_eq {F G : KM ℚ d e} (h : ∀ g : Γ, kv F ((g : GL (Fin d) ℚ) : QMat d) =
    kv G ((g : GL (Fin d) ℚ) : QMat d)) {x : QMat d} (hx : x ∈ lieQ Γ) : kd F 1 x = kd G 1 x :=
  kd_congr (S := mq Γ) (by rintro _ ⟨g, hg, rfl⟩; exact h ⟨g, hg⟩) hx

theorem D_AdQ (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) : P.D (AdQ g x) = AdQ (P.ρ g) (P.D x) := by
  have := kd_eq (F := kc P.F (kAff (cj g) 0)) (G := kc (kAff (cj (P.ρ g)) 0) P.F) (Γ := Γ)
    (fun h => by
      rw [kv_kc, kv_kc, kv_kAff, kv_kAff, add_zero, add_zero, P.ev_F]
      exact (P.ev_F (g * h * g⁻¹)).trans (by rw [map_mul, map_mul, map_inv]; rfl)) hx
  rwa [kd_kc, kd_kc, kv_kAff, kd_kAff, add_zero, show cj (g : GL (Fin d) ℚ) 1 = 1 by
    rw [cj_apply, AdQ, mul_one, Units.mul_inv], P.kv_one, kd_kAff] at this

theorem D_bq {y x : QMat d} (hy : y ∈ lieQ Γ) (hx : x ∈ lieQ Γ) :
    P.D (bq y x) = bq (P.D y) (P.D x) := by
  have := kd_eq (F := opM 0 (P.D ∘ₗ evAt x) (P.D x)) (G := kc (opM 0 (evAt (P.D x)) (P.D x)) P.F)
    (Γ := Γ) (fun g => by
      rw [kv_kc, P.ev_F, kv_opM _ _ _ (det_eq_one P.conn g.2),
        kv_opM _ _ _ (det_eq_one P.conn_range ⟨g, rfl⟩)]
      change 0 + P.D x + P.D (AdQ g x - x) = 0 + P.D x + (AdQ (P.ρ g) (P.D x) - P.D x)
      rw [map_sub, P.D_AdQ g hx]) hy
  rw [kd_kc, P.kv_one, kd_opM, kd_opM] at this
  exact (zero_add _).symm.trans (this.trans (zero_add _))

end PHom

/-! ### Semisimplicity -/

attribute [local instance 100] LieRing.ofAssociativeRing

theorem trivRad {Γ : Subgroup (GL (Fin d) ℚ)}
    (h : ∀ I ≤ lieQ Γ, (∀ x ∈ lieQ Γ, ∀ y ∈ I, bq x y ∈ I) → (∀ x ∈ I, ∀ y ∈ I, x * y = y * x) →
      I = ⊥) : LieAlgebra.HasTrivialRadical ℚ (lieQA Γ) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  let A : Submodule ℚ (QMat d) := (I : Submodule ℚ (lieQA Γ)).map (lieQ Γ).subtype
  have hA : ∀ x : lieQA Γ, (x : QMat d) ∈ A ↔ x ∈ I := fun x =>
    ⟨by rintro ⟨y, hy, e⟩; rwa [← Subtype.ext e], fun h => ⟨x, h, rfl⟩⟩
  have hbot : A = ⊥ := h A (by rintro _ ⟨x, -, rfl⟩; exact x.2) (by
      rintro y hy _ ⟨x, hx, rfl⟩
      exact (hA ⁅(⟨y, hy⟩ : lieQA Γ), x⁆).2 (I.lie_mem hx)) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.1 (congrArg (fun z : I => ((z : lieQA Γ) : QMat d))
          (trivial_lie_zero I I ⟨x, hx⟩ ⟨y, hy⟩)))
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have := (hA x).2 hx
  rw [hbot, Submodule.mem_bot] at this
  exact Subtype.ext this

/-! ### The quotient -/

variable {Γ : Subgroup (GL (Fin d) ℚ)}

/-- The kernel of the semisimplification. -/
def Semi.R (Z : Semi (lieQ Γ)) : Submodule ℚ (QMat d) := lieQ Γ ⊓ LinearMap.ker Z.δ

namespace Semi
variable (Z : Semi (lieQ Γ))

theorem mem_R {x : QMat d} : x ∈ Z.R ↔ x ∈ lieQ Γ ∧ Z.δ x = 0 := Iff.rfl

theorem δ_bq {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ lieQ Γ) :
    Z.δ (bq x y) = bq (Z.δ x) (Z.δ y) := by
  rw [map_sub, Z.δ_mul _ (Z.le hx) _ (Z.le hy), Z.δ_mul _ (Z.le hy) _ (Z.le hx)]

theorem bq_R {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ Z.R) : bq x y ∈ Z.R :=
  ⟨brQ_mem hx hy.1, by
    change Z.δ _ = 0
    rw [Z.δ_bq hx hy.1, (Z.mem_R.1 hy).2]; simp [bq]⟩

theorem bq_N {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ brSpan Z.R) :
    bq x y ∈ Z.R ∧ bq x y ∈ brSpan Z.R := by
  have : brSpan Z.R ≤ (Z.R ⊓ brSpan Z.R).comap (bB d x) := brSpan_le fun u hu v hv => by
    change bq x (bq u v) ∈ Z.R ⊓ brSpan Z.R
    rw [bq_jac]
    exact add_mem (⟨Z.bq_R (Z.bq_R hx hu).1 hv, mem_brSpan (Z.bq_R hx hu) hv⟩ :
      _ ∈ Z.R ⊓ brSpan Z.R) ⟨Z.bq_R hu.1 (Z.bq_R hx hv), mem_brSpan hu (Z.bq_R hx hv)⟩
  exact this hy

theorem mem_T (hc : ConnPerfect Γ) {g : GL (Fin d) ℚ} (hg : g ∈ Γ) : (g : QMat d) ∈ Z.T := by
  simpa using add_mem (sub_one_mem hc Z.mul Z.le hg) Z.one

theorem δ_AdQ (hc : ConnPerfect Γ) {g : GL (Fin d) ℚ} (hg : g ∈ Γ) {x : QMat d}
    (hx : x ∈ Z.T) : Z.δ (AdQ g x) = Z.δ g * Z.δ x * Z.δ ((g⁻¹ : GL (Fin d) ℚ) : QMat d) := by
  rw [AdQ, Z.δ_mul _ (Z.mul _ (Z.mem_T hc hg) _ hx) _ (Z.mem_T hc (inv_mem hg)),
    Z.δ_mul _ (Z.mem_T hc hg) _ hx]

theorem AdQ_R (hc : ConnPerfect Γ) {g : GL (Fin d) ℚ} (hg : g ∈ Γ) {x : QMat d} (hx : x ∈ Z.R) :
    AdQ g x ∈ Z.R :=
  ⟨AdQ_mem hg hx.1, by
    change Z.δ _ = 0
    rw [Z.δ_AdQ hc hg (Z.le hx.1), (Z.mem_R.1 hx).2]; simp⟩

theorem AdQ_N (hc : ConnPerfect Γ) {g : GL (Fin d) ℚ} (hg : g ∈ Γ) {x : QMat d}
    (hx : x ∈ brSpan Z.R) : AdQ g x ∈ Z.R ∧ AdQ g x ∈ brSpan Z.R := by
  have : brSpan Z.R ≤ (Z.R ⊓ brSpan Z.R).comap (cj g) := brSpan_le fun u hu v hv => by
    change AdQ g _ ∈ Z.R ⊓ brSpan Z.R
    rw [AdQ_bracket]
    exact ⟨Z.bq_R (Z.AdQ_R hc hg hu).1 (Z.AdQ_R hc hg hv),
      mem_brSpan (Z.AdQ_R hc hg hu) (Z.AdQ_R hc hg hv)⟩
  exact this hx

theorem lc_bot : ∃ r, lc Z.R r = ⊥ :=
  let ⟨r, hr⟩ := Z.nil; ⟨r, lc_eq_bot fun l hl hx => hr l hl fun x h =>
    ⟨Z.le (hx x h).1, (hx x h).2⟩⟩

/-- A nonzero radical is not perfect. -/
theorem not_le_brSpan (h : Z.R ≠ ⊥) : ¬ Z.R ≤ brSpan Z.R := fun hle => by
  obtain ⟨r, hr⟩ := Z.lc_bot
  have : ∀ k, Z.R ≤ lc Z.R k := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact hle.trans (brSpan_le fun x hx y hy => mem_bS (ih hx) hy)
  exact h (le_bot_iff.1 (hr ▸ this r))

/-- A perfect Lie algebra equal to its radical vanishes. -/
theorem map_ne_bot (hc : ConnPerfect Γ) (hne : lieQ Γ ≠ ⊥) : (lieQ Γ).map Z.δ ≠ ⊥ := fun h => by
  have e : Z.R = lieQ Γ := inf_eq_left.2 fun x hx =>
    (Submodule.mem_bot ℚ).1 (h ▸ Submodule.mem_map_of_mem hx)
  exact Z.not_le_brSpan (e ▸ hne) (e ▸ lieQ_le_brSpan hc)

theorem trivRad_of_bot (h : Z.R = ⊥) : LieAlgebra.HasTrivialRadical ℚ (lieQA Γ) :=
  trivRad fun I hI hid hab => by
    have hinj : ∀ x ∈ lieQ Γ, Z.δ x = 0 → x = 0 := fun x hx h0 =>
      (Submodule.mem_bot ℚ).1 (h ▸ (⟨hx, h0⟩ : x ∈ Z.R))
    have : I.map Z.δ = ⊥ := Z.ss _ (Submodule.map_mono hI) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨_, hid x hx y hy, Z.δ_bq hx (hI hy)⟩) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.1 ((Z.δ_bq (hI hx) (hI hy)).symm.trans (by
        rw [show bq x y = 0 from sub_eq_zero.2 (hab x hx y hy), map_zero])))
    exact (Submodule.eq_bot_iff _).2 fun x hx =>
      hinj x (hI hx) ((Submodule.mem_bot ℚ).1 (this ▸ Submodule.mem_map_of_mem hx))

end Semi

/-- The reductive quotient `g ↦ diag(δ g, Ad g on R ⧸ [R, R])`. -/
structure Quo (Γ : Subgroup (GL (Fin d) ℚ)) where
  Z : Semi (lieQ Γ)
  C : QCo Z.R (brSpan Z.R)
  P : PHom Γ (d + C.n)
  M_eq : ∀ g : Γ, P.M g = dg2 (Z.δ ((g : GL (Fin d) ℚ) : QMat d)) (C.op (cj g))
  D_eq : ∀ x, P.D x = dg2 (Z.δ x) (C.op (bB d x))

theorem exists_dgHom (hc : ConnPerfect Γ) (δ : QMat d →ₗ[ℚ] QMat a)
    (A : Module.End ℚ (QMat d) →ₗ[ℚ] QMat b) (hA : A 1 = 1) (ρ : Γ →* QMat (a + b))
    (hρ : ∀ g : Γ, ρ g = dg2 (δ ((g : GL (Fin d) ℚ) : QMat d)) (A (cj g))) :
    ∃ P : PHom Γ (a + b), (∀ g, P.M g = ρ g) ∧ ∀ x, P.D x = dg2 (δ x) (A (bB d x)) := by
  have h : ∀ g : Γ, (in1 a b ∘ₗ δ) ((g : GL (Fin d) ℚ) : QMat d) + in2 a b 1 +
      (in2 a b ∘ₗ A) (cj g - 1) = ((ρ.toHomUnits g : GL (Fin (a + b)) ℚ) : QMat (a + b)) :=
    fun g => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, add_assoc, ← map_add, map_sub, hA,
        add_sub_cancel, in1_add_in2, ← hρ]; rfl
  exact ⟨PHom.ofOp hc _ _ _ ρ.toHomUnits h, fun _ => rfl, fun x =>
    (PHom.D_ofOp hc _ _ _ ρ.toHomUnits h x).trans (in1_add_in2 _ _)⟩

theorem nonempty_quo (hc : ConnPerfect Γ) (Z : Semi (lieQ Γ)) : ∃ Q : Quo Γ, Q.Z = Z := by
  obtain ⟨C⟩ := nonempty_qco Z.R (brSpan Z.R)
  let ρ : Γ →* QMat (d + C.n) :=
    { toFun := fun g => dg2 (Z.δ ((g : GL (Fin d) ℚ) : QMat d)) (C.op (cj g))
      map_one' := by
        change dg2 (Z.δ 1) (C.op (cj 1)) = 1
        rw [Z.δ_one, cj_one, C.op_one, dg2_one]
      map_mul' := fun g h => by
        rw [dg2_mul, Subgroup.coe_mul, Units.val_mul, cj_mul,
          Z.δ_mul _ (Z.mem_T hc g.2) _ (Z.mem_T hc h.2),
          C.op_mul (T := cj g) (fun x _ hx => Z.AdQ_N hc g.2 hx) fun x hx => Z.AdQ_R hc h.2 hx] }
  obtain ⟨P, h1, h2⟩ := exists_dgHom hc Z.δ C.op C.op_one ρ fun _ => rfl
  exact ⟨⟨Z, C, P, h1, h2⟩, rfl⟩

namespace Quo
variable (Q : Quo Γ)

theorem op_R {x : QMat d} (hx : x ∈ Q.Z.R) : Q.C.op (bB d x) = 0 :=
  Q.C.op_eq_zero fun _ hy => ⟨Q.Z.bq_R hx.1 hy, mem_brSpan hx hy⟩

theorem D_eq_zero {x : QMat d} (hx : x ∈ lieQ Γ) : Q.P.D x = 0 ↔ Q.Z.δ x = 0 := by
  rw [Q.D_eq, ← dg2_zero]
  refine ⟨fun h => by simpa using congrArg bl1 h, fun h => ?_⟩
  rw [Q.op_R ⟨hx, h⟩, h]

theorem mem_range {X : QMat (d + Q.C.n)} : X ∈ lieQ Q.P.ρ.range ↔ ∃ x ∈ lieQ Γ, Q.P.D x = X := by
  rw [Q.P.lieQ_range]; rfl

theorem trivRad : LieAlgebra.HasTrivialRadical ℚ (lieQA Q.P.ρ.range) :=
  AB.trivRad fun I hI hid hab => by
    have h1 : I.map (bl1L d Q.C.n) = ⊥ := Q.Z.ss _ (by
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Q.mem_range.1 (hI hX)
      exact ⟨x, hx, by change _ = bl1 _; rw [Q.D_eq, bl1_dg2]⟩) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨Y, hY, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Q.mem_range.1 (hI hY)
      refine ⟨_, hid _ (Q.P.D_mem hx) _ hY, ?_⟩
      change bl1 _ = bq _ (bl1 _)
      rw [← Q.P.D_bq hx hy, Q.D_eq, Q.D_eq, bl1_dg2, bl1_dg2, Q.Z.δ_bq hx hy]) (by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Q.mem_range.1 (hI hX)
      obtain ⟨y, hy, rfl⟩ := Q.mem_range.1 (hI hY)
      have := hab _ hX _ hY
      rw [Q.D_eq, Q.D_eq, dg2_mul, dg2_mul] at this
      change bl1 _ * bl1 _ = bl1 _ * bl1 _
      rw [Q.D_eq, Q.D_eq, bl1_dg2, bl1_dg2]
      simpa using congrArg bl1 this)
    refine (Submodule.eq_bot_iff _).2 fun X hX => ?_
    have h0 : bl1 X = 0 := (Submodule.mem_bot ℚ).1 (h1 ▸ Submodule.mem_map_of_mem hX)
    obtain ⟨x, hx, rfl⟩ := Q.mem_range.1 (hI hX)
    rw [Q.D_eq, bl1_dg2] at h0
    exact (Q.D_eq_zero hx).2 h0

theorem range_ne_bot (hne : lieQ Γ ≠ ⊥) : lieQ Q.P.ρ.range ≠ ⊥ := fun h =>
  Q.Z.map_ne_bot Q.P.conn hne ((Submodule.eq_bot_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact (Q.D_eq_zero hx).1 ((Submodule.mem_bot ℚ).1 (h ▸ Q.P.D_mem hx))))

variable (S : AdSys Q.P.ρ.range)

/-- The quotient map to the Lie model. -/
def π : QMat d →ₗ[ℚ] QVec S.𝔤.D := S.co ∘ₗ Q.P.D

/-- The action on `R ⧸ [R, R]`. -/
def f : QVec S.𝔤.D →ₗ[ℚ] QMat Q.C.n := bl2L d Q.C.n ∘ₗ S.emb

theorem f_int {x : QVec S.𝔤.D} (hx : IntV x) : IntM (Q.f S x) := fun _ _ => S.emb_int x hx _ _

theorem f_π {x : QMat d} (hx : x ∈ lieQ Γ) : Q.f S (Q.π S x) = Q.C.op (bB d x) := by
  change bl2 (S.emb (S.co (Q.P.D x))) = _
  rw [S.emb_co _ (Q.P.D_mem hx), Q.D_eq, bl2_dg2]

theorem π_AdQ (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) :
    Q.π S (AdQ g x) = S.op (Q.P.ρ g) *ᵥ Q.π S x := by
  change S.co (Q.P.D _) = _
  rw [Q.P.D_AdQ g hx, S.co_AdQ ⟨g, rfl⟩ (Q.P.D_mem hx)]; rfl

theorem π_eq_zero {x : QMat d} (hx : x ∈ lieQ Γ) : Q.π S x = 0 ↔ Q.Z.δ x = 0 := by
  rw [← Q.D_eq_zero hx]
  change S.co (Q.P.D x) = 0 ↔ _
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  rw [← S.emb_co _ (Q.P.D_mem hx), h, map_zero]

theorem rad_eq : rad Γ (Q.π S) = Q.Z.R :=
  Submodule.ext fun _ => and_congr_right fun hx => Q.π_eq_zero S hx

theorem radSys : RadSys Γ S.𝔤 (Q.π S) where
  conn := Q.P.conn
  surj y := let ⟨x, hx, e⟩ := Q.mem_range.1 (S.emb_mem y); ⟨x, hx, by
    change S.co (Q.P.D x) = y; rw [e, S.co_emb]⟩
  lie x hx y hy := by
    change S.co (Q.P.D _) = _
    rw [Q.P.D_bq hx hy]; exact S.co_br (Q.P.D_mem hx) (Q.P.D_mem hy)
  ad g hg x hx y hy e := by
    rw [Q.π_AdQ S ⟨g, hg⟩ hx, Q.π_AdQ S ⟨g, hg⟩ hy, e]
  nil := let ⟨r, hr⟩ := Q.Z.nil; ⟨r, fun l hl hx => hr l hl fun x h =>
    ⟨Q.Z.le (hx x h).1, (Q.π_eq_zero S (hx x h).1).1 (hx x h).2⟩⟩

theorem vecIn (hR : Q.Z.R ≠ ⊥) : VecIn Γ S.𝔤 (Q.π S) Q.C.φ (Q.f S) where
  sys := Q.radSys S
  pos := Nat.pos_of_ne_zero fun h => Q.Z.not_le_brSpan hR fun x hx =>
    (Q.C.ker x hx).1 (funext fun i => absurd i.2 (by omega))
  surj w := ⟨_, (Q.rad_eq S).ge (Q.C.ι_mem w), Q.C.φ_ι w⟩
  ker := by rw [Q.rad_eq]; exact Q.C.ker
  lie x hx y hy := by
    rw [Q.rad_eq] at hy
    rw [Q.f_π S hx, Q.C.op_apply (T := bB d x) (fun _ _ h => Q.Z.bq_N hx h) hy]; rfl

end Quo

end

end ModelSetup.AB
