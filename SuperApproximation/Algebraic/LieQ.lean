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

public import SuperApproximation.Algebraic.Descent
public import SuperApproximation.Algebraic.Semisimple

/-!
# The rational Lie algebra of a group of rational matrices

`lieQ Γ` is the tangent space at `1` of `Γ` defined by rational polynomials. Its span over
`ℚ̄` is the Lie algebra of the Zariski closure of `Γ`.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset
open ProductTheory (ev MVan mdir tan lie dd linP ev_linP mdir_linP lin_eq_sum co MGrp mem_tan)

namespace ModelSetup

noncomputable section

variable {d : ℕ}

/-! ### Descent of linear conditions -/

/-- `toMB` as a ring homomorphism. -/
abbrev mb (d : ℕ) : QMat d →+* MB d := (algebraMap ℚ Qbar).mapMatrix

theorem mb_apply (x : QMat d) : mb d x = toMB x := rfl

theorem mb_inj : Function.Injective (mb d) := fun x y h => by
  ext i j; exact (algebraMap ℚ Qbar).injective (congrFun (congrFun h i) j)

theorem mb_smul (c : ℚ) (x : QMat d) : mb d (c • x) = (c : Qbar) • mb d x := by
  ext i j; simp

/-- Apply a `ℚ`-linear form entrywise. -/
def projM (φ : Qbar →ₗ[ℚ] ℚ) (y : MB d) : QMat d := y.map φ

theorem projM_smul (φ : Qbar →ₗ[ℚ] ℚ) (a : Qbar) (x : QMat d) :
    projM φ (a • mb d x) = φ a • x := by
  ext i j
  change φ (a * algebraMap ℚ Qbar (x i j)) = φ a * x i j
  rw [mul_comm, eq_ratCast, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem mb_ext_proj {y z : MB d} (h : ∀ φ, projM φ y = projM φ z) : y = z := by
  ext i j
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro φ
  rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h φ) i) j

/-- The span over `ℚ̄` of a rational space of matrices. -/
def extB (W : Submodule ℚ (QMat d)) : Submodule Qbar (MB d) := Submodule.span Qbar (mb d '' W)

theorem mb_mem_extB {W : Submodule ℚ (QMat d)} {x : QMat d} (h : x ∈ W) : mb d x ∈ extB W :=
  Submodule.subset_span ⟨x, h, rfl⟩

theorem extB_le {W : Submodule ℚ (QMat d)} {T : Submodule Qbar (MB d)}
    (h : ∀ x ∈ W, mb d x ∈ T) : extB W ≤ T :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem projM_mem {W : Submodule ℚ (QMat d)} {y : MB d} (hy : y ∈ extB W)
    (φ : Qbar →ₗ[ℚ] ℚ) : projM φ y ∈ W := by
  induction hy using Submodule.span_induction generalizing φ with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    have := projM_smul φ 1 x
    rw [one_smul] at this
    rw [this]; exact W.smul_mem _ hx
  | zero =>
    have : projM φ (0 : MB d) = 0 := by ext; simp [projM]
    rw [this]; exact zero_mem _
  | add y z _ _ hy hz =>
    have : projM φ (y + z) = projM φ y + projM φ z := by ext; simp [projM]
    rw [this]; exact add_mem (hy φ) (hz φ)
  | smul a y _ hy =>
    exact hy (φ ∘ₗ LinearMap.mulLeft ℚ a)

/-- Extension of a rational linear map of matrices to `ℚ̄`. -/
def extL {e : ℕ} (L : QMat d →ₗ[ℚ] QMat e) : MB d →ₗ[Qbar] MB e where
  toFun y := ∑ i, ∑ j, y i j • mb e (L (Matrix.single i j 1))
  map_add' y z := by simp [add_smul, sum_add_distrib]
  map_smul' c y := by simp [smul_sum, mul_smul]

theorem extL_apply {e : ℕ} (L : QMat d →ₗ[ℚ] QMat e) (y : MB d) :
    extL L y = ∑ i, ∑ j, y i j • mb e (L (Matrix.single i j 1)) := rfl

theorem extL_mb {e : ℕ} (L : QMat d →ₗ[ℚ] QMat e) (x : QMat d) : extL L (mb d x) = mb e (L x) := by
  conv_rhs => rw [mat_eq_sum x]
  rw [extL_apply, map_sum L, map_sum (mb e)]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum L, map_sum (mb e)]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul L, mb_smul]; rfl

theorem projM_extL {e : ℕ} (L : QMat d →ₗ[ℚ] QMat e) (φ : Qbar →ₗ[ℚ] ℚ) (y : MB d) :
    projM φ (extL L y) = L (projM φ y) := by
  conv_rhs => rw [mat_eq_sum (projM φ y)]
  rw [extL_apply]
  have : ∀ (s : Finset (Fin d)) (f : Fin d → MB e), projM φ (∑ i ∈ s, f i) =
      ∑ i ∈ s, projM φ (f i) := fun s f => by ext; simp [projM, Matrix.sum_apply]
  simp only [this, projM_smul, map_sum, map_smul]
  rfl

/-- A projection onto a rational subspace. -/
theorem exists_proj {V : Type*} [AddCommGroup V] [Module ℚ V] (W : Submodule ℚ V) :
    ∃ π : V →ₗ[ℚ] V, (∀ x, π x ∈ W) ∧ ∀ x ∈ W, π x = x := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  exact ⟨W.projection W' hW', fun x => W.projection_apply_mem hW' x,
    fun x hx => W.projection_apply_of_mem_left hW' hx⟩

/-- A matrix all of whose rational projections lie in `W` lies in the span of `W`. -/
theorem mem_extB_of_proj {W : Submodule ℚ (QMat d)} {y : MB d}
    (h : ∀ φ, projM φ y ∈ W) : y ∈ extB W := by
  obtain ⟨π, h1, h2⟩ := exists_proj W
  have : extL π y = y := mb_ext_proj fun φ => by rw [projM_extL, h2 _ (h φ)]
  rw [← this, extL_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (mb_mem_extB (h1 _))

theorem mem_extB_iff {W : Submodule ℚ (QMat d)} {y : MB d} :
    y ∈ extB W ↔ ∀ φ, projM φ y ∈ W := ⟨projM_mem, mem_extB_of_proj⟩

theorem mb_mem_extB_iff {W : Submodule ℚ (QMat d)} {x : QMat d} : mb d x ∈ extB W ↔ x ∈ W := by
  refine ⟨fun h => ?_, mb_mem_extB⟩
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ Qbar).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ Qbar).injective)
  have h1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  have := projM_mem h φ
  rwa [← one_smul Qbar (mb d x), projM_smul, h1, one_smul] at this

/-! ### Descent of polynomials -/

/-- A rational polynomial over `ℚ̄`. -/
abbrev upP (f : QPoly d) : Poly d := MvPolynomial.map (algebraMap ℚ Qbar) f

theorem ev_upP (x : QMat d) (f : QPoly d) : ev (mb d x) (upP f) = algebraMap ℚ Qbar (ev x f) :=
  (map_eval (algebraMap ℚ Qbar) (co x) f).symm

theorem mdir_eq (g v : QMat d) (f : QPoly d) :
    mdir g v f = ∑ ij : Fin d × Fin d, v ij.1 ij.2 * ev g (pderiv ij f) := rfl

theorem mdir_upP (g v : QMat d) (f : QPoly d) :
    mdir (mb d g) (mb d v) (upP f) = algebraMap ℚ Qbar (mdir g v f) := by
  change ∑ ij : Fin d × Fin d, algebraMap ℚ Qbar (v ij.1 ij.2) * ev (mb d g) (pderiv ij (upP f)) = _
  rw [mdir_eq, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [pderiv_map, ev_upP, map_mul]

theorem mdir_upP' (g : QMat d) (y : MB d) (f : QPoly d) (φ : Qbar →ₗ[ℚ] ℚ) :
    mdir g (projM φ y) f = φ (mdir (mb d g) y (upP f)) := by
  change _ = φ (∑ ij : Fin d × Fin d, y ij.1 ij.2 * ev (mb d g) (pderiv ij (upP f)))
  rw [mdir_eq, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [pderiv_map, ev_upP, mul_comm (y _ _), eq_ratCast, ← Rat.smul_def, map_smul, smul_eq_mul,
    mul_comm]
  rfl

theorem mdir_sum {K κ : Type} [Field K] (g v : Matrix (Fin d) (Fin d) K) (s : Finset κ)
    (F : κ → MvPolynomial (Fin d × Fin d) K) : mdir g v (∑ k ∈ s, F k) = ∑ k ∈ s, mdir g v (F k) := by
  simp only [mdir, ProductTheory.dir, dd, map_sum, mul_sum]
  exact sum_comm

theorem mdir_C_mul {K : Type} [Field K] (g v : Matrix (Fin d) (Fin d) K) (c : K)
    (F : MvPolynomial (Fin d × Fin d) K) : mdir g v (C c * F) = c * mdir g v F := by
  simp only [mdir, ProductTheory.dir, ProductTheory.dd_mul, ProductTheory.dd_C, eval_C, mul_zero, zero_add]

theorem monomial_eq {K : Type} [Field K] (e : Fin d × Fin d →₀ ℕ) (c : K) :
    monomial e c = C c * monomial e 1 := by rw [C_mul_monomial, mul_one]

theorem proj_mul (φ : Qbar →ₗ[ℚ] ℚ) (c : ℚ) (a : Qbar) :
    φ (algebraMap ℚ Qbar c * a) = c * φ a := by
  rw [eq_ratCast, ← Rat.smul_def, map_smul, smul_eq_mul]

/-- The derivative of a polynomial over `ℚ̄` in a rational direction, projected to `ℚ`. -/
theorem mdir_projP (g v : QMat d) (f : Poly d) (φ : Qbar →ₗ[ℚ] ℚ) :
    mdir g v (projP φ f) = φ (mdir (mb d g) (mb d v) f) := by
  conv_rhs => rw [f.as_sum]
  rw [projP, mdir_sum, mdir_sum, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [monomial_eq e (φ _), monomial_eq e (f.coeff e), mdir_C_mul, mdir_C_mul]
  have : (monomial e (1 : Qbar) : Poly d) = upP (monomial e 1) := by simp
  rw [this, mdir_upP, mul_comm (f.coeff e), proj_mul, mul_comm]

/-! ### The rational Lie algebra -/

/-- The matrices of the elements of `Γ`. -/
def mq (Γ : Subgroup (GL (Fin d) ℚ)) : Set (QMat d) := (fun g : GL (Fin d) ℚ => (g : QMat d)) '' Γ

theorem mem_mq {Γ : Subgroup (GL (Fin d) ℚ)} {g : GL (Fin d) ℚ} (hg : g ∈ Γ) :
    (g : QMat d) ∈ mq Γ := ⟨g, hg, rfl⟩

theorem mvan_mq {Γ : Subgroup (GL (Fin d) ℚ)} {f : QPoly d} :
    MVan (mq Γ) f ↔ ∀ g ∈ Γ, ev (g : QMat d) f = 0 :=
  ⟨fun h g hg => h _ (mem_mq hg), by rintro h _ ⟨g, hg, rfl⟩; exact h g hg⟩

theorem mvan_bar {Γ : Subgroup (GL (Fin d) ℚ)} {f : Poly d} :
    MVan (ms (bar Γ)) f ↔ ∀ g ∈ Γ, ev (mb d (g : QMat d)) f = 0 :=
  ⟨fun h g hg => h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩, by rintro h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact h g hg⟩

theorem mgrpQ (Γ : Subgroup (GL (Fin d) ℚ)) : MGrp (mq Γ) where
  one := mem_mq Γ.one_mem
  mul := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact mem_mq (Γ.mul_mem ha hb)
  inv := by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, mem_mq (Γ.inv_mem ha), Units.mul_inv a⟩

/-- The rational Lie algebra of `Γ`. -/
def lieQ (Γ : Subgroup (GL (Fin d) ℚ)) : Submodule ℚ (QMat d) := lie (mq Γ)

theorem mvan_upP {Γ : Subgroup (GL (Fin d) ℚ)} {f : QPoly d} (h : MVan (mq Γ) f) :
    MVan (ms (bar Γ)) (upP f) :=
  mvan_bar.2 fun g hg => by rw [ev_upP, mvan_mq.1 h g hg, map_zero]

theorem mvan_projP {Γ : Subgroup (GL (Fin d) ℚ)} {f : Poly d} (h : MVan (ms (bar Γ)) f)
    (φ : Qbar →ₗ[ℚ] ℚ) : MVan (mq Γ) (projP φ f) :=
  mvan_mq.2 fun g hg => (evQ_projP φ f _).trans (by
    rw [show evM (toMB (g : QMat d)) f = 0 from mvan_bar.1 h g hg, map_zero])

theorem mb_mem_lieG {Γ : Subgroup (GL (Fin d) ℚ)} {x : QMat d} (hx : x ∈ lieQ Γ) :
    mb d x ∈ lieG (bar Γ) := fun f hf => by
  rw [← sub_zero (mdir 1 (mb d x) f), ← Module.forall_dual_apply_eq_zero_iff ℚ, sub_zero]
  intro φ
  rw [← map_one (mb d), ← mdir_projP]
  exact hx _ (mvan_projP hf φ)

/-- The Lie algebra of the Zariski closure is spanned by the rational Lie algebra. -/
theorem lieG_bar (Γ : Subgroup (GL (Fin d) ℚ)) : lieG (bar Γ) = extB (lieQ Γ) := by
  refine le_antisymm (fun y hy => mem_extB_of_proj fun φ f hf => ?_)
    (extB_le fun x hx => mb_mem_lieG hx)
  rw [mdir_upP', map_one, hy _ (mvan_upP hf), map_zero]

theorem lieG_zclG_bar (Γ : Subgroup (GL (Fin d) ℚ)) : lieG (zclG (bar Γ)) = extB (lieQ Γ) := by
  rw [lieG_zclG, lieG_bar]

theorem lieG_comp (Γ : Subgroup (GL (Fin d) ℚ)) : lieG (comp Γ) = extB (lieQ Γ) := by
  rw [comp, lieG_comp0, lieG_zclG_bar]

theorem lieQ_comp0Pre (Γ : Subgroup (GL (Fin d) ℚ)) : lieQ (comp0Pre Γ) = lieQ Γ := by
  have : extB (lieQ (comp0Pre Γ)) = extB (lieQ Γ) := by
    rw [← lieG_zclG_bar, ← lieG_comp, zclG_comp0Pre]
  ext x; rw [← mb_mem_extB_iff, this, mb_mem_extB_iff]

theorem lieQ_eq_of_zclG {Γ Δ : Subgroup (GL (Fin d) ℚ)} (h : zclG (bar Δ) = zclG (bar Γ)) :
    lieQ Δ = lieQ Γ := by
  have : extB (lieQ Δ) = extB (lieQ Γ) := by rw [← lieG_zclG_bar, h, lieG_zclG_bar]
  ext x; rw [← mb_mem_extB_iff, this, mb_mem_extB_iff]

/-! ### Conjugation and brackets -/

/-- `g x g⁻¹` over `ℚ`. -/
def AdQ (g : GL (Fin d) ℚ) (x : QMat d) : QMat d :=
  (g : QMat d) * x * ((g⁻¹ : GL (Fin d) ℚ) : QMat d)

theorem mb_AdQ (g : GL (Fin d) ℚ) (x : QMat d) : mb d (AdQ g x) = Ad (toBar g) (mb d x) := by
  rw [AdQ, map_mul, map_mul, Ad, ← map_inv]; rfl

theorem AdQ_mul (g h : GL (Fin d) ℚ) (x : QMat d) : AdQ (g * h) x = AdQ g (AdQ h x) := by
  simp [AdQ, Matrix.mul_assoc]

theorem AdQ_one (x : QMat d) : AdQ (1 : GL (Fin d) ℚ) x = x := by simp [AdQ]

theorem AdQ_bracket (g : GL (Fin d) ℚ) (x y : QMat d) :
    AdQ g (x * y - y * x) = AdQ g x * AdQ g y - AdQ g y * AdQ g x :=
  mb_inj (by simp only [map_sub, map_mul, mb_AdQ]; exact Ad_bracket _ _ _)

theorem AdQ_mem {Γ : Subgroup (GL (Fin d) ℚ)} {g : GL (Fin d) ℚ} (hg : g ∈ Γ) {x : QMat d}
    (hx : x ∈ lieQ Γ) : AdQ g x ∈ lieQ Γ := by
  rw [← mb_mem_extB_iff, ← lieG_bar, mb_AdQ]
  exact Ad_mem_self (H := bar Γ) ⟨g, hg, rfl⟩ (mb_mem_lieG hx)

/-- If `Ad g x ≡ x` modulo `W` for `g ∈ Γ`, then `[y, x] ∈ W` for `y ∈ lieQ Γ`. -/
theorem brQ_mem_of_Ad {Γ : Subgroup (GL (Fin d) ℚ)} {W : Submodule ℚ (QMat d)} {x y : QMat d}
    (h : ∀ g ∈ Γ, AdQ g x - x ∈ W) (hy : y ∈ lieQ Γ) : y * x - x * y ∈ W :=
  bracket_mem (mgrpQ Γ) (by
    rintro _ ⟨g, hg, rfl⟩ g' e
    rw [left_inv_eq_right_inv (Units.inv_mul g) e |>.symm]; exact h g hg) hy

theorem brQ_mem {Γ : Subgroup (GL (Fin d) ℚ)} {x y : QMat d} (hy : y ∈ lieQ Γ)
    (hx : x ∈ lieQ Γ) : y * x - x * y ∈ lieQ Γ :=
  brQ_mem_of_Ad (fun g hg => sub_mem (AdQ_mem hg hx) hx) hy

theorem br_mem_extB {A B W : Submodule ℚ (QMat d)}
    (h : ∀ x ∈ A, ∀ y ∈ B, x * y - y * x ∈ W) {x y : MB d} (hx : x ∈ extB A) (hy : y ∈ extB B) :
    x * y - y * x ∈ extB W := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      rw [← map_mul, ← map_mul, ← map_sub]; exact mb_mem_extB (h x hx y hy)
    | zero => simp
    | add a b _ _ ha hb =>
      convert add_mem ha hb using 1
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    | smul c a _ ha =>
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; exact Submodule.smul_mem _ _ ha
  | zero => simp
  | add a b _ _ ha hb =>
    convert add_mem ha hb using 1
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  | smul c a _ ha =>
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; exact Submodule.smul_mem _ _ ha

/-! ### As a Mathlib Lie algebra -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `lieQ Γ` as a Lie subalgebra of `M_d(ℚ)`. -/
def lieQA (Γ : Subgroup (GL (Fin d) ℚ)) : LieSubalgebra ℚ (QMat d) :=
  { lieQ Γ with lie_mem' := fun hx hy => brQ_mem hx hy }

theorem coe_brQ {Γ : Subgroup (GL (Fin d) ℚ)} (x y : lieQA Γ) :
    ((⁅x, y⁆ : lieQA Γ) : QMat d) = (x : QMat d) * y - y * x := rfl

/-- The rational Lie algebra has trivial radical if the Lie algebra over `ℚ̄` has no
nonzero abelian ideal. -/
theorem hasTrivialRadicalQ {Γ : Subgroup (GL (Fin d) ℚ)} {H : Subgroup (GB d)}
    (hH : lieG H = extB (lieQ Γ))
    (h : ∀ W, IsIdl H W → (∀ x ∈ W, ∀ y ∈ W, x * y = y * x) → W = ⊥) :
    LieAlgebra.HasTrivialRadical ℚ (lieQA Γ) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  let A : Submodule ℚ (QMat d) := (I : Submodule ℚ (lieQA Γ)).map (lieQ Γ).subtype
  have hA : ∀ x : lieQA Γ, (x : QMat d) ∈ A ↔ x ∈ I := fun x =>
    ⟨by rintro ⟨y, hy, e⟩; rwa [← Subtype.ext e], fun h => ⟨x, h, rfl⟩⟩
  have hle : A ≤ lieQ Γ := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hbot : extB A = ⊥ := h _ ⟨by rw [hH]; exact Submodule.span_mono (Set.image_mono hle),
    fun y hy w hw => br_mem_extB (A := lieQ Γ) (B := A) (by
      rintro y hy _ ⟨x, hx, rfl⟩
      exact (hA ⁅(⟨y, hy⟩ : lieQA Γ), x⁆).2 (I.lie_mem hx)) (hH.le hy) hw⟩ (by
      intro x hx y hy
      have := br_mem_extB (A := A) (B := A) (W := ⊥) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact congrArg (fun z : I => ((z : lieQA Γ) : QMat d))
          (trivial_lie_zero I I ⟨x, hx⟩ ⟨y, hy⟩)) hx hy
      exact sub_eq_zero.1 ((Submodule.mem_bot _).1
        (extB_le (T := ⊥) (fun z hz => by rw [(Submodule.mem_bot _).1 hz]; simp) this)))
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  have := mb_mem_extB ((hA x).2 hx)
  rw [hbot, Submodule.mem_bot, ← map_zero (mb d)] at this
  exact Subtype.ext (mb_inj this)

theorem hasTrivialRadicalQ_of_semisimple {Γ : Subgroup (GL (Fin d) ℚ)}
    (hs : IsSemisimple (comp Γ : Set (GB d))) : LieAlgebra.HasTrivialRadical ℚ (lieQA Γ) :=
  hasTrivialRadicalQ (lieG_comp Γ) fun _ hW hab =>
    eq_bot_of_abelian (zclosed_comp Γ) (zirr_comp Γ) hs hW hab

end

end ModelSetup
