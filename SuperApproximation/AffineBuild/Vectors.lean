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

public import SuperApproximation.AffineBuild.Levi

@[expose] public section

set_option linter.all false

open Shared Finset Matrix
open Calculus.Ad (mat_ext)
open Expansion.Alg
open ModelSetup (wsp envE algE wpr)
open ModelSetup.PO
open ModelSetup.AB (VecIn)

namespace SumProduct.AA

noncomputable section

/-!
# The rational affine data of a `RadSys`

We prove `VecC'`. The cocycle `v` is in general not a linear function of `Ad g - 1`, so it
is characterized by the identity `v_spec`.
-/

open ModelSetup (AdQ AdQ_mem AdQ_mul AdQ_one AdQ_bracket lieQ brQ_mem)
open ModelSetup.PO.RadSys (mem_rad sub_mem_rad)

/-- The rational affine data. -/
structure VecOut' {d n : ℕ} (Γ : Subgroup (GL (Fin d) ℚ)) (𝔤 : LieModel)
    (π : QMat d →ₗ[ℚ] QVec 𝔤.D) (φ : QMat d →ₗ[ℚ] QVec n) (f : QVec 𝔤.D →ₗ[ℚ] QMat n) where
  f_lie : ∀ x y, f (𝔤.ad x *ᵥ y) = f x * f y - f y * f x
  cas : (casimir 𝔤 f).det ≠ 0
  gen_f : ∃ R : ℕ, 1 ≤ R ∧ (1 : QMat n) ∈ envF f ∧ envF f ≤ Submodule.span ℚ (fWords f R)
  trace : ∀ y ∈ envF f, (∀ z ∈ envF f, (y * z).trace = 0) → y = 0
  /-- The differential of `v`: agrees with `φ` on `R` and vanishes on a Levi section. -/
  φ' : QMat d →ₗ[ℚ] QVec n
  φ'_eq : ∀ x ∈ rad Γ π, φ' x = φ x
  φ'_lie : ∀ x ∈ lieQ Γ, ∀ y ∈ lieQ Γ, φ' (bq x y) = f (π x) *ᵥ φ' y - f (π y) *ᵥ φ' x
  σ : Γ →* GL (Fin n) ℚ
  ad : ∀ (g : Γ), ∀ y ∈ rad Γ π, φ (AdQ g y) = ((σ g : GL (Fin n) ℚ) : QMat n) *ᵥ φ y
  σ_f : ∀ (g : Γ), ∀ x ∈ lieQ Γ, ((σ g : GL (Fin n) ℚ) : QMat n) * f (π x) =
    f (π (AdQ g x)) * ((σ g : GL (Fin n) ℚ) : QMat n)
  v : Γ → QVec n
  v_mul : ∀ g h, v (g * h) = v g + ((σ g : GL (Fin n) ℚ) : QMat n) *ᵥ v h
  /-- Conjugation by `g` acts on `L ⧸ [R, R]` as conjugation by `(σ g, v g)`. -/
  v_spec : ∀ (g : Γ), ∀ x ∈ lieQ Γ, φ' (AdQ g x) =
    ((σ g : GL (Fin n) ℚ) : QMat n) *ᵥ φ' x - f (π (AdQ g x)) *ᵥ v g
  /-- `σ g - 1` as a linear function of `Ad g - 1`. -/
  A : Module.End ℚ (QMat d) →ₗ[ℚ] QMat n
  lin : ∀ g : Γ, A (cj g - 1) = ((σ g : GL (Fin n) ℚ) : QMat n) - 1
  diff : ∀ x ∈ lieQ Γ, A (bB d x) = f (π x)
  dense : ∀ y ∈ envF f, ∀ w : QVec n,
    (y, w) ∈ Submodule.span ℚ (Set.range fun g : Γ => (((σ g : GL (Fin n) ℚ) : QMat n) - 1, v g))

/-- The rational affine data exist. -/
def VecC' : Prop :=
  ∀ (d n : ℕ) (Γ : Subgroup (GL (Fin d) ℚ)) (𝔤 : LieModel) (π : QMat d →ₗ[ℚ] QVec 𝔤.D)
    (φ : QMat d →ₗ[ℚ] QVec n) (f : QVec 𝔤.D →ₗ[ℚ] QMat n), VecIn Γ 𝔤 π φ f →
    Nonempty (VecOut' Γ 𝔤 π φ f)

variable {d n : ℕ}

/-- The operator `T` read in the coordinates `(e, φ)`. -/
def sand (e : QVec n →ₗ[ℚ] QMat d) (φ : QMat d →ₗ[ℚ] QVec n) :
    Module.End ℚ (QMat d) →ₗ[ℚ] QMat n where
  toFun T := LinearMap.toMatrix' (φ ∘ₗ T ∘ₗ e)
  map_add' T T' := by rw [← map_add]; congr 1; ext w i; simp
  map_smul' c T := by rw [← map_smul]; congr 1; ext w i; simp

theorem sand_mulVec (e : QVec n →ₗ[ℚ] QMat d) (φ : QMat d →ₗ[ℚ] QVec n)
    (T : Module.End ℚ (QMat d)) (w : QVec n) : sand e φ T *ᵥ w = φ (T (e w)) :=
  LinearMap.toMatrix'_mulVec (φ ∘ₗ T ∘ₗ e) w

/-- A Levi decomposition of `L ⧸ [R, R]`. -/
structure Lev (Γ : Subgroup (GL (Fin d) ℚ)) (𝔤 : LieModel) (π : QMat d →ₗ[ℚ] QVec 𝔤.D)
    (φ : QMat d →ₗ[ℚ] QVec n) (f : QVec 𝔤.D →ₗ[ℚ] QMat n) where
  H : VecIn Γ 𝔤 π φ f
  e : QVec n →ₗ[ℚ] QMat d
  e_mem : ∀ w, e w ∈ rad Γ π
  φ_e : ∀ w, φ (e w) = w
  s : QVec 𝔤.D →ₗ[ℚ] QMat d
  s_mem : ∀ x, s x ∈ lieQ Γ
  π_s : ∀ x, π (s x) = x
  s_lie : ∀ x y, φ (bq (s x) (s y) - s (bk x y)) = 0

theorem nonempty_lev {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}
    {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (H : VecIn Γ 𝔤 π φ f) :
    Nonempty (Lev Γ 𝔤 π φ f) :=
  let ⟨e, h1, h2⟩ := exists_e H
  let ⟨s, h3, h4, h5⟩ := exists_levi H
  ⟨⟨H, e, h1, h2, s, h3, h4, h5⟩⟩

theorem adQ_brSpan {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}
    {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (H : VecIn Γ 𝔤 π φ f) (g : Γ)
    {x : QMat d} (hx : x ∈ ModelSetup.brSpan (rad Γ π)) : AdQ g x ∈ ModelSetup.brSpan (rad Γ π) := by
  have : ModelSetup.brSpan (rad Γ π) ≤ (ModelSetup.brSpan (rad Γ π)).comap (cj g) :=
    ModelSetup.brSpan_le fun a ha b hb => by
      rw [Submodule.mem_comap, cj_apply, AdQ_bracket]
      exact ModelSetup.mem_brSpan (adQ_rad H g ha) (adQ_rad H g hb)
  exact this hx

theorem ops_ind {Γ : Subgroup (GL (Fin d) ℚ)} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (U : Submodule ℚ V) (Φ : Module.End ℚ (QMat d) → V) (hadd : ∀ T T', Φ (T + T') = Φ T + Φ T')
    (hsmul : ∀ (c : ℚ) T, Φ (c • T) = c • Φ T) (h : ∀ g : Γ, Φ (cj g - 1) ∈ U)
    {T : Module.End ℚ (QMat d)} (hT : T ∈ ops Γ) : Φ T ∈ U := by
  induction hT using Submodule.span_induction with
  | mem _ h' => obtain ⟨g, rfl⟩ := h'; exact h g
  | zero => have := hsmul 0 0; rw [zero_smul, zero_smul] at this; rw [this]; exact U.zero_mem
  | add x y _ _ hx hy => rw [hadd]; exact add_mem hx hy
  | smul c x _ hx => rw [hsmul]; exact U.smul_mem c hx

theorem lie_aux {V : Type*} [AddCommGroup V] {a c k m : V} (h : a - k = 0) :
    c - k = c - m - -(m - a) := by
  have : c - k = c - m - -(m - a) + (a - k) := by abel
  rw [this, h, add_zero]

namespace Lev
variable {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}
  {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (L : Lev Γ 𝔤 π φ f)

/-- The vector component. -/
def ψ : QMat d →ₗ[ℚ] QVec n := φ ∘ₗ (LinearMap.id - L.s ∘ₗ π)

theorem ψ_apply (x : QMat d) : L.ψ x = φ (x - L.s (π x)) := rfl

theorem res_mem {x : QMat d} (hx : x ∈ lieQ Γ) : x - L.s (π x) ∈ rad Γ π :=
  sub_mem_rad hx (L.s_mem _) (L.π_s _).symm

theorem ψ_rad {x : QMat d} (hx : x ∈ rad Γ π) : L.ψ x = φ x := by
  rw [ψ_apply, (mem_rad.1 hx).2, map_zero, sub_zero]

theorem ψ_s (x : QVec 𝔤.D) : L.ψ (L.s x) = 0 := by rw [ψ_apply, L.π_s, sub_self, map_zero]

theorem ψ_lie {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ lieQ Γ) :
    L.ψ (bq x y) = f (π x) *ᵥ L.ψ y - f (π y) *ᵥ L.ψ x := by
  have h := L.s_lie (π x) (π y)
  have h1 := L.H.lie x hx _ (L.res_mem hy)
  have h2 := φ_bq_rad' L.H (L.res_mem hx) (L.s_mem (π y))
  rw [L.π_s] at h2
  rw [← ψ_apply] at h1 h2
  rw [← h1, ← neg_neg (f (π y) *ᵥ L.ψ x), ← h2, ψ_apply, L.H.sys.lie x hx y hy,
    bq_sub_r, bq_sub_l, ← B_eq, ← B_eq, ← B_eq, map_sub, map_sub, map_sub, B_eq, B_eq, B_eq]
  rw [map_sub] at h
  exact lie_aux h

/-! ### The action of `Γ` -/

/-- The operator `T` read on `R ⧸ [R, R]`. -/
def A : Module.End ℚ (QMat d) →ₗ[ℚ] QMat n := sand L.e φ

/-- The action of `g` on `R ⧸ [R, R]`. -/
def S (g : Γ) : QMat n := L.A (cj g)

theorem S_mulVec (g : Γ) {y : QMat d} (hy : y ∈ rad Γ π) : L.S g *ᵥ φ y = φ (AdQ g y) := by
  rw [S, A, sand_mulVec, ← cj_apply, ← sub_eq_zero, ← map_sub, ← map_sub]
  have h1 : L.e (φ y) - y ∈ rad Γ π := sub_mem (L.e_mem _) hy
  have h2 := (L.H.ker _ h1).1 (by rw [map_sub, L.φ_e, sub_self])
  exact (L.H.ker _ (adQ_rad L.H g h1)).2 (adQ_brSpan L.H g h2)

theorem S_mulVec' (g : Γ) (w : QVec n) : L.S g *ᵥ w = φ (AdQ g (L.e w)) := sand_mulVec _ _ _ _

theorem S_one : L.S 1 = 1 := mat_ext fun w => by
  rw [S_mulVec', OneMemClass.coe_one, AdQ_one, L.φ_e, one_mulVec]

theorem S_mul (g h : Γ) : L.S (g * h) = L.S g * L.S h := mat_ext fun w => by
  rw [← mulVec_mulVec, L.S_mulVec' (g * h), L.S_mulVec' h, L.S_mulVec g (adQ_rad L.H h (L.e_mem w)),
    MulMemClass.coe_mul, AdQ_mul]

theorem A_cj (g : Γ) : L.A (cj g - 1) = L.S g - 1 := by
  rw [map_sub, ← S]
  congr 1
  exact mat_ext fun w => by rw [A, sand_mulVec, one_mulVec]; exact L.φ_e w

theorem A_bB {x : QMat d} (hx : x ∈ lieQ Γ) : L.A (bB d x) = f (π x) := mat_ext fun w => by
  rw [A, sand_mulVec]
  change φ (bq x (L.e w)) = _
  rw [L.H.lie x hx _ (L.e_mem w), L.φ_e]

/-- `S` as a homomorphism. -/
def hom : Γ →* GL (Fin n) ℚ :=
  MonoidHom.toHomUnits { toFun := L.S, map_one' := L.S_one, map_mul' := L.S_mul }

theorem S_f' (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) (w : QVec n) :
    L.S g *ᵥ f (π x) *ᵥ w = f (π (AdQ g x)) *ᵥ L.S g *ᵥ w := by
  rw [← L.φ_e w, ← L.H.lie x hx _ (L.e_mem w),
    L.S_mulVec g (L.H.sys.bq_mem_rad hx (L.e_mem w)), L.S_mulVec g (L.e_mem w),
    ← L.H.lie _ (AdQ_mem g.2 hx) _ (adQ_rad L.H g (L.e_mem w)), AdQ_bracket]

/-- The action of `g` on the quotient. -/
def ρ (g : Γ) : Module.End ℚ (QVec 𝔤.D) := π ∘ₗ cj g ∘ₗ L.s

theorem ρ_apply (g : Γ) (x : QVec 𝔤.D) : L.ρ g x = π (AdQ g (L.s x)) := rfl

theorem ρ_π (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) : L.ρ g (π x) = π (AdQ g x) :=
  L.H.sys.ad g g.2 _ (L.s_mem _) x hx (L.π_s _)

theorem ρ_inv (g : Γ) (x : QVec 𝔤.D) : L.ρ g (L.ρ g⁻¹ x) = x := by
  rw [L.ρ_apply g⁻¹, L.ρ_π g (AdQ_mem (g⁻¹).2 (L.s_mem x)), ← AdQ_mul, ← MulMemClass.coe_mul,
    mul_inv_cancel, OneMemClass.coe_one, AdQ_one, L.π_s]

theorem ρ_inv' (g : Γ) (x : QVec 𝔤.D) : L.ρ g⁻¹ (L.ρ g x) = x := by
  simpa using L.ρ_inv g⁻¹ x

theorem ρ_bk (g : Γ) (x y : QVec 𝔤.D) : L.ρ g (bk x y) = bk (L.ρ g x) (L.ρ g y) := by
  have h := brQ_mem (L.s_mem x) (L.s_mem y)
  have := L.ρ_π g h
  rwa [L.H.sys.lie _ (L.s_mem x) _ (L.s_mem y), L.π_s, L.π_s, AdQ_bracket,
    L.H.sys.lie _ (AdQ_mem g.2 (L.s_mem x)) _ (AdQ_mem g.2 (L.s_mem y))] at this

theorem S_f (g : Γ) (x : QVec 𝔤.D) (w : QVec n) :
    L.S g *ᵥ f x *ᵥ w = f (L.ρ g x) *ᵥ L.S g *ᵥ w := by
  have := L.S_f' g (L.s_mem x) w
  rwa [L.π_s] at this

/-! ### The cocycle -/

/-- The displacement of the Levi section. -/
def δ (g : Γ) : QVec 𝔤.D →ₗ[ℚ] QVec n := L.ψ ∘ₗ cj g ∘ₗ L.s

theorem δ_apply (g : Γ) (x : QVec 𝔤.D) : L.δ g x = L.ψ (AdQ g (L.s x)) := rfl

theorem ψ_ad (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) :
    L.ψ (AdQ g x) = L.S g *ᵥ L.ψ x + L.δ g (π x) := by
  rw [L.ψ_apply x, L.S_mulVec g (L.res_mem hx), ← L.ψ_rad (adQ_rad L.H g (L.res_mem hx)),
    δ_apply, ← map_add, ← cj_apply, ← cj_apply, ← cj_apply, ← map_add, sub_add_cancel]

theorem δ_bk (g : Γ) (x y : QVec 𝔤.D) :
    L.δ g (bk x y) = f (L.ρ g x) *ᵥ L.δ g y - f (L.ρ g y) *ᵥ L.δ g x := by
  have h := brQ_mem (L.s_mem x) (L.s_mem y)
  have := L.ψ_ad g h
  rw [L.H.sys.lie _ (L.s_mem x) _ (L.s_mem y), L.π_s, L.π_s, AdQ_bracket,
    L.ψ_lie (AdQ_mem g.2 (L.s_mem x)) (AdQ_mem g.2 (L.s_mem y))] at this
  rw [L.ψ_lie (L.s_mem x) (L.s_mem y), ψ_s, ψ_s, mulVec_zero, mulVec_zero, sub_zero,
    mulVec_zero, zero_add] at this
  exact this.symm

theorem exists_v (g : Γ) : ∃ w : QVec n, ∀ x, L.δ g x = -(f (L.ρ g x) *ᵥ w) := by
  obtain ⟨w, -, hw⟩ := whitehead1 (isRep_fE (f_lie L.H)) stab_top (Δ := L.δ g ∘ₗ L.ρ g⁻¹)
    (fun x y => by
      simp only [LinearMap.comp_apply, fE_apply, L.ρ_bk, L.δ_bk, L.ρ_inv]) fun _ => trivial
  refine ⟨-w, fun x => ?_⟩
  have := hw (L.ρ g x)
  rw [LinearMap.comp_apply, L.ρ_inv', fE_apply] at this
  rw [this, mulVec_neg, neg_neg]

/-- The cocycle. -/
def v (g : Γ) : QVec n := (L.exists_v g).choose

theorem δ_eq (g : Γ) (x : QVec 𝔤.D) : L.δ g x = -(f (L.ρ g x) *ᵥ L.v g) :=
  (L.exists_v g).choose_spec x

theorem v_spec (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) :
    L.ψ (AdQ g x) = L.S g *ᵥ L.ψ x - f (π (AdQ g x)) *ᵥ L.v g := by
  rw [L.ψ_ad g hx, δ_eq, L.ρ_π g hx, sub_eq_add_neg]

theorem v_eq {g : Γ} {w : QVec n}
    (h : ∀ x, L.δ g x = -(f (π (AdQ g (L.s x))) *ᵥ w)) : L.v g = w := by
  refine sub_eq_zero.1 (noInv L.H _ fun z => ?_)
  rw [← L.ρ_inv g z, mulVec_sub, sub_eq_zero, ← neg_inj, ← δ_eq, h]; rfl

theorem v_mul (g h : Γ) : L.v (g * h) = L.v g + L.S g *ᵥ L.v h := L.v_eq fun x => by
  have hx := AdQ_mem h.2 (L.s_mem x)
  rw [δ_apply, MulMemClass.coe_mul, AdQ_mul, L.v_spec g hx, ← δ_apply, δ_eq,
    mulVec_neg, S_f, L.ρ_apply h, L.ρ_π g hx, mulVec_add]
  abel

/-! ### Density -/

/-- The span of the pairs `(S g - 1, v g)`. -/
def W : Submodule ℚ (QMat n × QVec n) := Submodule.span ℚ (Set.range fun g => (L.S g - 1, L.v g))

theorem mem_W (g : Γ) : (L.S g - 1, L.v g) ∈ L.W := Submodule.subset_span ⟨g, rfl⟩

theorem W_ind {P : QMat n × QVec n → Prop} (h : ∀ g, P (L.S g - 1, L.v g)) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (c : ℚ) x, P x → P (c • x))
    {z : QMat n × QVec n} (hz : z ∈ L.W) : P z := by
  induction hz using Submodule.span_induction with
  | mem _ h' => obtain ⟨g, rfl⟩ := h'; exact h g
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c x hx

theorem W_left (g : Γ) {z : QMat n × QVec n} (hz : z ∈ L.W) :
    (L.S g * z.1, L.S g *ᵥ z.2) ∈ L.W := by
  refine L.W_ind (P := fun z => (L.S g * z.1, L.S g *ᵥ z.2) ∈ L.W) (fun h => ?_) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_) hz
  · convert sub_mem (L.mem_W (g * h)) (L.mem_W g) using 1
    simp [S_mul, v_mul, mul_sub]
  · simp [Prod.zero_eq_mk.symm]
  · simpa [mul_add, mulVec_add] using add_mem hx hy
  · simpa [mulVec_smul] using L.W.smul_mem c hx

theorem W_mul' (h : Γ) {z : QMat n × QVec n} (hz : z ∈ L.W) :
    (z.1 * (L.S h - 1), z.1 *ᵥ L.v h) ∈ L.W := by
  refine L.W_ind (P := fun z => (z.1 * (L.S h - 1), z.1 *ᵥ L.v h) ∈ L.W) (fun g => ?_) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_) hz
  · convert sub_mem (sub_mem (L.mem_W (g * h)) (L.mem_W g)) (L.mem_W h) using 1
    ext1
    · simp only [S_mul, Prod.fst_sub, mul_sub, sub_mul, mul_one, one_mul]; abel
    · simp [v_mul, sub_mulVec]
  · simp [Prod.zero_eq_mk.symm]
  · simpa [add_mul, add_mulVec] using add_mem hx hy
  · simpa [smul_mulVec] using L.W.smul_mem c hx

theorem W_mul {z z' : QMat n × QVec n} (hz : z ∈ L.W) (hz' : z' ∈ L.W) :
    (z.1 * z'.1, z.1 *ᵥ z'.2) ∈ L.W := by
  refine L.W_ind (P := fun z' => (z.1 * z'.1, z.1 *ᵥ z'.2) ∈ L.W) (fun h => L.W_mul' h hz) ?_
    (fun x y hx hy => ?_) (fun c x hx => ?_) hz'
  · simp [Prod.zero_eq_mk.symm]
  · simpa [mul_add, mulVec_add] using add_mem hx hy
  · simpa [mulVec_smul] using L.W.smul_mem c hx

/-- The projection of `W`. -/
def W₁ : Submodule ℚ (QMat n) := L.W.map (LinearMap.fst ℚ _ _)

/-- The vectors in `W`. -/
def K : Submodule ℚ (QVec n) := L.W.comap (LinearMap.inr ℚ _ _)

theorem mem_K {w : QVec n} : w ∈ L.K ↔ ((0 : QMat n), w) ∈ L.W := Iff.rfl

theorem exists_W₁ {a : QMat n} (ha : a ∈ L.W₁) : ∃ b, (a, b) ∈ L.W := by
  obtain ⟨⟨a, b⟩, h, rfl⟩ := ha; exact ⟨b, h⟩

theorem A_mem {T : Module.End ℚ (QMat d)} (hT : T ∈ ops Γ) : L.A T ∈ L.W₁ := by
  refine ops_ind L.W₁ L.A (map_add _) (map_smul _) (fun g => ?_) hT
  rw [A_cj]; exact ⟨_, L.mem_W g, rfl⟩

theorem envF_le_W₁ : envF f ≤ L.W₁ := by
  have hf : ∀ x, f x ∈ L.W₁ := fun x => by
    have := L.A_mem (ad_mem_ops L.H.sys.conn (L.s_mem x))
    rwa [L.A_bB (L.s_mem x), L.π_s] at this
  have key : ∀ R, ∀ t : Fin (R + 1) → QVec 𝔤.D, wprod f t ∈ L.W₁ := fun R => by
    induction R with
    | zero => intro t; simpa [wprod] using hf (t 0)
    | succ R ih =>
      intro t
      obtain ⟨b, hb⟩ := L.exists_W₁ (hf (t 0))
      obtain ⟨b', hb'⟩ := L.exists_W₁ (ih fun i => t i.succ)
      rw [wprod, List.ofFn_succ, List.prod_cons]
      exact ⟨_, L.W_mul hb hb', rfl⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_ | R, hR, t, rfl⟩
  · omega
  · exact key R t

theorem K_f (x : QVec 𝔤.D) {w : QVec n} (hw : w ∈ L.K) : f x *ᵥ w ∈ L.K := by
  have := L.A_bB (L.s_mem x)
  rw [L.π_s] at this
  rw [← this]
  refine ops_ind L.K (fun T => L.A T *ᵥ w) (fun _ _ => by rw [map_add, add_mulVec])
    (fun _ _ => by rw [map_smul, smul_mulVec]) (fun g => ?_)
    (ad_mem_ops L.H.sys.conn (L.s_mem x))
  rw [A_cj, sub_mulVec, one_mulVec]
  refine sub_mem ?_ hw
  have := L.W_left g (L.mem_K.1 hw)
  rwa [mul_zero] at this

theorem K_eq_top {w₀ : QVec n} (h₀ : ((1 : QMat n), w₀) ∈ L.W) : L.K = ⊤ := by
  have hv : ∀ g, L.v g - (L.S g - 1) *ᵥ w₀ ∈ L.K := fun g => by
    have := sub_mem (L.mem_W g) (L.W_mul (L.mem_W g) h₀)
    simpa [mem_K] using this
  refine gen L.H _ fun x w => ?_
  have := ops_ind L.K (fun T => L.ψ (T (L.s x)) - f (π (T (L.s x))) *ᵥ w₀ + L.A T *ᵥ f x *ᵥ w₀)
    (fun _ _ => by simp only [LinearMap.add_apply, map_add, add_mulVec]; abel)
    (fun _ _ => by simp only [LinearMap.smul_apply, map_smul, smul_mulVec, smul_add, smul_sub])
    (fun g => by
      have := neg_mem (L.K_f (L.ρ g x) (hv g))
      rw [A_cj, LinearMap.sub_apply, Module.End.one_apply, cj_apply, map_sub, map_sub,
        L.ψ_s, L.π_s, ← δ_apply, δ_eq, ← ρ_apply]
      convert this using 1
      simp only [map_sub, sub_mulVec, one_mulVec, mulVec_sub, S_f]
      abel) (ad_mem_ops L.H.sys.conn (L.e_mem w).1)
  rw [L.A_bB (L.e_mem w).1, (mem_rad.1 (L.e_mem w)).2] at this
  change L.ψ (bq (L.e w) (L.s x)) - f (π (bq (L.e w) (L.s x))) *ᵥ w₀ + _ ∈ L.K at this
  rw [L.ψ_rad (L.H.sys.bq_mem_rad' (L.e_mem w) (L.s_mem x)),
    (mem_rad.1 (L.H.sys.bq_mem_rad' (L.e_mem w) (L.s_mem x))).2,
    φ_bq_rad' L.H (L.e_mem w) (L.s_mem x), L.π_s, L.φ_e] at this
  simpa using this

theorem dense {y : QMat n} (hy : y ∈ envF f) (w : QVec n) : (y, w) ∈ L.W := by
  obtain ⟨_, -, h1, -⟩ := gen_f_of (f_lie L.H) (noInv L.H)
  obtain ⟨w₀, h₀⟩ := L.exists_W₁ (L.envF_le_W₁ h1)
  obtain ⟨b, hb⟩ := L.exists_W₁ (L.envF_le_W₁ hy)
  have : w - b ∈ L.K := by rw [L.K_eq_top h₀]; trivial
  simpa using add_mem hb (L.mem_K.1 this)

/-- The output. -/
def out : VecOut' Γ 𝔤 π φ f where
  f_lie := f_lie L.H
  cas := cas_det_ne (f_lie L.H) (noInv L.H)
  gen_f := gen_f_of (f_lie L.H) (noInv L.H)
  trace := trace_of (f_lie L.H) (noInv L.H)
  φ' := L.ψ
  φ'_eq _ := L.ψ_rad
  φ'_lie _ hx _ hy := L.ψ_lie hx hy
  σ := L.hom
  ad g _ hy := (L.S_mulVec g hy).symm
  σ_f g _ hx := mat_ext fun w => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact L.S_f' g hx w
  v := L.v
  v_mul := L.v_mul
  v_spec g _ hx := L.v_spec g hx
  A := L.A
  lin := L.A_cj
  diff _ := L.A_bB
  dense _ hy w := L.dense hy w

end Lev

theorem vec' : VecC' := fun _ _ _ _ _ _ _ H => ⟨(nonempty_lev H).some.out⟩

end

end SumProduct.AA
