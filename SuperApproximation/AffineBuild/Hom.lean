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

public import SuperApproximation.Local.Select
public import SuperApproximation.Perfect.Lift

/-!
# Polynomial homomorphisms between rational matrix groups

A `PHom Γ e` is a homomorphism `Γ →* GL e ℚ` given by rational polynomials. Its image has
connected perfect closure, the Lie algebra of the image is the image of the Lie algebra under
the differential, and the differential computes logarithms.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open ProductTheory (ev MVan mdir tan lie dd co ofCo cs IsTan dir cst mcl)
open Calculus (Dp sc sc_sub)
open Calculus.Ad (tp vp PVec Ds Dv mat_ind)
open ModelSetup.PO

namespace ModelSetup.AB

noncomputable section

/-! ### Polynomial maps between matrices of different sizes -/

section Gen
variable {K : Type} [Field K] {a b c : ℕ}

/-- A polynomial map from `a × a` to `b × b` matrices. -/
abbrev KM (K : Type) [Field K] (a b : ℕ) := Matrix (Fin b) (Fin b) (MvPolynomial (Fin a × Fin a) K)

/-- The value. -/
def kv (F : KM K a b) (g : Matrix (Fin a) (Fin a) K) : Matrix (Fin b) (Fin b) K := F.map (ev g)

/-- The derivative. -/
def kd (F : KM K a b) (g v : Matrix (Fin a) (Fin a) K) : Matrix (Fin b) (Fin b) K :=
  F.map (mdir g v)

/-- Pullback. -/
def kp (F : KM K a b) (P : MvPolynomial (Fin b × Fin b) K) : MvPolynomial (Fin a × Fin a) K :=
  aeval (co F) P

theorem ev_kp (F : KM K a b) (g : Matrix (Fin a) (Fin a) K) (P : MvPolynomial (Fin b × Fin b) K) :
    ev g (kp F P) = ev (kv F g) P := Shared.Dim.Geo'.ev_aeval (co g) (co F) P

theorem mdir_kp (F : KM K a b) (g v : Matrix (Fin a) (Fin a) K)
    (P : MvPolynomial (Fin b × Fin b) K) : mdir g v (kp F P) = mdir (kv F g) (kd F g v) P := by
  rw [mdir, dir, kp, ProductTheory.dd_aeval]
  have e : (eval (co g)).comp (aeval (R := K) (co F)).toRingHom = eval (co (kv F g)) :=
    RingHom.ext fun Q => Shared.Dim.Geo'.ev_aeval (co g) (co F) Q
  rw [e]; rfl

theorem tan_kv {S : Set (Matrix (Fin a) (Fin a) K)} {T : Set (Matrix (Fin b) (Fin b) K)}
    (F : KM K a b) (hF : ∀ x ∈ S, kv F x ∈ T) {g v : Matrix (Fin a) (Fin a) K}
    (hv : v ∈ tan S g) : kd F g v ∈ tan T (kv F g) := fun P hP => by
  rw [← mdir_kp]; exact hv _ fun x hx => by rw [ev_kp]; exact hP _ (hF x hx)

theorem kd_congr {S : Set (Matrix (Fin a) (Fin a) K)} {F G : KM K a b}
    (h : ∀ x ∈ S, kv F x = kv G x) {g v : Matrix (Fin a) (Fin a) K} (hv : v ∈ tan S g) :
    kd F g v = kd G g v := by
  ext i j
  have := hv (F i j - G i j) fun x hx => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h x hx) i) j
  rwa [ProductTheory.mdir_sub, sub_eq_zero] at this

/-- Composition. -/
def kc (F : KM K b c) (G : KM K a b) : KM K a c := F.map (kp G)

theorem kv_kc (F : KM K b c) (G : KM K a b) (g : Matrix (Fin a) (Fin a) K) :
    kv (kc F G) g = kv F (kv G g) := by ext i j; exact ev_kp G g (F i j)

theorem kd_kc (F : KM K b c) (G : KM K a b) (g v : Matrix (Fin a) (Fin a) K) :
    kd (kc F G) g v = kd F (kv G g) (kd G g v) := by ext i j; exact mdir_kp G g v (F i j)

theorem kv_mul (F G : KM K a b) (g : Matrix (Fin a) (Fin a) K) :
    kv (F * G) g = kv F g * kv G g := Matrix.map_mul

theorem kd_mul (F G : KM K a b) (g v : Matrix (Fin a) (Fin a) K) :
    kd (F * G) g v = kd F g v * kv G g + kv F g * kd G g v := by
  ext i j
  simp only [kd, kv, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, mdir, dir,
    ProductTheory.dd_sum, ProductTheory.dd_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem kv_cst (x : Matrix (Fin b) (Fin b) K) (g : Matrix (Fin a) (Fin a) K) :
    kv (cst x : KM K a b) g = x := by ext i j; simp [kv, cst]

theorem kd_cst (x : Matrix (Fin b) (Fin b) K) (g v : Matrix (Fin a) (Fin a) K) :
    kd (cst x : KM K a b) g v = 0 := by ext i j; simp [kd, cst, mdir, dir]

theorem kv_gen (g : Matrix (Fin a) (Fin a) K) : kv (ProductTheory.gen (Fin a) K) g = g :=
  ProductTheory.ev_gen g

theorem kd_gen (g v : Matrix (Fin a) (Fin a) K) : kd (ProductTheory.gen (Fin a) K) g v = v := by
  ext i j; exact ProductTheory.dd_X _ _ (i, j)

/-- The derivative at `1` as a linear map. -/
def kdL (F : KM K a b) : Matrix (Fin a) (Fin a) K →ₗ[K] Matrix (Fin b) (Fin b) K where
  toFun := kd F 1
  map_add' v w := by ext i j; exact ProductTheory.mdir_add 1 v w _
  map_smul' r v := by ext i j; exact ProductTheory.mdir_smul 1 v r _

theorem kdL_apply (F : KM K a b) (v : Matrix (Fin a) (Fin a) K) : kdL F v = kd F 1 v := rfl

theorem mdir_plus (g v : Matrix (Fin a) (Fin a) K) (P Q : MvPolynomial (Fin a × Fin a) K) :
    mdir g v (P + Q) = mdir g v P + mdir g v Q := ProductTheory.dd_add _ _ P Q

/-- The polynomial map of an affine map. -/
def kAff (L : Matrix (Fin a) (Fin a) K →ₗ[K] Matrix (Fin b) (Fin b) K)
    (B : Matrix (Fin b) (Fin b) K) : KM K a b :=
  Matrix.of fun i j => ProductTheory.linP (entryLinearMap K K i j ∘ₗ L) + C (B i j)

theorem kv_kAff (L : Matrix (Fin a) (Fin a) K →ₗ[K] Matrix (Fin b) (Fin b) K)
    (B : Matrix (Fin b) (Fin b) K) (g : Matrix (Fin a) (Fin a) K) : kv (kAff L B) g = L g + B := by
  ext i j; simp [kv, kAff]

theorem kd_kAff (L : Matrix (Fin a) (Fin a) K →ₗ[K] Matrix (Fin b) (Fin b) K)
    (B : Matrix (Fin b) (Fin b) K) (g v : Matrix (Fin a) (Fin a) K) : kd (kAff L B) g v = L v := by
  ext i j
  refine (mdir_plus g v _ _).trans ?_
  rw [ProductTheory.mdir_linP, ProductTheory.mdir_C, add_zero]; rfl

/-- The derivative of `adP` at `1`. -/
theorem mdir_adP (w y : Matrix (Fin a) (Fin a) K) (l : Matrix (Fin a) (Fin a) K →ₗ[K] K) :
    mdir 1 y (adP w l) = l (y * w - w * y) := by
  set G : KM K a a := ProductTheory.gen (Fin a) K
  set t := mdir (1 : Matrix (Fin a) (Fin a) K) y G.det
  have hdet : ev (1 : Matrix (Fin a) (Fin a) K) G.det = 1 := by
    rw [ev_det]; change (kv G 1).det = 1; rw [kv_gen, det_one]
  have hadj : kv G.adjugate 1 = 1 := by
    change G.adjugate.map (ev 1) = 1
    rw [map_adj]; change (kv G 1).adjugate = 1; rw [kv_gen, adjugate_one]
  have hinv : y + kd G.adjugate 1 y = t • 1 := by
    have h1 : kd (G * G.adjugate) 1 y = t • 1 := by
      rw [mul_adjugate]; ext i j
      change mdir 1 y (G.det * (1 : KM K a a) i j) = t * (1 : Matrix (Fin a) (Fin a) K) i j
      by_cases h : i = j
      · subst h; simp [t]
      · simp [one_apply_ne h, mdir, dir, dd]
    rwa [kd_mul, kd_gen, kv_gen, hadj, mul_one, one_mul] at h1
  have hM : kd (adM w) 1 y = y * w + w * kd G.adjugate 1 y := by
    change kd (G * cst w * G.adjugate) 1 y = _
    rw [kd_mul, kd_mul, kv_mul, kd_gen, kv_gen, kd_cst, kv_cst, hadj]; simp
  have e : mdir 1 y (adP w l) = mdir 1 y (kp (adM w) (ProductTheory.linP l)) - mdir 1 y (G.det * C (l w)) :=
    ProductTheory.mdir_sub _ _ _ _
  have e2 : mdir 1 y (G.det * C (l w)) = l w * t := by
    simp [mdir, dir, ProductTheory.dd_mul, t]
  rw [e, e2, mdir_kp, ProductTheory.mdir_linP, hM, eq_sub_of_add_eq' hinv, mul_sub, mul_smul_comm,
    mul_one]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]; ring

end Gen

/-! ### The Lie algebra of an image over `ℚ̄` -/

section Bar
variable {a b : ℕ} {H : Subgroup (GB a)} {F : PMap a b} (h1 : F.ev 1 = 1)
  (hmul : ∀ x ∈ H, ∀ y ∈ H, F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y)

include hmul in
theorem kd_left {x : GB a} (hx : x ∈ H) {u : MB a} (hu : u ∈ lieG H) :
    kd F x ((x : MB a) * u) = F.ev x * kd F 1 u := by
  let L : KM Qbar a a := cst (x : MB a) * ProductTheory.gen (Fin a) Qbar
  have hL : ∀ y, kv L y = (x : MB a) * y := fun y => by rw [kv_mul, kv_cst, kv_gen]
  have hLd : kd L 1 u = (x : MB a) * u := by
    rw [kd_mul, kv_cst, kd_cst, kd_gen, zero_mul, zero_add]
  have := kd_congr (S := ms H) (F := kc F L) (G := (cst (F.ev x) : KM Qbar a b) * F) (by
    rintro _ ⟨y, hy, rfl⟩
    rw [kv_kc, hL, kv_mul, kv_cst]
    exact hmul x hx y hy) hu
  rw [kd_kc, hL, hLd, mul_one, kd_mul, kv_cst, kd_cst, zero_mul, zero_add] at this
  exact this

include h1 hmul in
/-- The Lie algebra of a group in the closure of the image lies in the image of the
differential. -/
theorem lieG_le_image (hi : ZariskiIrreducible (H : Set (GB a))) {Δ : Subgroup (GB b)}
    (hΔ : ∀ y ∈ Δ, ∃ x ∈ H, F.ev x = y) : lieG Δ ≤ (lieG H).map (kdL F) := by
  let ψ : H →* GB b := (PMap.hom h1 hmul).comp (Subgroup.inclusion (le_zclG H))
  have hψ : ∀ x (hx : x ∈ H), ((ψ ⟨x, hx⟩ : GB b) : MB b) = F.ev x := fun _ _ => rfl
  have hP : Param ((lieG H).map (kdL F)) (ψ.range : Set (GB b)) := by
    refine ⟨Fin a × Fin a, inferInstance, cs (ms H), F, mirr hi, ?_, ?_, ?_⟩
    · rintro s ⟨x, hx, e⟩
      obtain rfl : co (x : MB a) = s := congrArg co e
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, mem_ms x.2, rfl⟩
    rintro s ⟨x, hx, e⟩ v hv g hg
    obtain rfl : co (x : MB a) = s := congrArg co e
    obtain rfl : ψ ⟨x, hx⟩ = g := Units.ext hg
    have hu : ((x⁻¹ : GB a) : MB a) * ofCo v ∈ lieG H :=
      ProductTheory.lie_of_tan (mgrp H) (mem_ms (inv_mem hx)) (val_inv_mul x) (g := (x : MB a))
        (v := ofCo v) fun P hP => hv P (ProductTheory.mvan_iff.2 hP)
    refine ⟨_, hu, ?_⟩
    change _ = _ * kd F x (ofCo v)
    conv_rhs => rw [show ofCo v = (x : MB a) * (((x⁻¹ : GB a) : MB a) * ofCo v) by
      rw [← mul_assoc, val_mul_inv, one_mul]]
    rw [kd_left hmul hx hu, ← hψ x hx, ← mul_assoc, val_inv_mul, one_mul]; rfl
  by_contra hn
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne (le_sup_left : (lieG H).map (kdL F) ≤ _ ⊔ lieG Δ)
      fun e => hn (sup_eq_left.1 e.symm))
  have hsub : ms ψ.range ⊆ mcl (mset (ψ.range : Set (GB b))) := ProductTheory.sub_mcl _
  refine ProductTheory.not_mdim_of_lie (mgrp ψ.range) _ (sup_le ?_ ?_) hlt (hP.dim.cl.mono hsub le_rfl)
  · rintro _ ⟨u, hu, rfl⟩
    have := tan_kv (S := ms H) (T := ms ψ.range) F (by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩) hu
    rwa [show kv F 1 = 1 from h1] at this
  · refine lieG_mono fun y hy => ?_
    obtain ⟨x, hx, e⟩ := hΔ y hy
    exact ⟨⟨x, hx⟩, Units.ext e⟩

end Bar

/-! ### Rational polynomial homomorphisms -/

variable {d e : ℕ}

/-- A homomorphism given by polynomials. -/
structure PHom (Γ : Subgroup (GL (Fin d) ℚ)) (e : ℕ) where
  ρ : Γ →* GL (Fin e) ℚ
  F : KM ℚ d e
  ev_F : ∀ g : Γ, kv F ((g : GL (Fin d) ℚ) : QMat d) = ((ρ g : GL (Fin e) ℚ) : QMat e)
  conn : ConnPerfect Γ

/-- Elements of a group with connected closure lie in `1 + W` for an algebra `W` containing
the Lie algebra. -/
theorem sub_one_mem {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    {W : Submodule ℚ (QMat d)} (hW : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W) (hle : lieQ Γ ≤ W)
    {g : GL (Fin d) ℚ} (hg : g ∈ Γ) : (g : QMat d) - 1 ∈ W := by
  rw [← mb_mem_extB_iff, map_sub, map_one]
  refine sub_one_mem_of_lieG (zclosed_zclG (bar Γ)) (zirr_of_connPerfect hc)
    (fun x hx y hy => mul_mem_extB hW hx hy) ?_ (g := toBar g) (le_zclG _ ⟨g, hg, rfl⟩)
  rw [lieG_zclG_bar]
  exact extB_le fun x hx => mb_mem_extB (hle hx)

namespace PHom
variable {Γ : Subgroup (GL (Fin d) ℚ)} (P : PHom Γ e)

/-- The matrix of the image. -/
abbrev M (g : Γ) : QMat e := ((P.ρ g : GL (Fin e) ℚ) : QMat e)

/-- The differential. -/
def D : QMat d →ₗ[ℚ] QMat e := kdL P.F

/-- The same map over `ℚ̄`. -/
def FB : PMap d e := P.F.map upP

theorem kv_one : kv P.F 1 = 1 := by simpa using P.ev_F 1

theorem ev_FB (g : Γ) : P.FB.ev (toBar (g : GL (Fin d) ℚ) : MB d) = (toBar (P.ρ g) : MB e) := by
  ext i j
  change ev (mb d ((g : GL (Fin d) ℚ) : QMat d)) (upP (P.F i j)) = algebraMap ℚ Qbar (P.M g i j)
  rw [ev_upP, M, ← P.ev_F]; rfl

theorem FB_one : P.FB.ev 1 = 1 := by simpa using P.ev_FB 1

theorem FB_mul : ∀ x ∈ bar Γ, ∀ y ∈ bar Γ, P.FB.ev ((x * y : GB d) : MB d) = P.FB.ev x * P.FB.ev y := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
  have := P.ev_FB (⟨g, hg⟩ * ⟨g', hg'⟩)
  rw [map_mul, map_mul] at this
  rw [← map_mul, P.ev_FB ⟨g, hg⟩, P.ev_FB ⟨g', hg'⟩]; exact this

theorem FB_range (y : GB e) : y ∈ bar P.ρ.range ↔ ∃ x ∈ bar Γ, P.FB.ev x = y := by
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, g.2, rfl⟩, P.ev_FB g⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, e⟩
    exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, Units.ext ((P.ev_FB ⟨g, hg⟩).symm.trans e)⟩

theorem conn_range : ConnPerfect P.ρ.range :=
  connPerfect_image P.FB P.FB_one P.FB_mul P.FB_range P.conn.1 P.conn.2

theorem D_mem {x : QMat d} (hx : x ∈ lieQ Γ) : P.D x ∈ lieQ P.ρ.range := by
  have := tan_kv (S := mq Γ) (T := mq P.ρ.range) P.F (by
    rintro _ ⟨g, hg, rfl⟩; rw [P.ev_F ⟨g, hg⟩]; exact mem_mq ⟨_, rfl⟩) hx
  rwa [P.kv_one] at this

theorem kdL_FB (x : QMat d) : kdL P.FB (mb d x) = mb e (P.D x) := by
  ext i j
  change mdir 1 (mb d x) (upP (P.F i j)) = algebraMap ℚ Qbar (mdir 1 x (P.F i j))
  rw [← mdir_upP, map_one]

/-- The Lie algebra of the image. -/
theorem lieQ_range : lieQ P.ρ.range = (lieQ Γ).map P.D := by
  refine le_antisymm (fun y hy => ?_) (by rintro _ ⟨x, hx, rfl⟩; exact P.D_mem hx)
  have := lieG_le_image P.FB_one (fun x hx y hy => PMap.mul_of_zcl P.FB_mul hx hy)
    (zirr_of_connPerfect P.conn) (Δ := bar P.ρ.range) fun y hy =>
      let ⟨x, hx, e⟩ := (P.FB_range y).1 hy; ⟨x, le_zclG _ hx, e⟩
  rw [lieG_zclG_bar] at this
  refine mb_mem_extB_iff.1 ((Submodule.map_le_iff_le_comap.2 (extB_le fun x hx => ?_))
    (this (mb_mem_lieG hy)))
  rw [Submodule.mem_comap, kdL_FB]; exact mb_mem_extB ⟨x, hx, rfl⟩

/-- The differential lies in every subspace containing the displacements. -/
theorem D_mem_of {W : Submodule ℚ (QMat e)} (hW : ∀ g, P.M g - 1 ∈ W) {x : QMat d}
    (hx : x ∈ lieQ Γ) : P.D x ∈ W :=
  ProductTheory.tan_le W 1 (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact hW g) (P.D_mem hx)

/-- The differential is determined by the values on `Γ`. -/
theorem D_eq {G : KM ℚ d e} (hG : ∀ g : Γ, kv G ((g : GL (Fin d) ℚ) : QMat d) = P.M g)
    {x : QMat d} (hx : x ∈ lieQ Γ) : P.D x = kd G 1 x :=
  kd_congr (S := mq Γ) (by rintro _ ⟨g, hg, rfl⟩; rw [P.ev_F ⟨g, hg⟩, hG ⟨g, hg⟩]) hx

/-- Restriction to a subgroup with the same closure. -/
def res {Δ : Subgroup (GL (Fin d) ℚ)} (hle : Δ ≤ Γ) (hc : ConnPerfect Δ) : PHom Δ e :=
  ⟨P.ρ.comp (Subgroup.inclusion hle), P.F, fun g => P.ev_F (Subgroup.inclusion hle g), hc⟩

/-! ### Logarithms -/

theorem dL_F {p : ℕ} [Fact p.Prime] (i j : Fin e) (u : PMat p d) :
    dP u (P.F i j) = mmQ P.D u i j :=
  mat_ind (dL (P.F i j)) (entryLinearMap ℚ_[p] ℚ_[p] i j ∘ₗ mmQ P.D) (fun x => by
    rw [dL_apply, dP_tp, LinearMap.comp_apply, mmQ_tp]; rfl) _

theorem bnd_D : Bnd fun c p _ => ∀ (a : ℤ) (g : Γ), 0 ≤ a →
    Dp a (tp p ((g : GL (Fin d) ℚ) : QMat d) - 1) →
    Dp (a + a - c) (tp p (P.M g) - 1 - mmQ P.D (tp p ((g : GL (Fin d) ℚ) : QMat d) - 1)) := by
  refine (Bnd.all fun i => Bnd.all fun j => bnd_taylor (P.F i j)).imp fun c p _ h a g ha hU => ?_
  intro i j
  have h2 := ((h i j).2 a _ ha hU).2
  have h0 : ev (1 : QMat d) (P.F i j) = (1 : QMat e) i j := congrFun (congrFun P.kv_one i) j
  have h3 : ev ((g : GL (Fin d) ℚ) : QMat d) (P.F i j) = P.M g i j :=
    congrFun (congrFun (P.ev_F g) i) j
  rw [add_sub_cancel, evP_tp, evP_one, h3, h0, P.dL_F] at h2
  rw [← map_one (tp p (D := e))]
  exact h2

/-- A quadratically small error between two representations vanishes on logarithms. -/
theorem log_of_quad {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (f : G →* PMat p d)
    (f' : G →* PMat p e) (F : PMat p d →ₗ[ℚ_[p]] PMat p e) {c c' : ℕ}
    (h1 : ∀ (a : ℤ) (g : G), 0 ≤ a → Dp a (f g - 1) → Dp (a + a - c) (f' g - 1 - F (f g - 1)))
    (h2 : ∀ i x, Dp i x → Dp (i - c') (F x)) {g : G} (hU : Dp 2 (f g - 1))
    (hV : Dp 2 (f' g - 1)) : plog (f' g) = F (plog (f g)) := by
  refine sub_eq_zero.1 (eq_zero_of_sc (c + c') fun k => ?_)
  obtain ⟨u1, u2⟩ := Cmp.pow_sc f hU k
  obtain ⟨-, v2⟩ := Cmp.pow_sc f' hV k
  have e1 := h1 (k + 2) _ (by omega) u1
  have f1 := (v2.mono (j := k + k - c') (by omega)).sub (h2 _ _ u2)
  rw [map_sub, sc_map] at f1
  have := (e1.mono (j := k + k - (c + c')) (by omega)).sub (f1.mono (by omega))
  rw [sc_sub]
  convert this using 1
  abel

/-- The logarithm of the image is the image of the logarithm. -/
theorem log {p : ℕ} [Fact p.Prime] {g : Γ} (hU : Dp 2 (oRep p Γ g - 1))
    (hV : Dp 2 (pRep P.ρ p g - 1)) : plog (pRep P.ρ p g) = mmQ P.D (plog (oRep p Γ g)) := by
  obtain ⟨c, h1⟩ := P.bnd_D.get p
  obtain ⟨c', h2⟩ := (bnd_mmQ P.D).get p
  exact log_of_quad (oRep p Γ) (pRep P.ρ p) (mmQ P.D) h1 h2 hU hV

end PHom

/-! ### Constructions -/

/-- The homomorphism of a multiplicative map on `Γ`. -/
def homOf {Γ : Subgroup (GL (Fin d) ℚ)} (f : QMat d → QMat e) (h1 : f 1 = 1)
    (hm : ∀ g ∈ Γ, ∀ h ∈ Γ, f ((g * h : GL (Fin d) ℚ) : QMat d) = f g * f h) :
    Γ →* GL (Fin e) ℚ :=
  MonoidHom.toHomUnits
    { toFun := fun g => f ((g : GL (Fin d) ℚ) : QMat d)
      map_one' := h1
      map_mul' := fun g h => hm _ g.2 _ h.2 }

/-- The homomorphism of a polynomial map multiplicative on `Γ`. -/
def PHom.ofF {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) (F : KM ℚ d e) (h1 : kv F 1 = 1)
    (hm : ∀ g ∈ Γ, ∀ h ∈ Γ, kv F ((g * h : GL (Fin d) ℚ) : QMat d) = kv F g * kv F h) :
    PHom Γ e := ⟨homOf (kv F) h1 hm, F, fun _ => rfl, hc⟩

/-- Index of the entries of an operator. -/
abbrev OI (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d)

/-- A linear form on operators, as a polynomial in the conjugating matrix. -/
def opP (l : Module.End ℚ (QMat d) →ₗ[ℚ] ℚ) : QPoly d :=
  ∑ t : OI d, C (l (opU t.1 t.2)) *
    adP (single t.1.1 t.1.2 1) (entryLinearMap ℚ ℚ t.2.1 t.2.2)

theorem op_exp (l : Module.End ℚ (QMat d) →ₗ[ℚ] ℚ) (T : Module.End ℚ (QMat d)) :
    l T = ∑ t : OI d, l (opU t.1 t.2) * T (single t.1.1 t.1.2 1) t.2.1 t.2.2 := by
  conv_lhs => rw [end_eq_sum T]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun t _ => mul_comm _ _

theorem ev_opP (l : Module.End ℚ (QMat d) →ₗ[ℚ] ℚ) {g : GL (Fin d) ℚ}
    (hg : (g : QMat d).det = 1) : ev (g : QMat d) (opP l) = l (cj g - 1) := by
  rw [op_exp, opP, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul, ProductTheory.ev_C, ev_adP _ _ (Units.mul_inv g), hg, one_mul]; rfl

theorem mdir_opP (l : Module.End ℚ (QMat d) →ₗ[ℚ] ℚ) (y : QMat d) :
    mdir 1 y (opP l) = l (bB d y) := by
  rw [op_exp, opP, mdir_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mdir_C_mul, mdir_adP]; rfl

/-- The polynomial map `g ↦ L g + Λ (Ad g - 1) + B`. -/
def opM (L : QMat d →ₗ[ℚ] QMat e) (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (B : QMat e) :
    KM ℚ d e :=
  Matrix.of fun i j => kAff L B i j + opP (entryLinearMap ℚ ℚ i j ∘ₗ Λ)

theorem kv_opM (L : QMat d →ₗ[ℚ] QMat e) (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (B : QMat e)
    {g : GL (Fin d) ℚ} (hg : (g : QMat d).det = 1) :
    kv (opM L Λ B) g = L g + B + Λ (cj g - 1) := by
  rw [← kv_kAff]; ext i j
  refine (map_add (ev (g : QMat d)) (kAff L B i j) (opP (entryLinearMap ℚ ℚ i j ∘ₗ Λ))).trans ?_
  rw [ev_opP _ hg]; rfl

theorem kd_opM (L : QMat d →ₗ[ℚ] QMat e) (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (B : QMat e)
    (y : QMat d) : kd (opM L Λ B) 1 y = L y + Λ (bB d y) := by
  rw [← kd_kAff L B 1]; ext i j
  refine (mdir_plus 1 y _ _).trans ?_
  rw [mdir_opP]; rfl

theorem cj_one : cj (1 : GL (Fin d) ℚ) = 1 := LinearMap.ext AdQ_one

/-- The homomorphism `g ↦ L g + Λ (Ad g - 1) + B`. -/
def PHom.ofOp {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) (L : QMat d →ₗ[ℚ] QMat e)
    (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (B : QMat e) (ρ : Γ →* GL (Fin e) ℚ)
    (h : ∀ g : Γ, L ((g : GL (Fin d) ℚ) : QMat d) + B + Λ (cj g - 1) = ((ρ g : GL (Fin e) ℚ) : QMat e)) :
    PHom Γ e := ⟨ρ, opM L Λ B, fun g => (kv_opM L Λ B (det_eq_one hc g.2)).trans (h g), hc⟩

theorem PHom.D_ofOp {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) (L : QMat d →ₗ[ℚ] QMat e)
    (Λ : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (B : QMat e) (ρ : Γ →* GL (Fin e) ℚ) h (y : QMat d) :
    (PHom.ofOp hc L Λ B ρ h).D y = L y + Λ (bB d y) := kd_opM L Λ B y

end

end ModelSetup.AB
