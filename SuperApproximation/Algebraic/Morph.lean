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

public import SuperApproximation.Algebraic.Component

/-!
# Polynomial homomorphisms between matrix groups

Connectedness and perfectness of the Zariski closure pass to the image under a homomorphism
given by polynomials in the matrix entries.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation MvPolynomial
open scoped commutatorElement

noncomputable section

variable {a b : ℕ}

/-- A polynomial map from `a × a` to `b × b` matrices. -/
abbrev PMap (a b : ℕ) := Matrix (Fin b) (Fin b) (Poly a)

/-- Evaluation of a polynomial map. -/
def PMap.ev (F : PMap a b) (A : MB a) : MB b := F.map (evM A)

/-- Pullback of a polynomial. -/
def PMap.pull (F : PMap a b) (f : Poly b) : Poly a := eval₂Hom C (fun ij => F ij.1 ij.2) f

theorem PMap.evM_pull (F : PMap a b) (A : MB a) (f : Poly b) :
    evM A (F.pull f) = evM (F.ev A) f := by
  have : (evM A).comp (eval₂Hom C fun ij => F ij.1 ij.2) = evM (F.ev A) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [evM]
    · intro ij; simp [evM, PMap.ev]
  exact congrArg (fun φ : Poly b →+* Qbar => φ f) this

/-- Composition of polynomial maps. -/
def PMap.comp {c : ℕ} (F : PMap b c) (G : PMap a b) : PMap a c := F.map G.pull

theorem PMap.ev_comp {c : ℕ} (F : PMap b c) (G : PMap a b) (A : MB a) :
    (F.comp G).ev A = F.ev (G.ev A) := by
  ext i j; exact G.evM_pull A (F i j)

theorem PMap.ev_mul (F G : PMap a b) (A : MB a) : PMap.ev (F * G) A = F.ev A * G.ev A :=
  Matrix.map_mul

theorem ev_genM (A : MB a) : PMap.ev (genM a) A = A := map_genM A

theorem ev_constM (A : MB a) (B : MB b) : PMap.ev (B.map C : PMap a b) A = B := by
  ext i j; simp [PMap.ev, evM]

/-- A polynomial identity between two polynomial maps passes to the closure. -/
theorem PMap.eq_of_zcl {X : Set (GB a)} (F G : PMap a b) (h : ∀ x ∈ X, F.ev x = G.ev x)
    {x : GB a} (hx : x ∈ zariskiClosure X) : F.ev x = G.ev x := by
  ext i j
  have := hx (F i j - G i j) fun y hy => by
    rw [evalAt_sub, sub_eq_zero]; exact congrFun (congrFun (h y hy) i) j
  rwa [evalAt_sub, sub_eq_zero] at this

/-- The image of a polynomial map on invertible matrices, junk elsewhere. -/
def PMap.app (F : PMap a b) (x : GB a) : GB b :=
  open Classical in if h : IsUnit (F.ev x) then h.unit else 1

theorem PMap.coe_app {F : PMap a b} {x : GB a} (h : IsUnit (F.ev x)) :
    (F.app x : MB b) = F.ev x := by
  rw [PMap.app, dite_eq_left h]; rfl

theorem PMap.evalAt_app {F : PMap a b} {x : GB a} (h : IsUnit (F.ev x)) (f : Poly b) :
    evalAt (F.app x) f = evalAt x (F.pull f) := by
  rw [evalAt_eq, evalAt_eq, PMap.coe_app h, PMap.evM_pull]

theorem PMap.app_mem_zcl {F : PMap a b} {X : Set (GB a)} (hX : ∀ x ∈ X, IsUnit (F.ev x))
    {x : GB a} (hx : IsUnit (F.ev x)) (h : x ∈ zariskiClosure X) :
    F.app x ∈ zariskiClosure (F.app '' X) := fun f hf => by
  rw [PMap.evalAt_app hx]
  exact h _ fun y hy => (PMap.evalAt_app (hX y hy) f) ▸ hf _ ⟨y, hy, rfl⟩

theorem PMap.zirr_image {F : PMap a b} {X : Set (GB a)} (hX : ∀ x ∈ X, IsUnit (F.ev x))
    (hi : ZariskiIrreducible X) : ZariskiIrreducible (F.app '' X) := by
  refine ⟨hi.1.image _, fun f g H => ?_⟩
  have key : ∀ x ∈ X, ∀ f, evalAt (F.app x) f = evalAt x (F.pull f) := fun x hx =>
    PMap.evalAt_app (hX x hx)
  have := hi.2 (F.pull f) (F.pull g) fun x hx => by
    have := H _ ⟨x, hx, rfl⟩
    rwa [evalAt_mul, key x hx, key x hx, ← evalAt_mul] at this
  simp only [Set.forall_mem_image]
  exact this.imp (fun h x hx => (key x hx f).trans (h x hx))
    fun h x hx => (key x hx g).trans (h x hx)

/-- Multiplicativity of a polynomial map passes to the closure. -/
theorem PMap.mul_of_zcl {Γ : Subgroup (GB a)} {F : PMap a b}
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y)
    {x y : GB a} (hx : x ∈ zclG Γ) (hy : y ∈ zclG Γ) :
    F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y := by
  have left : ∀ x : GB a, (∀ y ∈ Γ, F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y) →
      ∀ y ∈ zclG Γ, F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y := by
    intro x h y hy
    have e1 : ∀ y : GB a, (F.comp ((x : MB a).map C * genM a)).ev y =
        F.ev ((x * y : GB a) : MB a) := fun y => by
      rw [PMap.ev_comp, PMap.ev_mul, ev_genM, ev_constM]; rfl
    have e2 : ∀ y : GB a, PMap.ev ((F.ev x).map C * F) y = F.ev x * F.ev y := fun y => by
      rw [PMap.ev_mul, ev_constM]
    rw [← e1, ← e2]
    exact PMap.eq_of_zcl _ _ (fun y hy => by rw [e1, e2, h y hy]) hy
  refine left x (fun y hy => ?_) y hy
  have e1 : ∀ x : GB a, (F.comp (genM a * (y : MB a).map C)).ev x =
      F.ev ((x * y : GB a) : MB a) := fun x => by
    rw [PMap.ev_comp, PMap.ev_mul, ev_genM, ev_constM]; rfl
  have e2 : ∀ x : GB a, PMap.ev (F * (F.ev y).map C) x = F.ev x * F.ev y := fun x => by
    rw [PMap.ev_mul, ev_constM]
  rw [← e1, ← e2]
  exact PMap.eq_of_zcl _ _ (fun x hx => by rw [e1, e2, hmul x hx y hy]) hx

/-- The homomorphism induced on the closure by a multiplicative polynomial map. -/
def PMap.hom {Γ : Subgroup (GB a)} {F : PMap a b} (h1 : F.ev 1 = 1)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y) :
    zclG Γ →* GB b :=
  MonoidHom.toHomUnits
    { toFun := fun x => F.ev ((x : GB a) : MB a)
      map_one' := h1
      map_mul' := fun x y => PMap.mul_of_zcl hmul x.2 y.2 }

/-- The derived subgroup, as in `IsPerfect`. -/
def derived {d : ℕ} (H : Set (GB d)) : Subgroup (GB d) :=
  Subgroup.closure {c | ∃ g ∈ H, ∃ h ∈ H, c = ⁅g, h⁆}

theorem isPerfect_iff {d : ℕ} (H : Subgroup (GB d)) (hH : ZClosed (H : Set (GB d))) :
    IsPerfect (H : Set (GB d)) ↔ (H : Set (GB d)) ⊆ zariskiClosure (derived (H : Set (GB d))) := by
  refine ⟨fun h => h.ge, fun h => subset_antisymm (hH.zcl_subset ?_) h⟩
  refine (Subgroup.closure_le H).2 ?_
  rintro _ ⟨g, hg, h', hh, rfl⟩
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg)) (H.inv_mem hh)

theorem zirr_of_idComp {d : ℕ} (G : Subgroup (GB d)) (hG : ZClosed (G : Set (GB d)))
    (h : identityComponent (G : Set (GB d)) = G) : ZariskiIrreducible (G : Set (GB d)) :=
  h ▸ zirr_comp0 hG

theorem idComp_of_zirr {d : ℕ} (G : Subgroup (GB d)) (h : ZariskiIrreducible (G : Set (GB d))) :
    identityComponent (G : Set (GB d)) = G :=
  subset_antisymm (idComp_subset _) (subset_idComp subset_rfl G.one_mem h)

/-- Connectedness and perfectness pass to images under polynomial homomorphisms. -/
theorem connPerfect_image {Γ : Subgroup (GB a)} {Δ : Subgroup (GB b)} (F : PMap a b)
    (h1 : F.ev 1 = 1)
    (hmul : ∀ x ∈ Γ, ∀ y ∈ Γ, F.ev ((x * y : GB a) : MB a) = F.ev x * F.ev y)
    (hΔ : ∀ y : GB b, y ∈ Δ ↔ ∃ x ∈ Γ, F.ev x = y)
    (hc : identityComponent (zclG Γ : Set (GB a)) = zclG Γ)
    (hp : IsPerfect (zclG Γ : Set (GB a))) :
    identityComponent (zclG Δ : Set (GB b)) = zclG Δ ∧ IsPerfect (zclG Δ : Set (GB b)) := by
  let φ := PMap.hom h1 hmul
  have hu : ∀ x ∈ zclG Γ, IsUnit (F.ev x) := fun x hx => (φ ⟨x, hx⟩).isUnit
  have happ : ∀ x : zclG Γ, F.app x = φ x := fun x => Units.ext (PMap.coe_app (hu x x.2))
  have hu' : ∀ x ∈ (Γ : Set (GB a)), IsUnit (F.ev x) := fun x hx => hu x (le_zclG Γ hx)
  have himg : F.app '' (Γ : Set (GB a)) = Δ := by
    ext y
    rw [SetLike.mem_coe, hΔ]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (PMap.coe_app (hu' x hx)).symm⟩
    · rintro ⟨x, hx, e⟩; exact ⟨x, hx, Units.ext ((PMap.coe_app (hu' x hx)).trans e)⟩
  have hsub : F.app '' (zclG Γ : Set (GB a)) ⊆ zclG Δ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [coe_zclG, ← himg]; exact PMap.app_mem_zcl hu' (hu x hx) hx
  have hcl : zariskiClosure (F.app '' (zclG Γ : Set (GB a))) = zclG Δ :=
    subset_antisymm ((zclosed_zclG Δ).zcl_subset hsub)
      (zcl_mono (himg ▸ Set.image_mono (le_zclG Γ)))
  constructor
  · apply idComp_of_zirr
    rw [← hcl, zirr_zcl_iff]
    exact PMap.zirr_image hu (zirr_of_idComp _ (zclosed_zclG Γ) hc)
  · rw [isPerfect_iff _ (zclosed_zclG Δ)]
    rw [isPerfect_iff _ (zclosed_zclG Γ)] at hp
    refine (zclosed_zcl _).zcl_subset ?_
    rw [← himg]
    rintro _ ⟨x, hx, rfl⟩
    have hD : derived (zclG Γ : Set (GB a)) ≤ zclG Γ := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨g, hg, h, hh, rfl⟩
      rw [commutatorElement_def]
      exact (zclG Γ).mul_mem ((zclG Γ).mul_mem ((zclG Γ).mul_mem hg hh) ((zclG Γ).inv_mem hg))
        ((zclG Γ).inv_mem hh)
    refine zcl_mono ?_ (PMap.app_mem_zcl (fun y hy => hu y (hD hy)) (hu' x hx) (hp (le_zclG Γ hx)))
    rintro _ ⟨y, hy, rfl⟩
    have hle : derived (zclG Γ : Set (GB a)) ≤
        ((derived (zclG Δ : Set (GB b))).comap φ).map (zclG Γ).subtype := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨g, hg, h, hh, rfl⟩
      refine ⟨⁅(⟨g, hg⟩ : zclG Γ), ⟨h, hh⟩⁆, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, map_commutatorElement]
      exact Subgroup.subset_closure ⟨_, hsub ⟨g, hg, happ ⟨g, hg⟩⟩, _,
        hsub ⟨h, hh, happ ⟨h, hh⟩⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hle hy
    rwa [Subgroup.coe_subtype, happ]

/-- A rational matrix over `ℚ̄`. -/
abbrev toMB (A : QMat a) : MB a := A.map (algebraMap ℚ Qbar)

theorem coe_toBar (g : GL (Fin a) ℚ) : (toBar g : MB a) = toMB (g : QMat a) := rfl

/-- The polynomial map extending an affine map `A ↦ L A + B` of rational matrices. -/
def affMap (L : QMat a →ₗ[ℚ] QMat b) (B : QMat b) : PMap a b :=
  Matrix.of fun i j => C (algebraMap ℚ Qbar (B i j)) + ∑ k, ∑ l,
    C (algebraMap ℚ Qbar (L (Matrix.single k l 1) i j)) * X (k, l)

theorem mat_eq_sum (A : QMat a) : A = ∑ k, ∑ l, A k l • Matrix.single k l (1 : ℚ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp

theorem ev_affMap (L : QMat a →ₗ[ℚ] QMat b) (B : QMat b) (A : QMat a) :
    (affMap L B).ev (toMB A) = toMB (L A + B) := by
  ext i j
  have : L A i j = ∑ k, ∑ l, A k l * L (Matrix.single k l 1) i j := by
    conv_lhs => rw [mat_eq_sum A]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [PMap.ev, affMap, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, this, evM,
    map_add, map_sum, map_mul, eval_C, eval_X]
  rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- Connectedness and perfectness pass along an affine map of representations. -/
theorem ConnPerfect.of_aff {Γ : Type*} [Group Γ] {ρ : Γ →* GL (Fin a) ℚ}
    {σ : Γ →* GL (Fin b) ℚ} (h : ConnPerfect ρ.range) (L : QMat a →ₗ[ℚ] QMat b) (B : QMat b)
    (hL : ∀ g, (σ g : QMat b) = L (ρ g) + B) : ConnPerfect σ.range := by
  have key : ∀ g, (affMap L B).ev (toBar (ρ g) : MB a) = toBar (σ g) := fun g => by
    rw [coe_toBar, coe_toBar, ev_affMap, hL]
  refine connPerfect_image (Γ := bar ρ.range) (Δ := bar σ.range) (affMap L B) ?_ ?_ ?_ h.1 h.2
  · simpa using key 1
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ _ ⟨_, ⟨g', rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, key, key, key, map_mul, map_mul]; rfl
  · intro y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, key g⟩
    · rintro ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, e⟩
      exact ⟨_, ⟨g, rfl⟩, Units.ext ((key g).symm.trans e)⟩

end

end Shared
