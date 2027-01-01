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

public import TernaryKernel.Orbits.Loc
public import TernaryKernel.Orbits.Rep
public import TernaryKernel.Quaternion.Approx.Core

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # Strong approximation for `SL₁(D)` -/

variable {v : Place}

/-- Transport between equal parameters. -/
def castD {R : Type} [CommRing R] {a b a' b' : R} (ha : a = a') (hb : b = b') :
    QuaternionAlgebra R a 0 b →+* QuaternionAlgebra R a' 0 b' where
  toFun x := ⟨x.re, x.imI, x.imJ, x.imK⟩
  map_one' := rfl
  map_mul' x y := by subst ha hb; rfl
  map_zero' := rfl
  map_add' x y := rfl

theorem nrd_castD {R : Type} [CommRing R] {a b a' b' : R} (ha : a = a') (hb : b = b')
    (x : QuaternionAlgebra R a 0 b) : Full.nrd (castD ha hb x) = Full.nrd x := by
  subst ha hb; rfl

theorem star_castD {R : Type} [CommRing R] {a b a' b' : R} (ha : a = a') (hb : b = b')
    (x : QuaternionAlgebra R a 0 b) : castD ha hb (star x) = star (castD ha hb x) := by
  subst ha hb; rfl

theorem itg_neg {x : ℚ} (h : Full.Approx.Itg x) : Full.Approx.Itg (-x) := fun v => by
  simpa [Full.Approx.nv] using h v

/-- `D(ℚ)`. -/
abbrev DZ (Z : Setup) : Type := DQ ℚ Z.δ Z.b₁ Z.b₂

/-- `D_v`. -/
abbrev DZv (Z : Setup) (v : Place) : Type := DQ (Kv v) Z.δ Z.b₁ Z.b₂

/-- The context for strong approximation. -/
abbrev ctx (Z : Setup) : Full.Approx.Ctx ℚ where
  a := -(Z.δ : ℚ)
  b := -((Z.b₁ : ℚ) * Z.b₂)
  ia := itg_neg (Full.Approx.itg_nat _)
  ib := itg_neg ((Full.Approx.itg_nat _).mul (Full.Approx.itg_nat _))
  div x hx h := hx (nd_eq_zero Z.pos.1 Z.pos.2.1 Z.pos.2.2 ((nd_eq_nrd x).trans h))

theorem ctx_a (Z : Setup) (v : Place) : Full.Algebra.emb v (ctx Z).a = -(Z.δ : Kv v) := by
  simp [ctx]
theorem ctx_b (Z : Setup) (v : Place) :
    Full.Algebra.emb v (ctx Z).b = -((Z.b₁ : Kv v) * Z.b₂) := by simp [ctx]

/-- From the library's local algebra. -/
def fromX (Z : Setup) (v : Place) : (ctx Z).Dv v →+* DZv Z v := castD (ctx_a Z v) (ctx_b Z v)

/-- Into the library's local algebra. -/
def toX (Z : Setup) (v : Place) (x : DZv Z v) (h : nd x = 1) : (ctx Z).Gv v :=
  ⟨castD (ctx_a Z v).symm (ctx_b Z v).symm x, by rw [nrd_castD, ← nd_eq_nrd, h]⟩

theorem fromX_toX (Z : Setup) (v : Place) (x : DZv Z v) (h : nd x = 1) :
    fromX Z v (toX Z v x h).val = x := rfl

theorem fromX_loc (Z : Setup) (v : Place) (x : (ctx Z).G) :
    fromX Z v ((ctx Z).toLoc v x).val = dl v (x.val : DZ Z) := by
  change (⟨_, _, _, _⟩ : DZv Z v) = ⟨_, _, _, _⟩
  simp only [QuaternionAlgebra.mk.injEq]
  exact ⟨(eq_ratCast _ _).trans (eq_ratCast _ _).symm, (eq_ratCast _ _).trans (eq_ratCast _ _).symm,
    (eq_ratCast _ _).trans (eq_ratCast _ _).symm, (eq_ratCast _ _).trans (eq_ratCast _ _).symm⟩

theorem fromX_star (Z : Setup) (x : (ctx Z).Dv v) : fromX Z v (star x) = star (fromX Z v x) :=
  star_castD _ _ _

theorem bd_iff_di (Z : Setup) (x : (ctx Z).Dv v) :
    Full.Algebra.Bd 1 x ↔ DI (fromX Z v x) := by
  rw [Full.Algebra.bd_iff, nle_iff_i0, nle_iff_i0, nle_iff_i0, nle_iff_i0]
  exact and_assoc.symm

theorem strongX (Z : Setup) : ((ctx Z).sys {Z.p}).Strong := by
  obtain ⟨r, hr⟩ := Z.splits
  have hs : Full.Algebra.Splits (Full.Algebra.emb Z.p (ctx Z).a) (Full.Algebra.emb Z.p (ctx Z).b) :=
    Full.Algebra.splits_of_sq_left ((map_ne_zero _).2 (ctx Z).a_ne) (c := r)
      (by rw [ctx_a, sq, hr])
  exact Full.Approx.Ctx.strong (Full.Approx.Ctx.gamInf_of_fin (Finset.mem_singleton_self _) hs)

open Classical in
/-- The family of targets. -/
def tgtX (Z : Setup) (T : Finset Place) (g : ∀ v : Place, DZv Z v) (hg : ∀ v ∈ T, nd (g v) = 1)
    (v : Place) : (ctx Z).Gv v :=
  if h : v ∈ T then toX Z v (g v) (hg v h) else 1

/-- Strong approximation for `SL₁(D)` at depth `0`. -/
theorem approxD (Z : Setup) (T : Finset Place) (g : ∀ v : Place, DZv Z v)
    (hg : ∀ v ∈ T, nd (g v) = 1) :
    ∃ u : DZ Z, nd u = 1 ∧ (∀ v ∈ T, v ≠ Z.p → DI (star (g v) * dl v u)) ∧
      ∀ v ∉ T, v ≠ Z.p → DI (dl v u) := by
  classical
  obtain ⟨u, hu, hu'⟩ := strongX Z (Full.Approx.outOf {Z.p} T) (fun v => tgtX Z T g hg v.1) 0
  refine ⟨u.val, (nd_eq_nrd _).trans u.norm_eq, fun v hv hp => ?_, fun v hv hp => ?_⟩
  · have hp' : v ∉ ({Z.p} : Finset Place) := by simpa using hp
    have h : (tgtX Z T g hg v)⁻¹ * (ctx Z).toLoc v u ∈ (ctx Z).K v 0 :=
      hu ⟨v, hp'⟩ (Full.Approx.mem_outOf.2 hv)
    rw [Full.Approx.Ctx.mem_K_zero, bd_iff_di, Full.SL1.val_mul, Full.SL1.val_inv, map_mul,
      fromX_star, fromX_loc, tgtX, dite_eq_left hv, fromX_toX] at h
    exact h
  · have hp' : v ∉ ({Z.p} : Finset Place) := by simpa using hp
    have h : (ctx Z).toLoc v u ∈ (ctx Z).K v 0 := hu' ⟨v, hp'⟩ (mt Full.Approx.mem_outOf.1 hv)
    rw [Full.Approx.Ctx.mem_K_zero, bd_iff_di, fromX_loc] at h
    exact h

theorem glue_aux {F : Type} [Field F] {δ b₁ b₂ : ℕ} {z t : DQ F δ b₁ b₂} (u : DQ F δ b₁ b₂)
    (h0 : nd z ≠ 0) (h : nd (dinv z * t) = 1) : z * u = t * (star (dinv z * t) * u) := by
  symm
  calc t * (star (dinv z * t) * u) = z * (dinv z * t) * (star (dinv z * t) * u) := by
        rw [← mul_assoc z, mul_dinv h0, one_mul]
    _ = z * ((dinv z * t) * star (dinv z * t)) * u := by simp only [mul_assoc]
    _ = z * u := by rw [mul_starD, h, mkD_one, mul_one]

/-- A global element of norm `M` that lies in prescribed local classes `t O_v^×`. -/
theorem exists_glue (Z : Setup) {M : ℚ} (hM : M ≠ 0) {z₀ : DZ Z} (hz₀ : nd z₀ = M)
    (T : Finset Place) (t : ∀ v : Place, DZv Z v) (ht : ∀ v ∈ T, nd (t v) = M) :
    ∃ z : DZ Z, nd z = M ∧
      (∀ v ∈ T, v ≠ Z.p → ∃ k, DI k ∧ nd k = 1 ∧ dl v z = t v * k) ∧
      ∀ v ∉ T, v ≠ Z.p → ∃ k, DI k ∧ nd k = 1 ∧ dl v z = dl v z₀ * k := by
  have h0 : ∀ v : Place, nd (dl v z₀) = M := fun v => by rw [nd_mapD, hz₀, am_eq]
  have hM' : ∀ v : Place, (M : Kv v) ≠ 0 := fun v => by exact_mod_cast hM
  have hg : ∀ v ∈ T, nd (dinv (dl v z₀) * t v) = 1 := fun v hv => by
    rw [nd_mul, nd_dinv, h0, ht v hv, inv_mul_cancel₀ (hM' v)]
  obtain ⟨u, hu, h1, h2⟩ := approxD Z T (fun v => dinv (dl v z₀) * t v) hg
  refine ⟨z₀ * u, by rw [nd_mul, hz₀, hu, mul_one], fun v hv hp => ⟨_, h1 v hv hp, ?_, ?_⟩,
    fun v hv hp => ⟨_, h2 v hv hp, by rw [nd_mapD, hu, map_one], map_mul _ _ _⟩⟩
  · rw [nd_mul, nd_star, hg v hv, nd_mapD, hu]
    simp
  · rw [map_mul]
    exact glue_aux _ (by rw [h0]; exact hM' v) (hg v hv)

end

end OrbitLib
