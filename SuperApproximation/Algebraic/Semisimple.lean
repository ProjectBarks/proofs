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

public import SuperApproximation.Algebraic.LieG

/-!
# Semisimple groups are perfect
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared

namespace ModelSetup

noncomputable section

variable {d : ℕ}

/-- `W` is an ideal of the Lie algebra of `H`. -/
def IsIdl (H : Subgroup (GB d)) (W : Submodule Qbar (MB d)) : Prop :=
  W ≤ lieG H ∧ ∀ y ∈ lieG H, ∀ w ∈ W, y * w - w * y ∈ W

variable {H : Subgroup (GB d)} {W : Submodule Qbar (MB d)}

theorem br_cent_aux {y z w : MB d} (h1 : z * w = w * z)
    (h2 : z * (y * w - w * y) = (y * w - w * y) * z) :
    (y * z - z * y) * w = w * (y * z - z * y) := by
  have : (y * z - z * y) * w - w * (y * z - z * y) =
      y * (z * w - w * z) - (z * w - w * z) * y - (z * (y * w - w * y) - (y * w - w * y) * z) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [← sub_eq_zero, this, h1, h2]; simp

theorem isIdl_cent (hH : ZClosed (H : Set (GB d))) (hW : IsIdl H W) :
    IsIdl H (lieG (cent H W)) := by
  refine ⟨lieG_mono transp_le, fun y hy z hz => ?_⟩
  obtain ⟨hz, hc⟩ := (mem_lieG_cent hH).1 hz
  exact (mem_lieG_cent hH).2 ⟨br_mem hy hz, fun w hw =>
    br_cent_aux (hc w hw) (hc _ (hW.2 y hy w hw))⟩

/-- The identity component of the centralizer of an ideal is normal. -/
theorem isConnectedNormal_cent (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) (hW : IsIdl H W) :
    IsConnectedNormal (H : Set (GB d)) (comp0 (cent H W) (zclosed_transp hH)) := by
  have hc : ZClosed (cent H W : Set (GB d)) := zclosed_transp hH
  refine ⟨(comp0_le hc).trans transp_le, (zclosed_comp0 hc).eq, zirr_comp0 hc,
    fun g hg n hn => ?_⟩
  refine subset_idComp (Y := (fun x => g * x * g⁻¹) '' (comp0 (cent H W) hc : Set (GB d)))
    ?_ ⟨1, one_mem _, by simp⟩ ((zmap_conj g).zirr (zirr_comp0 hc)) ⟨n, hn, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hxH, hxc⟩ := mem_cent.1 (comp0_le hc hx)
  refine mem_cent.2 ⟨mul_mem (mul_mem hg hxH) (inv_mem hg), fun w hw => ?_⟩
  rw [Ad_mul, Ad_mul, hxc _ (Ad_mem_of_ideal hH hi hW.2 (inv_mem hg) hw), Ad_Ad_inv]

/-- The Lie algebra of a semisimple group has no nonzero abelian ideal. -/
theorem eq_bot_of_abelian (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) (hs : IsSemisimple (H : Set (GB d)))
    (hW : IsIdl H W) (hab : ∀ x ∈ W, ∀ y ∈ W, x * y = y * x) : W = ⊥ := by
  have hC := isIdl_cent hH hW
  have hc : ZClosed (cent H (lieG (cent H W)) : Set (GB d)) := zclosed_transp hH
  have hWC : W ≤ lieG (cent H W) := fun x hx => (mem_lieG_cent hH).2 ⟨hW.1 hx, hab x hx⟩
  have hN := hs _ (isConnectedNormal_cent hH hi hC) (Group.isSolvable_of_comm fun a b =>
    Subtype.ext (comm_of_Ad_eq (zclosed_comp0 hc) (zirr_comp0 hc) (fun y hy => by
      rw [lieG_comp0] at hy
      obtain ⟨hyH, hyc⟩ := (mem_lieG_cent hH).1 hy
      exact (mem_cent.1 (comp0_le hc a.2)).2 y
        ((mem_lieG_cent hH).2 ⟨hyH, fun w hw => hyc w (hWC hw)⟩)) b.2))
  rw [eq_bot_iff, ← lieG_bot, ← hN, lieG_comp0]
  exact fun x hx => (mem_lieG_cent hH).2 ⟨hW.1 hx, fun z hz =>
    (((mem_lieG_cent hH).1 hz).2 x hx).symm⟩

/-! ### Mathlib's Lie algebras -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of `H` as a Lie subalgebra of `M_d(ℚ̄)`. -/
def lieA (H : Subgroup (GB d)) : LieSubalgebra Qbar (MB d) :=
  { lieG H with lie_mem' := fun hx hy => br_mem hx hy }

theorem coe_br {H : Subgroup (GB d)} (x y : lieA H) :
    ((⁅x, y⁆ : lieA H) : MB d) = (x : MB d) * y - y * x := rfl

theorem hasTrivialRadical (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) (hs : IsSemisimple (H : Set (GB d))) :
    LieAlgebra.HasTrivialRadical Qbar (lieA H) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  let A : Submodule Qbar (MB d) := (I : Submodule Qbar (lieA H)).map (lieG H).subtype
  have hA : ∀ x : lieA H, (x : MB d) ∈ A ↔ x ∈ I := fun x =>
    ⟨by rintro ⟨y, hy, e⟩; rwa [← Subtype.ext e], fun h => ⟨x, h, rfl⟩⟩
  have hle : A ≤ lieG H := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hbot : A = ⊥ := eq_bot_of_abelian hH hi hs ⟨hle, by
      rintro y hy _ ⟨x, hx, rfl⟩
      exact (hA ⁅(⟨y, hy⟩ : lieA H), x⁆).2 (I.lie_mem hx)⟩ (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have := congrArg (fun z : I => ((z : lieA H) : MB d))
        (trivial_lie_zero I I ⟨x, hx⟩ ⟨y, hy⟩)
      exact sub_eq_zero.1 this)
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  exact Subtype.ext ((Submodule.eq_bot_iff _).1 hbot _ ((hA x).2 hx))

theorem eq_top_of_isKilling {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L] (S : Submodule K L)
    (hS : ∀ y z : L, ⁅y, z⁆ ∈ S) : S = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  have hvanish (y z : L) : φ ⁅y, z⁆ = 0 := by
    have := Submodule.mem_map_of_mem (f := φ) (hS y z)
    rw [hmap] at this
    simpa using this
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  obtain ⟨x, hx⟩ : ∃ x : L, ∀ y, killingForm K L x y = φ y :=
    ⟨(killingForm K L).toDual hnd |>.symm φ, fun y ↦
      LinearMap.BilinForm.apply_toDual_symm_apply φ y⟩
  have hcentral (y : L) : ⁅x, y⁆ = 0 := by
    refine hnd.1 _ fun z ↦ ?_
    rw [LieModule.traceForm_apply_lie_apply K L L x y z, hx, hvanish]
  have hx0 : x = 0 := by
    refine hnd.1 _ fun y ↦ ?_
    have had : LieModule.toEnd K L L x = 0 := by
      ext y
      simpa using hcentral y
    rw [LieModule.traceForm_apply_apply, had]
    simp
  exact hφ (by ext y; rw [← hx, hx0]; simp)

theorem isPerfect_of_semisimple (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) (hs : IsSemisimple (H : Set (GB d))) :
    IsPerfect (H : Set (GB d)) := by
  have := hasTrivialRadical hH hi hs
  have htop := eq_top_of_isKilling (K := Qbar) (L := lieA H)
    ((lieG (der H)).comap (lieG H).subtype) fun y z => br_mem_der y.2 z.2
  rw [isPerfect_iff_der hH]
  refine le_of_lieG_le (zclosed_der H) hi (der_le_self hH) fun x hx => ?_
  have : (⟨x, hx⟩ : lieA H) ∈ (⊤ : Submodule Qbar (lieA H)) := trivial
  rw [← htop] at this
  exact this

theorem semisimplePerfect : SemisimplePerfectC := fun d Ω h =>
  h.elim (isPerfect_of_semisimple (zclosed_comp (gen Ω)) (zirr_comp (gen Ω)))
    (isPerfect_of_almostSimple (zclosed_comp (gen Ω)) (zirr_comp (gen Ω)))

end

end ModelSetup
