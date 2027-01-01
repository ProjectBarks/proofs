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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Loc.Fld
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The Nakayama–Matsushima theorem: `SK₁` of a local division algebra vanishes -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Loc

open TauCeti Polynomial Module ValuativeRel

noncomputable section
variable {F D : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [Algebra.IsCentral F D] [FiniteDimensional F D]

/-! ## Generation and classes modulo commutators -/

/-- If `w` generates `L`, every element of `L` is a polynomial in `w`. -/
theorem exists_aeval {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] {w : L}
    (hw : (minpoly F w).natDegree = finrank F L) (y : L) : ∃ p : F[X], aeval w p = y := by
  have hi := IsIntegral.of_finite F w
  have : Fact (Irreducible (minpoly F w)) := ⟨minpoly.irreducible hi⟩
  have := (AdjoinRoot.powerBasis (minpoly.ne_zero hi)).finite
  let e := liftD (minpoly F w) w (minpoly.aeval F w)
  obtain ⟨z, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by rw [finrank_adjoinRoot (minpoly.ne_zero hi), hw])).1 e.injective y
  induction z using AdjoinRoot.induction_on with
  | ih p => exact ⟨p, rfl⟩

/-- An element commuting with the image of a generator lies in the image. -/
theorem mem_range_of_gen {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
    (g : L →ₐ[F] D) (hL : finrank F L = TauCeti.Algebra.deg F D) {w : L}
    (hw : (minpoly F w).natDegree = finrank F L) {z : D} (hz : Commute (g w) z) :
    ∃ y, g y = z := by
  refine mem_range_of_commute g hL fun y ↦ ?_
  obtain ⟨p, rfl⟩ := exists_aeval hw y
  rw [← aeval_algHom_apply]
  have : aeval (g w) p ∈ Subalgebra.centralizer F {z} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2
      ((Subalgebra.mem_centralizer_iff F).2 (by rintro _ rfl; exact hz.eq.symm)))
      (aeval_mem_adjoin_singleton F (g w))
  exact ((Subalgebra.mem_centralizer_iff F).1 this z rfl).symm

/-- The class of a unit of a subfield modulo commutators. -/
def cls {L : Type} [Field L] [Algebra F L] (g : L →ₐ[F] D) : Lˣ →* Group.Abelianization Dˣ :=
  Group.Abelianization.of.comp (Units.map (g : L →* D))

theorem cls_eq {L : Type} [Field L] [Algebra F L] (f g : L →ₐ[F] D) (y : Lˣ) :
    cls f y = cls g y := by
  obtain ⟨u, hu⟩ := exists_conj_emb f g
  have : Units.map (g : L →* D) y = u * Units.map (f : L →* D) y * u⁻¹ := Units.ext (hu y)
  rw [cls, cls, MonoidHom.comp_apply, MonoidHom.comp_apply, this]
  simp

theorem cls_eq_one {d : ℕ} (hd : d ≠ 0) (g : Unr F d →ₐ[F] D) (y : (Unr F d)ˣ)
    (hy : Algebra.norm F (y : Unr F d) = 1) : cls g y = 1 := by
  obtain ⟨σ, z, hz⟩ := exists_div hd hy
  have : y = z / Units.map (σ : Unr F d →* Unr F d) z := Units.ext (by simpa using hz.symm)
  rw [this, _root_.map_div, div_eq_one]
  exact cls_eq g (g.comp σ.toAlgHom) z

/-! ## The valuation on `D` -/

/-- `ν` is the reduced norm: it restricts to the field norm on maximal subfields. -/
def IsNrd (ν : D →* F) : Prop :=
  ∀ (M : Type) [Field M] [Algebra F M] [FiniteDimensional F M] (f : M →ₐ[F] D),
    finrank F M = TauCeti.Algebra.deg F D → ∀ y, ν (f y) = Algebra.norm F y

variable {ν : D →* F}

/-- Congruence modulo the maximal ideal. -/
def Cg (ν : D →* F) (x y : D) : Prop := Small (ν (x - y))

theorem val_eq_one {x : D} (h1 : Intg (ν x)) (h2 : ¬ Small (ν x)) : valuation F (ν x) = 1 :=
  eq_of_le_of_not_lt h1 h2

namespace IsNrd

variable (hν : IsNrd ν)
include hν

theorem zero : ν 0 = 0 := by
  obtain ⟨M, _, _, f, -, _, hM, -⟩ := exists_maxSub (F := F) (0 : D)
  rw [← map_zero f, hν M f hM, Algebra.norm_zero]

theorem small_zero : Small (ν 0) := by rw [Small, hν.zero, map_zero]; exact zero_lt_one

theorem small_neg {x : D} (h : Small (ν x)) : Small (ν (-x)) := by
  obtain ⟨M, _, _, f, y, _, hM, rfl⟩ := exists_maxSub (F := F) x
  rw [← map_neg, hν M f hM]
  rw [hν M f hM] at h
  rw [← neg_one_mul, map_mul, Small, map_mul]
  have : valuation F (Algebra.norm F (-1 : M)) = 1 := by
    rw [← one_pow 2, ← sq_eq_sq₀ zero_le zero_le, ← map_pow, ← map_pow]; simp
  rwa [this, one_mul]

theorem intg_one_add {x : D} (h : Intg (ν x)) : Intg (ν (1 + x)) := by
  obtain ⟨M, _, _, f, y, _, hM, rfl⟩ := exists_maxSub (F := F) x
  rw [← map_one f, ← map_add, hν M f hM]
  rw [hν M f hM] at h
  exact (fldFacts F M).add _ _ (by simp [Intg]) h

theorem val_add_le {x y : D} (h : valuation F (ν y) ≤ valuation F (ν x)) :
    valuation F (ν (x + y)) ≤ valuation F (ν x) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rwa [zero_add]
  have hn : valuation F (ν x) ≠ 0 := by simpa using ((Ne.isUnit h0).map ν).ne_zero
  have hi : ν x⁻¹ = (ν x)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ h0, map_one])
  have : Intg (ν (x⁻¹ * y)) := by
    rw [Intg, map_mul, map_mul, hi, map_inv₀]
    exact (inv_mul_le_one₀ (zero_lt_iff.2 hn)).2 h
  have e : x + y = x * (1 + x⁻¹ * y) := by rw [mul_add, mul_one, mul_inv_cancel_left₀ h0]
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (hν.intg_one_add this)

theorem small_add {x y : D} (hx : Small (ν x)) (hy : Small (ν y)) : Small (ν (x + y)) :=
  (le_total (valuation F (ν y)) (valuation F (ν x))).elim (fun h ↦ (hν.val_add_le h).trans_lt hx)
    fun h ↦ add_comm y x ▸ (hν.val_add_le h).trans_lt hy

theorem trans {x y z : D} (h1 : Cg ν x y) (h2 : Cg ν y z) : Cg ν x z := by
  simpa [Cg] using hν.small_add h1 h2

theorem symm {x y : D} (h : Cg ν x y) : Cg ν y x := by
  simpa [Cg] using hν.small_neg h

theorem mul_left {x y z : D} (hz : Intg (ν z)) (h : Cg ν x y) : Cg ν (z * x) (z * y) := by
  rw [Cg, ← mul_sub, Small, map_mul, map_mul]
  exact (mul_le_of_le_one_left' hz).trans_lt h

theorem mul_right {x y z : D} (hz : Intg (ν z)) (h : Cg ν x y) : Cg ν (x * z) (y * z) := by
  rw [Cg, ← sub_mul, Small, map_mul, map_mul]
  exact (mul_le_of_le_one_right' hz).trans_lt h

theorem pow {x y : D} (hx : Intg (ν x)) (hy : Intg (ν y)) (h : Cg ν x y) (k : ℕ) :
    Cg ν (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa [Cg] using hν.small_zero
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hν.trans (hν.mul_left (z := x ^ k) (by rw [Intg, map_pow, map_pow]; exact pow_le_one' hx k) h)
      (hν.mul_right hy ih)

theorem val_eq {x y : D} (hx : valuation F (ν x) = 1) (h : Cg ν x y) :
    valuation F (ν y) = 1 := by
  have hle := hν.val_add_le (x := x) (y := y - x) (hx ▸ (hν.symm h).le)
  rw [add_sub_cancel, hx] at hle
  refine val_eq_one hle fun hy ↦ ?_
  have := hν.small_add h hy
  rw [sub_add_cancel, Small, hx] at this
  exact lt_irrefl _ this

/-- The Teichmüller representative of a unit, realized in a conjugate of `g`. -/
theorem exists_rep {d : ℕ} (hd : d = TauCeti.Algebra.deg F D) (g : Unr F d →ₐ[F] D) {x : D}
    (hx : valuation F (ν x) = 1) :
    ∃ (g' : Unr F d →ₐ[F] D) (w : Unr F d), w ^ mu F d = 1 ∧ Cg ν x (g' w) ∧ Commute (g' w) x := by
  obtain ⟨M, _, _, f, y, _, hM, rfl⟩ := exists_maxSub (F := F) x
  subst hd
  rw [hν M f hM] at hx
  obtain ⟨ξ, hξ, hc⟩ := (fldFacts F M).teich y hx
  rw [hM] at hξ
  obtain ⟨w, hw⟩ := exists_unr_root (TauCeti.Algebra.deg_pos F D).ne' hξ
  have hi := IsIntegral.of_finite F ξ
  obtain ⟨g', hg'⟩ := exists_emb_apply g (minpoly.irreducible hi) (w := w)
    (by rw [← hw, minpoly.aeval]) (x := f ξ) (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
  refine ⟨g', w, ?_, ?_, ?_⟩
  · have : minpoly F ξ ∣ X ^ mu F (TauCeti.Algebra.deg F D) - 1 :=
      minpoly.dvd F ξ (by simp [hξ])
    rw [← hw] at this
    simpa [sub_eq_zero] using minpoly.dvd_iff.1 this
  · rwa [hg', Cg, ← map_sub, hν M f hM]
  · rw [hg']; exact (Commute.all ξ y).map f

/-- **Nakayama–Matsushima.** Every element of reduced norm one is a product of commutators. -/
theorem mem_commutator {d : ℕ} (hd : d = TauCeti.Algebra.deg F D) (g : Unr F d →ₐ[F] D)
    (x : Dˣ) (hx : ν x = 1) : x ∈ commutator Dˣ := by
  have hd0 : d ≠ 0 := hd ▸ (TauCeti.Algebra.deg_pos F D).ne'
  have hW : finrank F (Unr F d) = d := finrank_unramifiedExtension hd0
  have hW' := hW.trans hd
  have hm := mu_ne (F := F) hd0
  have : NeZero (mu F d) := ⟨hm⟩
  have root : ∀ (g : Unr F d →ₐ[F] D) {w : Unr F d}, w ^ mu F d = 1 → valuation F (ν (g w)) = 1 :=
    fun g w hw ↦ (pow_eq_one_iff_of_nonneg zero_le hm).1 (by rw [← map_pow, ← map_pow, ← map_pow, hw]; simp)
  have hx1 : valuation F (ν x) = 1 := by rw [hx, map_one]
  obtain ⟨ζ, hζ⟩ := exists_prim (F := F) hd0
  obtain ⟨g₁, w, hw, hc, -⟩ := hν.exists_rep hd g hx1
  have hw0 : w ≠ 0 := ne_zero_pow hm (hw ▸ one_ne_zero)
  let c : (Unr F d)ˣ := Units.mk0 (ζ * w⁻¹) (mul_ne_zero (hζ.ne_zero hm) (inv_ne_zero hw0))
  let y : Dˣ := Units.map (g₁ : Unr F d →* D) c * x
  have hcw : (c : Unr F d) * w = ζ := inv_mul_cancel_right₀ hw0 _
  have hc1 : valuation F (ν (g₁ c)) = 1 := by
    have := root g₁ hζ.pow_eq_one
    rwa [← hcw, map_mul, map_mul, map_mul, root g₁ hw, mul_one] at this
  have hy : Cg ν y (g₁ ζ) := by
    rw [← hcw, map_mul]; exact hν.mul_left hc1.le hc
  have hy1 : valuation F (ν y) = 1 := hν.val_eq (root g₁ hζ.pow_eq_one) (hν.symm hy)
  obtain ⟨g₂, θ, hθ, hc2, hcomm⟩ := hν.exists_rep hd g hy1
  have hθp : IsPrimitiveRoot θ (mu F d) := by
    refine ⟨hθ, fun k hk ↦ hζ.dvd_of_pow_eq_one k ?_⟩
    have := hν.pow (root g₁ hζ.pow_eq_one).le (root g₂ hθ).le (hν.trans (hν.symm hy) hc2) k
    rw [← map_pow, ← map_pow, hk, Cg, map_one g₂, ← map_one g₁, ← map_sub, hν _ g₁ hW'] at this
    refine (fldFacts F (Unr F d)).uniq _ ?_ this
    rw [hW, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  obtain ⟨z, hz⟩ := mem_range_of_gen g₂ hW' ((natDegree_prim hd0 hθp).trans hW.symm) hcomm
  have hz0 : z ≠ 0 := by rintro rfl; exact y.ne_zero (by rw [← hz, map_zero])
  let z' : (Unr F d)ˣ := Units.mk0 z hz0
  have hyz : y = Units.map (g₂ : Unr F d →* D) z' := Units.ext hz.symm
  have hn : Algebra.norm F z = Algebra.norm F (c : Unr F d) := by
    rw [← hν _ g₂ hW', ← hν _ g₁ hW', hz]
    change ν (g₁ c * x) = _
    rw [map_mul, hx, mul_one]
  have h1 := cls_eq_one hd0 g (z' / c) (by
    rw [div_eq_mul_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, Algebra.norm_inv, Units.val_mk0, hn]

    exact mul_inv_cancel₀ ((c.isUnit.map (Algebra.norm F)).ne_zero))
  rw [map_div (cls g), div_eq_one, cls_eq g g₂, cls_eq g g₁] at h1
  rw [← Group.Abelianization.of_eq_one_iff]
  have h2 : cls g₂ z' = cls g₁ c * Group.Abelianization.of x := by
    rw [cls, MonoidHom.comp_apply, ← hyz, map_mul]; rfl
  rw [h2] at h1
  simpa using h1

end IsNrd

end

end KernelCore.Loc
end
