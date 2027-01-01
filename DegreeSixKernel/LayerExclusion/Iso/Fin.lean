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
public import DegreeSixKernel.LayerExclusion.Iso.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The algebra `(r, β)` splits where `D` splits -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Iso

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob KernelCore.Ord CubicSupply.Ar CubicSupply.Sup Polynomial Module

open scoped AdicCompletionExtension

section Abs
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- `c₀ + c₁ S + (c₂ + c₃ S) J` applied to `x`. -/
def qv (S J : End K V) (c₀ c₁ c₂ c₃ : K) (x : V) : V :=
  c₀ • x + c₁ • S x + c₂ • J x + c₃ • S (J x)

theorem exists_dep [FiniteDimensional K V] {W : Submodule K V} (hW : finrank K W < 4)
    (v : Fin 4 → V) (hv : ∀ i, v i ∈ W) :
    ∃ g : Fin 4 → K, g 0 • v 0 + g 1 • v 1 + g 2 • v 2 + g 3 • v 3 = 0 ∧
      ¬ (g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0) := by
  have hni : ¬ LinearIndependent K (fun i => (⟨v i, hv i⟩ : W)) := fun h => by
    have := h.fintype_card_le_finrank
    simp at this; omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hni
  have hg' := congrArg Subtype.val hg
  simp only [Fin.sum_univ_four, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at hg'
  refine ⟨g, hg', ?_⟩
  rintro ⟨h0, h1, h2, h3⟩
  fin_cases i <;> simp_all

/-- The cofactor of `X - ρ` in `X³ + a X² + b X + c`. -/
def cofP (a b ρ : K) : K[X] := X ^ 2 + C (a + ρ) * X + C (b + a * ρ + ρ ^ 2)

theorem cubicP_split {a b c ρ : K} (h : cub a b c ρ = 0) :
    cubicP a b c = cofP a b ρ * (X - C ρ) := by
  have hc : c = -(ρ ^ 3 + a * ρ ^ 2 + b * ρ) := by unfold cub at h; linear_combination h
  subst hc
  simp only [cubicP, cofP, map_add, map_mul, map_pow, map_neg]; ring

theorem cofP_eval (a b ρ : K) : (cofP a b ρ).eval ρ = 3 * ρ ^ 2 + 2 * a * ρ + b := by
  simp only [cofP, eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

theorem exists_eig [FiniteDimensional K V] {T : End K V} {a b c ρ : K} (h : cub a b c ρ = 0)
    (hd : 3 * ρ ^ 2 + 2 * a * ρ + b ≠ 0) (hT : T.charpoly = cubicP a b c ^ 2) :
    finrank K (T.eigenspace ρ) ≤ 2 ∧ ∃ x, x ∈ T.eigenspace ρ ∧ x ≠ 0 := by
  rw [cubicP_split h] at hT
  have hq : ¬ (cofP a b ρ ^ 2).IsRoot ρ := by
    rw [IsRoot.def, eval_pow, cofP_eval]; exact pow_ne_zero _ hd
  have hq0 : cofP a b ρ ^ 2 ≠ 0 := fun e => hq (by rw [e]; exact eval_zero)
  refine ⟨?_, ?_⟩
  · have := LinearMap.finrank_eigenspace_le T ρ
    rwa [hT, mul_pow, rootMultiplicity_mul_X_sub_C_pow hq0, rootMultiplicity_eq_zero hq,
      zero_add] at this
  · have : T.HasEigenvalue ρ := by
      rw [End.hasEigenvalue_iff_isRoot_charpoly, hT]; simp
    exact this.exists_hasEigenvector

theorem eig_comm {T S : End K V} {ρ : K} (h : Commute T S) {x : V} (hx : x ∈ T.eigenspace ρ) :
    S x ∈ T.eigenspace ρ := by
  rw [End.mem_eigenspace_iff] at hx ⊢
  rw [← End.mul_apply, h.eq, End.mul_apply, hx, map_smul]

/-- A quaternion action on a nonzero space of dimension below four forces isotropy. -/
theorem isN_of_act [FiniteDimensional K V] {W : Submodule K V} (hW : finrank K W < 4)
    {S J : End K V} {a b : K} (ha : a ≠ 0) (hS : ∀ v, S (S v) = a • v)
    (hJ : ∀ v ∈ W, J (J v) = b • v) (hJS : ∀ v, J (S v) = -S (J v))
    (SW : ∀ v ∈ W, S v ∈ W) (JW : ∀ v ∈ W, J v ∈ W) {x : V} (hx : x ∈ W) (hx0 : x ≠ 0) :
    IsN a b := by
  obtain ⟨g, hg, hne⟩ := exists_dep hW ![x, S x, J x, S (J x)] fun i => by
    fin_cases i
    exacts [hx, SW _ hx, JW _ hx, SW _ (JW _ hx)]
  refine isN_of_zero ha ?_ hne
  change qv S J (g 0) (g 1) (g 2) (g 3) x = 0 at hg
  have key : qv S J (g 0) (-g 1) (-g 2) (-g 3) (qv S J (g 0) (g 1) (g 2) (g 3) x) =
      (g 0 ^ 2 - a * g 1 ^ 2 - b * (g 2 ^ 2 - a * g 3 ^ 2)) • x := by
    simp only [qv, map_add, map_smul, map_neg, hS, hJ x hx, hJS]
    module
  rw [hg] at key
  simp only [qv, map_zero, smul_zero, add_zero] at key
  exact (smul_eq_zero.1 key.symm).resolve_right hx0

end Abs

variable {Z : Setup} {I : Invol Z} {L : Type} [Field L] [NumberField L] {f : Cub} {w : 𝓞 L}
  {ψ : L →ₐ[ℚ] Z.D} {j : Z.D} {β : Lˣ}

theorem chr_w (F : Cf f L w) (ψ : L →ₐ[ℚ] Z.D) :
    chr (ψ w) = pol (-f.a) f.b (-f.c) ^ 2 :=
  chr_eq_of_nrd ((pol_monic _ _ _).pow 2) fun t => by
    have e : algebraMap ℚ Z.D t - ψ w = ψ ((t : L) - ((1 : ℚ) : L) * w) := by
      rw [map_sub, ← eq_ratCast (algebraMap ℚ L), AlgHom.commutes]; simp
    rw [e, CubicSupply.Ob.nrd_emb' F.deg, F.norm_lin, eval_pow]

    simp [pol, cubicP]

section Rep
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]

/-- The action of `D` on `K⁶` through `Φ`. -/
def act (Φ : Z.D →ₐ[ℚ] Mat Z.n K) : Z.D →ₐ[ℚ] End K (Fin Z.n → K) :=
  ((Matrix.toLinAlgEquiv' : Mat Z.n K ≃ₐ[K] End K (Fin Z.n → K)).toAlgHom.restrictScalars ℚ).comp Φ

theorem act_charpoly (Φ : Z.D →ₐ[ℚ] Mat Z.n K) (x : Z.D) :
    (act Φ x).charpoly = castQ K (chr x) := (Matrix.charpoly_toLin' _).trans (charpoly_rep Φ x)

theorem act_rat (Φ : Z.D →ₐ[ℚ] Mat Z.n K) (ψ : L →ₐ[ℚ] Z.D) (q : ℚ) (x : Fin Z.n → K) :
    act Φ (ψ (q : L)) x = (q : K) • x := by
  rw [← eq_ratCast (algebraMap ℚ L), AlgHom.commutes, AlgHom.commutes,
    IsScalarTower.algebraMap_apply ℚ K (End K _), eq_ratCast]; rfl

theorem act_eig (F : Cf f L w) (Φ : Z.D →ₐ[ℚ] Mat Z.n K) (ψ : L →ₐ[ℚ] Z.D) (σ : L →+* K)
    {x : Fin Z.n → K} (hx : x ∈ (act Φ (ψ w)).eigenspace (σ w)) (y : L) :
    act Φ (ψ y) x = σ y • x := by
  rw [End.mem_eigenspace_iff] at hx
  obtain ⟨i, k, l, rfl⟩ := F.el_ex y
  rw [map_elQ]
  simp only [el, map_add, map_mul, map_pow, LinearMap.add_apply, End.mul_apply, act_rat,
    pow_two, hx, map_smul, add_smul, mul_smul]
  module

theorem isN_of_rep (Q : QDat I f w ψ j β) (Φ : Z.D →ₐ[ℚ] Mat Z.n K) (σ : L →+* K) :
    IsN (I.r : K) (σ β) := by
  have F := cf_dat Q
  have hT : (act Φ (ψ w)).charpoly = cubicP ((-f.a : ℤ) : K) f.b ((-f.c : ℤ) : K) ^ 2 := by
    rw [act_charpoly, chr_w F]; simp [castQ, pol, cubicP]
  obtain ⟨hdim, x, hx, hx0⟩ := exists_eig (map_cub_int σ F.rtL) (der_map_ne F σ) hT
  refine isN_of_act (S := act Φ I.s) (J := act Φ j) (by omega) (Int.cast_ne_zero.2 I.neg.ne)
    (fun v => ?_) (fun v hv => ?_) (fun v => ?_)
    (fun v => eig_comm ((Q.cs w).map (act Φ))) (fun v => eig_comm ((Q.cj w).map (act Φ))) hx hx0
  · rw [← End.mul_apply, ← map_mul, I.sq, ← map_intCast (algebraMap ℚ Z.D), AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℚ K (End K _), map_intCast]; rfl
  · rw [← End.mul_apply, ← map_mul, Q.sq, act_eig F Φ ψ σ hv]
  · rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, Q.anti, map_neg]; rfl

end Rep

theorem exists_rep {v : Pl L} (h : ¬ Z.Ram (v.under (𝓞 ℚ))) :
    Nonempty (Z.D →ₐ[ℚ] Mat Z.n (v.adicCompletion L)) := by
  obtain ⟨e⟩ := not_isEmpty_iff.1 h
  exact ⟨push (algebraMap ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion L)).toRatAlgHom
    (restrictHom e)⟩

theorem fin_hs (Q : QDat I f w ψ j β) (hr : I.r ≠ 0) (v : Pl L) (h : ¬ Z.Ram (v.under (𝓞 ℚ))) :
    hs v (rU L I.r hr) β = 1 := by
  obtain ⟨Φ⟩ := exists_rep h
  rw [hs_eq_one, LocN, show ((rU L I.r hr : Lˣ) : L) = I.r from rfl, map_intCast]
  exact isN_of_rep Q Φ _

end

end LayerExclusion.Iso
end
