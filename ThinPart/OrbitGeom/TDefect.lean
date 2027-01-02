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

public import ThinPart.OrbitGeom.TK0

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation LinearMap TensorProduct TauCeti CategoryTheory
open scoped MonoidAlgebra

variable {k G : Type} [Field k] [Group G] [Fintype G]
variable {V F : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup F] [Module k F] [Module.Finite k F]

theorem res_reg (H : Subgroup G) :
    resK0 k H.subtype (permK0 k G G) = H.index • permK0 k H H := by
  have h1 : resK0 k H.subtype (permK0 k G G) = permK0 k H G := by
    simp only [permK0_def, resK0_of_asModule]; rfl
  let f : (Σ _ : G ⧸ H, H) → G := fun x => x.2 * x.1.out⁻¹
  have hq (x : Σ _ : G ⧸ H, H) : (((f x)⁻¹ : G) : G ⧸ H) = x.1 := by
    conv_rhs => rw [← QuotientGroup.out_eq' x.1]
    rw [QuotientGroup.eq]; simp [f]
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, Subgroup.index_mul_card]⟩
    rintro ⟨q, a⟩ ⟨q', b⟩ e
    obtain rfl : q = q' := (hq ⟨q, a⟩).symm.trans ((congrArg (fun g : G => ((g⁻¹ : G) : G ⧸ H)) e).trans (hq _))
    obtain rfl : a = b := Subtype.ext (mul_right_cancel e)
    rfl
  rw [h1, ← permK0_congr k (G := H) (Equiv.ofBijective f hf) fun g x => mul_assoc (g : G) x.2 _,
    permK0_sigma, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl

/-- The dimension of the invariants of `F ⊗ V` under a subgroup of invertible order. -/
theorem finrank_inv_tprod (ρ : Representation k G F) (τ : Representation k G V) (t : ℕ)
    (ht : cls τ = t • permK0 k G G) (H : Subgroup G) [NeZero (Nat.card H : k)] :
    finrank k (inv (ρ.tprod τ) H) = t * H.index * finrank k F := by
  have h1 : finrankInvariantsK0 (resK0 k H.subtype (cls (ρ.tprod τ))) =
      finrank k (inv (ρ.tprod τ) H) := by
    rw [cls, resK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of, finrankInvariantsK0_of]; rfl
  rw [cls_tprod, ht, mul_smul_comm, mul_comm, map_nsmul, resK0_mul,
    res_reg, smul_mul_assoc, map_nsmul, map_nsmul, cls, resK0_fdRepK0RingEquiv_of,
    finrankInvariantsK0_permK0_self_mul] at h1
  have h2 : (finrank k ((Action.res (FGModuleCat k) H.subtype).obj (FDRep.of ρ)) : ℤ) =
    finrank k F := rfl
  rw [h2] at h1
  simp only [nsmul_eq_mul] at h1
  exact_mod_cast (h1.symm.trans (mul_assoc _ _ _).symm)

theorem abs_artinCoeff_le (C : Subgroup G) : |C.artinCoeff| ≤ Nat.card (Subgroup G) := by
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  rw [C.artinCoeff_def, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun D _ => ?_).trans (by simp)
  rw [finsum_eq_if]; split_ifs
  · exact ArithmeticFunction.abs_moebius_le_one
  · simp

variable {τ : Representation k G V} {φ : End k V}

/-- The rank of `proj` on the Grothendieck ring. -/
def gam (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ) : K0 k G →+ ℤ :=
  liftK (fun X => finrank k (range (proj X.ρ τ φ))) fun S h =>
    (h.rTensor (V := V)).rank_add _ _ _ (proj_idem hφ) (proj_idem hφ) (proj_idem hφ)
      (proj_nat (eqv_homL S.f)) (proj_nat (eqv_homL S.g))

theorem gam_cls (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ)
    (ρ : Representation k G F) : gam hφ (cls ρ) = finrank k (range (proj ρ τ φ)) :=
  liftK_cls _ _ ρ

/-- The defect of the rank of `proj` from `t` times the dimension is bounded. -/
theorem abs_defect_le (p : ℕ) [Fact p.Prime] [CharP k p]
    (hφ : (linHom τ τ).norm φ * (linHom τ τ).norm φ = (linHom τ τ).norm φ) (t : ℕ)
    (ht : cls τ = t • permK0 k G G) (ρ : Representation k G F) :
    |(t * finrank k F : ℤ) - finrank k (range (proj ρ τ φ))| ≤
      (Nat.card (Subgroup G) ^ 2 * (finrank k F * finrank k (ker ((linHom τ τ).norm φ))) : ℕ) := by
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  generalize hc' : finrank k F * finrank k (ker ((linHom τ τ).norm φ)) = c'
  let c : ℤ := c'
  let β : K0 k G →+ ℤ := (t : ℤ) • finrankK0 k k[G] - gam hφ
  have hβ (x) : β x = t * finrankK0 k k[G] x - gam hφ x := rfl
  have hD (D : Subgroup G) (hD : ¬ p ∣ Nat.card D) :
      |Nat.card D * β (indK0 k D (resK0 k D.subtype (cls ρ)))| ≤ Nat.card G * c := by
    have : NeZero (Nat.card D : k) := ⟨fun h => hD ((CharP.cast_eq_zero_iff k p _).1 h)⟩
    obtain ⟨b1, b2⟩ := finrank_map_bounds ((linHom τ τ).norm φ) (inv (ρ.tprod τ) D)
    rw [finrank_inv_tprod ρ τ t ht D, ← finrank_proj_fn hφ] at *
    rw [hβ, finrankK0_indK0, finrankK0_resK0, dim_cls, indK0_resK0, ← cls_fn, gam_cls,
      ← D.card_mul_index]
    generalize finrank k (range (proj (fn (G ⧸ D) ρ) τ φ)) = a at *
    rw [hc'] at b2
    simp only [c]
    have b1' : (a : ℤ) ≤ t * D.index * finrank k F := by exact_mod_cast b1
    have b2' : (t * D.index * finrank k F : ℤ) ≤ a + c' := by exact_mod_cast b2
    have hi : (1 : ℤ) ≤ D.index := by exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    push_cast
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]; constructor <;> nlinarith
  have hC (C : Subgroup G) : |(C.artinCoeff * Nat.card C) *
      β (indK0 k C (resK0 k C.subtype (cls ρ)))| ≤ Nat.card (Subgroup G) * (Nat.card G * c) := by
    by_cases hc : IsCyclic C
    · obtain ⟨D, -, -, hDp, -, e⟩ := C.exists_coprimePart_natCard_nsmul_indK0_resK0 (k := k) (p := p)
      have e' : (Nat.card C : ℤ) * β (indK0 k C (resK0 k C.subtype (cls ρ))) =
          Nat.card D * β (indK0 k D (resK0 k D.subtype (cls ρ))) := by
        have := congrArg β (e (cls ρ))
        rwa [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at this
      rw [mul_assoc, e', abs_mul]
      exact mul_le_mul (abs_artinCoeff_le C) (hD D hDp) (abs_nonneg _) (by positivity)
    · simp [C.artinCoeff_eq_zero_of_not_isCyclic hc, c]; positivity
  have h := congrArg β (natCard_nsmul_eq_sum_artinCoeff_indK0_resK0 k G (cls ρ))
  rw [map_nsmul, nsmul_eq_mul] at h
  simp only [finsum_eq_sum_of_fintype, map_sum, map_zsmul, smul_eq_mul] at h
  have h2 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_card_nsmul _ _ _ fun C _ => hC C)
  rw [← h, abs_mul, Nat.abs_cast, hβ, dim_cls, gam_cls, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul] at h2
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) (by exact_mod_cast Nat.card_pos : (0 : ℤ) < Nat.card G)
  simp only [c]; push_cast; ring

end

end OrbitGeom.Tor
