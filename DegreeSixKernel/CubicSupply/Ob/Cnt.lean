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
public import DegreeSixKernel.CubicSupply.Ob.Real
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Counting double cosets over one cubic -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
open scoped nonZeroDivisors

variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
  {V : Finset Place} {k : ℕ}

/-- Local generators of an ideal prime to `modV V`. -/
theorem exists_gens (C : ClassGroup (𝓞 L)) :
    ∃ (a : (Ideal (𝓞 L))⁰) (l : ℕ → L), ClassGroup.mk0 a = C ∧
      (∀ p : ℕ, p.Prime → LGen a p (l p)) ∧ {v : Place | l v.prime ≠ 1}.Finite ∧
      ∀ v ∈ V, l v.prime = 1 := by
  classical
  obtain ⟨a, ha, r, hr, hra⟩ := exists_ideal_adm (modV_ne V) C
  let l : ℕ → L := fun p => if h : p.Prime ∧ p ∣ r then (exists_lgen a h.1).choose else 1
  refine ⟨a, l, ha, fun p hp => ?_, (finite_dvd hr.1).subset fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : p ∣ r
    · simp only [l, dif_pos (And.intro hp h)]; exact (exists_lgen a hp).choose_spec
    · simp only [l, dif_neg (show ¬ (p.Prime ∧ p ∣ r) from fun h' => h h'.2)]
      exact lgen_one hp h hra
  · by_contra h
    exact hv (dif_neg fun h' => h h'.2)
  · exact dif_neg fun h' => (prime_prime v).not_dvd_one
      (hr.2 ▸ Nat.dvd_gcd h'.2 (dvd_modV.2 hv))

theorem tgt_emb (M : QMod I w) {l : Place → L} (hl : ∀ v, l v ≠ 0)
    (hf : {v | l v ≠ 1}.Finite) : Tgt I fun v => M.ψ (l v) :=
  ⟨fun v => unc_emb' M (hl v), hf.subset fun v hv h => hv (by simp only [h, map_one])⟩

theorem li_of_conj {x : Z.D} (hx : x ≠ 0) (ψ : L →ₐ[ℚ] Z.D) {z : L}
    (h : GD v 0 (x⁻¹ * ψ z * x)) : LI v.prime z :=
  exists_den_conj (inv_ne_zero hx) ψ (by rwa [inv_inv])

theorem inv_conj {x : Z.D} {ψ : L →ₐ[ℚ] Z.D} {z : L} (h : Uv v (x⁻¹ * ψ z * x)) :
    GD v 0 (x⁻¹ * ψ z⁻¹ * x) := by
  simpa only [mul_inv_rev, inv_inv, mul_assoc, map_inv₀] using h.2.2

theorem trans_id (ψ : L →ₐ[ℚ] Z.D) (x : Z.D) {l l' l₀ : L} (φ : L) (h₀ : l₀ ≠ 0) :
    (ψ (l' / l₀) * x)⁻¹ * ψ φ * (ψ (l / l₀) * x) = x⁻¹ * ψ (φ * l / l') * x := by
  rw [show φ * l / l' = (l' / l₀)⁻¹ * φ * (l / l₀) by field_simp, map_mul, map_mul, map_inv₀,
    mul_inv_rev]
  simp only [mul_assoc]

/-- At least `h_L / |Cl|` distinct double cosets. -/
theorem exists_many (Q : QM I w) (E : Eich I V k) {level : ℕ} (D : DeepV Q V k level)
    (h3 : finrank ℚ L = 3) {x y : Place → Z.D} (B : Fam Q.M V x y) (hx : tot E x = 1)
    (hy : tot E y = 1) {ε : (𝓞 L)ˣ} (hε : NormOne ε) :
    ∃ T : Finset Z.Gamma, classNumber L ≤ Fintype.card E.Cl * T.card ∧
      (∀ g ∈ T, ∀ g' ∈ T, g' ∈ I.dcoset g → g = g') ∧
      ∀ g ∈ T, ∃ (ψ : L →ₐ[ℚ] Z.D) (t e : Z.Gamma), OverR I ψ w g ∧ I.Deep level g t ∧
        Z.elt e = ψ ((ε : 𝓞 L) : L) := by
  classical
  choose a l ha hl hf hV using fun C : ClassGroup (𝓞 L) => exists_gens (V := V) C
  have l0 : ∀ C (v : Place), l C v.prime ≠ 0 := fun C v => (hl C _ (prime_prime v)).1
  have tl : ∀ C, Tgt I fun v => Q.M.ψ (l C v.prime) := fun C => tgt_emb Q.M (l0 C) (hf C)
  obtain ⟨S, hS, ⟨C₀, hC₀⟩, hSeq⟩ :=
    exists_fiber fun C => tot E fun v => Q.M.ψ (l C v.prime)
  let m : ClassGroup (𝓞 L) → Place → L := fun C v => l C v.prime / l C₀ v.prime
  have m0 : ∀ C v, m C v ≠ 0 := fun C v => div_ne_zero (l0 C v) (l0 C₀ v)
  have tm : ∀ C, Tgt I fun v => Q.M.ψ (m C v) := fun C => tgt_emb Q.M (m0 C)
    (((hf C).union (hf C₀)).subset fun v hv => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hv (by simp [m, h]))
  have em : ∀ C, (fun v => Q.M.ψ (m C v)) =
      fun v => Q.M.ψ (l C v.prime) * (Q.M.ψ (l C₀ v.prime))⁻¹ := fun C => by
    funext v; simp only [m, div_eq_mul_inv, map_mul, map_inv₀]
  have rz : ∀ C : S, ∃ ξ g, Rz Q V k (fun v => Q.M.ψ (m C v) * x v) ξ g ∧
      ∃ (ψ : L →ₐ[ℚ] Z.D) (t e : Z.Gamma), OverR I ψ w g ∧ I.Deep level g t ∧
        Z.elt e = ψ ((ε : 𝓞 L) : L) := fun ⟨C, hC⟩ => by
    have t1 : tot E (fun v => Q.M.ψ (m C v)) = 1 := by
      rw [em, tot_mul E (tl C) (tgt_inv (tl C₀)), tot_inv E (tl C₀), hSeq C hC C₀ hC₀,
        mul_inv_cancel]
    exact exists_rz Q E D h3 (B.trans Q (m0 C) (tm C) fun v hv => by simp [m, hV _ v hv])
      (by rw [tot_mul E (tm C) B.tx, t1, hx, one_mul])
      (by rw [tot_mul E (tm C) B.ty, t1, hy, one_mul]) hε
  choose ξ g R hR using rz
  have inj : ∀ C C' : S, g C' ∈ I.dcoset (g C) → C = C' := fun C C' h => by
    obtain ⟨φ, hφ, hu⟩ := (R C).exists_phi (R C') h
    have key : ∀ v : Place, LI v.prime (φ * l C v.prime / l C' v.prime) ∧
        LI v.prime (φ⁻¹ * l C' v.prime / l C v.prime) := fun v => by
      have := hu v
      simp only [m] at this
      rw [trans_id _ _ _ (l0 C₀ v)] at this
      refine ⟨li_of_conj (B.tx.1 v).2 Q.M.ψ this.2.1, li_of_conj (B.tx.1 v).2 Q.M.ψ ?_⟩
      rw [show φ⁻¹ * l C' v.prime / l C v.prime = (φ * l C v.prime / l C' v.prime)⁻¹ by
        rw [inv_div]; ring]
      exact inv_conj this
    have := mk0_eq_of_lgen (hl C') (hl C) hφ fun p hp => by
      have := key (placeOf p hp); rwa [prime_placeOf] at this
    rw [ha, ha] at this
    exact Subtype.ext this.symm
  refine ⟨univ.image g, ?_, fun g₁ h₁ g₂ h₂ h => ?_, fun g₁ h₁ => ?_⟩
  · rw [card_image_of_injective _ fun C C' h => inj C C' (by rw [h]; exact self_mem _), card_univ,
      Fintype.card_coe]
    exact hS
  · obtain ⟨C, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨C', -, rfl⟩ := mem_image.1 h₂
    rw [inj C C' h]
  · obtain ⟨C, -, rfl⟩ := mem_image.1 h₁
    exact hR C

end

end CubicSupply.Ob
end
