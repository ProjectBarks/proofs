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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Cong

/-! Ray class groups of a global function field and the upper density bound for the places in
the kernel of a finite quotient of a ray class group. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Divisors supported outside `S`. -/
def away (S : Finset (Pl F K)) : AddSubgroup (Dv F K) where
  carrier := {D | ∀ v ∈ S, D v = 0}
  zero_mem' _ _ := rfl
  add_mem' hD hE v hv := by simp [hD v hv, hE v hv]
  neg_mem' hD v hv := by simp [hD v hv]

variable {S : Finset (Pl F K)} {e : ℕ} {D E : Dv F K}

theorem mem_away : D ∈ away S ↔ ∀ v ∈ S, D v = 0 := Iff.rfl

theorem single_mem_away {v : Pl F K} (hv : v ∉ S) (n : ℤ) : Finsupp.single v n ∈ away S :=
  fun w hw => Finsupp.single_eq_of_ne (by rintro rfl; exact hv hw)

/-- The modulus `∑_{v ∈ S} e v`. -/
def modulus (S : Finset (Pl F K)) (e : ℕ) : Dv F K := ∑ v ∈ S, Finsupp.single v ((max e 1 : ℕ) : ℤ)

theorem modulus_apply [DecidableEq (Pl F K)] (v : Pl F K) :
    modulus S e v = if v ∈ S then ((max e 1 : ℕ) : ℤ) else 0 := by
  rw [modulus, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem modulus_of_mem {v : Pl F K} (hv : v ∈ S) : modulus S e v = (max e 1 : ℕ) := by
  classical rw [modulus_apply, if_pos hv]

theorem modulus_of_notMem {v : Pl F K} (hv : v ∉ S) : modulus S e v = 0 := by
  classical rw [modulus_apply, if_neg hv]

theorem deg_modulus : Divisor.degree (modulus S e) = ∑ v ∈ S, ((max e 1 : ℕ) : ℤ) * v.degree := by
  rw [modulus, map_sum]; simp [Divisor.degree_single]

variable [FF F K]

theorem pdiv_mem_away {x : Kˣ} : pdiv F x ∈ away S ↔ x ∈ unitsAt S :=
  forall₂_congr fun v _ => by rw [pdiv_apply]

theorem exists_away (S : Finset (Pl F K)) (D : Dv F K) : ∃ x : Kˣ, D - pdiv F x ∈ away S := by
  obtain ⟨x, hx⟩ := exists_ord_eq S D
  exact ⟨x, fun v hv => by simp [hx v hv]⟩

theorem mem_rr_iff {x : K} : x ∈ riemannRochSpace D ↔ ∀ v, Deep v (-D v) x := by
  simp only [Deep, neg_neg]; rfl

theorem mem_rr_sub_iff (hD : D ∈ away S) {y : K} :
    y ∈ riemannRochSpace (D - modulus S e) ↔
      (∀ v ∈ S, Deep v (max e 1 : ℕ) y) ∧ y ∈ riemannRochSpace D := by
  rw [mem_rr_iff, mem_rr_iff]
  constructor
  · intro h
    refine ⟨fun v hv => by simpa [hD v hv, modulus_of_mem hv] using h v, fun v => (h v).mono ?_⟩
    by_cases hv : v ∈ S
    · simp [modulus_of_mem hv]
    · simp [modulus_of_notMem hv]
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ S
    · simpa [hD v hv, modulus_of_mem hv] using h1 v hv
    · simpa [modulus_of_notMem hv] using h2 v

theorem ne_zero_one_add {v : Pl F K} (hv : v ∈ S) (hD : D ∈ away S) {y : K}
    (hy : y ∈ riemannRochSpace (D - modulus S e)) : 1 + y ≠ 0 := by
  have := val_eq_one_of_deep (x := 1 + y) (by simpa using ((mem_rr_sub_iff hD).1 hy).1 v hv)
    (by exact_mod_cast le_max_right e 1)
  rintro h; rw [h] at this; simp at this

variable [Finite F]

/-- The number of effective divisors in the ray class of an effective divisor `D`. -/
theorem card_rayClass (hS : S.Nonempty) (hD : D ∈ away S) (hD0 : 0 ≤ D) :
    Nat.card {E : Dv F K // 0 ≤ E ∧ ∃ x ∈ cong S e, pdiv F x + D = E} =
      Nat.card (riemannRochSpace (D - modulus S e)) := by
  obtain ⟨v₀, hv₀⟩ := hS
  have hmem : ∀ y : riemannRochSpace (D - modulus S e),
      Units.mk0 _ (ne_zero_one_add hv₀ hD y.2) ∈ cong S e ∧
        0 ≤ pdiv F (Units.mk0 _ (ne_zero_one_add hv₀ hD y.2)) + D := fun y =>
    ⟨fun v hv => by simpa using ((mem_rr_sub_iff hD).1 y.2).1 v hv,
      mem_rr.1 (add_mem (one_mem_riemannRochSpace_iff.2 hD0) ((mem_rr_sub_iff hD).1 y.2).2)⟩
  symm
  refine Nat.card_eq_of_bijective (fun y => ⟨_, (hmem y).2, _, (hmem y).1, rfl⟩) ⟨?_, ?_⟩
  · intro y z h
    have h1 := add_right_cancel (congrArg Subtype.val h)
    have h2 : (1 + (y : K)) / (1 + z) - 1 ∈ riemannRochSpace (-modulus S e) := by
      have hy := ne_zero_one_add hv₀ hD y.2
      have hz := ne_zero_one_add hv₀ hD z.2
      have h5 := (mem_rr (F := F) (D := 0) (x := Units.mk0 _ hy / Units.mk0 _ hz)).2
          (by rw [pdiv_div (F := F), h1, sub_self, add_zero])
      have h3 : (1 + (y : K)) / (1 + z) - 1 ∈ riemannRochSpace (0 : Dv F K) :=
        sub_mem (by rw [Units.val_div_eq_div_val] at h5; exact h5)
          (one_mem_riemannRochSpace_iff.2 le_rfl)
      have h4 := (cong S e).div_mem (hmem y).1 (hmem z).1
      refine mem_rr_iff.2 fun v => ?_
      by_cases hv : v ∈ S
      · simpa [modulus_of_mem hv] using h4 v hv
      · simpa [modulus_of_notMem hv] using mem_rr_iff.1 h3 v
    have hneg : Divisor.degree (-modulus S e) < 0 := by
      rw [map_neg, neg_lt_zero, deg_modulus]
      refine Finset.sum_pos (fun v _ => ?_) ⟨v₀, hv₀⟩
      have := v.one_le_degree_of_isFunctionField ff
      have : 1 ≤ max e 1 := le_max_right _ _
      positivity
    rw [riemannRochSpace_eq_bot_of_degree_neg ff hneg, Submodule.mem_bot, sub_eq_zero,
      div_eq_one_iff_eq (ne_zero_one_add hv₀ hD z.2), add_right_inj] at h2
    exact Subtype.ext h2
  · rintro ⟨E, hE, x, hx, rfl⟩
    have hy : (x : K) - 1 ∈ riemannRochSpace (D - modulus S e) :=
      (mem_rr_sub_iff hD).2 ⟨hx, sub_mem (mem_rr.2 hE) (one_mem_riemannRochSpace_iff.2 hD0)⟩
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    have : Units.mk0 _ (ne_zero_one_add hv₀ hD hy) = x := Units.ext (by simp)
    simp only [this]

/-- In large degree every ray class contains an effective divisor. -/
theorem exists_eff_in_rayClass (hS : S.Nonempty) (e : ℕ) :
    ∃ c : ℤ, ∀ D ∈ away S, c ≤ Divisor.degree D → ∃ x ∈ cong S e, 0 ≤ pdiv F x + D := by
  obtain ⟨c, c', hc⟩ := exists_dim_eq (F := F) (K := K)
  refine ⟨c + Divisor.degree (modulus S e), fun D hD hdeg => ?_⟩
  let Q := fun v : S => v.1.filtration 0 ⧸ (v.1.filtration (max e 1 : ℕ)).submoduleOf
    (v.1.filtration 0)
  have : ∀ v : S, Finite (Q v) := fun v => by
    have := v.1.finiteDimensional_residueField ff
    have := v.1.finiteDimensional_quotient_filtration 0 (max e 1 : ℕ)
    exact Module.finite_of_finite F
  have h0 : ∀ (x : riemannRochSpace D) (v : S), (x : K) ∈ v.1.filtration 0 := fun x v => by
    have := mem_rr_iff.1 x.2 v
    rw [hD v v.2, neg_zero] at this
    exact deep_iff_mem.1 this
  let ψ : riemannRochSpace D → ∀ v : S, Q v := fun x v => Submodule.Quotient.mk ⟨x, h0 x v⟩
  have hψ : ∀ x y : riemannRochSpace D,
      ψ x = ψ y ↔ (x : K) - y ∈ riemannRochSpace (D - modulus S e) := fun x y => by
    rw [mem_rr_sub_iff hD, and_iff_left (sub_mem x.2 y.2), funext_iff]
    exact ⟨fun h v hv => deep_iff_mem.1 ((Submodule.Quotient.eq _).1 (h ⟨v, hv⟩)),
      fun h v => (Submodule.Quotient.eq _).2 (deep_iff_mem.1 (h v v.2))⟩
  have hQ : Nat.card (∀ v : S, Q v) = Nat.card F ^ (∑ v ∈ S, max e 1 * v.degree) := by
    rw [Nat.card_pi]
    have : ∀ v : S, Nat.card (Q v) = Nat.card F ^ (max e 1 * v.1.degree) := fun v => by
      have := v.1.finiteDimensional_residueField ff
      have := v.1.finiteDimensional_quotient_filtration 0 (max e 1 : ℕ)
      rw [Module.natCard_eq_pow_finrank (K := F)]
      have := v.1.finrank_quotient_filtration_add 0 (max e 1)
      rw [zero_add] at this
      rw [this]
    simp only [this]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S fun v => max e 1 * v.degree]
  have hM : Divisor.degree (modulus S e) = (∑ v ∈ S, max e 1 * v.degree : ℕ) := by
    rw [deg_modulus]; push_cast; rfl
  have h1 := hc D (by omega)
  have h2 := hc (D - modulus S e) (by rw [map_sub]; omega)
  rw [map_sub] at h2
  have := finite_rr (D - modulus S e)
  have hsurj : Function.Surjective ψ := by
    rw [← Set.range_eq_univ]
    refine (Set.eq_univ_iff_ncard _).2 ?_
    rw [← Nat.card_coe_set_eq]
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := riemannRochSpace (D - modulus S e))) ?_
    rw [← Nat.card_prod, hQ, card_rr, ← pow_add, show ∑ v ∈ S, max e 1 * v.degree +
      Divisor.dim (D - modulus S e) = Divisor.dim D by omega, ← card_rr]
    refine Nat.card_eq_of_bijective (fun p => (⟨(p.1.2.choose : K) + p.2,
      add_mem p.1.2.choose.2 ((mem_rr_sub_iff hD).1 p.2.2).2⟩ : riemannRochSpace D)) ⟨?_, ?_⟩
    · have hp : ∀ p : Set.range ψ × riemannRochSpace (D - modulus S e),
          ψ ⟨(p.1.2.choose : K) + p.2, add_mem p.1.2.choose.2 ((mem_rr_sub_iff hD).1 p.2.2).2⟩ =
            p.1 := fun p => ((hψ _ _).2 (by simp)).trans p.1.2.choose_spec
      rintro ⟨p, y⟩ ⟨q, z⟩ h
      obtain rfl : p = q := Subtype.ext ((hp (p, y)).symm.trans ((congrArg ψ h).trans (hp (q, z))))
      exact Prod.ext rfl (Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
    · intro x
      let p : Set.range ψ := ⟨ψ x, x, rfl⟩
      exact ⟨(p, ⟨_, (hψ x p.2.choose).1 p.2.choose_spec.symm⟩), Subtype.ext (by simp)⟩
  obtain ⟨x, hx⟩ := hsurj fun v =>
    Submodule.Quotient.mk ⟨1, (v.1.mem_filtration_zero_iff).2 (one_mem _)⟩
  have hx1 : ∀ v ∈ S, Deep v (max e 1 : ℕ) ((x : K) - 1) := fun v hv =>
    deep_iff_mem.1 ((Submodule.Quotient.eq _).1 (congrFun hx ⟨v, hv⟩))
  obtain ⟨v, hv⟩ := hS
  have hx0 : (x : K) ≠ 0 := fun h => by
    have := val_eq_one_of_deep (hx1 v hv) (by exact_mod_cast le_max_right e 1)
    rw [h] at this; simp at this
  exact ⟨Units.mk0 _ hx0, hx1, mem_rr.1 x.2⟩

/-- Finitely many representatives of the ray classes of degree zero. -/
theorem exists_rayReps (S : Finset (Pl F K)) (e : ℕ) : ∃ R : Finset (Dv F K),
    (∀ r ∈ R, r ∈ away S ∧ Divisor.degree r = 0) ∧
    ∀ D ∈ away S, Divisor.degree D = 0 → ∃ r ∈ R, ∃ x ∈ cong S e, pdiv F x = D - r := by
  classical
  obtain ⟨R, hR, hrep⟩ := exists_reps (F := F) (K := K)
  choose g hg using exists_away (F := F) (K := K) S
  have : ((cong S e).subgroupOf (unitsAt S)).FiniteIndex := ⟨relIndex_cong_ne_zero S e⟩
  have := Fintype.ofFinite (unitsAt S ⧸ (cong S e).subgroupOf (unitsAt S))
  refine ⟨(R ×ˢ (Finset.univ : Finset (unitsAt S ⧸ (cong S e).subgroupOf (unitsAt S)))).image
    fun p => p.1 - pdiv F (g p.1) + pdiv F p.2.out.1, fun r hr => ?_, fun D hD h0 => ?_⟩
  · obtain ⟨⟨r, c⟩, hr', rfl⟩ := Finset.mem_image.1 hr
    exact ⟨add_mem (hg r) (pdiv_mem_away.2 c.out.2),
      by simp [deg_pdiv, hR r (Finset.mem_product.1 hr').1]⟩
  · obtain ⟨r, hr, x, hx⟩ := hrep D h0
    have hu : x * g r ∈ unitsAt S := by
      rw [← pdiv_mem_away (F := F), pdiv_mul, hx]
      convert sub_mem hD (hg r) using 1; abel
    let c : unitsAt S ⧸ (cong S e).subgroupOf (unitsAt S) := QuotientGroup.mk ⟨_, hu⟩
    refine ⟨_, Finset.mem_image_of_mem _ (a := (r, c)) (Finset.mem_product.2 ⟨hr, Finset.mem_univ c⟩),
      x * g r / c.out.1, ?_, ?_⟩
    · have h : (⟨_, hu⟩ : unitsAt S) / c.out ∈ (cong S e).subgroupOf (unitsAt S) :=
        QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' c).symm
      exact h
    · simp only [pdiv_div, pdiv_mul, hx]; abel

/-- A generator of the group of degrees of divisors supported outside `S`. -/
theorem exists_degGen (S : Finset (Pl F K)) : ∃ G ∈ away S, ∃ δ : ℕ, 0 < δ ∧
    Divisor.degree G = δ ∧ ∀ D ∈ away S, (δ : ℤ) ∣ Divisor.degree D := by
  have := TauCeti.Place.infinite (ff (F := F) (K := K))
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  obtain ⟨⟨d, G, hG, rfl⟩, hd⟩ := IsAddCyclic.exists_generator (α := (away S).map Divisor.degree)
  have key : ∀ D ∈ away S, Divisor.degree G ∣ Divisor.degree D := fun D hD => by
    obtain ⟨k, hk⟩ := hd ⟨_, D, hD, rfl⟩
    exact ⟨k, by rw [mul_comm]; exact (congrArg Subtype.val hk).symm⟩
  have hne : Divisor.degree G ≠ 0 := fun h => by
    have := key _ (single_mem_away hv 1)
    rw [h, zero_dvd_iff, Divisor.degree_single] at this
    have := v.one_le_degree_of_isFunctionField ff
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨-G, neg_mem hG, (-Divisor.degree G).toNat, by omega, by rw [map_neg]; omega,
      fun D hD => ?_⟩
    rw [Int.toNat_of_nonneg (by omega), neg_dvd]; exact key D hD
  · exact ⟨G, hG, (Divisor.degree G).toNat, by omega, by omega,
      fun D hD => by rw [Int.toNat_of_nonneg h.le]; exact key D hD⟩

end

end ClassField
