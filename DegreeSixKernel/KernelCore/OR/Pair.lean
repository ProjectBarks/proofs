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
public import DegreeSixKernel.KernelCore.OR.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conjugating two commuting integral elements into the order at finitely many places -/

set_option autoImplicit false
set_option linter.all false

namespace KernelCore.OR

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Loc KernelCore.Ap KernelCore.Mv WithZero Polynomial
  Matrix Module

noncomputable section
variable {Z : Setup} {v : Place}

namespace DV

variable {Δ : Type} [DivisionRing Δ] [Algebra (Kv v) Δ] (W : DV v Δ) {r : ℕ}

/-- An integral matrix commuting with an integral matrix `U` over `R` is conjugate into `R`
by an element keeping `U` over `R`. -/
theorem exists_conj_pair {U V : Matrix (Fin r) (Fin r) Δ} (hU : ∀ i j, W.Dp' 0 (U i j))
    {p : ℤ[X]} (hp : p.Monic) (hV : aeval V p = 0) (hc : Commute U V) :
    ∃ g : GL (Fin r) Δ, (∀ i j, W.Dp' 0 (cjl g U i j)) ∧ ∀ i j, W.Dp' 0 (cjl g V i j) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  set N := p.natDegree with hN
  have hN0 : 0 < N := by
    by_contra h
    have : p = 1 := eq_one_of_monic_natDegree_zero hp (by omega)
    rw [this, map_one] at hV
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact one_ne_zero hV
  have hpow : V ^ N = -∑ i ∈ Finset.range N, p.coeff i • V ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, ← hN, hp.coeff_natDegree, one_smul] at hV
    exact eq_neg_of_add_eq_zero_right hV
  let S : Set (Fin r → Δ) := {w | ∃ j < N, ∃ z, W.VB 0 z ∧ (V ^ j) *ᵥ z = w}
  have hS : ∀ j < N, ∀ z, W.VB 0 z → (V ^ j) *ᵥ z ∈ W.gen S := fun j hj z hz ↦
    W.mem_gen ⟨j, hj, z, hz, rfl⟩
  choose K hK using fun j : Fin N ↦ W.exists_mat (V ^ (j : ℕ))
  have hL : W.Lat (W.gen S) :=
    { rs_mem := fun w hw c hc ↦ W.rs_mem_gen hw hc
      full := fun i ↦ ⟨1, one_ne_zero, by have := hS 0 hN0 _ (W.vb_ev i); rwa [pow_zero, one_mulVec] at this⟩
      bdd := ⟨Finset.univ.sup K, fun w hw ↦ W.vb_gen (by
        rintro _ ⟨j, hj, z, hz, rfl⟩
        have := W.vb_mulVec (hK ⟨j, hj⟩) hz
        have hle : K ⟨j, hj⟩ ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ _)
        exact fun i ↦ W.mono' (this i) (by omega)) hw⟩ }
  obtain ⟨g, hg⟩ := hL.exists_basis W
  refine ⟨g, (W.stab_iff hg U).1 fun w hw ↦ W.gen_mulVec hL.rs_mem ?_ hw,
    (W.stab_iff hg V).1 fun w hw ↦ W.gen_mulVec hL.rs_mem ?_ hw⟩
  · rintro _ ⟨j, hj, z, hz, rfl⟩
    rw [mulVec_mulVec, (hc.pow_right j).eq, ← mulVec_mulVec]
    exact hS _ hj _ (by simpa using W.vb_mulVec hU hz)
  rintro _ ⟨j, hj, z, hz, rfl⟩
  rw [mulVec_mulVec, ← pow_succ']
  rcases Nat.lt_or_ge (j + 1) N with h | h
  · exact hS _ h z hz
  · rw [show j + 1 = N by omega, hpow, neg_mulVec, sum_mulVec]
    refine neg_mem (sum_mem fun i hi ↦ ?_)
    rw [smul_mulVec]
    exact zsmul_mem (hS i (Finset.mem_range.1 hi) z hz) _

end DV

theorem commute_cjl {A : Type} [Monoid A] (g : Aˣ) {x y : A} (h : Commute x y) :
    Commute (cjl g x) (cjl g y) := by
  change cjl g x * cjl g y = cjl g y * cjl g x
  have e : ∀ a b : A, cjl g a * cjl g b = cjl g (a * b) := fun a b ↦ by
    simp only [cjl, mul_assoc, Units.mul_inv_cancel_left]
  rw [e, e, h.eq]

theorem aeval_cjl {A : Type} [Ring A] [Algebra ℤ A] (g : Aˣ) (x : A) (p : ℤ[X]) :
    aeval (cjl g x) p = cjl g (aeval x p) := by
  have hpow : ∀ k : ℕ, cjl g x ^ k = cjl g (x ^ k) := fun k ↦ by
    induction k with
    | zero => simp [cjl]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; simp only [cjl, mul_assoc, Units.mul_inv_cancel_left]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]; simp only [cjl, mul_add, add_mul]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, hpow]
    simp only [cjl, eq_intCast, ← zsmul_eq_mul, mul_smul_comm, smul_mul_assoc]

section Loc

variable {Δ : Type} [DivisionRing Δ] [Algebra (Kv v) Δ] [Algebra.IsCentral (Kv v) Δ]
  [FiniteDimensional (Kv v) Δ] {r : ℕ} (e : Z.Dv v ≃ₐ[Kv v] Matrix (Fin r) (Fin r) Δ)
  (o : Fin r)

include e o in
/-- Locally, two commuting integral elements are conjugate into the order. -/
theorem exists_loc_conj_pair_of {x y : Z.Dv v} {p q : ℤ[X]} (hp : p.Monic) (hx : aeval x p = 0)
    (hq : q.Monic) (hy : aeval y q = 0) (hc : Commute x y) :
    ∃ g : (Z.Dv v)ˣ, Dp v 0 (cjl g x) ∧ Dp v 0 (cjl g y) := by
  obtain ⟨g0, hg0⟩ := (lat_latO e o).exists_basis _
  obtain ⟨g1, hg1⟩ := (dvOf e o).exists_conj (U := e x) hp
    (by rw [← map_aevalZ e, hx, map_zero])
  obtain ⟨g2, hg2, hg2'⟩ := (dvOf e o).exists_conj_pair (V := cjl g1 (e y)) hg1 hq
    (by rw [aeval_cjl, ← map_aevalZ e, hy, map_zero]; simp [cjl])
    (commute_cjl g1 (hc.map e))
  obtain ⟨k, hk⟩ := exists_dp_of_entries e o
  let u0 := (glE e).symm g0
  let u1 := (glE e).symm (g1 * g2)
  obtain ⟨l, hl⟩ := exists_dp_linear' (LinearMap.mulLeftRight (Kv v)
    ((u0 : Z.Dv v), ((u0⁻¹ : (Z.Dv v)ˣ) : Z.Dv v)))
  have hmem : ∀ z : Z.Dv v, z ∈ stabO e o ↔ ∀ i j, (dvOf e o).Dp' 0 (e (cjl u0 z) i j) :=
    fun z ↦ by rw [cjl_glE]; exact (dvOf e o).stab_iff hg0 _
  have key : ∀ z : Z.Dv v, (∀ i j, (dvOf e o).Dp' 0 (cjl g2 (cjl g1 (e z)) i j)) →
      Dp v 0 (cjl (u1 * u0⁻¹) z) := fun z hz ↦
    dp_of_overorder (stabO e o) (k + l) (fun _ ↦ mem_stabO e o)
      (fun z hz ↦ by
        have := hl _ _ (hk _ ((hmem z).1 hz))
        rw [AlgEquiv.symm_apply_apply, LinearMap.mulLeftRight_apply] at this
        simp only [cjl, ← mul_assoc, Units.mul_inv, one_mul] at this
        rw [Units.mul_inv_cancel_right] at this
        exact this.mono (by push_cast; omega))
      ((hmem _).2 (by rwa [cjl_cjl, inv_mul_cancel_right, cjl_glE, ← cjl_cjl]))
  exact ⟨u1 * u0⁻¹, key x hg2, key y hg2'⟩

end Loc

theorem exists_loc_conj_pair {x y : Z.D} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (hc : Commute x y) :
    ∃ g : (Z.Dv v)ˣ, Dp v 0 (cjl g (Z.loc v x)) ∧ Dp v 0 (cjl g (Z.loc v y)) := by
  obtain ⟨r, _, Δ, _, _, _, _, ⟨e⟩⟩ := exists_wedderburn (Z := Z) v
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  have h1 : aeval x p = 0 := hpx
  have h2 : aeval y q = 0 := hqy
  exact exists_loc_conj_pair_of e 0 hp (by rw [← map_aevalZ (Z.loc v), h1, map_zero]) hq
    (by rw [← map_aevalZ (Z.loc v), h2, map_zero]) (hc.map (Z.loc v))

/-- Changing a conjugator by an integral unit keeps the conjugate integral. -/
theorem dp_conj_of_unit {g h c c' w w' x : Z.Dv v} (hgh : g * h = 1) (hhg : h * g = 1)
    (hcc : c * c' = 1) (hw : w = h * c) (hw' : w' = c' * g) (h0 : Dp v 0 w) (h0' : Dp v 0 w')
    (hx : Dp v 0 (h * x * g)) : Dp v 0 (c' * x * c) := by
  have e : c' * x * c = w' * (h * x * g) * w := by
    rw [hw, hw']
    simp only [mul_assoc]
    rw [← mul_assoc g h, hgh, one_mul, ← mul_assoc g h, hgh, one_mul]
  rw [e]
  exact (h0'.mul' hx).mul' h0

/-- Every global element close enough to `u` conjugates into the local order whatever `u`
does. -/
theorem exists_near_all (u : (Z.Dv v)ˣ) :
    ∃ n : ℕ, ∀ y : Z.D, Dp v n ((u : Z.Dv v) - Z.loc v y) →
      y ≠ 0 ∧ ∀ x : Z.D, Dp v 0 (cjl u (Z.loc v x)) → At v (y⁻¹ * x * y) := by
  unfold cjl
  set g : Z.Dv v := (u : Z.Dv v)
  set h : Z.Dv v := ((u⁻¹ : (Z.Dv v)ˣ) : Z.Dv v)
  have hgh : g * h = 1 := u.mul_inv
  have hhg : h * g = 1 := u.inv_mul
  obtain ⟨l, hl⟩ := exists_dp h
  refine ⟨1 + l, fun y hy ↦ ?_⟩
  have hw1 : Dp v 1 (h * Z.loc v y - 1) := by
    have := (hl.mul hy).neg
    rw [← mul_neg, neg_sub, mul_sub, hhg] at this
    exact this.mono (by push_cast; omega)
  have hw0 : Dp v 0 (h * Z.loc v y) := by
    simpa using (hw1.mono (by omega)).add (dp_one (Z := Z) (v := v))
  have hy0 : y ≠ 0 := fun h0 ↦ not_dp_one (Z := Z) (v := v) (by
    rw [h0, map_zero, mul_zero, zero_sub] at hw1; simpa using hw1.neg)
  have hcc : Z.loc v y * Z.loc v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
  have e2 : h * Z.loc v y * (Z.loc v y⁻¹ * g) = 1 := by
    rw [mul_assoc, ← mul_assoc (Z.loc v y), hcc, one_mul, hhg]
  refine ⟨hy0, fun x hx ↦ ?_⟩
  rw [At, map_mul, map_mul]
  exact dp_conj_of_unit hgh hhg hcc rfl rfl hw0 (dp_inv_of_near hw1 e2) hx

/-- Some global conjugate of two commuting integral elements is integral on `V`. -/
theorem exists_base_pair {V : Finset Place} (hV : V.Nonempty) {x y : Z.D}
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hc : Commute x y) :
    ∃ c : Z.D, c ≠ 0 ∧ ∀ v ∈ V, At v (c⁻¹ * x * c) ∧ At v (c⁻¹ * y * c) := by
  choose u hu using fun v : Place ↦ exists_loc_conj_pair (v := v) hx hy hc
  choose n hn using fun v ↦ exists_near_all (u v)
  obtain ⟨c, hcv⟩ := exists_approx_k V (fun v ↦ (u v : Z.Dv v)) (V.sup n)
  have hc' := fun v (hv : v ∈ V) ↦
    hn v c ((hcv v hv).mono (Int.ofNat_le.2 (Finset.le_sup hv)))
  obtain ⟨v₀, hv₀⟩ := hV
  exact ⟨c, (hc' v₀ hv₀).1, fun v hv ↦ ⟨(hc' v hv).2 x (hu v).1, (hc' v hv).2 y (hu v).2⟩⟩

end

end KernelCore.OR
end
