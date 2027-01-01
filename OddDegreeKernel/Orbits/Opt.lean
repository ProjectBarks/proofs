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

public import OddDegreeKernel.Orbits.Base
public import OddDegreeKernel.Forms.Gen
public import OddDegreeKernel.Orders.Model
import all OddDegreeKernel.Orbits.Base
import all OddDegreeKernel.Forms.Gen
import all OddDegreeKernel.Orders.Model

/-! # Embeddings that are optimal at finitely many split places

At a split place, an element `x` with `1, x, …, x^(n-1)` independent is conjugate to the
companion matrix of its polynomial. In that position a rational combination of the powers of
`x` is integral exactly when its coefficients are. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open OddDegreeKernel Inputs LayerPart.Ord LayerPart.Loc LayerPart.Ap LayerPart.Pencil WithZero Polynomial
  Matrix Module

noncomputable section

/-- The combination `∑ aᵢ xⁱ`. -/
def comb {n : ℕ} {F A : Type} [Semiring F] [Ring A] [Module F A] (x : A) (a : Fin n → F) : A :=
  ∑ i : Fin n, a i • x ^ (i : ℕ)

section Cyc

variable {K : Type} [Field K] {n : ℕ}

theorem aeval_poly {A : Type} [Ring A] [Algebra K A] (x : A) (a : Fin n → K) :
    aeval x (poly a) = comb x a := by
  rw [poly, map_sum, comb]
  simp [Algebra.smul_def]

/-- A matrix whose first `n` powers are independent has a cyclic vector. -/
theorem exists_cyclic {U : Mat n K} (hU : LinearIndependent K fun i : Fin n ↦ U ^ (i : ℕ)) :
    ∃ w : Fin n → K, IsUnit (kry U w) := by
  let f : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' U
  obtain ⟨w, hw⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator K[X] (AEval' f)
  obtain ⟨w, rfl⟩ := (AEval'.of f).surjective w
  refine ⟨w, Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ ?_⟩
  rw [← sub_eq_zero]
  rw [← sub_eq_zero, ← mulVec_sub, kry_mulVec_eq] at hab
  set c := a - b
  have hf : aeval f (poly c) = Matrix.toLinAlgEquiv' (aeval U (poly c)) :=
    aeval_algHom_apply _ _ _
  have h1 : poly c ∈ LinearMap.ker (LinearMap.toSpanSingleton K[X] _ (AEval'.of f w)) := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← AEval.of_aeval_smul, hf]
    change AEval'.of f (aeval U (poly c) *ᵥ w) = 0
    rw [hab, map_zero]
  rw [hw, ← Polynomial.span_minpoly_eq_annihilator, Ideal.mem_span_singleton] at h1
  have h2 : aeval U (poly c) = 0 := Matrix.toLinAlgEquiv'.injective (by
    rw [← hf, map_zero]; obtain ⟨q, hq⟩ := h1; rw [hq, map_mul, minpoly.aeval, zero_mul])
  rw [aeval_poly] at h2
  exact funext (Fintype.linearIndependent_iff.1 hU c h2)

theorem comb_cmp_mulVec (f : K[X]) (a : Fin n → K) : comb (cmp n f) a *ᵥ e0 n = a := by
  rw [← aeval_poly, aeval_poly_cmp]

end Cyc

variable {Z : Setup} {v : Place}

/-- The extension of a functional to `D_v`. -/
def extF (f : Z.D →ₗ[ℚ] ℚ) (x : Z.Dv v) : Kv v := ∑ l, co (Kv v) x l * kv v (f (ob Z l))

theorem extF_loc (f : Z.D →ₗ[ℚ] ℚ) (x : Z.D) : extF (v := v) f (Z.loc v x) = kv v (f x) := by
  conv_rhs => rw [← (ob Z).sum_repr x]
  simp only [extF, co_loc, map_sum, map_smul, smul_eq_mul, map_mul]

theorem extF_comb {n : ℕ} (f : Z.D →ₗ[ℚ] ℚ) (x : Z.Dv v) (a : Fin n → Kv v) :
    extF f (comb x a) = ∑ i : Fin n, a i * extF f (x ^ (i : ℕ)) := by
  simp only [extF, comb, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem linInd_loc {n : ℕ} {x : Z.D} (hx : LinearIndependent ℚ fun i : Fin n ↦ x ^ (i : ℕ)) :
    LinearIndependent (Kv v) fun i : Fin n ↦ Z.loc v x ^ (i : ℕ) := by
  obtain ⟨F, hF⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℚ fun i : Fin n ↦ x ^ (i : ℕ))
    (LinearMap.ker_eq_bot.2 hx.fintypeLinearCombination_injective)
  have hF' : ∀ i j : Fin n, F (x ^ (i : ℕ)) j = if i = j then 1 else 0 := fun i j ↦ by
    have := congrFun (LinearMap.congr_fun hF (Pi.single i 1)) j
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
    rw [this]; simp [Pi.single_apply, eq_comm]
  refine Fintype.linearIndependent_iff.2 fun a ha j ↦ ?_
  have := congrArg (extF (v := v) (LinearMap.proj j ∘ₗ F)) ha
  change extF _ (comb _ a) = _ at this
  rw [extF_comb] at this
  simp only [← map_pow, extF_loc, LinearMap.comp_apply, LinearMap.proj_apply, hF'] at this
  simpa [extF, apply_ite] using this

theorem loc_comb {n : ℕ} (x : Z.D) (a : Fin n → ℚ) :
    Z.loc v (comb x a) = comb (Z.loc v x) fun i ↦ kv v (a i) := by
  simp only [comb, map_sum, loc_smul, map_pow]

theorem map_comb {n : ℕ} {F A B : Type} [CommRing F] [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (x : A) (a : Fin n → F) : f (comb x a) = comb (f x) a := by
  simp only [comb, map_sum, map_smul, map_pow]

theorem aeval_castP_field {K A : Type} [Field K] [Ring A] [Algebra K A] (x : A) (g : ℤ[X]) :
    aeval x (castP K g) = aeval x g := by
  rw [castP, ← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_castP_comp {K A B C : Type} [Field K] [Ring A] [Ring B] [Ring C]
    [Algebra K C] (f : A →+* B) (e : B →+* C) {x : A} {g : ℤ[X]}
    (hx : aeval x g = 0) : aeval (e (f x)) (castP K g) = 0 := by
  rw [aeval_castP_field, ← map_aevalZ e, ← map_aevalZ f, hx, map_zero, map_zero]

/-- Conjugation to the companion matrix. -/
theorem exists_conj_cmp {K : Type} [Field K] {n : ℕ} {U : Mat n K} {g : ℤ[X]} (hg : g.Monic)
    (hd : g.natDegree = n) (hU : aeval U (castP K g) = 0)
    (hli : LinearIndependent K fun i : Fin n ↦ U ^ (i : ℕ)) :
    ∃ k : (Mat n K)ˣ, cjl k U = cmp n (castP K g) ∧
      ∀ a : Fin n → K, cjl k (comb U a) = comb (cmp n (castP K g)) a := by
  obtain ⟨w, k, hk⟩ := exists_cyclic hli
  have hcmp : cjl k U = cmp n (castP K g) := by
    rw [cjl, mul_assoc, hk, mul_kry_cmp (f := castP K g) (hg.map _) ((hg.natDegree_map _).trans hd)
      hU, ← hk, Units.inv_mul_cancel_left]
  refine ⟨k, hcmp, fun a ↦ ?_⟩
  rw [← hcmp]
  simp only [cjl, comb, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Units.conj_pow']

theorem comb_cmp_col {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (f : K[X]) (a : Fin n → K)
    (i : Fin n) : comb (cmp n f) a i ⟨0, hn⟩ = a i := by
  have h3 := congrFun (comb_cmp_mulVec f a) i
  rwa [e0_eq hn, mulVec_single_one] at h3

theorem cmp_mem_matO {n : ℕ} (g : ℤ[X]) : cmp n (castP (Kv v) g) ∈ matO v n := fun i j ↦ by
  rw [LayerPart.Pencil.cmp, of_apply]
  split_ifs
  exacts [vdeep_one, vdeep_null _, by
    rw [castP, coeff_map]; simpa using vdeep_intCast (v := v) (-g.coeff i)]

/-- The same statement transported along an isomorphism. -/
theorem exists_conj_abs {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ} (hn : 0 < n)
    (e : A ≃ₐ[K] Mat n K) (I : A → Prop) (J : K → Prop) (hI : ∀ z, I z ↔ ∀ i j, J (e z i j))
    {g : ℤ[X]} (hg : g.Monic) (hd : g.natDegree = n) (hJ : ∀ i j, J (cmp n (castP K g) i j))
    {x : A} (hx : aeval (e x) (castP K g) = 0) (hli : LinearIndependent K fun i : Fin n ↦ x ^ (i : ℕ)) :
    ∃ u : Aˣ, I (cjl u x) ∧ ∀ a : Fin n → K, I (cjl u (comb x a)) → ∀ i, J (a i) := by
  have hli' : LinearIndependent K fun i : Fin n ↦ e x ^ (i : ℕ) := by
    have := hli.map' e.toLinearMap (LinearEquiv.ker _)
    simpa [Function.comp_def] using this
  obtain ⟨k, hk1, hk2⟩ := exists_conj_cmp hg hd hx hli'
  have hmem : ∀ z, I (cjl ((Units.mapEquiv e.toMulEquiv).symm k) z) ↔
      ∀ i j, J (cjl k (e z) i j) := fun z ↦ by
    have : e (cjl ((Units.mapEquiv e.toMulEquiv).symm k) z) = cjl k (e z) := by
      rw [cjl, cjl, map_mul, map_mul]
      congr 2
      · exact e.apply_symm_apply _
      · exact e.apply_symm_apply _
    rw [hI, this]
  refine ⟨_, (hmem _).2 (hk1 ▸ hJ), fun a ha i ↦ ?_⟩
  have h1 := (hmem _).1 ha i ⟨0, hn⟩
  rwa [show e (comb x a) = comb (e x) a from map_comb e.toAlgHom x a, hk2, comb_cmp_col] at h1

/-- At a split place, `x` is conjugate to its companion matrix. -/
theorem exists_opt_conj (hv : ¬ Z.Ram v) {x : Z.D} {g : ℤ[X]} (hg : g.Monic)
    (hd : g.natDegree = Z.n) (hx : aeval x g = 0)
    (hli : LinearIndependent ℚ fun i : Fin Z.n ↦ x ^ (i : ℕ)) :
    ∃ u : (Z.Dv v)ˣ, Dp v 0 (cjl u (Z.loc v x)) ∧ ∀ a : Fin Z.n → ℚ,
      Dp v 0 (cjl u (Z.loc v (comb x a))) → ∀ i, VDeep v 0 (kv v (a i)) := by
  obtain ⟨M⟩ := nonempty_model hv
  obtain ⟨u, h1, h2⟩ := exists_conj_abs (Nat.pos_of_ne_zero (n_ne Z)) M.ψ (Dp v 0)
    (VDeep v 0) (M.mem 0) hg hd (cmp_mem_matO g)
    (x := Z.loc v x) (aeval_castP_comp (Z.loc v).toRingHom M.ψ.toRingEquiv.toRingHom hx) (linInd_loc hli)
  exact ⟨u, h1, fun a ha ↦ h2 _ (by rwa [← loc_comb])⟩

theorem cancel_conj {A : Type} [Monoid A] {w w' : A} (e : w * w' = 1) (z : A) :
    w * (w' * z * w) * w' = z := by
  rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]

/-- A global element close to `u` conjugates every element into the local order exactly when
`u` does. -/
theorem exists_near_iff (u : (Z.Dv v)ˣ) :
    ∃ n : ℕ, ∀ y : Z.D, Dp v n ((u : Z.Dv v) - Z.loc v y) →
      y ≠ 0 ∧ ∀ x : Z.D, At v (y⁻¹ * x * y) ↔ Dp v 0 (cjl u (Z.loc v x)) := by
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
  set w := h * Z.loc v y with hw
  set w' := Z.loc v y⁻¹ * g with hw'
  have e2 : w * w' = 1 := by
    rw [hw, hw', mul_assoc, ← mul_assoc (Z.loc v y), ← map_mul, mul_inv_cancel₀ hy0, map_one,
      one_mul, hhg]
  have e2' : w' * w = 1 := by
    rw [hw, hw', mul_assoc, ← mul_assoc g, hgh, one_mul, ← map_mul, inv_mul_cancel₀ hy0, map_one]
  have hw0' := dp_inv_of_near hw1 e2
  refine ⟨hy0, fun x ↦ ?_⟩
  have e5 : x * y = y * (y⁻¹ * x * y) := by simp [mul_assoc, hy0]
  have e4 : (h * Z.loc v x * g) * w = w * Z.loc v (y⁻¹ * x * y) := by
    have e6 : Z.loc v y * Z.loc v (y⁻¹ * x * y) = Z.loc v x * Z.loc v y := by
      rw [← map_mul, ← e5, map_mul]
    rw [hw, mul_assoc h (Z.loc v y), e6, mul_assoc (h * Z.loc v x), ← mul_assoc g, hgh, one_mul,
      mul_assoc]
  have e3 : Z.loc v (y⁻¹ * x * y) = w' * (h * Z.loc v x * g) * w := by
    rw [mul_assoc w', e4, ← mul_assoc, e2', one_mul]
  rw [At, e3]
  refine ⟨fun H ↦ ?_, fun H ↦ (hw0'.mul' H).mul' hw0⟩
  have := (hw0.mul' H).mul' hw0'
  rwa [cancel_conj e2] at this

/-- Some global conjugate of `x` is integral at the places of `V` and optimal at those
of `W ⊆ V`. -/
theorem exists_opt_base (V W : Finset Place) (hWV : W ⊆ V) (hW : ∀ v ∈ W, ¬ Z.Ram v) {x : Z.D} {g : ℤ[X]}
    (hg : g.Monic) (hd : g.natDegree = Z.n) (hx : aeval x g = 0)
    (hli : LinearIndependent ℚ fun i : Fin Z.n ↦ x ^ (i : ℕ)) :
    ∃ y : Z.Dˣ, (∀ v ∈ V, At v (cjl y x)) ∧ ∀ v ∈ W, ∀ a : Fin Z.n → ℚ,
      At v (cjl y (comb x a)) → ∀ i, VDeep v 0 (kv v (a i)) := by
  have key : ∀ v : Place, ∃ u : (Z.Dv v)ˣ, Dp v 0 (cjl u (Z.loc v x)) ∧ (v ∈ W →
      ∀ a : Fin Z.n → ℚ, Dp v 0 (cjl u (Z.loc v (comb x a))) → ∀ i, VDeep v 0 (kv v (a i))) :=
    fun v ↦ by
      by_cases hv : v ∈ W
      · obtain ⟨u, h1, h2⟩ := exists_opt_conj (hW v hv) hg hd hx hli
        exact ⟨u, h1, fun _ ↦ h2⟩
      · obtain ⟨u, h1⟩ := exists_loc_conj (v := v) (x := x) ⟨g, hg, hx⟩
        exact ⟨u, h1, fun h ↦ absurd h hv⟩
  choose u hu1 hu2 using key
  choose n hn using fun v ↦ exists_near_iff (u v)
  obtain ⟨y, hy⟩ := exists_approx_k V (fun v ↦ (u v : Z.Dv v)) (V.sup n)
  have hy' := fun v (hv : v ∈ V) ↦
    hn v y ((hy v hv).mono (Int.ofNat_le.2 (Finset.le_sup hv)))
  by_cases h0 : y = 0
  · exact ⟨1, fun v hv ↦ absurd h0 (hy' v hv).1,
      fun v hv ↦ absurd h0 (hy' v (hWV hv)).1⟩
  refine ⟨Units.mk0 y h0, fun v hv ↦ ?_, fun v hv a ha ↦ ?_⟩
  · simpa [cjl] using ((hy' v hv).2 x).2 (hu1 v)
  · exact hu2 v hv a (((hy' v (hWV hv)).2 _).1 (by simpa [cjl] using ha))

end

end CountPart.OR
