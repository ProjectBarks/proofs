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
public import DegreeSixKernel.LatticeDecay.Dn.Tor
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Generation of a field by powers of `1 + s x`, and a fixed noncentral target. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Polynomial Module DegreeSixKernel KernelCore

section Gen

variable {K : Type} [Field K] [CharZero K]

/-- For all but finitely many `s`, the power `(1 + s x)^j` avoids a subspace avoiding `x`. -/
theorem finite_pow_mem {A : Type} [Ring A] [Algebra K A] {V : Submodule K A} {x : A}
    (hx : x ∉ V) {j : ℕ} (hj : j ≠ 0) : {s : K | (1 + s • x) ^ j ∈ V}.Finite := by
  obtain ⟨f, hf, hV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let q : K[X] := ∑ i ∈ Finset.range (j + 1), C ((j.choose i : K) * f (x ^ i)) * X ^ i
  have hq : ∀ s, q.eval s = f ((1 + s • x) ^ j) := fun s => by
    rw [add_comm, (Commute.one_right _).add_pow, map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', map_nsmul, _root_.smul_pow, map_smul]
    simp only [eval_mul, eval_C, eval_pow, eval_X, nsmul_eq_mul, smul_eq_mul]; ring
  have hq0 : q ≠ 0 := fun h => by
    have : q.coeff 1 = (j : K) * f x := by
      simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (by simp; omega)]; simp
    rw [h, coeff_zero] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 hj) hf this.symm
  refine (finite_setOfPred_isRoot hq0).subset fun s hs => ?_
  change q.eval s = 0
  rw [hq]
  have := Submodule.mem_map_of_mem (f := f) hs
  rwa [hV, Submodule.mem_bot] at this

theorem finite_one_add {A : Type} [Ring A] [Nontrivial A] [Algebra K A] (x : A) :
    {s : K | 1 + s • x = 0}.Finite := by
  refine Set.Subsingleton.finite fun s hs s' hs' => ?_
  change 1 + s • x = 0 at hs
  change 1 + s' • x = 0 at hs'
  have hx : x ≠ 0 := by rintro rfl; simp at hs
  exact smul_left_injective K hx (add_left_cancel (hs.trans hs'.symm))

/-- A good parameter among the multiples of a fixed nonzero scalar. -/
theorem exists_good {A : Type} [Ring A] [Nontrivial A] [Algebra K A] (x : A) {B : Set K}
    (hB : B.Finite) {a : K} (ha : a ≠ 0) : ∃ i : ℕ, 1 + ((i : K) * a) • x ≠ 0 ∧ i * a ∉ B := by
  have hinj : Function.Injective fun i : ℕ => (i : K) * a :=
    (mul_left_injective₀ ha).comp Nat.cast_injective
  obtain ⟨i, hi⟩ := (((finite_one_add (K := K) x).union hB).preimage hinj.injOn).infinite_compl.nonempty
  exact ⟨i, fun h => hi (Or.inl h), fun h => hi (Or.inr h)⟩

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- For all but finitely many `s`, the power `(1 + s x)^j` generates `K(x) = L`. -/
theorem finite_not_gen {x : L} (hx : Algebra.adjoin K {x} = ⊤) {j : ℕ} (hj : j ≠ 0) :
    {s : K | Algebra.adjoin K {(1 + s • x) ^ j} ≠ ⊤}.Finite := by
  have halg : ∀ y : L, IsAlgebraic K y := Algebra.IsAlgebraic.isAlgebraic
  have := Field.finite_intermediateField_of_exists_primitive_element K L
    ⟨x, (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic (halg x)).2 hx⟩
  refine (Set.finite_iUnion fun F : {F : IntermediateField K L // F ≠ ⊤} =>
    finite_pow_mem (V := F.1.toSubalgebra.toSubmodule) (x := x) (j := j) (fun h => F.2 ?_) hj).subset
    fun s hs => ?_
  · rw [eq_top_iff, ← IntermediateField.toSubalgebra_le_toSubalgebra,
      IntermediateField.top_toSubalgebra, ← hx]
    exact Algebra.adjoin_singleton_le h
  · refine Set.mem_iUnion.2 ⟨⟨IntermediateField.adjoin K {(1 + s • x) ^ j}, fun h => hs ?_⟩,
      IntermediateField.mem_adjoin_simple_self K _⟩
    exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic (halg _)).1 h

/-- Recovery of `x` from a nonzero multiple of a generator. -/
theorem exists_aeval_smul {x y : L} (hy : Algebra.adjoin K {y} = ⊤) {a : K} (ha : a ≠ 0) :
    ∃ P : K[X], aeval (a • y) P = x := by
  obtain ⟨P, hP⟩ := (PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite K y) hy).exists_eq_aeval' x
  refine ⟨P.comp (C a⁻¹ * X), ?_⟩
  rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ ha,
    one_smul, hP]; rfl

end Gen

variable {Z : Setup} (hO : OrderApi Z)

theorem n_ne_zero : Z.n ≠ 0 := KernelCore.Ord.n_ne Z

theorem loc_injective (v : (ZPl Z)) : Function.Injective (Z.loc v) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap ℚ (Kv v)).injective

include hO in
/-- A noncentral element of `D` fails to commute with some element of `G(k)`. -/
theorem exists_not_commute {g : Z.G} (hg : ∀ a : ℚ, algebraMap ℚ Z.D a ≠ val g) :
    ∃ h : Z.G, ¬ Commute g h := by
  obtain ⟨b, hb⟩ : ∃ b : Z.D, b * val g ≠ val g * b := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ).1 (Subalgebra.mem_center_iff.2 h)
    exact hg a ha.symm
  let V := LinearMap.ker (LinearMap.mulRight ℚ (val g) - LinearMap.mulLeft ℚ (val g))
  have hV : ∀ y, y ∈ V ↔ y * val g = val g * y := fun y => by simp [V, sub_eq_zero]
  obtain ⟨i, hi, hiV⟩ := exists_good b (finite_pow_mem (fun h => hb ((hV b).1 h)) (n_ne_zero (Z := Z)))
    one_ne_zero
  refine ⟨nrm1 hO _ hi, fun h => hiV ((hV _).2 ?_)⟩
  have h' : val g * val (nrm1 hO _ hi) = val (nrm1 hO _ hi) * val g := congrArg val h.eq
  rw [val_nrm1, mul_smul_comm, smul_mul_assoc] at h'
  exact (smul_right_injective _ (inv_ne_zero (nr_ne_zero hO hi)) h').symm

/-- A deep parameter `s` such that `(1 + s x)^j` generates the field of the torus and
`el (1 + s x)` is deep at `v`. -/
theorem Tor.exists_deep (T : Tor Z) {x : T.E.M} (hx : Algebra.adjoin ℚ {x} = ⊤) {j : ℕ}
    (hj : j ≠ 0) (v : (ZPl Z)) (m : ℕ) : ∃ y : T.E.Mˣ, Algebra.adjoin ℚ {(y : T.E.M) ^ j} = ⊤ ∧
      Nr v 0 (T.ψ y) ∧ Z.InK v m (Z.toLoc v (T.el hO y)) := by
  obtain ⟨m', hm'⟩ := exists_nrm1_near hO v m
  obtain ⟨c, hc⟩ := exists_loss v (T.ψ x)
  obtain ⟨i, hi, hgen⟩ := exists_good x (finite_not_gen hx hj) (unif_ne_zero v (m' + c))
  have h : Nr v m' (T.ψ (1 + ((i : ℚ) * unif v ^ (m' + c)) • x) - 1) := by
    rw [map_add, map_one, add_sub_cancel_left, map_smul, mul_smul]
    have := (hc m' _ (Nr.one.smul' (dp_unif v (m' + c)))).1
    rw [mul_smul_comm, mul_one] at this
    exact this.smul_int (vl_nat_le v i)
  exact ⟨Units.mk0 _ hi, not_not.1 hgen, by simpa using Nr.add Nr.one (h.mono (Nat.zero_le _)),
    hm' _ _ h⟩

/-- A generator of the field of `T` whose image in `G(k)` is integral at `v` and whose
`e`-th power is noncentral at `v`. -/
theorem Tor.exists_target (T : Tor Z) (v : (ZPl Z)) {e : ℕ} (he : e ≠ 0) :
    ∃ x : T.E.Mˣ, Algebra.adjoin ℚ {(x : T.E.M)} = ⊤ ∧ Nr v 0 (T.ψ x) ∧
      Z.InK v 0 (Z.toLoc v (T.el hO x)) ∧
      Z.toLoc v (T.el hO x) ^ e ∉ Subgroup.center (Z.Gv v) := by
  obtain ⟨x, hx, h0, hK⟩ := T.exists_deep hO T.gen.2 (mul_ne_zero n_ne_zero he) v 0
  refine ⟨x, eq_top_iff.2 (hx ▸ Algebra.adjoin_singleton_le
    (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)), h0, hK, fun hc => ?_⟩
  have hxe : T.ψ x ^ e ≠ 0 := pow_ne_zero _ (T.ψ_ne_zero x.ne_zero)
  have hval : val (T.el hO x ^ e) = T.ψ ((nr hO (T.ψ x ^ e))⁻¹ • (x : T.E.M) ^ (Z.n * e)) := by
    rw [Tor.el, ← nrm1_pow, val_nrm1, map_smul, map_pow, ← pow_mul, mul_comm e]
  obtain ⟨h, hh⟩ := exists_not_commute hO (g := T.el hO x ^ e) fun a ha => by
    rw [hval, ← T.ψ.commutes] at ha
    have ha' : algebraMap ℚ T.E.M a = _ := T.ψ.toRingHom.injective ha
    have hbot : Algebra.adjoin ℚ {(x : T.E.M) ^ (Z.n * e)} ≤ ⊥ := Algebra.adjoin_singleton_le
      (Algebra.mem_bot.2 ⟨nr hO (T.ψ x ^ e) * a, by
        rw [map_mul, ha', ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ (nr_ne_zero hO hxe),
          one_smul]⟩)
    rw [hx, top_le_iff] at hbot
    have h1 := T.rank
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one.1 hbot] at h1
    have := Z.five_le; omega
  refine hh (G_ext (loc_injective v ?_))
  have := Subgroup.mem_center_iff.1 hc (Z.toLoc v h)
  rw [← map_pow, ← map_mul, ← map_mul] at this
  exact (congrArg Z.lval this).symm

/-- Continuity of `nrm1` at an integral point `x`. -/
theorem exists_nrm1_near' (v : (ZPl Z)) {x : Z.D} (hx : x ≠ 0) (hx0 : Nr v 0 x)
    (hK : Z.InK v 0 (Z.toLoc v (nrm1 hO x hx))) (m : ℕ) : ∃ m', ∀ y (hy : y ≠ 0),
      Nr v m' (y - x) → Z.InK v m ((Z.toLoc v (nrm1 hO x hx))⁻¹ * Z.toLoc v (nrm1 hO y hy)) := by
  obtain ⟨c, hc⟩ := exists_nr_near hO v
  obtain ⟨c₁, hc₁⟩ := exists_loss v x⁻¹
  obtain ⟨c₂, hc₂⟩ := exists_loss_smul v (nr hO x)⁻¹
  refine ⟨m + 1 + c + c₁ + c₂, fun y hy h => inK_toLoc_sub hO hK ?_⟩
  have h1 := hc (m + c₂ + 1) _ (hc₁ (m + c₂ + 1 + c) _ (h.mono (by omega))).1
  rw [mul_sub, inv_mul_cancel₀ hx, add_sub_cancel, nr_mul, nr_inv] at h1
  have h2 := (h1.inv_sub_one (Nat.le_add_left _ _)).mono (Nat.le_succ _)
  have h3 := (h.mono (show m + c₂ ≤ _ by omega)).pow_sub_pow hx0 Z.n
  have h4 := (hx0.pow Z.n).smul' h2
  have H := hc₂ m _ (h4.add (h3.smul_int (a := ((nr hO x)⁻¹ * nr hO y)⁻¹) (by
    simpa using Valuation.map_add_le _ h2.le_one (map_one _).le)))
  convert H using 1
  simp only [val_nrm1, smul_add, sub_smul, one_smul, smul_sub, smul_smul,
    mul_inv, inv_inv, inv_mul_cancel_left₀ (nr_ne_zero hO hx)]
  abel

end LatticeDecay.Dn

end
end
