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

public import Mathlib

/-!
# Quadratic extensions of number fields and their norm-one units
-/

@[expose] public section

open NumberField NumberField.InfinitePlace NumberField.Units Module

namespace QuaternionKernel.Orbital

noncomputable section

/-! ## The number of roots of unity -/

/-- `n` is bounded in terms of `φ n`. -/
theorem le_of_totient_le {n m : ℕ} (hn : 0 < n) (h : n.totient ≤ m) :
    n ≤ m * (m + 1).factorial := by
  have hprod : ∏ p ∈ n.primeFactors, p ≤ (m + 1).factorial := by
    refine Nat.le_of_dvd (Nat.factorial_pos _) ?_
    rw [← Finset.prod_range_add_one_eq_factorial]
    have hsub : n.primeFactors ⊆ (Finset.range (m + 1)).image (· + 1) := ?_
    · have := Finset.prod_dvd_prod_of_subset _ _ id hsub
      rwa [Finset.prod_image (fun _ _ _ _ h => Nat.succ_injective h)] at this
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 : p - 1 ∣ n.totient :=
      Nat.totient_prime hp' ▸ Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    have h2 := Nat.le_of_dvd (Nat.totient_pos.2 hn) h1
    have h3 := hp'.two_le
    exact Finset.mem_image.2 ⟨p - 1, Finset.mem_range.2 (by omega), by omega⟩
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  calc n ≤ n * ∏ p ∈ n.primeFactors, (p - 1) := Nat.le_mul_of_pos_right _ hpos
    _ = n.totient * ∏ p ∈ n.primeFactors, p := (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ _ := Nat.mul_le_mul h hprod

/-- The number of roots of unity of a number field is bounded in terms of its degree. -/
theorem torsionOrder_le (K : Type) [Field K] [NumberField K] :
    torsionOrder K ≤ finrank ℚ K * (finrank ℚ K + 1).factorial := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := torsion K)
  have h : IsPrimitiveRoot ((ζ : (𝓞 K)ˣ) : K) (torsionOrder K) := by
    have h1 : orderOf ((ζ : (𝓞 K)ˣ) : K) = torsionOrder K := by
      rw [torsionOrder, ← hζ, ← Subgroup.orderOf_coe, ← orderOf_units,
        ← orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom RingOfIntegers.coe_injective]
      rfl
    exact h1 ▸ IsPrimitiveRoot.orderOf _
  have hint : IsIntegral ℤ ((ζ : (𝓞 K)ˣ) : K) := ((ζ : (𝓞 K)ˣ) : 𝓞 K).isIntegral_coe
  refine le_of_totient_le (torsionOrder_pos K) (h.totient_le_degree_minpoly.trans ?_)
  rw [← (minpoly.monic hint).natDegree_map (algebraMap ℤ ℚ),
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint]
  exact minpoly.natDegree_le _

/-! ## Full logarithmic coordinates -/

section Full

variable {K : Type} [Field K] [NumberField K]

open dirichletUnitTheorem

/-- `e_w log |x|_w`. -/
def Lg (x : (𝓞 K)ˣ) (w : InfinitePlace K) : ℝ := w.mult * Real.log (w x)

omit [NumberField K] in
theorem mult_le_two (w : InfinitePlace K) : (w.mult : ℝ) ≤ 2 := by
  unfold mult; split_ifs <;> norm_num

omit [NumberField K] in
theorem mult_pos' (w : InfinitePlace K) : (0 : ℝ) < w.mult := by exact_mod_cast mult_pos

omit [NumberField K] in
theorem Lg_mul (x y : (𝓞 K)ˣ) (w : InfinitePlace K) :
    Lg (x * y) w = Lg x w + Lg y w := by
  simp only [Lg, coe_mul, map_mul]
  rw [Real.log_mul (pos_at_place x w).ne' (pos_at_place y w).ne', mul_add]

theorem sum_Lg (x : (𝓞 K)ˣ) : ∑ w, Lg x w = 0 := sum_mult_mul_log x

open scoped Classical in
/-- Extension of a vector of `logSpace K` to a vector of sum zero. -/
def ext (x : logSpace K) (w : InfinitePlace K) : ℝ :=
  if h : w = w₀ then -∑ v, x v else x ⟨w, h⟩

open scoped Classical in
theorem ext_coe (x : logSpace K) (w : {w : InfinitePlace K // w ≠ w₀}) : ext x w = x w :=
  dite_eq_right w.2

open scoped Classical in
theorem sum_ext (x : logSpace K) : ∑ w, ext x w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  simp only [ext_coe]
  simp [ext]

open scoped Classical in
theorem mem_unitLattice_iff (l : logSpace K) :
    l ∈ unitLattice K ↔ ∃ u : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul u) = l :=
  ⟨fun ⟨u, _, h⟩ => ⟨u.toMul, h⟩, fun ⟨u, h⟩ => ⟨Additive.ofMul u, trivial, h⟩⟩

/-- A zero-sum vector bounded on `logSpace` is bounded everywhere. -/
theorem abs_le_of_sum_zero {Y : InfinitePlace K → ℝ} (hY : ∑ w, Y w = 0) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : {w : InfinitePlace K // w ≠ w₀}, |Y w| ≤ R) (w : InfinitePlace K) :
    |Y w| ≤ (Fintype.card (InfinitePlace K) + 1) * R := by
  classical
  have hc : (0 : ℝ) ≤ Fintype.card (InfinitePlace K) := Nat.cast_nonneg _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at hY
  by_cases hw : w = w₀
  · subst hw
    rw [hY, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ => h v).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    refine mul_le_mul_of_nonneg_right ?_ hR
    have : (Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) ≤ Fintype.card (InfinitePlace K) :=
      Nat.cast_le.2 (Fintype.card_subtype_le _)
    linarith
  · have := mul_nonneg hc hR
    linarith [h ⟨w, hw⟩]

theorem card_place_le (K : Type) [Field K] [NumberField K] :
    Fintype.card (InfinitePlace K) ≤ finrank ℚ K := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, ← card_add_two_mul_card_eq_rank]; omega

open scoped Classical in
/-- A covering radius for the unit lattice in full coordinates. -/
theorem exists_unit_near (K : Type) [Field K] [NumberField K] :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ y : InfinitePlace K → ℝ, ∑ w, y w = 0 →
      ∃ a : (𝓞 K)ˣ, ∀ w, |y w - Lg a w| ≤ ρ := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  refine ⟨(Fintype.card (InfinitePlace K) + 1) * ∑ i, ‖b i‖, by positivity, fun y hy => ?_⟩
  let x : logSpace K := fun w => y w
  obtain ⟨a, ha⟩ := (mem_unitLattice_iff _).1
    (((basisUnitLattice K).ofZLatticeBasis_span ℝ).le (ZSpan.floor b x).2)
  refine ⟨a, abs_le_of_sum_zero (Y := fun w => y w - Lg a w) ?_ (by positivity) fun w => ?_⟩
  · rw [Finset.sum_sub_distrib, hy, sum_Lg, sub_zero]
  · have h1 := (norm_le_pi_norm (ZSpan.fract b x) w).trans (ZSpan.norm_fract_le b x)
    rw [ZSpan.fract_apply, ← ha] at h1
    exact h1

end Full

/-! ## The involution -/

/-- The nontrivial automorphism of a quadratic extension of number fields. -/
structure Quad (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L] where
  σ : L ≃ₐ[k] L
  ne_one : σ ≠ 1
  deg : finrank k L = 2

theorem exists_quad {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
    [_root_.Algebra k L] (h : finrank k L = 2) : Nonempty (Quad k L) := by
  have : _root_.Algebra.IsQuadraticExtension k L := ⟨h⟩
  have : Nat.card (L ≃ₐ[k] L) = 2 := (IsGalois.card_aut_eq_finrank k L).trans h
  obtain ⟨σ, hσ, -⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[k] L)).1 this
  exact ⟨⟨σ, hσ, h⟩⟩

/-- The place of `k` below `v`. -/
def under (k : Type) {L : Type} [Field k] [Field L] [_root_.Algebra k L] (v : InfinitePlace L) :
    InfinitePlace k := v.comap (algebraMap k L)

/-- A chosen place of `L` above `w`. -/
def above (L : Type) {k : Type} [Field k] [Field L] [_root_.Algebra k L] [_root_.Algebra.IsAlgebraic k L]
    (w : InfinitePlace k) : InfinitePlace L := (comap_surjective (K := L) w).choose

theorem under_above {k L : Type} [Field k] [Field L] [_root_.Algebra k L] [_root_.Algebra.IsAlgebraic k L]
    (w : InfinitePlace k) : under k (above L w) = w := (comap_surjective (K := L) w).choose_spec

/-- The image in `L` of a unit of `k`. -/
def up (L : Type) {k : Type} [Field k] [Field L] [_root_.Algebra k L] : (𝓞 k)ˣ →* (𝓞 L)ˣ :=
  Units.map (algebraMap (𝓞 k) (𝓞 L)).toMonoidHom

theorem coe_up {k L : Type} [Field k] [Field L] [_root_.Algebra k L] (a : (𝓞 k)ˣ) :
    ((up L a : (𝓞 L)ˣ) : L) = algebraMap k L (a : k) := rfl

namespace Quad

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]
  (Q : Quad k L)

include Q in
theorem isGalois : IsGalois k L :=
  have : _root_.Algebra.IsQuadraticExtension k L := ⟨Q.deg⟩
  inferInstance

theorem eq_or_eq (τ : L ≃ₐ[k] L) : τ = 1 ∨ τ = Q.σ := by
  have := Q.isGalois
  have : Nat.card (L ≃ₐ[k] L) = 2 := (IsGalois.card_aut_eq_finrank k L).trans Q.deg
  obtain ⟨σ, -, hu⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[k] L)).1 this
  by_cases h : τ = 1
  · exact Or.inl h
  · exact Or.inr ((hu τ h).trans (hu _ Q.ne_one).symm)

theorem mul_self : Q.σ * Q.σ = 1 := by
  rcases Q.eq_or_eq (Q.σ * Q.σ) with h | h
  · exact h
  · exact absurd (mul_eq_right.1 h) Q.ne_one

@[simp] theorem σ_σ (x : L) : Q.σ (Q.σ x) = x := by
  rw [← AlgEquiv.mul_apply, Q.mul_self]; rfl

theorem symm_eq : Q.σ.symm = Q.σ :=
  (inv_eq_of_mul_eq_one_right Q.mul_self : Q.σ⁻¹ = Q.σ)

theorem norm_eq (x : L) : algebraMap k L (_root_.Algebra.norm k x) = x * Q.σ x := by
  classical
  have := Q.isGalois
  rw [_root_.Algebra.norm_eq_prod_automorphisms]
  have : (Finset.univ : Finset (L ≃ₐ[k] L)) = {1, Q.σ} := by
    ext τ; simpa using Q.eq_or_eq τ
  rw [this, Finset.prod_pair Q.ne_one.symm]; rfl

include Q in
theorem finrank_eq : finrank ℚ L = 2 * finrank ℚ k := by
  rw [← Module.finrank_mul_finrank ℚ k L, Q.deg, mul_comm]

/-- The conjugate place. -/
def conj (v : InfinitePlace L) : InfinitePlace L := Q.σ • v

@[simp] theorem conj_apply (v : InfinitePlace L) (x : L) : Q.conj v x = v (Q.σ x) := by
  rw [conj, InfinitePlace.smul_apply, Q.symm_eq]

@[simp] theorem conj_conj (v : InfinitePlace L) : Q.conj (Q.conj v) = v := by
  rw [conj, conj, smul_smul, Q.mul_self, one_smul]

@[simp] theorem mult_conj (v : InfinitePlace L) : (Q.conj v).mult = v.mult := by
  classical
  simp only [conj, mult, isReal_smul_iff]

@[simp] theorem under_conj (v : InfinitePlace L) : under k (Q.conj v) = under k v := by
  ext x
  change Q.conj v (algebraMap k L x) = v (algebraMap k L x)
  simp

theorem eq_or_eq_conj {v v' : InfinitePlace L} (h : under k v = under k v') :
    v' = v ∨ v' = Q.conj v := by
  have := Q.isGalois
  obtain ⟨τ, rfl⟩ := exists_smul_eq_of_comap_eq h
  rcases Q.eq_or_eq τ with rfl | rfl
  · simp
  · exact Or.inr rfl

theorem conj_eq_iff (v : InfinitePlace L) : Q.conj v = v ↔ v.IsRamified k := by
  have := Q.isGalois
  rw [IsRamified, isUnramified_iff_stabilizer_eq_bot]
  constructor
  · intro hc h
    have : Q.σ ∈ MulAction.stabilizer (L ≃ₐ[k] L) v := hc
    rw [h] at this
    exact Q.ne_one this
  · intro h
    by_contra hc
    refine h ((Subgroup.eq_bot_iff_forall _).2 fun τ hτ => ?_)
    exact (Q.eq_or_eq τ).resolve_right fun e => hc (by subst e; exact hτ)

/-- The sum of the coordinates above `w`. -/
def fib (X : InfinitePlace L → ℝ) (w : InfinitePlace k) : ℝ :=
  open scoped Classical in ∑ v ∈ Finset.univ.filter (fun v => under k v = w), X v

theorem sum_fib (X : InfinitePlace L → ℝ) : ∑ w, fib (k := k) X w = ∑ v, X v := by
  classical
  exact Finset.sum_fiberwise _ _ _

theorem fib_under (X : InfinitePlace L → ℝ) (v : InfinitePlace L) :
    fib X (under k v) * v.mult = (under k v).mult * (X v + X (Q.conj v)) := by
  classical
  unfold fib
  by_cases h : Q.conj v = v
  · have hr := isRamified_iff.1 ((Q.conj_eq_iff v).1 h)
    have : Finset.univ.filter (fun v' => under k v' = under k v) = {v} := by
      ext v'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun e => (Q.eq_or_eq_conj e.symm).elim id (·.trans h), fun e => e ▸ rfl⟩
    rw [this, Finset.sum_singleton, h, hr.1.mult_eq_two, under, hr.2.mult_eq_one]
    push_cast; ring
  · have hu : v.IsUnramified k := not_not.1 (mt (Q.conj_eq_iff v).2 h)
    have : Finset.univ.filter (fun v' => under k v' = under k v) = {v, Q.conj v} := by
      ext v'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun e => Q.eq_or_eq_conj e.symm, ?_⟩
      rintro (rfl | rfl) <;> simp
    rw [this, Finset.sum_pair (Ne.symm h), under, hu.eq, mul_comm]

/-! ## Norm-one units -/

/-- The involution on units. -/
def conjU : (𝓞 L)ˣ →* (𝓞 L)ˣ :=
  (Units.mapEquiv (RingOfIntegers.mapRingEquiv Q.σ.toRingEquiv).toMulEquiv).toMonoidHom

@[simp] theorem coe_conjU (u : (𝓞 L)ˣ) : ((Q.conjU u : (𝓞 L)ˣ) : L) = Q.σ u := rfl

@[simp] theorem conjU_conjU (u : (𝓞 L)ˣ) : Q.conjU (Q.conjU u) = u :=
  coe_injective L (Q.σ_σ _)

@[simp] theorem conjU_up (a : (𝓞 k)ˣ) : Q.conjU (up L a) = up L a :=
  coe_injective L (Q.σ.commutes _)

/-- `U^1`, the units of relative norm one. -/
def U1 : Subgroup (𝓞 L)ˣ := (MonoidHom.id _ * Q.conjU).ker

theorem mem_U1 {u : (𝓞 L)ˣ} : u ∈ Q.U1 ↔ u * Q.conjU u = 1 := Iff.rfl

theorem mem_U1_iff_norm {u : (𝓞 L)ˣ} : u ∈ Q.U1 ↔ _root_.Algebra.norm k (u : L) = 1 := by
  rw [mem_U1, ← (coe_injective L).eq_iff, ← (algebraMap k L).injective.eq_iff, Q.norm_eq,
    map_one]
  rfl

theorem div_conj_mem (u : (𝓞 L)ˣ) : u / Q.conjU u ∈ Q.U1 := by
  rw [mem_U1, map_div, conjU_conjU, div_mul_div_cancel, div_self']

theorem conjU_of_mem {u : (𝓞 L)ˣ} (hu : u ∈ Q.U1) : Q.conjU u = u⁻¹ :=
  eq_inv_of_mul_eq_one_right hu

theorem Lg_conj (u : (𝓞 L)ˣ) (v : InfinitePlace L) : Lg u (Q.conj v) = Lg (Q.conjU u) v := by
  simp [Lg]

end Quad

end

end QuaternionKernel.Orbital
