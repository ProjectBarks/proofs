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

public import Fried.Algebra

/-! Reusable facts about Galois conjugates, powers, reciprocal polynomials and bi-Perron numbers,
including Liechti–Pankau, arXiv:2009.03647, Lemma 4. -/

@[expose] public section


namespace Fried.Core

open Polynomial IntermediateField

/-! ### Conjugates -/

theorem aeval_ofReal (x : ℝ) (p : ℚ[X]) : aeval (x : ℂ) p = ((aeval x p : ℝ) : ℂ) :=
  aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) x p

theorem isConj_self (x : ℝ) : IsConj x x := by
  rw [IsConj, aeval_ofReal, minpoly.aeval, Complex.ofReal_zero]

/-- A rational polynomial vanishing at `x` vanishes at every conjugate. -/
theorem isConj_aeval_eq_zero {x : ℝ} {z : ℂ} (h : IsConj x z) {p : ℚ[X]} (hp : aeval x p = 0) :
    aeval z p = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ x hp) h

theorem isConj_aeval_eq_zero_int {x : ℝ} {z : ℂ} (h : IsConj x z) {p : ℤ[X]} (hp : aeval x p = 0) :
    aeval z p = 0 := by
  have := isConj_aeval_eq_zero h (p := p.map (algebraMap ℤ ℚ)) (by rwa [aeval_map_algebraMap])
  rwa [aeval_map_algebraMap] at this

theorem isConj_iff_minpoly_eq {x : ℝ} (hx : IsIntegral ℚ x) {z : ℂ} :
    IsConj x z ↔ minpoly ℚ x = minpoly ℚ z :=
  (minpoly.eq_iff_aeval_minpoly_eq_zero hx).symm

theorem isConj_ofReal_iff {x y : ℝ} : IsConj x y ↔ aeval y (minpoly ℚ x) = 0 := by
  rw [IsConj, aeval_ofReal, Complex.ofReal_eq_zero]

theorem isConj_conj {x : ℝ} {z : ℂ} (h : IsConj x z) : IsConj x (starRingEnd ℂ z) := by
  have := aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom z (minpoly ℚ x)
  rw [show aeval z (minpoly ℚ x) = 0 from h, map_zero] at this
  exact this

theorem isConj_isIntegral {x : ℝ} (hx : IsIntegral ℚ x) {z : ℂ} (h : IsConj x z) :
    IsIntegral ℚ z :=
  (isAlgebraic_of_mem_rootSet (p := minpoly ℚ x) (mem_rootSet.2 ⟨minpoly.ne_zero hx, h⟩)).isIntegral

theorem isConj_ne_zero {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0) {z : ℂ} (h : IsConj x z) :
    z ≠ 0 := by
  rintro rfl
  apply minpoly.coeff_zero_ne_zero hx hx0
  have : aeval (0 : ℂ) (minpoly ℚ x) = 0 := h
  rw [← coeff_zero_eq_aeval_zero'] at this
  simpa using this

/-- The finite set of conjugates. -/
noncomputable def conjs (x : ℝ) : Finset ℂ := ((minpoly ℚ x).aroots ℂ).toFinset

theorem mem_conjs {x : ℝ} (hx : IsIntegral ℚ x) {z : ℂ} : z ∈ conjs x ↔ IsConj x z := by
  rw [conjs, Multiset.mem_toFinset, mem_aroots]
  exact and_iff_right (minpoly.ne_zero hx)

theorem card_conjs {x : ℝ} (hx : IsIntegral ℚ x) : (conjs x).card = degree x := by
  have hsep : (minpoly ℚ x).Separable := (minpoly.irreducible hx).separable
  rw [conjs, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map), degree,
    IsAlgClosed.card_roots_eq_natDegree, natDegree_map]

/-! ### Images under polynomial maps -/

theorem isConj_aeval {x : ℝ} {z : ℂ} (h : IsConj x z) (f : ℚ[X]) :
    IsConj (aeval x f) (aeval z f) := by
  have := isConj_aeval_eq_zero h (p := (minpoly ℚ (aeval x f)).comp f)
    (by rw [aeval_comp, minpoly.aeval])
  rwa [aeval_comp] at this

/-- An embedding of `ℚ(x)` into `ℂ` sending `y ∈ ℚ(x)` to a prescribed conjugate. -/
theorem exists_embedding {x : ℝ} (hx : IsIntegral ℚ x) (y : ℚ⟮x⟯) {w : ℂ}
    (hw : IsConj (y : ℝ) w) : ∃ φ : ℚ⟮x⟯ →ₐ[ℚ] ℂ, φ y = w := by
  have := adjoin.finiteDimensional hx
  refine exists_algHom_of_splits_of_aeval
    (fun s => ⟨IsIntegral.of_finite ℚ s, IsAlgClosed.splits _⟩) ?_
  rwa [IntermediateField.minpoly_eq]

theorem isConj_embedding {x : ℝ} (φ : ℚ⟮x⟯ →ₐ[ℚ] ℂ) (y : ℚ⟮x⟯) : IsConj (y : ℝ) (φ y) := by
  rw [IsConj, ← IntermediateField.minpoly_eq, aeval_algHom_apply, minpoly.aeval, map_zero]

theorem coe_aeval_gen (x : ℝ) (f : ℚ[X]) :
    ((aeval (AdjoinSimple.gen ℚ x) f : ℚ⟮x⟯) : ℝ) = aeval x f :=
  (aeval_algHom_apply (ℚ⟮x⟯).val _ f).symm

theorem exists_isConj_of_aeval {x : ℝ} (hx : IsIntegral ℚ x) (f : ℚ[X]) {w : ℂ}
    (hw : IsConj (aeval x f) w) : ∃ z, IsConj x z ∧ aeval z f = w := by
  obtain ⟨φ, hφ⟩ := exists_embedding hx (aeval (AdjoinSimple.gen ℚ x) f) (w := w)
    (by rwa [coe_aeval_gen])
  exact ⟨φ (AdjoinSimple.gen ℚ x), isConj_embedding φ _, by rw [aeval_algHom_apply, hφ]⟩

/-- The conjugates of `f x` are the images under `f` of the conjugates of `x`. -/
theorem isConj_aeval_iff {x : ℝ} (hx : IsIntegral ℚ x) (f : ℚ[X]) {w : ℂ} :
    IsConj (aeval x f) w ↔ ∃ z, IsConj x z ∧ aeval z f = w :=
  ⟨exists_isConj_of_aeval hx f, fun ⟨_, hz, e⟩ => e ▸ isConj_aeval hz f⟩

theorem isConj_pow {x : ℝ} {z : ℂ} (h : IsConj x z) (k : ℕ) : IsConj (x ^ k) (z ^ k) := by
  simpa using isConj_aeval h (X ^ k)

theorem isConj_pow_iff {x : ℝ} (hx : IsIntegral ℚ x) (k : ℕ) {w : ℂ} :
    IsConj (x ^ k) w ↔ ∃ z, IsConj x z ∧ z ^ k = w := by
  simpa using isConj_aeval_iff hx (X ^ k) (w := w)

theorem exists_aeval_of_mem_adjoin {x y : ℝ} (hx : IsIntegral ℚ x) (hy : y ∈ ℚ⟮x⟯) :
    ∃ f : ℚ[X], aeval x f = y := by
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  exact hy

/-! ### Inverses and reciprocal polynomials -/

theorem aeval_reverse_inv {R K : Type*} [CommRing R] [Field K] [Algebra R K] {x : K} (hx : x ≠ 0)
    (p : R[X]) : aeval x⁻¹ p.reverse = 0 ↔ aeval x p = 0 := by
  let := invertibleOfNonzero hx
  simpa [aeval_def] using eval₂_reverse_eq_zero_iff (algebraMap R K) x p

theorem isConj_inv {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0) {z : ℂ} (h : IsConj x z) :
    IsConj x⁻¹ z⁻¹ := by
  have := isConj_aeval_eq_zero h (p := (minpoly ℚ x⁻¹).reverse)
    (by simpa using (aeval_reverse_inv (inv_ne_zero hx0) _).2 (minpoly.aeval ℚ x⁻¹))
  have hz := isConj_ne_zero hx hx0 h
  rw [← inv_inv z, aeval_reverse_inv (inv_ne_zero hz)] at this
  exact this

theorem isConj_inv_iff {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0) {w : ℂ} :
    IsConj x⁻¹ w ↔ IsConj x w⁻¹ := by
  refine ⟨fun h => ?_, fun h => by simpa using isConj_inv hx hx0 h⟩
  simpa using isConj_inv hx.inv (inv_ne_zero hx0) h

theorem isConj_trans {x y : ℝ} (hx : IsIntegral ℚ x) (h : IsConj x y) {z : ℂ} :
    IsConj y z ↔ IsConj x z := by
  rw [IsConj, IsConj, (minpoly.eq_iff_aeval_minpoly_eq_zero hx).2 (isConj_ofReal_iff.1 h)]

theorem isConj_neg {x : ℝ} {z : ℂ} (h : IsConj x z) : IsConj (-x) (-z) := by
  simpa using isConj_aeval h (-X)

/-- If `1/x` is a conjugate of `x`, the conjugates are closed under inversion. -/
theorem isConj_inv_of_recip {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0)
    (hr : IsConj x ((x⁻¹ : ℝ) : ℂ)) {z : ℂ} (h : IsConj x z) : IsConj x z⁻¹ :=
  (isConj_trans hx hr).1 (isConj_inv hx hx0 h)

/-- If `-1/x` is a conjugate of `x`, the conjugates are closed under `z ↦ -1/z`. -/
theorem isConj_neg_inv_of_recip {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0)
    (hr : IsConj x ((-x⁻¹ : ℝ) : ℂ)) {z : ℂ} (h : IsConj x z) : IsConj x (-z⁻¹) :=
  (isConj_trans hx hr).1 (isConj_neg (isConj_inv hx hx0 h))

theorem inv_eq_conj_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : z⁻¹ = starRingEnd ℂ z := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

/-- A conjugate on the unit circle forces `1/x` to be a conjugate of `x`. -/
theorem isConj_inv_self_of_norm_eq_one {x : ℝ} (hx : IsIntegral ℚ x) {z : ℂ} (h : IsConj x z)
    (hz : ‖z‖ = 1) : IsConj x ((x⁻¹ : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hz0 (by simpa [IsConj] using h)
  have h1 : IsConj x⁻¹ z := by
    have := isConj_conj (isConj_inv hx hx0 h)
    rwa [inv_eq_conj_of_norm_eq_one hz, Complex.conj_conj] at this
  rw [isConj_ofReal_iff, (isConj_iff_minpoly_eq hx).1 h,
    ← (isConj_iff_minpoly_eq hx.inv).1 h1, minpoly.aeval]

/-- The monic reciprocal of a polynomial with nonzero constant term. -/
noncomputable def recip (p : ℚ[X]) : ℚ[X] := p.reverse * C (p.coeff 0)⁻¹

theorem aeval_recip_inv {K : Type*} [Field K] [Algebra ℚ K] {x : K} (hx : x ≠ 0) {p : ℚ[X]}
    (hp : p.coeff 0 ≠ 0) : aeval x⁻¹ (recip p) = 0 ↔ aeval x p = 0 := by
  have : algebraMap ℚ K (p.coeff 0)⁻¹ ≠ 0 := (_root_.map_ne_zero _).2 (inv_ne_zero hp)
  rw [recip, map_mul, mul_eq_zero, aeval_reverse_inv hx, aeval_C, or_iff_left this]

theorem minpoly_inv {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0) :
    minpoly ℚ x⁻¹ = recip (minpoly ℚ x) := by
  have hc := minpoly.coeff_zero_ne_zero hx hx0
  have ht : (minpoly ℚ x).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.2 (Or.inr hc)
  have hl : (minpoly ℚ x).reverse.leadingCoeff = (minpoly ℚ x).coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff, ht]
  have hm : (recip (minpoly ℚ x)).Monic := by
    rw [recip, Monic, leadingCoeff_mul, hl, leadingCoeff_C, mul_inv_cancel₀ hc]
  refine (minpoly.unique_of_degree_le_degree_minpoly ℚ x⁻¹ hm
    ((aeval_recip_inv hx0 hc).2 (minpoly.aeval _ _)) ?_).symm
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (minpoly.ne_zero hx.inv)]
  have h1 : (minpoly ℚ x).natDegree ≤ (minpoly ℚ x⁻¹).reverse.natDegree :=
    natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ x
      (reverse_eq_zero.not.2 (minpoly.ne_zero hx.inv))
      (by simpa using (aeval_reverse_inv (inv_ne_zero hx0) _).2 (minpoly.aeval ℚ x⁻¹)))
  have h2 := reverse_natDegree_le (minpoly ℚ x⁻¹)
  have h3 : (recip (minpoly ℚ x)).natDegree ≤ (minpoly ℚ x).natDegree :=
    (natDegree_mul_C_le _ _).trans (reverse_natDegree_le _)
  exact_mod_cast (by omega)

/-- If `1/x` is a conjugate, the minimal polynomial is reciprocal. -/
theorem minpoly_recip {x : ℝ} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0)
    (hr : IsConj x ((x⁻¹ : ℝ) : ℂ)) : recip (minpoly ℚ x) = minpoly ℚ x := by
  rw [← minpoly_inv hx hx0]
  exact ((minpoly.eq_iff_aeval_minpoly_eq_zero hx).2 (isConj_ofReal_iff.1 hr)).symm

/-! ### Algebraic units -/

theorem minpoly_rat_eq {x : ℝ} (hx : IsIntegral ℤ x) :
    minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) :=
  minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx

/-- The constant term of the minimal polynomial of an algebraic unit is `±1`. -/
theorem isUnit_coeff_zero_minpoly {x : ℝ} (hx : IsIntegral ℤ x) (hi : IsIntegral ℤ x⁻¹)
    (hx0 : x ≠ 0) : IsUnit ((minpoly ℤ x).coeff 0) := by
  have hd : minpoly ℤ x ∣ (minpoly ℤ x⁻¹).reverse :=
    minpoly.isIntegrallyClosed_dvd hx
      (by simpa using (aeval_reverse_inv (inv_ne_zero hx0) _).2 (minpoly.aeval ℤ x⁻¹))
  have h1 : (minpoly ℤ x⁻¹).reverse.coeff 0 = 1 := by
    rw [coeff_zero_reverse, (minpoly.monic hi).leadingCoeff]
  obtain ⟨q, hq⟩ := hd
  rw [hq, mul_coeff_zero] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-! ### Degree and powers: Liechti–Pankau, Lemma 4 -/

/-- A Perron number: an algebraic integer `> 1` strictly dominating its other conjugates. -/
def IsPerron (x : ℝ) : Prop :=
  1 < x ∧ IsIntegral ℤ x ∧ ∀ z : ℂ, IsConj x z → z ≠ (x : ℂ) → ‖z‖ < x

/-- If `x` is the only conjugate `z` with `f z = f x`, then `x ∈ ℚ(f x)`. -/
theorem mem_adjoin_of_unique {x : ℝ} (hx : IsIntegral ℚ x) (f : ℚ[X])
    (hu : ∀ z : ℂ, IsConj x z → aeval z f = ((aeval x f : ℝ) : ℂ) → z = x) :
    x ∈ ℚ⟮aeval x f⟯ := by
  set F := ℚ⟮aeval x f⟯
  have hF : IsIntegral F x := hx.tower_top
  let ι : F →+* ℂ := Complex.ofRealHom.comp F.val.toRingHom
  let m := minpoly F x
  have hroot : ∀ z : ℂ, m.eval₂ ι z = 0 → z = x := by
    intro z hz
    have hdv : ∀ p : F[X], aeval x p = 0 → p.eval₂ ι z = 0 := by
      rintro p hp
      obtain ⟨q, rfl⟩ := minpoly.dvd F x hp
      rw [eval₂_mul, hz, zero_mul]
    have hmap : ∀ p : ℚ[X], (p.map (algebraMap ℚ F)).eval₂ ι z = aeval z p := fun p => by
      rw [eval₂_map, aeval_def]; congr 1
    refine hu z ?_ ?_
    · rw [IsConj, ← hmap]
      exact hdv _ (by rw [aeval_map_algebraMap, minpoly.aeval])
    · let c : F := AdjoinSimple.gen ℚ (aeval x f)
      have := hdv (f.map (algebraMap ℚ F) - C c) (by
        rw [map_sub, aeval_map_algebraMap, aeval_C]; exact sub_self _)
      rw [eval₂_sub, hmap, eval₂_C, sub_eq_zero] at this
      exact this
  have hmon : m.Monic := minpoly.monic hF
  have hsep : (m.map ι).Separable := ((minpoly.irreducible hF).separable).map
  have hdeg : m.natDegree = 1 := by
    have hcard : (m.map ι).roots.toFinset.card = m.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
        natDegree_map]
    have hle : (m.map ι).roots.toFinset.card ≤ 1 := by
      refine (Finset.card_le_card (t := {(x : ℂ)}) fun z hz => ?_).trans (by simp)
      rw [Multiset.mem_toFinset, mem_roots (hmon.map ι).ne_zero, IsRoot, eval_map] at hz
      simpa using hroot z hz
    have := minpoly.natDegree_pos hF
    change 0 < m.natDegree at this
    omega
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  exact hc ▸ c.2

theorem norm_ofReal_of_pos {x : ℝ} (hx : 0 < x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx.le]

theorem IsPerron.eq_of_pow_eq {x : ℝ} (h : IsPerron x) {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : IsConj x z) (e : z ^ k = (x : ℂ) ^ k) : z = x := by
  by_contra hne
  have h1 := pow_lt_pow_left₀ (h.2.2 z hz hne) (norm_nonneg z) (by omega : k ≠ 0)
  rw [← norm_pow, e, norm_pow, norm_ofReal_of_pos (by linarith [h.1])] at h1
  exact lt_irrefl _ h1

/-- Liechti–Pankau, Lemma 4: `ℚ(x ^ k) = ℚ(x)` for a Perron number `x`. -/
theorem IsPerron.adjoin_pow {x : ℝ} (h : IsPerron x) {k : ℕ} (hk : 1 ≤ k) :
    ℚ⟮x ^ k⟯ = ℚ⟮x⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self ℚ x) k))
    (adjoin_simple_le_iff.2 ?_)
  have := mem_adjoin_of_unique h.2.1.tower_top (X ^ k) fun z hz e =>
    h.eq_of_pow_eq hk hz (by simpa using e)
  simpa using this

/-- Liechti–Pankau, Lemma 4: powers of a Perron number have the same degree. -/
theorem IsPerron.degree_pow {x : ℝ} (h : IsPerron x) {k : ℕ} (hk : 1 ≤ k) :
    degree (x ^ k) = degree x := by
  have hq : IsIntegral ℚ x := h.2.1.tower_top
  rw [degree, degree, ← adjoin.finrank (hq.pow k), ← adjoin.finrank hq, h.adjoin_pow hk]

/-- Liechti–Pankau, Lemma 4: the `k`-th powers of the conjugates are pairwise distinct. -/
theorem IsPerron.injOn_pow {x : ℝ} (h : IsPerron x) {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (fun z : ℂ => z ^ k) {z | IsConj x z} := by
  have hq : IsIntegral ℚ x := h.2.1.tower_top
  have hmem : x ∈ ℚ⟮x ^ k⟯ := by rw [h.adjoin_pow hk]; exact mem_adjoin_simple_self ℚ x
  obtain ⟨f, hf⟩ := exists_aeval_of_mem_adjoin (hq.pow k) hmem
  have key : ∀ z, IsConj x z → aeval (z ^ k) f = z := fun z hz => by
    have := isConj_aeval_eq_zero hz (p := f.comp (X ^ k) - X) (by simp [aeval_comp, hf])
    simpa [aeval_comp, sub_eq_zero] using this
  intro z hz w hw e
  simp only at e
  rw [← key z hz, ← key w hw, e]

/-- Liechti–Pankau, Lemma 4, as a statement on finite sets. -/
theorem IsPerron.conjs_pow {x : ℝ} (h : IsPerron x) (k : ℕ) :
    conjs (x ^ k) = (conjs x).image (· ^ k) := by
  have hq : IsIntegral ℚ x := h.2.1.tower_top
  ext w
  simp [mem_conjs hq, mem_conjs (hq.pow k), isConj_pow_iff hq]

theorem IsPerron.pow {x : ℝ} (h : IsPerron x) {k : ℕ} (hk : 1 ≤ k) : IsPerron (x ^ k) := by
  refine ⟨one_lt_pow₀ h.1 (by omega), h.2.1.pow k, fun w hw hne => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (isConj_pow_iff h.2.1.tower_top k).1 hw
  rw [norm_pow]
  exact pow_lt_pow_left₀ (h.2.2 z hz (by rintro rfl; simp at hne)) (norm_nonneg _) (by omega)

/-! ### Bi-Perron numbers -/

theorem IsBiPerron.one_lt {x : ℝ} (h : IsBiPerron x) : 1 < x := h.1
theorem IsBiPerron.pos {x : ℝ} (h : IsBiPerron x) : 0 < x := by linarith [h.1]
theorem IsBiPerron.isIntegral {x : ℝ} (h : IsBiPerron x) : IsIntegral ℤ x := h.2.1
theorem IsBiPerron.isIntegral_inv {x : ℝ} (h : IsBiPerron x) : IsIntegral ℤ x⁻¹ := h.2.2.1
theorem IsBiPerron.isIntegral_rat {x : ℝ} (h : IsBiPerron x) : IsIntegral ℚ x := h.2.1.tower_top

theorem IsBiPerron.inv_lt_one {x : ℝ} (h : IsBiPerron x) : x⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ h.1

theorem IsBiPerron.isPerron {x : ℝ} (h : IsBiPerron x) : IsPerron x := by
  refine ⟨h.1, h.2.1, fun z hz hne => ?_⟩
  have : x⁻¹ < x := (IsBiPerron.inv_lt_one h).trans h.1
  rcases h.2.2.2 z hz hne with rfl | rfl | h'
  · rwa [norm_ofReal_of_pos (inv_pos.2 (IsBiPerron.pos h))]
  · rwa [Complex.ofReal_neg, norm_neg, norm_ofReal_of_pos (inv_pos.2 (IsBiPerron.pos h))]
  · exact h'.2

theorem IsBiPerron.norm_bounds {x : ℝ} (h : IsBiPerron x) {z : ℂ} (hz : IsConj x z) :
    x⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ x := by
  have h0 := IsBiPerron.pos h
  have : x⁻¹ < x := (IsBiPerron.inv_lt_one h).trans h.1
  by_cases e : z = x
  · rw [e, norm_ofReal_of_pos h0]; exact ⟨this.le, le_rfl⟩
  rcases h.2.2.2 z hz e with rfl | rfl | h'
  · rw [norm_ofReal_of_pos (inv_pos.2 h0)]; exact ⟨le_rfl, this.le⟩
  · rw [Complex.ofReal_neg, norm_neg, norm_ofReal_of_pos (inv_pos.2 h0)]; exact ⟨le_rfl, this.le⟩
  · exact ⟨h'.1.le, h'.2.le⟩

/-- Powers of bi-Perron numbers are bi-Perron. -/
theorem IsBiPerron.pow {x : ℝ} (h : IsBiPerron x) {k : ℕ} (hk : 1 ≤ k) : IsBiPerron (x ^ k) := by
  have hk0 : k ≠ 0 := by omega
  refine ⟨one_lt_pow₀ h.1 hk0, h.2.1.pow k, by rw [← inv_pow]; exact h.2.2.1.pow k,
    fun w hw hne => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (isConj_pow_iff (IsBiPerron.isIntegral_rat h) k).1 hw
  rcases h.2.2.2 z hz (by rintro rfl; simp at hne) with rfl | rfl | ⟨h1, h2⟩
  · left; simp
  · rcases Nat.even_or_odd k with he | ho
    · left; push_cast; rw [he.neg_pow, inv_pow]
    · right; left; push_cast; rw [ho.neg_pow, inv_pow]
  · right; right
    rw [norm_pow, ← inv_pow]
    exact ⟨pow_lt_pow_left₀ h1 (inv_pos.2 (IsBiPerron.pos h)).le hk0,
      pow_lt_pow_left₀ h2 (norm_nonneg _) hk0⟩

theorem IsBiPerron.degree_pow {x : ℝ} (h : IsBiPerron x) {k : ℕ} (hk : 1 ≤ k) :
    degree (x ^ k) = degree x := (IsBiPerron.isPerron h).degree_pow hk

theorem IsBiPerron.adjoin_pow {x : ℝ} (h : IsBiPerron x) {k : ℕ} (hk : 1 ≤ k) :
    ℚ⟮x ^ k⟯ = ℚ⟮x⟯ := (IsBiPerron.isPerron h).adjoin_pow hk

/-- Shin–Strenner, Lemma 2.4, and its converse. -/
theorem offCircle_pow_iff {x : ℝ} (hx : IsIntegral ℚ x) {k : ℕ} (hk : 1 ≤ k) :
    OffCircle (x ^ k) ↔ OffCircle x := by
  have key : ∀ z : ℂ, ‖z ^ k‖ = 1 ↔ ‖z‖ = 1 := fun z => by
    rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)]
  refine ⟨fun h z hz => (key z).not.1 (h _ (isConj_pow hz k)), fun h w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := (isConj_pow_iff hx k).1 hw
  exact (key z).not.2 (h z hz)

theorem IsBiPerron.isConj_inv_of_not_offCircle {x : ℝ} (h : IsBiPerron x) (hc : ¬ OffCircle x) :
    IsConj x ((x⁻¹ : ℝ) : ℂ) := by
  simp only [OffCircle, not_forall, not_not] at hc
  obtain ⟨z, hz, h1⟩ := hc
  exact isConj_inv_self_of_norm_eq_one (IsBiPerron.isIntegral_rat h) hz h1

/-- `1/x` and `-1/x` are not both conjugates of a bi-Perron number. -/
theorem IsBiPerron.not_both {x : ℝ} (h : IsBiPerron x) (h1 : IsConj x ((x⁻¹ : ℝ) : ℂ))
    (h2 : IsConj x ((-x⁻¹ : ℝ) : ℂ)) : False := by
  have h0 := IsBiPerron.pos h
  have h3 := isConj_neg_inv_of_recip (IsBiPerron.isIntegral_rat h) h0.ne' h2 h1
  have h4 : ‖-(((x⁻¹ : ℝ) : ℂ))⁻¹‖ < x := by
    refine (IsBiPerron.isPerron h).2.2 _ h3 fun e => ?_
    have : -x = x := by simpa using (by exact_mod_cast e : -x⁻¹⁻¹ = x)
    linarith
  simp [abs_of_pos h0] at h4

theorem IsBiPerron.offCircle_of_neg_inv {x : ℝ} (h : IsBiPerron x)
    (h2 : IsConj x ((-x⁻¹ : ℝ) : ℂ)) : OffCircle x := by
  by_contra hc
  exact IsBiPerron.not_both h (IsBiPerron.isConj_inv_of_not_offCircle h hc) h2

/-! ### The number `mu` -/

theorem mu_of_not {x : ℝ} (h : ¬ IsConj x ((-x⁻¹ : ℝ) : ℂ)) : mu x = x := ite_eq_right h
theorem mu_of {x : ℝ} (h : IsConj x ((-x⁻¹ : ℝ) : ℂ)) : mu x = x ^ 2 := ite_eq_left h

theorem mu_eq_pow (x : ℝ) : ∃ k, 1 ≤ k ∧ mu x = x ^ k := by
  by_cases h : IsConj x ((-x⁻¹ : ℝ) : ℂ)
  · exact ⟨2, by norm_num, mu_of h⟩
  · exact ⟨1, le_rfl, by rw [mu_of_not h, pow_one]⟩

theorem IsBiPerron.mu_isBiPerron {x : ℝ} (h : IsBiPerron x) : IsBiPerron (mu x) := by
  obtain ⟨k, hk, e⟩ := mu_eq_pow x
  exact e ▸ IsBiPerron.pow h hk

theorem IsBiPerron.offCircle_mu {x : ℝ} (h : IsBiPerron x) (hc : OffCircle x) :
    OffCircle (mu x) := by
  obtain ⟨k, hk, e⟩ := mu_eq_pow x
  exact e ▸ (offCircle_pow_iff (IsBiPerron.isIntegral_rat h) hk).2 hc

theorem IsBiPerron.not_isConj_neg_inv_mu {x : ℝ} (h : IsBiPerron x) :
    ¬ IsConj (mu x) ((-(mu x)⁻¹ : ℝ) : ℂ) := by
  by_cases h2 : IsConj x ((-x⁻¹ : ℝ) : ℂ)
  · rw [mu_of h2]
    intro h3
    have h4 : IsConj (x ^ 2) (((x ^ 2)⁻¹ : ℝ) : ℂ) := by
      simpa using isConj_pow h2 2
    exact IsBiPerron.not_both (IsBiPerron.pow h one_le_two) h4 h3
  · rwa [mu_of_not h2]

/-- Every other conjugate of `mu x` is its inverse or lies strictly inside the annulus. -/
theorem IsBiPerron.mu_conj {x : ℝ} (h : IsBiPerron x) {z : ℂ} (hz : IsConj (mu x) z)
    (hne : z ≠ (mu x : ℂ)) : z = ((mu x : ℝ) : ℂ)⁻¹ ∨ ((mu x)⁻¹ < ‖z‖ ∧ ‖z‖ < mu x) := by
  rcases (IsBiPerron.mu_isBiPerron h).2.2.2 z hz hne with rfl | rfl | h'
  · left; simp
  · exact absurd hz (IsBiPerron.not_isConj_neg_inv_mu h)
  · exact Or.inr h'

theorem mu_mu {x : ℝ} (h : IsBiPerron x) : mu (mu x) = mu x :=
  mu_of_not (IsBiPerron.not_isConj_neg_inv_mu h)

/-! ### Recognizing bi-Perron numbers from a polynomial -/

theorem isIntegral_inv_of_aeval {K : Type*} [Field K] {x : K} (hx0 : x ≠ 0) {p : ℤ[X]}
    (hp : aeval x p = 0) (hc : p.coeff 0 = 1) : IsIntegral ℤ x⁻¹ := by
  refine ⟨p.reverse, ?_, (aeval_reverse_inv hx0 p).2 hp⟩
  rw [Monic, reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_eq_zero.2 (Or.inr (by rw [hc]; exact one_ne_zero)), hc]

/-- A root `x > 1` of a monic integer polynomial with constant term `±1`, all of whose other
roots lie strictly inside the annulus or equal `±1/x`, is bi-Perron. -/
theorem isBiPerron_of_aeval {x : ℝ} (hx : 1 < x) {p : ℤ[X]} (hm : p.Monic)
    (hc : p.coeff 0 = 1 ∨ p.coeff 0 = -1) (hp : aeval x p = 0)
    (hr : ∀ z : ℂ, aeval z p = 0 → z ≠ (x : ℂ) →
      z = ((x⁻¹ : ℝ) : ℂ) ∨ z = ((-x⁻¹ : ℝ) : ℂ) ∨ (x⁻¹ < ‖z‖ ∧ ‖z‖ < x)) : IsBiPerron x := by
  have hx0 : x ≠ 0 := by positivity
  refine ⟨hx, ⟨p, hm, hp⟩, ?_, fun z hz => hr z (isConj_aeval_eq_zero_int hz hp)⟩
  rcases hc with hc | hc
  · exact isIntegral_inv_of_aeval hx0 hp hc
  · exact isIntegral_inv_of_aeval hx0 (p := -p) (by simp [hp]) (by simp [hc])

end Fried.Core
