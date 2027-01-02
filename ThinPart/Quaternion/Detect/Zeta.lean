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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# The prime zeta sum of a number field

For `s > 1` near `1`, the sums `∑_{v ∈ F} N(v)^{-s}` over finite sets `F` of primes of `K`
are at most `log (1/(s-1)) + C` and, for some `F`, at least `log (1/(s-1)) - C`.
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Detect

open NumberField Ideal IsDedekindDomain Filter Topology

noncomputable section

/-- The finite places of `K`. -/
abbrev Prime' (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

/-- `N(I)^{-s}`, zero at the zero ideal. -/
def wt (s : ℝ) (I : Ideal (𝓞 K)) : ℝ := (absNorm I : ℝ) ^ (-s)

theorem wt_nonneg (s : ℝ) (I : Ideal (𝓞 K)) : 0 ≤ wt s I := Real.rpow_nonneg (by positivity) _

theorem wt_mul (s : ℝ) (I J : Ideal (𝓞 K)) : wt s (I * J) = wt s I * wt s J := by
  rw [wt, wt, wt, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

theorem wt_prod {ι : Type} (s : ℝ) (A : Finset ι) (f : ι → Ideal (𝓞 K)) :
    wt s (∏ i ∈ A, f i) = ∏ i ∈ A, wt s (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [wt]
  | insert i A hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, wt_mul, ih]

theorem wt_anti {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (I : Ideal (𝓞 K)) : wt t I ≤ wt s I := by
  rcases Nat.eq_zero_or_pos (absNorm I) with h0 | h0
  · rw [wt, wt, h0, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.2 hs.ne'),
      Real.zero_rpow (neg_ne_zero.2 (hs.trans_le h).ne')]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h0) (by linarith)

theorem two_le_absNorm (v : Prime' K) : 2 ≤ absNorm v.asIdeal := by
  have h0 : absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (absNorm_eq_zero_iff.1 h)
  have h1 : absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (absNorm_eq_one_iff.1 h)
  omega

theorem wt_le_half {s : ℝ} (hs : 1 ≤ s) (v : Prime' K) : wt s v.asIdeal ≤ 1 / 2 := by
  refine (wt_anti one_pos hs _).trans ?_
  rw [wt, Real.rpow_neg_one, one_div]
  exact inv_anti₀ two_pos (by exact_mod_cast two_le_absNorm v)

theorem wt_sq_le {s t : ℝ} (ht : 0 < t) (h : t ≤ 2 * s) (I : Ideal (𝓞 K)) :
    wt s I ^ 2 ≤ wt t I := by
  have : wt s I ^ 2 = wt (2 * s) I := by
    rw [wt, wt, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [this]; exact wt_anti ht h I

/-! ### The Dedekind zeta function as a real series -/

variable (K) in
/-- The number of ideals of norm `n`. -/
def cnt (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem term_cnt {s : ℝ} (hs : 0 < s) (n : ℕ) :
    LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s n =
      ((cnt K n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero' (by exact_mod_cast hs.ne'), Complex.ofReal_mul,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
    div_eq_mul_inv, cnt]
  simp

theorem sum_wt_fiber (s : ℝ) (n : ℕ) :
    ∑ I ∈ (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset, wt s I =
      cnt K n * (n : ℝ) ^ (-s) := by
  rw [Finset.sum_congr rfl (g := fun _ => (n : ℝ) ^ (-s)) fun I hI => by
    rw [Set.Finite.mem_toFinset] at hI; rw [wt, show absNorm I = n from hI]]
  rw [Finset.sum_const, nsmul_eq_mul, cnt, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rfl

variable (K) in
/-- Two-sided bounds for finite partial sums of the Dedekind zeta function. -/
theorem zeta_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ s in 𝓝[>] (1 : ℝ),
    (∀ F : Finset (Ideal (𝓞 K)), ∑ I ∈ F, wt s I ≤ C / (s - 1)) ∧
    ∃ F : Finset (Ideal (𝓞 K)), c / (s - 1) ≤ ∑ I ∈ F, wt s I := by
  classical
  set κ := dedekindZeta_residue K
  have hκ : 0 < κ := dedekindZeta_residue_pos K
  refine ⟨κ / 4, 2 * κ, by positivity, by positivity, ?_⟩
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [Complex.ofReal_re] at h
  filter_upwards [self_mem_nhdsWithin, h.eventually (Ioo_mem_nhds (half_lt_self hκ)
    (lt_two_mul_self hκ))] with s (hs : 1 < s) ⟨h1, h2⟩
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  set f : ℕ → ℝ := fun n => cnt K n * (n : ℝ) ^ (-s)
  have hf : ∀ n, 0 ≤ f n := fun n => by simp only [f, cnt]; positivity
  have hz : dedekindZeta K s = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr (term_cnt hs0)
  simp only [Function.comp, hz] at h1 h2
  rw [show ((s : ℂ) - 1) * ((∑' n, f n : ℝ) : ℂ) = (((s - 1) * ∑' n, f n : ℝ) : ℂ) by simp,
    Complex.ofReal_re] at h1 h2
  have hsum : Summable f := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn, mul_zero] at h1; linarith
  refine ⟨fun F => ?_, ?_⟩
  · rw [le_div_iff₀' hs1]
    refine le_trans ?_ h2.le
    gcongr
    rw [← Finset.sum_fiberwise_of_maps_to (g := absNorm) (t := F.image absNorm)
      fun I hI => Finset.mem_image_of_mem _ hI]
    refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hsum.sum_le_tsum _ fun n _ => hf n)
    simp only [f, ← sum_wt_fiber]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => by
      simpa using (Finset.mem_filter.1 hI).2) fun _ _ _ => wt_nonneg _ _
  · have hlt : κ / 4 / (s - 1) < ∑' n, f n := by rw [div_lt_iff₀' hs1]; linarith
    obtain ⟨T, hT⟩ := (hsum.hasSum.eventually (lt_mem_nhds hlt)).exists
    refine ⟨T.biUnion fun n =>
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).toFinset, hT.le.trans_eq ?_⟩
    rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun n _ => (sum_wt_fiber s n).symm
    · intro m _ n _ hmn
      exact Finset.disjoint_left.2 fun I h1 h2 => hmn (by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2; exact h1.symm.trans h2)

/-! ### Squarefree decomposition -/

/-- The product of a finite set of primes. -/
def prodP (A : Finset (Prime' K)) : Ideal (𝓞 K) := ∏ v ∈ A, v.asIdeal

theorem dvd_prodP {v : Prime' K} {A : Finset (Prime' K)} : v.asIdeal ∣ prodP A ↔ v ∈ A := by
  refine ⟨fun h => ?_, fun h => Finset.dvd_prod_of_mem _ h⟩
  obtain ⟨w, hw, hd⟩ := (Prime.dvd_finsetProd_iff v.prime _).1 h
  rwa [HeightOneSpectrum.ext (associated_iff_eq.1 (v.irreducible.associated_of_dvd
    w.irreducible hd))]

theorem prodP_injective : Function.Injective (prodP (K := K)) := fun A B h =>
  Finset.ext fun v => by rw [← dvd_prodP, ← dvd_prodP, h]

theorem prod_one_add (s : ℝ) (F : Finset (Prime' K)) :
    ∏ v ∈ F, (1 + wt s v.asIdeal) = ∑ A ∈ F.powerset, wt s (prodP A) := by
  rw [Finset.prod_one_add]; simp only [prodP, wt_prod]

theorem exists_decomp (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ (A : Finset (Prime' K)) (J : Ideal (𝓞 K)), I = prodP A * (J * J) := by
  classical
  induction I using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hI
  | unit u hu => exact ⟨∅, 1, by simpa [prodP] using hu⟩
  | mul z p hz hp ih =>
    obtain ⟨A, J, rfl⟩ := ih hz
    let v : Prime' K := ⟨p, Ideal.isPrime_of_prime hp.prime, hp.ne_zero⟩
    by_cases hv : v ∈ A
    · refine ⟨A.erase v, p * J, ?_⟩
      rw [prodP, prodP, ← Finset.mul_prod_erase A _ hv]
      change p * (p * _ * _) = _
      ring
    · refine ⟨insert v A, J, ?_⟩
      rw [prodP, prodP, Finset.prod_insert hv, mul_assoc]

/-! ### Logarithms -/

theorem log_one_add_bounds {y : ℝ} (hy : -(1 / 2) ≤ y) :
    y - 2 * y ^ 2 ≤ Real.log (1 + y) ∧ Real.log (1 + y) ≤ y := by
  have h : 0 < 1 + y := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h]⟩
  have h1 := Real.one_sub_inv_le_log_of_pos h
  have h2 : y - 2 * y ^ 2 ≤ 1 - (1 + y)⁻¹ := by
    rw [show 1 - (1 + y)⁻¹ = y / (1 + y) by field_simp; ring, le_div_iff₀ h]
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 + 2 * y)]
  linarith

/-- `log (1/(s-1))`. -/
def lam (s : ℝ) : ℝ := -Real.log (s - 1)

theorem tendsto_lam : Tendsto lam (𝓝[>] 1) atTop := by
  have : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).sub_const 1).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s (hs : 1 < s) => sub_pos.2 hs⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp this)

variable (K) in
/-- The prime zeta sum is `log (1/(s-1)) + O(1)`. -/
theorem prime_sum_bounds : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝[>] (1 : ℝ),
    (∀ F : Finset (Prime' K), ∑ v ∈ F, wt s v.asIdeal ≤ lam s + M) ∧
    (∀ F : Finset (Prime' K), ∑ v ∈ F, wt s v.asIdeal ^ 2 ≤ M) ∧
    ∃ F : Finset (Prime' K), lam s - M ≤ ∑ v ∈ F, wt s v.asIdeal := by
  classical
  obtain ⟨c, C, hc, hC, hb⟩ := zeta_bounds K
  obtain ⟨t, ⟨htC, -⟩, (ht : 1 < t ∧ t < 2)⟩ := (hb.and (Ioo_mem_nhdsGT one_lt_two)).exists
  set D := C / (t - 1)
  have hD : 0 < D := div_pos hC (by linarith)
  refine ⟨|Real.log C| + |Real.log (c / D)| + 2 * D, by positivity, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with s ⟨hup, F, hF⟩ (hs : 1 < s)
  have hs1 : 0 < s - 1 := by linarith
  have hsq : ∀ G : Finset (Ideal (𝓞 K)), ∑ I ∈ G, wt s I ^ 2 ≤ D := fun G =>
    (Finset.sum_le_sum fun I _ => wt_sq_le (by linarith) (by linarith) I).trans (htC G)
  have hsqP : ∀ G : Finset (Prime' K), ∑ v ∈ G, wt s v.asIdeal ^ 2 ≤ D := fun G => by
    have := hsq (G.image HeightOneSpectrum.asIdeal)
    rwa [Finset.sum_image fun _ _ _ _ h => HeightOneSpectrum.ext h] at this
  have hlog : ∀ G : Finset (Prime' K), ∑ v ∈ G, wt s v.asIdeal - 2 * D ≤
      Real.log (∏ v ∈ G, (1 + wt s v.asIdeal)) ∧
      Real.log (∏ v ∈ G, (1 + wt s v.asIdeal)) ≤ ∑ v ∈ G, wt s v.asIdeal := fun G => by
    rw [Real.log_prod fun v _ => by have := wt_nonneg s v.asIdeal; positivity]
    have hb' := fun v : Prime' K => log_one_add_bounds (y := wt s v.asIdeal)
      (by linarith [wt_nonneg s v.asIdeal])
    refine ⟨?_, Finset.sum_le_sum fun v _ => (hb' v).2⟩
    have := Finset.sum_le_sum (s := G) fun v _ => (hb' v).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    linarith [hsqP G]
  refine ⟨fun G => ?_, fun G => ?_, ?_⟩
  · have hpos : 0 < ∏ v ∈ G, (1 + wt s v.asIdeal) :=
      Finset.prod_pos fun v _ => by have := wt_nonneg s v.asIdeal; positivity
    have h1 : ∏ v ∈ G, (1 + wt s v.asIdeal) ≤ C / (s - 1) := by
      have := hup (G.powerset.image prodP)
      rwa [Finset.sum_image fun _ _ _ _ h => prodP_injective h, ← prod_one_add] at this
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_div hC.ne' hs1.ne'] at h2
    unfold lam
    linarith [(hlog G).1, le_abs_self (Real.log C), abs_nonneg (Real.log (c / D))]
  · linarith [hsqP G, abs_nonneg (Real.log C), abs_nonneg (Real.log (c / D))]
  · choose! A J hAJ using fun (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) => exists_decomp I hI
    let G := F.biUnion A
    refine ⟨G, ?_⟩
    have h1 : ∑ I ∈ F, wt s I ≤ (∏ v ∈ G, (1 + wt s v.asIdeal)) * D := by
      calc ∑ I ∈ F, wt s I ≤ ∑ I ∈ F.erase ⊥, wt s I := by
            rw [Finset.sum_erase _ (by rw [wt, absNorm_bot, Nat.cast_zero, Real.zero_rpow (by linarith)])]
        _ ≤ ∑ p ∈ (F.erase ⊥).image fun I => (A I, J I), wt s (prodP p.1) * wt s p.2 ^ 2 := by
            rw [Finset.sum_image]
            · refine le_of_eq (Finset.sum_congr rfl fun I hI => ?_)
              conv_lhs => rw [hAJ I (Finset.ne_of_mem_erase hI)]
              rw [wt_mul, wt_mul, sq]
            · intro I hI I' hI' h
              simp only [Prod.mk.injEq] at h
              rw [hAJ I (Finset.ne_of_mem_erase hI), hAJ I' (Finset.ne_of_mem_erase hI'), h.1, h.2]
        _ ≤ ∑ p ∈ G.powerset ×ˢ F.image J, wt s (prodP p.1) * wt s p.2 ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
              mul_nonneg (wt_nonneg _ _) (sq_nonneg (wt s p.2))
            obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hp
            have hI := Finset.mem_of_mem_erase hI
            exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.subset_biUnion_of_mem A hI),
              Finset.mem_image_of_mem J hI⟩
        _ = (∏ v ∈ G, (1 + wt s v.asIdeal)) * ∑ I ∈ F.image J, wt s I ^ 2 := by
            rw [prod_one_add, Finset.sum_mul_sum, Finset.sum_product]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsq _)
            (Finset.prod_nonneg fun v _ => by have := wt_nonneg s v.asIdeal; positivity)
    have h2 : c / D / (s - 1) ≤ ∏ v ∈ G, (1 + wt s v.asIdeal) := by
      rw [div_right_comm, div_le_iff₀ hD]; exact hF.trans h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_div (by positivity) hs1.ne'] at h3
    unfold lam
    linarith [(hlog G).2, neg_abs_le (Real.log (c / D)), abs_nonneg (Real.log C)]

end

end GapTheory.QF.Detect
