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

public import ThinPart.Quaternion.Detect.Res

@[expose] public section

set_option linter.all false

/-!
# Splitting of primes in quadratic extensions

For a nonsquare `b ∈ 𝓞 K`, the sums `∑_v χ_v(b) N(v)^{-s}` stay bounded as `s → 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace GapTheory.QF.Detect

open NumberField Ideal IsDedekindDomain Filter Topology

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K]

section Ext

variable (L : Type) [Field L] [NumberField L] [Algebra K L]

/-- The primes of `L` above `v`. -/
def above (v : Prime' K) : Finset (Prime' L) :=
  (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)))
    (fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).1 h))).toFinset

variable {L}

theorem mem_above {v : Prime' K} {w : Prime' L} :
    w ∈ above L v ↔ w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) :=
  Set.Finite.mem_toFinset _

theorem liesOver_of_mem_above {v : Prime' K} {w : Prime' L} (h : w ∈ above L v) :
    w.asIdeal.LiesOver v.asIdeal :=
  (Ideal.liesOver_iff_dvd_map w.isPrime.ne_top).2 (mem_above.1 h)

theorem mem_above_iff {v : Prime' K} {w : Prime' L} :
    w ∈ above L v ↔ w.under (𝓞 K) = v := by
  rw [mem_above, ← Ideal.liesOver_iff_dvd_map w.isPrime.ne_top, Ideal.liesOver_iff,
    HeightOneSpectrum.ext_iff, eq_comm]
  rfl

theorem alg_mem_iff {v : Prime' K} {w : Prime' L} (h : w ∈ above L v) (x : 𝓞 K) :
    algebraMap (𝓞 K) (𝓞 L) x ∈ w.asIdeal ↔ x ∈ v.asIdeal := by
  rw [← mem_above_iff.1 h]; rfl

theorem exists_mem_above (v : Prime' K) : ∃ w, w ∈ above L v := by
  obtain ⟨Q, hQ, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩,
    mem_above.2 ((Ideal.liesOver_iff_dvd_map hQ.ne_top).1 h)⟩

theorem absNorm_ext (hL : Module.finrank K L = 2) (v : Prime' K) :
    absNorm (v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L))) = absNorm v.asIdeal ^ 2 := by
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, hL]

theorem absNorm_above {v : Prime' K} {w : Prime' L} (h : w ∈ above L v) :
    ∃ f, 0 < f ∧ absNorm w.asIdeal = absNorm v.asIdeal ^ f := by
  have := liesOver_of_mem_above h
  exact ⟨_, w.asIdeal.inertiaDeg_pos (𝓞 K), (Ideal.absNorm_pow_inertiaDeg v.asIdeal _).symm⟩

theorem le_absNorm_above {v : Prime' K} {w : Prime' L} (h : w ∈ above L v) :
    absNorm v.asIdeal ≤ absNorm w.asIdeal := by
  obtain ⟨f, hf, e⟩ := absNorm_above h
  rw [e]; exact Nat.le_self_pow hf.ne' _

theorem eq_of_dvd_of_absNorm {I J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (h : I ∣ J)
    (hN : absNorm J ≤ absNorm I) : I = J := by
  obtain ⟨J', rfl⟩ := h
  have hI : 0 < absNorm I := Nat.pos_of_ne_zero fun h => hJ (by
    rw [absNorm_eq_zero_iff.1 h]; simp)
  rw [map_mul] at hN
  have : absNorm J' = 1 := by
    have : absNorm J' ≠ 0 := fun h => hJ (by rw [absNorm_eq_zero_iff.1 h]; simp)
    have : absNorm J' ≤ 1 := Nat.le_of_mul_le_mul_left (by rwa [mul_one]) hI
    omega
  rw [absNorm_eq_one_iff.1 this]; simp

theorem ext_ne_bot (v : Prime' K) : v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ :=
  fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).1 h)

/-- Two distinct primes above `v` in a quadratic extension. -/
theorem above_eq_pair (hL : Module.finrank K L = 2) {v : Prime' K} {w w' : Prime' L}
    (h : w ∈ above L v) (h' : w' ∈ above L v) (hne : w ≠ w') :
    above L v = {w, w'} ∧ absNorm w.asIdeal = absNorm v.asIdeal ∧
      absNorm w'.asIdeal = absNorm v.asIdeal := by
  have hd : w.asIdeal * w'.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) :=
    Ideal.dvd_iff_le.2 (by
      rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_of_isMaximal fun e =>
        hne (HeightOneSpectrum.ext e))]
      exact le_inf (Ideal.dvd_iff_le.1 (mem_above.1 h)) (Ideal.dvd_iff_le.1 (mem_above.1 h')))
  have h1 := le_absNorm_above h
  have h2 := le_absNorm_above h'
  have hN := absNorm_ext hL v
  have e := eq_of_dvd_of_absNorm (ext_ne_bot v) hd (by rw [hN, map_mul, sq]; gcongr)
  rw [← e, map_mul, sq] at hN
  have hq := two_le_absNorm v
  refine ⟨?_, by nlinarith, by nlinarith⟩
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hu => ?_, by rintro (rfl | rfl) <;> assumption⟩
  rw [mem_above, ← e] at hu
  have key : ∀ w : Prime' L, u.asIdeal ∣ w.asIdeal → u = w := fun w hd =>
    HeightOneSpectrum.ext (associated_iff_eq.1 (u.irreducible.associated_of_dvd w.irreducible hd))
  exact (u.prime.dvd_mul.1 hu).imp (key w) (key w')

theorem resSq_of_absNorm_eq {b : 𝓞 K} {θ : 𝓞 L} (hθ : θ * θ = algebraMap (𝓞 K) (𝓞 L) b)
    {v : Prime' K} {w : Prime' L} (h : w ∈ above L v)
    (hN : absNorm w.asIdeal = absNorm v.asIdeal) : ResSq v b := by
  have := liesOver_of_mem_above h
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let f := Ideal.quotientMap w.asIdeal (algebraMap (𝓞 K) (𝓞 L))
    (Ideal.map_le_iff_le_comap.1 (Ideal.dvd_iff_le.1 (mem_above.1 h)))
  have hinj : Function.Injective f := Ideal.quotientMap_injective' (fun x hx =>
    (alg_mem_iff h x).1 hx)
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [← absNorm_eq_natCard, ← absNorm_eq_natCard, hN])
  obtain ⟨y, hy⟩ := hbij.2 (Ideal.Quotient.mk _ θ)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hy
  refine ⟨x, (alg_mem_iff h _).1 ?_⟩
  rw [map_sub, map_mul, ← hθ]
  convert w.asIdeal.mul_mem_right (algebraMap (𝓞 K) (𝓞 L) x + θ) hy using 1
  ring

/-- The total weight of the primes above a good prime. -/
theorem sum_above (hL : Module.finrank K L = 2) {b : 𝓞 K} {θ : 𝓞 L}
    (hθ : θ * θ = algebraMap (𝓞 K) (𝓞 L) b) (σ : 𝓞 L →+* 𝓞 L) (hσ : Function.Surjective σ)
    (hσθ : σ θ = -θ) (hσK : ∀ x : 𝓞 K, σ (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap _ _ x)
    (s : ℝ) {v : Prime' K} (hv : Good v b) :
    0 ≤ ∑ w ∈ above L v, wt s w.asIdeal - (1 + chi v b) * wt s v.asIdeal ∧
      ∑ w ∈ above L v, wt s w.asIdeal - (1 + chi v b) * wt s v.asIdeal ≤
        wt s v.asIdeal ^ 2 := by
  obtain ⟨w, hw⟩ := exists_mem_above (L := L) v
  have h0 := sq_nonneg (wt s v.asIdeal)
  by_cases hr : ResSq v b
  · rw [chi, ite_eq_left hr]
    obtain ⟨r, hr⟩ := hr
    set R := algebraMap (𝓞 K) (𝓞 L) r
    have hprod : (θ - R) * (θ + R) ∈ w.asIdeal := by
      have : (θ - R) * (θ + R) = -algebraMap (𝓞 K) (𝓞 L) (r * r - b) := by
        rw [map_sub, map_mul, ← hθ]; ring
      rw [this]; exact w.asIdeal.neg_mem_iff.2 ((alg_mem_iff hw _).2 hr)
    let w' : Prime' L := w.comap σ hσ
    have hw' : w' ∈ above L v := mem_above_iff.2 (HeightOneSpectrum.ext (Ideal.ext fun x => by
      change σ _ ∈ w.asIdeal ↔ _
      rw [hσK, alg_mem_iff hw]))
    have hne : w ≠ w' := by
      intro e
      have hboth : θ - R ∈ w.asIdeal ∧ θ + R ∈ w.asIdeal := by
        have m1 : θ - R ∈ w'.asIdeal ↔ θ + R ∈ w.asIdeal := by
          change σ _ ∈ w.asIdeal ↔ _
          rw [map_sub, hσθ, hσK, show -θ - R = -(θ + R) by ring, Ideal.neg_mem_iff]
        have m2 : θ + R ∈ w'.asIdeal ↔ θ - R ∈ w.asIdeal := by
          change σ _ ∈ w.asIdeal ↔ _
          rw [map_add, hσθ, hσK, show -θ + R = -(θ - R) by ring, Ideal.neg_mem_iff]
        rw [← e] at m1 m2
        rcases w.isPrime.mem_or_mem hprod with h | h
        · exact ⟨h, m1.1 h⟩
        · exact ⟨m2.1 h, h⟩
      have h2 : algebraMap (𝓞 K) (𝓞 L) (2 * 2 * b) ∈ w.asIdeal := by
        convert w.asIdeal.mul_mem_right ((θ + R) + (θ - R))
          (w.asIdeal.add_mem hboth.2 hboth.1) using 1
        rw [map_mul, map_mul, map_ofNat, ← hθ]; ring
      rw [alg_mem_iff hw] at h2
      rcases v.isPrime.mem_or_mem h2 with h | h
      · exact hv.1 ((v.isPrime.mem_or_mem h).elim id id)
      · exact hv.2 h
    obtain ⟨e, e1, e2⟩ := above_eq_pair hL hw hw' hne
    rw [e, Finset.sum_pair hne, wt, wt, e1, e2, ← wt]
    constructor <;> linarith
  · rw [chi, ite_eq_right hr]
    obtain ⟨f, hf, e⟩ := absNorm_above hw
    have hf1 : f ≠ 1 := fun h => hr (resSq_of_absNorm_eq hθ hw (by rw [e, h, pow_one]))
    have hN := absNorm_ext hL v
    have hq := two_le_absNorm v
    have e' := eq_of_dvd_of_absNorm (ext_ne_bot v) (mem_above.1 hw)
      (by rw [hN, e]; exact Nat.pow_le_pow_right (by omega) (by omega))
    have hs1 : above L v = {w} := by
      ext u
      rw [Finset.mem_singleton]
      refine ⟨fun hu => ?_, fun h => h ▸ hw⟩
      rw [mem_above, ← e'] at hu
      exact HeightOneSpectrum.ext (associated_iff_eq.1
        (u.irreducible.associated_of_dvd w.irreducible hu))
    rw [← e'] at hN
    rw [hs1, Finset.sum_singleton, wt, hN, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
      mul_comm, Real.rpow_mul_natCast (by positivity), ← wt]
    constructor <;> linarith

theorem sum_above_le (hL : Module.finrank K L = 2) {s : ℝ} (hs : 0 ≤ s) (v : Prime' K) :
    0 ≤ ∑ w ∈ above L v, wt s w.asIdeal ∧ ∑ w ∈ above L v, wt s w.asIdeal ≤ 2 := by
  refine ⟨Finset.sum_nonneg fun _ _ => wt_nonneg _ _, ?_⟩
  have hle : ∀ w : Prime' L, wt s w.asIdeal ≤ 1 := fun w =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (two_le_absNorm w).trans' one_le_two)
      (by linarith)
  obtain ⟨w, hw⟩ := exists_mem_above (L := L) v
  by_cases h : ∃ w' ∈ above L v, w ≠ w'
  · obtain ⟨w', hw', hne⟩ := h
    rw [(above_eq_pair hL hw hw' hne).1, Finset.sum_pair hne]
    linarith [hle w, hle w']
  · push Not at h
    rw [show above L v = {w} from Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun u hu => (h u hu).symm⟩,
      Finset.sum_singleton]
    linarith [hle w]

include L in
theorem bounded_chi_aux (hL : Module.finrank K L = 2) {b : 𝓞 K} (hb : b ≠ 0) {θ : 𝓞 L}
    (hθ : θ * θ = algebraMap (𝓞 K) (𝓞 L) b) (σ : 𝓞 L →+* 𝓞 L) (hσ : Function.Surjective σ)
    (hσθ : σ θ = -θ) (hσK : ∀ x : 𝓞 K, σ (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap _ _ x) :
    Bounded fun v => chi v b := by
  obtain ⟨M, hM, hK⟩ := prime_sum_bounds K
  obtain ⟨M', hM', hL'⟩ := prime_sum_bounds L
  set B := (finite_not_good hb).toFinset
  refine ⟨2 * M + M' + 5 * B.card, ?_⟩
  filter_upwards [hK, hL', self_mem_nhdsWithin] with s ⟨hup, hsq, F₁, hF₁⟩ ⟨hup', _, G, hG⟩
    (hs : 1 < s)
  have hs0 : 0 ≤ s := by linarith
  refine ⟨B ∪ F₁ ∪ G.image (HeightOneSpectrum.under (𝓞 K)), fun F hF => ?_⟩
  rw [Finset.union_subset_iff, Finset.union_subset_iff] at hF
  obtain ⟨⟨hB, hF⟩, hGF⟩ := hF
  set S := ∑ v ∈ F, ∑ w ∈ above L v, wt s w.asIdeal
  have hS : S = ∑ w ∈ F.biUnion (above L), wt s w.asIdeal := by
    simp only [S]
    rw [Finset.sum_biUnion]
    intro v _ v' _ hne
    exact Finset.disjoint_left.2 fun w h h' => hne ((mem_above_iff.1 h).symm.trans
      (mem_above_iff.1 h'))
  have h1 : S ≤ lam s + M' := hS ▸ hup' _
  have h2 : lam s - M' ≤ S := by
    rw [hS]
    refine hG.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
      fun _ _ _ => wt_nonneg _ _)
    exact Finset.mem_biUnion.2 ⟨_, hGF (Finset.mem_image_of_mem _ hw), mem_above_iff.2 rfl⟩
  have h3 : lam s - M ≤ ∑ v ∈ F, wt s v.asIdeal :=
    hF₁.trans (Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => wt_nonneg _ _)
  have h4 := hup F
  have h5 : |S - ∑ v ∈ F, wt s v.asIdeal - ∑ v ∈ F, chi v b * wt s v.asIdeal|
      ≤ M + 5 * B.card := by
    have e : S - ∑ v ∈ F, wt s v.asIdeal - ∑ v ∈ F, chi v b * wt s v.asIdeal =
        ∑ v ∈ F, (∑ w ∈ above L v, wt s w.asIdeal - (1 + chi v b) * wt s v.asIdeal) := by
      simp only [S, add_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ v ∈ F, (wt s v.asIdeal ^ 2 + if v ∈ B then 5 else 0) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : v ∈ B
          · rw [ite_eq_left hv]
            obtain ⟨a1, a2⟩ := sum_above_le hL hs0 v
            have a3 := wt_nonneg s v.asIdeal
            have a4 := wt_le_half hs.le v
            have a5 := sq_nonneg (wt s v.asIdeal)
            rw [abs_le]
            unfold chi; split_ifs <;> constructor <;> linarith
          · rw [ite_eq_right hv, add_zero]
            have hg : Good v b := by simpa [B] using hv
            obtain ⟨a1, a2⟩ := sum_above hL hθ σ hσ hσθ hσK s hg
            rwa [abs_of_nonneg a1]
      _ ≤ M + 5 * B.card := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
            Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hB, nsmul_eq_mul]
          linarith [hsq F]
  rw [abs_le] at h5 ⊢
  constructor <;> linarith

end Ext

instance quadNumberField {a : K} [Fact (¬ IsSquare a)] : NumberField (QuadraticAlgebra K a 0) :=
  NumberField.of_module_finite K _

section Inst

variable (b : 𝓞 K) [Fact (¬ IsSquare (b : K))]

theorem bounded_chi_inst : Bounded fun v => chi v b := by
  have hb0 : b ≠ 0 := by
    rintro rfl; exact (Fact.out : ¬ IsSquare ((0 : 𝓞 K) : K)) ⟨0, by simp⟩
  have hi : IsIntegral ℤ (QuadraticAlgebra.omega : QuadraticAlgebra K (b : K) 0) :=
    isIntegral_trans (A := 𝓞 K) _ (QuadraticAlgebra.isIntegral_omega ⟨b, rfl⟩ ⟨0, by simp⟩)
  let θ : 𝓞 (QuadraticAlgebra K (b : K) 0) := ⟨_, hi⟩
  let σ : 𝓞 (QuadraticAlgebra K (b : K) 0) →+* 𝓞 (QuadraticAlgebra K (b : K) 0) :=
    RingOfIntegers.mapRingHom
      (QuadraticAlgebra.starAlgEquiv (R := K) (a := (b : K)) (b := 0)).toAlgHom.toRingHom
  refine bounded_chi_aux (L := QuadraticAlgebra K (b : K) 0) (θ := θ)
    (QuadraticAlgebra.finrank_eq_two _ _) hb0 ?_ σ
    (fun x => ⟨σ x, RingOfIntegers.ext (star_star (x : QuadraticAlgebra K (b : K) 0))⟩) ?_ ?_
  · refine RingOfIntegers.ext ?_
    change (QuadraticAlgebra.omega : QuadraticAlgebra K (b : K) 0) * QuadraticAlgebra.omega =
      algebraMap K (QuadraticAlgebra K (b : K) 0) b
    rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]; simp
  · refine RingOfIntegers.ext ?_
    change star (QuadraticAlgebra.omega : QuadraticAlgebra K (b : K) 0) =
      -QuadraticAlgebra.omega
    ext <;> simp
  · intro x
    refine RingOfIntegers.ext ?_
    change star (algebraMap K (QuadraticAlgebra K (b : K) 0) x) =
      algebraMap K (QuadraticAlgebra K (b : K) 0) x
    ext <;> simp

end Inst

/-- For a nonsquare `b`, the character sums `∑_v χ_v(b) N(v)^{-s}` are bounded. -/
theorem bounded_chi {b : 𝓞 K} (hb : ¬ IsSquare (b : K)) : Bounded fun v => chi v b :=
  have : Fact (¬ IsSquare (b : K)) := ⟨hb⟩
  bounded_chi_inst b

end

end GapTheory.QF.Detect
