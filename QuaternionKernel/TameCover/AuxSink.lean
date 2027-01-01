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

public import QuaternionKernel.Inputs.Defs
public import Mathlib

/-!
# Auxiliary sinks

Over a number field with a real place, infinitely many good places have `q ∤ N v - 1` for
an odd prime `q`: an integer `α ≡ 1 mod q M` with negative norm has a prime factor of that
kind outside `M`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace TameCover

open NumberField InfinitePlace IsDedekindDomain
open QuaternionKernel (Place resCard)
open Inputs (Good AuxSink)

variable {k : Type} [Field k] [NumberField k]

open Classical in
/-- The product of the conjugates of `x` over one infinite place. -/
theorem prod_fiber (w : InfinitePlace k) (x : k) :
    ∏ φ ∈ Finset.univ.filter (fun φ : k →+* ℂ => mk φ = w), φ x =
      if w.IsReal then w.embedding x else ((w x ^ 2 : ℝ) : ℂ) := by
  have hf : Finset.univ.filter (fun φ : k →+* ℂ => mk φ = w) =
      {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    conv_lhs => rw [← mk_embedding w, eq_comm, mk_eq_iff]
    exact or_congr eq_comm eq_comm
  rw [hf]
  split_ifs with hw
  · rw [conjugate_embedding_eq_of_isReal hw]; simp
  · have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun h =>
      hw (isReal_iff.2 (ComplexEmbedding.isReal_iff.1 h.symm))
    rw [Finset.prod_pair hne, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_embedding_eq]

open Classical in
/-- An element negative at exactly one real place has negative norm. -/
theorem norm_neg {w₀ : InfinitePlace k} (hw₀ : w₀.IsReal) {x : k} (hx : x ≠ 0)
    (h₀ : embedding_of_isReal hw₀ x < 0)
    (h : ∀ (w : InfinitePlace k) (hw : w.IsReal), w ≠ w₀ → 0 < embedding_of_isReal hw x) :
    _root_.Algebra.norm ℚ x < 0 := by
  have e : ((_root_.Algebra.norm ℚ x : ℚ) : ℂ) = ∏ φ : k →+* ℂ, φ x := by
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom k ℂ) _ (fun τ => τ x)
      fun σ => by simp [RingHom.equivRatAlgHom_apply], ← _root_.Algebra.norm_eq_prod_embeddings]
    rfl
  rw [← Finset.prod_fiberwise Finset.univ mk (fun φ => φ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀), prod_fiber, ite_eq_left hw₀,
    ← embedding_of_isReal_apply hw₀] at e
  have e2 : ∏ w ∈ Finset.univ.erase w₀,
      ∏ φ ∈ Finset.univ.filter (fun φ : k →+* ℂ => mk φ = w), φ x =
      ((∏ w ∈ Finset.univ.erase w₀, w x ^ w.mult : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [prod_fiber]
    split_ifs with hr
    · rw [hr.mult_eq_one, pow_one, ← norm_embedding_of_isReal hr,
        Real.norm_of_nonneg (h w hr (Finset.ne_of_mem_erase hw)).le,
        embedding_of_isReal_apply]
    · rw [(not_isReal_iff_isComplex.1 hr).mult_eq_two]
  rw [e2, ← Complex.ofReal_mul, ← Complex.ofReal_ratCast, Complex.ofReal_inj] at e
  have : ((_root_.Algebra.norm ℚ x : ℚ) : ℝ) < 0 := by
    rw [e]
    exact mul_neg_of_neg_of_pos h₀ (Finset.prod_pos fun w _ =>
      pow_pos (pos_iff.2 hx) _)
  exact_mod_cast this

/-- An element close to `-1` at `w₀` and close to `1` at the other infinite places. -/
theorem exists_one_neg (w₀ : InfinitePlace k) :
    ∃ y : k, w₀ (y + 1) < 1 / 2 ∧ ∀ w, w ≠ w₀ → w (y - 1) < 1 / 2 := by
  classical
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (denseRange_algebraMap_pi k)
    (fun v => WithAbs.toAbs v.1 (if v = w₀ then -1 else 1)) (1 / 2) (by norm_num)
  have key : ∀ v : InfinitePlace k, v (y - if v = w₀ then -1 else 1) < 1 / 2 := fun v => by
    have h := (dist_pi_lt_iff (by norm_num)).mp hy v
    rw [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at h
    rw [coe_apply, AbsoluteValue.map_sub]
    exact h
  refine ⟨y, by simpa using key w₀, fun w hw => by simpa [hw] using key w⟩

/-- A natural denominator. -/
theorem exists_natDen (y : k) : ∃ (D : ℕ) (b : 𝓞 k), 0 < D ∧ (b : k) = D * y := by
  obtain ⟨m, hm, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2
    (_root_.Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
  rw [zsmul_eq_mul] at h
  refine ⟨m.natAbs, ?_⟩
  rcases Int.natAbs_eq m with e | e
  · refine ⟨⟨_, h⟩, Int.natAbs_pos.2 hm, ?_⟩
    change (m : k) * y = _
    conv_lhs => rw [e]
    simp
  · refine ⟨-⟨_, h⟩, Int.natAbs_pos.2 hm, ?_⟩
    change -((m : k) * y) = _
    conv_lhs => rw [e]
    simp

/-- The norm of `1 + q b` is `1` modulo `q`. -/
theorem dvd_norm_sub_one (q : ℕ) (b : 𝓞 k) :
    (q : ℤ) ∣ _root_.Algebra.norm ℤ (1 + (q : 𝓞 k) * b) - 1 := by
  classical
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, _root_.Algebra.norm_eq_matrix_det (RingOfIntegers.basis k)]
  have := RingHom.map_det (Int.castRingHom (ZMod q))
    (_root_.Algebra.leftMulMatrix (RingOfIntegers.basis k) (1 + (q : 𝓞 k) * b))
  rw [Int.cast_sub, Int.cast_one, ← eq_intCast (Int.castRingHom (ZMod q)), this]
  simp [map_add, map_mul, map_natCast, map_one]

/-- If every prime factor of `I` has norm `1` modulo `q`, so does `I`. -/
theorem absNorm_cast_eq_one {q : ℕ} (I : Ideal (𝓞 k)) (hI : I ≠ ⊥)
    (h : ∀ v : Place k, I ≤ v.asIdeal → (resCard v : ZMod q) = 1) :
    (Ideal.absNorm I : ZMod q) = 1 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx => rw [Ideal.isUnit_iff.1 hx, Ideal.absNorm_top, Nat.cast_one]
  | h₃ x p hx hp ih =>
    rw [map_mul, Nat.cast_mul, ih hx fun v hv => h v (le_trans Ideal.mul_le_right hv), mul_one]
    exact h ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ Ideal.mul_le_left

theorem absNorm_pos' (v : Place k) : 0 < resCard v :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)

/-- An integer `≡ 1 mod M` of negative norm. -/
theorem exists_neg_norm {w₀ : InfinitePlace k} (hw₀ : w₀.IsReal) {M : ℕ} (hM : 0 < M) :
    ∃ b : 𝓞 k, _root_.Algebra.norm ℤ (1 + (M : 𝓞 k) * b) < 0 := by
  obtain ⟨y, hy0, hy⟩ := exists_one_neg w₀
  obtain ⟨D, b, hD, hb⟩ := exists_natDen y
  refine ⟨4 * b, ?_⟩
  set L : ℝ := ((M * 4 * D : ℕ) : ℝ) with hL
  have hL4 : 4 ≤ L := by
    rw [hL]; exact_mod_cast (show 4 ≤ M * 4 * D by nlinarith)
  have e : ∀ (w : InfinitePlace k) (hw : w.IsReal),
      embedding_of_isReal hw ((1 + (M : 𝓞 k) * (4 * b) : 𝓞 k) : k) =
        1 + L * embedding_of_isReal hw y := fun w hw => by
    have : ((1 + (M : 𝓞 k) * (4 * b) : 𝓞 k) : k) = 1 + ((M * 4 * D : ℕ) : k) * y := by
      push_cast
      change 1 + (M : k) * (4 * (b : k)) = _
      rw [hb]; ring
    rw [this, map_add, map_one, map_mul, map_natCast]
  have h0 : embedding_of_isReal hw₀ ((1 + (M : 𝓞 k) * (4 * b) : 𝓞 k) : k) < 0 := by
    rw [← norm_embedding_of_isReal hw₀, map_add, map_one, Real.norm_eq_abs, abs_lt] at hy0
    rw [e]; nlinarith
  have := norm_neg hw₀ (fun h => by rw [h, map_zero] at h0; exact lt_irrefl _ h0) h0
    fun w hw hne => by
      have := hy w hne
      rw [← norm_embedding_of_isReal hw, map_sub, map_one, Real.norm_eq_abs, abs_lt] at this
      rw [e]; nlinarith
  rw [← _root_.Algebra.coe_norm_int] at this
  exact_mod_cast this

/-- **Auxiliary sinks.** -/
theorem auxSink : AuxSink k := by
  rintro q hq hq2 ⟨w₀, hw₀⟩ hfin
  have := Fact.mk hq
  set E := hfin.toFinset
  set M : ℕ := 12 * ∏ v ∈ E, resCard v with hMdef
  have hM : 0 < M := Nat.mul_pos (by norm_num) (Finset.prod_pos fun v _ => absNorm_pos' v)
  obtain ⟨b, hb⟩ := exists_neg_norm hw₀ (Nat.mul_pos hq.pos hM)
  set α : 𝓞 k := 1 + ((q * M : ℕ) : 𝓞 k) * b with hα
  have hα0 : α ≠ 0 := fun h => by rw [h, _root_.Algebra.norm_zero] at hb; exact lt_irrefl _ hb
  have h1 : (Ideal.absNorm (Ideal.span {α}) : ZMod q) = 1 := by
    refine absNorm_cast_eq_one _ (mt Ideal.span_singleton_eq_bot.1 hα0) fun v hv => ?_
    have hαv : α ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).1 hv
    have hnot : ∀ m : ℕ, m ∣ q * M → (m : 𝓞 k) ∉ v.asIdeal := fun m hm hmv => by
      have : ((q * M : ℕ) : 𝓞 k) ∈ v.asIdeal :=
        Ideal.mem_of_dvd _ (Nat.cast_dvd_cast hm) hmv
      have h2 : (1 : 𝓞 k) ∈ v.asIdeal := by
        have := v.asIdeal.sub_mem hαv (v.asIdeal.mul_mem_right b this)
        rwa [hα, add_sub_cancel_right] at this
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
    have h12 : ∀ m : ℕ, m ∣ 12 → (m : 𝓞 k) ∉ v.asIdeal := fun m hm =>
      hnot m (hm.trans ((Dvd.intro _ rfl).trans (Dvd.intro_left _ rfl)))
    have hgood : Good q v := by
      refine ⟨by exact_mod_cast h12 2 (by norm_num), hnot q (Dvd.intro _ rfl), ?_⟩
      by_contra hlt
      have hpos := absNorm_pos' v
      have hne1 : resCard v ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 v.isPrime.ne_top
      have : resCard v ∣ 12 := by
        have : resCard v < 5 := not_le.1 hlt
        interval_cases resCard v <;> simp_all
      exact h12 _ this (Ideal.absNorm_mem _)
    have hdvd : q ∣ resCard v - 1 := by
      by_contra hd
      exact hnot _ ((Finset.dvd_prod_of_mem resCard (hfin.mem_toFinset.2 ⟨hgood, hd⟩)).trans
        ((Dvd.intro_left _ rfl).trans (Dvd.intro_left _ rfl))) (Ideal.absNorm_mem _)
    rw [← Nat.sub_add_cancel (absNorm_pos' v), Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd, zero_add, Nat.cast_one]
  rw [Ideal.absNorm_span_singleton] at h1
  have h2 : ((_root_.Algebra.norm ℤ α : ℤ) : ZMod q) = 1 := by
    have := dvd_norm_sub_one q ((M : 𝓞 k) * b)
    rw [← mul_assoc, ← Nat.cast_mul, ← hα, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      Int.cast_one, sub_eq_zero] at this
    exact this
  have h3 : (((_root_.Algebra.norm ℤ α).natAbs : ℕ) : ℤ) = -_root_.Algebra.norm ℤ α :=
    Int.ofNat_natAbs_of_nonpos hb.le
  rw [← Int.cast_natCast, h3, Int.cast_neg, h2, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h1
  have h4 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h1
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff _ _).1 h4))

end TameCover

end
