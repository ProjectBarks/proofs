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

public import QuaternionKernel.Defs.Completion
public import QuaternionKernel.Algebra.Api
public import QuaternionKernel.Detect.Select
public import QuaternionKernel.Group.Reduction

/-!
# Instances of the main configurations
-/

@[expose] public section

set_option linter.unusedSectionVars false

open NumberField IsDedekindDomain

namespace QuaternionKernel.Final

noncomputable section

section Build

variable {k : Type} [Field k] [NumberField k] {v : Place k}

open QuaternionKernel.Algebra (emb unif pi val_pi pi_ne_zero Splits nlt_iff nle_iff norm_int_eq_one
  norm_int_lt_iff norm_int_le emb_two)

theorem sq_ne_pi (z : Kv v) : Valued.v z ^ 2 ≠ Valued.v (pi v) := by
  intro h
  rw [val_pi] at h
  by_cases hz : Valued.v z = 0
  · rw [hz, zero_pow two_ne_zero] at h; exact WithZero.exp_ne_zero h.symm
  rw [← WithZero.exp_log hz, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
  simp at h; omega

/-- At an odd place, `(a, π)` ramifies when `a` is a nonsquare unit. -/
theorem not_splits_pi (h2 : ‖(2 : Kv v)‖ = 1) {a : Kv v} (ha : ‖a‖ = 1)
    (hsq : ∀ z : Kv v, z ^ 2 ≠ a) : ¬ Splits a (pi v) := by
  rintro ⟨x, y, h⟩
  have ha' : Valued.v a = 1 := le_antisymm (QuaternionKernel.Algebra.nle_one_iff.1 ha.le)
    (not_lt.1 fun h' => (QuaternionKernel.Algebra.nlt_one_iff.2 h').ne ha)
  have hay : Valued.v (a * y ^ 2) = Valued.v y ^ 2 := by rw [map_mul, ha', one_mul, map_pow]
  have hxx : Valued.v (x ^ 2) = Valued.v x ^ 2 := map_pow _ _ _
  have hval := congrArg (Valued.v : Valuation (Kv v) _) h
  rcases lt_trichotomy (Valued.v x) (Valued.v y) with hlt | heq | hgt
  · rw [Valuation.map_sub_eq_of_lt_right _ (by
      rw [hay, hxx]; exact pow_lt_pow_left₀ hlt zero_le two_ne_zero), hay] at hval
    exact sq_ne_pi y hval
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at heq
      subst heq
      exact pi_ne_zero v (by simpa using h.symm)
    have hy2 : Valued.v y ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hy)
    have hx1 : ‖x / y‖ = 1 := by
      have : Valued.v (x / y) = 1 := by rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hy)]
      exact le_antisymm (QuaternionKernel.Algebra.nle_one_iff.2 this.le)
        (not_lt.1 fun h' => (QuaternionKernel.Algebra.nlt_one_iff.1 h').ne this)
    have e : x ^ 2 - a * y ^ 2 = ((x / y) ^ 2 - a) * y ^ 2 := by field_simp
    have hle : ‖(x / y) ^ 2 - a‖ ≤ 1 :=
      QuaternionKernel.Algebra.nsub_le_of (by rw [norm_pow, hx1, one_pow]) ha.le
    rcases hle.lt_or_eq with hlt | heq'
    · obtain ⟨z, hz⟩ := QuaternionKernel.Algebra.exists_sqrt (c := a) (x₀ := x / y)
        (by rwa [norm_mul, h2, hx1, one_mul, one_pow])
      exact hsq z hz
    · have : Valued.v ((x / y) ^ 2 - a) = 1 := le_antisymm (QuaternionKernel.Algebra.nle_one_iff.1 hle)
        (not_lt.1 fun h' => (QuaternionKernel.Algebra.nlt_one_iff.2 h').ne heq')
      rw [e, map_mul, this, one_mul, map_pow] at hval
      exact sq_ne_pi y hval
  · rw [Valuation.map_sub_eq_of_lt_left _ (by
      rw [hay, hxx]; exact pow_lt_pow_left₀ hgt zero_le two_ne_zero), hxx] at hval
    exact sq_ne_pi x hval

theorem emb_nat (v : Place k) (n : ℕ) : emb v (n : k) = n := map_natCast _ n

/-- A natural number `≡ 1 mod 8` that is a nonsquare modulo an odd place of degree one. -/
theorem exists_nonsq_nat (k : Type) [Field k] [NumberField k] :
    ∃ (v : Place k) (n : ℕ), (2 : 𝓞 k) ∉ v.asIdeal ∧ n % 8 = 1 ∧
      (n : 𝓞 k) ∉ v.asIdeal ∧ ¬ ResSq v n ∧ ResSq v (-1) := by
  obtain ⟨v, hv, hp⟩ := (QuaternionKernel.Detect.cls_deg_one_infinite (K := k) (r := 0) (b := Fin.elim0)
    (ε := Fin.elim0) (fun i => i.elim0) (fun T _ => by rw [Finset.eq_empty_of_isEmpty T]; simp)).nonempty
  have h2 : (2 : 𝓞 k) ∉ v.asIdeal := hv.1
  set p := Ideal.absNorm v.asIdeal
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 k ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard : Fintype.card (𝓞 k ⧸ v.asIdeal) = p := by
    rw [← Nat.card_eq_fintype_card]; exact (Ideal.absNorm_apply _).symm
  let e := ZMod.ringEquivOfPrime (𝓞 k ⧸ v.asIdeal) hp hcard
  have hp2 : p ≠ 2 := by
    rintro h
    have := Ideal.absNorm_mem v.asIdeal
    change ((p : ℕ) : 𝓞 k) ∈ _ at this
    rw [h] at this; exact h2 (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  have hcop : Nat.Coprime 8 p :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  obtain ⟨n, hn8, hnp⟩ := Nat.chineseRemainder hcop 1 c.val
  have hn : ((n : ℕ) : 𝓞 k ⧸ v.asIdeal) = e c := by
    rw [← map_natCast e, (ZMod.natCast_eq_natCast_iff _ _ _).2 hnp, ZMod.natCast_zmod_val]
  have hns : ¬ ResSq v n := by
    change ¬ QuaternionKernel.Detect.ResSq v n
    rw [QuaternionKernel.Detect.resSq_iff, map_natCast, hn]
    rintro ⟨r, hr⟩
    exact hc ⟨e.symm r, by rw [← map_mul, ← hr, RingEquiv.symm_apply_apply]⟩
  exact ⟨v, n, h2, hn8, fun h => hns ⟨0, by simpa using neg_mem h⟩, hns, hv.2.1⟩

theorem not_om_nat (Q : Alg) {n : ℕ} (h : Q.a = n) (w : InfinitePlace Q.k) : ¬ Q.Om w := by
  rintro ⟨-, h1, -⟩
  rw [h, map_natCast, Complex.natCast_re] at h1
  exact absurd h1 (not_lt.2 n.cast_nonneg)

theorem nInf_eq (Q : Alg) (h : ∀ w, ¬ Q.Om w) : Q.nInf = Fintype.card (InfinitePlace Q.k) :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv h)

/-- Over every number field there is a division algebra that splits at every archimedean
place and at every dyadic place. -/
theorem exists_alg (k : Type) [Field k] [NumberField k] :
    ∃ (a b : k) (h : Aniso a b), (∀ w, ¬ (⟨k, a, b, h⟩ : Alg).Om w) ∧
      ∀ w : Place k, (2 : 𝓞 k) ∈ w.asIdeal → ¬ (⟨k, a, b, h⟩ : Alg).Ram w := by
  obtain ⟨v, n, h2, hn8, hn, hns, -⟩ := exists_nonsq_nat k
  have hcast : ((n : 𝓞 k) : k) = n := map_natCast (algebraMap (𝓞 k) k) n
  have ha : (n : k) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hb : (unif v : k) ≠ 0 := fun h => pi_ne_zero v (by rw [pi, h, map_zero])
  have hram : ¬ Splits (emb v (n : k)) (pi v) := by
    rw [← hcast]
    refine not_splits_pi (by rw [← emb_two v]; exact norm_int_eq_one h2)
      (norm_int_eq_one hn) fun z hz => hns ?_
    obtain ⟨y, hy⟩ := (QuaternionKernel.Algebra.isSquare_emb_iff h2 hn).1 ⟨z, hz⟩
    exact ⟨y, by rwa [← sq]⟩
  refine ⟨n, unif v, (QuaternionKernel.Algebra.aniso_iff ha hb).2 fun h =>
    hram (QuaternionKernel.Algebra.splits_map _ h), not_om_nat _ rfl, fun w hw hr => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = 1 + 8 * t := ⟨n / 8, by omega⟩
  have hw2 : ‖(2 : Kv w)‖ < 1 := by rw [← emb_two w]; exact (norm_int_lt_iff w _).2 hw
  obtain ⟨z, hz⟩ := QuaternionKernel.Algebra.exists_sqrt_of_near_one (c := emb w ((1 + 8 * t : ℕ) : k)) (by
    rw [emb_nat, show ((1 + 8 * t : ℕ) : Kv w) - 1 = 2 * t * 4 by push_cast; ring, norm_mul,
      norm_mul]
    refine mul_lt_of_lt_one_left (norm_pos_iff.2 (by norm_num)) ?_
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (by simpa using norm_int_le w (t : 𝓞 k))).trans_lt hw2)
  exact (QuaternionKernel.Algebra.aniso_iff (QuaternionKernel.Algebra.emb_ne_zero w ha)
    (QuaternionKernel.Algebra.emb_ne_zero w hb)).1 hr
    (QuaternionKernel.Algebra.splits_of_sq_left (QuaternionKernel.Algebra.emb_ne_zero w ha) hz)

theorem exists_dyadic (k : Type) [Field k] [NumberField k] :
    ∃ w : Place k, (2 : 𝓞 k) ∈ w.asIdeal := by
  have hne : Ideal.span {((2 : ℕ) : 𝓞 k)} ≠ ⊤ := fun e => by
    have := congrArg Ideal.absNorm e
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top] at this
    have h1 := Nat.le_self_pow (Module.finrank_pos (R := ℤ) (M := 𝓞 k)).ne' 2
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM
    (RingOfIntegers.not_isField k)⟩, by exact_mod_cast hle (Ideal.mem_span_singleton_self _)⟩

end Build

theorem exists_split (Q : Alg) (T : Finset (Place Q.k)) : ∃ v, v ∉ T ∧ ¬ Q.Ram v := by
  classical
  have hR : {v : Place Q.k | Q.Ram v}.Finite := QuaternionKernel.Algebra.finiteRam Q
  obtain ⟨v, hv, -⟩ := QuaternionKernel.Algebra.exists_odd_notMem (T ∪ hR.toFinset)
  exact ⟨v, fun h => hv (Finset.mem_union_left _ h),
    fun h => hv (Finset.mem_union_right _ (hR.mem_toFinset.2 h))⟩

/-- A reduced setup over `k` for an algebra split at every archimedean place. -/
theorem exists_setup_over (k : Type) [Field k] [NumberField k] :
    ∃ Z : Setup, Nonempty (Z.k ≃+* k) ∧ Z.Reduced Z.S ∧ Z.nInf = Fintype.card (InfinitePlace k) ∧
      (Z.HasReal ↔ ∃ w : InfinitePlace k, w.IsReal) ∧ (IsSquare (-1 : k) → IsSquare (-1 : Z.k)) := by
  classical
  obtain ⟨a, b, h, hom, -⟩ := exists_alg k
  let Q : Alg := ⟨k, a, b, h⟩
  obtain ⟨v, -, hv⟩ := exists_split Q ∅
  obtain ⟨w, hw, hw'⟩ := exists_split Q {v}
  have hcard : ({v, w} : Finset (Place k)).card = 2 :=
    Finset.card_pair fun e => hw (by simp [e])
  obtain ⟨S, -, hS⟩ := QuaternionKernel.Group.exists_reduced_subset (Q := Q) (S := {v, w})
    ⟨fun u hu => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hv
      · rw [Finset.mem_singleton.1 hu]; exact hw',
      by rw [hcard]; omega, Or.inl (Finset.insert_nonempty _ _)⟩
  obtain ⟨O, hO⟩ := QuaternionKernel.Algebra.existsMaxOrder Q
  exact ⟨⟨Q, O, hO, S⟩, ⟨RingEquiv.refl k⟩, hS, nInf_eq Q hom,
    ⟨fun ⟨u, hu⟩ => ⟨u.1, hu⟩, fun ⟨u, hu⟩ => ⟨⟨u, hom u⟩, hu⟩⟩, id⟩

theorem exists_setup (k : Type) [Field k] [NumberField k] :
    ∃ Z : Setup, Z.Reduced Z.S ∧ Z.nInf = Fintype.card (InfinitePlace k) ∧
      (Z.HasReal ↔ ∃ w : InfinitePlace k, w.IsReal) ∧ (IsSquare (-1 : k) → IsSquare (-1 : Z.k)) :=
  let ⟨Z, _, h⟩ := exists_setup_over k; ⟨Z, h⟩

theorem inst_over (k : Type) [Field k] [NumberField k] : Instance fun Z => Nonempty (Z.k ≃+* k) :=
  let ⟨Z, e, hS, _⟩ := exists_setup_over k; ⟨Z, QuaternionKernel.Group.reduced_inScope hS, hS, e⟩

theorem card_rat : Fintype.card (InfinitePlace ℚ) = 1 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)]

theorem real_rat (w : InfinitePlace ℚ) : w.IsReal := Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace

theorem aniso_ham : Aniso (-1 : ℚ) (-1) :=
  (QuaternionKernel.Algebra.aniso_iff (by norm_num) (by norm_num)).2 fun ⟨x, y, h⟩ => by
    nlinarith [sq_nonneg x, sq_nonneg y]

theorem nInf_zero (Q : Alg) (h : ∀ w, Q.Om w) : Q.nInf = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun w => w.2 (h w.1)⟩

theorem inst_definite : Instance fun Z => Z.nInf = 0 ∧ Z.S.card = 2 := by
  let Q : Alg := ⟨ℚ, -1, -1, aniso_ham⟩
  have h0 : Q.nInf = 0 := nInf_zero Q fun w => ⟨real_rat w, by
    change (w.embedding (-1 : ℚ)).re < 0 ∧ (w.embedding (-1 : ℚ)).re < 0
    simp⟩
  classical
  obtain ⟨v, -, hv⟩ := exists_split Q ∅
  obtain ⟨w, hw, hw'⟩ := exists_split Q {v}
  have hcard : ({v, w} : Finset (Place ℚ)).card = 2 :=
    Finset.card_pair fun e => hw (by simp [e])
  obtain ⟨O, hO⟩ := QuaternionKernel.Algebra.existsMaxOrder Q
  have hS : Q.Reduced {v, w} := ⟨fun u hu => by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hv
      · rw [Finset.mem_singleton.1 hu]; exact hw', Or.inl ⟨by omega, by rw [hcard, h0]⟩⟩
  exact ⟨⟨Q, O, hO, {v, w}⟩, QuaternionKernel.Group.reduced_inScope hS, hS, h0, hcard⟩

theorem card_of_one {Q : Alg} {S : Finset (Place Q.k)} (h : Q.Reduced S) (h1 : Q.nInf = 1) :
    S.card = 1 := by
  rcases h.2 with h | h | h <;> omega

theorem inst_one : Instance fun Z => Z.nInf = 1 ∧ Z.HasReal ∧ Z.S.card = 1 := by
  obtain ⟨Z, hS, hn, hr, -⟩ := exists_setup ℚ
  rw [card_rat] at hn
  exact ⟨Z, QuaternionKernel.Group.reduced_inScope hS, hS, hn,
    hr.2 ⟨Classical.arbitrary _, real_rat _⟩, card_of_one hS hn⟩

theorem inst_dyadic : Instance fun Z => ∃ v ∈ Z.S, (2 : 𝓞 Z.k) ∈ v.asIdeal := by
  obtain ⟨a, b, h, hom, hd⟩ := exists_alg ℚ
  let Q : Alg := ⟨ℚ, a, b, h⟩
  obtain ⟨w, hw⟩ := exists_dyadic ℚ
  obtain ⟨O, hO⟩ := QuaternionKernel.Algebra.existsMaxOrder Q
  have hn : Q.nInf = 1 := (nInf_eq Q hom).trans card_rat
  have hS : Q.Reduced {w} := ⟨fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hd w hw,
    Or.inl ⟨hn.le, by rw [hn, Finset.card_singleton]⟩⟩
  exact ⟨⟨Q, O, hO, {w}⟩, QuaternionKernel.Group.reduced_inScope hS, hS, w, Finset.mem_singleton_self _, hw⟩

/-- A quintic field. -/
def quintic : Polynomial ℚ := Polynomial.X ^ 5 - Polynomial.X - 1

instance : Fact (Irreducible quintic) :=
  ⟨Polynomial.X_pow_sub_X_sub_one_irreducible_rat (by decide)⟩

open scoped Classical in
theorem inst_real : Instance fun Z => 2 ≤ Z.nInf ∧ Z.HasReal ∧ Z.S.card = 0 := by
  have h5 : Module.finrank ℚ (AdjoinRoot quintic) = 5 := by
    rw [(AdjoinRoot.powerBasis (Fact.out : Irreducible quintic).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, quintic]
    compute_degree!
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank (AdjoinRoot quintic)
  have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (AdjoinRoot quintic)
  have h3 := InfinitePlace.nrRealPlaces_pos_of_odd_finrank (K := AdjoinRoot quintic)
    (by rw [h5]; decide)
  obtain ⟨Z, hS, hn, hr, -⟩ := exists_setup (AdjoinRoot quintic)
  obtain ⟨w⟩ := Fintype.card_pos_iff.1 h3
  have hn2 : 2 ≤ Z.nInf := by omega
  have hR := hr.2 ⟨w.1, w.2⟩
  refine ⟨Z, QuaternionKernel.Group.reduced_inScope hS, hS, hn2, hR, ?_⟩
  rcases hS.2 with h | h | h
  · omega
  · exact h.2.2
  · exact absurd hR h.2.1

/-- The shape of the instance over `ℚ(ζ₈)`. -/
def ComplexShape (Z : Setup) : Prop :=
  2 ≤ Z.nInf ∧ ¬ Z.HasReal ∧ Z.S.card = 1 ∧ IsSquare (-1 : Z.k)

open scoped Classical in
theorem inst_complex_of (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {8} ℚ k] :
    Instance ComplexShape := by
  have h0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 8) k
    (by decide)
  have h2 := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 8 k
  have hc := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces k
  rw [h0, h2, show Nat.totient 8 = 4 by decide] at hc
  have hζ := IsCyclotomicExtension.zeta_spec 8 ℚ k
  have hsq : IsSquare (-1 : k) :=
    ⟨IsCyclotomicExtension.zeta 8 ℚ k ^ 2, by
      rw [← pow_add]; exact (hζ.pow (a := 4) (b := 2) (by decide) rfl).eq_neg_one_of_two_right.symm⟩
  obtain ⟨Z, hS, hn, hr, hi⟩ := exists_setup k
  have hn2 : 2 ≤ Z.nInf := by omega
  have hR : ¬ Z.HasReal := fun h => by
    obtain ⟨w, hw⟩ := hr.1 h
    exact (Fintype.card_eq_zero_iff.1 h0).false ⟨w, hw⟩
  refine ⟨Z, QuaternionKernel.Group.reduced_inScope hS, hS, hn2, hR, ?_, hi hsq⟩
  rcases hS.2 with h | h | h
  · omega
  · exact absurd h.2.1 hR
  · exact h.2.2

theorem inst_complex : Instance ComplexShape :=
  @inst_complex_of (CyclotomicField 8 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 8 ℚ)

open scoped Classical in
theorem inst_one_complex_of (k : Type) [Field k] [NumberField k]
    [IsCyclotomicExtension {4} ℚ k] :
    Instance fun Z => Z.nInf = 1 ∧ ¬ Z.HasReal ∧ Z.S.card = 1 := by
  have h0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) k (by decide)
  have h2 := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 k
  have hc := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces k
  rw [h0, h2, show Nat.totient 4 = 2 by decide] at hc
  obtain ⟨Z, hS, hn, hr, -⟩ := exists_setup k
  have hn1 : Z.nInf = 1 := by omega
  have hR : ¬ Z.HasReal := fun h => by
    obtain ⟨w, hw⟩ := hr.1 h
    exact (Fintype.card_eq_zero_iff.1 h0).false ⟨w, hw⟩
  exact ⟨Z, QuaternionKernel.Group.reduced_inScope hS, hS, hn1, hR, card_of_one hS hn1⟩

theorem inst_one_complex : Instance fun Z => Z.nInf = 1 ∧ ¬ Z.HasReal ∧ Z.S.card = 1 :=
  @inst_one_complex_of (CyclotomicField 4 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 4 ℚ)

theorem instances : Instances :=
  ⟨inst_definite, inst_one, inst_one_complex, inst_real,
    let ⟨Z, h1, h2, h3, h4, h5, _⟩ := inst_complex; ⟨Z, h1, h2, h3, h4, h5⟩, inst_dyadic,
    let ⟨Z, h1, h2, _, _, _, h6⟩ := inst_complex; ⟨Z, h1, h2, h6⟩, inst_over⟩

end

end QuaternionKernel.Final
