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

public import QuaternionKernel.Orbital.Member
public import QuaternionKernel.Iface.Family

/-!
# Translation from the shared vocabulary of Section 3 and Lemma 15
-/

@[expose] public section

open NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace QuaternionKernel.Orbital

noncomputable section

set_option linter.unusedSectionVars false

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]

/-! ## Valuations and ideals -/

theorem coe_ne_zero'' {a : 𝓞 k} (ha : a ≠ 0) : (a : k) ≠ 0 := by exact_mod_cast ha

theorem val_eq_exp {v : Place k} {x : k} (hx : x ≠ 0) :
    v.valuation k x = WithZero.exp (-ordv v x) := by
  rw [ordv, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]

theorem ordv_eq {v : Place k} {x : k} {n : ℤ} (h : v.valuation k x = WithZero.exp (-n)) :
    ordv v x = n := by rw [ordv, h, WithZero.log_exp, neg_neg]

theorem val_le_of_ordGe {v : Place k} {m : 𝓞 k} (hm : m ≠ 0) {y : k}
    (h : OrdGe v (ordv v m) y) : v.valuation k y ≤ v.valuation k m := by
  rwa [val_eq_exp (coe_ne_zero'' hm)]

theorem isIntegral_of_val {x : k} (h : ∀ v : Place k, v.valuation k x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k x h
  exact a.isIntegral_coe

theorem val_le_one_of_isIntegral (v : Place k) {x : k} (h : IsIntegral ℤ x) :
    v.valuation k x ≤ 1 := v.valuation_le_one (mkInt x h)

theorem val_le_one_of_sq {v : Place k} {x : k} (h : v.valuation k (x * x) ≤ 1) :
    v.valuation k x ≤ 1 := by
  rw [map_mul, ← sq] at h
  exact (pow_le_one_iff_of_nonneg zero_le two_ne_zero).1 h

theorem val_mul_le_one {v : Place k} {x y : k} (hx : v.valuation k x ≤ 1)
    (hy : v.valuation k y ≤ 1) : v.valuation k (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem val_of_notMem {v : Place k} {a : 𝓞 k} (h : a ∉ v.asIdeal) : v.valuation k a = 1 := by
  rw [val_int, v.intValuation_eq_one_iff.2 h]

theorem val_ordOne {v : Place k} {x : 𝓞 k} (h : OrdOne v x) :
    v.intValuation x = WithZero.exp (-1 : ℤ) := by
  have hx : x ≠ 0 := by rintro rfl; exact h.2 (zero_mem _)
  have h1 := (v.intValuation_lt_one_iff_mem x).2 h.1
  have h2 := mt (v.intValuation_le_pow_iff_mem x 2).1 h.2
  rw [v.intValuation_if_neg hx] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_le_exp] at h2
  rw [WithZero.exp_inj]
  push_cast at h2
  omega

theorem not_locSq_of_ordOne {v : Place k} {x : 𝓞 k} (h : OrdOne v x) : ¬ LocSq v x := by
  rintro ⟨r, hr⟩
  have := congrArg Valued.v hr
  rw [show Valued.v (algebraMap k (Kv v) x) = v.valuation k x from
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _, val_int, val_ordOne h,
    map_mul] at this
  have h0 : Valued.v r ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at this; exact WithZero.exp_ne_zero this
  rw [← WithZero.exp_log h0, ← WithZero.exp_add, WithZero.exp_inj] at this
  omega

theorem not_isSquare_of_ordOne {v : Place k} {x : 𝓞 k} (h : OrdOne v x) :
    ¬ IsSquare (x : k) := fun hs => not_locSq_of_ordOne h (hs.map (algebraMap k (Kv v)))

theorem ordOne_mul {v : Place k} {x y : 𝓞 k} (h : OrdOne v x) (hy : y ∉ v.asIdeal) :
    OrdOne v (x * y) :=
  ⟨Ideal.mul_mem_right _ _ h.1, fun h2 => (Ideal.IsPrime.mem_pow_mul _ h2).elim h.2 hy⟩

theorem span_ne_bot {b : 𝓞 k} (hb : b ≠ 0) : Ideal.span {b} ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.1 hb

theorem exists_outIdl (T : Finset (Place k)) {b : 𝓞 k} (hb : b ≠ 0) :
    ∃ r : Ideal (𝓞 k), Ideal.span {b} = r * outIdl T b ∧
      (∀ v : Place k, v.asIdeal ∣ r → v ∈ T) ∧ ∀ v : Place k, v.asIdeal ∣ outIdl T b → v ∉ T := by
  classical
  unfold outIdl
  set s := normalizedFactors (Ideal.span {b})
  have hs : s.prod = Ideal.span {b} := Ideal.prod_normalizedFactors_eq_self (span_ne_bot hb)
  have key : ∀ (t : Ideal (𝓞 k) → Prop) [DecidablePred t] (q : Ideal (𝓞 k)), Prime q →
      q ∣ (s.filter t).prod → t q := by
    intro t _ q hq hd
    obtain ⟨r, hr, hqr⟩ := hq.exists_mem_multiset_dvd hd
    rw [Multiset.mem_filter] at hr
    rw [associated_iff_eq.1 (hq.associated_of_dvd (prime_of_normalized_factor r hr.1) hqr)]
    exact hr.2
  refine ⟨(s.filter fun p => ¬ p ∉ T.image fun v => v.asIdeal).prod, ?_, fun v hv => ?_,
    fun v hv h => key _ _ v.prime hv (Finset.mem_image_of_mem _ h)⟩
  · rw [← Multiset.prod_add, add_comm, Multiset.filter_add_not, hs]
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (not_not.1 (key _ _ v.prime hv))
    rwa [← HeightOneSpectrum.ext e]

theorem mem_of_dvd_prodV {T : Finset (Place k)} {v : Place k} (h : v.asIdeal ∣ prodV T) :
    v ∈ T := by
  obtain ⟨w, hw, hd⟩ := v.prime.exists_mem_finset_dvd h
  rwa [HeightOneSpectrum.ext (associated_iff_eq.1 (v.prime.associated_of_dvd w.prime hd))]

theorem prodV_not_sq_dvd (T : Finset (Place k)) (v : Place k) : ¬ v.asIdeal ^ 2 ∣ prodV T := by
  classical
  intro h
  by_cases hv : v ∈ T
  · rw [prodV, ← Finset.mul_prod_erase T _ hv, sq] at h
    exact Finset.notMem_erase v T (mem_of_dvd_prodV ((mul_dvd_mul_iff_left v.ne_bot).1 h))
  · exact hv (mem_of_dvd_prodV ((dvd_pow_self _ two_ne_zero).trans h))

theorem outIdl_ne_bot (T : Finset (Place k)) {b : 𝓞 k} (hb : b ≠ 0) : outIdl T b ≠ ⊥ := by
  obtain ⟨r, hr, -⟩ := exists_outIdl T hb
  exact right_ne_zero_of_mul (hr ▸ span_ne_bot hb : r * outIdl T b ≠ 0)

/-- A nontrivial squarefree outer part gives a place of order one. -/
theorem exists_ordOne_of_outIdl {T : Finset (Place k)} {b : 𝓞 k} (hb : b ≠ 0)
    (hs : Squarefree (outIdl T b)) (h1 : outIdl T b ≠ 1) : ∃ v : Place k, OrdOne v b := by
  obtain ⟨r, hr, hin, hout⟩ := exists_outIdl T hb
  obtain ⟨p, hp⟩ := exists_mem_normalizedFactors (outIdl_ne_bot T hb) (by simpa using h1)
  let v : Place k := .ofPrime (prime_of_normalized_factor p hp)
  have hd : v.asIdeal ∣ outIdl T b := dvd_of_mem_normalizedFactors hp
  refine ⟨v, Ideal.dvd_span_singleton.1 (hr ▸ dvd_mul_of_dvd_right hd r), fun h2 => ?_⟩
  rw [← Ideal.dvd_span_singleton, hr] at h2
  have := v.prime.pow_dvd_of_dvd_mul_left 2 (fun h => hout v hd (hin v h)) h2
  exact v.prime.not_isUnit (hs _ (sq v.asIdeal ▸ this))

/-! ## Members of the family -/

section Member

variable {Z : Setup} {B : Fixed Z} {A c z : 𝓞 Z.k}

theorem h_notMem (h : B.Shaped A c z) {v : Place Z.k} (hv : v ∈ B.T₀) :
    famH A c z ∉ v.asIdeal := fun hm => h.2.2.2 v hv (Ideal.dvd_iff_le.1
      (Ideal.dvd_span_singleton.2 hm))

theorem z_notMem (h : B.Shaped A c z) {v : Place Z.k} (hv : v ∈ Z.S) : z ∉ v.asIdeal := by
  intro hm
  obtain ⟨r, -, -, hout⟩ := exists_outIdl B.T₀ h.1
  have hd := Ideal.dvd_span_singleton.2 hm
  rw [h.2.1] at hd
  exact (v.prime.dvd_or_dvd hd).elim (fun d => (B.q₀_sub v (mem_of_dvd_prodV d)).2 hv)
    fun d => hout v d (B.S_sub hv)

theorem ordOne_of_shaped (h : B.Shaped A c z) {v : Place Z.k} (hv : v ∈ B.q₀) :
    OrdOne v (radF A c z) := by
  obtain ⟨r, -, -, hout⟩ := exists_outIdl B.T₀ h.1
  have hT := (B.q₀_sub v hv).1
  refine ordOne_mul ⟨Ideal.dvd_span_singleton.1 ?_, fun h2 => ?_⟩ (h_notMem h hT)
  · rw [h.2.1]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hv) _
  · rw [← Ideal.dvd_span_singleton, h.2.1] at h2
    exact prodV_not_sq_dvd _ v (v.prime.pow_dvd_of_dvd_mul_right 2 (fun d => hout v d hT) h2)

theorem radF_ne (h : B.Shaped A c z) : radF A c z ≠ 0 :=
  mul_ne_zero h.1 (mt Ideal.span_singleton_eq_bot.2 h.2.2.1)

theorem nonsq_of_member (h : B.Member A c z) : ¬ IsSquare (radF A c z : Z.k) :=
  let ⟨_, hv⟩ := exists_ordOne_of_outIdl (radF_ne h.shaped) h.sqfree h.nontriv
  not_isSquare_of_ordOne hv

theorem embeddable_of_member (h : B.Member A c z) : Embeddable Z.toAlg (radF A c z) :=
  ⟨nonsq_of_member h, fun v hv => not_locSq_of_ordOne (ordOne_of_shaped h.shaped (B.ram_sub v hv)),
    fun w hw => (h.signs w hw.1).1 hw⟩

theorem fits_of_member (h : B.Member A c z) : B.δ.Fits (radF A c z) :=
  fun _ hq => ordOne_of_shaped h.shaped (B.E_sub hq)

theorem signs_iff {F : Z.k} (h : FamSigns Z F) (w : InfinitePlace Z.k) (hw : w.IsReal) :
    Z.Om w ↔ InfinitePlace.embedding_of_isReal hw F < 0 := by
  have e : (w.embedding F).re = InfinitePlace.embedding_of_isReal hw F := by
    rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_re]
  have := h w hw
  rw [e] at this
  exact ⟨this.1, fun hn => by_contra fun ho => (this.2 ho).not_gt hn⟩

end Member

/-! ## Coordinates and embeddings -/

/-- `x + y r`. -/
def qc (r : L) (x y : k) : L := algebraMap k L x + algebraMap k L y * r

theorem isIntegral_qc {F : k} {r : L} (hr : r ^ 2 = algebraMap k L F) {x y : k}
    (h : QInt F x y) : IsIntegral ℤ (qc r x y) := by
  refine isIntegral_of_quad (h.1.algebraMap (B := L)) (h.2.algebraMap (B := L)) ?_
  simp only [qc, map_mul, map_sub, map_pow, map_ofNat]
  linear_combination (algebraMap k L y) ^ 2 * hr

namespace Quad

variable (Q : Quad k L) {F : k} {r : L}

include Q

theorem σ_root_ne (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F) : Q.σ r ≠ r := by
  rw [Q.σ_root hF hr]
  intro h
  obtain rfl : r = 0 := by linear_combination -h / 2
  rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hr
  exact hF ⟨0, by rw [hr, mul_zero]⟩

theorem exists_qc (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F) (u : L) :
    ∃ x y : k, u = qc r x y := Q.exists_coords (Q.σ_root_ne hF hr) u

theorem tr_qc (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F) (x y : k) :
    Q.tr (qc r x y) = 2 * x := (Q.coords_spec hF hr x y).2

theorem nm_qc (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F) (x y : k) :
    qc r x y * Q.σ (qc r x y) = algebraMap k L (x ^ 2 - F * y ^ 2) := by
  rw [sq, sq]; exact (Q.coords_spec hF hr x y).1

theorem qInt_of_isIntegral (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F) {x y : k}
    (h : IsIntegral ℤ (qc r x y)) : QInt F x y := by
  have h' := h.map (Q.σ.toAlgHom.restrictScalars ℤ)
  refine ⟨(isIntegral_algebraMap_iff (B := L)).1 ?_, (isIntegral_algebraMap_iff (B := L)).1 ?_⟩
  · rw [← Q.tr_qc hF hr x y, algebraMap_tr]; exact h.add h'
  · rw [← Q.nm_qc hF hr]; exact h.mul h'

/-- The embedding sending `r` to `ρ`. -/
theorem exists_hom (hF : ¬ IsSquare F) (hr : r ^ 2 = algebraMap k L F) {D : Type} [Ring D]
    [_root_.Algebra k D] {ρ : D} (hρ : ρ * ρ = algebraMap k D F) : ∃ ψ : L →ₐ[k] D, ψ r = ρ := by
  have : Fact (∀ s : k, s ^ 2 ≠ F + 0 * s) := ⟨fun s hs => hF ⟨s, by rw [← sq, hs]; ring⟩⟩
  let f : QuadraticAlgebra k F 0 →ₐ[k] L := QuadraticAlgebra.lift
    ⟨r, by rw [zero_smul, add_zero, ← _root_.Algebra.algebraMap_eq_smul_one, ← sq, hr]⟩
  let g : QuadraticAlgebra k F 0 →ₐ[k] D := QuadraticAlgebra.lift
    ⟨ρ, by rw [zero_smul, add_zero, ← _root_.Algebra.algebraMap_eq_smul_one, hρ]⟩
  have hf : ∀ x y : k, f ⟨x, y⟩ = qc r x y := fun x y => by
    change x • (1 : L) + y • r = _
    rw [qc, ← _root_.Algebra.algebraMap_eq_smul_one, _root_.Algebra.smul_def]
  have hg : ∀ x y : k, g ⟨x, y⟩ = algebraMap k D x + y • ρ := fun x y => by
    change x • (1 : D) + y • ρ = _
    rw [← _root_.Algebra.algebraMap_eq_smul_one]
  let e := AlgEquiv.ofBijective f ⟨f.toRingHom.injective, fun u => by
    obtain ⟨x, y, rfl⟩ := Q.exists_qc hF hr u
    exact ⟨⟨x, y⟩, hf x y⟩⟩
  refine ⟨g.comp e.symm.toAlgHom, ?_⟩
  have : e ⟨0, 1⟩ = r := (hf 0 1).trans (by simp [qc])
  rw [← this]
  change g (e.symm (e _)) = _
  rw [AlgEquiv.symm_apply_apply, hg, map_zero, zero_add, one_smul]

end Quad

theorem map_qc {D : Type} [Ring D] [_root_.Algebra k D] (ψ : L →ₐ[k] D) (r : L) (x y : k) :
    ψ (qc r x y) = algebraMap k D x + y • ψ r := by
  rw [qc, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, _root_.Algebra.smul_def]

/-! ## Deep units -/

/-- An approximation of `w` by an integer modulo `m` at the primes of `m`. -/
theorem exists_approx {m : 𝓞 k} (hm : m ≠ 0) {w : k}
    (hw : ∀ v : Place k, m ∈ v.asIdeal → v.valuation k w ≤ 1) :
    ∃ a β : 𝓞 k, w - a = m * (β * w) := by
  obtain ⟨n, b, hn, hb⟩ := exists_denom (W := {v | m ∉ v.asIdeal}) (x := w)
    fun v hv => hw v (not_not.1 hv)
  obtain ⟨α, β, h⟩ : IsCoprime n m := by
    rw [← Ideal.isCoprime_span_singleton_iff]
    refine Ideal.coprime_of_no_prime_ge fun P h1 h2 hP => ?_
    rw [Ideal.span_singleton_le_iff_mem] at h1 h2
    exact hn.2 ⟨P, hP, fun e => hm (by simpa [e] using h2)⟩ h1 h2
  refine ⟨α * b, β, ?_⟩
  have h' : (α : k) * n + β * m = 1 := by exact_mod_cast congrArg (algebraMap (𝓞 k) k) h
  rw [show ((α * b : 𝓞 k) : k) = α * b from rfl, ← hb]
  linear_combination -w * h'

/-- A deep unit, cleared of its `S`-denominator, lies in `O_k + m O_L`. -/
theorem exists_adm_of_deep (Q : Quad k L) {F m : 𝓞 k} {r : L} (hF : ¬ IsSquare (F : k))
    (hr : r ^ 2 = algebraMap k L F) (hm : m ≠ 0) {S : Finset (Place k)}
    {x y : k} (hn : x ^ 2 - F * y ^ 2 = 1)
    (hx : SInt S (2 * x)) (hy : ∀ v : Place k, m ∈ v.asIdeal → v.valuation k y ≤ v.valuation k m) :
    ∃ s : 𝓞 k, Supp (S : Set (Place k)) s ∧ Adm m (toL k L s * qc r x y) := by
  have hn1 : qc r x y * Q.σ (qc r x y) = 1 := by rw [Q.nm_qc hF hr, hn, map_one]
  obtain ⟨s, hs, hi⟩ := Q.exists_denom_of_tr (W := (S : Set (Place k))) hn1
    (by rw [Q.tr_qc hF hr]; exact hx)
  have e : toL k L s * qc r x y = qc r (s * x) (s * y) := by
    simp only [qc, toL_apply, map_mul]; ring
  rw [e] at hi
  suffices Adm m (qc r (s * x) (s * y)) from ⟨s, hs, e ▸ this⟩
  obtain ⟨hT, hN⟩ := Q.qInt_of_isIntegral hF hr hi
  have hm0 : (m : k) ≠ 0 := coe_ne_zero'' hm
  have hu' : ∀ v : Place k, m ∈ v.asIdeal → v.valuation k (s * y) ≤ v.valuation k m :=
    fun v hv => by rw [map_mul]; exact (mul_le_of_le_one_left' (v.valuation_le_one s)).trans (hy v hv)
  generalize (s : k) * x = w at hT hN ⊢
  generalize (s : k) * y = u at hN hu' ⊢
  have hy' : ∀ v : Place k, m ∈ v.asIdeal → v.valuation k (u / m) ≤ 1 := fun v hv => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hu' v hv) zero_le
  have hw : ∀ v : Place k, m ∈ v.asIdeal → v.valuation k w ≤ 1 := fun v hv => by
    refine val_le_one_of_sq ?_
    have hu : v.valuation k u ≤ 1 := by
      have := val_mul_le_one (hy' v hv) (v.valuation_le_one m)
      rwa [div_mul_cancel₀ _ hm0] at this
    rw [show w * w = w ^ 2 - F * u ^ 2 + F * (u * u) by ring]
    exact Valuation.map_add_le _ (val_le_one_of_isIntegral v hN)
      (val_mul_le_one (v.valuation_le_one F) (val_mul_le_one hu hu))
  obtain ⟨a, β, ha⟩ := exists_approx hm hw
  have ha' : (w - a) / m = β * w := by rw [ha, mul_div_cancel_left₀ _ hm0]
  have hq : QInt (F : k) ((w - a) / m) (u / m) := by
    constructor <;> refine isIntegral_of_val fun v => ?_
    · by_cases hv : m ∈ v.asIdeal
      · rw [ha']; exact val_mul_le_one (val_two_le v) (val_mul_le_one (v.valuation_le_one β) (hw v hv))
      · rw [show 2 * ((w - a) / m) = (2 * w - 2 * a) / m by ring, map_div₀, val_of_notMem hv,
          div_one]
        exact Valuation.map_sub_le _ (val_le_one_of_isIntegral v hT)
          (val_mul_le_one (val_two_le v) (v.valuation_le_one a))
    · by_cases hv : m ∈ v.asIdeal
      · rw [ha', sq, sq]
        exact Valuation.map_sub_le _
          (val_mul_le_one (val_mul_le_one (v.valuation_le_one β) (hw v hv))
            (val_mul_le_one (v.valuation_le_one β) (hw v hv)))
          (val_mul_le_one (v.valuation_le_one F) (val_mul_le_one (hy' v hv) (hy' v hv)))
      · rw [show ((w - a) / m) ^ 2 - F * (u / m) ^ 2 =
            (w ^ 2 - F * u ^ 2 - a * (2 * w) + a * a) / (m * m) by ring, map_div₀, map_mul,
          val_of_notMem hv, mul_one, div_one]
        exact Valuation.map_add_le _ (Valuation.map_sub_le _ (val_le_one_of_isIntegral v hN)
          (val_mul_le_one (v.valuation_le_one a) (val_le_one_of_isIntegral v hT)))
          (val_mul_le_one (v.valuation_le_one a) (v.valuation_le_one a))
  refine ⟨a, mkInt _ (isIntegral_qc hr hq), ?_⟩
  have e1 : (m : k) * ((w - a) / m) = w - a := mul_div_cancel₀ _ hm0
  have e2 : (m : k) * (u / m) = u := mul_div_cancel₀ _ hm0
  rw [coe_mkInt, toL_apply, toL_apply]
  conv_lhs => rw [← e2, show w = a + m * ((w - a) / m) by rw [e1]; ring]
  simp only [qc, map_add, map_mul]; ring

end

end QuaternionKernel.Orbital
