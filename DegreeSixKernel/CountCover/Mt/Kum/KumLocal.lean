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
public import DegreeSixKernel.CountCover.Mt.Kum.KumGroup
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
set_option autoImplicit false
set_option linter.all false

/-! Local norms from a Kummer extension of prime degree. -/

set_option linter.unusedSectionVars false

namespace CountCover.Mt.Kum

open NumberField IsDedekindDomain TauCeti TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension Pointwise

noncomputable section

/-- Finite places. -/
abbrev Place (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)

/-- The completion at a finite place. -/
abbrev Kv {k : Type} [Field k] [NumberField k] (v : Place k) : Type := v.adicCompletion k

variable {k : Type} [Field k] [NumberField k]

/-- The additive valuation. -/
def ordv (v : Place k) (x : k) : ℤ := -WithZero.log (v.valuation k x)

/-- `ord_v x ≥ n`. -/
def OrdGe (v : Place k) (n : ℤ) (x : k) : Prop := v.valuation k x ≤ WithZero.exp (-n)

/-- `x` is a `q`-th power in `k_v`. -/
def LocPow (q : ℕ) (v : Place k) (x : k) : Prop := ∃ y : Kv v, y ^ q = algebraMap k (Kv v) x

/-- The image of a global unit at a finite place. -/
def loc (v : Place k) : kˣ →* (Kv v)ˣ := Units.map (algebraMap k (Kv v)).toMonoidHom

theorem coe_loc (v : Place k) (x : kˣ) : (loc v x : Kv v) = algebraMap k (Kv v) x := rfl

theorem valued_alg (v : Place k) (x : k) :
    Valued.v (algebraMap k (Kv v) x) = v.valuation k x := by
  simp only [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    _root_.Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

theorem valued_ne (v : Place k) (x : (Kv v)ˣ) : Valued.v (x : Kv v) ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr x.ne_zero

/-- The logarithm of the valuation. -/
def lg (v : Place k) : (Kv v)ˣ →* Multiplicative ℤ where
  toFun x := .ofAdd (WithZero.log (Valued.v (x : Kv v)))
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, map_mul, WithZero.log_mul (valued_ne v x) (valued_ne v y)]; rfl

theorem lg_apply (v : Place k) (x : (Kv v)ˣ) :
    (lg v x).toAdd = WithZero.log (Valued.v (x : Kv v)) := rfl

theorem lg_eq_zero_iff (v : Place k) (x : (Kv v)ˣ) :
    (lg v x).toAdd = 0 ↔ Valued.v (x : Kv v) = 1 := by
  rw [lg_apply]
  constructor
  · intro h; rw [← WithZero.exp_log (valued_ne v x), h]; rfl
  · intro h; rw [h]; rfl

theorem lg_loc (v : Place k) (x : kˣ) : (lg v (loc v x)).toAdd = -ordv v x := by
  rw [lg_apply, coe_loc, valued_alg, ordv, neg_neg]

theorem locPow_iff (q : ℕ) (hq : q ≠ 0) (v : Place k) (x : kˣ) :
    LocPow q v x ↔ loc v x ∈ (powMonoidHom q : (Kv v)ˣ →* (Kv v)ˣ).range := by
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hq] at hy
      exact (loc v x).ne_zero hy.symm
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa [coe_loc] using hy)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simpa [coe_loc] using congrArg Units.val hy⟩

theorem exists_unif (v : Place k) : ∃ π : (Kv v)ˣ, (lg v π).toAdd = 1 := by
  obtain ⟨x, hx⟩ := v.valuation_surjective k (WithZero.exp (1 : ℤ))
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact WithZero.exp_ne_zero hx.symm
  exact ⟨loc v (Units.mk0 x hx0), by rw [lg_apply, coe_loc, valued_alg]; simp [hx]⟩

variable {L : Type} [Field L] [NumberField L] [_root_.Algebra k L] [IsAbelianGalois k L]

/-- At a place where `q ∤ ord a`, the local norm group has index `q` and contains an
element of valuation prime to `q`. -/
theorem local_facts {q : ℕ} (hq : q.Prime) (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (hv : ¬ (q : ℤ) ∣ ordv v a) :
    (localArtinAt k L v).ker.index = q ∧ (∀ g, g ^ q ∈ (localArtinAt k L v).ker) ∧
      ∃ c ∈ (localArtinAt k L v).ker, ¬ (q : ℤ) ∣ (lg v c).toAdd := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L) v
  set v := HeightOneSpectrum.under (𝓞 k) w
  have hker : (localArtinAt k L v).ker = normGroup (Kv v) (w.adicCompletion L) := by
    ext x; exact localArtinAt_eq_one_iff_mem_normGroup v w x
  have ha : ¬ (q : ℤ) ∣ (lg v (loc v a)).toAdd := by rwa [lg_loc, dvd_neg]
  set t := algebraMap L (w.adicCompletion L) s with ht
  have htq : t ^ q = algebraMap (Kv v) (w.adicCompletion L) (loc v a) := by
    rw [ht, ← map_pow, hs, coe_loc, v.algebraMap_adicCompletionExtension_algebraMap w]
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero, eq_comm, map_eq_zero] at htq
    exact (loc v a).ne_zero htq
  have hd : Module.finrank (Kv v) (w.adicCompletion L) = q := by
    have hdvd : Module.finrank (Kv v) (w.adicCompletion L) ∣ q := by
      rw [← hL, ← IsGalois.card_aut_eq_finrank k L,
        ← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
      exact Subgroup.card_subgroup_dvd_card _
    refine ((Nat.dvd_prime hq).mp hdvd).resolve_left fun h1 => ha ?_
    obtain ⟨y, hy⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one h1).2 t
    have hyq : y ^ q = loc v a :=
      (algebraMap (Kv v) (w.adicCompletion L)).injective (by rw [map_pow, hy, htq])
    rw [lg_apply, ← hyq, map_pow, WithZero.log_pow]
    simp
  rw [hker]
  refine ⟨by rw [index_normGroup_of_isMulCommutative, hd], fun g => ?_,
    TauCeti.Algebra.normUnits (Kv v) (Units.mk0 t ht0), normUnits_mem_normGroup _ _ _, ?_⟩
  · simpa [hd] using pow_finrank_mem_normGroup (L := w.adicCompletion L) g
  · have hpow : (Units.mk0 t ht0) ^ q =
        Units.map (algebraMap (Kv v) (w.adicCompletion L) : Kv v →* w.adicCompletion L)
          (loc v a) := Units.ext (by simpa using htq)
    have h := congrArg (fun z => (lg v (TauCeti.Algebra.normUnits (Kv v) z)).toAdd) hpow
    simp only [TauCeti.Algebra.normUnits_unitsMap_algebraMap, hd, map_pow, toAdd_pow,
      nsmul_eq_mul] at h
    rwa [mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) h]

/-- A unit non-norm at a place where `q ∤ ord a`. -/
theorem exists_nonnorm {q : ℕ} (hq : q.Prime) (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (hv : ¬ (q : ℤ) ∣ ordv v a) :
    ∃ u : (Kv v)ˣ, (lg v u).toAdd = 0 ∧ localArtinAt k L v u ≠ 1 := by
  obtain ⟨hi, hN, c, hc, hcq⟩ := local_facts hq hL hs v hv
  obtain ⟨π, hπ⟩ := exists_unif v
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (localArtinAt k L v).ker := by
    by_contra! h
    rw [(Subgroup.eq_top_iff' _).mpr h, Subgroup.index_top] at hi
    exact hq.one_lt.ne hi
  obtain ⟨u, hu0, hu⟩ := exists_unit_rep hq (lg v) hπ _ hN hc hcq x
  refine ⟨u, hu0, fun h => hx ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, one_mul, inv_eq_one] at hu
  exact hu

/-- At a tame place where `q ∤ ord a`, unit norms are `q`-th powers. -/
theorem pow_of_norm {q : ℕ} (hq : q.Prime) {ζ : k} (hζ : IsPrimitiveRoot ζ q)
    (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (htame : (q : 𝓞 k) ∉ v.asIdeal)
    (hv : ¬ (q : ℤ) ∣ ordv v a) {u : (Kv v)ˣ} (hu0 : (lg v u).toAdd = 0)
    (hu : localArtinAt k L v u = 1) :
    u ∈ (powMonoidHom q : (Kv v)ˣ →* (Kv v)ˣ).range := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨hi, hN, c, hc, hcq⟩ := local_facts hq hL hs v hv
  refine mem_pow_of_mem hq (lg v) _ hN hi ?_ hc hcq hu hu0
  have h := card_powerClasses_of_isUnit
    ((v.isUnit_natCast_integer_adicCompletion_iff (K := k) q).mpr htame)
  rwa [(hζ.map_of_injective (algebraMap k (Kv v)).injective).card_rootsOfUnity] at h

/-- At a tame place where `a` is a unit and no `q`-th power, norms have valuation divisible
by `q`. -/
theorem dvd_of_norm {q : ℕ} (hq : q.Prime) (hL : Module.finrank k L = q) {a : kˣ} {s : L}
    (hs : s ^ q = algebraMap k L a) (v : Place k) (htame : (q : 𝓞 k) ∉ v.asIdeal)
    (ha : v.valuation k a = 1) (hna : ¬ LocPow q v a) {c : (Kv v)ˣ}
    (hc : localArtinAt k L v c = 1) : (q : ℤ) ∣ (lg v c).toAdd := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hadj : IntermediateField.adjoin k {s} = ⊤ := by
    have := IntermediateField.isSimpleOrder_of_finrank_prime k L (hL ▸ hq)
    refine (eq_bot_or_eq_top _).resolve_left fun h => hna ?_
    rw [IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨y, rfl⟩ := h
    rw [← map_pow] at hs
    exact ⟨algebraMap k _ y, by rw [← map_pow, (algebraMap k L).injective hs]⟩
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L) v
  set v := HeightOneSpectrum.under (𝓞 k) w
  have := TauCeti.NumberField.isUnramifiedIn_of_pow_eq_of_valuation_eq_one hadj hs htame ha
    w.asIdeal inferInstance inferInstance
  have hker : (localArtinAt k L v).ker = normGroup (Kv v) (w.adicCompletion L) := by
    ext x; exact localArtinAt_eq_one_iff_mem_normGroup v w x
  have htq : algebraMap L (w.adicCompletion L) s ^ q =
      algebraMap (Kv v) (w.adicCompletion L) (loc v a) := by
    rw [← map_pow, hs, coe_loc, v.algebraMap_adicCompletionExtension_algebraMap w]
  have hd : Module.finrank (Kv v) (w.adicCompletion L) = q := by
    have hdvd : Module.finrank (Kv v) (w.adicCompletion L) ∣ q := by
      rw [← hL, ← IsGalois.card_aut_eq_finrank k L,
        ← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
      exact Subgroup.card_subgroup_dvd_card _
    refine ((Nat.dvd_prime hq).mp hdvd).resolve_left fun h1 => hna ?_
    obtain ⟨y, hy⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one h1).2
      (algebraMap L (w.adicCompletion L) s)
    exact ⟨y, (algebraMap (Kv v) (w.adicCompletion L)).injective (by rw [map_pow, hy, htq]; rfl)⟩
  obtain ⟨π, hπ⟩ := exists_unif v
  refine dvd_of_mem hq (lg v) hπ (localArtinAt k L v).ker (fun g => ?_) ?_ (fun u hu => ?_) hc
  · rw [hker]; simpa [hd] using pow_finrank_mem_normGroup (L := w.adicCompletion L) g
  · rw [hker, index_normGroup_of_isMulCommutative, hd]
  · refine localArtinAt_eq_one_of_normalizedValuation_eq_one v w ?_
    rw [normalizedValuation_eq_one_iff]
    exact ((ValuativeRel.isEquiv (ValuativeRel.valuation (Kv v))
      (Valued.v : Valuation (Kv v) (WithZero (Multiplicative ℤ)))).eq_one_iff_eq_one).mpr
      ((lg_eq_zero_iff v u).mp hu)

/-- Above a real place where `a < 0`, some element has nontrivial local Artin symbol. -/
theorem exists_nonnorm_real {a : k} {s : L} (hs : s ^ 2 = algebraMap k L a)
    (v : InfinitePlace k) (hv : v.IsReal) (ha : (v.embedding a).re < 0) :
    ∃ u : v.Completionˣ, infiniteLocalArtinAt k L v u ≠ 1 := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
  have hram : w.IsRamified k := by
    refine InfinitePlace.isRamified_iff.mpr ⟨InfinitePlace.not_isReal_iff_isComplex.mp ?_, hv⟩
    intro hw
    rw [InfinitePlace.comap_embedding_of_isReal _ hv, RingHom.comp_apply, ← hs, map_pow,
      ← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_pow,
      Complex.ofReal_re] at ha
    exact ha.not_ge (sq_nonneg _)
  have hmem : Group.Abelianization.of (NumberField.complexConjugationAt k w hram) ∈
      (infiniteLocalArtinAt k L (w.comap (algebraMap k L))).range := by
    rw [range_infiniteLocalArtinAt _ w]
    exact ⟨_, NumberField.complexConjugationAt_mem_stabilizer k w hram, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, fun h => NumberField.complexConjugationAt_ne_one k w hram ?_⟩
  exact Group.Abelianization.of_injective (by rw [← hu, h, map_one])

end

end CountCover.Mt.Kum
end
