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

public import FunctionFieldKernel.Group.Place
public import FunctionFieldKernel.Group.Order

/-!
# Levels given by ideals of `(OInt Fc)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open IsDedekindDomain NumberField

noncomputable section

variable {Fc : Type} [Field Fc] [FFld Fc]

/-- The exponent of `v` in the ideal `I`. -/
def ordI (v : HeightOneSpectrum (OInt Fc)) (I : Ideal (OInt Fc)) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk I).factors

variable (v : HeightOneSpectrum (OInt Fc)) {I J : Ideal (OInt Fc)}

theorem pow_dvd_iff_le_ordI (hI : I ≠ ⊥) (n : ℕ) : v.asIdeal ^ n ∣ I ↔ n ≤ ordI v I := by
  rw [ordI, ← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.2 hI)
    v.associates_irreducible, ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd]

theorem ordI_ne_zero (hI : I ≠ ⊥) : ordI v I ≠ 0 ↔ v.asIdeal ∣ I :=
  Associates.count_ne_zero_iff_dvd hI v.irreducible

theorem ordI_mul (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : ordI v (I * J) = ordI v I + ordI v J := by
  rw [ordI, ← Associates.mk_mul_mk, Associates.count_mul (Associates.mk_ne_zero.2 hI)
    (Associates.mk_ne_zero.2 hJ) v.associates_irreducible]; rfl

theorem ordI_pow (hI : I ≠ ⊥) (n : ℕ) : ordI v (I ^ n) = n * ordI v I := by
  rw [ordI, Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.2 hI)
    v.associates_irreducible]; rfl

theorem ordI_self : ordI v v.asIdeal = 1 := Associates.count_self v.associates_irreducible

theorem ordI_top : ordI v ⊤ = 0 := by
  by_contra h
  exact v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd ((ordI_ne_zero v top_ne_bot).1 h)))

theorem ordI_mono (hJ : J ≠ ⊥) (h : I ∣ J) : ordI v I ≤ ordI v J :=
  (pow_dvd_iff_le_ordI v hJ _).1 (((pow_dvd_iff_le_ordI v (ne_zero_of_dvd_ne_zero hJ h) _).2
    le_rfl).trans h)

theorem le_maxPow (I : Ideal (OInt Fc)) : I ≤ v.asIdeal ^ ordI v I := by
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_le
  · exact Ideal.le_of_dvd ((pow_dvd_iff_le_ordI v hI _).2 le_rfl)

theorem exists_ordI_eq (hI : I ≠ ⊥) : ∃ r ∈ I, r ≠ 0 ∧ ordI v (Ideal.span {r}) = ordI v I := by
  have : ¬ I ≤ v.asIdeal ^ (ordI v I + 1) := fun h =>
    Nat.not_succ_le_self _ ((pow_dvd_iff_le_ordI v hI _).1 (Ideal.dvd_iff_le.2 h))
  obtain ⟨r, hr, hr'⟩ := IsConcreteLE.not_le_iff_exists.1 this
  have hr0 : r ≠ 0 := fun e => hr' (e ▸ zero_mem _)
  have hs : Ideal.span {r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hr0
  refine ⟨r, hr, hr0, le_antisymm (not_lt.1 fun h => hr' ?_)
    (ordI_mono v hs (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hr)))⟩
  exact Ideal.dvd_span_singleton.1 ((pow_dvd_iff_le_ordI v hs _).2 h)

/-- The local generator of `I` at `v`. -/
def gen (I : Ideal (OInt Fc)) : Kvv v := algebraMap (OInt Fc) (Kvv v) (unif v) ^ ordI v I

theorem gen_ne_zero (I : Ideal (OInt Fc)) : gen v I ≠ 0 := pow_ne_zero _ (unif_ne_zero v)

theorem norm_gen_le_one (I : Ideal (OInt Fc)) : ‖gen v I‖ ≤ 1 := by
  rw [gen, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_unif_lt_one v).le

theorem norm_gen_le_iff : ‖gen v I‖ ≤ ‖gen v J‖ ↔ ordI v J ≤ ordI v I := by
  rw [gen, gen, norm_pow, norm_pow]
  exact pow_le_pow_iff_right_of_lt_one₀ (norm_pos_iff.2 (unif_ne_zero v)) (norm_unif_lt_one v)

theorem norm_gen_eq_one (h : ordI v I = 0) : ‖gen v I‖ = 1 := by simp [gen, h]

theorem norm_le_gen_iff (r : OInt Fc) (I : Ideal (OInt Fc)) :
    ‖algebraMap (OInt Fc) (Kvv v) r‖ ≤ ‖gen v I‖ ↔ r ∈ v.asIdeal ^ ordI v I := by
  rw [gen, Valued.toNormedField.norm_le_iff, valued_unif_pow, valued_algebraMap]
  exact v.intValuation_le_pow_iff_mem r _

/-- `gen v I` has the same norm as some element of `I`. -/
theorem exists_norm_eq_gen (hI : I ≠ ⊥) :
    ∃ r ∈ I, ‖algebraMap (OInt Fc) (Kvv v) r‖ = ‖gen v I‖ := by
  obtain ⟨r, hr, hr0, e⟩ := exists_ordI_eq v hI
  have h : Valued.v (algebraMap (OInt Fc) (Kvv v) r) = Valued.v (gen v I) := by
    rw [gen, valued_unif_pow, valued_algebraMap, v.intValuation_if_neg hr0, ← e]; rfl
  exact ⟨r, hr, le_antisymm (Valued.toNormedField.norm_le_iff.2 h.le)
    (Valued.toNormedField.norm_le_iff.2 h.ge)⟩

/-- The part of `I` supported on the places satisfying `p`. -/
def part (p : HeightOneSpectrum (OInt Fc) → Prop) [DecidablePred p] (hI : I ≠ ⊥) : Ideal (OInt Fc) :=
  ∏ w ∈ (Ideal.finite_factors hI).toFinset.filter p, w.asIdeal ^ ordI w I

variable {v} (p : HeightOneSpectrum (OInt Fc) → Prop) [DecidablePred p]

theorem prod_pow_ne_bot (T : Finset (HeightOneSpectrum (OInt Fc))) (n : _ → ℕ) :
    ∏ w ∈ T, w.asIdeal ^ n w ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ w.ne_bot

theorem ordI_prod (T : Finset (HeightOneSpectrum (OInt Fc))) (n : _ → ℕ)
    [DecidableEq (HeightOneSpectrum (OInt Fc))] (v : HeightOneSpectrum (OInt Fc)) :
    ordI v (∏ w ∈ T, w.asIdeal ^ n w) = if v ∈ T then n v else 0 := by
  induction T using Finset.induction_on with
  | empty => simpa using ordI_top v
  | insert w T hw ih =>
    rw [Finset.prod_insert hw, ordI_mul v (pow_ne_zero _ w.ne_bot) (prod_pow_ne_bot T n), ih,
      ordI_pow v w.ne_bot]
    by_cases e : v = w
    · subst e; simp [hw, ordI_self]
    · have : ordI v w.asIdeal = 0 := by
        by_contra h
        exact e (HeightOneSpectrum.ext
          (w.isMaximal.eq_of_le v.isPrime.ne_top
            (Ideal.le_of_dvd ((ordI_ne_zero v w.ne_bot).1 h))).symm)
      simp [e, this]

theorem part_ne_bot (hI : I ≠ ⊥) : part p hI ≠ ⊥ := prod_pow_ne_bot _ _

theorem ordI_part (hI : I ≠ ⊥) (v : HeightOneSpectrum (OInt Fc)) :
    ordI v (part p hI) = if p v then ordI v I else 0 := by
  classical
  rw [part, ordI_prod]
  by_cases hp : p v <;> by_cases hd : v.asIdeal ∣ I <;> simp [hp, hd]
  exact (not_not.1 (mt (ordI_ne_zero v hI).1 hd)).symm

theorem not_dvd_part (hI : I ≠ ⊥) {v : HeightOneSpectrum (OInt Fc)} (hv : ¬ p v) :
    ¬ v.asIdeal ∣ part p hI := by
  rw [← ordI_ne_zero v (part_ne_bot p hI), ordI_part, ite_eq_right hv]; simp

/-- An adelic system over the places outside `S`, with levels the nonzero ideals prime to
`S`. -/
def ofIdeals {L G : Type} {S : Set (HeightOneSpectrum (OInt Fc))}
    {Av Gv : {v // v ∉ S} → Type} [∀ v, Ring (Av v)] [∀ v, Algebra (Kvv v.1) (Av v)] [Group G]
    [∀ v, Group (Gv v)] (P : ∀ v, LocOrd (Kvv v.1) (Av v) (Gv v))
    (I : L → Ideal (OInt Fc)) (hI : ∀ m, I m ≠ ⊥) (one : L) (hone : I one = ⊤)
    (mul : ∀ m n, ∃ l, I l = I m * I n) (pow : ∀ v : {v // v ∉ S}, ∀ n : ℕ, ∃ l,
      I l = v.1.asIdeal ^ n)
    (loc : ∀ v, G →* Gv v) (fin : ∀ g, {v | (P v).val (loc v g) ∉ (P v).O}.Finite) :
    OrdSys {v // v ∉ S} L G (fun v => Kvv v.1) Av Gv where
  P := P
  gen v m := gen v.1 (I m)
  gen_ne v m := gen_ne_zero _ _
  gen_le v m := norm_gen_le_one _ _
  one := one
  gen_one v := norm_gen_eq_one _ (by rw [hone, ordI_top])
  inter m n := let ⟨l, hl⟩ := mul m n
    ⟨l, fun v => by
      rw [le_min_iff, norm_gen_le_iff, norm_gen_le_iff, hl, ordI_mul _ (hI m) (hI n)]; omega⟩
  supp m := ((Ideal.finite_factors (hI m)).preimage
    (f := fun v : {v // v ∉ S} => v.1) Subtype.val_injective.injOn).toFinset
  supp_spec m v hv := norm_gen_eq_one _ (not_not.1 fun h => hv (by
    simpa using (ordI_ne_zero _ (hI m)).1 h))
  small v ε hε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_unif_lt_one v.1)
    obtain ⟨l, hl⟩ := pow v n
    refine ⟨l, ?_⟩
    rw [gen, hl, ordI_pow _ v.1.ne_bot, ordI_self, mul_one, norm_pow]
    exact hn.le
  loc := loc
  fin := fin

end

end KernelCore.Group
