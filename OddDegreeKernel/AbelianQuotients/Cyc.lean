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

public import OddDegreeKernel.Brauer.Glob
public import TauCeti.NumberTheory.NumberField.Cyclotomic.LocalDegree
public import TauCeti.NumberTheory.Cyclotomic.Adjoin
public import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import all OddDegreeKernel.Brauer.Glob

/-! A cyclic extension of odd degree splitting a division algebra. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.AM

open NumberField IsDedekindDomain IntermediateField TauCeti.ClassFieldTheory TensorProduct
open scoped AdicCompletionExtension Pointwise

noncomputable section

abbrev PQ := HeightOneSpectrum (𝓞 ℚ)

section Grp
variable {G C : Type} [Group G] [CommGroup C] [Finite C] [IsCyclic C]

theorem exists_inj : ∃ ψ : C →* ℂˣ, Function.Injective ψ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have h0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hζ := Complex.isPrimitiveRoot_exp _ h0
  have ho : orderOf (hζ.isUnit h0).unit = orderOf g := by
    rw [← orderOf_units, IsUnit.unit_spec, ← hζ.eq_orderOf]
  refine ⟨monoidHomOfForallMemZpowers hg ho.dvd, (injective_iff_map_eq_one _).2 fun x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
  rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← orderOf_dvd_iff_zpow_eq_one, ho,
    orderOf_dvd_iff_zpow_eq_one] at hx
  exact hx

theorem dvd_relIndex_pow (ρ : G →* C) {d e : ℕ} (hd : d ≠ 0) (hc : e.Coprime d) (D : Subgroup G)
    (h : e ∣ ρ.ker.relIndex D) : e ∣ ((powMonoidHom d).comp ρ).ker.relIndex D := by
  set H := ((powMonoidHom d).comp ρ).ker
  have hle : ρ.ker ≤ H := fun x hx ↦ by
    rw [MonoidHom.mem_ker] at hx ⊢; simp [hx]
  rw [← inf_eq_left.2 hle, ← Subgroup.relIndex_inf_mul_relIndex] at h
  refine Nat.Coprime.dvd_of_dvd_mul_left (hc.coprime_dvd_right ?_) h
  rw [Subgroup.relIndex_ker]
  refine (Subgroup.card_dvd_of_le (K := (powMonoidHom d : C →* C).ker) ?_).trans ?_
  · rintro _ ⟨x, hx, rfl⟩; exact hx.1
  · rw [IsCyclic.card_powMonoidHom_ker]; exact Nat.gcd_dvd_right _ _

theorem ker_mul_le {f g : G →* ℂˣ} {a b : ℕ} (hf : ∀ x, f x ^ a = 1) (hg : ∀ x, g x ^ b = 1)
    (hc : a.Coprime b) : (f * g).ker ≤ f.ker := fun x hx ↦ by
  change f x * g x = 1 at hx
  rw [MonoidHom.mem_ker]
  have h1 : f x ^ b = 1 := by rw [eq_inv_of_mul_eq_one_left hx, inv_pow, hg, inv_one]
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hf x)) (orderOf_dvd_of_pow_eq_one h1)
  rwa [hc, Nat.dvd_one, orderOf_eq_one_iff] at this

theorem card_range_dvd {f : G →* ℂˣ} [Finite G] {a : ℕ} (hf : ∀ x, f x ^ a = 1) :
    Nat.card f.range ∣ a := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  rw [← IsCyclic.exponent_eq_card]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one ?_
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (hf x)

end Grp

section Fld
variable {Ω : Type} [Field Ω] [NumberField Ω] [IsGalois ℚ Ω]

theorem fixed_eq {m : ℕ} [NeZero m] {ζ : Ω} (hζ : IsPrimitiveRoot ζ m) :
    fixedField (hζ.autToPow ℚ).ker = adjoin ℚ {ζ} := by
  have : (hζ.autToPow ℚ).ker = (adjoin ℚ {ζ}).fixingSubgroup := by
    refine le_antisymm ?_ fun σ hσ ↦ (hζ.autToPow_eq_one_iff σ).2
      ((mem_fixingSubgroup_iff _ σ).1 hσ ζ (mem_adjoin_simple_self ℚ ζ))
    rw [← le_fixedField_iff_le_fixingSubgroup, adjoin_simple_le_iff]
    exact fun σ ↦ (hζ.autToPow_eq_one_iff σ.1).1 σ.2
  rw [this, IsGalois.fixedField_fixingSubgroup]

/-- `e` divides the image of every decomposition group above `v` in `Gal ⧸ H`. -/
def LocDvd (H : Subgroup (Ω ≃ₐ[ℚ] Ω)) (v : PQ) (e : ℕ) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 Ω), w.asIdeal.LiesOver v.asIdeal →
    e ∣ H.relIndex (MulAction.stabilizer (Ω ≃ₐ[ℚ] Ω) w.asIdeal)

theorem LocDvd.mono {H K : Subgroup (Ω ≃ₐ[ℚ] Ω)} {v : PQ} {e : ℕ} (h : LocDvd K v e)
    (hle : H ≤ K) : LocDvd H v e := fun w hw ↦ (h w hw).trans (Subgroup.relIndex_dvd_of_le_left _ hle)

theorem dvd_finrank_fixed {H : Subgroup (Ω ≃ₐ[ℚ] Ω)} {v : PQ} {e : ℕ} (h : LocDvd H v e)
    (u : HeightOneSpectrum (𝓞 (fixedField H))) [u.asIdeal.LiesOver v.asIdeal] :
    e ∣ Module.finrank (v.adicCompletion ℚ) (u.adicCompletion (fixedField H)) := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 (fixedField H)) (𝓞 Ω) u
  have : w.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans w.asIdeal (w.under (𝓞 (fixedField H))).asIdeal v.asIdeal
  rw [HeightOneSpectrum.finrank_adicCompletion_fixedField v w H]
  exact h w this

/-- The hypothesis on the level `r`. -/
def Lvl (ℓ j r : ℕ) (T : Finset PQ) : Prop :=
  ∀ v ∈ T, ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F]
    [IsCyclotomicExtension {ℓ ^ r} ℚ F] (w : Ideal (𝓞 F)) [w.IsPrime] [w.LiesOver v.asIdeal],
    ℓ ^ j ∣ w.ramificationIdx (𝓞 ℚ) * w.inertiaDeg (𝓞 ℚ)

theorem locDvd_ker {ℓ j r : ℕ} [NeZero (ℓ ^ r)] {T : Finset PQ} (hL : Lvl ℓ j r T) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ r)) {v : PQ} (hv : v ∈ T) :
    LocDvd (hζ.autToPow ℚ).ker v (ℓ ^ j) := fun w hw ↦ by
  have : IsCyclotomicExtension {ℓ ^ r} ℚ (fixedField (hζ.autToPow ℚ).ker) := by
    rw [fixed_eq hζ]; exact hζ.isCyclotomicExtension_adjoin_singleton
  rw [← Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex w.asIdeal]
  have : (w.asIdeal.under (𝓞 (fixedField (hζ.autToPow ℚ).ker))).LiesOver v.asIdeal :=
    ⟨by rw [Ideal.under_under]; exact hw.over⟩
  exact hL v hv _ _

theorem exists_char_pow {ℓ j r : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) {T : Finset PQ}
    (hL : Lvl ℓ j r T) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (ℓ ^ r)) :
    ∃ χ : (Ω ≃ₐ[ℚ] Ω) →* ℂˣ, (∀ x, χ x ^ ℓ ^ r = 1) ∧ ∀ v ∈ T, LocDvd χ.ker v (ℓ ^ j) := by
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.ne_zero⟩
  have : IsCyclic (ZMod (ℓ ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hℓ h2 r
  obtain ⟨ψ, hψ⟩ := exists_inj (C := (ZMod (ℓ ^ r))ˣ)
  have hd : ℓ - 1 ≠ 0 := by have := hℓ.two_le; omega
  refine ⟨ψ.comp ((powMonoidHom (ℓ - 1)).comp (hζ.autToPow ℚ)), fun x ↦ ?_, fun v hv w hw ↦ ?_⟩
  · rw [MonoidHom.comp_apply, ← map_pow, ← map_one ψ]
    refine congrArg ψ ?_
    rw [MonoidHom.comp_apply, powMonoidHom_apply, ← pow_mul]
    refine orderOf_dvd_iff_pow_eq_one.1 ((_root_.orderOf_dvd_natCard _).trans ?_)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rcases r with _ | r
    · simp
    · rw [Nat.totient_prime_pow_succ hℓ, mul_comm]
      exact mul_dvd_mul_left _ (pow_dvd_pow ℓ r.le_succ)
  · rw [MonoidHom.ker_comp_of_injective _ _ hψ]
    have hc : (ℓ ^ j).Coprime (ℓ - 1) := Nat.Coprime.pow_left j
      ((Nat.coprime_self_sub_right hℓ.one_le).2 (Nat.coprime_one_right ℓ))
    exact dvd_relIndex_pow _ hd hc _ (locDvd_ker hL hζ hv w hw)

theorem exists_char {M j r : ℕ} [NeZero M] {ζ : Ω} (hζ : IsPrimitiveRoot ζ M) {T : Finset PQ}
    (s : Finset ℕ) (hs : ∀ ℓ ∈ s, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ r ∣ M ∧ Lvl ℓ j r T) :
    ∃ f : (Ω ≃ₐ[ℚ] Ω) →* ℂˣ, (∀ x, f x ^ (∏ ℓ ∈ s, ℓ) ^ r = 1) ∧
      ∀ ℓ ∈ s, ∀ v ∈ T, LocDvd f.ker v (ℓ ^ j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ ↦ by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert ℓ s hℓs ih =>
    obtain ⟨hℓ, h2, hdvd, hL⟩ := hs ℓ (Finset.mem_insert_self _ _)
    have hs' := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨f, hf, hf'⟩ := ih hs'
    obtain ⟨χ, hχ, hχ'⟩ := exists_char_pow hℓ h2 hL
      (hζ.pow (NeZero.pos M) (Nat.div_mul_cancel hdvd).symm)
    have hc : (ℓ ^ r).Coprime ((∏ q ∈ s, q) ^ r) := Nat.Coprime.pow _ _ <|
      Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hℓ (hs' q hq).1).2
        fun e ↦ hℓs (e ▸ hq)
    refine ⟨χ * f, fun x ↦ ?_, fun q hq v hv ↦ ?_⟩
    · rw [Finset.prod_insert hℓs, mul_pow, MonoidHom.mul_apply, mul_pow, pow_mul, hχ, one_pow,
        mul_comm (ℓ ^ r), pow_mul, hf, one_pow, one_mul]
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · exact (hχ' v hv).mono (ker_mul_le hχ hf hc)
      · exact (hf' q hq v hv).mono (mul_comm f χ ▸ ker_mul_le hf hχ hc.symm)

end Fld

/-- A cyclic extension of odd degree whose local degrees above `T` are divisible by `n`. -/
theorem exists_cyc {n : ℕ} (hn : Odd n) (T : Finset PQ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsGalois ℚ K ∧ IsCyclic (K ≃ₐ[ℚ] K) ∧
      Odd (Module.finrank ℚ K) ∧ ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ T →
        n ∣ Module.finrank ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion K) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hev : ∀ᶠ r in Filter.atTop, ∀ ℓ ∈ n.primeFactors, Lvl ℓ n r T :=
    (Filter.eventually_all_finset _).2 fun ℓ hℓ ↦ (Filter.eventually_all_finset _).2 fun v _ ↦
      IsCyclotomicExtension.eventually_pow_dvd_ramificationIdx_mul_inertiaDeg.{0}
        (Nat.prime_of_mem_primeFactors hℓ) n v
  obtain ⟨r, hr⟩ := hev.exists
  have : NeZero (n ^ r) := ⟨pow_ne_zero r hn0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) (n ^ r)
  let Ω := adjoin ℚ {ξ}
  have : IsCyclotomicExtension {n ^ r} ℚ Ω := hξ.isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ Ω := IsCyclotomicExtension.finiteDimensional {n ^ r} ℚ Ω
  have : NumberField Ω := ⟨⟩
  have : IsGalois ℚ Ω := IsCyclotomicExtension.isGalois {n ^ r} ℚ Ω
  obtain ⟨f, hf, hf'⟩ := exists_char (IsCyclotomicExtension.zeta_spec (n ^ r) ℚ Ω)
    n.primeFactors fun ℓ hℓ ↦ by
      have hp := Nat.prime_of_mem_primeFactors hℓ
      have hd := Nat.dvd_of_mem_primeFactors hℓ
      exact ⟨hp, fun e ↦ (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 (e ▸ hd)),
        pow_dvd_pow_of_dvd hd r, hr ℓ hℓ⟩
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : IsCyclic ((Ω ≃ₐ[ℚ] Ω) ⧸ f.ker) :=
    isCyclic_of_injective (QuotientGroup.quotientKerEquivRange f).toMonoidHom
      (QuotientGroup.quotientKerEquivRange f).injective
  refine ⟨fixedField f.ker, inferInstance, inferInstance, inferInstance,
    isCyclic_of_surjective (IsGalois.normalAutEquivQuotient f.ker).toMonoidHom
      (IsGalois.normalAutEquivQuotient f.ker).surjective, ?_, fun w hw ↦ ?_⟩
  · rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, Subgroup.index_ker]
    refine Odd.of_dvd_nat (Odd.pow (n := r) ?_) (card_range_dvd hf)
    exact hn.of_dvd_nat (Nat.prod_primeFactors_dvd n)
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    rcases k with _ | k
    · simp
    have hpn : p ∣ n := (dvd_pow_self p k.succ_ne_zero).trans hk
    have hkn : k + 1 ≤ n := (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd hn.pos hk)
    exact (pow_dvd_pow p hkn).trans
      (dvd_finrank_fixed (hf' p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn0⟩) _ hw) w)

open LayerPart.EM in
theorem split_of_dvd {n : ℕ} [NeZero n] (hn : Odd n) {F K D : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] (hD : Module.finrank F D = n ^ 2)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) ∈ (finite_not_split hD).toFinset →
      n ∣ Module.finrank ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K)) :
    Nonempty (K ⊗[F] D ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  obtain ⟨E, _, _, hE, ⟨ι⟩⟩ := exists_galois F D (L := K)
  obtain ⟨Φ⟩ := nonempty_mat hD hE
  have : NumberField E := .of_module_finite F E
  let _ : Algebra K E := ι.toRingHom.toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algHom ι
  refine nonempty_mat hD (split_of_triv Φ (restrict_triv K _ (brLocalization_injective K ?_)))
  rw [map_zero]
  have hx := br_pow _ (pow_triv Φ)
  refine loc_eq_zero _ hn (by rw [← map_nsmul, hx, map_zero]) fun w ↦ ?_
  let v := w.under (𝓞 F)
  rw [brBaseChange_brBaseChange F K (w.adicCompletion K),
    ← brBaseChange_brBaseChange F (v.adicCompletion F) (w.adicCompletion K)]
  by_cases hv : v ∈ (finite_not_split hD).toFinset
  · exact brBaseChange_eq_zero_of_dvd_finrank _ _ (h w hv) _ (by rw [← map_nsmul, hx, map_zero])
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_isEmpty_iff] at hv
    rw [baseChange_br_loc _ v (dies hD Φ (LayerPart.Ord.restrictHom hv.some)), map_zero]

open LayerPart.EM in
/-- A cyclic extension of odd degree splitting `D`. -/
theorem exists_split {n : ℕ} [NeZero n] (hn : Odd n) (D : Type) [DivisionRing D] [Algebra ℚ D]
    [Algebra.IsCentral ℚ D] [FiniteDimensional ℚ D] (hD : Module.finrank ℚ D = n ^ 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsGalois ℚ K ∧ IsCyclic (K ≃ₐ[ℚ] K) ∧
      Odd (Module.finrank ℚ K) ∧ Nonempty (K ⊗[ℚ] D ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  obtain ⟨K, _, _, h1, h2, h3, h4⟩ := exists_cyc hn (finite_not_split hD).toFinset
  exact ⟨K, inferInstance, inferInstance, h1, h2, h3, split_of_dvd hn hD h4⟩

end
end Inputs.AM
