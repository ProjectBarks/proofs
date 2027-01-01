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
public import DegreeSixKernel.KernelCore.EM.Glob
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! A totally complex cyclic extension splitting a division algebra of degree 6. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain TauCeti.NumberField IntermediateField TauCeti.ClassFieldTheory TensorProduct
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

/-- Losing at most a factor `2` in the local degree. -/
theorem dvd_relIndex_two {C' E' : Type} [Group C'] [Finite C'] [Group E'] (ρ : G →* C') (χ : C' →* E')
    (h2 : Nat.card χ.ker ∣ 2) {j : ℕ} (D : Subgroup G) (h : 2 ^ (j + 1) ∣ ρ.ker.relIndex D) :
    2 ^ j ∣ (χ.comp ρ).ker.relIndex D := by
  set H := (χ.comp ρ).ker
  have hle : ρ.ker ≤ H := fun x hx ↦ by
    rw [MonoidHom.mem_ker] at hx ⊢; simp [hx]
  rw [← inf_eq_left.2 hle, ← Subgroup.relIndex_inf_mul_relIndex, pow_succ'] at h
  have h3 : ρ.ker.relIndex (H ⊓ D) ∣ 2 := by
    rw [Subgroup.relIndex_ker]
    refine (Subgroup.card_dvd_of_le (K := χ.ker) ?_).trans h2
    rintro _ ⟨x, hx, rfl⟩; exact hx.1
  exact (mul_dvd_mul_iff_left two_ne_zero).1 (h.trans (mul_dvd_mul_right h3 _))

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

theorem exists_char_two {j r : ℕ} {T : Finset PQ}
    (hL : Lvl 2 (j + 1) (r + 3) T) {ζ : Ω} (hζ : IsPrimitiveRoot ζ (2 ^ (r + 3))) :
    ∃ χ : (Ω ≃ₐ[ℚ] Ω) →* ℂˣ, (∀ x, χ x ^ 2 ^ (r + 3) = 1) ∧ (∀ v ∈ T, LocDvd χ.ker v (2 ^ j)) ∧
      ∀ (w : InfinitePlace Ω) (hw : w.IsRamified ℚ), complexConjugationAt ℚ w hw ∉ χ.ker := by
  have : NeZero (2 ^ (r + 3)) := ⟨by positivity⟩
  obtain ⟨χ, _, hχneg, hχker⟩ := TauCeti.CharacterModule.exists_character_units_two_pow r
  let f := χ.toMultiplicativeRight
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : IsCyclic f.range := AddCircle.isCyclic_of_finite_multiplicative _ f.range
  obtain ⟨ψ, hψ⟩ := exists_inj (C := f.range)
  let g := ψ.comp f.rangeRestrict
  have hg : ∀ u, g u = 1 ↔ χ (Additive.ofMul u) = 0 := fun u ↦ by
    rw [MonoidHom.comp_apply, map_eq_one_iff _ hψ, ← MonoidHom.mem_ker, MonoidHom.ker_rangeRestrict,
      MonoidHom.mem_ker]
    simp [f]
  have hcard : Nat.card (ZMod (2 ^ (r + 3)))ˣ = 2 ^ (r + 2) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  refine ⟨g.comp (hζ.autToPow ℚ), fun x ↦ ?_, fun v hv w hw ↦ ?_, fun w hw hc ↦ ?_⟩
  · rw [MonoidHom.comp_apply, ← map_pow, ← map_one g]
    refine congrArg g (orderOf_dvd_iff_pow_eq_one.1 ((_root_.orderOf_dvd_natCard _).trans ?_))
    rw [hcard]; exact pow_dvd_pow 2 (by omega)
  · refine dvd_relIndex_two _ g ?_ _ (locDvd_ker hL hζ hv w hw)
    have h1 : Nat.card g.ker ∣ 2 ^ (r + 2) := hcard ▸ Subgroup.card_subgroup_dvd_card _
    have h3 : Nat.card g.ker ≤ 2 := by
      let i : g.ker → χ.ker := fun u ↦ ⟨Additive.ofMul u.1, (hg _).1 u.2⟩
      have hi : Function.Injective i := fun u u' e ↦
        Subtype.ext (Additive.ofMul.injective (congrArg (fun z : χ.ker ↦ z.1) e))
      exact (Nat.card_le_card_of_injective i hi).trans hχker
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    rw [hi] at h3 ⊢
    rcases i with _ | _ | i
    · simp
    · simp
    · have : 2 ^ 2 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · have := (hg _).1 (MonoidHom.mem_ker.1 hc)
    rw [hζ.autToPow_complexConjugationAt w hw] at this
    exact hχneg this

end Fld

/-- A totally complex cyclic extension whose local degrees above `T` are divisible by `6`. -/
theorem exists_cyc (T : Finset PQ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsGalois ℚ K ∧ IsCyclic (K ≃ₐ[ℚ] K) ∧
      IsTotallyComplex K ∧ ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 ℚ) ∈ T →
        6 ∣ Module.finrank ((w.under (𝓞 ℚ)).adicCompletion ℚ) (w.adicCompletion K) := by
  have hev : ∀ᶠ r in Filter.atTop, Lvl 3 1 (r + 3) T ∧ Lvl 2 2 (r + 3) T :=
    ((Filter.eventually_all_finset _).2 fun v _ ↦
      IsCyclotomicExtension.eventually_pow_dvd_ramificationIdx_mul_inertiaDeg.{0}
        Nat.prime_three 1 v).and
    ((Filter.eventually_all_finset _).2 fun v _ ↦
      IsCyclotomicExtension.eventually_pow_dvd_ramificationIdx_mul_inertiaDeg.{0}
        Nat.prime_two 2 v) |> (Filter.tendsto_add_atTop_nat 3).eventually
  obtain ⟨r, hr3, hr2⟩ := hev.exists
  have : NeZero (6 ^ (r + 3)) := ⟨pow_ne_zero _ (by norm_num)⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ)
    (6 ^ (r + 3))
  let Ω := adjoin ℚ {ξ}
  have : IsCyclotomicExtension {6 ^ (r + 3)} ℚ Ω := hξ.isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ Ω := IsCyclotomicExtension.finiteDimensional {6 ^ (r + 3)} ℚ Ω
  have : NumberField Ω := ⟨⟩
  have : IsGalois ℚ Ω := IsCyclotomicExtension.isGalois {6 ^ (r + 3)} ℚ Ω
  have hM : 6 ^ (r + 3) = 2 ^ (r + 3) * 3 ^ (r + 3) := by rw [← mul_pow]; norm_num
  have hζ := IsCyclotomicExtension.zeta_spec (6 ^ (r + 3)) ℚ Ω
  obtain ⟨f3, hf3, hf3'⟩ := exists_char_pow Nat.prime_three (by norm_num) hr3 (hζ.pow (NeZero.pos _) hM)
  obtain ⟨f2, hf2, hf2', hc⟩ := exists_char_two hr2
    (hζ.pow (NeZero.pos _) (hM.trans (mul_comm _ _)))
  have hcop : (2 ^ (r + 3)).Coprime (3 ^ (r + 3)) := Nat.Coprime.pow _ _ (by norm_num)
  have hle2 := ker_mul_le hf2 hf3 hcop
  have hle3 := ker_mul_le hf3 hf2 hcop.symm
  rw [mul_comm f3] at hle3
  set f := f2 * f3
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : IsCyclic ((Ω ≃ₐ[ℚ] Ω) ⧸ f.ker) :=
    isCyclic_of_injective (QuotientGroup.quotientKerEquivRange f).toMonoidHom
      (QuotientGroup.quotientKerEquivRange f).injective
  have : IsTotallyComplex Ω := nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (lt_of_lt_of_le (by norm_num : 2 < 6)
      (Nat.le_self_pow (by omega) 6)) hζ)
  refine ⟨fixedField f.ker, inferInstance, inferInstance, inferInstance,
    isCyclic_of_surjective (IsGalois.normalAutEquivQuotient f.ker).toMonoidHom
      (IsGalois.normalAutEquivQuotient f.ker).surjective,
    isTotallyComplex_fixedField_of_complexConjugationAt_notMem ℚ f.ker
      fun w hw h ↦ hc w hw (hle2 h), fun w hw ↦ ?_⟩
  exact dvd_finrank_fixed (e := 6) (fun u hu ↦ Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 3)
    (by norm_num) (by simpa using (hf2' _ hw).mono hle2 u hu)
    (by simpa using (hf3' _ hw).mono hle3 u hu)) w

open KernelCore.EM in
theorem split_of_dvd {n : ℕ} [NeZero n] {F K D : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K] [DivisionRing D] [Algebra F D]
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
  refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun w ↦
    brCompletion_eq_zero_of_isComplex w (IsTotallyComplex.isComplex w) _)
  rw [brLocalization_fst_apply, Prod.fst_zero, DFinsupp.zero_apply]
  let v := w.under (𝓞 F)
  rw [brBaseChange_brBaseChange F K (w.adicCompletion K),
    ← brBaseChange_brBaseChange F (v.adicCompletion F) (w.adicCompletion K)]
  by_cases hv : v ∈ (finite_not_split hD).toFinset
  · exact brBaseChange_eq_zero_of_dvd_finrank _ _ (h w hv) _ (by rw [← map_nsmul, hx, map_zero])
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_isEmpty_iff] at hv
    rw [baseChange_br_loc _ v (dies hD Φ (KernelCore.Ord.restrictHom hv.some)), map_zero]

open KernelCore.EM in
/-- A totally complex cyclic extension splitting `D`. -/
theorem exists_split (D : Type) [DivisionRing D] [Algebra ℚ D]
    [Algebra.IsCentral ℚ D] [FiniteDimensional ℚ D] (hD : Module.finrank ℚ D = 6 ^ 2) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsGalois ℚ K ∧ IsCyclic (K ≃ₐ[ℚ] K) ∧
      Nonempty (K ⊗[ℚ] D ≃ₐ[K] Matrix (Fin 6) (Fin 6) K) := by
  obtain ⟨K, _, _, h1, h2, h3, h4⟩ := exists_cyc (finite_not_split hD).toFinset
  exact ⟨K, inferInstance, inferInstance, h1, h2, split_of_dvd hD h4⟩

end
end KernelCore.AM
end
