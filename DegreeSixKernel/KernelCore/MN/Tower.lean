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
public import DegreeSixKernel.KernelCore.MN.Comp
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # An adaptive multinorm principle over `ℚ` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.MN

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial IntermediateField TauCeti TauCeti.ClassFieldTheory
open scoped Pointwise AdicCompletionExtension

noncomputable section
/-- The norm on units. -/
abbrev nU (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] : Kˣ →* Fˣ :=
  Units.map (Algebra.norm F)

theorem nU_nU (F K : Type) {L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] [FiniteDimensional F K] [FiniteDimensional K L]
    (x : Lˣ) : nU F (nU K x) = nU F x :=
  Units.ext (Algebra.norm_norm (R := F) (S := K))

theorem isGalois_sf {F : Type} [Field F] [CharZero F] (f : F[X]) : IsGalois F f.SplittingField :=
  {}

/-- `g` splits completely at `v`. -/
def SplAt (g : ℚ[X]) (v : Pl ℚ) : Prop := (g.map (algebraMap ℚ (v.adicCompletion ℚ))).Splits

/-- Deep elements of every field containing a root of `g` have norm in `A`. -/
def Good (m j : ℕ) (A : Subgroup ℚˣ) (g : ℚ[X]) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (θ : K), aeval θ g = 0 →
    ∀ a : Kˣ, Nr m j (a : K) → nU ℚ a ∈ A

/-- Deep elements of `F`, totally positive unless `free`, have norm in `A`. -/
def Reach (m : ℕ) (A : Subgroup ℚˣ) (free : Prop) (F : Type) [Field F] [NumberField F] :
    Prop :=
  ∃ k : ℕ, ∀ c : Fˣ, Nr m k (c : F) → free ∨ TPos (c : F) → nU ℚ c ∈ A

/-- A field containing a square root of `-1` has no real embedding. -/
theorem isEmpty_real {K : Type} [Field K] {ι : K} (h : ι * ι = -1) : IsEmpty (K →+* ℝ) :=
  ⟨fun σ ↦ by
    have := congrArg σ h
    rw [map_mul, map_neg, map_one] at this
    nlinarith [mul_self_nonneg (σ ι)]⟩

/-- The oracle in polynomial form. -/
def OracleP (m : ℕ) (A : Subgroup ℚˣ) : Prop :=
  ∀ T : Finset (Pl ℚ), (∀ v ∈ T, ¬ Abv m v) →
    ∃ (g : ℚ[X]) (j : ℕ), g.natDegree ≠ 0 ∧ (∀ v ∈ T, SplAt g v) ∧ Good m j A g

section Step

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem SplAt.up {g : ℚ[X]} {u : Pl F} (h : SplAt g (u.under (𝓞 ℚ))) :
    ((g.map (algebraMap ℚ F)).map (algebraMap F (u.adicCompletion F))).Splits := by
  have := h.map (algebraMap ((u.under (𝓞 ℚ)).adicCompletion ℚ) (u.adicCompletion F))
  rw [Polynomial.map_map] at this ⊢
  rwa [Subsingleton.elim ((algebraMap F (u.adicCompletion F)).comp (algebraMap ℚ F)) _]

theorem exists_root_sf {g : ℚ[X]} (hg : g.natDegree ≠ 0) :
    ∃ θ : (g.map (algebraMap ℚ F)).SplittingField, aeval θ g = 0 := by
  obtain ⟨θ, hθ⟩ := exists_root (SplittingField.splits (g.map (algebraMap ℚ F)))
    (by rwa [natDegree_map])
  exact ⟨θ, by rwa [aeval_map_algebraMap] at hθ⟩

/-- A cyclic extension of prime degree fails to split at some place outside `m`. -/
theorem exists_not_spl [IsGalois F K] (hK : (Module.finrank F K).Prime) {m : ℕ} (hm : m ≠ 0) :
    ∃ u : Pl F, ¬ Abv m u ∧ ¬ Spl F K u := by
  have : Fact (Nat.card (K ≃ₐ[F] K)).Prime := ⟨(IsGalois.card_aut_eq_finrank F K).symm ▸ hK⟩
  have := isCyclic_of_prime hK
  by_contra! h
  refine hK.ne_one (finrank_eq_one_of_stabilizer_eq_bot (abvSet F m) fun u hu ↦ ?_)
  obtain ⟨φ⟩ := h u fun h' ↦ hu ((mem_abvSet hm).2 h')
  obtain ⟨w, hw, φ', -⟩ := exists_algHom_adicCompletion_eq K u φ
  refine ⟨⟨w, hw⟩, Subgroup.card_eq_one.1 ?_⟩
  rw [card_stabilizer_eq_finrank_adicCompletion u w]
  have hb : Function.Bijective φ' :=
    ⟨φ'.toRingHom.injective, fun y ↦ ⟨algebraMap _ _ y, φ'.commutes y⟩⟩
  rw [(AlgEquiv.ofBijective φ' hb).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- One step down a tower. -/
theorem reach_step [IsGalois F K] {m : ℕ} {A : Subgroup ℚˣ} (hm : m ≠ 0)
    (hO : OracleP m A) (hK : (Module.finrank F K).Prime) {free : Prop}
    (hodd : free → Odd (Module.finrank F K)) (hreal : free ∨ IsEmpty (K →+* ℝ))
    (hR : Reach m A free K) : Reach m A free F := by
  classical
  have := isCyclic_of_prime hK
  have := isAbelianGalois_of_isCyclic (F := F) (L := K)
  obtain ⟨C⟩ := nonempty_cyc F K
  obtain ⟨k₁, hk₁⟩ := hR
  obtain ⟨b, hb⟩ := C.adjust hm
  obtain ⟨k₂, hk₂⟩ := exists_mem_LN (F := F) (L := K) hm
  obtain ⟨u₀, hu₀, hu₀'⟩ := exists_not_spl hK hm
  refine ⟨k₂ + (b + k₁ + 1) + 1, fun c hc hpos ↦ ?_⟩
  let T : Finset (Pl ℚ) := (insert u₀ (bad K m c)).image fun u ↦ u.under (𝓞 ℚ)
  obtain ⟨g, j, hg, hT, hG⟩ := hO T fun v hv ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [abv_under]
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hu₀
    · exact (mem_bad.1 hu).1
  let M := (g.map (algebraMap ℚ F)).SplittingField
  have : IsGalois F M := isGalois_sf _
  have hspl : ∀ u ∈ insert u₀ (bad K m c), Spl F M u := fun u hu ↦
    ⟨SplittingField.lift _ (hT _ (Finset.mem_image_of_mem _ hu)).up⟩
  have hne : IsEmpty (K →ₐ[F] M) :=
    ⟨fun φ ↦ hu₀' ⟨(hspl u₀ (Finset.mem_insert_self _ _)).some.comp φ⟩⟩
  obtain ⟨θ, hθ⟩ := exists_root_sf (F := F) hg
  refine with_comp F K M fun E _ _ _ _ _ _ _ hE ↦ ?_
  have := hE.isGalois F
  have := hE.isCyclic F
  have := isAbelianGalois_of_isCyclic (F := M) (L := E)
  have hEp : (Module.finrank M E).Prime := by
    rcases (Nat.dvd_prime hK).1 (hE.dvd F) with h1 | h1
    · exfalso
      let e := AlgEquiv.ofBijective (Algebra.ofId M E)
        (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1)
      exact hne.false ((e.symm.toAlgHom.restrictScalars F).comp (IsScalarTower.toAlgHom F K E))
    · exact h1 ▸ hK
  obtain ⟨a, d, had, hd⟩ := binorm (E := E) (k := max j (b + k₁ + 1)) hm hK hEp hne
    (hpos.elim (fun h ↦ infN_of_odd (hodd h) c) infN_of_tpos)
    (hk₂ c (hc.mono (by omega))) fun v hv ↦ hspl v (Finset.mem_insert_of_mem hv)
  have e2 : nU F a * nU F d = c := had
  have ha : nU F a = c / nU F d := eq_div_iff_mul_eq'.2 e2
  have hna : Nr m (b + k₁ + 1) (nU F a : F) := by
    rw [ha, Units.val_div_eq_div_val]
    exact (hc.mono (by omega)).div (hd.mono (le_max_right _ _)).norm_gal (by omega)
  obtain ⟨a', ha', hna'⟩ := hb k₁ a (nU F a) rfl hna
  have ha0 : a' ≠ 0 := fun h ↦ (nU F a).ne_zero (by rw [← ha', h, Algebra.norm_zero])
  have e1 : nU F (Units.mk0 a' ha0) = nU F a := Units.ext ha'
  rw [← e2, map_mul, ← e1, nU_nU, nU_nU]
  exact mul_mem (hk₁ _ hna' (hreal.imp_right fun h σ ↦ h.elim σ)) (hG M θ hθ d (hd.mono (le_max_left _ _)))

end Step

theorem finrank_fixed {F P : Type} [Field F] [NumberField F] [Field P] [NumberField P]
    [Algebra F P] [IsGalois F P] (H : Subgroup (P ≃ₐ[F] P)) :
    Module.finrank F (fixedField H) = H.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField]

/-- Climbing a tower of prime power degree. For `ℓ = 2` the first step adjoins a square root
of `-1`. -/
theorem reach_tower {P : Type} [Field P] [NumberField P] {m j ℓ : ℕ} {A : Subgroup ℚˣ}
    (hm : m ≠ 0) (hO : OracleP m A) (hℓ : ℓ.Prime) {g : ℚ[X]}
    (hG : Good m j A g) {θ : P} (hθ : aeval θ g = 0) {ι : P} (hι : ι * ι = -1) (r : ℕ) :
    ∀ (F : Type) [Field F] [NumberField F] [Algebra F P] [IsGalois F P],
      Module.finrank F P = ℓ ^ r → Reach m A (Odd ℓ) F := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  induction r with
  | zero =>
    intro F _ _ _ _ hr
    rw [pow_zero] at hr
    obtain ⟨θ', rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hr).2 θ
    rw [aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap F P).injective] at hθ
    exact ⟨j, fun c hc _ ↦ hG F θ' hθ c hc⟩
  | succ r ih =>
    intro F _ _ _ _ hr
    have hc : Nat.card (P ≃ₐ[F] P) = ℓ ^ (r + 1) := by rw [IsGalois.card_aut_eq_finrank, hr]
    have hp : IsPGroup ℓ (P ≃ₐ[F] P) := IsPGroup.of_card hc
    have : Group.IsNilpotent (P ≃ₐ[F] P) := hp.isNilpotent
    have : Nontrivial (P ≃ₐ[F] P) := Finite.one_lt_card_iff_nontrivial.1
      (hc ▸ Nat.one_lt_pow (Nat.succ_ne_zero r) hℓ.one_lt)
    obtain ⟨H, hH, hfix⟩ : ∃ H : Subgroup (P ≃ₐ[F] P), IsCoatom H ∧
        (Odd ℓ ∨ ∀ σ ∈ H, σ ι = ι) := by
      let H₀ := MulAction.stabilizer (P ≃ₐ[F] P) ι
      have hH₀ : ∀ σ ∈ H₀, σ ι = ι := fun σ h ↦ h
      rcases eq_top_or_exists_le_coatom H₀ with h | ⟨H, h, hle⟩
      · obtain ⟨H, hH, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (P ≃ₐ[F] P))).resolve_left
          bot_ne_top
        exact ⟨H, hH, Or.inr fun σ _ ↦ hH₀ σ (h ▸ Subgroup.mem_top σ)⟩
      by_cases h2 : Odd ℓ
      · exact ⟨H, h, Or.inl h2⟩
      refine ⟨H, h, Or.inr fun σ hσ ↦ hH₀ σ ?_⟩
      have hidx : H.index = 2 := by
        rw [hp.isCoatom_iff_index_eq_prime.1 h, hℓ.even_iff.1 (Nat.not_odd_iff_even.1 h2)]
      obtain ⟨τ, hτ⟩ : ∃ τ, τ ∉ H := by
        by_contra! h'
        exact h.1 (eq_top_iff.2 fun τ _ ↦ h' τ)
      have hneg : ∀ ρ : P ≃ₐ[F] P, ρ ∉ H₀ → ρ ι = -ι := fun ρ hρ ↦
        (mul_self_eq_mul_self_iff.1 (by rw [← map_mul, hι, map_neg, map_one])).resolve_left hρ
      have hle' : H₀ ≤ H := hle
      by_contra hσ0
      have : τ⁻¹ * σ ∈ H₀ := by
        change (τ⁻¹ * σ) ι = ι
        rw [AlgEquiv.mul_apply, hneg σ hσ0, ← hneg τ fun h' ↦ hτ (hle' h')]
        exact τ.symm_apply_apply ι
      exact hτ (by simpa using H.mul_mem hσ (H.inv_mem (hle' this)))
    have : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hH
    have hK : Module.finrank F (fixedField H) = ℓ := by
      rw [finrank_fixed]; exact hp.isCoatom_iff_index_eq_prime.1 hH
    have hP : Module.finrank (fixedField H) P = ℓ ^ r := by
      have := Module.finrank_mul_finrank F (fixedField H) P
      rw [hK, hr, pow_succ'] at this
      exact Nat.eq_of_mul_eq_mul_left hℓ.pos this
    refine reach_step hm hO (hK ▸ hℓ) (fun h ↦ hK ▸ h) (hfix.imp_right fun h ↦ ?_)
      (ih (fixedField H) hP)
    exact isEmpty_real (ι := ⟨ι, (mem_fixedField_iff _ _).2 h⟩) (Subtype.ext hι)

/-- For each prime `ℓ`, some power prime to `ℓ` of every deep positive `c` lies in `A`. -/
theorem exists_pow_mem {m j ℓ : ℕ} {A : Subgroup ℚˣ} (hm : m ≠ 0) (hO : OracleP m A)
    (hℓ : ℓ.Prime) {g : ℚ[X]} (hg : g.natDegree ≠ 0) (hG : Good m j A g) :
    ∃ d k : ℕ, ¬ ℓ ∣ d ∧ ∀ c : ℚˣ, Nr m k (c : ℚ) → Odd ℓ ∨ 0 < (c : ℚ) → c ^ d ∈ A := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let g' : ℚ[X] := g * (X ^ 2 + 1)
  let P := g'.SplittingField
  have : IsGalois ℚ P := isGalois_sf _
  have hq : (X ^ 2 + 1 : ℚ[X]).natDegree ≠ 0 := by
    rw [show (X ^ 2 + 1 : ℚ[X]) = X ^ 2 + C 1 by rw [C_1], natDegree_X_pow_add_C]; norm_num
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg)
  have hq0 : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hq)
  have hs := SplittingField.splits g'
  have hs0 : (g'.map (algebraMap ℚ P)) ≠ 0 := Polynomial.map_ne_zero (mul_ne_zero hg0 hq0)
  have hs1 := hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_right g (X ^ 2 + 1)))
  have hs2 := hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_left (X ^ 2 + 1) g))
  obtain ⟨θ, hθ⟩ := exists_root hs1 hg
  obtain ⟨ι, hι⟩ := exists_root hs2 hq
  have hι' : ι * ι = -1 := by
    simp only [map_add, map_pow, aeval_X, map_one] at hι
    linear_combination hι
  obtain ⟨S⟩ : Nonempty (Sylow ℓ (P ≃ₐ[ℚ] P)) := inferInstance
  obtain ⟨r, hr⟩ := S.isPGroup'.exists_card_eq
  obtain ⟨k, hk⟩ := reach_tower hm hO hℓ hG hθ hι' r (fixedField S.toSubgroup)
    (by rw [finrank_fixedField_eq_card]; exact hr)
  refine ⟨S.toSubgroup.index, k, S.not_dvd_index, fun c hc hpos ↦ ?_⟩
  have := hk (Units.map (algebraMap ℚ (fixedField S.toSubgroup)).toMonoidHom c)
    (nr_algebraMap_iff.2 hc) (hpos.imp_right fun hpos σ ↦ by
      change 0 < σ (algebraMap ℚ _ (c : ℚ))
      rw [eq_ratCast, map_ratCast]; exact_mod_cast hpos)
  convert this using 1
  ext
  change _ = Algebra.norm ℚ (algebraMap ℚ (fixedField S.toSubgroup) c)
  rw [Algebra.norm_algebraMap, finrank_fixed]; simp

/-- The norm of a deep element is deep. -/
theorem Nr.norm' {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K]
    {m k : ℕ} {x : K} (h : Nr m k x) : Nr m k (Algebra.norm L x) := by
  let pb := Field.powerBasisOfFiniteOfSeparable L K
  have hi : IsIntegral L pb.gen := .of_finite L _
  let E := (minpoly L pb.gen).SplittingField
  have : IsGalois L E := isGalois_sf _
  obtain ⟨y, hy⟩ := exists_root (SplittingField.splits (minpoly L pb.gen))
    (minpoly.natDegree_pos hi).ne'
  let φ : K →ₐ[L] E := pb.lift y hy
  let _ : Algebra K E := φ.toRingHom.toAlgebra
  have : IsScalarTower L K E := .of_algebraMap_eq' φ.comp_algebraMap.symm
  exact h.norm E

/-- `g` is the minimal polynomial of a generator of a field whose deep elements have norm
in `A`. -/
theorem good_minpoly {m j : ℕ} {A : Subgroup ℚˣ} {L : Type} [Field L] [NumberField L]
    (pb : PowerBasis ℚ L) (hL : ∀ a : Lˣ, Nr m j (a : L) → nU ℚ a ∈ A) :
    Good m j A (minpoly ℚ pb.gen) := by
  intro K _ _ θ hθ a ha
  let φ : L →ₐ[ℚ] K := pb.lift θ hθ
  let _ : Algebra L K := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ L K := .of_algebraMap_eq' φ.comp_algebraMap.symm
  rw [← nU_nU ℚ L]
  exact hL _ ha.norm'

theorem mem_of_forall_pow {G : Type} [CommGroup G] {A : Subgroup G} {c : G} {n : ℕ}
    (hn : n ≠ 0) (hc : c ^ n ∈ A) (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ∃ d, ¬ ℓ ∣ d ∧ c ^ d ∈ A) :
    c ∈ A := by
  have key : ∀ e, c ^ e ∈ A ↔ orderOf (c : G ⧸ A) ∣ e := fun e ↦ by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have h1 : orderOf (c : G ⧸ A) = 1 := by
    by_contra h1
    obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨d, hd', hcd⟩ := h ℓ hℓ (hd.trans ((key n).1 hc))
    exact hd' (hd.trans ((key d).1 hcd))
  simpa using (key 1).2 (h1 ▸ dvd_rfl)

/-- **Adaptive multinorm principle**, polynomial form. -/
theorem multinormP {m n : ℕ} (hm : m ≠ 0) (hn0 : n ≠ 0) (j : ℕ) :
    ∃ k : ℕ, ∀ A : Subgroup ℚˣ, OracleP m A → (∀ c : ℚˣ, Nr m j (c : ℚ) → c ^ n ∈ A) →
      ∀ c : ℚˣ, Nr m k (c : ℚ) → Odd n ∨ 0 < (c : ℚ) → c ∈ A := by
  obtain ⟨b, hb⟩ := exists_deepen (K := ℚ) hm hn0
  refine ⟨b + j, fun A hO hpow c hc hpos ↦ ?_⟩
  obtain ⟨g, _, hg, -, hG⟩ := hO ∅ (by simp)
  have hex : ∀ ℓ : ℕ, ∃ d k : ℕ, ℓ.Prime → ℓ ∣ n →
      ¬ ℓ ∣ d ∧ ∀ c : ℚˣ, Nr m k (c : ℚ) → Odd ℓ ∨ 0 < (c : ℚ) → c ^ d ∈ A := fun ℓ ↦ by
    by_cases h : ℓ.Prime ∧ ℓ ∣ n
    · obtain ⟨d, k, h1, h2⟩ := exists_pow_mem hm hO h.1 hg hG
      exact ⟨d, k, fun _ _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose d k hdk using hex
  obtain ⟨q, hq, hcq⟩ := hb j c hc (j + n.primeFactors.sup k + 1)
  obtain ⟨q, hq, hcq⟩ : ∃ q' : ℚˣ, Nr m j (q' : ℚ) ∧
      Nr m (j + n.primeFactors.sup k + 1) ((c * q' ^ n : ℚˣ) : ℚ) := by
    by_cases hq0 : q = 0
    · exact ⟨1, nr_one, fun v hv ↦ (nr_ne_zero hcq (by omega) ⟨v, hv⟩ (by simp [hq0, hn0])).elim⟩
    · exact ⟨Units.mk0 q hq0, hq, by simpa using hcq⟩
  have hqpos : Odd n ∨ 0 < ((c * q ^ n : ℚˣ) : ℚ) := by
    rcases Nat.even_or_odd n with he | ho
    · refine Or.inr ?_
      rw [Units.val_mul, Units.val_pow_eq_pow_val]
      exact mul_pos (hpos.resolve_left (Nat.not_odd_iff_even.2 he)) (he.pow_pos q.ne_zero)
    · exact Or.inl ho
  refine (Subgroup.mul_mem_cancel_right A (hpow q hq)).1
    (mem_of_forall_pow hn0 (hpow _ (hcq.mono (by omega))) fun ℓ hℓ hd ↦ ?_)
  obtain ⟨h1, h2⟩ := hdk ℓ hℓ hd
  have := Finset.le_sup (f := k) (Nat.mem_primeFactors.2 ⟨hℓ, hd, hn0⟩)
  exact ⟨d ℓ, h1, h2 _ (hcq.mono (by omega)) (hqpos.imp_left fun h ↦ h.of_dvd_nat hd)⟩

/-- For every finite set `T` of places outside `m` there are a number field `L`, generated by
an element whose minimal polynomial splits completely at each place of `T`, and a depth `j`
such that the norms of the elements of `L` that are `≡ 1 mod m ^ j` lie in `A`. -/
def OracleV (m : ℕ) (A : Subgroup ℚˣ) : Prop :=
  ∀ T : Finset (Pl ℚ), (∀ v ∈ T, ¬ Abv m v) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (pb : PowerBasis ℚ L) (j : ℕ),
      (∀ v ∈ T, SplAt (minpoly ℚ pb.gen) v) ∧ ∀ a : Lˣ, Nr m j (a : L) → nU ℚ a ∈ A

/-- **Adaptive multinorm principle** with variable depth. -/
theorem multinormV {m n : ℕ} (hm : m ≠ 0) (hn0 : n ≠ 0) (j : ℕ) :
    ∃ k : ℕ, ∀ A : Subgroup ℚˣ, OracleV m A → (∀ c : ℚˣ, Nr m j (c : ℚ) → c ^ n ∈ A) →
      ∀ c : ℚˣ, Nr m k (c : ℚ) → Odd n ∨ 0 < (c : ℚ) → c ∈ A := by
  obtain ⟨k, hk⟩ := multinormP hm hn0 j
  refine ⟨k, fun A hO ↦ hk A fun T hT ↦ ?_⟩
  obtain ⟨L, _, _, pb, j, h1, h2⟩ := hO T hT
  exact ⟨_, j, (minpoly.natDegree_pos (.of_finite ℚ _)).ne', h1, good_minpoly pb h2⟩

/-- `OracleV` with a fixed depth `j`. -/
def Oracle (m j : ℕ) (A : Subgroup ℚˣ) : Prop :=
  ∀ T : Finset (Pl ℚ), (∀ v ∈ T, ¬ Abv m v) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (pb : PowerBasis ℚ L),
      (∀ v ∈ T, SplAt (minpoly ℚ pb.gen) v) ∧ ∀ a : Lˣ, Nr m j (a : L) → nU ℚ a ∈ A

/-- **Adaptive multinorm principle.** -/
theorem multinorm {m n : ℕ} (hm : m ≠ 0) (hn0 : n ≠ 0) (j : ℕ) :
    ∃ k : ℕ, ∀ A : Subgroup ℚˣ, Oracle m j A → (∀ c : ℚˣ, Nr m j (c : ℚ) → c ^ n ∈ A) →
      ∀ c : ℚˣ, Nr m k (c : ℚ) → Odd n ∨ 0 < (c : ℚ) → c ∈ A := by
  obtain ⟨k, hk⟩ := multinormV hm hn0 j
  refine ⟨k, fun A hO ↦ hk A fun T hT ↦ ?_⟩
  obtain ⟨L, _, _, pb, h1, h2⟩ := hO T hT
  exact ⟨L, inferInstance, inferInstance, pb, j, h1, h2⟩

end
end KernelCore.MN
end
