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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Residue maps `𝓞 K →+* ZMod p` and their behaviour in a simple extension of number fields. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LatticeDecay.Dn

open NumberField Module Polynomial

/-- Ring homomorphisms from the integers of `K` to `ZMod p`, i.e. primes of norm `p`. -/
abbrev Res (K : Type) [Field K] (p : ℕ) : Type := 𝓞 K →+* ZMod p

instance finite_res (K : Type) [Field K] [NumberField K] (p : ℕ) [NeZero p] :
    Finite (Res K p) := by
  let b := RingOfIntegers.basis K
  refine Finite.of_injective (fun (φ : Res K p) i => φ (b i)) fun φ ψ h => ?_
  have : φ.toIntAlgHom.toLinearMap = ψ.toIntAlgHom.toLinearMap := b.ext (congrFun h)
  exact RingHom.ext fun x => LinearMap.congr_fun this x

/-- Restriction of residue maps. -/
noncomputable def res (K : Type) {M : Type} [Field K] [Field M] [Algebra K M] {p : ℕ}
    (ψ : Res M p) : Res K p := ψ.comp (algebraMap (𝓞 K) (𝓞 M))

/-- Number of extensions of a residue map. -/
noncomputable def fib (M : Type) {K : Type} [Field K] [Field M] [Algebra K M] {p : ℕ}
    (φ : Res K p) : ℕ := Nat.card {ψ : Res M p // res K ψ = φ}

/-- `(discr K).natAbs ≤ R ^ [K : ℚ]`. -/
def DiscLe (K : Type) [Field K] [NumberField K] (R : ℕ) : Prop :=
  (discr K).natAbs ≤ R ^ finrank ℚ K

theorem DiscLe.mono {K : Type} [Field K] [NumberField K] {R R' : ℕ} (h : DiscLe K R)
    (h' : R ≤ R') : DiscLe K R' := le_trans h (Nat.pow_le_pow_left h' _)

theorem discLe_self (K : Type) [Field K] [NumberField K] : DiscLe K (discr K).natAbs :=
  Nat.le_self_pow finrank_pos.ne' _

section step
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem finsum_card {α : Type} [Finite α] (β : α → Type) [∀ a, Finite (β a)] :
    ∑ᶠ a, Nat.card (β a) = Nat.card (Σ a, β a) := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_sigma]

theorem card_res_eq_sum (p : ℕ) [NeZero p] :
    Nat.card (Res M p) = ∑ᶠ φ : Res K p, fib M φ := by
  unfold fib
  rw [finsum_card]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (res K)).symm

theorem fib_comp {N : Type} [Field N] [NumberField N] [Algebra M N] [Algebra K N]
    [IsScalarTower K M N] {p : ℕ} [NeZero p] (φ : Res K p) :
    fib N φ = ∑ᶠ ψ : {ψ : Res M p // res K ψ = φ}, fib N ψ.1 := by
  have hr : ∀ χ : Res N p, res K (res M χ) = res K χ := fun χ => by
    ext x; simp [res, ← IsScalarTower.algebraMap_apply]
  let f : {χ : Res N p // res K χ = φ} → {ψ : Res M p // res K ψ = φ} :=
    fun χ => ⟨res M χ.1, (hr _).trans χ.2⟩
  rw [show fib N φ = Nat.card (Σ ψ, {χ // f χ = ψ}) from
    Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, ← finsum_card]
  refine finsum_congr fun ψ => Nat.card_congr ⟨fun χ => ⟨χ.1.1, congrArg Subtype.val χ.2⟩,
    fun χ => ⟨⟨χ.1, by rw [← hr, χ.2, ψ.2]⟩, Subtype.ext χ.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem finsum_le_const {α : Type} [Finite α] (f : α → ℕ) (c : ℕ) (h : ∀ a, f a ≤ c) :
    ∑ᶠ a, f a ≤ c * Nat.card α := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, mul_comm]
  simpa using Finset.sum_le_card_nsmul Finset.univ f c fun a _ => h a

theorem const_le_finsum {α : Type} [Finite α] (f : α → ℕ) (c : ℕ) (h : ∀ a, c ≤ f a) :
    c * Nat.card α ≤ ∑ᶠ a, f a := by
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, mul_comm]
  simpa using Finset.card_nsmul_le_sum Finset.univ f c fun a _ => h a

/-- A natural number `m` killed by the conductor and the different of a simple extension. -/
theorem mem_conductor_different (α : 𝓞 M) (hα : Algebra.adjoin K {(α : M)} = ⊤)
    {P : (𝓞 K)[X]} (hP : aeval α P = 0) {m : ℕ} (hm : aeval α (derivative P) ∣ (m : 𝓞 M)) :
    (m : 𝓞 M) ∈ conductor (𝓞 K) α ∧ (m : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M) := by
  have : Module.Finite (𝓞 K) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have hint : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) M α
  obtain ⟨Q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hint hP
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at hm
  have h1 : (m : 𝓞 M) ∈ conductor (𝓞 K) α * differentIdeal (𝓞 K) (𝓞 M) := by
    rw [conductor_mul_differentIdeal (𝓞 K) K M α hα, Ideal.mem_span_singleton]
    exact (dvd_mul_right _ _).trans hm
  exact ⟨Ideal.mul_le_left h1, Ideal.mul_le_right h1⟩

theorem discLe_step {R m : ℕ} (hm0 : m ≠ 0) (hR : DiscLe K R)
    (hm : (m : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M)) : DiscLe M (R * m) := by
  have : Module.Finite (𝓞 K) (𝓞 M) := Module.Finite.of_restrictScalars_finite ℤ _ _
  unfold DiscLe
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M), mul_pow,
    mul_comm (R ^ _)]
  refine Nat.mul_le_mul ?_ ?_
  · have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
    exact Nat.le_of_dvd (by positivity) h
  · rw [← finrank_mul_finrank ℚ K M, pow_mul]
    exact Nat.pow_le_pow_left hR _

theorem exists_poly_of_conductor {α : 𝓞 M} {m : ℕ} (hm : (m : 𝓞 M) ∈ conductor (𝓞 K) α)
    (x : 𝓞 M) : ∃ q : (𝓞 K)[X], aeval α q = m * x := by
  have := mem_conductor_iff.mp hm x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this

theorem natCast_ne_zero_of_not_dvd {p m : ℕ} [Fact p.Prime] (h : ¬ p ∣ m) : (m : ZMod p) ≠ 0 :=
  fun h' => h ((ZMod.natCast_eq_zero_iff _ _).mp h')

theorem map_aeval {p : ℕ} (ψ : Res M p) (α : 𝓞 M) (q : (𝓞 K)[X]) :
    ψ (aeval α q) = q.eval₂ (res K ψ) (ψ α) := by
  rw [aeval_def, hom_eval₂]; rfl

theorem natDegree_minpoly_eq (α : 𝓞 M) (hα : Algebra.adjoin K {(α : M)} = ⊤) :
    (minpoly (𝓞 K) α).natDegree = finrank K M := by
  have hint : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) M α
  have hK : IsIntegral K (α : M) := .of_finite K _
  rw [← (minpoly.monic hint).natDegree_map (algebraMap (𝓞 K) K),
    ← minpoly.isIntegrallyClosed_eq_field_fractions K M hint, ← IntermediateField.adjoin.finrank hK]
  have : IntermediateField.adjoin K {(α : M)} = ⊤ :=
    IntermediateField.toSubalgebra_injective (by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hK.isAlgebraic, hα]; rfl)
  rw [this, IntermediateField.finrank_top']

/-- At most `[M : K]` extensions. -/
theorem fib_le {α : 𝓞 M} (hα : Algebra.adjoin K {(α : M)} = ⊤) {m : ℕ}
    (hm : (m : 𝓞 M) ∈ conductor (𝓞 K) α) {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ m) (φ : Res K p) :
    fib M φ ≤ finrank K M := by
  classical
  have hint : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) M α
  set g := (minpoly (𝓞 K) α).map φ
  have hg : g.Monic := (minpoly.monic hint).map φ
  have hroot : ∀ ψ : {ψ : Res M p // res K ψ = φ}, ψ.1 α ∈ g.roots.toFinset := by
    rintro ⟨ψ, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hg.ne_zero, IsRoot, eval_map, ← map_aeval,
      minpoly.aeval, map_zero]
  have hinj : Function.Injective fun ψ => (⟨ψ.1 α, hroot ψ⟩ : g.roots.toFinset) := by
    intro ψ χ h
    have h' : ψ.1 α = χ.1 α := congrArg Subtype.val h
    refine Subtype.ext (RingHom.ext fun x => ?_)
    obtain ⟨q, hq⟩ := exists_poly_of_conductor hm x
    apply mul_left_cancel₀ (natCast_ne_zero_of_not_dvd hp)
    have e : ∀ ρ : {ψ : Res M p // res K ψ = φ}, (m : ZMod p) * ρ.1 x = q.eval₂ φ (ρ.1 α) :=
      fun ρ => by rw [← map_natCast ρ.1, ← map_mul, ← hq, map_aeval, ρ.2]
    rw [e, e, h']
  calc fib M φ ≤ Nat.card g.roots.toFinset := Nat.card_le_card_of_injective _ hinj
    _ = g.roots.toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ = _ := by rw [(minpoly.monic hint).natDegree_map, natDegree_minpoly_eq α hα]

/-- Every root of the reduced minimal polynomial gives an extension. -/
theorem exists_ext_res {α : 𝓞 M} {m : ℕ} (hm : (m : 𝓞 M) ∈ conductor (𝓞 K) α)
    {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ m) (φ : Res K p) {r : ZMod p}
    (hr : (minpoly (𝓞 K) α).eval₂ φ r = 0) : ∃ ψ : Res M p, res K ψ = φ ∧ ψ α = r := by
  have hint : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) M α
  have hm' := natCast_ne_zero_of_not_dvd hp
  let e : (𝓞 K)[X] →+* ZMod p := eval₂RingHom φ r
  have he : ∀ q q', aeval α q = aeval α q' → e q = e q' := by
    intro q q' h
    obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hint (p := q - q') (by rw [map_sub, h, sub_self])
    rw [← sub_eq_zero, ← map_sub, hc, map_mul]
    exact mul_eq_zero_of_left hr _
  choose q hq using exists_poly_of_conductor hm
  have key : ∀ x q', aeval α q' = m * x → e (q x) = e q' := fun x q' h => he _ _ ((hq x).trans h.symm)
  let ψ : Res M p :=
    { toFun := fun x => e (q x) / m
      map_one' := by
        rw [key 1 m (by simp), map_natCast, div_self hm']
      map_zero' := by
        rw [key 0 0 (by simp), map_zero, zero_div]
      map_add' := fun x y => by
        rw [key (x + y) (q x + q y) (by rw [map_add, hq, hq]; ring), map_add, add_div]
      map_mul' := fun x y => by
        have := he (m * q (x * y)) (q x * q y) (by rw [map_mul, map_mul, hq, hq, hq, map_natCast]; ring)
        rw [map_mul, map_mul, map_natCast] at this
        rw [div_mul_div_comm, ← this]
        field_simp }
  refine ⟨ψ, RingHom.ext fun a => ?_, ?_⟩
  · change e (q _) / m = _
    rw [key _ (m * C a) (by simp), map_mul, map_natCast, mul_div_cancel_left₀ _ hm']
    simp [e]
  · change e (q _) / m = _
    rw [key _ ((m : (𝓞 K)[X]) * X) (by simp), map_mul, map_natCast, mul_div_cancel_left₀ _ hm']
    simp [e]

/-- At least as many extensions as distinct roots. -/
theorem le_fib {α : 𝓞 M} {m : ℕ} (hm : (m : 𝓞 M) ∈ conductor (𝓞 K) α)
    {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ m) (φ : Res K p) (S : Finset (ZMod p))
    (hS : ∀ r ∈ S, (minpoly (𝓞 K) α).eval₂ φ r = 0) : S.card ≤ fib M φ := by
  choose ψ hψ hψ' using fun r : S => exists_ext_res hm hp φ (hS r r.2)
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun r => ⟨ψ r, hψ r⟩) fun r s h =>
    Subtype.ext (by rw [← hψ' r, ← hψ' s]; exact congrArg (fun χ : {ψ : Res M p // res K ψ = φ} => χ.1 α) h)

end step
end LatticeDecay.Dn
end
