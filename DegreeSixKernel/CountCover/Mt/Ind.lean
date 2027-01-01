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
public import DegreeSixKernel.CountCover.Mt.Tame
public import DegreeSixKernel.CountCover.Mt.Kum.Kummer
public import DegreeSixKernel.KernelCore.MN.Tower
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Places induced by embeddings into a completion -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open WithZero IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open KernelCore
open KernelCore.MN (Pl vl Abv Sm Nr)
open Kum (ordv LocPow)
open scoped Pointwise AdicCompletionExtension

/-! ### Places above -/

section Ext

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- The place below. -/
abbrev und (K : Type) [Field K] [NumberField K] [Algebra K E] (W : Pl E) : Pl K := W.under (𝓞 K)

theorem ordv_ext (W : Pl E) (x : K) :
    ordv W (algebraMap K E x) = W.asIdeal.ramificationIdx (𝓞 K) * ordv (und K W) x := by
  rw [ordv, ordv, ← valuation_liesOver E (und K W) W x, WithZero.log_pow]
  simp

theorem vl_ext_lt_one (W : Pl E) (x : K) :
    vl W (algebraMap K E x) < 1 ↔ vl (und K W) x < 1 := by
  rw [MN.vl_algebraMap (und K W) W, pow_lt_one_iff_of_nonneg zero_le (MN.ram_ne_zero (und K W) W)]

theorem und_eq {v : Pl K} {W : Pl E} (h : W.asIdeal.LiesOver v.asIdeal) : und K W = v :=
  (under_eq_iff_liesOver (v := v)).2 h

theorem natCast_mem_ext (W : Pl E) (n : ℕ) :
    (n : 𝓞 E) ∈ W.asIdeal ↔ (n : 𝓞 K) ∈ (und K W).asIdeal := by
  rw [← MN.abv_iff, ← MN.abv_iff, MN.abv_under]

variable (E) in
/-- The places above a finite set. -/
def above (V : Finset (Pl K)) : Finset (Pl E) :=
  (V.finite_toSet.biUnion fun v _ =>
    (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)))
      (fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 E))).1 h)))).toFinset

theorem mem_above {V : Finset (Pl K)} {W : Pl E} : W ∈ above E V ↔ und K W ∈ V := by
  rw [above, Set.Finite.mem_toFinset]
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    have h' := (Ideal.liesOver_iff_dvd_map W.isPrime.ne_top).2 h
    rwa [show und K W = v from HeightOneSpectrum.ext h'.over.symm]
  · intro h
    exact ⟨_, h, (Ideal.liesOver_iff_dvd_map W.isPrime.ne_top).1 ⟨rfl⟩⟩

/-- `q ∤ ord` survives in an extension of degree `< q`. -/
theorem not_dvd_ordv_ext {q : ℕ} (hq : q.Prime) (hE : Module.finrank K E < q) (W : Pl E)
    {x : K} (h : ¬ (q : ℤ) ∣ ordv (und K W) x) :
    ¬ (q : ℤ) ∣ ordv W (algebraMap K E x) := by
  rw [ordv_ext]
  intro hd
  rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd hd with h1 | h1
  · have := Nat.le_of_dvd (Ideal.ramificationIdx_pos (𝓞 K) W.asIdeal)
      (Int.natCast_dvd_natCast.1 h1)
    have := Ideal.ramificationIdx_le_finrank_of_numberField (K := K) W.asIdeal
    omega
  · exact h h1

/-- The conjugate place. -/
theorem exists_conjPl (g : E ≃ₐ[K] E) (W : Pl E) :
    ∃ W' : Pl E, (∀ x, vl W' x = vl W (g x)) ∧ und K W' = und K W := by
  obtain ⟨W', hW', -⟩ := Valuation.existsUnique_heightOneSpectrum_valuation_eq (𝓞 E)
    (w := (W.valuation E).comap (g : E →+* E))
    ((W.valuation_surjective E).comp g.surjective)
    (fun a => W.valuation_le_one (RingOfIntegers.mapRingHom (g : E →+* E) a))
  have h : ∀ x, vl W' x = vl W (g x) := fun x => by rw [vl, hW']; rfl
  refine ⟨W', h, ?_⟩
  ext a
  change algebraMap (𝓞 K) (𝓞 E) a ∈ W'.asIdeal ↔ algebraMap (𝓞 K) (𝓞 E) a ∈ W.asIdeal
  rw [← valuation_lt_one_iff_mem (K := E), ← valuation_lt_one_iff_mem (K := E)]
  change vl W' (algebraMap K E (a : K)) < 1 ↔ vl W (algebraMap K E (a : K)) < 1
  rw [h, g.commutes]

end Ext

/-! ### Induced places -/

section Ind

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  {v : Pl K}

/-- `w` is the place induced by the embedding `φ`. -/
structure Ind (φ : E →ₐ[K] v.adicCompletion K) (w : Pl E) : Prop where
  und_eq : und K w = v
  val : ∀ x, vl w x = Valued.v (φ x)
  pow : ∀ (n : ℕ) x, LocPow n w x ↔ ∃ y, y ^ n = φ x
  free : ∀ g : E ≃ₐ[K] E, (∀ x, vl w (g x) = vl w x) → g = 1

theorem exists_ind (φ : E →ₐ[K] v.adicCompletion K) : ∃ w, Ind φ w := by
  obtain ⟨w, hw, φ', hφ'⟩ := TauCeti.exists_algHom_adicCompletion_eq E v φ
  have hsurj : ∀ y : w.adicCompletion E, algebraMap (v.adicCompletion K) _ (φ' y) = y :=
    fun y => φ'.toRingHom.injective (φ'.commutes _)
  have hb : Function.Bijective φ' :=
    ⟨φ'.toRingHom.injective, fun y => ⟨algebraMap _ _ y, φ'.commutes y⟩⟩
  have h1 : Module.finrank (v.adicCompletion K) (w.adicCompletion E) = 1 := by
    rw [(AlgEquiv.ofBijective φ' hb).toLinearEquiv.finrank_eq, Module.finrank_self]
  have he : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
    rw [finrank_adicCompletion] at h1; exact Nat.eq_one_of_mul_eq_one_right h1
  have hc : ∀ c : v.adicCompletion K,
      Valued.v (algebraMap (v.adicCompletion K) (w.adicCompletion E) c) = Valued.v c := fun c => by
    rw [algebraMap_adicCompletionExtensionAlgebra, valued_adicCompletionExtension,
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]
  have hval : ∀ x, vl w x = Valued.v (φ x) := fun x => by
    rw [hφ', ← hc, hsurj, Kum.valued_alg]
  refine ⟨w, und_eq hw, hval, fun n x => ⟨fun ⟨y, hy⟩ => ⟨φ' y, by rw [← map_pow, hy, hφ']⟩,
    fun ⟨y, hy⟩ => ⟨algebraMap _ _ y, φ'.toRingHom.injective ?_⟩⟩, fun g hg => ?_⟩
  · change φ' _ = φ' _
    rw [map_pow, φ'.commutes, ← hφ']; exact hy
  · have hs : g • w.asIdeal = w.asIdeal := by
      ext a
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← valuation_lt_one_iff_mem (K := E),
        ← valuation_lt_one_iff_mem (K := E)]
      change vl w (algebraMap (𝓞 E) E (g⁻¹ • a)) < 1 ↔ vl w (algebraMap (𝓞 E) E a) < 1
      have e : algebraMap (𝓞 E) E (g⁻¹ • a) = g.symm (algebraMap (𝓞 E) E a) :=
        algebraMap.coe_smul' g⁻¹ a E
      rw [e, ← hg, AlgEquiv.apply_symm_apply]

    exact AlgEquiv.ext fun x =>
      apply_eq_self_of_algebraMap_mem_range (v := v) ⟨g, hs⟩ ⟨_, hsurj _⟩

variable {φ : E →ₐ[K] v.adicCompletion K} {w : Pl E}

theorem Ind.ordv_eq (h : Ind φ w) (x : E) : ordv w x = -log (Valued.v (φ x)) := by
  rw [ordv, ← h.val]

theorem Ind.eq_one (h : Ind φ w) {g : E ≃ₐ[K] E} (h' : Ind (φ.comp g.toAlgHom) w) : g = 1 :=
  h.free g fun x => (h.val _).trans (h'.val x).symm

end Ind

end CountCover.Mt

end
end
