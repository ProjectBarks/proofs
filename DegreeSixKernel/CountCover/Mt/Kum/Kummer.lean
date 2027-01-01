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
public import DegreeSixKernel.CountCover.Mt.Kum.KumGlobal
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
set_option autoImplicit false
set_option linter.all false

/-! Two-place exactness for Kummer extensions. -/

set_option linter.unusedSectionVars false

namespace CountCover.Mt.Kum

open NumberField IsDedekindDomain Polynomial

noncomputable section

/-- **Two-place exactness for a Kummer extension** (Prasad–Rapinchuk 1996, Lemma B). -/
theorem kummerPair {k : Type} [Field k] [NumberField k] {q : ℕ} (hq : q.Prime) {ζ : k}
    (hζ : IsPrimitiveRoot ζ q) {a : k} (ha : a ≠ 0)
    (p : Place k) (r : Place k ⊕ InfinitePlace k) (V : Finset (Place k)) (n : ℕ)
    (B : Finset (Place ℚ))
    (hp : ¬ (q : ℤ) ∣ ordv p a) (hpV : p ∉ V)
    (hr : match r with
        | .inl r => r ≠ p ∧ r ∉ V ∧ ¬ (q : ℤ) ∣ ordv r a
        | .inr w => q = 2 ∧ w.IsReal ∧ (w.embedding a).re < 0) :
    ∃ b : k, b ≠ 0 ∧ (∀ v ∈ V, OrdGe v n (b - 1)) ∧
        p.valuation k b = 1 ∧ ¬ LocPow q p b ∧
        (∀ w : Place k, w ≠ p → r ≠ .inl w → w ∉ V → (q : 𝓞 k) ∉ w.asIdeal →
          (q : ℤ) ∣ ordv w b ∨ LocPow q w a) ∧
        (∀ w : Place k, w ≠ p → r ≠ .inl w → w ∉ V → (q : 𝓞 k) ∉ w.asIdeal →
          ¬ (q : ℤ) ∣ ordv w a → w.valuation k b = 1 ∧ LocPow q w b) ∧
        ∀ w : Place k, w ∉ Ray.good B → w.valuation k b = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hb : ∀ p' : ℕ, p'.Prime → p' ∣ q → ∀ c : k, c ^ p' ≠ a := by
    intro p' hp' hd c hc
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hq).mp hd
    exact hp (by simp [ordv, ← hc])
  have H := TauCeti.X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ hb
  have hζ' : (primitiveRoots q k).Nonempty := ⟨ζ, (mem_primitiveRoots hq.pos).mpr hζ⟩
  let L := (X ^ q - C a).SplittingField
  have : NumberField L := NumberField.of_module_finite k L
  have : IsGalois k L := isGalois_of_isSplittingField_X_pow_sub_C hζ' H L
  have : IsCyclic Gal(L/k) := isCyclic_of_isSplittingField_X_pow_sub_C hζ' H L
  have : IsMulCommutative Gal(L/k) := IsCyclic.isMulCommutative
  have : IsAbelianGalois k L := ⟨⟩
  have hL : Module.finrank k L = q := finrank_of_isSplittingField_X_pow_sub_C hζ' H L
  have hs : rootOfSplitsXPowSubC hq.pos a L ^ q = algebraMap k L a :=
    rootOfSplitsXPowSubC_pow a L
  refine Kum.pair_of_ext hq hζ hL (a := Units.mk0 a ha) hs p r V n B hp hpV ?_
  rcases r with r | r <;> exact hr

end

end CountCover.Mt.Kum
end
