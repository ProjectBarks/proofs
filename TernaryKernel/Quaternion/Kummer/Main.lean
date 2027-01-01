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

public import TernaryKernel.Quaternion.Kummer.Global
public import TauCeti.FieldTheory.Kummer.Cyclic
public import Mathlib.FieldTheory.KummerExtension

/-! Two-place exactness for Kummer extensions. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain Polynomial

namespace QInputs

open Full

/-- The statement `KummerPair` holds. -/
theorem kummerPair (k : Type) [Field k] [NumberField k] : KummerPair k := by
  intro q hq ⟨ζ, hζ⟩ a ha p r V n _ hp hpV hr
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
  refine Kum.pair_of_ext hq hζ hL (a := Units.mk0 a ha) hs p r V n hp hpV ?_
  rcases r with r | r <;> exact hr

end QInputs
