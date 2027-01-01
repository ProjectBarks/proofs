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
public import DegreeSixKernel.LatticeDecay.Dn.Step
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Residue maps `𝓞 K →+* ZMod p` correspond to the primes of `K` of norm `p`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem absNorm_ker (φ : Res K p) : Ideal.absNorm (RingHom.ker φ) = p := by
  rw [Ideal.absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective φ)).toEquiv,
    Nat.card_zmod]

/-- The prime that is the kernel of a residue map. -/
noncomputable def Res.place (φ : Res K p) : HeightOneSpectrum (𝓞 K) :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ, fun h => by
    have := absNorm_ker φ
    rw [h, Ideal.absNorm_bot] at this
    exact hp.out.ne_zero this.symm⟩

theorem Res.mem_place (φ : Res K p) (x : 𝓞 K) : x ∈ (Res.place φ).asIdeal ↔ φ x = 0 := Iff.rfl

theorem Res.absNorm_place (φ : Res K p) : Ideal.absNorm (Res.place φ).asIdeal = p := absNorm_ker φ

theorem Res.place_injective : Function.Injective (Res.place (K := K) (p := p)) :=
  fun _ _ h => ZMod.ringHom_eq_of_ker_eq _ _ (congrArg HeightOneSpectrum.asIdeal h)

theorem exists_res_place (v : HeightOneSpectrum (𝓞 K)) (hv : Ideal.absNorm v.asIdeal = p) :
    ∃ φ : Res K p, Res.place φ = v := by
  rw [Ideal.absNorm_eq_natCard] at hv
  have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hv ▸ hp.out.ne_zero)
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ v.asIdeal) hp.out (by rwa [← Nat.card_eq_fintype_card])
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk _), HeightOneSpectrum.ext (Ideal.ext fun x => ?_)⟩
  rw [Res.mem_place]
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- Residue maps to `ZMod p` are the primes of norm `p`. -/
noncomputable def resEquiv (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Res K p ≃ {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = p} :=
  Equiv.ofBijective (fun φ => ⟨Res.place φ, Res.absNorm_place φ⟩)
    ⟨fun _ _ h => Res.place_injective (congrArg Subtype.val h), fun v =>
      let ⟨φ, h⟩ := exists_res_place v.1 v.2; ⟨φ, Subtype.ext h⟩⟩

end LatticeDecay.Dn
end
