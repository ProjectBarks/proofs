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
public import DegreeSixKernel.KernelCore.Ord.Level
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Auxiliary names for the density argument -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Polynomial DegreeSixKernel KernelCore

/-- The finite places of a number field. -/
abbrev PlK (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)

/-- The finite places of `ℚ`, indexed by the setup for inference. -/
abbrev ZPl (_ : Setup) : Type := Place

section Places

variable {k : Type} [Field k] [NumberField k]

/-- An integral polynomial over `k`. -/
def intP (f : (𝓞 k)[X]) : k[X] := f.map (algebraMap (𝓞 k) k)

/-- The absolute norm `Nv`. -/
abbrev nv (v : PlK k) : ℕ := Ideal.absNorm v.asIdeal

/-- `ord_v(m)`. -/
def ordN (v : PlK k) (m : ℕ) : ℕ := (-WithZero.log (v.valuation k (m : k))).toNat

end Places

/-- A rational polynomial over `R`. -/
abbrev castK (R : Type) [CommRing R] [Algebra ℚ R] (f : ℚ[X]) : R[X] := castQ R f

/-- `f` is the integral reduced characteristic polynomial of `x`. -/
def HasIC (Z : Setup) (x : Z.D) (f : (𝓞 ℚ)[X]) : Prop :=
  f.Monic ∧ f.natDegree = Z.n ∧ Z.HasChar x (intP f)

theorem char_ic {Z : Setup} (hO : OrderApi Z) (x : Z.D) (hx : x ∈ Z.O) :
    ∃ f : (𝓞 ℚ)[X], HasIC Z x f := by
  obtain ⟨f, hf, hd, hc⟩ := hO.char_int x hx
  refine ⟨f.map (Int.castRingHom (𝓞 ℚ)), hf.map _, (hf.natDegree_map _).trans hd, ?_⟩
  rw [intP, Polynomial.map_map, RingHom.ext_int ((algebraMap (𝓞 ℚ) ℚ).comp _) (Int.castRingHom ℚ)]
  exact hc

theorem ordN_eq (v : Place) {m : ℕ} (hm : m ≠ 0) : ordN v m = m.factorization v.prime := by
  have h := KernelCore.Ord.valued_natCast (v := v) hm
  rw [← KernelCore.Ord.kv_nat, KernelCore.Ord.valued_kv] at h
  rw [ordN, h, WithZero.log_exp, neg_neg, Int.toNat_natCast]

theorem inKn_iff {Z : Setup} {v : Place} {m : ℕ} (hm : m ≠ 0) {g : Z.Gv v} :
    Z.InKn v m g ↔ Z.InK v (ordN v m) g := by rw [ordN_eq v hm]; rfl

end LatticeDecay.Dn

end
end
