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
public import DegreeSixKernel.LatticeDecay.Ei.Ry
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Approximation of a family with support in good places outside a given set. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace LatticeDecay.Ei.Ry

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields
open Classical LatticeDecay.Dn

variable {L : Type} [Field L] [NumberField L]

theorem Ray.exists_approx {m k : ℕ} (R : Ray L m k) (hm : m ≠ 0) (B : Finset (Plc ℚ))
    {S : Finset (Plc L)} (hS : ∀ v ∈ S, ¬ BN.Abv m v) (c : Plc L → Lˣ) :
    ∃ α : Lˣ, BN.Nr m k (α : L) ∧ ∀ v, ¬ BN.Abv m v → v ∉ good B →
      BN.vl v ((α : L) * ((if v ∈ S then c v else 1 : Lˣ) : L)) = 1 := by
  obtain ⟨β, h1, h2⟩ := exists_idele_approx B (BN.abvSet L m) R.j (idl S c)
  exact ⟨β, R.nr_of hm hS h1, fun v hv hg ↦ vl_of (h2 v (mt (BN.mem_abvSet hm).1 hv) hg)⟩

theorem Ray.card_pos {m k : ℕ} (R : Ray L m k) :
    0 < Nat.card (RayClassGroup (md (BN.abvSet L m) R.j)) := Nat.card_pos

theorem unr_of_good {B : Finset (Plc ℚ)} {w : Plc L} (h : w ∈ good B) :
    Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
  NumberField.Chebotarev.isUnramifiedAt_of_under_eq _
    (not_not.1 (mt (NumberField.Chebotarev.mem_ramifiedPrimes_iff _).2 h.2.1)) w rfl

end LatticeDecay.Ei.Ry
end
end
