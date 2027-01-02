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

public import ThinPart.Shared.Seed
public import ThinPart.Shared.Tor.Val
public import ThinPart.LieArith.GTor

@[expose] public section

set_option linter.all false

/-!
# Splitting the seed

`IsoC` asks, in the situation of `SeedC`, for a regular element `h` of `k^D` whose centralizer
is visibly isotropic at `v`: some eigenvalue of `ad h` has nonzero sum over its orbit under the
decomposition group of a prime above `v`. `ExpandC` deduces `SeedC` from it.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared

open Matrix ThinPart LieArith NumberField IsDedekindDomain

noncomputable section

/-- The number of roots of `ck`. -/
def nrA {A : Amb} (P : Arith A) : ℕ :=
  (sbrAt P.simple.2.1 (algebraMap P.k (AlgebraicClosure P.k))).nr

/-- The sum of `μ` over its orbit under the decomposition group of `w`. -/
def orbSum {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
    (w : Plc E) (μ : E) : E :=
  open Classical in ∑ σ ∈ Finset.univ.filter fun σ : E ≃ₐ[k] E => Tor.mv σ w = w, σ μ

/-- `h` is regular and some eigenvalue of `ad h` has nonzero orbit sum at a prime above `v`. -/
def IsoAt {A : Amb} (P : Arith A) (v : Plc P.k) (h : Vec P.D P.k) : Prop :=
  hgram (nrA P + 1) (ad P.ck h) ≠ 0 ∧
    ∃ (w : Plc (SF (ad P.ck h))) (μ : SF (ad P.ck h)), w.under (𝓞 P.k) = v ∧
      ((ad P.ck h).map (algebraMap P.k (SF (ad P.ck h)))).charpoly.IsRoot μ ∧ orbSum (k := P.k) w μ ≠ 0

/-- **Isotropy.** -/
def IsoC (A : Amb) : Prop :=
  ∃ p₀ : ℕ, ∀ (P : Arith A) (r : Rat P)
    (L : Submodule (𝓞 P.k) (Vec P.D P.k)) (v : Plc P.k),
    IsLattice L → (∀ y ∈ L, ∀ z ∈ L, br P.ck y z ∈ L) →
    p₀ < chr v → (chr v : 𝓞 P.k) ∉ v.asIdeal ^ 2 → SelfDualAt L v P.ck → r.EndAt L v →
      ∃ h, IsoAt P v h

/-- **Expansion.** -/
def ExpandC (A : Amb) : Prop := IsoC A → SeedC A

end

end Shared
