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

public import ThinPart.Shared.Tor.Span
public import ThinPart.Shared.Tor.Val

@[expose] public section

set_option linter.all false

/-!
# Realization of coroot divisors: the contract

A divisor `δ` with values in the coroot lattice, supported on primes of `L` completely split
over `k` outside a fixed finite set and having a principal multiple, is realized by an
automorphism `a` over `k` with image in `G`. The conjugates `a γ a⁻¹` lie in the order
`𝓞 k [Γ]`, and if `a⁻¹ d a'` with `d` normalizing the order lies in the torus, its divisor is
`δ' - δ`.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Torus

noncomputable section

/-- The divisor of a point of the torus. -/
def dvOf {L : Type} [Field L] [NumberField L] {r : ℕ} (z : Fin r → Lˣ) : Div L r :=
  fun w j => ou w (z j)

theorem ev_dvOf {S : RSys} {L : Type} [Field L] [NumberField L] (z : Fin S.r → Lˣ) (w : Pm L)
    (i : Fin S.m) : S.ev (dvOf z w) i = ou w (mono z (S.A i)) :=
  ev_hom (ou w) ou_mul z i

section
variable {D : ℕ} {k L : Type} [Field k] [Field L] [NumberField L] [Algebra k L]
  {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

/-- An admissible divisor in the coordinates of the coweights. -/
def OkDiv (B : Finset (Pm L)) (δ : Div L G.S.r) : Prop :=
  (∀ w, G.S.InQ (δ w)) ∧ (∀ w, δ w ≠ 0 → w ∉ B ∧ Split k w ∧ (Ideal.absNorm w.asIdeal).Prime) ∧
    ∃ (j : ℕ) (z : Fin G.S.r → Lˣ), 0 < j ∧ G.Rat' z ∧ dvOf z = j • δ

end

/-- **Realization.** -/
def RealC (A : Amb) : Prop :=
  ∀ (P : Arith A) (r : Rat P) (γ : P.Γ) (L : Type) [Field L] [NumberField L] [Algebra P.k L]
    [IsGalois P.k L] (G : GTor P.simple.2.1 L (r.σ γ)), 0 < G.S.r →
    ∃ B : Finset (Pm L), ∀ (ι : Type) (δ : ι → Div L G.S.r), (∀ i, OkDiv G B (δ i)) →
      ∃ (a : ι → (Mat P.D P.k)ˣ) (g : ι → A.G),
        (∀ i, P.Realizes (a i) (g i)) ∧
        (∀ i, cju (a i) (r.σ γ) ∈ repLat r.σ) ∧
        ∀ i i', ∀ d ∈ normK r, ∀ z : Fin G.S.r → Lˣ,
          bc (algebraMap P.k L) ((a i)⁻¹ * d * a i') = G.R.T z → dvOf z = δ i' - δ i

end

end Shared.Tor
