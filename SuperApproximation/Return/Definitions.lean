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

public import SuperApproximation.Shared.PerfectTower

/-!
# Interfaces for the return trip of `AffSetupC`

* `PerfTower'`: `PerfTower` together with independence of distinct primes. Without it the
  multiplicity bound fails: many primes in `[x, 2x]` may share one Levi factor `S`, with
  `Γ ⧸ K pᵢ = S ⋉ Vᵢ`; a representation of `S ⋉ ∏ Vᵢ` that is new at every `pᵢ` then has
  dimension at most `|S|`.
* `NilTower`: a nilpotent filtration with additive layers over `ZMod Q`, each layer generated
  by commutators of the previous layer with the top layer up to a fixed slack `s`.
* `RetData`: what is needed to pass from exact covers over `K` to growth over `J`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared Finset
open scoped commutatorElement

/-- The depth from which the prime `p` is independent of the other primes. -/
def dep (c b p : ℕ) : ℕ := if p ∣ c then b + c.factorization p else 0

/-- `PerfTower` with independent primes: the factors at large primes are direct factors of
the closure, and at the primes dividing `c` the closure contains the factors below a fixed
depth `b + c_p`. -/
structure PerfTower' {Γ : Type} [Group Γ] (q₀ : ℕ) (K : ℕ → Subgroup Γ) (N c s : ℕ)
    (κ : ℝ) : Prop extends PerfTower q₀ K N c s κ where
  indep : ∃ b : ℕ, ∀ p n r : ℕ, p.Prime → ¬ p ∣ q₀ → r ∈ moduli q₀ → p.Coprime r →
    K (p ^ dep c b p) ≤ K r ⊔ K (p ^ n)

/-- The multiplicity bound of Salehi Golsefidy (arXiv:1602.00409v2, Proposition 18) for
perfect groups, in abstract form for congruence towers with independent primes. -/
def PerfMultC' : Prop :=
  ∀ (Γ : Type) [Group Γ] (q₀ : ℕ) (K : ℕ → Subgroup Γ) (N c s : ℕ) (κ : ℝ),
    PerfTower' q₀ K N c s κ → ∃ δ : ℝ, 0 < δ ∧ KMult (moduli q₀) K δ

/-- Coordinates on a layer of rank `d` modulo `Q`. -/
abbrev Lay (Q d : ℕ) : Type := Fin d → ZMod Q

/-- A nilpotent filtration `U 0 ≥ U 1 ≥ ⋯ ≥ U r ≥ K` inside `Γ`. Layer `i < r` carries
additive coordinates `φ i` in `(ZMod Q) ^ D i` vanishing on `U (i + 1)`; they need not be
injective on `U i ⧸ U (i + 1)` nor onto. Commutators of `U i` with `U 0` induce the
bihomogeneous map `β i`, and every multiple of `s` in layer `i + 1` is a sum of `t` values
of `β i`. The constants `r, D, s, t` are meant to be independent of `Q`. When elements of
`Γ` are unipotent only modulo `Q`, take for `U i` the preimage of the reduction of the
`i`-th term of the lower central series. -/
structure NilTower {Γ : Type} [Group Γ] (K : Subgroup Γ) (Q r : ℕ) (D : ℕ → ℕ)
    (s t : ℕ) where
  U : ℕ → Subgroup Γ
  anti : ∀ i < r, U (i + 1) ≤ U i
  le : K ≤ U r
  φ : ∀ i, Γ → Lay Q (D i)
  add : ∀ i < r, ∀ g ∈ U i, ∀ h ∈ U i, φ i (g * h) = φ i g + φ i h
  zero : ∀ i < r, ∀ g ∈ U (i + 1), φ i g = 0
  β : ∀ i, Lay Q (D i) → Lay Q (D 0) → Lay Q (D (i + 1))
  comm_mem : ∀ i, i + 1 < r → ∀ g ∈ U i, ∀ h ∈ U 0, ⁅g, h⁆ ∈ U (i + 1)
  comm_eq : ∀ i, i + 1 < r → ∀ g ∈ U i, ∀ h ∈ U 0, φ (i + 1) ⁅g, h⁆ = β i (φ i g) (φ 0 h)
  smul : ∀ i, i + 1 < r → ∀ (a b : ℕ) u v, β i (a • u) (b • v) = (a * b) • β i u v
  span : ∀ i, i + 1 < r → ∀ w : Lay Q (D (i + 1)),
    ∃ (u : Fin t → Lay Q (D i)) (v : Fin t → Lay Q (D 0)), ∑ j, β i (u j) (v j) = s • w

/-- The exponent of the loss in the propagation down a `NilTower`. -/
def propExp (r : ℕ) (D : ℕ → ℕ) : ℕ := ∑ i ∈ range r, (i + 1) * D i

/-- The total rank of a `NilTower`. -/
def totRank (r : ℕ) (D : ℕ → ℕ) : ℕ := ∑ i ∈ range r, D i

/-- One instance of the return trip: `Y` is a cover with loss `L = e θ / q'`, and we count
cosets of `J₀ ⊇ Jq`. The set `X` of short words in `Y` lies in the top of a nilpotent tower
inside the Levi kernel `H` and covers `e₁` times the top layer. The bound `count` says that
`|Γ ⧸ Jq| ≤ c L ^ k · |Y H / H| · Q ^ totRank / e₁ ^ propExp`. -/
structure RetInst {Γ : Type} [Group Γ] (Jq : Subgroup Γ) (r : ℕ) (D : ℕ → ℕ)
    (s t c k W θ q' e : ℕ) (Y : Set Γ) where
  J₀ : Subgroup Γ
  le_J₀ : Jq ≤ J₀
  H : Subgroup Γ
  Q : ℕ
  Q_pos : 0 < Q
  T : NilTower J₀ Q r D s t
  le_H : T.U 0 ≤ H
  X : Set Γ
  X_sub : X ⊆ ball Y W
  X_mem : X ⊆ T.U 0
  e₁ : ℕ
  e₁_pos : 0 < e₁
  fills : ∀ w : Lay Q (D 0), ∃ x ∈ X, T.φ 0 x = e₁ • w
  count : (Jq.index : ℝ) * (q' : ℝ) ^ k * (e₁ : ℝ) ^ propExp r D ≤
    c * ((e : ℝ) * θ) ^ k * (kcard H (ball Y W) * (Q : ℝ) ^ totRank r D)

/-- Data for passing from exact covers over `K` to growth over `J`. Covers are taken at a
thickened modulus `θ q` between `q` and `A q ^ B`, for instance `c ^ 2 q` or `q ^ (2κ + 1)`. -/
structure RetData {Γ : Type} [Group Γ] (F : Set ℕ) (K J : ℕ → Subgroup Γ) where
  θ : ℕ → ℕ
  A : ℕ
  B : ℕ
  θ_mem : ∀ q ∈ F, θ q ∈ F
  le_θ : ∀ q ∈ F, q ≤ θ q
  θ_le : ∀ q ∈ F, θ q ≤ A * q ^ B
  r : ℕ
  D : ℕ → ℕ
  s : ℕ
  s_pos : 0 < s
  t : ℕ
  c : ℕ
  k : ℕ
  W : ℕ
  inst : ∀ q ∈ F, ∀ q' e : ℕ, ExactDvd q' (θ q) → e ∣ q' → ∀ Y : Set Γ,
    CoversIn (K e) (K q') Y → Nonempty (RetInst (J q) r D s t c k W (θ q) q' e Y)

end ProductTheory.Ret
