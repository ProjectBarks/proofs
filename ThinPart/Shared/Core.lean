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

public import ThinPart.Shared.Level

@[expose] public section

set_option linter.all false

/-!
# The core: a cover of a subgroup of `Δ` with controlled local behaviour

A `Core r e E` is a group `X` mapping onto a subgroup `Λ = proj.range` of `Δ = r.over` of index
at most `exp E`, containing the `e`-th powers of all elements of `Δ`. The model used is the
integral points of the simply connected cover.

`X` acts on a Lie lattice `L ⊆ k^D`. At each prime `v` of a finite set `S` there are normal
subgroups `dp v ≤ sh v ≤ cg v 1`, where `cg v j` consists of the elements acting trivially on
`L / v^j L`. Inside `sh v` the subgroup `dp v` is cut out by the congruence condition of
level `N v`, and elements lying in every `dp v` map into `Γ`. The quotient `cg v 1 / sh v`
carries the centre of the cover.

Outside a set `bad` of primes of total cost at most `E`, the lattice is self-dual for the
Killing form, `cg v 1 / sh v` has at most `e` elements, every element of `X` acts on
`L / v L` as a product of unipotent automorphisms, and every subgroup of `X` whose image
contains all unipotent automorphisms of `L / v L` maps onto `X / sh v`. Moreover the
elements of `X` lying in `dp w` for all other `w ∈ S` fill every unipotent automorphism of
`L / v L` (strong approximation on the top layer).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Shared

open Matrix ThinPart Real OrbitGeom NumberField IsDedekindDomain
open scoped Pointwise commutatorElement

noncomputable section

/-- The finite primes of `k`. -/
abbrev Plc (k : Type) [Field k] [NumberField k] : Type := HeightOneSpectrum (𝓞 k)

section Local

variable {k : Type} [Field k] [NumberField k] {D : ℕ}

/-- `log N v`. -/
def logNrm (v : Plc k) : ℝ := log (Ideal.absNorm v.asIdeal)

/-- The residue characteristic of `v`. -/
def chr (v : Plc k) : ℕ := Ideal.absNorm (v.asIdeal.under ℤ)

variable (L : Submodule (𝓞 k) (Vec D k)) (v : Plc k)

/-- `y` lies in `v^j L` after localization at `v`. -/
def InPow (j : ℕ) (y : Vec D k) : Prop :=
  ∃ d : 𝓞 k, d ∉ v.asIdeal ∧ d • y ∈ (v.asIdeal ^ j) • L

/-- `a` and `b` agree on `L / v^j L`. -/
def AgreeAt (j : ℕ) (a b : Mat D k) : Prop := ∀ y ∈ L, InPow L v j ((a - b) *ᵥ y)

variable (c : Bracket D k)

/-- The Killing form is perfect on `L / v L`. -/
def SelfDualAt : Prop :=
  ∀ y ∈ L, (∀ z ∈ L, ∃ a ∈ v.asIdeal, (a : k) = killing c y z) → InPow L v 1 y

/-- `u` induces an automorphism of `L / v L` of order dividing the residue characteristic. -/
def UnipAt (u : Mat D k) : Prop :=
  (∀ y ∈ L, InPow L v 0 (u *ᵥ y)) ∧
    (∀ y ∈ L, ∀ z ∈ L, InPow L v 1 (u *ᵥ br c y z - br c (u *ᵥ y) (u *ᵥ z))) ∧
    AgreeAt L v 1 (u ^ chr v) 1

/-- `a` acts on `L / v L` as a product of unipotent automorphisms. -/
def PlusAt (a : Mat D k) : Prop :=
  ∃ l : List (Mat D k), (∀ u ∈ l, UnipAt L v c u) ∧ AgreeAt L v 1 a l.prod

end Local

variable {A : Amb} {P : Arith A}

/-- A cover of a subgroup of `Δ` with exponent `e` and logarithmic budget `E`. -/
structure Core (r : Rat P) (e : ℕ) (E : ℝ) where
  X : Type
  [grp : Group X]
  proj : X →* A.G
  rep : X →* Mat P.D P.k
  real : ∀ x, P.Realizes (rep x) (proj x)
  det : ∀ x, (rep x).det = 1
  le_over : proj.range ≤ r.over
  idx_ne : proj.range.relIndex r.over ≠ 0
  idx_le : log (proj.range.relIndex r.over) ≤ E
  pow_mem : ∀ g ∈ r.over, g ^ e ∈ proj.range
  ker_le : ∀ H : Finset X, (∀ x ∈ H, proj x = 1) → H.card ≤ e
  L : Submodule (𝓞 P.k) (Vec P.D P.k)
  isLattice : IsLattice L
  br_mem : ∀ y ∈ L, ∀ z ∈ L, br P.ck y z ∈ L
  stab : ∀ x, ∀ y ∈ L, rep x *ᵥ y ∈ L
  /-- Congruence subgroups of the adjoint action. -/
  cg : Plc P.k → ℕ → Subgroup X
  mem_cg : ∀ v j x, x ∈ cg v j ↔ AgreeAt L v j (rep x) 1
  /-- The primes supporting the level. -/
  S : Finset (Plc P.k)
  N : Plc P.k → ℕ
  sh : Plc P.k → Subgroup X
  dp : Plc P.k → Subgroup X
  sh_normal : ∀ v ∈ S, (sh v).Normal
  dp_normal : ∀ v ∈ S, (dp v).Normal
  dp_fin : ∀ v ∈ S, (dp v).index ≠ 0
  sh_le : ∀ v ∈ S, sh v ≤ cg v 1
  dp_le : ∀ v ∈ S, dp v ≤ sh v
  deep : ∀ v ∈ S, sh v ⊓ cg v (N v) ≤ dp v
  pow_dp : ∀ v ∈ S, ∀ x ∈ cg v (N v), x ^ e ∈ dp v
  comm_dp : ∀ v ∈ S, ∀ x ∈ cg v (N v), ∀ y ∈ cg v (N v), ⁅x, y⁆ ∈ dp v
  mem_Γ : ∀ x, (∀ v ∈ S, x ∈ dp v) → proj x ∈ P.Γ
  bad : Finset (Plc P.k)
  bad_le : ∑ v ∈ bad, (logNrm v + log ((sh v).relIndex (cg v 1))) ≤ E
  /-- Good primes. -/
  dual : ∀ v ∈ S, v ∉ bad → SelfDualAt L v P.ck
  sh_idx : ∀ v ∈ S, v ∉ bad → (sh v).relIndex (cg v 1) ≤ e
  plus : ∀ v ∈ S, v ∉ bad → ∀ x, PlusAt L v P.ck (rep x)
  absorb : ∀ v ∈ S, v ∉ bad → ∀ Y : Subgroup X,
    (∀ u, UnipAt L v P.ck u → ∃ y ∈ Y, AgreeAt L v 1 (rep y) u) → Y ⊔ sh v = ⊤
  full : ∀ v ∈ S, v ∉ bad → ∀ u, UnipAt L v P.ck u →
    ∃ x, (∀ w ∈ S, w ≠ v → x ∈ dp w) ∧ AgreeAt L v 1 (rep x) u

attribute [instance] Core.grp

/-- **Core.** Every tuple passing the probe, seen together with a rich family, determines a
core with budget `C (R + d) + B log δ`. -/
def CoreC (A : Amb) : Prop :=
  ∃ (T : ProbeR A fun _ => True) (e : ℕ) (C B : ℝ), 0 < e ∧ 0 ≤ C ∧ 0 ≤ B ∧
    ∀ (P : Arith A) (r : Rat P) (s : Fin T.M → P.Γ) (R : ℝ), 0 ≤ R → T.ok r s →
      (∃ x ∈ famSet s R, r.Seen R x) → Nonempty (Core r e (C * (R + P.deg) + B * log P.dsc))

end

end Shared
