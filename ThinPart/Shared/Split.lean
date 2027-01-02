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

public import ThinPart.Shared.Defs
public import ThinPart.OrbitGeom.Lower
public import ThinPart.GapTheory.PolyFun

@[expose] public section

set_option linter.all false

/-!
# Splitting the arithmetic bound

Let `Δ = OrbitGeom.normz r` be the normalizer in `G` of the order `𝓞 k [Γ]`, `J = [Δ : Γ]`,
`δ = |disc k|` and `V` the covolume of `Γ`. Write `E(C) = exp (C (R + d))`.

* `ExcessC`: modulo every level `n`, the abelianization of the image of `Δ` has at most
  `X ≤ E(C) δ^B` elements, for some fixed `B`.
* `LevelC`: at every good point there is a short rich family of a class `W`, and each family
  of `W` has at most `E(C) δ^ε X^b J^(1-a)` orbits under `Γ` inside its orbit under `Δ`.
  The exponents `ε, b` may be any fixed numbers and `a > 0` any fixed number.
* `BaseC`: `J δ^β ≤ E(C) V` for some `β > 0`, that is, the covolume of `Δ` is at least
  `δ^β / E(C)`. It may use an auxiliary tuple of short elements at the same point.

Interpolating the level bound with the trivial bound `J` gives `CountC`, hence `GoodC`.
`BaseC` may be proved separately on ranges of `D` (`BaseC.union`) or through an auxiliary
subgroup `Λ ≤ Δ` (`baseC_of_core`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Shared

open MeasureTheory Matrix ThinPart Real OrbitGeom
open scoped ENNReal commutatorElement

noncomputable section

variable {A : Amb} {P : Arith A}

/-! ## Numerical data -/

/-- The absolute discriminant of `k`. -/
def Arith.dsc (P : Arith A) : ℝ := |(NumberField.discr P.k : ℝ)|

theorem Arith.one_le_dsc (P : Arith A) : 1 ≤ P.dsc := by
  rw [Arith.dsc, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero P.k)

theorem Arith.one_le_deg (P : Arith A) : 1 ≤ P.deg := OrbitGeom.one_le_deg P.k

/-- The overgroup `Δ`: realized automorphisms normalizing the order `𝓞 k [Γ]`. -/
abbrev Rat.over (r : Rat P) : Subgroup A.G := normz r

/-- `[Δ : Γ]`. -/
def Rat.idx (r : Rat P) : ℕ := P.Γ.relIndex r.over

/-! ## The excess -/

/-- `g` is congruent to `1` modulo `n` in the order `𝓞 k [Γ]`. -/
def Rat.CongOne (r : Rat P) (n : ℕ) (g : A.G) : Prop :=
  ∃ a, P.Realizes a g ∧ ∃ Z ∈ LieArith.repLat r.σ, a = 1 + (n : P.k) • Z

/-- Modulo every level `n > 0`, the group `Δ` is covered by at most `X` cosets of its
derived subgroup. -/
def Rat.ExcessLe (r : Rat P) (X : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ T : Finset A.G, (T.card : ℝ) ≤ X ∧
    ∀ g ∈ r.over, ∃ t ∈ T, ∃ h ∈ ⁅r.over, r.over⁆, r.CongOne n ((t * h)⁻¹ * g)

/-! ## Witnesses -/

/-- The point `x` is moved by at most `R` by some rich family. -/
def Rat.Seen (r : Rat P) (R : ℝ) (x : A.G) : Prop :=
  ∃ (N : ℕ) (t : EFam P.D N P.Γ), RichFam P.ck r.σ t ∧ x ∈ famSet t R

/-- An auxiliary condition on a tuple of `M` elements, satisfiable by short elements at every
good point of every lattice in the range `S` of dimensions. -/
structure Probe (A : Amb) (S : ℕ → Prop) where
  q : ℕ
  M : ℕ
  len : ℝ
  len_nonneg : 0 ≤ len
  ok : ∀ {P : Arith A}, Rat P → (Fin M → P.Γ) → Prop
  avail : ∀ {P : Arith A} (r : Rat P), S P.D → ∀ (R : ℝ) (x : A.G), 0 ≤ R → x ∈ r.good q R →
    ∃ s, ok r s ∧ x ∈ famSet s (len * (R + P.deg))

/-- The empty probe. -/
def Probe.none (A : Amb) (S : ℕ → Prop) : Probe A S :=
  ⟨0, 0, 0, le_rfl, fun _ _ => True, fun _ _ _ _ _ _ => ⟨Fin.elim0, trivial, fun i => i.elim0⟩⟩

/-- `x` is moved by at most `R` by a rich family and by a tuple passing the probe. -/
def Probe.At {S : ℕ → Prop} (T : Probe A S) (r : Rat P) (R : ℝ) (x : A.G) : Prop :=
  r.Seen R x ∧ ∃ s, T.ok r s ∧ x ∈ famSet s R

/-! ## Contracts -/

/-- **Count.** The combined bound on the number of orbits. -/
def CountC (A : Amb) : Prop :=
  ∃ (q N : ℕ) (L C α : ℝ), 0 ≤ L ∧ 0 ≤ C ∧ 0 < α ∧
    ∀ (P : Arith A) (r : Rat P), ∃ W : EFam P.D N P.Γ → Prop,
      (∀ R : ℝ, 0 ≤ R → r.good q R ⊆ richSet r W (L * (R + P.deg))) ∧
      ∀ R : ℝ, 0 ≤ R → ∀ x ∈ r.good q R,
        OrbLe r W (L * (R + P.deg)) (exp (C * (R + P.deg)) * P.vol.toReal ^ (1 - α))

/-- **Excess.** The congruence abelianization of `Δ` is polynomially bounded in `δ`. -/
def ExcessC (A : Amb) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (P : Arith A) (r : Rat P) (R : ℝ) (x : A.G), 0 ≤ R →
    r.Seen R x → r.idx ≠ 0 ∧ r.ExcessLe (exp (C * (R + P.deg)) * P.dsc ^ B)

/-- **Level.** Inside one orbit of `Δ`, the number of `Γ`-orbits of admissible families saves
a power of `[Δ : Γ]`, up to fixed powers of `δ` and of the excess. -/
def LevelC (A : Amb) : Prop :=
  ∃ (q N : ℕ) (L C ε b a : ℝ), 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ ε ∧ 0 ≤ b ∧ 0 < a ∧
    ∀ (P : Arith A) (r : Rat P), ∃ W : EFam P.D N P.Γ → Prop,
      (∀ R : ℝ, 0 ≤ R → r.good q R ⊆ richSet r W (L * (R + P.deg))) ∧
      ∀ R X : ℝ, 0 ≤ R → 1 ≤ X → r.idx ≠ 0 → r.ExcessLe X →
        OrbLe r W R (exp (C * (R + P.deg)) * P.dsc ^ ε * X ^ b * (r.idx : ℝ) ^ (1 - a))

/-- **Base.** The covolume of `Δ` grows at least like a positive power of `δ`. -/
def BaseC (A : Amb) (S : ℕ → Prop) : Prop :=
  ∃ (T : Probe A S) (C β : ℝ), 0 ≤ C ∧ 0 < β ∧
    ∀ (P : Arith A) (r : Rat P), S P.D → ∀ (R : ℝ) (x : A.G), 0 ≤ R → T.At r R x →
      r.idx ≠ 0 ∧ (r.idx : ℝ) * P.dsc ^ β ≤ exp (C * (R + P.deg)) * P.vol.toReal

/-! ## Decomposing the base bound through a subgroup -/

/-- A choice of auxiliary subgroup `Λ ≤ Δ` for every lattice. -/
abbrev CoreSel (A : Amb) := ∀ (P : Arith A), Rat P → Subgroup A.G

/-- The exponent allowed for `[Δ : Λ]`. It dominates `1/2` in dimension `< 15`, `1` in
dimension `< 24` and `3/2` above, and lies `1/2` below half the rank for `D > 3`. -/
def capExp (D : ℕ) : ℝ := if D < 15 then 1 / 2 else if D < 24 then 1 else 3 / 2

/-- **Index** of the auxiliary subgroup. -/
def IndexC (A : Amb) (S : ℕ → Prop) (Λ : CoreSel A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Arith A) (r : Rat P), S P.D → ∀ (R : ℝ) (x : A.G), 0 ≤ R → r.Seen R x →
      Λ P r ≤ r.over ∧ (Λ P r).relIndex r.over ≠ 0 ∧ P.Γ.relIndex (Λ P r) ≠ 0 ∧
      ((Λ P r).relIndex r.over : ℝ) ≤ exp (C * (R + P.deg)) * P.dsc ^ (capExp P.D + ε)

/-- **Covolume** of the auxiliary subgroup: `vol(Λ\G) ≥ δ^(capExp D + β) / E(C)`, written
through `vol(Λ\G) [Λ : Γ ⊓ Λ] = V [Γ : Γ ⊓ Λ]`. -/
def CovolC (A : Amb) (S : ℕ → Prop) (Λ : CoreSel A) : Prop :=
  ∃ (T : Probe A S) (C β : ℝ), 0 ≤ C ∧ 0 < β ∧
    ∀ (P : Arith A) (r : Rat P), S P.D → ∀ (R : ℝ) (x : A.G), 0 ≤ R → T.At r R x →
      Λ P r ≤ r.over → (Λ P r).relIndex r.over ≠ 0 → P.Γ.relIndex (Λ P r) ≠ 0 →
      (P.Γ.relIndex (Λ P r) : ℝ) * P.dsc ^ (capExp P.D + β) ≤
        exp (C * (R + P.deg)) * ((Λ P r).relIndex P.Γ : ℝ) * P.vol.toReal

end

end Shared
