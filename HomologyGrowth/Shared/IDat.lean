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

public import HomologyGrowth.ReductionTheory.Good
public import HomologyGrowth.Shared.Defs

@[expose] public section

/-!
# Interface for the archimedean reduction theory of isotropic forms

`IDat` is a rational model of a hermitian space with an orthogonal decomposition: a
symmetric form `J` on `ℚⁿ` and a commutative algebra of operators, spanned by the `c j`,
stable under the `J`-adjoint, together with one positive definite real form `G0` whose
adjoint preserves the real span of the operators.

* `PushC`: every `IDat` carries a thickening map from a convex set to thick frames.
* `CobC`: a thickening map gives Brown's criterion for the stabilizer of `ℤⁿ` and
  finitely many orbits of good lattices.
* `InstC`: together they give `IsoArchC`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Shared

open Matrix ReductionTheory Topology

noncomputable section

/-- The data of the rational model. -/
structure IDat (n a : ℕ) where
  J : GQ n
  symm : (gm J)ᵀ = gm J
  Jint : L0 ≤ dual (gm J) L0
  /-- The operators, spanning a commutative unital algebra. -/
  c : Fin a → MQ n
  cint : ∀ j, ∀ x ∈ L0, c j *ᵥ x ∈ L0
  /-- The index bound. -/
  m : ℤ
  m0 : m ≠ 0
  idx : ∀ x ∈ dual (gm J) L0, m • x ∈ L0
  comm : ∀ i j, c i * c j = c j * c i
  one_mem : (1 : MQ n) ∈ Submodule.span ℚ (Set.range c)
  mul_mem : ∀ i j, c i * c j ∈ Submodule.span ℚ (Set.range c)
  /-- The `J`-adjoint preserves the algebra. -/
  adj_mem : ∀ j, gi J * (c j)ᵀ * gm J ∈ Submodule.span ℚ (Set.range c)
  /-- A positive definite base form and its inverse. -/
  G0 : MR n
  G0i : MR n
  G0_mul : G0 * G0i = 1
  G0_symm : G0ᵀ = G0
  G0_pos : ∀ x, x ≠ 0 → 0 < bil G0 x x
  /-- The `G0`-adjoint preserves the real algebra. -/
  G0_adj : ∀ j, G0i * (mr (c j))ᵀ * G0 ∈ Submodule.span ℝ (Set.range fun i => mr (c i))
  /-- The `J`-dual of `G0` has the same adjoints on the algebra as `G0`. -/
  G0_dual : ∀ j, (G0i * mr (gm J) * G0i * mr (gm J)) * mr (c j) =
    mr (c j) * (G0i * mr (gm J) * G0i * mr (gm J))

/-- The ambient vector space of the convex model. -/
abbrev PV (n : ℕ) := Fin n → Fin n → ℝ

/-- Two frames are comparable within the factor `K`. -/
def Cmp {n : ℕ} (K : ℝ) (F G : Fr n) : Prop :=
  (∀ v, F.q v ≤ K * G.q v) ∧ ∀ v, G.q v ≤ K * F.q v

namespace IDat

variable {n a : ℕ} (D : IDat n a)

abbrev Jm : MQ n := gm D.J

/-- The rational algebra of operators. -/
def alg : Submodule ℚ (MQ n) := Submodule.span ℚ (Set.range D.c)

/-- The real algebra of operators. -/
def algR : Submodule ℝ (MR n) := Submodule.span ℝ (Set.range fun i => mr (D.c i))

/-- The bilinear forms `J` and `J c_j`. -/
def fm : Option (Fin a) → MQ n
  | none => D.Jm
  | some j => D.Jm * D.c j

/-- The conditions defining the group, for one matrix. -/
def Ok (g : MQ n) : Prop := gᵀ * D.Jm * g = D.Jm ∧ ∀ j, g * D.c j = D.c j * g

theorem ok_one : D.Ok 1 := ⟨by simp, fun _ => by simp⟩

theorem ok_mul {g g' : MQ n} (h : D.Ok g) (h' : D.Ok g') : D.Ok (g * g') :=
  ⟨by rw [transpose_mul, show g'ᵀ * gᵀ * D.Jm * (g * g') = g'ᵀ * (gᵀ * D.Jm * g) * g' by
      simp only [mul_assoc], h.1, h'.1],
    fun j => (Commute.mul_left (h.2 j) (h'.2 j)).eq⟩

/-- The rational isometries commuting with the operators. -/
def U : Subgroup (GQ n) where
  carrier := {g | D.Ok (gm g) ∧ D.Ok (gi g)}
  one_mem' := ⟨D.ok_one, D.ok_one⟩
  mul_mem' h h' := ⟨D.ok_mul h.1 h'.1, D.ok_mul h'.2 h.2⟩
  inv_mem' h := ⟨h.2, h.1⟩

/-- The stabilizer of `ℤⁿ` in `U`. -/
def Γ : Subgroup (GQ n) where
  carrier := {g | g ∈ D.U ∧ im g L0 = L0}
  one_mem' := ⟨D.U.one_mem, im_one _⟩
  mul_mem' {g h} hg hh := ⟨D.U.mul_mem hg.1 hh.1, by rw [im_mul, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨D.U.inv_mem hg.1, by
    conv_lhs => rw [← hg.2]
    exact im_inv_im g _⟩

/-- Good lattices. -/
structure Good (L : Lat n) : Prop where
  basis : ∃ P : GQ n, im P L0 = L
  int : L ≤ dual D.Jm L
  idx : ∀ x ∈ dual D.Jm L, D.m • x ∈ L
  stab : ∀ j, ∀ x ∈ L, D.c j *ᵥ x ∈ L

theorem good0 : D.Good L0 := ⟨⟨1, im_one _⟩, D.Jint, D.idx, D.cint⟩

/-- Admissible frames for which `L` has no short vectors. -/
structure Thick (K : ℝ) (L : Lat n) (F : Fr n) : Prop where
  bnd : ∀ o, Bnd K (mr (D.fm o)) F.q
  bndd : Bnd K (mr (gi D.J)) F.d
  gap : ∀ x ∈ L, x ≠ 0 → 1 ≤ K * F.q (qr x) * F.q (qr x)

/-- A thickening map. `act g x` is the image of the point `x` under `g`, so that
`(Φ (act g x)).q (g v)` is comparable with `(Φ x).q v`. -/
structure Push where
  C : Set (PV n)
  cv : Convex ℝ C
  act : D.Γ → PV n →ₗ[ℝ] PV n
  x0 : PV n
  x0_mem : x0 ∈ C
  act_mem : ∀ g, ∀ x ∈ C, act g x ∈ C
  act_one : ∀ x ∈ C, act 1 x = x
  act_mul : ∀ g h, ∀ x ∈ C, act (g * h) x = act g (act h x)
  K : ℝ
  one_le : 1 ≤ K
  Φ : PV n → Fr n
  thick : ∀ x ∈ C, D.Thick K L0 (Φ x)
  eqv : ∀ g, ∀ x ∈ C, Cmp K ((Φ (act g x)).mul (fr g.1)) (Φ x)
  loc : ∀ x ∈ C, ∃ W ∈ 𝓝 x, ∀ y ∈ W, y ∈ C → Cmp K (Φ x) (Φ y)
  /-- Every good lattice has a thick frame. -/
  ex : ∀ L, D.Good L → ∃ F, D.Thick K L F

end IDat

/-- Existence of thickening maps. -/
def PushC : Prop := ∀ (n a : ℕ) (D : IDat n a), Nonempty D.Push

/-- Coboundedness and finiteness of orbits. -/
def CobC : Prop := ∀ (n a : ℕ) (D : IDat n a), D.Push →
  BarFilt D.Γ ∧ ∃ R : Finset (Lat n), ∀ L, D.Good L → ∃ g ∈ D.U, ∃ L' ∈ R, im g L' = L

/-- Instantiation of the rational model. -/
def InstC (T : Theory) : Prop := PushC → CobC → IsoArchC T

end

end Shared
