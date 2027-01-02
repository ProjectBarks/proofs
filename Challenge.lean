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

public import Mathlib

@[expose] public section

/-!
# Vanishing of homology growth for `S`-arithmetic subgroups of classical groups

Abért, Gelander and Nikolov (Duke Math. J. 166 (2017); arXiv:1509.01711v2, §8.4) noted
that they knew no cocompact lattice with vanishing torsion growth in second homology over
Farber sequences. Li, Löh, Moraschini, Sauer and Uschold (arXiv:2508.01347v2,
Conjecture 1.15) conjectured that homology growth vanishes in all degrees below the real
rank. The theorem below gives such vanishing in a range of degrees for `S`-arithmetic
subgroups of classical groups, including those attached to anisotropic forms.

Let `F` be a number field and `S` a finite set of places of `F` containing all archimedean
places. In Lean, `S` denotes the finite part of this set; the archimedean places always
belong to it.

The space `V` is the right `D`-vector space `D^m` of column vectors; every
right `D`-vector space of dimension `m` has this form after a choice of basis.
-/

open NumberField IsDedekindDomain Filter Topology
open scoped TensorProduct Matrix

namespace HomologyGrowth

noncomputable section

/-! ## Homology growth -/

section Growth

variable {Γ : Type} [Group Γ]

/-- `H_j(Λ; R)` with trivial coefficients in the commutative ring `R`. -/
abbrev Hom (Λ : Type) [Group Λ] (R : Type) [CommRing R] (j : ℕ) : ModuleCat R :=
  groupHomology (Rep.trivial R Λ R) j

/-- The torsion subgroup of `H_j(Λ; ℤ)`. -/
abbrev Tors (Λ : Type) [Group Λ] (j : ℕ) : Type := AddCommGroup.torsion (Hom Λ ℤ j)

/-- `b_j(Λ; K) = dim_K H_j(Λ; K) / [Γ : Λ]`. -/
def betti (Λ : Subgroup Γ) (K : Type) [Field K] (j : ℕ) : ℝ :=
  (Module.finrank K (Hom Λ K j) : ℝ) / (Λ.index : ℝ)

/-- `t_j(Λ) = log |H_j(Λ; ℤ)_tors| / [Γ : Λ]`. -/
def tors (Λ : Subgroup Γ) (j : ℕ) : ℝ :=
  Real.log (Nat.card (Tors Λ j) : ℝ) / (Λ.index : ℝ)

/-- The proportion of fixed points of `γ` on the cosets of `Λ` in `Γ`. Inversion identifies
right cosets with left cosets and preserves fixed points. -/
def fixRatio (Λ : Subgroup Γ) (γ : Γ) : ℝ :=
  (Nat.card (MulAction.fixedBy (Γ ⧸ Λ) γ) : ℝ) / (Λ.index : ℝ)

/-- A sequence of finite index subgroups is admissible if, for every element of infinite
order, the proportion of its fixed points on the cosets tends to `0`. -/
def Admissible (Λ : ℕ → Subgroup Γ) : Prop :=
  (∀ i, (Λ i).FiniteIndex) ∧
    ∀ γ : Γ, ¬ IsOfFinOrder γ → Tendsto (fun i ↦ fixRatio (Λ i) γ) atTop (𝓝 0)

/-- Homology growth vanishes in degrees `j ≤ n`: for every admissible sequence and every
`j ≤ n`, the homology groups involved are finite (finitely generated), `t_j → 0`, and
`b_j(Λ_i; K) → 0` uniformly over all fields `K`. -/
def Vanishes (Γ : Type) [Group Γ] (n : ℕ) : Prop :=
  ∀ Λ : ℕ → Subgroup Γ, Admissible Λ → ∀ j ≤ n,
    (∀ i, Finite (Tors (Λ i) j) ∧
      ∀ (K : Type) [Field K], FiniteDimensional K (Hom (Λ i) K j)) ∧
    Tendsto (fun i ↦ tors (Λ i) j) atTop (𝓝 0) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ (K : Type) [Field K], betti (Λ i) K j < ε

end Growth

/-! ## Places -/

/-- The finite places of `F`. -/
abbrev FinPlace (F : Type) [Field F] [NumberField F] : Type := HeightOneSpectrum (𝓞 F)

/-- The places of `F`. -/
abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinPlace F

variable {F : Type} [Field F] [NumberField F]

/-- Membership in the set of places consisting of all archimedean places and `S`. -/
def InS (S : Finset (FinPlace F)) : Place F → Prop
  | .inl _ => True
  | .inr v => v ∈ S

/-- `F_v ⊗_F A` is not a division algebra. For a quadratic extension `A = E` this says that
`v` splits in `E`; for a quaternion algebra `A = D` over `F` it says that `D_v ≅ M₂(F_v)`. -/
def Splits (A : Type) [Ring A] [Algebra F A] : Place F → Prop
  | .inl v => ∃ x : v.Completion ⊗[F] A, x ≠ 0 ∧ ¬ IsUnit x
  | .inr v => ∃ x : v.adicCompletion F ⊗[F] A, x ≠ 0 ∧ ¬ IsUnit x

/-! ## Forms over division algebras with involution -/

/-- An `F`-linear involution (antiautomorphism of order dividing two) of `D`. -/
structure Involution (F D : Type) [Field F] [Ring D] [Algebra F D] where
  toFun : D → D
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun b * toFun a
  involutive : ∀ a, toFun (toFun a) = a
  map_algebraMap : ∀ a : F, toFun (algebraMap F D a) = algebraMap F D a

/-- Right multiplication of a column vector by a scalar. -/
def rmul {D : Type} [Ring D] {m : ℕ} (x : Fin m → D) (c : D) : Fin m → D := fun i ↦ x i * c

/-- An `ε`-hermitian form on the right `D`-vector space `D^m`: biadditive,
`h(x, yc) = h(x, y)c` and `h(y, x) = ε ι(h(x, y))`. -/
structure Form {D : Type} [Ring D] [Algebra F D] (ι : Involution F D) (ε : ℤ) (m : ℕ) where
  h : (Fin m → D) → (Fin m → D) → D
  add_left : ∀ x x' y, h (x + x') y = h x y + h x' y
  add_right : ∀ x y y', h x (y + y') = h x y + h x y'
  smul_right : ∀ x y c, h x (rmul y c) = h x y * c
  symm : ∀ x y, h y x = ε • ι.toFun (h x y)

variable {D : Type} [DivisionRing D] [Algebra F D] {ι : Involution F D} {ε : ℤ} {m : ℕ}

namespace Form

/-- The form is nondegenerate. -/
def Nondeg (h : Form ι ε m) : Prop := ∀ x, (∀ y, h.h x y = 0) → x = 0

/-- The form is anisotropic. -/
def Aniso (h : Form ι ε m) : Prop := ∀ x, h.h x x = 0 → x = 0

/-- The group `U(V, h)(F)` of `D`-linear isometries. -/
def isom (h : Form ι ε m) : Subgroup (GL (Fin m) D) where
  carrier := {g | ∀ x y, h.h ((g : Matrix (Fin m) (Fin m) D) *ᵥ x)
    ((g : Matrix (Fin m) (Fin m) D) *ᵥ y) = h.h x y}
  one_mem' := by intro x y; simp
  mul_mem' := by
    intro g k hg hk x y
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hk]
  inv_mem' := by
    intro g hg x y
    rw [← hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv]
    simp

end Form

/-- A splitting of the algebra `M_m(D)` of `D`-linear endomorphisms of `V`, where `D` has
degree `d` over its center `E`: an `E`-algebra homomorphism to `md × md` matrices over an
algebraic closure of `E`. For `m ≥ 1` it induces an isomorphism after base change. -/
abbrev Splitting (E D : Type) [Field E] [Ring D] [Algebra E D] (d m : ℕ) : Type :=
  Matrix (Fin m) (Fin m) D →ₐ[E] Matrix (Fin (m * d)) (Fin (m * d)) (AlgebraicClosure E)

/-- The reduced norm of an endomorphism of `V`, computed through a splitting. -/
def nrd {E : Type} [Field E] [Algebra E D] {d : ℕ} (φ : Splitting E D d m) :
    Matrix (Fin m) (Fin m) D →* AlgebraicClosure E :=
  Matrix.detMonoidHom.comp φ.toMonoidHom

/-- The group `G(F)`: the isometries of reduced norm one. Any two splittings differ by
conjugation, so one or all of them give the same group. This is `SU(V, h)` for hermitian
forms over `E` or `D`, `SO(V, h)` for quadratic forms, and the identity component of the
isometry group for quaternionic hermitian and skew-hermitian forms. -/
def G (E : Type) [Field E] [Algebra E D] (d : ℕ) (h : Form ι ε m) : Subgroup (GL (Fin m) D) :=
  h.isom ⊓ ⨅ φ : Splitting E D d m, ((nrd φ).comp (Units.coeHom _)).ker

/-! ## `S`-arithmetic subgroups -/

/-- `a ≠ 0` and every prime divisor of `a` lies in `S`. -/
def SuppIn (S : Finset (FinPlace F)) (a : 𝓞 F) : Prop :=
  a ≠ 0 ∧ ∀ v : FinPlace F, a ∈ v.asIdeal → v ∈ S

/-- `x` lies in `L_S = O_{F,S} L`. -/
def InLS (S : Finset (FinPlace F)) (L : Submodule (𝓞 F) (Fin m → D)) (x : Fin m → D) : Prop :=
  ∃ a : 𝓞 F, SuppIn S a ∧ (a : F) • x ∈ L

/-- The stabilizer in `H` of `L_S`. -/
def stab (H : Subgroup (GL (Fin m) D)) (S : Finset (FinPlace F))
    (L : Submodule (𝓞 F) (Fin m → D)) : Subgroup H where
  carrier := {g | ∀ x, InLS S L x →
    InLS S L (((g : GL (Fin m) D) : Matrix (Fin m) (Fin m) D) *ᵥ x) ∧
    InLS S L ((((g⁻¹ : H) : GL (Fin m) D) : Matrix (Fin m) (Fin m) D) *ᵥ x)}
  one_mem' := by intro x hx; simpa using hx
  mul_mem' := by
    intro g k hg hk x hx
    refine ⟨?_, ?_⟩
    · simpa [Matrix.mulVec_mulVec] using (hg _ (hk x hx).1).1
    · have := (hk _ (hg x hx).2).2
      rw [Matrix.mulVec_mulVec] at this
      simpa [mul_inv_rev] using this
  inv_mem' := fun hg x hx ↦ ⟨(hg x hx).2, by rw [inv_inv]; exact (hg x hx).1⟩

/-- `Γ` is an `S`-arithmetic subgroup of `H`: it is commensurable with the stabilizer of
`O_{F,S} L` for an `O_F`-lattice `L` in `V`. -/
def IsSArith (H : Subgroup (GL (Fin m) D)) (S : Finset (FinPlace F)) (Γ : Subgroup H) : Prop :=
  ∃ L : Submodule (𝓞 F) (Fin m → D), L.FG ∧ Submodule.span F (L : Set (Fin m → D)) = ⊤ ∧
    Γ.Commensurable (stab H S L)

/-! ## Signatures and weights -/

/-- The largest dimension of a subspace of `V` on which the values `h(x, x) ∈ F`, `x ≠ 0`,
are positive under `σ`. For `σ` a real embedding this is the positive index of the
signature of `h` at the corresponding real place. -/
def posIndex (h : Form ι ε m) (σ : F → ℝ) : ℕ :=
  sSup {k | ∃ W : Submodule Dᵐᵒᵖ (Fin m → D), Module.finrank Dᵐᵒᵖ W = k ∧
    ∀ x ∈ W, x ≠ 0 → ∃ a : F, algebraMap F D a = h.h x x ∧ 0 < σ a}

/-- `ρ = min(p, q)` for the signature `(p, q)` of `h` at the real place `v`. -/
def rho (h : Form ι ε m) {v : InfinitePlace F} (hv : v.IsReal) : ℕ :=
  min (posIndex h (InfinitePlace.embedding_of_isReal hv))
    (posIndex h fun a ↦ -InfinitePlace.embedding_of_isReal hv a)

/-- `w_v = ⌊(l + 1)/(s + 1)⌋`. -/
def wUnif (s l : ℕ) : ℕ := (l + 1) / (s + 1)

/-- `w_v = max(1, ⌊ρ/2⌋)` for `ρ ≥ 1`, and `0` (no statement) for `ρ = 0`. -/
def wSig (r : ℕ) : ℕ := if r = 0 then 0 else max 1 (r / 2)

open Classical in
/-- The weight `wSig (rho h hv)` at a real place, `0` elsewhere. -/
def wReal (h : Form ι ε m) : Place F → ℕ
  | .inl v => if hv : v.IsReal then wSig (rho h hv) else 0
  | .inr _ => 0

/-- The weight `w_v` for quadratic forms: `wReal` at real places, `wUnif 2 m` at complex
places and `wUnif 5 m` at finite places. -/
def wO (h : Form ι ε m) : Place F → ℕ
  | .inl v => open Classical in if v.IsReal then wReal h (.inl v) else wUnif 2 m
  | .inr _ => wUnif 5 m

open Classical in
/-- The weight `w_v` for hermitian forms over `D = E`, at places not split in `E`: `wReal`
at real places and `wUnif 3 m` at finite places. -/
def wU (h : Form ι ε m) : Place F → ℕ
  | .inl v => if Splits D (.inl v : Place F) then 0 else wReal h (.inl v)
  | .inr v => if Splits D (.inr v : Place F) then 0 else wUnif 3 m

open Classical in
/-- The weight `w_v` for quaternionic hermitian forms: `wUnif 1 m` where `D_v` splits and
`wReal` at the other real places. -/
def wC (h : Form ι ε m) (v : Place F) : ℕ :=
  if Splits D v then wUnif 1 m else wReal h v

open Classical in
/-- The weight `w_v` for quaternionic skew-hermitian forms: `wUnif 2 m` at real places
where `D_v` is a division algebra. -/
def wD (_h : Form ι ε m) : Place F → ℕ
  | .inl v => if v.IsReal ∧ ¬ Splits D (.inl v : Place F) then wUnif 2 m else 0
  | .inr _ => 0

/-- `ι` is the canonical involution of the quaternion algebra `D` over `F`. -/
def IsCanonical (ι : Involution F D) : Prop :=
  ∀ x : D, ι.toFun x + x ∈ Set.range (algebraMap F D) ∧
    ι.toFun x * x ∈ Set.range (algebraMap F D)

/-! ## The statements -/

/-- Conclusion of Theorem B for one form with weights `w`: a splitting exists, and for every
place `v` of `S` with `w v ≥ 1` homology growth vanishes in degrees `j ≤ w v - 1`. -/
def ConclB (E : Type) [Field E] [Algebra E D] (d : ℕ) (h : Form ι ε m) (w : Place F → ℕ) :
    Prop :=
  Nonempty (Splitting E D d m) ∧
  ∀ (S : Finset (FinPlace F)) (v : Place F), InS S v → 1 ≤ w v →
    ∀ Γ : Subgroup (G E d h), IsSArith (G E d h) S Γ → Vanishes Γ (w v - 1)

/-- Theorem A. Let `E/F` be quadratic, `D` a central division algebra of degree `d` over `E`
with an involution of the second kind, and `h` a nondegenerate hermitian form in `m ≥ 2`
variables over `D`. If some place of `S` splits in `E` and either `h` is anisotropic or
`d = 1`, then homology growth vanishes in degrees `j ≤ m - 2` for every `S`-arithmetic
subgroup of `SU(V, h)`. -/
def ThmA : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
    (D : Type) [DivisionRing D] [Algebra F D] [Algebra E D] [IsScalarTower F E D]
    [Algebra.IsCentral E D] (d m : ℕ) (ι : Involution F D) (h : Form ι 1 m)
    (S : Finset (FinPlace F)),
    Module.finrank F E = 2 → 1 ≤ d → Module.finrank E D = d ^ 2 →
    (∃ e : E, ι.toFun (algebraMap E D e) ≠ algebraMap E D e) →
    2 ≤ m → h.Nondeg → (h.Aniso ∨ d = 1) → (∃ v : Place F, InS S v ∧ Splits E v) →
    Nonempty (Splitting E D d m) ∧
    ∀ Γ : Subgroup (G E d h), IsSArith (G E d h) S Γ → Vanishes Γ (m - 2)

/-- Theorem B. For an anisotropic form in `l` variables of one of four types, homology growth
vanishes in degrees `j ≤ w_v - 1` for every `S`-arithmetic subgroup of the identity component
of the special isometry group, whenever `v ∈ S` has weight `w_v ≥ 1`. -/
def ThmB : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (l : ℕ),
    -- (O) quadratic forms over `F`
    (∀ (ι : Involution F F) (h : Form ι 1 l), h.Aniso → ConclB F 1 h (wO h)) ∧
    -- (U) hermitian forms over a quadratic extension `E/F`
    (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (ι : Involution F E)
      (h : Form ι 1 l), Module.finrank F E = 2 → (∃ e : E, ι.toFun e ≠ e) → h.Aniso →
      ConclB E 1 h (wU h)) ∧
    -- (C), (D) hermitian and skew-hermitian forms over a quaternion division algebra
    (∀ (D : Type) [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
      (ι : Involution F D), Module.finrank F D = 4 → IsCanonical ι →
      (∀ h : Form ι 1 l, h.Aniso → ConclB F 2 h (wC h)) ∧
      (∀ h : Form ι (-1) l, h.Aniso → ConclB F 2 h (wD h)))

end

/-- **Vanishing of homology growth.** Theorems A and B hold for every number field. In
particular, for an anisotropic hermitian form in `m ≥ 4` variables over a quadratic
extension in which some archimedean place splits, the normalized torsion and Betti numbers
of an arithmetic subgroup of `SU(V, h)` vanish in degree two along every admissible
sequence of finite index subgroups. -/
theorem vanishes_homology_growth : ThmA ∧ ThmB := sorry

end HomologyGrowth
