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

public import CubicKernel.Base
public import CubicKernel.Defs

@[expose] public section

/-!
# Shared definitions and intermediate statements

The inner proof shows `Z.CSP`, the congruence subgroup property for `S = ∅`. `Bridge` derives
the statements of the main theorem for every admissible `S`.

Bare numbers such as "Lemma 2" or "Proposition 13" in the comments of this development are
listed in the table of numbered lemmas in `PROOF.md`.

Each statement in `CubicKernel.Core.Contract` is an implication from the statements it may use to the
statement it provides. Class field theory comes from the `TauCeti` library
(`TauCeti.NumberTheory.ClassFieldTheory`, `TauCeti.NumberTheory.Chebotarev`).
-/

open NumberField IsDedekindDomain TensorProduct Polynomial Filter
open scoped Topology

namespace CubicKernel.Core

open CubicKernel.Defs

noncomputable section

/-! ## Cubic polynomials -/

/-- `z³ + a z² + b z + c`. -/
def cub {R : Type*} [Ring R] (a b c z : R) : R := z ^ 3 + a * z ^ 2 + b * z + c

/-- The polynomial `X³ + a X² + b X + c`. -/
def cubPoly {R : Type*} [CommRing R] (a b c : R) : R[X] := X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The discriminant of `z³ + a z² + b z + c`. -/
def disc3 {R : Type*} [CommRing R] (a b c : R) : R :=
  18 * a * b * c - 4 * a ^ 3 * c + a ^ 2 * b ^ 2 - 4 * b ^ 3 - 27 * c ^ 2

/-- `z³ + a z² + b z + c` has three distinct roots modulo `p`. -/
def SplitMod (p : ℕ) (a b c : ℤ) : Prop :=
  ∃ r s t : ZMod p, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ cub (a : ZMod p) b c r = 0 ∧
    cub (a : ZMod p) b c s = 0 ∧ cub (a : ZMod p) b c t = 0

/-- `z³ + a z² + b z + c` has no root modulo `p`. -/
def InertMod (p : ℕ) (a b c : ℤ) : Prop := ∀ z : ZMod p, cub (a : ZMod p) b c z ≠ 0

/-! ## The setup -/

/-- `3 × 3` matrices. -/
abbrev M3 (R : Type) : Type := Matrix (Fin 3) (Fin 3) R

/-- `SL₃(R)`. -/
abbrev SL3 (R : Type) [CommRing R] : Type := Matrix.SpecialLinearGroup (Fin 3) R

/-- A central division algebra of degree 3 over `ℚ` with a splitting and a maximal order. -/
structure Setup where
  D : Type
  [ring : DivisionRing D]
  [alg : Algebra ℚ D]
  [central : Algebra.IsCentral ℚ D]
  [fin : FiniteDimensional ℚ D]
  rank : Module.finrank ℚ D = 9
  φ : Splitting D
  O : Submodule ℤ D
  maxO : IsMaxOrder O

attribute [instance] Setup.ring Setup.alg Setup.central Setup.fin

/-- `x ∈ p^n ℤ_v`. -/
def VDeep (v : Place) (n : ℤ) (x : Kv v) : Prop := Valued.v x ≤ WithZero.exp (-n)

/-- `g ≡ 1 mod p^n`, entrywise. -/
def SLCong {v : Place} (n : ℕ) (g : SL3 (Kv v)) : Prop :=
  ∀ i j, VDeep v n ((g : M3 (Kv v)) i j - (1 : M3 (Kv v)) i j)

/-- `g = diag(d)`. -/
def IsDiag {R : Type} [CommRing R] (g : SL3 R) (d : Fin 3 → R) : Prop :=
  (g : M3 R) = Matrix.diagonal d

namespace Setup

variable (Z : Setup)

/-- `G(ℚ) = SL₁(D)`. -/
abbrev G : Type := CubicKernel.Defs.G Z.φ

/-- `Γ = O¹`. -/
abbrev Gamma : Type := arith Z.φ Z.maxO.1 ∅

/-- The underlying element of `Γ`. -/
abbrev elt (g : Z.Gamma) : Z.D := val (g : Z.G)

/-- `x ∈ n O`. -/
def InNO (n : ℕ) (x : Z.D) : Prop := ∃ y ∈ Z.O, x = (n : ℤ) • y

/-- The congruence subgroup property. -/
def CSP : Prop := CongruenceSubgroupProperty Z.φ Z.maxO.1

/-- `v ∈ Ram`. -/
def Ram (v : Place) : Prop := Ramifies Z.D v

/-- The reduced characteristic polynomial of `x` is `X³ + a X² + b X + c`. -/
def HasChar (x : Z.D) (a b c : ℚ) : Prop :=
  (Z.φ x).charpoly = cubPoly (a : AlgebraicClosure ℚ) b c

/-- `D_v = ℚ_v ⊗ D`. -/
abbrev Dv (v : Place) : Type := Kv v ⊗[ℚ] Z.D

/-- `G_v`. -/
abbrev Gv (v : Place) : Type := ((nrdBase Z.φ (Kv v)).comp (Units.coeHom (Z.Dv v))).ker

/-- The embedding `D → D_v`. -/
def loc (v : Place) : Z.D →ₐ[ℚ] Z.Dv v := Algebra.TensorProduct.includeRight

/-- The underlying element of `G_v`. -/
abbrev lval {v : Place} (g : Z.Gv v) : Z.Dv v := ((g : (Z.Dv v)ˣ) : Z.Dv v)

/-- The embedding `G(ℚ) → G_v`. -/
def toLoc (v : Place) : Z.G →* Z.Gv v :=
  ((Units.map (Z.loc v).toMonoidHom).comp (CubicKernel.Defs.G Z.φ).subtype).codRestrict _ fun g ↦ by
    have h : (Z.φ (val g) : M3 (AlgebraicClosure ℚ)).det = 1 := g.2
    change ((Z.φ.baseChange (Kv v)) (1 ⊗ₜ val g)).det = 1
    rw [Splitting.baseChange_tmul, ← AlgHom.map_det, h, map_one]

/-- `x ∈ p^n (O ⊗ ℤ_v)`. -/
def InOv (v : Place) (n : ℕ) (x : Z.Dv v) : Prop :=
  x ∈ AddSubgroup.closure {x | ∃ r : Kv v, VDeep v n r ∧ ∃ y ∈ Z.O, x = r • Z.loc v y}

/-- `g ∈ K_v(n)`; for `n = 0` this is `K_v`. -/
def InK (v : Place) (n : ℕ) (g : Z.Gv v) : Prop := Z.InOv v n (Z.lval g - 1)

/-- `g ∈ K_v(ord_v n)`. -/
def InKn (v : Place) (n : ℕ) (g : Z.Gv v) : Prop := Z.InK v (n.factorization v.prime) g

/-- `g ≡ 1 mod n` at every ramified place. -/
def NearRam (n : ℕ) (g : Z.G) : Prop := ∀ v, Z.Ram v → Z.InKn v n (Z.toLoc v g)

end Setup

/-! ## Orders and local models -/

/-- An identification `D_v ≅ M₃(ℚ_v)` carrying `O ⊗ ℤ_v` onto `M₃(ℤ_v)`. -/
structure MatModel (Z : Setup) (v : Place) where
  ψ : Z.Dv v ≃ₐ[Kv v] M3 (Kv v)
  charpoly : ∀ (x : Z.D) (a b c : ℚ), Z.HasChar x a b c →
    (ψ (Z.loc v x)).charpoly = cubPoly (a : Kv v) b c
  mem : ∀ (n : ℕ) x, Z.InOv v n x ↔ ∀ i j, VDeep v n (ψ x i j)
  e : Z.Gv v ≃* SL3 (Kv v)
  e_eq : ∀ g, (e g : M3 (Kv v)) = ψ (Z.lval g)
  mem_K : ∀ n g, SLCong n (e g) ↔ Z.InK v n g

/-- Some cubic division algebra over `ℚ` exists, and each has a splitting and a maximal
order. -/
def ExistsAlg : Prop :=
  (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 9) ∧
  ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
    [FiniteDimensional ℚ D], Module.finrank ℚ D = 9 →
    Nonempty (Splitting D) ∧ ∃ O : Submodule ℤ D, IsMaxOrder O

/-- Facts about the maximal order `O`. -/
structure OrderApi (Z : Setup) : Prop where
  finite_ram : {v | Z.Ram v}.Finite
  /-- The reduced characteristic polynomial is rational, and integral on `O`. -/
  char : ∀ x : Z.D, ∃ a b c : ℚ, Z.HasChar x a b c
  char_int : ∀ x ∈ Z.O, ∃ a b c : ℤ, Z.HasChar x a b c
  /-- Cayley–Hamilton. -/
  cayley : ∀ x a b c, Z.HasChar x a b c → cub (a : Z.D) b c x = 0
  /-- For noncentral `x`, every monic cubic over `ℚ` vanishing at `x` is its characteristic
  polynomial. -/
  char_of_root : ∀ (x : Z.D) (a b c : ℚ), x ∉ Set.range (algebraMap ℚ Z.D) →
    cub (a : Z.D) b c x = 0 → Z.HasChar x a b c
  /-- `D` splits over `ℝ`. -/
  real : ∃ ψ : Z.D →ₐ[ℚ] M3 ℝ, ∀ x a b c, Z.HasChar x a b c →
    (ψ x).charpoly = cubPoly (a : ℝ) b c
  model : ∀ v, ¬ Z.Ram v → Nonempty (MatModel Z v)
  /-- At a ramified place `D_v` is a division algebra and `O ⊗ ℤ_v` contains every element
  integral over `ℤ_v`. -/
  ram_div : ∀ v, Z.Ram v → ∀ x : Z.Dv v, x ≠ 0 → IsUnit x
  ram_mem : ∀ v, Z.Ram v → ∀ x : Z.Dv v, IsIntegral (v.adicCompletionIntegers ℚ) x →
    Z.InOv v 0 x
  /-- Membership in `n O` is local. -/
  inNO_iff : ∀ n : ℕ, n ≠ 0 → ∀ x : Z.D,
    Z.InNO n x ↔ ∀ v, Z.InOv v (n.factorization v.prime) (Z.loc v x)
  mem_gamma : ∀ g : Z.G, g ∈ arith Z.φ Z.maxO.1 ∅ ↔ Z.InNO 1 (val g)
  /-- `K_v(n)` is a subgroup, normal in `K_v`, of finite index. -/
  subgroup : ∀ (v : Place) (n : ℕ), ∃ H : Subgroup (Z.Gv v), (∀ g, g ∈ H ↔ Z.InK v n g) ∧
    ∀ c g, Z.InK v 0 c → g ∈ H → c * g * c⁻¹ ∈ H
  anti : ∀ (v : Place) (m n : ℕ) (g : Z.Gv v), m ≤ n → Z.InK v n g → Z.InK v m g
  index : ∀ (v : Place) (n : ℕ), ∃ T : Finset (Z.Gv v), ∀ g, Z.InK v 0 g →
    ∃ c ∈ T, Z.InK v n (c⁻¹ * g)
  /-- `Γ(n)` is a normal subgroup of finite index. -/
  cong : ∀ n : ℕ, n ≠ 0 → ∃ H : Subgroup Z.Gamma, H.Normal ∧ H.FiniteIndex ∧
    ∀ g, g ∈ H ↔ Z.InNO n (Z.elt g - 1)

/-- Strong approximation: `G(ℚ)` is dense in `G(𝔸_f)`. -/
def StrongApprox (Z : Setup) : Prop :=
  ∀ (T : Finset Place) (g : ∀ v, Z.Gv v) (n : ℕ), n ≠ 0 →
    ∃ x : Z.G, (∀ v ∈ T, Z.InKn v n ((g v)⁻¹ * Z.toLoc v x)) ∧
      ∀ v ∉ T, Z.InK v 0 (Z.toLoc v x)

/-! ## The completion -/

/-- The arithmetic completion of `G(ℚ)` over `G(𝔸_f)`, the restricted product of the `G_v`
with respect to the `K_v`. -/
structure Completion (Z : Setup) where
  A : Type
  [grpA : Group A]
  [topA : TopologicalSpace A]
  [isTopA : IsTopologicalGroup A]
  comp : ∀ v : Place, A →* Z.Gv v
  incl : ∀ v : Place, Z.Gv v →* A
  comp_incl : ∀ v g, comp v (incl v g) = g
  comp_incl_ne : ∀ v w, w ≠ v → ∀ g, comp w (incl v g) = 1
  ext : ∀ x y : A, (∀ v, comp v x = comp v y) → x = y
  range : ∀ f : ∀ v, Z.Gv v,
    (∃ x : A, ∀ v, comp v x = f v) ↔ {v : Place | ¬ Z.InK v 0 (f v)}.Finite
  /-- The subgroups `K(n)` form a basis of neighbourhoods of `1`. -/
  basisA : ∀ U : Set A, U ∈ 𝓝 (1 : A) ↔
    ∃ n : ℕ, n ≠ 0 ∧ {x : A | ∀ v, Z.InKn v n (comp v x)} ⊆ U
  E : Type
  [grpE : Group E]
  [topE : TopologicalSpace E]
  [isTopE : IsTopologicalGroup E]
  [t2E : T2Space E]
  θ : E →* A
  continuous_θ : Continuous θ
  isOpenMap_θ : IsOpenMap θ
  surjective_θ : Function.Surjective θ
  ι : Z.G →* E
  θ_ι : ∀ g v, comp v (θ (ι g)) = Z.toLoc v g
  dense_ι : DenseRange ι
  compact : IsCompact {e : E | ∀ v, Z.InK v 0 (comp v (θ e))}
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  universal : ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ g : Z.Gamma, ι g ∈ U ↔ g ∈ H

attribute [instance] Completion.grpA Completion.topA Completion.isTopA Completion.grpE
  Completion.topE Completion.isTopE Completion.t2E

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def commElt {G : Type} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

namespace Completion

variable {Z : Setup} (X : Completion Z)

/-- The congruence kernel. -/
abbrev C : Subgroup X.E := X.θ.ker

/-- `K(n)` in `G(𝔸_f)`. -/
def Kn (n : ℕ) : Set X.A := {x | ∀ v, Z.InKn v n (X.comp v x)}

/-- `θ⁻¹(K)`, the profinite completion of `Γ`. -/
def preK : Set X.E := X.θ ⁻¹' X.Kn 1

/-- The image of `g ∈ Γ`. -/
abbrev ofG (g : Z.Gamma) : X.E := X.ι g

/-- Conjugation on the kernel. -/
def cj (e : X.E) (c : X.C) : X.C := ⟨e * c * e⁻¹, X.θ.normal_ker.conj_mem _ c.2 e⟩

/-- `C = cl([C, C])`. -/
def TopPerfect : Prop := (commutator X.C).topologicalClosure = ⊤

/-- `N` is a closed subgroup of `C`, normal in `Ghat`. -/
def IsLayer (N : Subgroup X.E) : Prop := N ≤ X.C ∧ N.Normal ∧ IsClosed (N : Set X.E)

/-- `C/N` is central in `Ghat/N`. -/
def Central (N : Subgroup X.E) : Prop := ∀ c ∈ X.C, ∀ e : X.E, commElt e c ∈ N

/-- `v ∈ Z(C/N)`: `D` splits at `v` and every element of `G_v` has a lift centralizing
`C/N`. -/
def InZ (N : Subgroup X.E) (v : Place) : Prop :=
  ¬ Z.Ram v ∧ ∀ g : Z.Gv v, ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, commElt e c ∈ N

/-- Basic facts about the completion. -/
structure Api : Prop where
  mem_gamma : ∀ g : Z.G, g ∈ arith Z.φ Z.maxO.1 ∅ ↔ X.θ (X.ι g) ∈ X.Kn 1
  mem_cong : ∀ n : ℕ, n ≠ 0 → ∀ g : Z.Gamma, Z.InNO n (Z.elt g - 1) ↔ X.θ (X.ofG g) ∈ X.Kn n
  subgroup : ∀ n : ℕ, n ≠ 0 → ∃ H : Subgroup X.A, (H : Set X.A) = X.Kn n ∧
    IsOpen (H : Set X.A) ∧ ∀ c ∈ X.Kn 1, ∀ h ∈ H, c * h * c⁻¹ ∈ H
  dense : X.preK ⊆ closure (Set.range X.ofG)
  compact_C : IsCompact (X.C : Set X.E)
  closed_θ : IsClosedMap X.θ
  /-- Every neighbourhood of `1` contains all of `K` outside finitely many places. -/
  tail : ∀ U ∈ 𝓝 (1 : X.A), ∃ V₀ : Finset Place,
    ∀ x : X.A, (∀ v, Z.InK v 0 (X.comp v x) ∧ (v ∈ V₀ → X.comp v x = 1)) → x ∈ U
  commute : ∀ (v : Place) (g : Z.Gv v) (x : X.A), X.comp v x = 1 → Commute (X.incl v g) x

end Completion

/-- The completion exists and its kernel vanishes exactly when `Γ` has the congruence
subgroup property. -/
def GroupApi (Z : Setup) : Prop :=
  Nonempty (Completion Z) ∧ ∀ X : Completion Z, (X.C = ⊥ ↔ Z.CSP) ∧ X.Api

/-- The statements of the main theorem for every admissible `S`. -/
def Bridge (Z : Setup) : Prop :=
  Z.CSP → ∀ S : Finset Place, (∀ v ∈ S, ¬ Ramifies Z.D v) →
    InducesArithmeticTopology Z.φ Z.maxO.1 S ∧
      Function.Surjective (theta Z.φ Z.maxO.1 S) ∧ kernel Z.φ Z.maxO.1 S = ⊥

/-! ## Finite quotients of `G(ℚ)` and Lemma 2 -/

/-- Every finite abelian quotient of a `Ram`-adic congruence subgroup of `G(ℚ)` is
`Ram`-adically continuous (Platonov–Rapinchuk, Theorem 9.3). -/
def AbelianMP (Z : Setup) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ n' : ℕ, n' ≠ 0 ∧ ∀ F : Subgroup Z.G, (∀ g, g ∈ F ↔ Z.NearRam n g) →
    ∀ (B : Type) [CommGroup B] [Finite B] (χ : F →* B) (g : F), Z.NearRam n' g → χ g = 1

/-- Margulis–Platonov for finite quotients: every finite-index normal subgroup of `G(ℚ)`
contains a `Ram`-adic congruence subgroup. -/
def MP (Z : Setup) : Prop :=
  ∀ N : Subgroup Z.G, N.Normal → N.FiniteIndex → ∃ n : ℕ, n ≠ 0 ∧ ∀ g, Z.NearRam n g → g ∈ N

/-- No nontrivial quotient of `C` is central: the metaplectic kernel vanishes. -/
def NoCentral (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → X.Central N → N = X.C

/-- A noncentral quotient of `C` is moved by infinitely many places (Prasad–Rapinchuk,
arXiv:1503.03713, Proposition 2.5 and Theorem 4.3). -/
def Moving (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → ¬ X.Central N →
    {v : Place | ¬ Z.Ram v ∧ ¬ X.InZ N v}.Infinite

/-! ## Data and good elements -/

/-- A datum: a finite set `Qv` of split primes `v ≥ 7`, an exponent `k0 ≥ 1` and a fixed
modulus `mfix` prime to `Qv`. -/
structure Datum (Z : Setup) where
  Qv : Finset Place
  k0 : ℕ
  mfix : ℕ
  adm : ∀ v ∈ Qv, 7 ≤ v.prime ∧ ¬ Z.Ram v
  k0_pos : 1 ≤ k0
  mfix_pos : mfix ≠ 0
  coprime : ∀ v ∈ Qv, ¬ v.prime ∣ mfix

namespace Datum

variable {Z : Setup} (d : Datum Z)

/-- The modulus `M_fix ∏_{v ∈ Qv} v^{k0}`. -/
def level : ℕ := d.mfix * ∏ v ∈ d.Qv, v.prime ^ d.k0

/-- The primes of `Qv`. -/
def primes : Finset ℕ := d.Qv.image Place.prime

/-- `Good_v`: `t ≡ 1 mod level`, `(t - 1)/v^{k0}` has three distinct eigenvalues modulo `v`,
and some `s ∈ Γ` commuting with `t` is nonscalar modulo `v`. -/
def Good (v : Place) : Set Z.Gamma :=
  {t | Z.InNO d.level (Z.elt t - 1) ∧
    ∃ u ∈ Z.O, Z.elt t - 1 = ((v.prime ^ d.k0 : ℕ) : ℤ) • u ∧
      ∃ a b c : ℤ, Z.HasChar u a b c ∧ SplitMod v.prime a b c ∧
        ∃ s : Z.Gamma, Commute t s ∧ ∀ r : ℤ, ¬ Z.InNO v.prime (Z.elt s - r)}

end Datum

/-- The matrix form of `Good_v`, in every model: `t` and `s` are simultaneously diagonal
over `ℤ_v`. -/
def GoodDiag (Z : Setup) : Prop :=
  ∀ (d : Datum Z), ∀ v ∈ d.Qv, ∀ M : MatModel Z v, ∀ t ∈ d.Good v,
    ∃ (s : Z.Gamma) (k : SL3 (Kv v)) (τ σ : Fin 3 → Kv v), Commute t s ∧ SLCong 0 k ∧
      IsDiag (k⁻¹ * M.e (Z.toLoc v t) * k) τ ∧ IsDiag (k⁻¹ * M.e (Z.toLoc v s) * k) σ ∧
      (∀ i, VDeep v d.k0 (τ i - 1)) ∧
      (∀ i j, i ≠ j → Valued.v (τ i - τ j) = WithZero.exp (-(d.k0 : ℤ))) ∧
      ∃ i j, ¬ VDeep v 1 (σ i - σ j)

/-! ## The criterion -/

/-- The mass of a set under a finitely supported measure. -/
def mass {Γ : Type*} (μ : Γ →₀ ℝ) (A : Set Γ) : ℝ :=
  open Classical in ∑ g ∈ μ.support, if g ∈ A then μ g else 0

/-- Upper equidistribution in finite quotients, with an error polynomial in `|Q|`. -/
def Equidistributes {Γ : Type} [Group Γ] (μ : ℝ → Γ →₀ ℝ) : Prop :=
  ∃ (C₃ c₃ : ℝ) (a : ℕ), 0 < C₃ ∧ 0 < c₃ ∧ ∀ᶠ X in atTop,
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Ev : Set Q,
      mass (μ X) (pr ⁻¹' Ev) ≤ Nat.card Ev / Nat.card Q + C₃ * (Nat.card Q : ℝ) ^ a * X ^ (-c₃)

/-- Proposition 13: for large `T` some `good v` is not covered by an exponentially small
subset of a finite quotient of size at most `exp (T ^ C₅)`. -/
def NoCover {Γ ι : Type} [Group Γ] (s : Finset ι) (good : ι → Set Γ) : Prop :=
  ∀ C₅ : ℝ, 0 < C₅ → ∀ᶠ T in atTop, ∃ v ∈ s,
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Inv : Set Q,
      Real.log (Nat.card Q) ≤ T ^ C₅ → (Nat.card Inv : ℝ) ≤ Real.exp (-T) * Nat.card Q →
      ¬ good v ⊆ pr ⁻¹' Inv

/-- The supply of good elements for every datum of one fixed size. -/
def Supply (Z : Setup) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ d : Datum Z, d.Qv.card = m → NoCover d.Qv d.Good

/-! ## The family of cubic fields -/

/-- `g(z) = z³ + N P z² + (P + N Q) z + Q`. -/
def gA (N : ℕ) (P _Q : ℤ) : ℤ := N * P
def gB (N : ℕ) (P Q : ℤ) : ℤ := P + N * Q

/-- `f(x) = N³ g((x-1)/N) = x³ + b x² + c x - 1`. -/
def fB (N : ℕ) (P : ℤ) : ℤ := -3 + (N : ℤ) ^ 2 * P
def fC (N : ℕ) (P Q : ℤ) : ℤ := 3 - (N : ℤ) ^ 2 * P + (N : ℤ) ^ 3 * Q

/-- The region of coefficients: `|b/X - 4| ≤ 1/40` and `|c/X² - 3| ≤ 1/40`. -/
def InRegion (X b c : ℝ) : Prop := |b - 4 * X| ≤ X / 40 ∧ |c - 3 * X ^ 2| ≤ X ^ 2 / 40

/-- What the count is asked for. -/
structure Req where
  /-- Primes at which `g` must be irreducible. -/
  inert : Finset ℕ
  Qv : Finset ℕ
  k0 : ℕ
  mfix : ℕ
  inert_prime : ∀ p ∈ inert, p.Prime
  adm : ∀ v ∈ Qv, v.Prime ∧ 7 ≤ v ∧ v ∉ inert
  k0_pos : 1 ≤ k0
  mfix_pos : mfix ≠ 0
  coprime : ∀ v ∈ Qv, ¬ v ∣ mfix

/-- `N` fits the request. -/
def Req.Fits (R : Req) (N : ℕ) : Prop :=
  N ≠ 0 ∧ R.mfix ∣ N ∧ (∀ p ∈ R.inert, p ∣ N) ∧ ∀ v ∈ R.Qv, N.factorization v = R.k0

/-- `(L, u)` is the cubic field cut out by `g`. -/
def IsField (N : ℕ) (P Q : ℤ) (L : Type) [Field L] [NumberField L] (u : 𝓞 L) : Prop :=
  Module.finrank ℚ L = 3 ∧ cub ((gA N P Q : ℤ) : 𝓞 L) (gB N P Q) Q u = 0

/-- `s` is a unit of norm one that is a nonsquare modulo some prime above some `v ∈ Qv`. -/
def Witness (Qv : Finset ℕ) {L : Type} [Field L] [NumberField L] (s : (𝓞 L)ˣ) : Prop :=
  Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 ∧
    ∃ v ∈ Qv, ∃ ρ : 𝓞 L →+* ZMod v, ¬ IsSquare (ρ (s : 𝓞 L))

/-- A member of the family `F_X`. -/
structure Member (R : Req) (N : ℕ) (X : ℝ) (P Q : ℤ) : Prop where
  region : InRegion X (fB N P) (fC N P Q)
  inert : ∀ p ∈ R.inert, InertMod p (gA N P Q) (gB N P Q) Q
  split : ∀ v ∈ R.Qv, SplitMod v (gA N P Q) (gB N P Q) Q
  field : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (u : 𝓞 L), IsField N P Q L u
  props : ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField N P Q L u →
    IsTotallyReal L ∧ ¬ IsGalois ℚ L ∧
      ∀ y : 𝓞 L, ∃ a b c : ℤ, y = a + b * u + c * u ^ 2

/-- Some unit of the field of `(P, Q)` is a witness. -/
def Detected (R : Req) (N : ℕ) (P Q : ℤ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField N P Q L u →
    ∃ s : (𝓞 L)ˣ, Witness R.Qv s

/-- For one fixed size `m` of `Qv`, every request has `≫ X³` members with a witness. -/
def Count : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ R : Req, R.Qv.card = m → ∃ (N : ℕ) (c : ℝ), R.Fits N ∧ 0 < c ∧
    ∀ᶠ X in atTop, ∃ F : Finset (ℤ × ℤ), c * X ^ 3 ≤ F.card ∧
      ∀ pq ∈ F, Member R N X pq.1 pq.2 ∧ Detected R N pq.1 pq.2

/-! ### A shared family, so that the sieve and the upper bound can be proved apart -/

/-- Fixed residue classes of `(P, Q)` modulo the primes dividing `N`. -/
structure Fam (R : Req) where
  N : ℕ
  fits : R.Fits N
  res : ℕ → ℤ × ℤ
  sep : ∀ p ∈ N.primeFactors, disc3 ((gA N (res p).1 (res p).2 : ℤ) : ZMod p)
    (gB N (res p).1 (res p).2) (res p).2 ≠ 0
  inert : ∀ p ∈ R.inert, InertMod p (gA N (res p).1 (res p).2) (gB N (res p).1 (res p).2)
    (res p).2
  split : ∀ v ∈ R.Qv, SplitMod v (gA N (res v).1 (res v).2) (gB N (res v).1 (res v).2)
    (res v).2
  /-- One inert prime and one prime with exactly one root. -/
  some_inert : ∃ p ∈ N.primeFactors, InertMod p (gA N (res p).1 (res p).2)
    (gB N (res p).1 (res p).2) (res p).2
  some_mixed : ∃ p ∈ N.primeFactors, ∃! z : ZMod p,
    cub ((gA N (res p).1 (res p).2 : ℤ) : ZMod p) (gB N (res p).1 (res p).2) (res p).2 z = 0

/-- `(P, Q)` lies in the residue classes of the family. -/
def Fam.Mem {R : Req} (F : Fam R) (P Q : ℤ) : Prop :=
  ∀ p ∈ F.N.primeFactors, (p : ℤ) ∣ P - (F.res p).1 ∧ (p : ℤ) ∣ Q - (F.res p).2

/-- `vol(Σ)`. -/
def Fam.vol {R : Req} (F : Fam R) : ℝ :=
  1 / ((F.N : ℝ) ^ 5 * ((∏ p ∈ F.N.primeFactors, p : ℕ) : ℝ) ^ 2)

/-- The sieve lower bound: every request has a family with `≫ X³ vol` members. -/
def Sieve : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R : Req, ∃ F : Fam R, ∀ᶠ X in atTop, ∃ S : Finset (ℤ × ℤ),
    c₁ * X ^ 3 * F.vol ≤ S.card ∧ ∀ pq ∈ S, F.Mem pq.1 pq.2 ∧ Member R F.N X pq.1 pq.2

/-- The upper bound for members without a witness, with a fixed factor `θ < 1` per prime. -/
def BadBound : Prop :=
  ∃ C₀ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ (R : Req) (F : Fam R), ∀ᶠ X in atTop, ∀ S : Finset (ℤ × ℤ),
    (∀ pq ∈ S, F.Mem pq.1 pq.2 ∧ Member R F.N X pq.1 pq.2 ∧ ¬ Detected R F.N pq.1 pq.2) →
      S.card ≤ C₀ * θ ^ R.Qv.card * X ^ 3 * F.vol

/-! ## Embeddings, class numbers and the measure -/

/-- A cubic field that stays a field at every ramified place embeds in `D`. -/
def Embed (Z : Setup) : Prop :=
  ∀ a b c : ℤ, (∀ z : ℚ, cub (a : ℚ) b c z ≠ 0) → (∀ v, Z.Ram v → InertMod v.prime a b c) →
    ∃ x : Z.D, cub (a : Z.D) b c x = 0

/-- Lower bound for class number times regulator of non-Galois totally real cubic fields. -/
def ClassBound : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L],
    Module.finrank ℚ L = 3 → IsTotallyReal L → ¬ IsGalois ℚ L →
      c * √(discr L : ℝ) / Real.log (discr L) ^ k ≤ classNumber L * Units.regulator L

/-- Lemma 10, up to a fixed loss. For each datum there are a multiplier `m₀`, an odd
exponent `e` and `κ > 0` such that, whenever `m₀ · level ∣ N` and every prime dividing `m₀`
is inert, every member and every
norm-one unit `s` of its field give at least `κ h_L` pairwise nonconjugate `t ∈ Γ` with
characteristic polynomial `f`, each congruent to `1` modulo `level` and commuting with some
`s' ∈ Γ` that has the characteristic polynomial of `s^e`. -/
def Orbits (Z : Setup) : Prop :=
  ∀ d : Datum Z, ∃ (m₀ e : ℕ) (κ : ℝ), m₀ ≠ 0 ∧ (∀ v ∈ d.Qv, ¬ v.prime ∣ m₀) ∧ Odd e ∧ 0 < κ ∧
    ∀ (R : Req) (N : ℕ) (X : ℝ) (P Q : ℤ), R.Qv = d.primes → R.k0 = d.k0 →
      (∀ v, Z.Ram v → v.prime ∈ R.inert) → (∀ p ∈ m₀.primeFactors, p ∈ R.inert) →
      R.Fits N → m₀ * d.level ∣ N →
      Member R N X P Q →
      ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField N P Q L u →
      ∀ s : (𝓞 L)ˣ, Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 →
      ∃ T : Finset Z.Gamma, κ * classNumber L ≤ T.card ∧
        (∀ t ∈ T, ∀ t' ∈ T, ∀ g : Z.Gamma, g * t * g⁻¹ = t' → t = t') ∧
        ∀ t ∈ T, Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1) ∧
          Z.InNO d.level (Z.elt t - 1) ∧
          ∃ (s' : Z.Gamma) (a b c : ℚ), Commute t s' ∧ Z.HasChar (Z.elt s') a b c ∧
            (Algebra.lmul ℚ L (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)).charpoly = cubPoly a b c

/-- An equidistributing measure giving each
conjugacy class in the region mass `≫ X⁻⁶ Reg(L)`. -/
def Shell (Z : Setup) : Prop :=
  ∃ (μ : ℝ → Z.Gamma →₀ ℝ) (c : ℝ), 0 < c ∧ (∀ X g, 0 ≤ μ X g) ∧ Equidistributes μ ∧
    ∀ᶠ X in atTop, ∀ (g : Z.Gamma) (b c' : ℤ), InRegion X b c' →
      Z.HasChar (Z.elt g) b c' (-1) →
      ∀ (L : Type) [Field L] [NumberField L] (t : L), Module.finrank ℚ L = 3 →
        cub (b : L) c' (-1) t = 0 →
        c * Units.regulator L / X ^ 6 ≤ mass (μ X) {h | ∃ k : Z.Gamma, k * g * k⁻¹ = h}

/-! ## Layers -/

/-- The congruence kernel is topologically perfect. -/
def AbelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.TopPerfect

/-- A topologically perfect congruence kernel is trivial. -/
def NonabelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.TopPerfect → X.C = ⊥

/-! ## Contracts -/

namespace Contract

/-- What every part working with the completion may use. -/
def Base (Z : Setup) : Prop := OrderApi Z ∧ StrongApprox Z ∧ CubicKernel.Core.GroupApi Z

def Exists : Prop := ExistsAlg
def Orders : Prop := ∀ Z : Setup, OrderApi Z
def Diag : Prop := ∀ Z : Setup, OrderApi Z → GoodDiag Z
def Approx : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z
def GroupApi : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → CubicKernel.Core.GroupApi Z
def Bridge : Prop := ∀ Z : Setup, Base Z → CubicKernel.Core.Bridge Z
def Embed : Prop := ∀ Z : Setup, OrderApi Z → CubicKernel.Core.Embed Z
def Classes : Prop := ClassBound
def Orbits : Prop :=
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → CubicKernel.Core.Embed Z → CubicKernel.Core.Orbits Z
def Sieve : Prop := CubicKernel.Core.Sieve
def BadBound : Prop := CubicKernel.Core.BadBound
def Count : Prop := CubicKernel.Core.Sieve → CubicKernel.Core.BadBound → CubicKernel.Core.Count
def Shell : Prop := ∀ Z : Setup, OrderApi Z → CubicKernel.Core.Shell Z
def Supply : Prop := CubicKernel.Core.Count → ClassBound →
  ∀ Z : Setup, OrderApi Z → CubicKernel.Core.Orbits Z → CubicKernel.Core.Shell Z → CubicKernel.Core.Supply Z
def AbelianMP : Prop :=
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → CubicKernel.Core.Embed Z → CubicKernel.Core.AbelianMP Z
def MP : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → CubicKernel.Core.Embed Z →
  CubicKernel.Core.AbelianMP Z → CubicKernel.Core.MP Z
def NoCentral : Prop :=
  ∀ Z : Setup, Base Z → CubicKernel.Core.Embed Z → CubicKernel.Core.MP Z → CubicKernel.Core.NoCentral Z
def Moving : Prop := ∀ Z : Setup, Base Z → CubicKernel.Core.Embed Z → CubicKernel.Core.MP Z →
  CubicKernel.Core.NoCentral Z → CubicKernel.Core.Moving Z
/-- What the layer exclusions may use. -/
def LayerBase (Z : Setup) : Prop :=
  Base Z ∧ GoodDiag Z ∧ CubicKernel.Core.NoCentral Z ∧ CubicKernel.Core.Moving Z ∧ CubicKernel.Core.Supply Z
def Abelian : Prop := ∀ Z : Setup, LayerBase Z → AbelianLayers Z
def Nonabelian : Prop := ∀ Z : Setup, LayerBase Z → NonabelianLayers Z

end Contract

end

end CubicKernel.Core
