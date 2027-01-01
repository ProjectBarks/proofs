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

public import OddDegreeKernel.Prelude

/-!
# Shared definitions and the statements proved by each part

The inner proof shows `Z.CSP`, the congruence subgroup property for `S = ∅`. `Bridge` derives
the statements of the main theorem for every admissible `S`.

Each statement in `Inputs.Contract` is an implication from the results one part of the proof
may use to the result it provides. `OddDegreeKernel.Main` joins them. Class field theory comes
from the `TauCeti` library (`TauCeti.NumberTheory.ClassFieldTheory`,
`TauCeti.NumberTheory.Chebotarev`).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

open NumberField IsDedekindDomain TensorProduct Polynomial Filter MeasureTheory
open scoped Topology Matrix

namespace Inputs

open OddDegreeKernel

noncomputable section

/-! ## Basic notions -/

/-- The degrees treated. -/
def Deg (n : ℕ) : Prop := Odd n ∧ 5 ≤ n

/-- `r = (n-1)/2`. -/
def rk (n : ℕ) : ℕ := (n - 1) / 2

/-- `P = n(n-1)/2`. -/
def pairs (n : ℕ) : ℕ := n * (n - 1) / 2

/-- `n × n` matrices. -/
abbrev Mat (n : ℕ) (R : Type) : Type := Matrix (Fin n) (Fin n) R

/-- `SLₙ(R)`. -/
abbrev SLn (n : ℕ) (R : Type) [CommRing R] : Type := Matrix.SpecialLinearGroup (Fin n) R

/-- An integral polynomial over `R`. -/
def castP (R : Type) [CommRing R] (f : ℤ[X]) : R[X] := f.map (Int.castRingHom R)

/-- A rational polynomial over `R`. -/
def castQ (R : Type) [CommRing R] [Algebra ℚ R] (f : ℚ[X]) : R[X] := f.map (algebraMap ℚ R)

/-- An integral matrix over `R`. -/
def castM (R : Type) [CommRing R] {n : ℕ} (M : Mat n ℤ) : Mat n R := M.map (Int.castRingHom R)

/-- `g` is a product of `n` distinct monic linear factors modulo `p`. -/
def SplitMod (n p : ℕ) (g : ℤ[X]) : Prop :=
  ∃ ρ : Fin n → ZMod p, Function.Injective ρ ∧ castP (ZMod p) g = ∏ i, (X - C (ρ i))

/-- `g` is irreducible modulo `p`. -/
def InertMod (p : ℕ) (g : ℤ[X]) : Prop := Irreducible (castP (ZMod p) g)

/-! ## The setup -/

/-- A central division algebra of odd degree `n ≥ 5` over `ℚ` with a splitting and a maximal
order. -/
structure Setup where
  n : ℕ
  odd : Odd n
  five_le : 5 ≤ n
  D : Type
  [ring : DivisionRing D]
  [alg : Algebra ℚ D]
  [central : Algebra.IsCentral ℚ D]
  [fin : FiniteDimensional ℚ D]
  rank : Module.finrank ℚ D = n ^ 2
  φ : Splitting D n
  O : Submodule ℤ D
  maxO : IsMaxOrder O

attribute [instance] Setup.ring Setup.alg Setup.central Setup.fin

/-- `x ∈ p^n ℤ_v`. -/
def VDeep (v : Place) (n : ℤ) (x : Kv v) : Prop := Valued.v x ≤ WithZero.exp (-n)

/-- `g ≡ 1 mod p^n`, entrywise. -/
def SLCong {d : ℕ} {v : Place} (n : ℕ) (g : SLn d (Kv v)) : Prop :=
  ∀ i j, VDeep v n ((g : Mat d (Kv v)) i j - (1 : Mat d (Kv v)) i j)

/-- `g = diag(d)`. -/
def IsDiag {d : ℕ} {R : Type} [CommRing R] (g : SLn d R) (a : Fin d → R) : Prop :=
  (g : Mat d R) = Matrix.diagonal a

namespace Setup

variable (Z : Setup)

/-- `G(ℚ) = SL₁(D)`. -/
abbrev G : Type := OddDegreeKernel.G Z.φ

/-- `Γ = O¹`. -/
abbrev Gamma : Type := arith Z.φ Z.maxO.1 ∅

/-- The underlying element of `Γ`. -/
abbrev elt (g : Z.Gamma) : Z.D := val (g : Z.G)

/-- `x ∈ n O`. -/
def InNO (n : ℕ) (x : Z.D) : Prop := ∃ y ∈ Z.O, x = (n : ℤ) • y

/-- The congruence subgroup property. -/
def CSP : Prop := CongruenceSubgroupProperty Z.φ Z.maxO.1

/-- The reduced characteristic polynomial of `x` is `f`. -/
def HasChar (x : Z.D) (f : ℚ[X]) : Prop := (Z.φ x).charpoly = castQ (AlgebraicClosure ℚ) f

/-- `D_v = ℚ_v ⊗ D`. -/
abbrev Dv (v : Place) : Type := Kv v ⊗[ℚ] Z.D

/-- `v ∈ Ram`: `D` does not split at `v`. -/
def Ram (v : Place) : Prop := IsEmpty (Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v))

/-- `G_v`. -/
abbrev Gv (v : Place) : Type := ((nrdBase Z.φ (Kv v)).comp (Units.coeHom (Z.Dv v))).ker

/-- The embedding `D → D_v`. -/
def loc (v : Place) : Z.D →ₐ[ℚ] Z.Dv v := Algebra.TensorProduct.includeRight

/-- The underlying element of `G_v`. -/
abbrev lval {v : Place} (g : Z.Gv v) : Z.Dv v := ((g : (Z.Dv v)ˣ) : Z.Dv v)

/-- The embedding `G(ℚ) → G_v`. -/
def toLoc (v : Place) : Z.G →* Z.Gv v :=
  ((Units.map (Z.loc v).toMonoidHom).comp (OddDegreeKernel.G Z.φ).subtype).codRestrict _ fun g ↦ by
    have h : (Z.φ (val g) : Mat Z.n (AlgebraicClosure ℚ)).det = 1 := g.2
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

/-- An identification `D_v ≅ Mₙ(ℚ_v)` carrying `O ⊗ ℤ_v` onto `Mₙ(ℤ_v)`. -/
structure MatModel (Z : Setup) (v : Place) where
  ψ : Z.Dv v ≃ₐ[Kv v] Mat Z.n (Kv v)
  charpoly : ∀ (x : Z.D) (f : ℚ[X]), Z.HasChar x f → (ψ (Z.loc v x)).charpoly = castQ (Kv v) f
  mem : ∀ (n : ℕ) x, Z.InOv v n x ↔ ∀ i j, VDeep v n (ψ x i j)
  e : Z.Gv v ≃* SLn Z.n (Kv v)
  e_eq : ∀ g, (e g : Mat Z.n (Kv v)) = ψ (Z.lval g)
  mem_K : ∀ n g, SLCong n (e g) ↔ Z.InK v n g

/-- Some division algebra of odd degree `≥ 5` over `ℚ` exists, and each has a splitting and a
maximal order. -/
def ExistsAlg : Prop :=
  (∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Odd n ∧ 5 ≤ n ∧ Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = n ^ 2) ∧
  ∀ n : ℕ, Odd n → 5 ≤ n →
  ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
    [FiniteDimensional ℚ D], Module.finrank ℚ D = n ^ 2 →
    Nonempty (Splitting D n) ∧ ∃ O : Submodule ℤ D, IsMaxOrder O

/-- Facts about the maximal order `O`. -/
structure OrderApi (Z : Setup) : Prop where
  finite_ram : {v | Z.Ram v}.Finite
  /-- The reduced characteristic polynomial is rational, and integral on `O`. -/
  char : ∀ x : Z.D, ∃ f : ℚ[X], Z.HasChar x f
  char_int : ∀ x ∈ Z.O, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = Z.n ∧ Z.HasChar x (castP ℚ f)
  /-- Cayley–Hamilton. -/
  cayley : ∀ x f, Z.HasChar x f → aeval x f = 0
  /-- On a maximal subfield the reduced characteristic polynomial is the characteristic
  polynomial of multiplication. -/
  char_emb : ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = Z.n →
    ∀ (ψ : L →ₐ[ℚ] Z.D) (y : L), Z.HasChar (ψ y) (Algebra.lmul ℚ L y).charpoly
  /-- `D` splits over `ℝ`. -/
  real : ∃ ψ : Z.D →ₐ[ℚ] Mat Z.n ℝ, ∀ x f, Z.HasChar x f → (ψ x).charpoly = castQ ℝ f
  model : ∀ v, ¬ Z.Ram v → Nonempty (MatModel Z v)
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

/-- Where `G` is isotropic, `G_v` has no proper subgroup of finite index. -/
def Isotropic (Z : Setup) : Prop :=
  ∀ v, ¬ Anisotropic Z.D v → ∀ H : Subgroup (Z.Gv v), H.FiniteIndex → H = ⊤

/-- The statements of the main theorem for every admissible `S`. -/
def Bridge (Z : Setup) : Prop :=
  Z.CSP → ∀ S : Finset Place, (∀ v ∈ S, ¬ Anisotropic Z.D v) →
    InducesArithmeticTopology Z.φ Z.maxO.1 S ∧
      Function.Surjective (theta Z.φ Z.maxO.1 S) ∧ kernel Z.φ Z.maxO.1 S = ⊥

/-! ## Finite quotients of `G(ℚ)` and quotients of the kernel -/

/-- Every finite abelian quotient of a `Ram`-adic congruence subgroup of `G(ℚ)` is
`Ram`-adically continuous. -/
def AbelianMP (Z : Setup) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ F : Subgroup Z.G, (∀ g, g ∈ F ↔ Z.NearRam n g) →
    ∀ (B : Type) [CommGroup B] [Finite B] (χ : F →* B),
      ∃ n' : ℕ, n' ≠ 0 ∧ ∀ g : F, Z.NearRam n' g → χ g = 1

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

/-- A datum: a finite set `Qv` of split places, a depth `k0` and a fixed modulus `mfix`. -/
structure Datum (Z : Setup) where
  Qv : Finset Place
  k0 : ℕ
  mfix : ℕ
  adm : ∀ v ∈ Qv, Z.n < v.prime ∧ ¬ Z.Ram v
  k0_pos : 1 ≤ k0
  mfix_pos : mfix ≠ 0
  coprime : ∀ v ∈ Qv, ¬ v.prime ∣ mfix

namespace Datum

variable {Z : Setup} (d : Datum Z)

/-- The modulus `M_fix ∏_{v ∈ Qv} v^{k0}`. -/
def level : ℕ := d.mfix * ∏ v ∈ d.Qv, v.prime ^ d.k0

/-- The primes of `Qv`. -/
def primes : Finset ℕ := d.Qv.image Place.prime

/-- `Good_v`: `t ≡ 1 mod level`, `(t - 1)/v^{k0}` has `n` distinct eigenvalues modulo `v`,
and some `s ∈ Γ` commuting with `t` is nonscalar modulo `v`. -/
def Good (v : Place) : Set Z.Gamma :=
  {t | Z.InNO d.level (Z.elt t - 1) ∧
    ∃ u ∈ Z.O, Z.elt t - 1 = ((v.prime ^ d.k0 : ℕ) : ℤ) • u ∧
      ∃ f : ℤ[X], f.Monic ∧ Z.HasChar u (castP ℚ f) ∧ SplitMod Z.n v.prime f ∧
        ∃ s : Z.Gamma, Commute t s ∧ ∀ r : ℤ, ¬ Z.InNO v.prime (Z.elt s - r)}

end Datum

/-- The matrix form of `Good_v`, in every model. -/
def GoodDiag (Z : Setup) : Prop :=
  ∀ (d : Datum Z), ∀ v ∈ d.Qv, ∀ M : MatModel Z v, ∀ t ∈ d.Good v,
    ∃ (s : Z.Gamma) (k : SLn Z.n (Kv v)) (τ σ : Fin Z.n → Kv v), Commute t s ∧ SLCong 0 k ∧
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

/-- The criterion: for large `T` some `good v` is not covered by an exponentially small
subset of a finite quotient of size at most `exp (T ^ C₅)`. -/
def NoCover {Γ ι : Type} [Group Γ] (s : Finset ι) (good : ι → Set Γ) : Prop :=
  ∀ C₅ : ℝ, 0 < C₅ → ∀ᶠ T in atTop, ∃ v ∈ s,
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Inv : Set Q,
      Real.log (Nat.card Q) ≤ T ^ C₅ → (Nat.card Inv : ℝ) ≤ Real.exp (-T) * Nat.card Q →
      ¬ good v ⊆ pr ⁻¹' Inv

/-- The supply of good elements for every datum of one fixed size. -/
def Supply (Z : Setup) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ d : Datum Z, d.Qv.card = m → NoCover d.Qv d.Good

/-! ## The family of fields -/

/-- `f(x) = N^n g((x-1)/N)`. -/
def fPoly (N : ℕ) (g : ℤ[X]) : ℤ[X] := (g.scaleRoots (N : ℤ)).comp (X - 1)

/-- The model roots `-2, -1, 0, 3, …, n-1`. -/
def yRoot (i : ℕ) : ℤ := if i < 3 then (i : ℤ) - 2 else i

/-- `h(y) = ∏ (y - y_i)`. -/
def hPoly (n : ℕ) : ℤ[X] := ∏ i ∈ Finset.range n, (X - C (yRoot i))

/-- `f = x^n + ∑_{i=1}^{n-1} b_i x^{n-i} - 1` with `|b_i/X^i - h_i| ≤ η`: the region `Rg_X(η)`. -/
def InRegion (n : ℕ) (η X : ℝ) (f : ℤ[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ f.coeff 0 = -1 ∧ ∀ i : ℕ, 1 ≤ i → i < n →
    |(f.coeff (n - i) : ℝ) - (hPoly n).coeff (n - i) * X ^ i| ≤ η * X ^ i

/-- What the count is asked for. -/
structure Req (n : ℕ) where
  /-- Primes at which `g` must be irreducible. -/
  inert : Finset ℕ
  Qv : Finset ℕ
  k0 : ℕ
  mfix : ℕ
  inert_prime : ∀ p ∈ inert, p.Prime
  adm : ∀ v ∈ Qv, v.Prime ∧ n < v ∧ v ∉ inert
  k0_pos : 1 ≤ k0
  mfix_pos : mfix ≠ 0
  coprime : ∀ v ∈ Qv, ¬ v ∣ mfix

/-- `N` fits the request. -/
def Req.Fits {n : ℕ} (R : Req n) (N : ℕ) : Prop :=
  N ≠ 0 ∧ R.mfix ∣ N ∧ (∀ p ∈ R.inert, p ∣ N) ∧ ∀ v ∈ R.Qv, N.factorization v = R.k0

section Field

variable {L : Type} [Field L] [NumberField L]

variable (L) in
/-- `(L, u)` is the field of degree `n` cut out by `g`. -/
def IsField (n : ℕ) (g : ℤ[X]) (u : 𝓞 L) : Prop := Module.finrank ℚ L = n ∧ aeval u g = 0

/-- `t = 1 + N u`. -/
def tOf (N : ℕ) (u : 𝓞 L) : L := 1 + N * (u : L)

/-- `y ∈ ℤ[u]`. -/
def InZu (u y : 𝓞 L) : Prop := y ∈ Algebra.adjoin ℤ ({u} : Set (𝓞 L))

/-- `[O_L : ℤ[u]]`. -/
def idx (u : 𝓞 L) : ℕ := (Algebra.adjoin ℤ ({u} : Set (𝓞 L))).toSubmodule.toAddSubgroup.index

/-- The unit `s` has norm one. -/
def NormOne (s : (𝓞 L)ˣ) : Prop := Algebra.norm ℚ ((s : 𝓞 L) : L) = 1

/-- `s` is a unit of norm one in `ℤ[u]` that is a nonsquare modulo some prime above some
`v ∈ Qv`. -/
def Witness (Qv : Finset ℕ) (u : 𝓞 L) (s : (𝓞 L)ˣ) : Prop :=
  NormOne s ∧ InZu u s ∧ ∃ v ∈ Qv, ∃ ρ : 𝓞 L →+* ZMod v, ¬ IsSquare (ρ (s : 𝓞 L))

end Field

/-- A member of the family `F_X`. -/
structure Member {n : ℕ} (R : Req n) (η : ℝ) (N : ℕ) (X : ℝ) (g : ℤ[X]) : Prop where
  monic : g.Monic
  deg : g.natDegree = n
  region : InRegion n η X (fPoly N g)
  inert : ∀ p ∈ N.primeFactors, p ∉ R.Qv → InertMod p g
  split : ∀ v ∈ R.Qv, SplitMod n v g
  field : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (u : 𝓞 L), IsField L n g u
  props : ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField L n g u →
    IsTotallyReal L ∧ (idx u).primeFactorsList.length ≤ rk n - 1 ∧
      ∀ p ∈ (idx u).primeFactors, n < p ∧ ¬ p ∣ N ∧ X ^ ((n : ℝ) - 11 / 10) < p

/-- Some unit of the field of `g` is a witness. -/
def Detected {n : ℕ} (R : Req n) (g : ℤ[X]) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField L n g u →
    ∃ s : (𝓞 L)ˣ, Witness R.Qv u s

/-- At least `c X^P` detected members, in a region no larger than the given one. -/
def Count (n : ℕ) : Prop :=
  ∀ η₁ : ℝ, 0 < η₁ → ∃ (η : ℝ) (m : ℕ), 0 < η ∧ η ≤ η₁ ∧ 1 ≤ m ∧
    ∀ R : Req n, R.Qv.card = m → ∃ (N : ℕ) (c : ℝ), R.Fits N ∧ 0 < c ∧
      ∀ᶠ X in atTop, ∃ S : Finset ℤ[X], c * X ^ pairs n ≤ S.card ∧
        ∀ g ∈ S, Member R η N X g ∧ Detected R g

/-! ### A shared family, so that the sieve and the upper bound can be proved apart -/

/-- Fixed residue classes of `g` modulo the primes dividing `N`. -/
structure Fam {n : ℕ} (R : Req n) where
  N : ℕ
  fits : R.Fits N
  small : ∀ p : ℕ, p.Prime → p ≤ n → p ∣ N
  res : ℕ → ℤ[X]
  inert : ∀ p ∈ N.primeFactors, p ∉ R.Qv → InertMod p (res p)
  split : ∀ v ∈ R.Qv, SplitMod n v (res v)

/-- `g` lies in the residue classes of the family. -/
def Fam.Mem {n : ℕ} {R : Req n} (F : Fam R) (g : ℤ[X]) : Prop :=
  g.Monic ∧ g.natDegree = n ∧ (fPoly F.N g).coeff 0 = -1 ∧
    ∀ p ∈ F.N.primeFactors, castP (ZMod p) g = castP (ZMod p) (F.res p)

/-- `vol(Σ)`. -/
def Fam.vol {n : ℕ} {R : Req n} (F : Fam R) : ℝ :=
  1 / ((F.N : ℝ) ^ (pairs n + n - 1) * ((∏ p ∈ F.N.primeFactors, p : ℕ) : ℝ) ^ (n - 1))

/-- An upper bound for the number of totally real fields of degree `n` and discriminant at
most `Y`, counted inside `ℂ`, strong enough for the tail in the sieve. -/
def FieldCount (n : ℕ) : Prop :=
  ∃ a K : ℝ, a * ((n : ℝ) - 1 + rk n / 5) < pairs n ∧
    ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset (IntermediateField ℚ ℂ),
      (∀ L ∈ S, Module.finrank ℚ L = n ∧
        ∃ _ : NumberField L, IsTotallyReal L ∧ (discr L : ℝ) ≤ Y) →
      S.card ≤ K * Y ^ a

/-- The sieve lower bound for the number of members of a family. -/
def Sieve (n : ℕ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ R : Req n, ∃ F : Fam R,
    ∀ᶠ X in atTop, ∃ S : Finset ℤ[X], c₁ * X ^ pairs n * F.vol ≤ S.card ∧
      ∀ g ∈ S, F.Mem g ∧ Member R η F.N X g

/-- The upper bound for the number of undetected members, with a fixed factor `θ < 1` per prime. -/
def BadBound (n : ℕ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ C₀ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ (R : Req n) (F : Fam R), ∀ᶠ X in atTop, ∀ S : Finset ℤ[X],
      (∀ g ∈ S, F.Mem g ∧ Member R η F.N X g ∧ ¬ Detected R g) →
        S.card ≤ C₀ * θ ^ R.Qv.card * X ^ pairs n * F.vol

/-! ### Parts of the upper bound -/

/-- `B ∈ V₁`: symmetric of determinant one. -/
def Unimod {n : ℕ} {R : Type} [CommRing R] (B : Mat n R) : Prop := B.IsSymm ∧ B.det = 1

/-- `h.B = h B hᵀ`. -/
def act {n : ℕ} {R : Type} [CommRing R] (h B : Mat n R) : Mat n R := h * B * hᵀ

/-- The standard form `A_ν`, with `ν` hyperbolic planes. -/
def Anu (n ν : ℕ) : Mat n ℤ := Matrix.of fun i j ↦
  if i.1 < ν ∨ n ≤ i.1 + ν then (if i.1 + j.1 + 1 = n then 1 else 0)
  else if i = j then (-1) ^ ν else 0

/-- `A` and `B` vanish on a common `r`-dimensional subspace. -/
def CommonIso {n : ℕ} (A B : Mat n ℚ) : Prop :=
  ∃ W : Submodule ℚ (Fin n → ℚ), Module.finrank ℚ W = rk n ∧
    ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ A *ᵥ y = 0 ∧ x ⬝ᵥ B *ᵥ y = 0

/-- Admissible pairs: `A⁻¹B` has irreducible characteristic polynomial and
neither `(A, B)` nor `(A, B*)` has a common isotropic `r`-space. -/
def Admissible {n : ℕ} (A B : Mat n ℚ) : Prop :=
  Irreducible (A⁻¹ * B).charpoly ∧ ¬ CommonIso A B ∧ ¬ CommonIso A (A * B⁻¹ * A)

/-- The diagonal of the scaling `τ(al)` in the cusp. -/
def cuspScale (n ν : ℕ) (al : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < ν then 1 / al i else if n ≤ i + ν then al (n - 1 - i) else 1

/-- The count of admissible matrices in the cusp, with some positive decay exponent `θ`. -/
def CuspCount (n : ℕ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ ν : ℕ, 1 ≤ ν → ν ≤ rk n → ∀ κ : ℤ, κ ≠ 0 → ∀ C ε : ℝ, 0 < ε →
    ∃ K : ℝ, ∀ᶠ X in atTop, ∀ al : ℕ → ℝ,
      (∀ i < ν, 1 ≤ al i) → (∀ i, i + 1 < ν → al (i + 1) ≤ al i) →
      ∀ S : Finset (Mat n ℤ),
        (∀ M ∈ S, M.IsSymm ∧ M.det = κ ∧
          (∀ i j : Fin n, |(M i j : ℝ)| ≤ C * (cuspScale n ν al i * cuspScale n ν al j * X)) ∧
          Admissible (castM ℚ (Anu n ν)) (castM ℚ M)) →
        S.card * ∏ i ∈ Finset.range ν, (al i ^ (n - 2 - 2 * i))⁻¹ ≤
          K * X ^ ((pairs n : ℝ) + ε) * al 0 ^ (-θ)

/-- Coordinates on symmetric matrices. -/
abbrev SymIdx (n : ℕ) : Type := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

/-- The symmetric matrix with coordinates `c`. -/
def symOf {n : ℕ} (c : SymIdx n → ℝ) : Mat n ℝ := Matrix.of fun i j ↦
  if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩

/-- The invariant measure of `E ⊆ V₁(ℝ)`, as the volume of the cone over `E` cut off at
determinant one. -/
def coneVol {n : ℕ} (E : Set (Mat n ℝ)) : ℝ :=
  (volume {c : SymIdx n → ℝ | 0 < (symOf c).det ∧ (symOf c).det ≤ 1 ∧
    ((symOf c).det ^ (-(1 / (n : ℝ)))) • symOf c ∈ E}).toReal

/-- The proportion of `Φ` among the symmetric matrices of determinant one modulo `q`. -/
def dens {n q : ℕ} (Φ : Finset (Mat n (ZMod q))) : ℝ :=
  Φ.card / Nat.card {B : Mat n (ZMod q) // Unimod B}

/-- `x ∈ SLₙ(ℝ)` is within `ε` of `1`. -/
def NearOne {n : ℕ} (ε : ℝ) (x : Mat n ℝ) : Prop :=
  x.det = 1 ∧ ∀ i j, |(x - 1) i j| ≤ ε ∧ |(x⁻¹ - 1) i j| ≤ ε

/-- The encoding of bad members of a family by pairs of forms. -/
structure Encoding {n : ℕ} {R : Req n} (F : Fam R) (Rep : Finset (Mat n ℤ)) (C θ : ℝ) where
  q : ℕ
  q_pos : q ≠ 0
  Φ : Mat n ℤ → Finset (Mat n (ZMod q))
  unimod : ∀ A ∈ Rep, ∀ B ∈ Φ A, Unimod B
  /-- The density of `Φ A` decays geometrically in the number of primes of `Qv`. -/
  density : ∀ A ∈ Rep, dens (Φ A) ≤ C * θ ^ R.Qv.card * F.vol
  /-- `Φ A` is stable under the integral isometries of `A`. -/
  stable : ∀ A ∈ Rep, ∀ g B : Mat n ℤ, g.det = 1 → act g A = A → Unimod B →
    castM (ZMod q) B ∈ Φ A → castM (ZMod q) (act g B) ∈ Φ A
  cover : ∀ (η X : ℝ) (g : ℤ[X]), F.Mem g → Member R η F.N X g → ¬ Detected R g →
    ∃ A ∈ Rep, ∃ B : Mat n ℤ, Unimod B ∧ castM (ZMod q) B ∈ Φ A ∧
      (A.adjugate * B).charpoly = fPoly F.N g ∧ Admissible (castM ℚ A) (castM ℚ B)

/-- Every family has an encoding by pairs of forms, over finitely many forms `A`. -/
def Encode (n : ℕ) : Prop :=
  ∃ (Rep : Finset (Mat n ℤ)) (C θ : ℝ), 0 < θ ∧ θ < 1 ∧
    (∀ A ∈ Rep, Unimod A ∧ ∃ ν ≤ rk n, ∃ h : Mat n ℚ,
      h.det = 1 ∧ act h (castM ℚ A) = castM ℚ (Anu n ν)) ∧
    ∀ (R : Req n) (F : Fam R), Nonempty (Encoding F Rep C θ)

/-! ## Embeddings, class numbers and the measure -/

/-- A field of degree `n` that stays a field at every ramified place embeds in `D`. -/
def Embed (Z : Setup) : Prop :=
  ∀ f : ℚ[X], f.Monic → f.natDegree = Z.n → Irreducible f →
    (∀ v, Z.Ram v → Irreducible (castQ (Kv v) f)) → ∃ x : Z.D, aeval x f = 0

/-- Lower bound for class number times regulator of totally real fields of degree `n`. -/
def ClassBound (n : ℕ) : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L],
    Module.finrank ℚ L = n → IsTotallyReal L →
      c * √(discr L : ℝ) / (1 + Real.log (discr L)) ^ k ≤ classNumber L * Units.regulator L

/-- The index, in the norm-one units of `L`, of those carried into `O` by `ψ`. -/
def centIdx (Z : Setup) {L : Type} [Field L] [NumberField L] (ψ : L →ₐ[ℚ] Z.D) : ℕ :=
  Nat.card {c : Set (𝓞 L)ˣ // ∃ s, NormOne s ∧
    c = {s' | NormOne s' ∧ ψ (((s⁻¹ * s' : (𝓞 L)ˣ) : 𝓞 L) : L) ∈ Z.O}}

/-- The weighted count of orbits of embeddings. For each datum there are a multiplier `m₀`, an odd
exponent `e` and `κ > 0` such that, whenever `m₀ · level ∣ N` and every prime dividing `m₀`
is inert, every member and every norm-one unit `s` of `ℤ[u]` give pairwise nonconjugate
embeddings `ψ` of total weight at least `κ h_L [O_L : ℤ[u]]`, each with `ψ(t) ∈ Γ` congruent
to `1` modulo `level` and `ψ(s^e) ∈ Γ`. -/
def Orbits (Z : Setup) : Prop :=
  ∀ d : Datum Z, ∃ (m₀ e : ℕ) (κ : ℝ), m₀ ≠ 0 ∧ (∀ v ∈ d.Qv, ¬ v.prime ∣ m₀) ∧ Odd e ∧ 0 < κ ∧
    ∀ (R : Req Z.n) (η : ℝ) (N : ℕ), R.Qv = d.primes → R.k0 = d.k0 →
      (∀ v, Z.Ram v → v.prime ∈ R.inert) → (∀ p ∈ m₀.primeFactors, p ∈ R.inert) →
      R.Fits N → m₀ * d.level ∣ N →
      ∀ᶠ X in atTop, ∀ g : ℤ[X], Member R η N X g →
      ∀ (L : Type) [Field L] [NumberField L] (u : 𝓞 L), IsField L Z.n g u →
      ∀ s : (𝓞 L)ˣ, NormOne s → InZu u s →
      ∃ T : Finset (L →ₐ[ℚ] Z.D),
        κ * classNumber L * idx u ≤ ∑ ψ ∈ T, (centIdx Z ψ : ℝ) ∧
        (∀ ψ ∈ T, ∀ ψ' ∈ T, ∀ k : Z.Gamma,
          Z.elt k * ψ (tOf N u) * Z.elt k⁻¹ = ψ' (tOf N u) → ψ = ψ') ∧
        ∀ ψ ∈ T, ∃ t s' : Z.Gamma, Z.elt t = ψ (tOf N u) ∧ Z.InNO d.level (Z.elt t - 1) ∧
          Z.elt s' = ψ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)

/-- An equidistributing measure giving each conjugacy class in the
region mass `≫ X^{-2P} [U_L : U] Reg(L)`. -/
def Shell (Z : Setup) : Prop :=
  ∃ (η₁ : ℝ) (μ : ℝ → Z.Gamma →₀ ℝ) (c : ℝ), 0 < η₁ ∧ 0 < c ∧ (∀ X g, 0 ≤ μ X g) ∧
    Equidistributes μ ∧
    ∀ᶠ X in atTop, ∀ f : ℤ[X], InRegion Z.n η₁ X f → Irreducible (castP ℚ f) →
      ∀ (L : Type) [Field L] [NumberField L] (t : L), Module.finrank ℚ L = Z.n → aeval t f = 0 →
      ∀ (ψ : L →ₐ[ℚ] Z.D) (g : Z.Gamma), Z.elt g = ψ t →
        c * centIdx Z ψ * Units.regulator L / X ^ (2 * pairs Z.n) ≤
          mass (μ X) {h | ∃ k : Z.Gamma, k * g * k⁻¹ = h}

/-! ## Layers -/

/-- The kernel is topologically perfect. -/
def AbelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.TopPerfect

/-- A topologically perfect kernel is trivial. -/
def NonabelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.TopPerfect → X.C = ⊥

/-! ## Contracts -/

namespace Contract

/-- What every part working with the completion may use. -/
def Base (Z : Setup) : Prop := OrderApi Z ∧ StrongApprox Z ∧ Inputs.GroupApi Z

def Exists : Prop := ExistsAlg
def Orders : Prop := ∀ Z : Setup, OrderApi Z
def Diag : Prop := ∀ Z : Setup, OrderApi Z → GoodDiag Z
def Approx : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z
def GroupApi : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → Inputs.GroupApi Z
def Isotropic : Prop := ∀ Z : Setup, OrderApi Z → Inputs.Isotropic Z
def Bridge : Prop := ∀ Z : Setup, Base Z → Inputs.Isotropic Z → Inputs.Bridge Z
def Embed : Prop := ∀ Z : Setup, OrderApi Z → Inputs.Embed Z
def Classes : Prop := ∀ n, Deg n → ClassBound n
def Orbits : Prop :=
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → Inputs.Embed Z → Inputs.Orbits Z
def FieldCount : Prop := ∀ n, Deg n → Inputs.FieldCount n
def Sieve : Prop := ∀ n, Deg n → Inputs.FieldCount n → Inputs.Sieve n
def CuspCount : Prop := ∀ n, Deg n → Inputs.CuspCount n
/-- The upper bound for undetected members, from the cusp count. -/
def BadDirect : Prop := ∀ n, Deg n → Inputs.CuspCount n → Inputs.BadBound n
def Encode : Prop := ∀ n, Deg n → Inputs.Encode n
def Count : Prop := ∀ n, Deg n → Inputs.Sieve n → Inputs.BadBound n → Inputs.Count n
def Shell : Prop := ∀ Z : Setup, OrderApi Z → Inputs.Shell Z
def Supply : Prop := ∀ Z : Setup, Inputs.Count Z.n → ClassBound Z.n →
  OrderApi Z → Inputs.Orbits Z → Inputs.Shell Z → Inputs.Supply Z
def AbelianMP : Prop :=
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → Inputs.Embed Z → Inputs.AbelianMP Z
def MP : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → Inputs.Embed Z →
  Inputs.Isotropic Z → Inputs.AbelianMP Z → Inputs.MP Z
def NoCentral : Prop := ∀ Z : Setup, Base Z → Inputs.Embed Z → Inputs.Isotropic Z →
  Inputs.MP Z → Inputs.AbelianMP Z → Inputs.NoCentral Z
def Moving : Prop := ∀ Z : Setup, Base Z → Inputs.Embed Z → Inputs.Isotropic Z →
  Inputs.MP Z → Inputs.AbelianMP Z → Inputs.NoCentral Z → Inputs.Moving Z
/-- What the layer exclusions may use. -/
def LayerBase (Z : Setup) : Prop :=
  Base Z ∧ GoodDiag Z ∧ Inputs.NoCentral Z ∧ Inputs.Moving Z ∧ Inputs.Supply Z
def Abelian : Prop := ∀ Z : Setup, LayerBase Z → AbelianLayers Z
def Nonabelian : Prop := ∀ Z : Setup, LayerBase Z → NonabelianLayers Z

end Contract

end

end Inputs
