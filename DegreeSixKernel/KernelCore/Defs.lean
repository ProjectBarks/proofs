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
public import DegreeSixKernel.KernelCore.Pre
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Shared definitions and contracts for the congruence kernel of `SL₁(D)`, `ℝ ⊗ D ≅ M₃(ℍ)`

The inner proof shows `CentralKernel Z`, centrality of the congruence kernel for `S = ∅`.
`Bridge` derives the statements of the challenge for every admissible `S`.

Each contract in `KernelCore.Contract` is an implication from the contracts it may use to the
statement it provides. Class field theory is available in the pinned `TauCeti` library
(`TauCeti.NumberTheory.ClassFieldTheory`, `TauCeti.NumberTheory.Chebotarev`).
-/

open NumberField IsDedekindDomain TensorProduct Polynomial Filter
open scoped Topology Matrix

namespace KernelCore

open DegreeSixKernel

noncomputable section
/-! ## Basic notions -/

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

/-! ## The setup -/

/-- A central division algebra of degree `n = 6` over `ℚ` with `ℝ ⊗ D ≅ M₃(ℍ)`, a splitting
and a maximal order. -/
structure Setup where
  n : ℕ
  six : n = 6
  five_le : 5 ≤ n
  D : Type
  [ring : DivisionRing D]
  [alg : Algebra ℚ D]
  [central : Algebra.IsCentral ℚ D]
  [fin : FiniteDimensional ℚ D]
  rank : Module.finrank ℚ D = n ^ 2
  quat : Quaternionic D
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
abbrev G : Type := DegreeSixKernel.G Z.φ

/-- `Γ = O¹`. -/
abbrev Gamma : Type := arith Z.φ Z.maxO.1 ∅

/-- The underlying element of `Γ`. -/
abbrev elt (g : Z.Gamma) : Z.D := val (g : Z.G)

/-- `x ∈ n O`. -/
def InNO (n : ℕ) (x : Z.D) : Prop := ∃ y ∈ Z.O, x = (n : ℤ) • y

/-- The congruence subgroup property. -/
def CSP : Prop := ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ g : Z.Gamma, Z.InNO N (Z.elt g - 1) → g ∈ H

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
  ((Units.map (Z.loc v).toMonoidHom).comp (DegreeSixKernel.G Z.φ).subtype).codRestrict _ fun g ↦ by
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

/-- `v ∈ An`: `D_v` is a division algebra. -/
def An (v : Place) : Prop := Anisotropic Z.D v

/-- `g ∈ K_v(m)` at every anisotropic place. -/
def NearAn (m : ℕ) (g : Z.G) : Prop := ∀ v, Z.An v → Z.InK v m (Z.toLoc v g)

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

/-- Some division algebra of degree 6 over `ℚ` with `ℝ ⊗ D ≅ M₃(ℍ)` exists, and each has a
splitting and a maximal order. -/
def ExistsAlg : Prop :=
  (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 6 ^ 2 ∧ Quaternionic D) ∧
  ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
    [FiniteDimensional ℚ D], Module.finrank ℚ D = 6 ^ 2 → Quaternionic D →
    Nonempty (Splitting D 6) ∧ ∃ O : Submodule ℤ D, IsMaxOrder O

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

/-- `C₀ = cl([C, Ghat])`. -/
abbrev C0 : Subgroup X.E := ⁅X.C, (⊤ : Subgroup X.E)⁆.topologicalClosure

/-- `C₀ = cl([C₀, C₀])`. -/
def C0Perfect : Prop := ⁅X.C0, X.C0⁆.topologicalClosure = X.C0

/-- The preimage of `G_v`. -/
def pre (v : Place) : Subgroup X.E := (X.incl v).range.comap X.θ

/-- Every element of `G_v` has a lift centralizing `C/N`. -/
def Fixes (N : Subgroup X.E) (v : Place) : Prop :=
  ∀ g : Z.Gv v, ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, commElt e c ∈ N

/-- The central extension `Ghat/N` splits over `G_v`. -/
def SplitsAt (N : Subgroup X.E) (v : Place) : Prop := ⁅X.pre v, X.pre v⁆ ⊓ X.C ≤ N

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

/-- Structure of `G_v` where `G` is isotropic. -/
structure LocalApi (Z : Setup) : Prop where
  perfect : ∀ v, ¬ Z.An v → commutator (Z.Gv v) = ⊤
  simple : ∀ v, ¬ Z.An v → ∀ H : Subgroup (Z.Gv v), H.Normal →
    H ≤ Subgroup.center (Z.Gv v) ∨ H = ⊤
  no_finite_index : Isotropic Z
  pow : ∀ v, ¬ Z.An v → ∀ e : ℕ, e ≠ 0 →
    ∃ g : Z.Gv v, Z.InK v 0 g ∧ g ^ e ∉ Subgroup.center (Z.Gv v)

/-- A totally complex field of degree `n` that stays a field at every ramified place embeds
in `D`. -/
def Embed (Z : Setup) : Prop :=
  ∀ f : ℚ[X], f.Monic → f.natDegree = Z.n → Irreducible f →
    (∀ v, Z.Ram v → Irreducible (castQ (Kv v) f)) → (∀ x : ℝ, aeval x f ≠ 0) →
    ∃ x : Z.D, aeval x f = 0

/-- At an isotropic place `v₀` there is a proper divisor `d` of `n` such that a totally complex
field of degree `n`, whose local degrees at `v₀` are multiples of `d` and which stays a field
at the other ramified places, embeds in `D`. -/
def EmbedAt (Z : Setup) : Prop :=
  ∀ v₀ : Place, ¬ Z.An v₀ → ∃ d : ℕ, d ∣ Z.n ∧ d < Z.n ∧
    ∀ f : ℚ[X], f.Monic → f.natDegree = Z.n → Irreducible f →
      (∀ g : (Kv v₀)[X], g.Monic → Irreducible g → g ∣ castQ (Kv v₀) f → d ∣ g.natDegree) →
      (∀ v, Z.Ram v → v ≠ v₀ → Irreducible (castQ (Kv v) f)) → (∀ x : ℝ, aeval x f ≠ 0) →
      ∃ x : Z.D, aeval x f = 0

/-! ## Finite quotients of `G(ℚ)`, central quotients and moving places -/

/-- Every finite abelian quotient of a `Ram`-adic congruence subgroup of `G(ℚ)` is
`Ram`-adically continuous. -/
def AbelianMP (Z : Setup) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ F : Subgroup Z.G, (∀ g, g ∈ F ↔ Z.NearRam n g) →
    ∀ (B : Type) [CommGroup B] [Finite B] (χ : F →* B),
      ∃ n' : ℕ, n' ≠ 0 ∧ ∀ g : F, Z.NearRam n' g → χ g = 1

/-- Every character to `𝔽_q` of an `An`-adic congruence subgroup of `G(ℚ)` vanishes on a
deeper one. -/
def SemiAb (Z : Setup) : Prop :=
  ∀ (m q : ℕ), q.Prime → ∀ χ : Z.G → ZMod q,
    (∀ g h, Z.NearAn m g → Z.NearAn m h → χ (g * h) = χ g + χ h) →
    ∃ m' : ℕ, ∀ g, Z.NearAn m' g → χ g = 0

/-- `g ∈ K_v(m)` at every place of `V`. -/
def Setup.NearOn (Z : Setup) (V : Finset Place) (m : ℕ) (g : Z.G) : Prop :=
  ∀ v ∈ V, Z.InK v m (Z.toLoc v g)

/-- `SemiAb` for congruence subgroups at any finite set `V` of places containing `An`. -/
def SemiAbOn (Z : Setup) : Prop :=
  ∀ V : Finset Place, (∀ v, Z.An v → v ∈ V) → ∀ (m q : ℕ), q.Prime → ∀ χ : Z.G → ZMod q,
    (∀ g h, Z.NearOn V m g → Z.NearOn V m h → χ (g * h) = χ g + χ h) →
    ∃ m' : ℕ, ∀ g, Z.NearOn V m' g → χ g = 0

/-- Margulis–Platonov for finite quotients: every finite-index normal subgroup of `G(ℚ)`
contains a `Ram`-adic congruence subgroup. -/
def MP (Z : Setup) : Prop :=
  ∀ N : Subgroup Z.G, N.Normal → N.FiniteIndex → ∃ n : ℕ, n ≠ 0 ∧ ∀ g, Z.NearRam n g → g ∈ N

/-- Every character of a finite-index subgroup of `Γ` has finite image. -/
def FinAb (Z : Setup) : Prop :=
  ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
    ∀ χ : H →* Multiplicative UnitAddCircle, (Set.range χ).Finite

/-- Every central quotient of the kernel has order at most 2, and is trivial if the extension
splits over `G_v` for some isotropic `v`. -/
def MetaBound (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → X.Central N →
    (∃ c ∈ X.C, c ^ 2 ∈ N ∧ ∀ d ∈ X.C, d ∈ N ∨ c⁻¹ * d ∈ N) ∧
    ∀ v, ¬ Z.An v → X.SplitsAt N v → N = X.C

/-- Lemma 6 of the written proof: in every fixed coprime progression and for every `A`, the set `Mov`
contains at least `A log Y` primes up to `Y`, for all large `Y`. -/
def Abundant (Mov : Set ℕ) : Prop :=
  ∀ m a : ℕ, m ≠ 0 → Nat.Coprime a m → ∀ A : ℝ, ∀ᶠ Y : ℝ in atTop,
    ∃ S : Finset ℕ, A * Real.log Y ≤ S.card ∧
      ∀ p ∈ S, p ∈ Mov ∧ p.Prime ∧ p ≡ a [MOD m] ∧ (p : ℝ) ≤ Y

/-- The primes at which `D` splits and `G_v` moves `C/N`. -/
def Completion.moving {Z : Setup} (X : Completion Z) (N : Subgroup X.E) : Set ℕ :=
  {p | ∃ v : Place, v.prime = p ∧ ¬ Z.Ram v ∧ ¬ X.InZ N v}

/-- Lemmas 4(c) and 6 of the written proof: the places moving a noncentral quotient of `C` are abundant. -/
def Density (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → ¬ X.Central N → Abundant (X.moving N)

/-! ## The involution, data and good elements -/

/-- An element `s ∈ O` with `s² = r < 0`; `c = Int(s)`. -/
structure Invol (Z : Setup) where
  r : ℤ
  neg : r < 0
  s : Z.D
  sq : s * s = (r : Z.D)
  mem : s ∈ Z.O

/-- A prime usable as a test prime: `v > 1000` and `v ≡ 1 mod 4`. -/
def TestPrime (v : ℕ) : Prop := v.Prime ∧ 1000 < v ∧ v % 4 = 1

/-- A datum of §4 of the written proof: good elements are `≡ 1 mod level`, the primes in `excl` are not
used, and `mov` is an abundant set of primes. -/
structure Datum where
  level : ℕ
  level_pos : level ≠ 0
  excl : Finset ℕ
  mov : Set ℕ
  abundant : Abundant mov

/-- `x` is a nonsquare unit modulo `v`. -/
def NonSqMod (v : Place) (x : Kv v) : Prop :=
  VDeep v 0 x ∧ ¬ VDeep v 1 x ∧ ¬ ∃ y : Kv v, VDeep v 0 y ∧ VDeep v 1 (y ^ 2 - x)

/-- The six eigenvalues `l_i^{±1}`. -/
def eig6 {v : Place} (l : Fin 3 → Kv v) (p : Fin 3 × Fin 2) : Kv v :=
  if p.2 = 0 then l p.1 else (l p.1)⁻¹

/-- The local conditions of `Good_v` in §9 of the written proof, in the model `M`: after conjugation by
`k ∈ SL₆(ℤ_v)` and indexing by three planes, `t` is `diag(l_i, 1/l_i)`, `ε` is `diag(e_i, e_i)`
and `s` swaps the two lines of each plane. -/
structure GoodAt {Z : Setup} (I : Invol Z) {v : Place} (M : MatModel Z v) (t ε : Z.Gamma)
    (σ : Fin 3 × Fin 2 ≃ Fin Z.n) (k : SLn Z.n (Kv v)) (l e : Fin 3 → Kv v) : Prop where
  int : SLCong 0 k
  diag_t : IsDiag (k⁻¹ * M.e (Z.toLoc v t) * k) fun j ↦ eig6 l (σ.symm j)
  diag_e : IsDiag (k⁻¹ * M.e (Z.toLoc v ε) * k) fun j ↦ e (σ.symm j).1
  swap : ∀ p q : Fin 3 × Fin 2,
    (((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) * M.ψ (Z.loc v I.s) * (k : Mat Z.n (Kv v)))
      (σ p) (σ q) ≠ 0 → p.1 = q.1 ∧ p.2 ≠ q.2
  distinct : ∀ p q, p ≠ q → ¬ VDeep v 1 (eig6 l p - eig6 l q)
  no_neg : ∀ m : ℕ, ∃ i, ¬ VDeep v 1 (l i ^ m + 1)
  prod : e 0 * e 1 * e 2 = 1
  nonsq : ∃ i, NonSqMod v (e i)

namespace Invol

variable {Z : Setup} (I : Invol Z)

/-- `t(g) = [g, c] = g s g⁻¹ s⁻¹`. -/
def tOf (g : Z.G) : Z.D := val g * I.s * val g⁻¹ * I.s⁻¹

/-- `h(g) = (2 + t + t⁻¹)/4`. -/
def hOf (g : Z.G) : Z.D := (1 / 4 : ℚ) • (2 + I.tOf g + (I.tOf g)⁻¹)

/-- `g` and `t = t(g)` lie in `Γ` and are `≡ 1 mod level`. -/
def Deep (level : ℕ) (g t : Z.Gamma) : Prop :=
  Z.elt t = I.tOf g ∧ Z.InNO level (Z.elt g - 1) ∧ Z.InNO level (Z.elt t - 1)

/-- The double coset `Γ_Z g Γ_Z`. -/
def dcoset (g : Z.Gamma) : Set Z.Gamma :=
  {h | ∃ x y : Z.Gamma, Commute (Z.elt x) I.s ∧ Commute (Z.elt y) I.s ∧ x * g * y = h}

/-- `Good_v` of §9 of the written proof: some element of the double coset of `g` is `≡ 1 mod level`, and
`t(g)` is `≡ 1 mod level`. -/
def Good (level : ℕ) (v : Place) : Set Z.Gamma :=
  {g | ∃ t ε : Z.Gamma, Z.elt t = I.tOf g ∧
    (∃ g₀, g ∈ I.dcoset g₀ ∧ Z.InNO level (Z.elt g₀ - 1)) ∧ Z.InNO level (Z.elt t - 1) ∧
    Commute ε t ∧ Commute (Z.elt ε) I.s ∧
    ∀ M : MatModel Z v, ∃ σ k l e, GoodAt I M t ε σ k l e}

/-- `g` lies over `h = 1 + w` through the embedding `ψ`: the image of `ψ` commutes with `s`
and with `g y` for some `y` commuting with `s`, and `h(g) = ψ(1 + w)`. -/
def Over {L : Type} [Field L] [NumberField L] (ψ : L →ₐ[ℚ] Z.D) (w : 𝓞 L) (g : Z.Gamma) :
    Prop :=
  I.hOf g = ψ (1 + (w : L)) ∧ Commute (ψ w) I.s ∧
    ∃ y : Z.G, Commute (val y) I.s ∧ Commute (Z.elt g * val y) (ψ w)

end Invol

/-- The places that may be chosen for a datum. -/
def Datum.Allowed {Z : Setup} (I : Invol Z) (d : Datum) (v : Place) : Prop :=
  v.prime ∈ d.mov ∧ TestPrime v.prime ∧ ¬ v.prime ∣ d.level ∧ v.prime ∉ d.excl ∧
    ¬ (v.prime : ℤ) ∣ I.r ∧ ¬ Z.Ram v

/-! ## The criterion -/

/-- The mass of a set under a finitely supported measure. -/
def mass {Γ : Type*} (μ : Γ →₀ ℝ) (A : Set Γ) : ℝ :=
  open Classical in ∑ g ∈ μ.support, if g ∈ A then μ g else 0

/-- Upper equidistribution in finite quotients, with an error polynomial in `|Q|`. -/
def Equidistributes {Γ : Type} [Group Γ] (μ : ℝ → Γ →₀ ℝ) : Prop :=
  ∃ (C₃ c₃ : ℝ) (a : ℕ), 0 < C₃ ∧ 0 < c₃ ∧ ∀ᶠ X in atTop,
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Ev : Set Q,
      mass (μ X) (pr ⁻¹' Ev) ≤ Nat.card Ev / Nat.card Q + C₃ * (Nat.card Q : ℝ) ^ a * X ^ (-c₃)

/-- Proposition 19 of the written proof: for large `T` some allowed `v ≤ T²` has `good v` not covered by an
exponentially small subset of a finite quotient of size at most `exp (T ^ C₅)`. -/
def NoCover {Γ : Type} [Group Γ] (ok : Place → Prop) (good : Place → Set Γ) : Prop :=
  ∀ C₅ : ℝ, 0 < C₅ → ∀ᶠ T in atTop, ∃ v : Place, ok v ∧ (v.prime : ℝ) ≤ T ^ 2 ∧
    ∀ (Q : Type) [Group Q] [Finite Q] (pr : Γ →* Q), Function.Surjective pr → ∀ Inv : Set Q,
      Real.log (Nat.card Q) ≤ T ^ C₅ → (Nat.card Inv : ℝ) ≤ Real.exp (-T) * Nat.card Q →
      ¬ good v ⊆ pr ⁻¹' Inv

/-- The supply of good elements for one fixed involution and every datum. -/
def Supply (Z : Setup) : Prop :=
  ∃ I : Invol Z, ∀ d : Datum, NoCover (d.Allowed I) (I.Good d.level)

/-! ## The family of cubics -/

/-- The cubic `f = z³ - a z² + b z - c`. -/
@[ext] structure Cub where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Cub

/-- `f` as a polynomial over `R`. -/
def poly (R : Type) [CommRing R] (f : Cub) : R[X] :=
  X ^ 3 - C (f.a : R) * X ^ 2 + C (f.b : R) * X - C (f.c : R)

/-- `Nh(f) = 1 + a + b + c`. -/
def nh (f : Cub) : ℤ := 1 + f.a + f.b + f.c

/-- `f ≡ g mod m`. -/
def Cong (m : ℕ) (f g : Cub) : Prop :=
  (m : ℤ) ∣ f.a - g.a ∧ (m : ℤ) ∣ f.b - g.b ∧ (m : ℤ) ∣ f.c - g.c

/-- The box `Bx_X` of §5 of the written proof, with `H = X²`. -/
def InBox (X : ℝ) (f : Cub) : Prop :=
  |(f.a : ℝ) / (2 * X ^ 2) - 1| ≤ 1 / 50 ∧ |(f.b : ℝ) / (2 * (X ^ 2) ^ 2) - 1| ≤ 1 / 50 ∧
    |(f.c : ℝ) / (X ^ 2) ^ 2 + 1| ≤ 1 / 50

end Cub

section Field

variable {L : Type} [Field L] [NumberField L]

variable (L) in
/-- `L` is a complex cubic field. -/
def IsCC : Prop := Module.finrank ℚ L = 3 ∧ 0 < InfinitePlace.nrComplexPlaces L

variable (L) in
/-- `(L, w)` is the cubic field cut out by `f`. -/
def IsField (f : Cub) (w : 𝓞 L) : Prop := Module.finrank ℚ L = 3 ∧ aeval w (f.poly ℤ) = 0

/-- `[O_L : ℤ[w]]`. -/
def idx (w : 𝓞 L) : ℕ := (Algebra.adjoin ℤ ({w} : Set (𝓞 L))).toSubmodule.toAddSubgroup.index

/-- The unit `s` has norm one. -/
def NormOne (s : (𝓞 L)ˣ) : Prop := Algebra.norm ℚ ((s : 𝓞 L) : L) = 1

/-- `f'(w) O_L = d² Diff_{L/ℚ}`: the lattice `d O_L` is self-dual for `Tr(z z'/f'(w))`. -/
def SelfDual (d : ℕ) (w : 𝓞 L) : Prop :=
  ∀ z : L, (∀ z' : 𝓞 L, ∃ m : ℤ,
    Algebra.trace ℚ L ((d : L) ^ 2 * z * z' / aeval (w : L) (derivative (minpoly ℚ (w : L)))) = m)
    ↔ IsIntegral ℤ z

/-- `ε` is a nonsquare modulo some prime above `v`. -/
def NonSqAt (v : ℕ) (ε : (𝓞 L)ˣ) : Prop := ∃ ρ : 𝓞 L →+* ZMod v, ¬ IsSquare (ρ (ε : 𝓞 L))

end Field

/-- A fixed residue class of cubics modulo `Mf`, chosen by `Orbits`. -/
structure Req where
  Mf : ℕ
  res : Cub
  /-- The part of `-c` supported on the primes dividing `Mf`. -/
  Dw : ℕ
  /-- The part of `Nh(f)` supported on the primes dividing `Mf`. -/
  Dh : ℕ
  /-- The generator of the ideal `Id = d O_F` of §8 of the written proof. -/
  d : ℕ
  pos : Mf ≠ 0 ∧ Dw ≠ 0 ∧ Dh ≠ 0 ∧ d ≠ 0
  supp : ∀ p : ℕ, p.Prime → p ∣ Dw * Dh * d → p ∣ Mf
  cofac : ∀ f : Cub, f.Cong Mf res → ∃ m₁ m₂ : ℤ, f.nh = Dh * m₁ ∧ -f.c = Dw * m₂ ∧
    IsCoprime m₁ (Mf : ℤ) ∧ IsCoprime m₂ (Mf : ℤ)
  irr : ∀ f : Cub, f.Cong Mf res → Irreducible (f.poly ℚ)
  dual : ∀ f : Cub, f.Cong Mf res → ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L),
    IsField L f w → (∀ p ∈ (idx w).primeFactors, p ∣ Mf) → SelfDual d w

/-- The cofactors `Nh(f)/Dh` and `-c/Dw` are primes not dividing `Mf N`. -/
def Req.PrimeCof (R : Req) (N : ℕ) (f : Cub) : Prop :=
  ∃ n₁ n₂ : ℕ, n₁.Prime ∧ n₂.Prime ∧ ¬ n₁ ∣ R.Mf * N ∧ ¬ n₂ ∣ R.Mf * N ∧
    f.nh = R.Dh * n₁ ∧ -f.c = R.Dw * n₂

/-- A member of `Fam_X` of §5 of the written proof; `N` is divisible by the further primes at which the
sieve imposes conditions. -/
structure Member (R : Req) (N : ℕ) (X : ℝ) (f : Cub) : Prop where
  box : f.InBox X
  cong : f.Cong R.Mf R.res
  cof : R.PrimeCof N f
  field : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (w : 𝓞 L), IsField L f w
  props : ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w →
    IsCC L ∧ (∀ p ∈ (idx w).primeFactors, p ∣ R.Mf) ∧ idx w ≤ R.d ^ 3 ∧ SelfDual R.d w

/-- Proposition 10 of the written proof, up to a fixed power of `log X`. -/
def Sieve : Prop :=
  ∃ k : ℕ, ∀ R : Req, ∃ (N : ℕ) (c : ℝ), N ≠ 0 ∧ 0 < c ∧ ∀ᶠ X in atTop,
    ∃ S : Finset Cub, c * X ^ 10 / Real.log X ^ k ≤ S.card ∧ ∀ f ∈ S, Member R N X f

/-- `hl(l) = (l + 2 + 1/l)/4`. -/
def hl {v : ℕ} (l : ZMod v) : ZMod v := (l + 2 + l⁻¹) * (4 : ZMod v)⁻¹

/-- `f` is generic at `v` in the sense of §8 of the written proof. -/
def Generic (v : ℕ) (f : Cub) : Prop :=
  ∃ l : Fin 3 → ZMod v, (∀ i, l i ≠ 0 ∧ l i ^ 2 ≠ 1) ∧ Function.Injective (fun i ↦ hl (l i)) ∧
    f.poly (ZMod v) = ∏ i, (X - C (hl (l i) - 1)) ∧
    (∃ i, IsSquare (l i)) ∧ ∃ i, ¬ IsSquare (l i)

/-- `v` detects `f`. -/
def Detects (v : ℕ) (f : Cub) : Prop :=
  Generic v f ∧ ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w →
    ∃ ε : (𝓞 L)ˣ, NormOne ε ∧ NonSqAt v ε

/-- Proposition 18 of the written proof, with any fixed factor `θ < 1` per test prime and an error
`O(X¹⁰ / (log X)^j)`. Test primes must exceed `v₀` and not divide `c₀`. -/
def BadBound : Prop :=
  ∃ (c₀ v₀ : ℕ) (θ : ℝ), c₀ ≠ 0 ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (j : ℕ) (R : Req) (N : ℕ), N ≠ 0 → ∃ K : ℝ, ∀ᶠ X in atTop, ∀ Q : Finset ℕ,
      (∀ v ∈ Q, TestPrime v ∧ v₀ < v ∧ ¬ v ∣ R.Mf * N * c₀ ∧ (v : ℝ) ≤ Real.log X) →
      ((∏ v ∈ Q, v : ℕ) : ℝ) ≤ X ^ (1 / 1000 : ℝ) →
      ∀ S : Finset Cub, (∀ f ∈ S, Member R N X f ∧ ∀ v ∈ Q, ¬ Detects v f) →
        S.card ≤ K * X ^ 10 * (θ ^ Q.card + 1 / Real.log X ^ j)

/-! ## Double cosets, class numbers and the measure -/

/-- Lower bound for class number times regulator of complex cubic fields. -/
def ClassBound : Prop :=
  ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L], IsCC L →
    c * √|(discr L : ℝ)| / (1 + Real.log |(discr L : ℝ)|) ^ k ≤ classNumber L * Units.regulator L

/-- Lemma 8 and Proposition 12 of the written proof: for one involution and every level there is a request
such that over every member, and for every norm-one unit `ε`, at least `κ h_L` distinct
double cosets `Γ_Z g Γ_Z` have `g` and `t(g)` deep and carry `ε` into `Γ`. -/
def Orbits (Z : Setup) : Prop :=
  ∃ I : Invol Z, ∀ level : ℕ, level ≠ 0 → ∃ (R : Req) (κ : ℝ), 0 < κ ∧
    ∀ N : ℕ, N ≠ 0 → ∀ᶠ X in atTop, ∀ f : Cub, Member R N X f →
    ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w →
    ∀ ε : (𝓞 L)ˣ, NormOne ε →
    ∃ T : Finset Z.Gamma, κ * classNumber L ≤ T.card ∧
      (∀ g ∈ T, ∀ g' ∈ T, g' ∈ I.dcoset g → g = g') ∧
      ∀ g ∈ T, ∃ (ψ : L →ₐ[ℚ] Z.D) (t e : Z.Gamma), I.Over ψ w g ∧ I.Deep level g t ∧
        Z.elt e = ψ ((ε : 𝓞 L) : L)

/-- Lemmas 13, 14 and Proposition 15 of the written proof: an equidistributing measure giving each double
coset over a cubic in the box mass `≫ Reg(L) X^{-16}`, up to a fixed power of `log X`. -/
def Shell (Z : Setup) : Prop :=
  ∀ I : Invol Z, ∃ (μ : ℝ → Z.Gamma →₀ ℝ) (c : ℝ) (k : ℕ), 0 < c ∧ (∀ X g, 0 ≤ μ X g) ∧
    Equidistributes μ ∧
    ∀ᶠ X in atTop, ∀ f : Cub, f.InBox X →
      ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w → IsCC L →
      ∀ (ψ : L →ₐ[ℚ] Z.D) (g : Z.Gamma), I.Over ψ w g →
        c * Units.regulator L / (X ^ 16 * Real.log X ^ k) ≤ mass (μ X) (I.dcoset g)

/-! ## Layers and conclusion -/

/-- Proposition 21 of the written proof. -/
def AbelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.C0Perfect

/-- §12 of the written proof. -/
def NonabelianLayers (Z : Setup) : Prop := ∀ X : Completion Z, X.C0Perfect → X.Central ⊥

/-- The congruence kernel for `S = ∅` is central. -/
def CentralKernel (Z : Setup) : Prop := ∀ X : Completion Z, X.Central ⊥

/-- The statements of the challenge for every admissible `S`. -/
def Bridge (Z : Setup) : Prop :=
  ∀ S : Finset Place, (∀ v ∈ S, ¬ Anisotropic Z.D v) → Conclusion Z.φ Z.maxO.1 S

/-! ## Contracts -/

namespace Contract

/-- What every part working with the completion may use. -/
def Base (Z : Setup) : Prop := OrderApi Z ∧ StrongApprox Z ∧ KernelCore.GroupApi Z

def Exists : Prop := ExistsAlg
def Orders : Prop := ∀ Z : Setup, OrderApi Z
def Approx : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z
def GroupApi : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → KernelCore.GroupApi Z
def Local : Prop := ∀ Z : Setup, OrderApi Z → LocalApi Z
def Embed : Prop := ∀ Z : Setup, OrderApi Z → KernelCore.Embed Z ∧ EmbedAt Z
def Classes : Prop := ClassBound
def Sieve : Prop := KernelCore.Sieve
def BadBound : Prop := KernelCore.BadBound
def Orbits : Prop :=
  ∀ Z : Setup, OrderApi Z → StrongApprox Z → KernelCore.Embed Z → KernelCore.Orbits Z
def Shell : Prop := ∀ Z : Setup, OrderApi Z → KernelCore.Shell Z
def FinAb : Prop := ∀ Z : Setup, OrderApi Z → KernelCore.FinAb Z ∧ Group.FG Z.Gamma
def Supply : Prop := ∀ Z : Setup, KernelCore.Sieve → KernelCore.BadBound → ClassBound →
  OrderApi Z → KernelCore.Orbits Z → KernelCore.Shell Z → KernelCore.Supply Z
def AbelianMP : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → LocalApi Z →
  KernelCore.Embed Z → KernelCore.AbelianMP Z ∧ SemiAb Z ∧ SemiAbOn Z
def MP : Prop := ∀ Z : Setup, OrderApi Z → StrongApprox Z → LocalApi Z →
  KernelCore.Embed Z → KernelCore.AbelianMP Z → Group.FG Z.Gamma → KernelCore.MP Z
def Meta : Prop := ∀ Z : Setup, Base Z → LocalApi Z → KernelCore.Embed Z → EmbedAt Z →
  KernelCore.AbelianMP Z → SemiAb Z → SemiAbOn Z → MetaBound Z
def Density : Prop := ∀ Z : Setup, Base Z → LocalApi Z → KernelCore.Embed Z →
  KernelCore.MP Z → KernelCore.AbelianMP Z → KernelCore.Density Z
/-- What the layer exclusions may use. -/
def LayerBase (Z : Setup) : Prop :=
  Base Z ∧ LocalApi Z ∧ MetaBound Z ∧ KernelCore.Density Z ∧ KernelCore.Supply Z ∧
  KernelCore.MP Z ∧ Group.FG Z.Gamma
def Abelian : Prop := ∀ Z : Setup, LayerBase Z → AbelianLayers Z
def Nonabelian : Prop := ∀ Z : Setup, LayerBase Z → NonabelianLayers Z
def Bridge : Prop := ∀ Z : Setup, Base Z → LocalApi Z → SemiAb Z → KernelCore.FinAb Z →
  CentralKernel Z → MetaBound Z → KernelCore.Bridge Z

end Contract

end

end KernelCore
end
