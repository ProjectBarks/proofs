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

public import FunctionFieldKernel.Iface.Family
public import FunctionFieldKernel.Crit.Defs

/-!
# Shared vocabulary for orders, local groups, the completion and the layers
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open IsDedekindDomain
open scoped Topology

namespace KernelCore

noncomputable section

/-! ## Matrices over `k_v` -/

section Mat

variable {k : Type} [Field k] [FFld k]

/-- `SL₂(k_v)`. -/
abbrev SL2v (v : Place k) : Type := Matrix.SpecialLinearGroup (Fin 2) (Kv v)

variable {v : Place k}

/-- `x ∈ ϖ_v^n O_v`. -/
def VDeep (v : Place k) (n : ℤ) (x : Kv v) : Prop := Valued.v x ≤ WithZero.exp (-n)

/-- `x` is a unit of `O_v`. -/
def VUnit (v : Place k) (x : Kv v) : Prop := Valued.v x = 1

/-- Entry `(i, j)` of a matrix in `SL₂(k_v)`. -/
abbrev ent (g : SL2v v) (i j : Fin 2) : Kv v := (g : Matrix (Fin 2) (Fin 2) (Kv v)) i j

/-- `g ≡ 1 mod ϖ_v^m`, entrywise. -/
def SLCong (m : ℕ) (g : SL2v v) : Prop :=
  ∀ i j, VDeep v m (ent g i j - (1 : Matrix (Fin 2) (Fin 2) (Kv v)) i j)

/-- The upper unipotent matrix `[[1, x], [0, 1]]`. -/
def upperUnip (x : Kv v) : SL2v v :=
  Matrix.SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) x

/-- `g = diag(ω, ω⁻¹)`. -/
def IsDiagSL (g : SL2v v) (ω : Kv v) : Prop :=
  ent g 0 0 = ω ∧ ent g 1 1 = ω⁻¹ ∧ ent g 0 1 = 0 ∧ ent g 1 0 = 0

/-- `g` is conjugate under `SL₂(O_v)` to `diag(ω, ω⁻¹)` with `ω² ≢ 1 mod ϖ_v`. -/
def SLShallow (g : SL2v v) : Prop :=
  ∃ (c d : SL2v v) (ω : Kv v), SLCong 0 c ∧ SLCong 0 d ∧ IsDiagSL d ω ∧ VUnit v (ω ^ 2 - 1) ∧
    g = c * d * c⁻¹

variable (k) in
/-- Criteria for squares in `k_v`. -/
structure SqCriteria : Prop where
  /-- At an odd place a unit is a square in `k_v` iff its residue is a square. -/
  unitSq : ∀ v : Place k, OddRes v → ∀ x : k,
    UnitSq v x ↔ v.valuation k x = 1 ∧ LocSq v x
  /-- At an odd place, `SqAt v x` says that `x ≠ 0` is a square in `k_v`. -/
  sqAt : ∀ v : Place k, OddRes v → ∀ x : k, SqAt v x ↔ x ≠ 0 ∧ LocSq v x
  /-- Hensel's criterion at every place: `ord_v(d - y²) > ord_v(4d)`. -/
  hensel : ∀ (v : Place k) (d : k), d ≠ 0 →
    (LocSq v d ↔ ∃ y : k, v.valuation k (d - y ^ 2) < v.valuation k (4 * d))
  /-- `d ≡ y² mod 4v` with `y` prime to `v`. -/
  four_mul : ∀ (v : Place k) (d y : OInt k), y ∉ v.asIdeal →
    d - y ^ 2 ∈ Ideal.span {(4 : OInt k)} * v.asIdeal → LocSq v d
  /-- The square class is locally constant. -/
  depth : ∀ (v : Place k) (d : k), d ≠ 0 →
    ∃ n : ℕ, ∀ d' : k, OrdGe v n (d' - d) → (LocSq v d' ↔ LocSq v d)

end Mat

/-! ## Orders -/

/-- Every four-dimensional central division algebra over a global function field is some
`(a, b)_k`. -/
def Presentation : Prop :=
  ∀ (k : Type) [Field k] [FFld k] (B : Type) [DivisionRing B] [Algebra k B]
    [Algebra.IsCentral k B], Module.finrank k B = 4 →
      ∃ a b : k, Aniso a b ∧ Nonempty (B ≃ₐ[k] Quat a b)

/-- Every quaternion division algebra has a maximal order. -/
def ExistsMaxOrder (Q : Alg) : Prop := ∃ O : Submodule (OInt Q.k) Q.D, IsMaxOrder O

/-- `Ram` is finite. -/
def FiniteRam (Q : Alg) : Prop := {v : Place Q.k | Q.Ram v}.Finite

/-- An identification `D_v ≅ M₂(k_v)` carrying `O ⊗ O_v` onto `M₂(O_v)`. -/
structure MatModel (Z : Setup) (v : Place Z.k) where
  φ : Z.Dv v ≃ₐ[Kv v] Matrix (Fin 2) (Fin 2) (Kv v)
  det : ∀ x, (φ x).det = nrd x
  trace : ∀ x, (φ x).trace = trd x
  mem : ∀ x, x ∈ Z.Ocomp v ↔ ∀ i j, VDeep v 0 (φ x i j)
  e : Z.Gv v ≃* SL2v v
  e_eq : ∀ g, (e g : Matrix (Fin 2) (Fin 2) (Kv v)) = φ g.val
  mem_K : ∀ n g, SLCong n (e g) ↔ Z.InK v n g

/-- Facts about the maximal order `O`. -/
structure OrderApi (Z : Setup) : Prop where
  finite_ram : FiniteRam Z.toAlg
  /-- At every split finite place `O ⊗ O_v ≅ M₂(O_v)`. -/
  model : ∀ v : Place Z.k, ¬ Z.Ram v → Nonempty (MatModel Z v)
  /-- At a ramified place `O ⊗ O_v` consists of the elements of integral norm. -/
  ram_mem : ∀ v : Place Z.k, Z.Ram v → ∀ x : Z.Dv v, x ∈ Z.Ocomp v ↔ VDeep v 0 (nrd x)
  star_mem : ∀ x ∈ Z.O, star x ∈ Z.O
  integral : ∀ x ∈ Z.O, IsIntegral (OInt Z.k) (trd x) ∧ IsIntegral (OInt Z.k) (nrd x)
  /-- Membership in `O ⊗ O_{k,W}` is local. -/
  inOS_iff : ∀ (W : Set (Place Z.k)) (x : Z.D), InOS Z.O W x ↔ ∀ v ∉ W, Z.loc v x ∈ Z.Ocomp v
  /-- The index of `Γ(lev)` is at most `Nm(lev)^4`. -/
  index_le : ∀ l : Z.Lev, (Z.cong l).index ≠ 0 ∧ (Z.cong l).index ≤ Ideal.absNorm l.1 ^ 4
  /-- `Γ` has a proper congruence subgroup. -/
  proper : ∃ l : Z.Lev, Z.cong l ≠ ⊤

/-! ## Congruence subgroups -/

/-- Facts about local and global congruence subgroups. -/
structure CongApi (Z : Setup) : Prop where
  /-- `K_v(n)` is a subgroup, normal in `K_v`. -/
  subgroup : ∀ (v : Place Z.k) (n : ℕ), ∃ H : Subgroup (Z.Gv v), (∀ g, g ∈ H ↔ Z.InK v n g) ∧
    ∀ c g, Z.InK v 0 c → g ∈ H → c * g * c⁻¹ ∈ H
  anti : ∀ (v : Place Z.k) (m n : ℕ) (g : Z.Gv v), m ≤ n → Z.InK v n g → Z.InK v m g
  /-- Local description of `Γ_{S ∪ W}` and of its congruence subgroups. -/
  mem_gammaW : ∀ (W : Set (Place Z.k)) (g : Z.G),
    g ∈ Z.GammaW W ↔ ∀ v : Z.Out, v.1 ∉ W → Z.InK v.1 0 (Z.toLoc v.1 g)
  mem_congW : ∀ (W : Set (Place Z.k)) (l : Level ((Z.S : Set (Place Z.k)) ∪ W))
    (g : Z.GammaW W), g ∈ congW Z.isOrder _ l.1 ↔
      ∀ v : Z.Out, v.1 ∉ W → Z.InK v.1 (expo v.1 l.1) (Z.toLoc v.1 g)
  normal : ∀ l : Z.Lev, (Z.cong l).Normal
  finiteIndex : ∀ l : Z.Lev, (Z.cong l).FiniteIndex
  cong_anti : ∀ l l' : Z.Lev, l.1 ∣ l'.1 → Z.cong l' ≤ Z.cong l
  /-- The part of a level outside `Qv`. -/
  exists_out : ∀ (l : Z.Lev) (Qv : Finset (Place Z.k)), ∃ l' : Z.Lev, l'.1 ∣ l.1 ∧
    (∀ v ∈ Qv, expo v l'.1 = 0) ∧ ∀ v ∉ Qv, expo v l'.1 = expo v l.1
  /-- The level `l ∏_{v ∈ Qv} v^n`. -/
  exists_pow : ∀ (l : Z.Lev) (Qv : Finset (Place Z.k)) (n : ℕ), (∀ v ∈ Qv, v ∉ Z.S) →
    ∃ l' : Z.Lev, l'.1 = l.1 * prodV Qv ^ n ∧ (∀ v ∈ Qv, expo v l'.1 = expo v l.1 + n) ∧
      ∀ v ∉ Qv, expo v l'.1 = expo v l.1

/-! ## The completion -/

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def commElt {G : Type} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- `y` is a continuous homomorphism from `S` to `ZMod l`. -/
def IsCharOn {G : Type} [Group G] [TopologicalSpace G] {l : ℕ} (S : Set G) (y : G → ZMod l) :
    Prop :=
  (∀ a ∈ S, ∀ b ∈ S, y (a * b) = y a + y b) ∧ IsOpen {a : S | y a = 0}

namespace Completion

variable {Z : Setup} (X : Completion Z)

/-- `K` as a subset of `G(A_S)`. -/
def K0 : Set X.A := {x | ∀ v : Z.Out, Z.InK v.1 0 (X.comp v x)}

/-- `K(lev)` as a subset of `G(A_S)`. -/
def Km (l : Z.Lev) : Set X.A := {x | ∀ v : Z.Out, Z.InKl v.1 l (X.comp v x)}

open Classical in
/-- `K(lev)` in the factors outside `Qv`. -/
def Kout (Qv : Finset (Place Z.k)) (l : Z.Lev) : Set X.A :=
  {x | ∀ v : Z.Out, if v.1 ∈ Qv then X.comp v x = 1 else Z.InKl v.1 l (X.comp v x)}

/-- `θ⁻¹(K)`, the profinite completion of `Γ`. -/
def preK : Set X.E := X.θ ⁻¹' X.K0

/-- The image of `g ∈ Γ` in `Ghat`. -/
abbrev ofG (g : Z.Gamma) : X.E := X.ι g

/-- Conjugation on the kernel. -/
def cj (e : X.E) (c : X.C) : X.C := ⟨e * c * e⁻¹, X.θ.normal_ker.conj_mem _ c.2 e⟩

/-- `C` is topologically perfect: `C = cl([C, C])`. -/
def TopPerfect : Prop := (commutator X.C).topologicalClosure = ⊤

/-- A continuous character `C → 𝔽_l`. -/
def IsChar {l : ℕ} (y : X.C → ZMod l) : Prop := IsCharOn Set.univ y

/-- `e` fixes the character `y`. -/
def Fixes {l : ℕ} (e : X.E) (y : X.C → ZMod l) : Prop := ∀ c, y (X.cj e c) = y c

/-- `y` extends to a continuous character of `θ⁻¹(S)`. -/
def Extends {l : ℕ} (S : Set X.A) (y : X.C → ZMod l) : Prop :=
  ∃ φ : X.E → ZMod l, IsCharOn (X.θ ⁻¹' S) φ ∧ ∀ c : X.C, φ c = y c

/-- `N` is a closed subgroup of `C`, normal in `Ghat`. -/
def IsLayer (N : Subgroup X.E) : Prop := N ≤ X.C ∧ N.Normal ∧ IsClosed (N : Set X.E)

/-- `C/N` is central in `Ghat/N`. -/
def Central (N : Subgroup X.E) : Prop := ∀ c ∈ X.C, ∀ e : X.E, commElt e c ∈ N

/-- `v ∈ Z(C/N)`: `D` splits at `v ∉ S` and every element of `G_v` has a lift centralizing
`C/N`. -/
def InZ (N : Subgroup X.E) (v : Place Z.k) : Prop :=
  ∃ hv : v ∉ Z.S, ¬ Z.Ram v ∧
    ∀ g : Z.Gv v, ∃ e : X.E, X.θ e = X.incl ⟨v, hv⟩ g ∧ ∀ c ∈ X.C, commElt e c ∈ N

/-- Basic facts about the completion. -/
structure Api : Prop where
  /-- `Γ` is the preimage of `K` in `G(k)`. -/
  mem_gamma : ∀ g : Z.G, g ∈ Z.Gamma ↔ X.θ (X.ι g) ∈ X.K0
  /-- `Γ(lev)` is the preimage of `K(lev)`. -/
  mem_cong : ∀ (l : Z.Lev) (g : Z.Gamma), g ∈ Z.cong l ↔ X.θ (X.ofG g) ∈ X.Km l
  /-- `K(lev)` is an open subgroup, normal in `K`. -/
  subgroup : ∀ l : Z.Lev, ∃ H : Subgroup X.A, (H : Set X.A) = X.Km l ∧ IsOpen (H : Set X.A) ∧
    ∀ c ∈ X.K0, ∀ h ∈ H, c * h * c⁻¹ ∈ H
  /-- `Γ(lev)` is a normal subgroup of index at most `Nm(lev)^4`. -/
  cong_subgroup : ∀ l : Z.Lev, (Z.cong l).Normal ∧ (Z.cong l).FiniteIndex ∧
    (Z.cong l).index ≤ Ideal.absNorm l.1 ^ 4
  /-- `Γ` is dense in `θ⁻¹(K)`. -/
  dense : X.preK ⊆ closure (Set.range X.ofG)
  compact_C : IsCompact (X.C : Set X.E)
  /-- `θ` is a closed map. -/
  closed_θ : IsClosedMap X.θ
  /-- Every neighbourhood of `1` in `G(A_S)` contains all of `K` outside finitely many
  places. -/
  tail : ∀ U ∈ 𝓝 (1 : X.A), ∃ V₀ : Finset (Place Z.k),
    ∀ x : X.A, (∀ v : Z.Out, Z.InK v.1 0 (X.comp v x) ∧ (v.1 ∈ V₀ → X.comp v x = 1)) →
      x ∈ U
  /-- Components at distinct places commute. -/
  commute : ∀ (v : Z.Out) (g : Z.Gv v.1) (x : X.A), X.comp v x = 1 → Commute (X.incl v g) x

/-- Any two completions are isomorphic over `G(k)` and over `G(A_S)`. -/
def IsUnique (Z : Setup) : Prop :=
  ∀ X Y : Completion Z, ∃ f : X.E ≃ₜ* Y.E, (∀ g, f (X.ι g) = Y.ι g) ∧
    ∀ e v, Y.comp v (Y.θ (f e)) = X.comp v (X.θ e)

end Completion

/-- What `group` provides for one setup. -/
def GroupApi (Z : Setup) : Prop :=
  Nonempty (Completion Z) ∧ Completion.IsUnique Z ∧
    (∀ X : Completion Z, X.C = ⊥ ↔ Z.CSP) ∧ CongApi Z ∧ ∀ X : Completion Z, X.Api

/-- **Reduction 2.** -/
def Reduction (Z : Setup) : Prop :=
  (∀ S₀ ⊆ Z.S, Z.Reduced S₀ → (Z.withS S₀).CSP) → Z.CSP

/-! ## Lemmas 3 and 6 -/

/-- A nonsquare is a nonsquare modulo infinitely many odd places. -/
def ManyNonsq (k : Type) [Field k] [FFld k] : Prop :=
  ∀ b : OInt k, ¬ IsSquare (b : k) →
    {v : Place k | OddRes v ∧ b ∉ v.asIdeal ∧ ¬ ResSq v b}.Infinite

/-- Every Frobenius class is infinite. -/
def FrobInfinite (k : Type) [Field k] [FFld k] : Prop :=
  ∀ F : Frob k, F.places.Infinite

/-- **Lemma 3.** No nontrivial quotient of `C` by a closed normal subgroup is central. -/
def NoCentral (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → X.Central N → N = X.C

/-- **Lemma 6.** If `C/N` is noncentral and every admissible place outside `Mov` lies in
`Z(C/N)`, then `Mov` contains an admissible set avoiding any finite set. -/
def MovingSet {Z : Setup} (B : Fixed Z) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → ¬ X.Central N →
    ∀ Mov : Set (Place Z.k), (∀ v, B.Adm v → v ∉ Mov → X.InZ N v) →
    ∀ m, B.r ≤ m → ∀ V₀ : Finset (Place Z.k),
      ∃ Qv, B.AdmSet m Qv ∧ ∀ v ∈ Qv, v ∈ Mov ∧ v ∉ V₀

/-- What `detect` provides for one setup. -/
def DetectApi (Z : Setup) : Prop := NoCentral Z ∧ ∀ B : Fixed Z, MovingSet B

/-! ## The criterion -/

/-- The size of a level. -/
def levSize {Z : Setup} (l : Z.Lev) : ℝ := absNm l.1

/-- `log Nm(l)`. -/
def logLev {Z : Setup} (l : Z.Lev) : ℝ := Real.log (levSize l)

/-- **Supply of good elements** for the walk `M` and the set `Qv`: for large `T` and
levels with `log Nm(l) ≤ ε₁ T`, the good elements have mass at least
`exp(-C₃ (log Nm(l) + log T))`. -/
def SupplyFor {Z : Setup} {V : Type} [MulAction Z.Gamma V] (M : Crit.Model Z.Gamma V)
    (Qv : Finset (Place Z.k)) : Prop :=
  ∃ (ε₁ C₃ : ℝ) (T₁ : ℕ), 0 < ε₁ ∧ 0 ≤ C₃ ∧ ∀ T : ℕ, T₁ ≤ T → ∀ l : Z.Lev,
    logLev l ≤ ε₁ * T → Real.exp (-C₃ * (logLev l + Real.log T)) ≤ M.mass T (GoodSet Qv l)

end

end KernelCore
