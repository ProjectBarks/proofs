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

public import QuaternionKernel.Iface.Family
public import QuaternionKernel.Criterion.Iface

/-!
# Shared vocabulary for orders, local groups, the completion and the layers
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped Topology

namespace QuaternionKernel

noncomputable section

/-! ## Matrices over `k_v` -/

section Mat

variable {k : Type} [Field k] [NumberField k]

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
  four_mul : ∀ (v : Place k) (d y : 𝓞 k), y ∉ v.asIdeal →
    d - y ^ 2 ∈ Ideal.span {(4 : 𝓞 k)} * v.asIdeal → LocSq v d
  /-- The square class is locally constant. -/
  depth : ∀ (v : Place k) (d : k), d ≠ 0 →
    ∃ n : ℕ, ∀ d' : k, OrdGe v n (d' - d) → (LocSq v d' ↔ LocSq v d)

end Mat

/-! ## Orders -/

/-- Every four-dimensional central division algebra over a number field is some
`(a, b)_k`. -/
def Presentation : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (B : Type) [DivisionRing B] [Algebra k B]
    [Algebra.IsCentral k B], Module.finrank k B = 4 →
      ∃ a b : k, Aniso a b ∧ Nonempty (B ≃ₐ[k] Quat a b)

/-- Every quaternion division algebra has a maximal order. -/
def ExistsMaxOrder (Q : Alg) : Prop := ∃ O : Submodule (𝓞 Q.k) Q.D, IsMaxOrder O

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
  integral : ∀ x ∈ Z.O, IsIntegral ℤ (trd x) ∧ IsIntegral ℤ (nrd x)
  /-- Membership in `O ⊗ O_{k,W}` is local. -/
  inOS_iff : ∀ (W : Set (Place Z.k)) (x : Z.D), InOS Z.O W x ↔ ∀ v ∉ W, Z.loc v x ∈ Z.Ocomp v
  /-- The index of `Γ(lev)` is at most `Nm(lev)^4`. -/
  index_le : ∀ l : Z.Lev, (Z.cong l).index ≠ 0 ∧ (Z.cong l).index ≤ Ideal.absNorm l.1 ^ 4
  /-- `Γ` has a proper congruence subgroup. -/
  proper : ∃ l : Z.Lev, Z.cong l ≠ ⊤

/-! ## The local structure theory -/

/-- The identification of `G_v` with `SL₂(k_v)` at an odd split place outside `S`, with the
structure theory used in Sections 9 and 10. -/
structure SplitLoc (Z : Setup) (v : Place Z.k) where
  e : Z.Gv v ≃* SL2v v
  trace : ∀ g, ent (e g) 0 0 + ent (e g) 1 1 = g.tr
  /-- `K(m)`, with `K(0) = SL₂(O_v)`. -/
  K : ℕ → Subgroup (SL2v v)
  mem_K : ∀ m g, g ∈ K m ↔ SLCong m g
  mem_K_iff : ∀ m g, e g ∈ K m ↔ Z.InK v m g
  /-- A uniformizer and `b = diag(ϖ, ϖ⁻¹)`. -/
  ϖ : Kv v
  ϖ_val : Valued.v ϖ = WithZero.exp (-1)
  b : SL2v v
  b_diag : IsDiagSL b ϖ
  exists_diag : ∀ ω : Kv v, ω ≠ 0 → ∃ d : SL2v v, IsDiagSL d ω
  /-- Normal subgroups. -/
  normal_le : ∀ N : Subgroup (SL2v v), N.Normal → N = ⊤ ∨ ∀ g ∈ N, g = 1 ∨ g = -1
  no_finiteIndex : ∀ H : Subgroup (SL2v v), H.FiniteIndex → H = ⊤
  /-- The upper unipotent group normally generates. -/
  normalClosure_un : Subgroup.normalClosure (Set.range (upperUnip (v := v))) = ⊤
  /-- `K(0)` is a maximal subgroup. -/
  maximal : ∀ H : Subgroup (SL2v v), K 0 ≤ H → H = K 0 ∨ H = ⊤
  /-- Congruence subgroups. -/
  K_anti : Antitone K
  K_conj : ∀ m, ∀ c ∈ K 0, ∀ g ∈ K m, c * g * c⁻¹ ∈ K m
  K_index : ∀ m, (K m).relIndex (K 0) ≠ 0 ∧ (K m).relIndex (K 0) ≤ resCard v ^ (3 * m)
  K_pow : ∀ m n, 1 ≤ m → ∀ g ∈ K m, ∃ a : ℕ, g ^ (resChar v ^ a) ∈ K n
  /-- Input for Lemma 23. -/
  inter_le : ∀ m n, 1 ≤ m → K (m + 2 * n) ≤ (K m).comap (MulAut.conj (b ^ n)⁻¹).toMonoidHom
  inter_index : ∀ m n, 1 ≤ m →
    ((K m).comap (MulAut.conj (b ^ n)⁻¹).toMonoidHom).relIndex (K m) ≠ 0 ∧
    ((K m).comap (MulAut.conj (b ^ n)⁻¹).toMonoidHom).relIndex (K m) ≤ resCard v ^ (2 * n)
  /-- Shallow elements. -/
  shallow_iff : ∀ g : Z.Gamma, SLShallow (e (Z.toLoc v g)) ↔ Shallow v g
  /-- The orbit `K b^l K / K`. -/
  sphere : ℕ → Set (SL2v v ⧸ K 0)
  sphere_eq : ∀ l, sphere l = {y | ∃ c ∈ K 0, y = ((c * b ^ l : SL2v v) : SL2v v ⧸ K 0)}
  sphere_card : ∀ l, 1 ≤ l → (sphere l).Finite ∧ resCard v ^ (2 * l) ≤ (sphere l).ncard
  sphere_fix : ∀ l, ∀ g ∈ K (2 * l), ∀ y ∈ sphere l, g • y = y
  sphere_moves : ∀ l, 1 ≤ l → ∀ g : SL2v v, SLShallow g →
    2 * {y ∈ sphere l | g • y = y}.ncard ≤ (sphere l).ncard
  /-- Roots in deep congruence subgroups, in place of the exponential. -/
  roots : ∀ n : ℕ, 0 < n → ∃ m₀ a : ℕ, ∀ m, m₀ ≤ m → ∀ g ∈ K (m + a), ∃ h ∈ K m, h ^ n = g

/-- The local structure theory at every odd split place outside `S`. -/
def LocalTheory (Z : Setup) : Prop :=
  SqCriteria Z.k ∧ ∀ v : Place Z.k, v ∉ Z.S → ¬ Z.Ram v → OddRes v → Nonempty (SplitLoc Z v)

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
def ManyNonsq (k : Type) [Field k] [NumberField k] : Prop :=
  ∀ b : 𝓞 k, ¬ IsSquare (b : k) →
    {v : Place k | OddRes v ∧ b ∉ v.asIdeal ∧ ¬ ResSq v b}.Infinite

/-- Every Frobenius class is infinite. -/
def FrobInfinite (k : Type) [Field k] [NumberField k] : Prop :=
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

/-- Lemmas 3 and 6 for one setup. -/
def DetectApi (Z : Setup) : Prop := NoCentral Z ∧ ∀ B : Fixed Z, MovingSet B

/-! ## The criterion -/

/-- The size of a level. -/
def levSize {Z : Setup} (l : Z.Lev) : ℝ := absNm l.1

/-- **Proposition 19** for the measure `μ` and the set `Qv`. -/
def SupplyFor {Z : Setup} (μ : ℕ → Z.Gamma → ℝ) (Qv : Finset (Place Z.k)) : Prop :=
  Criterion.Supply μ levSize (GoodSet Qv)

/-- **Proposition 20** for the set `Qv`. -/
def NoCoverFor {Z : Setup} (Qv : Finset (Place Z.k)) : Prop :=
  Criterion.NoCover (levSize (Z := Z)) (GoodSet Qv)

/-! ## The abelian window -/

/-- A window of characters of scale `R` (Section 9). `lev` is the level of the congruence
subgroup `K(lev)` fixing every character in `Y`. -/
structure AbWindow {Z : Setup} (X : Completion Z) (l : ℕ) (Qv : Finset (Place Z.k))
    (mfix : Z.Lev) (C₁ R : ℝ) where
  lev : Z.Lev
  lev_le : levSize lev ≤ R ^ C₁
  /-- `K(lev)` lies in `K^{Qv}(mfix) × ∏_{v ∈ Qv} K_v(1)`. -/
  dvd_lev : mfix.1 * prodV Qv ∣ lev.1
  Y : Set (X.C → ZMod l)
  char : ∀ y ∈ Y, X.IsChar y
  ext : ∀ y ∈ Y, X.Extends (X.Kout Qv mfix) y
  fixes : ∀ y ∈ Y, ∀ e : X.E, X.θ e ∈ X.Km lev → X.Fixes e y
  /-- The rank bound of Lemma 24. -/
  rank : ∀ s : Z.Gamma, (∃ v ∈ Qv, Shallow v s) → ∃ y : Fin (Crit.width R) → X.C → ZMod l,
    (∀ i, y i ∈ Y) ∧
      Function.Surjective fun (c : X.C) i => y i (X.cj (X.ofG s) c) - y i c

/-! ## The nonabelian layer -/

/-- A nonabelian layer of the kernel: a family of distinct quotients `f i : C → Φ`,
permuted by `G(A_S)`, with the stabilizer of `i₀` split along an admissible set `Qv`. -/
structure LayerData {Z : Setup} (B : Fixed Z) (X : Completion Z) (m : ℕ) where
  Φ : Type
  [grp : Group Φ]
  [fin : Fintype Φ]
  [simple : IsSimpleGroup Φ]
  nonab : ∃ a b : Φ, a * b ≠ b * a
  Qv : Finset (Place Z.k)
  adm : B.AdmSet m Qv
  I : Type
  [act : MulAction X.A I]
  i₀ : I
  open_stab : IsOpen (MulAction.stabilizer X.A i₀ : Set X.A)
  /-- At `v ∈ Qv` the stabilizer of `i₀` is `K_v × (St ∩ G^v)`. -/
  split : ∀ v : Z.Out, v.1 ∈ Qv → ∀ x : X.A,
    x • i₀ = i₀ ↔ Z.InK v.1 0 (X.comp v x) ∧ (x * (X.incl v (X.comp v x))⁻¹) • i₀ = i₀
  f : I → X.C →* Φ
  f_open : ∀ i, IsOpen ((f i).ker : Set X.C)
  /-- Ribet's lemma. -/
  joint : ∀ J : Finset I, Function.Surjective fun (c : X.C) (i : J) => f i c
  /-- The transport of factors under conjugation. -/
  α : X.E → I → MulAut Φ
  α_spec : ∀ e i c, f (X.θ e • i) (X.cj e c) = α e i (f i c)
  /-- Elements near `1` act innerly at `i₀`. -/
  open_inner : ∀ᶠ e in 𝓝 (1 : X.E), X.θ e • i₀ = i₀ ∧ α e i₀ ∈ (MulAut.conj : Φ →* MulAut Φ).range

attribute [instance] LayerData.grp LayerData.fin LayerData.simple LayerData.act

end

end QuaternionKernel
