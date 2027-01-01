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

/-!
# An abstract counting criterion for tests on finite quotients

Definitions and statements for the discrete form of Lemmas 11, 13, 14, 25 and
Proposition 20 (see `PROOF.md` for the numbering). A group `Γ` acts properly and
cocompactly on a discrete space `V` carrying a symmetric invariant Markov kernel.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit

noncomputable section

/-! ## Kernels -/

/-- `a` if `p` holds and `0` otherwise. -/
def ind (p : Prop) (a : ℝ) : ℝ := @ite ℝ p (Classical.propDecidable p) a 0

/-- The `t`-th power of a kernel with finitely supported rows. -/
def kpow {V : Type} (k : V → V → ℝ) : ℕ → V → V → ℝ
  | 0 => fun x y => ind (x = y) 1
  | t + 1 => fun x y => ∑ᶠ z, k x z * kpow k t z y

/-- The number of elements of `Γ` fixing `x`. -/
def stabCard (Γ : Type) {V : Type} [Group Γ] [MulAction Γ V] (x : V) : ℕ :=
  Nat.card (MulAction.stabilizer Γ x)

/-- A group `Γ` acting properly (finite stabilizers) and cocompactly (finitely many
orbits, represented by `base`) on a discrete space `V`, with a symmetric,
`Γ`-invariant Markov kernel `kernel` with finitely supported rows. The kernel has a
positive holding probability, and its powers join every point to its whole orbit.
Distinct orbits may lie in distinct components of the walk. -/
structure Model (Γ V : Type) [Group Γ] [MulAction Γ V] where
  /-- One-step transition probabilities. -/
  kernel : V → V → ℝ
  /-- A finite set containing the support of each row. -/
  supp : V → Finset V
  /-- One representative of each `Γ`-orbit. -/
  base : Finset V
  kernel_nonneg : ∀ x y, 0 ≤ kernel x y
  mem_supp : ∀ x y, kernel x y ≠ 0 → y ∈ supp x
  kernel_symm : ∀ x y, kernel x y = kernel y x
  kernel_sum : ∀ x, ∑ y ∈ supp x, kernel x y = 1
  kernel_self_pos : ∀ x, 0 < kernel x x
  kernel_smul : ∀ (g : Γ) x y, kernel (g • x) (g • y) = kernel x y
  finite_stab : ∀ x : V, Finite (MulAction.stabilizer Γ x)
  base_nonempty : base.Nonempty
  exists_mem_base : ∀ x : V, ∃ b ∈ base, ∃ g : Γ, g • b = x
  base_unique : ∀ b ∈ base, ∀ b' ∈ base, ∀ g : Γ, g • b = b' → b = b'
  reachable : ∀ (x : V) (g : Γ), Relation.ReflTransGen (fun a b => 0 < kernel a b) x (g • x)

namespace Model

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)

/-- The weight `μ_T(g)`: the `T`-step kernel from `b` to `g • b`, weighted by the
inverse stabilizer order and averaged over the orbit representatives. -/
def mu (T : ℕ) (g : Γ) : ℝ :=
  (∑ b ∈ M.base, kpow M.kernel T b (g • b) / stabCard Γ b) / M.base.card

/-- The mass `μ_T(A)`. -/
def mass (T : ℕ) (A : Set Γ) : ℝ := ∑ᶠ g ∈ A, M.mu T g

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- One step of the walk acting on vector-valued functions. -/
def act (Ψ : V → E) (x : V) : E := ∑ y ∈ M.supp x, (M.kernel x y : ℂ) • Ψ y

/-- Squared norm on the representation induced from `H`: the sum, over the
`H`-orbits in `V`, of `‖Ψ x‖² / |Stab_H x|`. It is written as a sum over `base` and
over the right cosets of `H`, with weight `1 / |Stab_Γ b|`. -/
def indNormSq (H : Subgroup Γ) (Ψ : V → E) : ℝ :=
  ∑ b ∈ M.base, (∑ᶠ c : Γ ⧸ H, ‖Ψ (c.out⁻¹ • b)‖ ^ 2) / stabCard Γ b

end Model

/-! ## Representations and the spectral gap -/

/-- A unitary representation. -/
abbrev URep (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  G →* (E ≃ₗᵢ[ℂ] E)

section Rep

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `σ` is `η`-displacing: every generating set moves every unit vector by at least `η`. -/
def Displacing (σ : URep G E) (η : ℝ) : Prop :=
  ∀ S : Set G, Subgroup.closure S = ⊤ → ∀ v : E, ‖v‖ = 1 → ∃ s ∈ S, η ≤ ‖σ s v - v‖

variable {Γ V : Type} [Group Γ] [MulAction Γ V]

/-- Membership in the representation induced from `σ`. -/
def Equivariant {H : Subgroup Γ} (σ : URep H E) (Ψ : V → E) : Prop :=
  ∀ (h : H) (x : V), Ψ ((h : Γ) • x) = σ h (Ψ x)

/-- The one-step operator has norm at most `r` on the representation induced from `σ`. -/
def Model.NormLE (M : Model Γ V) {H : Subgroup Γ} (σ : URep H E) (r : ℝ) : Prop :=
  ∀ Ψ : V → E, Equivariant σ Ψ →
    Real.sqrt (M.indNormSq H (M.act Ψ)) ≤ r * Real.sqrt (M.indNormSq H Ψ)

end Rep

/-- **Lemma 13.** A gap `c η² / n³` on the representation induced from any
`η`-displacing representation of any subgroup of finite index `n`. -/
def GapStatement : Prop :=
  ∀ (Γ V : Type) [Group Γ] [MulAction Γ V] (M : Model Γ V),
    ∃ c : ℝ, 0 < c ∧
      ∀ (H : Subgroup Γ) [H.FiniteIndex]
        (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (σ : URep H E) (η : ℝ), 0 < η → η ≤ 1 → Displacing σ η →
        M.NormLE σ (1 - c * η ^ 2 / (H.index : ℝ) ^ 3)

/-! ## Tests -/

section Functions

variable {Q : Type} [Group Q]

/-- Right translation of functions on a group. -/
def rtrans (s : Q) (f : Q → ℂ) : Q → ℂ := fun x => f (x * s)

/-- The span of the right translates of `fn`. -/
def translateSpan (fn : Q → ℝ) : Submodule ℂ (Q → ℂ) :=
  Submodule.span ℂ (Set.range fun s : Q => rtrans s fun x => (fn x : ℂ))

/-- Invariance under right translation. -/
def Invariant (U : Submodule ℂ (Q → ℂ)) : Prop := ∀ s : Q, ∀ f ∈ U, rtrans s f ∈ U

/-- `U` is an irreducible constituent of the span of the translates of `fn`. -/
def IsConstituent (fn : Q → ℝ) (U : Submodule ℂ (Q → ℂ)) : Prop :=
  U ≤ translateSpan fn ∧ Invariant U ∧ U ≠ ⊥ ∧
    ∀ W ≤ U, Invariant W → W = ⊥ ∨ W = U

/-- The Euclidean norm of a function on a finite type. -/
def l2norm {Q : Type} [Fintype Q] (f : Q → ℂ) : ℝ := Real.sqrt (∑ x, ‖f x‖ ^ 2)

/-- Every irreducible constituent of the span of the translates of `fn` is `η`-displacing. -/
def ConstituentsDisplacing [Fintype Q] (fn : Q → ℝ) (η : ℝ) : Prop :=
  ∀ U, IsConstituent fn U → ∀ S : Set Q, Subgroup.closure S = ⊤ →
    ∀ f ∈ U, f ≠ 0 → ∃ s ∈ S, η * l2norm f ≤ l2norm (rtrans s f - f)

end Functions

/-- A test on a subgroup `H`: an event in a finite quotient `Q` of `H`, majorized by
`θ + fn`, where every irreducible constituent generated by `fn` is `η`-displacing. -/
structure Test {Γ : Type} [Group Γ] (H : Subgroup Γ) where
  Q : Type
  [group : Group Q]
  [fintype : Fintype Q]
  hom : H →* Q
  hom_surjective : Function.Surjective hom
  event : Set Q
  θ : ℝ
  θ_nonneg : 0 ≤ θ
  fn : Q → ℝ
  fn_mem : ∀ x, -1 ≤ fn x ∧ fn x ≤ 1
  majorize : ∀ x, event.indicator (fun _ => (1 : ℝ)) x ≤ θ + fn x
  η : ℝ
  η_pos : 0 < η
  η_le_one : η ≤ 1
  displacing : ConstituentsDisplacing fn η

attribute [instance] Test.group Test.fintype

/-- The preimage in `Γ` of the event of a test. -/
def Test.lift {Γ : Type} [Group Γ] {H : Subgroup Γ} (t : Test H) : Set Γ :=
  {g | ∃ h : g ∈ H, t.hom ⟨g, h⟩ ∈ t.event}

/-- **Lemma 14.** The total mass is bounded, and the mass of the event of a test
exceeds `C₀ θ` by an exponentially decaying amount. -/
def TestStatement : Prop :=
  ∀ (Γ V : Type) [Group Γ] [MulAction Γ V] (M : Model Γ V),
    ∃ C₀ C₂ c : ℝ, 0 < C₀ ∧ 0 < C₂ ∧ 0 < c ∧
      (∀ T : ℕ, 1 ≤ T → M.mass T Set.univ ≤ C₀) ∧
      ∀ (H : Subgroup Γ) [H.Normal] [H.FiniteIndex] (t : Test H) (T : ℕ), 1 ≤ T →
        M.mass T t.lift ≤ C₀ * t.θ +
          C₂ * Real.sqrt ((H.index : ℝ) * Fintype.card t.Q) *
            Real.exp (-c * t.η ^ 2 / (H.index : ℝ) ^ 3 * T)

/-! ## The criterion -/

section Criterion

variable {Γ V L : Type} [Group Γ] [MulAction Γ V]

/-- The assumed supply of good elements (the conclusion of Proposition 19): for
levels of size polynomial in `T`, the good elements have mass at least `T^(-C₃)`. -/
def Supply (M : Model Γ V) (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ C₁ : ℝ, ∃ (C₃ : ℝ) (T₁ : ℕ), ∀ T : ℕ, T₁ ≤ T → ∀ l : L, size l ≤ (T : ℝ) ^ C₁ →
    (T : ℝ) ^ (-C₃) ≤ M.mass T (good l)

/-- `⌈√X⌉`, the number of constraints in a window of scale `X`. -/
def width (X : ℝ) : ℕ := ⌈Real.sqrt X⌉₊

/-- The size conditions of Proposition 20 on one test. -/
def Test.Admissible {H : Subgroup Γ} (C₉ c₁₀ X : ℝ) (t : Test H) : Prop :=
  t.θ ≤ Real.exp (-c₁₀ * width X) ∧
    Real.log (Fintype.card t.Q) ≤ C₉ * width X ∧
    (2 * (width X : ℝ)) ^ (-C₉) ≤ t.η

/-- The size conditions of Proposition 20 on a window: a level, a normal subgroup of
finite index and a family of `m` tests. -/
def Admissible (size : L → ℝ) (C₁ C₈ C₉ c₁₀ X : ℝ) (l : L) (H : Subgroup Γ) (m : ℕ)
    (t : Fin m → Test H) : Prop :=
  size l ≤ X ^ C₁ ∧ H.Normal ∧ H.FiniteIndex ∧ (H.index : ℝ) ≤ X ^ C₈ ∧
    (m : ℝ) ≤ X ^ C₈ ∧ ∀ i, (t i).Admissible C₉ c₁₀ X

/-- The tests cover the good elements. -/
def Covers (good : Set Γ) {H : Subgroup Γ} {m : ℕ} (t : Fin m → Test H) : Prop :=
  good ⊆ ⋃ i, (t i).lift

end Criterion

/-- **Proposition 20.** Given a polynomial supply of good elements, for all large
scales `X` no admissible family of tests covers the good elements. -/
def CriterionStatement : Prop :=
  ∀ (Γ V : Type) [Group Γ] [MulAction Γ V] (M : Model Γ V)
    (L : Type) (size : L → ℝ) (good : L → Set Γ), Supply M size good →
    ∀ C₁ C₈ C₉ c₁₀ : ℝ, 1 ≤ C₁ → 1 ≤ C₈ → 1 ≤ C₉ → 0 < c₁₀ →
      ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
        ∀ (l : L) (H : Subgroup Γ) (m : ℕ) (t : Fin m → Test H),
          Admissible size C₁ C₈ C₉ c₁₀ X l H m t → ¬ Covers (good l) t

/-! ## Word length in products of simple groups -/

/-- The coordinatewise embedding of `Φ^J` in `Aut(Φ)^J` by inner automorphisms. -/
def innerAut (Φ J : Type) [Group Φ] : (J → Φ) →* (J → MulAut Φ) where
  toFun b j := MulAut.conj (b j)
  map_one' := by funext j; simp
  map_mul' a b := by funext j; simp

/-- `g` is a product of at most `n` elements of `S` and their inverses. -/
def WordLE {G : Type} [Group G] (S : Set G) (n : ℕ) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ n ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = g

/-- **Lemma 25.** For a fixed nonabelian finite simple group `Φ` there is `C` such
that in every group `K` between `Φ^J` and `Aut(Φ)^J`, every element of `Φ^J` has
word length at most `(2|J|)^C` in every generating set of `K`, and every unitary
representation of `K` without nonzero `Φ^J`-invariant vectors is
`(2|J|)^(-C)`-displacing. -/
def WordStatement : Prop :=
  ∀ (Φ : Type) [Group Φ] [Finite Φ] [IsSimpleGroup Φ], (∃ a b : Φ, a * b ≠ b * a) →
    ∃ C : ℕ, ∀ (J : Type) [Fintype J] [Nonempty J] (K : Subgroup (J → MulAut Φ)),
      (innerAut Φ J).range ≤ K →
      (∀ S : Set K, Subgroup.closure S = ⊤ → ∀ g : K, (g : J → MulAut Φ) ∈ (innerAut Φ J).range →
        WordLE S ((2 * Fintype.card J) ^ C) g) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
        (σ : URep K E),
        (∀ v : E, (∀ g : K, (g : J → MulAut Φ) ∈ (innerAut Φ J).range → σ g v = v) → v = 0) →
        Displacing σ (1 / (2 * (Fintype.card J : ℝ)) ^ C)

/-- The probability that two independent uniform elements of `Φ` have the same order. -/
def sameOrderProb (Φ : Type) [Group Φ] : ℝ :=
  (Nat.card {p : Φ × Φ // orderOf p.1 = orderOf p.2} : ℝ) / (Nat.card Φ : ℝ) ^ 2

/-- The equal-order tests of Section 10: for `k` pairs of factors, the event that the
two coordinates of every pair have the same order is a test with
`θ = ρ^k` and `η = (4k)^(-C)`. -/
def EqualOrderTests : Prop :=
  ∀ (Φ : Type) [Group Φ] [Finite Φ] [IsSimpleGroup Φ], (∃ a b : Φ, a * b ≠ b * a) →
    0 < sameOrderProb Φ ∧ sameOrderProb Φ < 1 ∧
    ∃ C : ℕ, ∀ (Γ : Type) [Group Γ] (H : Subgroup Γ) (k : ℕ), 1 ≤ k →
      ∀ K : Subgroup (Fin k × Bool → MulAut Φ), (innerAut Φ (Fin k × Bool)).range ≤ K →
      ∀ hom : H →* K, Function.Surjective hom →
        ∃ t : Test H, t.θ = sameOrderProb Φ ^ k ∧ t.η = 1 / (4 * (k : ℝ)) ^ C ∧
          Fintype.card t.Q = Nat.card K ∧
          t.lift = {g | ∃ (h : g ∈ H) (b : Fin k × Bool → Φ),
            (hom ⟨g, h⟩ : Fin k × Bool → MulAut Φ) = innerAut Φ _ b ∧
              ∀ i, orderOf (b (i, false)) = orderOf (b (i, true))}

/-! ## The walk on a product of regular trees -/

/-- `G` is a tree in which every vertex has `q + 1` neighbours, with `q ≥ 2`. -/
def IsRegularTree {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  2 ≤ q ∧ G.IsTree ∧ ∀ x, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard = q + 1

/-- The number of vertices at distance `2l` in a `(q+1)`-regular tree. -/
def sphereSize (q l : ℕ) : ℕ := if l = 0 then 1 else (q + 1) * q ^ (2 * l - 1)

/-- Averaging over the sphere of radius `2l`. -/
def sphereAvg {V : Type} (G : SimpleGraph V) (q l : ℕ) (x y : V) : ℝ :=
  ind (G.dist x y = 2 * l) (1 / sphereSize q l)

/-- The lazy step `(1 + R)/2` in one tree. -/
def treeStep {V : Type} (G : SimpleGraph V) (q : ℕ) (x y : V) : ℝ :=
  ((ind (x = y) 1) + sphereAvg G q 1 x y) / 2

/-- Transition probabilities of the half-distance from a root under `sphereAvg G q 1`. -/
def radial (q l m : ℕ) : ℝ :=
  if l = 0 then (if m = 1 then 1 else 0)
  else if m = l + 1 then (q : ℝ) ^ 2 / (q * (q + 1))
  else if m = l then ((q : ℝ) - 1) / (q * (q + 1))
  else if m + 1 = l then 1 / (q * (q + 1))
  else 0

/-- The law of the half-distance after `T` lazy steps from the root. -/
def radialLaw (q : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun m => if m = 0 then 1 else 0
  | T + 1 => fun m =>
      ∑ l ∈ Finset.range (T + 1),
        radialLaw q T l * (((if l = m then 1 else 0) + radial q l m) / 2)

section Product

variable {ι : Type} [Fintype ι] {V : ι → Type} (G : ∀ i, SimpleGraph (V i)) (q : ι → ℕ)

/-- `R_j`: averaging over a product of spheres. -/
def prodAvg (j : ι → ℕ) (x y : ∀ i, V i) : ℝ := ∏ i, sphereAvg (G i) (q i) (j i) (x i) (y i)

/-- The one-step kernel `∏ᵢ (1 + R⁽ⁱ⁾)/2` on a product of trees. -/
def prodStep (x y : ∀ i, V i) : ℝ := ∏ i, treeStep (G i) (q i) (x i) (y i)

/-- `w_T(j)`. -/
def prodLaw (T : ℕ) (j : ι → ℕ) : ℝ := ∏ i, radialLaw (q i) T (j i)

end Product

/-- Basic properties of every model: powers of the kernel are Markov kernels, `μ_T`
is a finitely supported nonnegative measure of bounded total mass, and for every
finite set of group elements some power of the kernel is bounded below on the
corresponding displacements of the base points. -/
def ModelBasics : Prop :=
  ∀ (Γ V : Type) [Group Γ] [MulAction Γ V] (M : Model Γ V),
    (∀ T x, (Function.support (kpow M.kernel T x)).Finite ∧
      (∀ y, 0 ≤ kpow M.kernel T x y) ∧ ∑ᶠ y, kpow M.kernel T x y = 1) ∧
    (∀ T, (Function.support (M.mu T)).Finite ∧ ∀ g, 0 ≤ M.mu T g) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T, M.mass T Set.univ ≤ C₀) ∧
    ∀ S : Finset Γ, ∃ (t₀ : ℕ) (c₀ : ℝ), 1 ≤ t₀ ∧ 0 < c₀ ∧
      ∀ b ∈ M.base, ∀ b' ∈ M.base, ∀ g ∈ S, ∀ g' ∈ S,
        Relation.ReflTransGen (fun x y => 0 < M.kernel x y) (g • b) (g' • b') →
          c₀ ≤ kpow M.kernel t₀ (g • b) (g' • b')

/-- The walk on a product of regular trees: sphere sizes, the decomposition
`W_T = ∑ⱼ w_T(j) R_j`, the lower bound on the kernel at bounded even distances, and
the fact that a proper cocompact action preserving each distance and each parity
class gives a model with exactly this kernel. -/
def TreeWalk : Prop :=
  (∀ (V : Type) (G : SimpleGraph V) (q : ℕ), IsRegularTree G q →
    ∀ x l, {y | G.dist x y = 2 * l}.Finite ∧ {y | G.dist x y = 2 * l}.ncard = sphereSize q l) ∧
  ∀ (ι : Type) [Fintype ι] (V : ι → Type) (G : ∀ i, SimpleGraph (V i)) (q : ι → ℕ),
    (∀ i, IsRegularTree (G i) (q i)) →
    (∀ T x y, kpow (prodStep G q) T x y = ∑ᶠ j : ι → ℕ, prodLaw q T j * prodAvg G q j x y) ∧
    (∀ R : ℕ, ∃ (t₀ : ℕ) (c₀ : ℝ), 1 ≤ t₀ ∧ 0 < c₀ ∧ ∀ x y : ∀ i, V i,
      (∀ i, Even ((G i).dist (x i) (y i)) ∧ (G i).dist (x i) (y i) ≤ 2 * R) →
        c₀ ≤ kpow (prodStep G q) t₀ x y) ∧
    ∀ (Γ : Type) [Group Γ] [MulAction Γ (∀ i, V i)],
      (∀ (g : Γ) (x y : ∀ i, V i) i, (G i).dist ((g • x) i) ((g • y) i) = (G i).dist (x i) (y i)) →
      (∀ (g : Γ) (x : ∀ i, V i) i, Even ((G i).dist (x i) ((g • x) i))) →
      (∀ x : ∀ i, V i, Finite (MulAction.stabilizer Γ x)) →
      Finite (MulAction.orbitRel.Quotient Γ (∀ i, V i)) →
      ∃ M : Model Γ (∀ i, V i), M.kernel = prodStep G q

/-- **Lemma 11.** For large `T` some multi-index `j` in prescribed residue classes,
exponentially far out in every factor, has polynomially large weight. -/
def FarWeight : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ι → ℕ), (∀ i, 2 ≤ q i) →
    ∀ h : ℕ, 1 ≤ h → ∀ a : ι → ℕ,
      ∃ (c : ℝ) (T₀ : ℕ), 0 < c ∧ ∀ T : ℕ, T₀ ≤ T → ∃ j : ι → ℕ,
        c / ((T : ℝ) + 1) ^ Fintype.card ι ≤ prodLaw q T j ∧
        ∀ i, j i ≤ T ∧ (12 / 11 : ℝ) ^ T / (12 / 11 : ℝ) ^ h / 4 ≤ (q i : ℝ) ^ j i ∧
          h ∣ j i + 2 * a i

/-! ## Non-vacuity -/

/-- The hypotheses of `GapStatement`, `TestStatement` and `CriterionStatement` hold jointly on one
infinite nonabelian model. The subgroup is proper, the representation is nonzero, the test has
a nonzero function and an event of positive mass, the good sets are proper, some
admissible window covers them, and admissible nonempty windows exist at arbitrarily
large scales. -/
def Witness : Prop :=
  ∃ (Γ V : Type) (_ : Group Γ) (_ : MulAction Γ V) (M : Model Γ V),
    Infinite Γ ∧ Infinite V ∧ (∃ a b : Γ, a * b ≠ b * a) ∧
    ∃ (H : Subgroup Γ) (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (σ : URep H E) (η : ℝ) (t : Test H),
      H.Normal ∧ H.FiniteIndex ∧ 2 ≤ H.index ∧
      FiniteDimensional ℂ E ∧ Nontrivial E ∧ 0 < η ∧ η ≤ 1 ∧ Displacing σ η ∧
      t.θ < 1 ∧ t.fn ≠ 0 ∧ (∃ T : ℕ, 1 ≤ T ∧ 0 < M.mass T t.lift) ∧
      ∃ (L : Type) (size : L → ℝ) (good : L → Set Γ) (C₁ C₈ C₉ c₁₀ : ℝ),
        Supply M size good ∧ (∀ l, good l ≠ Set.univ) ∧ (∀ r : ℝ, ∃ l, r ≤ size l) ∧
        1 ≤ C₁ ∧ 1 ≤ C₈ ∧ 1 ≤ C₉ ∧ 0 < c₁₀ ∧
        (∃ (X : ℝ) (l : L) (H' : Subgroup Γ) (m : ℕ) (s : Fin m → Test H'),
          1 ≤ X ∧ 0 < m ∧ Admissible size C₁ C₈ C₉ c₁₀ X l H' m s ∧ Covers (good l) s) ∧
        ∀ X₁ : ℝ, ∃ (X : ℝ) (l : L) (H' : Subgroup Γ) (m : ℕ) (s : Fin m → Test H'),
          X₁ ≤ X ∧ 2 ≤ H'.index ∧ 0 < m ∧ Admissible size C₁ C₈ C₉ c₁₀ X l H' m s ∧
            ∀ i, (s i).lift.Nonempty

/-- The hypotheses of `WordStatement` hold jointly, on at least two factors and for a
nonzero representation. -/
def WordWitness : Prop :=
  ∃ (Φ : Type) (_ : Group Φ), Finite Φ ∧ IsSimpleGroup Φ ∧ (∃ a b : Φ, a * b ≠ b * a) ∧
    ∃ (J : Type) (_ : Fintype J) (K : Subgroup (J → MulAut Φ))
      (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (σ : URep K E),
      2 ≤ Fintype.card J ∧ (innerAut Φ J).range ≤ K ∧ FiniteDimensional ℂ E ∧ Nontrivial E ∧
      ∀ v : E, (∀ g : K, (g : J → MulAut Φ) ∈ (innerAut Φ J).range → σ g v = v) → v = 0

/-- The hypotheses of `TreeWalk` hold jointly on a product of two regular trees, for
an action with at least four orbits and nontrivial stabilizers. -/
def TreeWitness : Prop :=
  ∃ (V : Fin 2 → Type) (G : ∀ i, SimpleGraph (V i)) (q : Fin 2 → ℕ)
    (Γ : Type) (_ : Group Γ) (_ : MulAction Γ (∀ i, V i)),
    (∀ i, IsRegularTree (G i) (q i)) ∧
    (∀ (g : Γ) (x y : ∀ i, V i) i, (G i).dist ((g • x) i) ((g • y) i) = (G i).dist (x i) (y i)) ∧
    (∀ (g : Γ) (x : ∀ i, V i) i, Even ((G i).dist (x i) ((g • x) i))) ∧
    (∀ x : ∀ i, V i, Finite (MulAction.stabilizer Γ x)) ∧
    Finite (MulAction.orbitRel.Quotient Γ (∀ i, V i)) ∧
    4 ≤ Nat.card (MulAction.orbitRel.Quotient Γ (∀ i, V i)) ∧
    ∀ x : ∀ i, V i, 2 ≤ stabCard Γ x

/-- Sanity checks on the definitions. The group and the space of a model are countable.
For equivariant `Ψ` the squared norm `indNormSq` is the sum over the `H`-orbits of
`‖Ψ x‖² / |Stab_H x|`, and the one-step operator preserves equivariance. A nonzero
function on a finite group has an irreducible constituent. -/
def Sanity : Prop :=
  (∀ (Γ V : Type) [Group Γ] [MulAction Γ V] (M : Model Γ V),
    Countable Γ ∧ Countable V ∧
    ∀ (H : Subgroup Γ) [H.FiniteIndex],
      Finite (MulAction.orbitRel.Quotient H V) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (σ : URep H E) (Ψ : V → E),
        Equivariant σ Ψ →
        Equivariant σ (M.act Ψ) ∧
        M.indNormSq H Ψ = ∑ᶠ o : MulAction.orbitRel.Quotient H V,
          ‖Ψ o.out‖ ^ 2 / stabCard H o.out) ∧
  ∀ (Q : Type) [Group Q] [Fintype Q] (fn : Q → ℝ), fn ≠ 0 → ∃ U, IsConstituent fn U

end

end Crit
