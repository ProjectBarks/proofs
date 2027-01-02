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

public import SuperApproximation.Expansion.Machine

/-!
# Shared definitions and intermediate statements

The intermediate statements of the proof are propositions whose names end in `C`. Each is
proved in a later module.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open SuperApproximation
open scoped commutatorElement

noncomputable section

/-! ## Walks and word balls -/

/-- The endpoint of the word `w`. -/
def wordProd {G : Type*} [Group G] {Ω : Finset G} {n : ℕ} (w : Fin n → Ω) : G :=
  (List.ofFn fun i => (w i : G)).prod

open Classical in
/-- `μ_n(P)`: the probability that the product of `n` independent uniform elements of `Ω`
satisfies `P`. -/
def walk {G : Type*} [Group G] (Ω : Finset G) (n : ℕ) (P : G → Prop) : ℝ :=
  ((Finset.univ.filter fun w : Fin n → Ω => P (wordProd w)).card : ℝ) / (Ω.card : ℝ) ^ n

/-- `A^{≤C}`: products of at most `C` elements of `A ∪ A⁻¹`. -/
def ball {G : Type*} [Group G] (A : Set G) (C : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ C ∧ (∀ a ∈ l, a ∈ A ∨ a⁻¹ ∈ A) ∧ l.prod = g}

/-- The standing hypotheses of the theorem on `q₀` and `Ω`. -/
def Valid (q₀ : ℕ) {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) : Prop :=
  1 ≤ q₀ ∧ (∀ g ∈ Ω, InGL q₀ g) ∧ ∀ g ∈ Ω, g⁻¹ ∈ Ω

open Classical in
/-- `Ω` as a finite subset of the group it generates. -/
def gens {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) : Finset (gen Ω) :=
  Ω.attach.image fun s => ⟨s.1, Subgroup.subset_closure s.2⟩

/-- The positive moduli prime to `q₀`. -/
def moduli (q₀ : ℕ) : Set ℕ := {q | 0 < q ∧ q.Coprime q₀}

/-- `|π_q(A)|`. -/
def cardAt {d : ℕ} (q : ℕ) (A : Set (GL (Fin d) ℚ)) : ℝ := ((red q '' A).ncard : ℝ)

/-- `|π_q(Γ)|`. -/
def sizeAt {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) (q : ℕ) : ℝ := ((vertices Ω q).ncard : ℝ)

/-! ## The Bourgain–Gamburd machine -/

/-- Growth of heavy sets over the family `F` of moduli. -/
def Growth {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) (F : Set ℕ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ C N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
    ∀ n : ℕ, C * Real.log q ≤ n → ∀ A : Finset (GL (Fin d) ℚ),
      (∀ a ∈ A, a ∈ gen Ω ∧ a⁻¹ ∈ A) → (q : ℝ) ^ (-ε) ≤ walk Ω n (· ∈ A) →
        (q : ℝ) ^ (-τ) * sizeAt Ω q ≤ cardAt q (ball (A : Set (GL (Fin d) ℚ)) C)

/-- `f` is a function on `π_q(Γ)`, pulled back to `Γ`. -/
def OnLevel {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (q : ℕ) (f : gen Ω → ℝ) : Prop :=
  ∀ g h : gen Ω, red q (g : GL (Fin d) ℚ) = red q (h : GL (Fin d) ℚ) → f g = f h

/-- The value of a function of level `q` at the point `x` of `π_q(Γ)`. -/
def atLevel {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (q : ℕ) (f : gen Ω → ℝ)
    (x : Matrix (Fin d) (Fin d) (ZMod q)) : ℝ :=
  f (Classical.epsilon fun h : gen Ω => red q (h : GL (Fin d) ℚ) = x)

/-- The sum of `f` over the points of `π_q(Γ)` with the same image as `g` modulo `q'`. -/
def fiberSum {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (q q' : ℕ) (f : gen Ω → ℝ) (g : gen Ω) : ℝ :=
  ∑ᶠ x ∈ red q '' {h : GL (Fin d) ℚ | h ∈ gen Ω ∧ red q' h = red q' (g : GL (Fin d) ℚ)},
    atLevel q f x

/-- `f` is a new function of level `q`: orthogonal to the functions of every proper
divisor level. -/
def IsNew {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (q : ℕ) (f : gen Ω → ℝ) : Prop :=
  OnLevel q f ∧ ∀ q' ∈ q.properDivisors, ∀ g : gen Ω, fiberSum q q' f g = 0

/-- Every nonzero space of new functions of level `q` that is invariant under right
translation has dimension at least `m`. -/
def Mult {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) (q : ℕ) (m : ℝ) : Prop :=
  ∀ E : Submodule ℝ (gen Ω → ℝ), E ≠ ⊥ → (∀ f ∈ E, IsNew q f) →
    (∀ f ∈ E, ∀ s : gen Ω, (fun g => f (g * s)) ∈ E) → m ≤ Module.finrank ℝ E

/-- Uniform expansion of the Cayley graphs modulo the members of `F`. -/
def ExpandsOn {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) (F : Set ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q ∈ F, ∀ A : Finset (Matrix (Fin d) (Fin d) (ZMod q)),
    (A : Set _) ⊆ vertices Ω q → A.Nonempty → 2 * A.card ≤ (vertices Ω q).ncard →
      c * A.card ≤ (boundary (labels Ω q) A).ncard

/-- Growth and multiplicity give expansion over a divisor-closed family of moduli. -/
def MachineC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (F : Set ℕ), Valid q₀ Ω → F ⊆ moduli q₀ →
    (∀ q ∈ F, ∀ q', q' ∣ q → q' ∈ F) → Growth Ω F →
    (∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
      (q : ℝ) ^ κ ≤ sizeAt Ω q ∧ Mult Ω q (sizeAt Ω q ^ κ)) →
    ExpandsOn Ω F

/-! ## Reductions -/

/-- `⟨Ω'⟩` is a subgroup of finite index of `⟨Ω⟩`. -/
def FinIdx {d : ℕ} (Ω' Ω : Finset (GL (Fin d) ℚ)) : Prop :=
  gen Ω' ≤ gen Ω ∧ ((gen Ω').subgroupOf (gen Ω)).FiniteIndex

/-- Super-approximation passes up from a finite index subgroup; finite groups have it. -/
def TransferUpC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω →
    (Finite (gen Ω) → SuperApprox q₀ Ω) ∧
    ∀ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' → FinIdx Ω' Ω →
      SuperApprox q₀ Ω' → SuperApprox q₀ Ω

/-- Super-approximation passes down to finite index subgroups, and these are finitely
generated. -/
def TransferDownC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω →
    (∀ Δ : Subgroup (GL (Fin d) ℚ), Δ ≤ gen Ω → (Δ.subgroupOf (gen Ω)).FiniteIndex →
      ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ gen Ω' = Δ) ∧
    ∀ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' → FinIdx Ω' Ω →
      SuperApprox q₀ Ω → SuperApprox q₀ Ω'

/-! ## Zariski closures -/

/-- The inclusion `GL_d(ℚ) → GL_d(ℚ̄)`. -/
def toBar {d : ℕ} : GL (Fin d) ℚ →* GL (Fin d) Qbar :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ Qbar)

/-- The Zariski closure of `Γ` is connected and perfect. -/
def ConnPerfect {d : ℕ} (Γ : Subgroup (GL (Fin d) ℚ)) : Prop :=
  identityComponent (zariskiGroup Γ) = zariskiGroup Γ ∧ IsPerfect (zariskiGroup Γ)

/-- Basic structure of the Zariski closure of a group of rational matrices. -/
def ZariskiC : Prop :=
  ∀ (d : ℕ) (Γ : Subgroup (GL (Fin d) ℚ)), ∃ G H : Subgroup (GL (Fin d) Qbar),
    (G : Set (GL (Fin d) Qbar)) = zariskiGroup Γ ∧
    (H : Set (GL (Fin d) Qbar)) = identityComponent (zariskiGroup Γ) ∧
    H ≤ G ∧ zariskiClosure (H : Set (GL (Fin d) Qbar)) = H ∧
    ZariskiIrreducible (H : Set (GL (Fin d) Qbar)) ∧
    (∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) ∧
    (H.subgroupOf G).FiniteIndex ∧
    zariskiGroup (Γ ⊓ H.comap toBar) = H ∧
    (∀ Δ : Subgroup (GL (Fin d) ℚ), Δ ≤ Γ → (Δ.subgroupOf Γ).FiniteIndex →
      identityComponent (zariskiGroup Δ) = H) ∧
    (H = ⊥ ↔ Finite Γ)

/-- Necessity: super-approximation forces `G⁰` to be perfect. -/
def NecessityC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω → 1 ≤ d → Infinite (gen Ω) →
    SuperApprox q₀ Ω → IsPerfect (G0 Ω)

/-- Semisimple and absolutely almost simple identity components are perfect. -/
def SemisimplePerfectC : Prop :=
  ∀ (d : ℕ) (Ω : Finset (GL (Fin d) ℚ)),
    (IsSemisimple (G0 Ω) ∨ IsAbsAlmostSimple (G0 Ω)) → IsPerfect (G0 Ω)

/-! ## Escape -/

/-- The action of a rational matrix on a rational vector. -/
def act {r : ℕ} (g : GL (Fin r) ℚ) (v : Fin r → ℚ) : Fin r → ℚ :=
  (g : Matrix (Fin r) (Fin r) ℚ).mulVec v

/-- The image of a subspace under a rational matrix. -/
def actSub {r : ℕ} (g : GL (Fin r) ℚ) (W : Submodule ℚ (Fin r → ℚ)) :
    Submodule ℚ (Fin r → ℚ) :=
  W.map (Matrix.toLin' (g : Matrix (Fin r) (Fin r) ℚ))

/-- Uniform exponential escape from cosets of stabilizers of non-invariant subspaces, and
from points, in any representation whose image has connected perfect Zariski closure. -/
def EscapeC : Prop :=
  ∀ (d r : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (ρ : gen Ω →* GL (Fin r) ℚ),
    (∀ g ∈ Ω, g⁻¹ ∈ Ω) → ConnPerfect ρ.range →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (ρ.range ≠ ⊥ → ∀ x : GL (Fin r) ℚ, walk (gens Ω) n (fun g => ρ g = x) ≤ Real.exp (-c * n)) ∧
      ∀ W : Submodule ℚ (Fin r → ℚ), (∃ g, actSub (ρ g) W ≠ W) → ∀ x : gen Ω,
        walk (gens Ω) n (fun g => actSub (ρ g) W = actSub (ρ x) W) ≤ Real.exp (-c * n)

/-- Uniform exponential escape of an orbit from hyperplanes that do not contain it. -/
def HyperplaneC : Prop :=
  ∀ (d r : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (ρ : gen Ω →* GL (Fin r) ℚ) (v : Fin r → ℚ),
    (∀ g ∈ Ω, g⁻¹ ∈ Ω) → ConnPerfect ρ.range →
    ∃ C c : ℝ, 0 < c ∧ ∀ (n : ℕ) (l : Fin r → ℚ),
      (∃ g, l ⬝ᵥ act (ρ g) v ≠ 0) →
        walk (gens Ω) n (fun g => l ⬝ᵥ act (ρ g) v = 0) ≤ C * Real.exp (-c * n)

/-- `x ∈ m ℤ[1/q₀]`. -/
def DvdS (q₀ m : ℕ) (x : ℚ) : Prop := ∃ y : ℚ, InSInt q₀ y ∧ x = m * y

/-- The value of the integral linear form `l` at `ρ g v`. -/
def formAt {Γ : Type*} [Group Γ] {r : ℕ} (ρ : Γ →* GL (Fin r) ℚ) (v : Fin r → ℚ)
    (l : Fin r → ℤ) (g : Γ) : ℚ :=
  (fun i => (l i : ℚ)) ⬝ᵥ act (ρ g) v

/-- `l` is primitive modulo `m`. -/
def Primitive {r : ℕ} (m : ℕ) (l : Fin r → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → ∃ i, ¬ (p : ℤ) ∣ l i

/-- An `S`-integral orbit that spans `ℚ^r`. Affine forms on a representation are the case
of an orbit with a constant coordinate `1`. -/
def SpanningOrbit (q₀ : ℕ) {d r : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (ρ : gen Ω →* GL (Fin r) ℚ)
    (v : Fin r → ℚ) : Prop :=
  Valid q₀ Ω ∧ ConnPerfect ρ.range ∧ (∀ g, InGL q₀ (ρ g)) ∧ (∀ i, InSInt q₀ (v i)) ∧
    Submodule.span ℚ (Set.range fun g => act (ρ g) v) = ⊤

/-- Non-concentration modulo `m` on the zeros of a primitive linear form. -/
def NonConcC : Prop :=
  ∀ (q₀ d r : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (ρ : gen Ω →* GL (Fin r) ℚ) (v : Fin r → ℚ),
    SpanningOrbit q₀ ρ v →
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ m ∈ moduli q₀, ∀ l : Fin r → ℤ, Primitive m l →
      ∀ n : ℕ, C * Real.log (2 * m) ≤ n →
        walk (gens Ω) n (fun g => DvdS q₀ m (formAt ρ v l g)) ≤ C * (m : ℝ) ^ (-c)

/-- Selection over a set of primes. -/
def SelectionC : Prop :=
  ∀ (q₀ d r : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (ρ : gen Ω →* GL (Fin r) ℚ) (v : Fin r → ℚ),
    SpanningOrbit q₀ ρ v → ∀ ϑ : ℝ, 0 < ϑ →
    ∃ c : ℝ, 0 < c ∧ ∃ C N₀ : ℕ, ∀ q ∈ moduli q₀, N₀ ≤ q →
      ∀ (I : Finset ℕ) (e : ℕ → ℕ) (l : ℕ → Fin r → ℤ),
        (∀ p ∈ I, p.Prime ∧ p.Coprime q₀ ∧ Primitive p (l p)) →
        (∏ p ∈ I, p ^ e p) ≤ q →
        ∀ n : ℕ, C * Real.log q ≤ n →
          walk (gens Ω) n (fun g => ϑ * Real.log q <
            ∑ p ∈ I, (open Classical in
              if DvdS q₀ (p ^ e p) (formAt ρ v (l p) g) then e p * Real.log p else 0)) ≤
            (q : ℝ) ^ (-c)

/-! ## The `p`-adic exponential -/

/-- `d × d` matrices over `ℚ_p`. -/
abbrev PMat (p : ℕ) [Fact p.Prime] (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℚ_[p]

/-- `x ∈ p^a M_d(ℤ_p)`. -/
def Deep {p d : ℕ} [Fact p.Prime] (a : ℕ) (x : PMat p d) : Prop :=
  ∀ i j, ‖x i j‖ ≤ ((p : ℝ) ^ a)⁻¹

/-- The exponential series. -/
def pexp {p d : ℕ} [Fact p.Prime] (x : PMat p d) : PMat p d :=
  ∑' k : ℕ, ((k.factorial : ℚ_[p])⁻¹) • x ^ k

/-- The logarithm series at `g`. -/
def plog {p d : ℕ} [Fact p.Prime] (g : PMat p d) : PMat p d :=
  ∑' k : ℕ, (((-1 : ℚ_[p]) ^ k) / ((k : ℚ_[p]) + 1)) • (g - 1) ^ (k + 1)

/-- The exponential calculus in `M_d(ℤ_p)`, with a loss of `8`. -/
def ExpCalcC : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (a b : ℕ) (x y : PMat p d), 16 ≤ a → 16 ≤ b → Deep a x → Deep b y →
    Deep a (pexp x - 1) ∧ plog (pexp x) = x ∧
    Deep a (plog (1 + x)) ∧ pexp (plog (1 + x)) = 1 + x ∧
    pexp x * pexp (-x) = 1 ∧
    (∀ k : ℕ, pexp x ^ k = pexp ((k : ℚ_[p]) • x)) ∧
    Deep (min a b) (pexp x * pexp y - 1) ∧
    Deep (a + b - 8) (plog (pexp x * pexp y) - (x + y)) ∧
    Deep (a + b + min a b - 8)
      (plog (pexp x * pexp y * pexp (-x) * pexp (-y)) - (x * y - y * x)) ∧
    Deep (a + b - 8) (pexp x * pexp y * pexp (-x) * pexp (-y) - 1) ∧
    Deep (2 * a + b - 8) (pexp x * y * pexp (-x) - y - (x * y - y * x)) ∧
    ∀ j : ℕ, a ≤ j → Deep a y → (Deep j (pexp (-x) * pexp y - 1) ↔ Deep j (y - x))

/-- The value of a word at the exponentials of `x`; `false` marks an inverse letter. -/
def evalWord {p d N : ℕ} [Fact p.Prime] (W : List (Fin N × Bool)) (x : Fin N → PMat p d) :
    PMat p d :=
  (W.map fun t => if t.2 then pexp (x t.1) else pexp (-x t.1)).prod

/-- A word whose logarithm is a fixed multiple of the sum of the logarithms of its arguments. -/
def ExactSumC : Prop :=
  ∀ N k : ℕ, ∃ (W : List (Fin N × Bool)) (D a₀ : ℕ), 0 < D ∧
    ∀ (p d a : ℕ) [Fact p.Prime] (x : Fin N → PMat p d), a₀ ≤ a → (∀ i, Deep a (x i)) →
      Deep a (evalWord W x - 1) ∧
      Deep (k * a) (plog (evalWord W x) - (D : ℚ_[p]) • ∑ i, x i)

/-! ## Combinatorics in finite groups -/

/-- Every nonzero right-invariant space of mean-zero real functions has dimension ≥ `m`. -/
def Quasirandom (G : Type*) [Group G] [Fintype G] (m : ℝ) : Prop :=
  ∀ E : Submodule ℝ (G → ℝ), E ≠ ⊥ → (∀ f ∈ E, ∑ x, f x = 0) →
    (∀ f ∈ E, ∀ s : G, (fun g => f (g * s)) ∈ E) → m ≤ Module.finrank ℝ E

/-- `X Y Z = G`. -/
def TripleFull {G : Type*} [Group G] (X Y Z : Set G) : Prop :=
  ∀ g : G, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x * y * z = g

/-- Gowers' mixing lemma, with room in the constant. -/
def GowersC : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (m : ℝ), 0 < m → Quasirandom G m →
    ∀ X Y Z : Set G,
      8 * (Fintype.card G : ℝ) ^ 3 ≤ m * X.ncard * Y.ncard * Z.ncard → TripleFull X Y Z

/-- `[H : H ⊓ K] ≤ L`. -/
def AlmostLe {G : Type*} [Group G] (L : ℕ) (H K : Subgroup G) : Prop :=
  (K.subgroupOf H).index ≤ L

/-- A conjugation-invariant class of subgroups. -/
def ConjInv {G : Type*} [Group G] (𝒞 : Set (Subgroup G)) : Prop :=
  ∀ H ∈ 𝒞, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝒞

/-- The hypotheses of Varjú's multi-scale expansion. `cls 0 = {⊥}`; `top` are the extra classes. -/
structure VarjuHyp (G : Type) [Group G] [Fintype G] (L m : ℕ) (δ₀ : ℝ) : Prop where
  simple : IsSimpleGroup G
  nonabelian : ∃ g h : G, g * h ≠ h * g
  index : ∀ H : Subgroup G, H ≠ ⊤ → (Fintype.card G : ℝ) ^ (1 / (L : ℝ)) ≤ H.index
  mix : ∀ X Y Z : Set G,
    (Fintype.card G : ℝ) ^ (3 - 1 / (L : ℝ)) ≤ (X.ncard : ℝ) * Y.ncard * Z.ncard →
      TripleFull X Y Z
  prod : ∀ X : Set G, 1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) → Subgroup.closure X = ⊤ →
    min ((X.ncard : ℝ) ^ (1 + δ₀)) (Fintype.card G) ≤ (ball X 3).ncard
  hier : ∃ (cls : ℕ → Set (Subgroup G)) (t : ℕ) (top : Fin t → Set (Subgroup G)),
    cls 0 = {⊥} ∧ (t : ℝ) ≤ Real.log (Fintype.card G) ∧
    (∀ j ≤ m, ConjInv (cls j) ∧ ∀ H ∈ cls j, H ≠ ⊤ ∧ (0 < j → H ≠ ⊥)) ∧
    (∀ i, ConjInv (top i) ∧ ∀ H ∈ top i, H ≠ ⊤ ∧ H ≠ ⊥) ∧
    (∀ H : Subgroup G, H ≠ ⊤ → ∃ K, ((∃ j ≤ m, K ∈ cls j) ∨ ∃ i, K ∈ top i) ∧ AlmostLe L H K) ∧
    (∀ j ≤ m, ∀ H₁ ∈ cls j, ∀ H₂ ∈ cls j, H₁ ≠ H₂ →
      ∃ j' < j, ∃ K ∈ cls j', AlmostLe L (H₁ ⊓ H₂) K) ∧
    (∀ i, ∀ H₁ ∈ top i, ∀ H₂ ∈ top i, H₁ ≠ H₂ →
      ∃ j ≤ m, ∃ K ∈ cls j, AlmostLe L (H₁ ⊓ H₂) K)

/-- Varjú's multi-scale growth theorem for products of finite simple groups. -/
def VarjuC : Prop :=
  ∀ (L m : ℕ) (δ₀ ε : ℝ), 2 ≤ L → 0 < δ₀ → 0 < ε → ε < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ C M : ℕ, ∀ (n : ℕ) (G : Fin n → Type) [∀ i, Group (G i)]
      [∀ i, Fintype (G i)], (∀ i, M ≤ Fintype.card (G i) ∧ VarjuHyp (G i) L m δ₀) →
      ∀ X : Set (∀ i, G i), 1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) →
        (X.ncard : ℝ) < (Fintype.card (∀ i, G i) : ℝ) ^ (1 - ε) →
        (∀ (g : ∀ i, G i) (H : Subgroup (∀ i, G i)), H ≠ ⊤ →
          ({x ∈ X | g⁻¹ * x ∈ H}.ncard : ℝ) ≤
            (H.index : ℝ) ^ (-ε) * (Fintype.card (∀ i, G i) : ℝ) ^ δ * X.ncard) →
        (X.ncard : ℝ) ^ (1 + δ) ≤ (ball X C).ncard

/-! ## Sum-product -/

/-- `∑_{C₃} A^{C₂}`. -/
def sumProd {R : Type*} [CommRing R] (A : Set R) (C₂ C₃ : ℕ) : Set R :=
  {s | ∃ a : Fin C₃ → Fin C₂ → R, (∀ i j, a i j ∈ A) ∧ s = ∑ i, ∏ j, a i j}

/-! ## Growth over a family of kernels -/

/-- `r` is an exact divisor of `q`. -/
def ExactDvd (r q : ℕ) : Prop := r ∣ q ∧ r.Coprime (q / r)

section Kernels

variable {Γ : Type} [Group Γ]

/-- The number of cosets of `K` met by `A`. -/
def kcard (K : Subgroup Γ) (A : Set Γ) : ℝ :=
  (((QuotientGroup.mk : Γ → Γ ⧸ K) '' A).ncard : ℝ)

/-- `A` meets every coset of `K`. -/
def KCovers (K : Subgroup Γ) (A : Set Γ) : Prop := ∀ g : Γ, ∃ a ∈ A, a⁻¹ * g ∈ K

/-- `A` is finite, symmetric and has mass at least `q ^ (-ε)` under the walk of some length
`n ≥ C log q`. -/
def Heavy (Ω : Finset Γ) (q : ℕ) (ε : ℝ) (C : ℕ) (A : Finset Γ) : Prop :=
  (∀ a ∈ A, a⁻¹ ∈ A) ∧ ∃ n : ℕ, C * Real.log q ≤ n ∧ (q : ℝ) ^ (-ε) ≤ walk Ω n (· ∈ A)

/-- A family of congruence kernels over the moduli `F`. -/
structure KFam (F : Set ℕ) (K : ℕ → Subgroup Γ) (M : ℕ) : Prop where
  pos : ∀ q ∈ F, 0 < q
  dvd_mem : ∀ q ∈ F, ∀ r, r ∣ q → r ∈ F
  normal : ∀ q ∈ F, (K q).Normal
  fin : ∀ q ∈ F, (K q).FiniteIndex
  anti : ∀ q ∈ F, ∀ r, r ∣ q → K q ≤ K r
  crt : ∀ q ∈ F, ∀ r ∈ F, q.Coprime r → K q ⊓ K r ≤ K (q * r)
  size : ∀ q ∈ F, (K q).index ≤ q ^ M
  comm : ∀ p j : ℕ, p.Prime → 1 ≤ j → p ^ (2 * j) ∈ F →
    ∀ g ∈ K (p ^ j), ∀ h ∈ K (p ^ j), ⁅g, h⁆ ∈ K (p ^ (2 * j))

/-- Growth of heavy sets over a family of kernels. -/
def KGrowth (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ C N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
    ∀ A : Finset Γ, Heavy Ω q ε C A →
      (q : ℝ) ^ (-τ) * (K q).index ≤ kcard (K q) (ball (A : Set Γ) C)

/-- Exact filling on most of the part of `q` with exponents at most `L`, away
from the primes up to `p₀`. -/
def BoundedGrowth (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) (L : ℕ) : Prop :=
  ∀ (p₀ : ℕ) (η : ℝ), 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ C N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
    ∀ s : ℕ, ExactDvd s q → (∀ p ∈ s.primeFactors, s.factorization p ≤ L) →
    ∀ A : Finset Γ, Heavy Ω q β C A →
      ∃ s' : ℕ, ExactDvd s' s ∧ (∀ p ∈ s'.primeFactors, p₀ < p) ∧
        (s : ℝ) ≤ (q : ℝ) ^ η * s' ∧ KCovers (K s') (ball (A : Set Γ) C)

/-- Growth on the part of `q` with large exponents. -/
def DeepGrowth (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ C L₀ N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
    ∀ l : ℕ, ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
    ∀ A : Finset Γ, Heavy Ω q ε C A →
      (q : ℝ) ^ (-τ) * (K l).index ≤ kcard (K l) (ball (A : Set Γ) C)

/-- Products of at most `C` commutators of elements of `Y`. -/
def commProds (Y : Set Γ) (C : ℕ) : Set Γ :=
  {g | ∃ l : List Γ, l.length ≤ C ∧ (∀ c ∈ l, ∃ a ∈ Y, ∃ b ∈ Y, c = ⁅a, b⁆) ∧ l.prod = g}

/-- Bounded commutator width modulo numbers with exponents at most `L` and large prime
factors. -/
def CommWidth (F : Set ℕ) (K : ℕ → Subgroup Γ) (L : ℕ) : Prop :=
  ∃ C p₀ : ℕ, ∀ q ∈ F, (∀ p ∈ q.primeFactors, p₀ < p ∧ q.factorization p ≤ L) →
    KCovers (K q) (commProds Set.univ C)

/-- `π` presents `G` as the quotient of `Γ` by `K`. -/
def Presents {G : Type} [Group G] (K : Set Γ) (π : Γ →* G) : Prop :=
  Function.Surjective π ∧ ∀ g, π g = 1 ↔ g ∈ K

/-- New functions of level `q` on a quotient `G = Γ ⧸ K q`. -/
def KNew {G : Type} [Group G] [Fintype G] (K : ℕ → Subgroup Γ) (q : ℕ) (π : Γ →* G)
    (f : G → ℝ) : Prop :=
  ∑ x, f x = 0 ∧ ∀ r ∈ q.properDivisors, ∀ x : G,
    ∑ᶠ s ∈ π '' (K r : Set Γ), f (s * x) = 0

/-- Multiplicity bound over a family of kernels. -/
def KMult (F : Set ℕ) (K : ℕ → Subgroup Γ) (δ : ℝ) : Prop :=
  ∃ q₁ : ℕ, ∀ q ∈ F, q₁ ≤ q → ∀ (G : Type) [Group G] [Fintype G] (π : Γ →* G),
    Presents (K q) π → ∀ E : Submodule ℝ (G → ℝ), E ≠ ⊥ → (∀ f ∈ E, KNew K q π f) →
      (∀ f ∈ E, ∀ s : G, (fun g => f (g * s)) ∈ E) → (q : ℝ) ^ δ ≤ Module.finrank ℝ E

end Kernels

/-! ## Central polynomials -/

/-- The multilinear polynomial `∑_σ c σ X_{σ 1} ⋯ X_{σ s}`. -/
def mlEval {R : Type*} [Ring R] {s : ℕ} (c : Equiv.Perm (Fin s) → ℤ) (X : Fin s → R) : R :=
  ∑ σ : Equiv.Perm (Fin s), c σ • (List.ofFn fun i => X (σ i)).prod

/-- Existence of a multilinear central polynomial for `n × n` matrices. -/
def CentralC : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (s : ℕ) (c : Equiv.Perm (Fin s) → ℤ), 1 ≤ s ∧
    (∀ X : Fin s → Matrix (Fin n) (Fin n) ℚ, ∃ a : ℚ, mlEval c X = a • (1 : Matrix _ _ ℚ)) ∧
    ∃ X : Fin s → Matrix (Fin n) (Fin n) ℚ, mlEval c X ≠ 0

/-! ## The adjoint model -/

/-- Rational `D × D` matrices. -/
abbrev QMat (D : ℕ) : Type := Matrix (Fin D) (Fin D) ℚ

/-- Rational column vectors. -/
abbrev QVec (D : ℕ) : Type := Fin D → ℚ

/-- The matrix of a group element. -/
abbrev glMat {D : ℕ} (g : GL (Fin D) ℚ) : QMat D := (g : QMat D)

/-- `x` has integer entries. -/
def IntM {D : ℕ} (x : QMat D) : Prop := ∀ i j, (x i j).den = 1

/-- `x` has integer entries. -/
def IntV {D : ℕ} (x : QVec D) : Prop := ∀ i, (x i).den = 1

/-- A rational matrix read in `M_D(ℚ_p)`. -/
def toP (p : ℕ) [Fact p.Prime] {D : ℕ} (x : QMat D) : PMat p D := x.map fun a => (a : ℚ_[p])

/-- The reduction of a rational matrix modulo `q`. -/
def redM (q : ℕ) {D : ℕ} (x : QMat D) : Matrix (Fin D) (Fin D) (ZMod q) := x.map (ratMod q)

/-- The linear form `x ↦ ∑ l i j * x i j`. -/
def mform {D : ℕ} (l x : QMat D) : ℚ := ∑ i, ∑ j, l i j * x i j

/-- The Killing matrix of a bracket given by `ad`. -/
def killing {D : ℕ} (ad : QVec D →ₗ[ℚ] QMat D) : QMat D :=
  Matrix.of fun i j => (ad (Pi.single i 1) * ad (Pi.single j 1)).trace

/-- Products of exactly `R` operators `ad x`. -/
def adWords {D : ℕ} (ad : QVec D →ₗ[ℚ] QMat D) (R : ℕ) : Set (QMat D) :=
  {y | ∃ x : Fin R → QVec D, y = (List.ofFn fun i => ad (x i)).prod}

/-- The semisimple Lie algebra `𝔤 = ℚ^D` with bracket `[x, y] = ad x y`, its simple factors
with centroids `K i`, and the lattice `ℤ^D`. -/
structure LieModel where
  D : ℕ
  D_pos : 0 < D
  ad : QVec D →ₗ[ℚ] QMat D
  alt : ∀ x, (ad x).mulVec x = 0
  jacobi : ∀ x y, ad ((ad x).mulVec y) = ad x * ad y - ad y * ad x
  kill : (killing ad).det ≠ 0
  ad_int : ∀ x, IntV x → IntM (ad x)
  /-- The number of simple factors over `ℚ`. -/
  r : ℕ
  K : Fin r → Type
  [field : ∀ i, Field (K i)]
  [nf : ∀ i, NumberField (K i)]
  /-- The action of the centroid of the `i`-th factor; `sc i 1` is its idempotent. -/
  sc : ∀ i, K i →ₗ[ℚ] QMat D
  sc_mul : ∀ i a b, sc i (a * b) = sc i a * sc i b
  sc_ne : ∀ i, sc i 1 ≠ 0
  sc_orth : ∀ i j, i ≠ j → sc i 1 * sc j 1 = 0
  sc_sum : ∑ i, sc i 1 = 1
  sc_ad : ∀ i a x, sc i a * ad x = ad ((sc i a).mulVec x)
  sc_int : ∀ i (a : NumberField.RingOfIntegers (K i)), IntM (sc i a)
  /-- Products of `R` adjoint operators span the centralizer of the centroids. -/
  gen_ad : ∃ R : ℕ, 2 ≤ R ∧ ∀ y : QMat D, (∀ i a, y * sc i a = sc i a * y) →
    y ∈ Submodule.span ℚ (adWords ad R)

attribute [instance] LieModel.field LieModel.nf

namespace LieModel

variable (𝔤 : LieModel)

/-- The enveloping algebra `E = ∏ End_{K i}(𝔤_i)`. -/
def E : Set (QMat 𝔤.D) := {y | ∀ i a, y * 𝔤.sc i a = 𝔤.sc i a * y}

/-- The order `E ∩ M_D(ℤ)`. -/
def O : Set (QMat 𝔤.D) := {y | y ∈ 𝔤.E ∧ IntM y}

/-- `g` is an automorphism of `𝔤` commuting with the centroids. -/
def IsAut (g : QMat 𝔤.D) : Prop :=
  g ∈ 𝔤.E ∧ ∀ x, g * 𝔤.ad x = 𝔤.ad (g.mulVec x) * g

/-- The `ℚ_p`-span of `ad 𝔤`. -/
def adP (p : ℕ) [Fact p.Prime] : Submodule ℚ_[p] (PMat p 𝔤.D) :=
  Submodule.span ℚ_[p] (Set.range fun x => toP p (𝔤.ad x))

/-- The center of `E`. -/
def Z : Set (QMat 𝔤.D) := {y | ∃ a : ∀ i, 𝔤.K i, y = ∑ i, 𝔤.sc i (a i)}

/-- `e` reduces modulo `p` to a primitive idempotent of the center of `E`: a place above
`p`. -/
def IsPlace (p : ℕ) (e : QMat 𝔤.D) : Prop :=
  e ∈ 𝔤.Z ∧ IntM e ∧ redM p e * redM p e = redM p e ∧ redM p e ≠ 0 ∧
    ∀ f ∈ 𝔤.Z, IntM f → redM p f * redM p f = redM p f →
      redM p f * redM p e = 0 ∨ redM p f * redM p e = redM p e

/-- `l` is an integral linear form on `O`, primitive modulo `m`. -/
def PrimForm (m : ℕ) (l : QMat 𝔤.D) : Prop :=
  (∀ x ∈ 𝔤.O, (mform l x).den = 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ m → ∃ x ∈ 𝔤.O, ¬ (p : ℤ) ∣ (mform l x).num

/-- `ad x` modulo `p`. -/
def adMod (p : ℕ) (x : Fin 𝔤.D → ZMod p) : Matrix (Fin 𝔤.D) (Fin 𝔤.D) (ZMod p) :=
  ∑ i, x i • redM p (𝔤.ad (Pi.single i 1))

/-- `u` is an automorphism of `𝔤` modulo `p` commuting with the centroids. -/
def IsAutMod (p : ℕ) (u : Matrix (Fin 𝔤.D) (Fin 𝔤.D) (ZMod p)) : Prop :=
  (∀ i (a : NumberField.RingOfIntegers (𝔤.K i)), u * redM p (𝔤.sc i a) = redM p (𝔤.sc i a) * u) ∧
    ∀ x, u * 𝔤.adMod p x = 𝔤.adMod p (u.mulVec x) * u

/-- `G⁺(F_p)`: products of automorphisms modulo `p` of order dividing `p`. -/
def plusMod (p : ℕ) : Submonoid (Matrix (Fin 𝔤.D) (Fin 𝔤.D) (ZMod p)) :=
  Submonoid.closure {u | 𝔤.IsAutMod p u ∧ u ^ p = 1}

end LieModel

/-- The adjoint model of `⟨Ω⟩`: a representation by automorphisms of a semisimple Lie
algebra whose image is Zariski dense in the adjoint group. -/
structure Model (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)) where
  𝔤 : LieModel
  valid : Valid q₀ Ω
  ρ : gen Ω →* GL (Fin 𝔤.D) ℚ
  int : ∀ g, InGL q₀ (ρ g)
  aut : ∀ g, 𝔤.IsAut (glMat (ρ g))
  conn : ConnPerfect ρ.range
  span : ∀ y ∈ 𝔤.E, y ∈ Submodule.span ℚ (Set.range fun g => glMat (ρ g))
  span_sub : ∀ y ∈ 𝔤.E, y ∈ Submodule.span ℚ (Set.range fun g => glMat (ρ g) - 1)
  /-- For large `p` the image reduces into `G⁺(F_p)`. -/
  inner : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∀ g, red p (ρ g) ∈ 𝔤.plusMod p
  /-- Logarithms of deep elements lie in `ad 𝔤`. -/
  log_mem : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ g,
    Deep 16 (toP p (glMat (ρ g)) - 1) → plog (toP p (glMat (ρ g))) ∈ 𝔤.adP p
  /-- The congruence kernels of the model. -/
  ker : ℕ → Subgroup (gen Ω)
  mem_ker : ∀ q ∈ moduli q₀, ∀ g, g ∈ ker q ↔ red q (ρ g) = 1

namespace Model

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- The matrix `Ad g`. -/
abbrev A (g : gen Ω) : QMat M.𝔤.D := glMat (M.ρ g)

/-- Growth in the model. -/
def Grows : Prop := KGrowth (gens Ω) (moduli q₀) M.ker

/-- The elements acting trivially at the place `e` above `p`. -/
def placeKer (p : ℕ) (e : QMat M.𝔤.D) : Set (gen Ω) :=
  {g | (red p (M.ρ g) - 1) * redM p e = 0}

/-- `P` holds for every presentation of the reduction at every place above a large prime. -/
def AtPlaces (p₀ : ℕ) (P : ℕ → QMat M.𝔤.D → ∀ (G : Type) [Group G] [Fintype G],
    (gen Ω →* G) → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∀ e, M.𝔤.IsPlace p e →
    ∀ (G : Type) [Group G] [Fintype G] (π : gen Ω →* G), Presents (M.placeKer p e) π → P p e G π

end Model

/-- A statement about every model. -/
def ForModels (P : ∀ {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}, Model q₀ d Ω → Prop) : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (M : Model q₀ d Ω), P M

/-! ### Non-concentration in the model -/

/-- Non-concentration for affine forms on `E`. -/
def AffNonConcC : Prop := ForModels fun {q₀ _ Ω} M =>
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ m ∈ moduli q₀, ∀ (l : QMat M.𝔤.D) (b : ℤ), M.𝔤.PrimForm m l →
    ∀ n : ℕ, C * Real.log (2 * m) ≤ n →
      walk (gens Ω) n (fun g => DvdS q₀ m (mform l (M.A g) - b)) ≤ C * (m : ℝ) ^ (-c)

/-- Selection over primes for affine forms on `E`. -/
def AffSelectionC : Prop := ForModels fun {q₀ _ Ω} M => ∀ ϑ : ℝ, 0 < ϑ →
  ∃ c : ℝ, 0 < c ∧ ∃ C N₀ : ℕ, ∀ q ∈ moduli q₀, N₀ ≤ q →
    ∀ (I : Finset ℕ) (e : ℕ → ℕ) (l : ℕ → QMat M.𝔤.D) (b : ℕ → ℤ),
      (∀ p ∈ I, p.Prime ∧ p.Coprime q₀ ∧ M.𝔤.PrimForm p (l p)) →
      (∏ p ∈ I, p ^ e p) ≤ q →
      ∀ n : ℕ, C * Real.log q ≤ n →
        walk (gens Ω) n (fun g => ϑ * Real.log q <
          ∑ p ∈ I, (open Classical in
            if DvdS q₀ (p ^ e p) (mform (l p) (M.A g) - b p) then e p * Real.log p else 0)) ≤
          (q : ℝ) ^ (-c)

/-! ### Openness and deep growth -/

/-- The closure of the image is open: for a fixed `c`, every `exp (ad x)` with `x` deep
enough is approximated, simultaneously at all primes dividing a modulus. -/
def OpenC : Prop := ForModels fun {q₀ _ Ω} M =>
  ∃ c : ℕ, 0 < c ∧ ∀ q ∈ moduli q₀, ∀ x : QVec M.𝔤.D, IntV x →
    (∀ p ∈ q.primeFactors, ∀ i, DvdS q₀ (p ^ (16 + c.factorization p)) (x i)) →
    ∃ g : gen Ω, ∀ (p : ℕ) [Fact p.Prime], p ∣ q →
      Deep (q.factorization p) (toP p (M.A g) - pexp (toP p (M.𝔤.ad x)))

/-- Growth at large exponents. -/
def DeepC : Prop := ForModels fun {q₀ _ Ω} M => DeepGrowth (gens Ω) (moduli q₀) M.ker

/-! ### Reductions modulo large primes -/

/-- Strong approximation modulo large primes. -/
structure Strong {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) (p₀ : ℕ) : Prop where
  /-- Each place gives a nonabelian simple group of order at least `p`. -/
  simple : M.AtPlaces p₀ fun p _ G _ _ _ =>
    IsSimpleGroup G ∧ (∃ g h : G, g * h ≠ h * g) ∧ p ≤ Fintype.card G
  /-- The places above `p` are independent. -/
  indep : ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∀ e, M.𝔤.IsPlace p e → ∀ g : gen Ω,
    ∃ h : gen Ω, h⁻¹ * g ∈ M.placeKer p e ∧
      ∀ f, M.𝔤.IsPlace p f → redM p f ≠ redM p e → h ∈ M.placeKer p f
  /-- On one fixed spanning orbit, a subgroup that lies in the zeros modulo `p` of no
  primitive form maps onto the reduction. -/
  span : ∃ (r : ℕ) (σ : gen Ω →* GL (Fin r) ℚ) (v : Fin r → ℚ), SpanningOrbit q₀ σ v ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∀ H : Subgroup (gen Ω),
      (∀ l : Fin r → ℤ, Primitive p l → ∃ g ∈ H, ¬ DvdS q₀ p (formAt σ v l g)) →
        KCovers (M.ker p) H
  /-- Distinct large primes are independent and share no simple factor. -/
  crt : ∀ q ∈ moduli q₀, ∀ r ∈ moduli q₀, q.Coprime r →
    (∀ p ∈ (q * r).primeFactors, p₀ < p) → M.ker q ⊔ M.ker r = ⊤
  no_common : ∀ p p' : ℕ, p.Prime → p'.Prime → p ≠ p' → ¬ p ∣ q₀ → ¬ p' ∣ q₀ →
    p₀ < p → p₀ < p' → ∀ N : Subgroup (gen Ω), N.Normal → M.ker p ⊔ M.ker p' ≤ N → N = ⊤

def StrongC : Prop := ForModels fun M => ∃ p₀, Strong M p₀

/-- Quasirandomness of the reductions at places, also for perfect central extensions of
bounded size. -/
def QuasiC : Prop := ForModels fun {q₀ _ Ω} M =>
  ∃ κ : ℝ, 0 < κ ∧ ∀ B : ℕ, ∃ p₀ : ℕ,
    ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    ∀ (G : Type) [Group G] [Fintype G] (π : gen Ω →* G) (N : Subgroup (gen Ω)),
      Function.Surjective π → commutator G = ⊤ → M.ker p ≤ N →
      (N.map π) ≤ Subgroup.center G → Nat.card (N.map π) ≤ B →
      Quasirandom G ((p : ℝ) ^ κ)

/-- The product theorem at places. -/
def ProductC : Prop := ForModels fun M =>
  ∃ (δ₀ : ℝ) (p₀ : ℕ), 0 < δ₀ ∧ M.AtPlaces p₀ fun _ _ G _ _ _ =>
    ∀ X : Set G, 1 ∈ X → (∀ x ∈ X, x⁻¹ ∈ X) → Subgroup.closure X = ⊤ →
      min ((X.ncard : ℝ) ^ (1 + δ₀)) (Fintype.card G) ≤ (ball X 3).ncard

/-- The hierarchy clause of `VarjuHyp`. -/
def Hier (G : Type) [Group G] [Fintype G] (L m : ℕ) : Prop :=
  ∃ (cls : ℕ → Set (Subgroup G)) (t : ℕ) (top : Fin t → Set (Subgroup G)),
    cls 0 = {⊥} ∧ (t : ℝ) ≤ Real.log (Fintype.card G) ∧
    (∀ j ≤ m, ConjInv (cls j) ∧ ∀ H ∈ cls j, H ≠ ⊤ ∧ (0 < j → H ≠ ⊥)) ∧
    (∀ i, ConjInv (top i) ∧ ∀ H ∈ top i, H ≠ ⊤ ∧ H ≠ ⊥) ∧
    (∀ H : Subgroup G, H ≠ ⊤ → ∃ K, ((∃ j ≤ m, K ∈ cls j) ∨ ∃ i, K ∈ top i) ∧ AlmostLe L H K) ∧
    (∀ j ≤ m, ∀ H₁ ∈ cls j, ∀ H₂ ∈ cls j, H₁ ≠ H₂ →
      ∃ j' < j, ∃ K ∈ cls j', AlmostLe L (H₁ ⊓ H₂) K) ∧
    (∀ i, ∀ H₁ ∈ top i, ∀ H₂ ∈ top i, H₁ ≠ H₂ →
      ∃ j ≤ m, ∃ K ∈ cls j, AlmostLe L (H₁ ⊓ H₂) K)

/-- The subgroup hierarchy at places. -/
def HierC : Prop := ForModels fun M =>
  ∃ L m p₀ : ℕ, 2 ≤ L ∧ M.AtPlaces p₀ fun _ _ G _ _ _ => Hier G L m

/-- All hypotheses of Varjú's theorem hold at places. -/
def FactorsC : Prop := ForModels fun M =>
  ∃ (L m p₀ : ℕ) (δ₀ : ℝ), 2 ≤ L ∧ 0 < δ₀ ∧ M.AtPlaces p₀ fun _ _ G _ _ _ => VarjuHyp G L m δ₀

/-- Non-concentration on cosets of subgroups modulo square-free numbers. -/
def CosetsC : Prop := ForModels fun {q₀ _ Ω} M =>
  ∃ c : ℝ, 0 < c ∧ ∃ C p₀ : ℕ, ∀ q ∈ moduli q₀, Squarefree q →
    (∀ p ∈ q.primeFactors, p₀ < p) → ∀ H : Subgroup (gen Ω), M.ker q ≤ H → ∀ x : gen Ω,
    ∀ n : ℕ, C * Real.log (2 * q) ≤ n →
      walk (gens Ω) n (fun g => x⁻¹ * g ∈ H) ≤ (H.index : ℝ) ^ (-c)

/-- Growth modulo square-free numbers. -/
def SquareFreeC : Prop := ForModels fun {q₀ _ Ω} M => BoundedGrowth (gens Ω) (moduli q₀) M.ker 1

/-- For large `p` the layers of the congruence filtration are full and the reduction
`p² → p` has no section. -/
def LayersC : Prop := ForModels fun {q₀ _ Ω} M =>
  ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    (∀ j : ℕ, 1 ≤ j → ∀ x : QVec M.𝔤.D, IntV x →
      ∃ g ∈ M.ker (p ^ j), red (p ^ (j + 1)) (M.ρ g) = redM (p ^ (j + 1)) (1 + (p ^ j : ℚ) • M.𝔤.ad x)) ∧
    ∀ H : Subgroup (gen Ω), KCovers (M.ker p) H → KCovers (M.ker (p ^ 2)) H

/-- Bounded commutator width. -/
def CommWidthC : Prop := ForModels fun {q₀ _ _} M => ∀ L, CommWidth (moduli q₀) M.ker L

/-- Growth modulo numbers with bounded exponents. -/
def BoundedC : Prop := ForModels fun {q₀ _ Ω} M => ∀ L, BoundedGrowth (gens Ω) (moduli q₀) M.ker L

/-! ### Setup and return to the given embedding -/

/-- `g ≡ 1` modulo `q` in the given embedding. -/
def Orig {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (q : ℕ) (g : gen Ω) : Prop :=
  red q (g : GL (Fin d) ℚ) = 1

/-- The link between the model and the given embedding of a semisimple group. `J q` is the
kernel of the joint reduction modulo `q` in the model and modulo `q / gcd q c` in the given
embedding. -/
structure Linked {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) (c B : ℕ)
    (J : ℕ → Subgroup (gen Ω)) : Prop where
  c_mem : c ∈ moduli q₀
  fam : ∃ N, KFam (moduli q₀) J N
  mem : ∀ q ∈ moduli q₀, ∀ g, g ∈ J q ↔ g ∈ M.ker q ∧ Orig (q / q.gcd c) g
  /-- At the primes dividing `c` the group is deep and the model controls the embedding. -/
  small : ∀ p : ℕ, p.Prime → p ∣ c → (∀ g, g ∈ M.ker (p ^ 16)) ∧
    ∀ n g, g ∈ M.ker (p ^ n) → g ∈ J (p ^ n)
  /-- At the other primes the joint reduction is a perfect central extension of bounded
  kernel size, and the deeper layers agree. -/
  bound : ∀ p n : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c → (J (p ^ n)).relIndex (M.ker (p ^ n)) ≤ B
  central : ∀ p n : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c →
    ∀ g ∈ M.ker (p ^ n), ∀ h, ⁅g, h⁆ ∈ J (p ^ n)
  perfect : ∀ p n : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c →
    commutator (gen Ω) ⊔ M.ker (p ^ n) = ⊤ → commutator (gen Ω) ⊔ J (p ^ n) = ⊤
  agree : ∀ p n : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c → 1 ≤ n →
    J (p ^ n) ⊓ M.ker (p ^ (n + 1)) ≤ J (p ^ (n + 1))

/-- A group with infinite semisimple identity component has a finite index subgroup with a
linked adjoint model. -/
def SetupC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω → Infinite (gen Ω) →
    IsSemisimple (G0 Ω) →
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ FinIdx Ω' Ω ∧
      ∃ (M : Model q₀ d Ω') (c B : ℕ) (J : ℕ → Subgroup (gen Ω')), Linked M c B J

/-- The multiplicity bound for the joint reductions. -/
def MultC : Prop := ForModels fun {q₀ _ _} M => ∀ c B J, Linked M c B J →
  ∃ δ : ℝ, 0 < δ ∧ KMult (moduli q₀) J δ

/-- Growth in the model and multiplicity give super-approximation in the given embedding. -/
def LiftC : Prop := ForModels fun {q₀ _ Ω} M => ∀ c B J, Linked M c B J →
  ∀ δ : ℝ, 0 < δ → KMult (moduli q₀) J δ → M.Grows → SuperApprox q₀ Ω

end

end Shared

/-! ## The ladder with doubling of depths

`KFam.comm` only reaches even exponents. The ladder needs commutators of elements of
`K (p ^ j)` to lie in `K (p ^ k)` for every `k ≤ 2 j`. `LadderC'` therefore
assumes `KComm`. -/

namespace Shared

open SuperApproximation
open scoped commutatorElement

/-- Commutators double the depth, up to any exponent `k ≤ 2 j`. -/
def KComm {Γ : Type} [Group Γ] (F : Set ℕ) (K : ℕ → Subgroup Γ) : Prop :=
  ∀ p j k : ℕ, p.Prime → 1 ≤ j → k ≤ 2 * j → p ^ k ∈ F →
    ∀ g ∈ K (p ^ j), ∀ h ∈ K (p ^ j), ⁅g, h⁆ ∈ K (p ^ k)

/-- The ladder combining bounded and large exponents, given `KComm`. -/
def LadderC' : Prop :=
  ∀ (Γ : Type) [Group Γ] (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) (M : ℕ),
    (∀ g ∈ Ω, g⁻¹ ∈ Ω) → KFam F K M → KComm F K → (∀ L, BoundedGrowth Ω F K L) →
    (∀ L, CommWidth F K L) → DeepGrowth Ω F K → KGrowth Ω F K

end Shared

/-! ## No common quotients

`Strong.no_common` follows from `Strong.crt` and does not exclude diagonal subgroups.
`NoCommonC` excludes them. -/

namespace Shared

/-- Reductions modulo distinct large primes have no common nontrivial quotient: a subgroup
of the product mapping onto both factors is everything. -/
def NoCommonC : Prop := ForModels fun {q₀ _ Ω} M => ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime →
  p ≠ p' → ¬ p ∣ q₀ → ¬ p' ∣ q₀ → p₀ < p → p₀ < p' → ∀ H : Subgroup (SuperApproximation.gen Ω),
    M.ker p ⊓ M.ker p' ≤ H → H ⊔ M.ker p = ⊤ → H ⊔ M.ker p' = ⊤ → H = ⊤

end Shared

/-! ## Index of `G⁺` and a spanning test at places -/

namespace Shared

open SuperApproximation

/-- At each place there is a representation of bounded dimension such that a subgroup with
full span is everything. -/
def PlaceSpanC : Prop := ForModels fun M => ∃ r p₀ : ℕ, M.AtPlaces p₀ fun p _ G _ _ _ =>
  ∃ φ : G →* Matrix (Fin r) (Fin r) (ZMod p), ∀ H : Subgroup G,
    Submodule.span (ZMod p) (Set.range φ) ≤ Submodule.span (ZMod p) (φ '' H) → H = ⊤

end Shared

/-! ## Perfect groups -/

namespace Shared

open SuperApproximation
open scoped commutatorElement

noncomputable section

/-! ### Exact covers -/

section Covers

variable {Γ : Type} [Group Γ]

/-- `Y` meets every coset of `K` that meets `H`. -/
def CoversIn (H K : Subgroup Γ) (Y : Set Γ) : Prop := ∀ g ∈ H, ∃ y ∈ Y, y⁻¹ * g ∈ K

/-- An exact cover of a large congruence subgroup on most of `q`. -/
def CoverGrowth (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ C N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
    ∀ A : Finset Γ, Heavy Ω q ε C A →
      ∃ q' e : ℕ, ExactDvd q' q ∧ e ∣ q' ∧ (e : ℝ) * q ≤ (q : ℝ) ^ τ * q' ∧
        CoversIn (K e) (K q') (ball (A : Set Γ) C)

/-- Exact covers on the part of `q` with large exponents. -/
def DeepCover (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ C L₀ N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q →
    ∀ l : ℕ, ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
    ∀ A : Finset Γ, Heavy Ω q ε C A →
      ∃ l' e : ℕ, ExactDvd l' l ∧ e ∣ l' ∧ (e : ℝ) * l ≤ (q : ℝ) ^ τ * l' ∧
        CoversIn (K e) (K l') (ball (A : Set Γ) C)

end Covers

/-- The ladder combining bounded and large exponents for exact covers. -/
def CoverLadderC : Prop :=
  ∀ (Γ : Type) [Group Γ] (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) (M : ℕ),
    (∀ g ∈ Ω, g⁻¹ ∈ Ω) → KFam F K M → KComm F K → (∀ L, BoundedGrowth Ω F K L) →
    (∀ L, CommWidth F K L) → DeepCover Ω F K → CoverGrowth Ω F K

/-- Exact covers at large exponents. -/
def DeepCoverC : Prop := ForModels fun {q₀ _ Ω} M => DeepCover (gens Ω) (moduli q₀) M.ker

/-! ### The affine model -/

/-- The reduction of a rational vector modulo `q`. -/
def redV (q : ℕ) {n : ℕ} (x : QVec n) : Fin n → ZMod q := fun i => ratMod q (x i)

/-- `x ∈ m ℤ[1/q₀]^n`. -/
def DvdV (q₀ m : ℕ) {n : ℕ} (x : QVec n) : Prop := ∀ i, DvdS q₀ m (x i)

/-- The block matrix `[[1, 0], [v, s]]`, acting by `(1, x) ↦ (1, v + s x)`. -/
def affMat {n : ℕ} (s : QMat n) (v : QVec n) : QMat (n + 1) :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i => Fin.cases (v i) (fun j => s i j) j) i

/-- The Casimir operator of a representation `f` of `𝔤`. -/
def casimir (𝔤 : LieModel) {n : ℕ} (f : QVec 𝔤.D →ₗ[ℚ] QMat n) : QMat n :=
  ∑ i, ∑ j, (killing 𝔤.ad)⁻¹ i j • (f (Pi.single i 1) * f (Pi.single j 1))

/-- Products of exactly `R` operators `f x`. -/
def fWords {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (R : ℕ) : Set (QMat n) :=
  {y | ∃ x : Fin R → QVec D, y = (List.ofFn fun i => f (x i)).prod}

/-- The non-unital algebra generated by the image of `f`. -/
def envF {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n) : Submodule ℚ (QMat n) :=
  Submodule.span ℚ {y | ∃ R, 1 ≤ R ∧ y ∈ fWords f R}

/-- The extension of a linear map to `ℚ_p`. -/
def extP (p : ℕ) [Fact p.Prime] {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (x : Fin D → ℚ_[p]) :
    PMat p n :=
  ∑ i, x i • toP p (f (Pi.single i 1))

/-- The extension of a linear map modulo `q`. -/
def extMod (q : ℕ) {D n : ℕ} (f : QVec D →ₗ[ℚ] QMat n) (x : Fin D → ZMod q) :
    Matrix (Fin n) (Fin n) (ZMod q) :=
  ∑ i, x i • redM q (f (Pi.single i 1))

/-- A homomorphism `g ↦ (σ g, v g)` from `⟨Ω⟩` to `H ⋉ V`, `V = ℚ^n`, with Zariski dense
image, where `H` is the group of the adjoint model up to isogeny and `V^H = 0`. -/
structure AffModel (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)) extends Model q₀ d Ω where
  n : ℕ
  n_pos : 0 < n
  /-- The action of `𝔤` on `V`. -/
  f : QVec 𝔤.D →ₗ[ℚ] QMat n
  f_lie : ∀ x y, f ((𝔤.ad x).mulVec y) = f x * f y - f y * f x
  f_int : ∀ x, IntV x → IntM (f x)
  cas : (casimir 𝔤 f).det ≠ 0
  gen_f : ∃ R : ℕ, 1 ≤ R ∧ (1 : QMat n) ∈ envF f ∧ envF f ≤ Submodule.span ℚ (fWords f R)
  /-- The trace form is nondegenerate on `envF f`. -/
  trace : ∀ y ∈ envF f, (∀ z ∈ envF f, (y * z).trace = 0) → y = 0
  σ : gen Ω →* GL (Fin n) ℚ
  v : gen Ω → QVec n
  v_mul : ∀ g h, v (g * h) = v g + (glMat (σ g)).mulVec (v h)
  σ_int : ∀ g, InGL q₀ (σ g)
  v_int : ∀ g i, InSInt q₀ (v g i)
  σ_mem : ∀ g, glMat (σ g) ∈ envF f
  σ_f : ∀ g x, glMat (σ g) * f x = f ((glMat (ρ g)).mulVec x) * glMat (σ g)
  /-- The same homomorphism in block form. -/
  τ : gen Ω →* GL (Fin (n + 1)) ℚ
  τ_eq : ∀ g, glMat (τ g) = affMat (glMat (σ g)) (v g)
  τ_conn : ConnPerfect τ.range
  dense : ∀ y ∈ envF f, ∀ w : QVec n,
    (y, w) ∈ Submodule.span ℚ (Set.range fun g => (glMat (σ g) - 1, v g))
  /-- At deep elements `σ` integrates `f`. -/
  log_f : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ g,
    Deep 16 (toP p (glMat (ρ g)) - 1) → Deep 16 (toP p (glMat (σ g)) - 1) →
    ∃ x : Fin 𝔤.D → ℚ_[p], plog (toP p (glMat (ρ g))) = extP p 𝔤.ad x ∧
      plog (toP p (glMat (σ g))) = extP p f x
  /-- The congruence kernels of the Levi factor. -/
  kH : ℕ → Subgroup (gen Ω)
  mem_kH : ∀ q ∈ moduli q₀, ∀ g, g ∈ kH q ↔ g ∈ ker q ∧ red q (σ g) = 1
  /-- The congruence kernels of `H ⋉ V`. -/
  kA : ℕ → Subgroup (gen Ω)
  mem_kA : ∀ q ∈ moduli q₀, ∀ g, g ∈ kA q ↔ g ∈ kH q ∧ DvdV q₀ q (v g)
  /-- At the primes dividing `c` the group is deep. -/
  c : ℕ
  c_mem : c ∈ moduli q₀
  small : ∀ p : ℕ, p.Prime → p ∣ c → (∀ g, g ∈ kH (p ^ 16)) ∧
    ∀ j g, g ∈ ker (p ^ (j + c.factorization p)) → g ∈ kH (p ^ j)
  /-- At the other primes the Levi reduction is a perfect central extension of bounded
  kernel size of the adjoint reduction, and the deeper layers agree. -/
  B : ℕ
  bound : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c → (kH (p ^ j)).relIndex (ker (p ^ j)) ≤ B
  central : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c →
    ∀ g ∈ ker (p ^ j), ∀ h, ⁅g, h⁆ ∈ kH (p ^ j)
  perfect : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c →
    commutator (gen Ω) ⊔ ker (p ^ j) = ⊤ → commutator (gen Ω) ⊔ kH (p ^ j) = ⊤
  agree : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c → 1 ≤ j →
    kH (p ^ j) ⊓ ker (p ^ (j + 1)) ≤ kH (p ^ (j + 1))

/-- A statement about every affine model. -/
def ForAff (P : ∀ {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}, AffModel q₀ d Ω → Prop) : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (M : AffModel q₀ d Ω), P M

namespace AffModel

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- The matrix `σ g`. -/
abbrev S (g : gen Ω) : QMat M.n := glMat (M.σ g)

/-- The value of the linear form `(l, a)` at `(y, w)`. -/
def form {n : ℕ} (l : QMat n) (a : QVec n) (y : QMat n) (w : QVec n) : ℚ :=
  mform l y + a ⬝ᵥ w

/-- `(l, a)` is an integral linear form on the lattice of `envF f × V`, primitive modulo
`m`. -/
def PrimForm (m : ℕ) (l : QMat M.n) (a : QVec M.n) : Prop :=
  (∀ y ∈ envF M.f, IntM y → ∀ w, IntV w → (form l a y w).den = 1) ∧
    ∀ p : ℕ, p.Prime → p ∣ m → ∃ y ∈ envF M.f, IntM y ∧ ∃ w, IntV w ∧
      ¬ (p : ℤ) ∣ (form l a y w).num

/-- The value of `(l, a)` at `(σ g - 1, v g)`. -/
def formG (l : QMat M.n) (a : QVec M.n) (g : gen Ω) : ℚ := form l a (M.S g - 1) (M.v g)

/-- `g` is the vector `w` modulo `q`. -/
def IsVec (q : ℕ) (w : QVec M.n) (g : gen Ω) : Prop := g ∈ M.kH q ∧ DvdV q₀ q (M.v g - w)

end AffModel

/-! ### Intermediate statements for the affine model -/

/-- Non-concentration in `H ⋉ V`. -/
def VecNonConcC : Prop := ForAff fun {q₀ _ Ω} M =>
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ m ∈ moduli q₀, ∀ (l : QMat M.n) (a : QVec M.n) (b : ℤ),
    M.PrimForm m l a → ∀ n : ℕ, C * Real.log (2 * m) ≤ n →
      walk (gens Ω) n (fun g => DvdS q₀ m (M.formG l a g - b)) ≤ C * (m : ℝ) ^ (-c)

/-- Selection over primes for the forms of `VecNonConcC`. -/
def VecSelectionC : Prop := ForAff fun {q₀ _ Ω} M => ∀ ϑ : ℝ, 0 < ϑ →
  ∃ c : ℝ, 0 < c ∧ ∃ C N₀ : ℕ, ∀ q ∈ moduli q₀, N₀ ≤ q →
    ∀ (I : Finset ℕ) (e : ℕ → ℕ) (l : ℕ → QMat M.n) (a : ℕ → QVec M.n) (b : ℕ → ℤ),
      (∀ p ∈ I, p.Prime ∧ p.Coprime q₀ ∧ M.PrimForm p (l p) (a p)) →
      (∏ p ∈ I, p ^ e p) ≤ q →
      ∀ n : ℕ, C * Real.log q ≤ n →
        walk (gens Ω) n (fun g => ϑ * Real.log q <
          ∑ p ∈ I, (open Classical in
            if DvdS q₀ (p ^ e p) (M.formG (l p) (a p) g - b p) then e p * Real.log p else 0)) ≤
          (q : ℝ) ^ (-c)

/-- Modulo large primes, every cocycle of the Levi reduction with values in a quotient of
`V` is a coboundary. -/
def CocycleC : Prop := ForAff fun {q₀ _ Ω} M =>
  ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    ∀ N : Submodule (ZMod p) (Fin M.n → ZMod p),
      (∀ g, ∀ w ∈ N, (red p (M.σ g)).mulVec w ∈ N) →
      ∀ z : gen Ω → Fin M.n → ZMod p, (∀ g ∈ M.kH p, z g ∈ N) →
        (∀ g h, z (g * h) - (z g + (red p (M.σ g)).mulVec (z h)) ∈ N) →
        ∃ w, ∀ g, z g - (red p (M.σ g) - 1).mulVec w ∈ N

/-- Bounded commutator width in `H ⋉ V`. -/
def AffCommWidthC : Prop := ForAff fun {q₀ _ _} M => ∀ L, CommWidth (moduli q₀) M.kA L

/-- Growth in `H ⋉ V` modulo numbers with bounded exponents. -/
def AffBoundedC : Prop := ForAff fun {q₀ _ Ω} M => ∀ L, BoundedGrowth (gens Ω) (moduli q₀) M.kA L

/-- Exact covers at large exponents. -/
def AffDeepC : Prop := ForAff fun {q₀ _ Ω} M => DeepCover (gens Ω) (moduli q₀) M.kA

/-- A group with infinite perfect identity component has a finite index subgroup with
either a linked adjoint model or an affine model from which exact covers lift to
super-approximation in the given embedding. -/
def AffSetupC : Prop :=
  ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)), Valid q₀ Ω → Infinite (gen Ω) →
    IsPerfect (G0 Ω) →
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ FinIdx Ω' Ω ∧
      ((∃ (M : Model q₀ d Ω') (c B : ℕ) (J : ℕ → Subgroup (gen Ω')), Linked M c B J) ∨
        ∃ M : AffModel q₀ d Ω',
          CoverGrowth (gens Ω') (moduli q₀) M.kA → SuperApprox q₀ Ω')

end

end Shared

namespace Shared

open SuperApproximation

/-- The closure of the image in `H ⋉ V` is open, with one exponent `κ` at every prime. -/
def AffOpenC' : Prop := ForAff fun {q₀ _ Ω} M =>
  ∃ κ : ℕ, 16 ≤ κ ∧ ∀ q ∈ moduli q₀, ∀ (x : QVec M.𝔤.D) (w : QVec M.n), IntV x → IntV w →
    (∀ p ∈ q.primeFactors, DvdV q₀ (p ^ κ) x ∧ DvdV q₀ (p ^ κ) w) →
    ∃ g : gen Ω, DvdV q₀ q (M.v g - w) ∧ ∀ (p : ℕ) [Fact p.Prime], p ∣ q →
      Deep (q.factorization p) (toP p (M.A g) - pexp (toP p (M.𝔤.ad x))) ∧
      Deep (q.factorization p) (toP p (M.S g) - pexp (toP p (M.f x)))

end Shared

namespace Shared

open SuperApproximation

/-- A dense group of rational automorphisms has a finite index subgroup whose reductions
modulo large primes lie in `G⁺(F_p)`. -/
def InnerC : Prop := ∀ (q₀ d : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (𝔤 : LieModel)
  (ρ : gen Ω →* GL (Fin 𝔤.D) ℚ),
  Valid q₀ Ω → (∀ g, InGL q₀ (ρ g)) → (∀ g, 𝔤.IsAut (glMat (ρ g))) → ConnPerfect ρ.range →
  (∀ y ∈ 𝔤.E, y ∈ Submodule.span ℚ (Set.range fun g => glMat (ρ g) - 1)) →
  ∃ Δ : Subgroup (gen Ω), Δ.FiniteIndex ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    ∀ g ∈ Δ, red p (ρ g) ∈ 𝔤.plusMod p

end Shared
