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

public import FunctionFieldKernel.Iface.Local
public import FunctionFieldKernel.Iface.Density
public import FunctionFieldKernel.Iface.Count
public import FunctionFieldKernel.Iface.Weights
public import FunctionFieldKernel.Embed.Global

/-!
# Contracts

`Inputs.Contract` holds the contracts between the parts of the proof. The remaining
definitions are the contracts for Lemmas 3 and 6: `KernelCore.NoCentral` follows
Prasad–Rapinchuk, *Computation of the metaplectic kernel* (1996), §§1, 3 and Appendix B,
and `KernelCore.MovingSet` follows Prasad–Rapinchuk, *On the congruence kernel for simple
algebraic groups* (2015), §§2, 3, 5. Both rest on the semilocal congruence subgroup
property of Sury (1991).

A part proves its contract from the contracts it depends on, taken as hypotheses.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

open IsDedekindDomain Filter Topology

namespace Inputs

open KernelCore

noncomputable section

namespace Contract

/-- Orders and local models. -/
def Algebra : Prop :=
  Presentation ∧ (∀ Q : Alg, ExistsMaxOrder Q ∧ FiniteRam Q) ∧ ∀ Z : Setup, OrderApi Z

/-- The completion and the reduction to one finite place. -/
def Group : Prop :=
  ∀ Z : Setup, OrderApi Z →
    (Z.Reduced Z.S → StrongApprox Z → GroupApi Z) ∧
    (Z.InScope Z.S → (∀ S₀ ⊆ Z.S, Z.Reduced S₀ → StrongApprox (Z.withS S₀)) → Reduction Z)

/-- Strong approximation. -/
def Approx : Prop := ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → StrongApprox Z

/-- The witnesses. -/
def Witnesses : Prop := Approx → Witness

/-- Local-global principles for norms and the embedding theorem. -/
def Embed : Prop :=
  (∀ (k : Type) [Field k] [FFld k] [RatF k], KernelCore.Embed.NormApi k) ∧ ∀ Q : Alg, EmbedThm Q

/-- Infinitely many places in Frobenius classes, and criteria for local squares. -/
def Density : Prop :=
  ∀ (k : Type) [Field k] [FFld k] [RatF k], ManyNonsq k ∧ FrobInfinite k ∧ SqCriteria k

/-- Count of inequivalent embeddings. -/
def Orbits : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → EmbedThm Z.toAlg → ∃ δ : Defect Z, δ.Api

/-- Fixed data and detection of square classes. -/
def Squares : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → FiniteRam Z.toAlg → ManyNonsq Z.k → SqCriteria Z.k →
    ∀ δ : Defect Z, ∃ B : Fixed Z, B.δ = δ ∧ B.Api

/-- The count of clean pairs. -/
def Clean : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → SqCriteria Z.k →
    ∀ B : Fixed Z, B.Api → ∃ m, B.r < m ∧ B.CleanCount m

/-- The class number bound. -/
def Classes : Prop := ∀ (k : Type) [Field k] [FFld k] [RatF k], ClassBound k

/-- The walk on the product of trees and the orbital mass. -/
def Walk : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → SqCriteria Z.k →
    ∀ B : Fixed Z, B.δ.ManyOrbits → ∃ W : WalkData Z, OrbitalMass B W

/-- The supply of good elements. -/
def Mass : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → SqCriteria Z.k → ClassBound Z.k →
    ∀ B : Fixed Z, B.δ.Deepens → B.Api → ∀ m, B.r < m → B.CleanCount m →
      ∀ W : WalkData Z, OrbitalMass B W → ∀ Qv, B.AdmSet m Qv → SupplyFor W.M Qv

/-- The endgame: the congruence kernel is trivial. -/
def Endgame : Prop :=
  ∀ Z : Setup, Z.Reduced Z.S → OrderApi Z → GroupApi Z → SqCriteria Z.k → DetectApi Z →
    ∀ B : Fixed Z, ∀ m, B.r < m →
    ∀ (V : Type) [MulAction Z.Gamma V] (M : Crit.Model Z.Gamma V),
      (∀ Qv, B.AdmSet m Qv → SupplyFor M Qv) → ∀ X : Completion Z, X.C = ⊥

end Contract

/-- Background facts. -/
structure Bg (Z : Setup) : Prop where
  red : Z.Reduced Z.S
  ord : OrderApi Z
  grp : GroupApi Z
  loc : SqCriteria Z.k
  approx : StrongApprox Z
  emb : EmbedThm Z.toAlg
  norms : KernelCore.Embed.NormApi Z.k

/-! ## The semilocal congruence subgroup property -/

/-- `g` lies in `K_v(n)` for every `v ∈ V`. -/
def DeepOn (Z : Setup) (V : Finset (Place Z.k)) (n : ℕ) (g : Z.G) : Prop :=
  ∀ v ∈ V, Z.InK v n (Z.toLoc v g)

/-- Every homomorphism to `𝔽_q` from a `V`-adic congruence subgroup of `G(k)`, with
`Ram ⊆ V`, vanishes on a deeper one. -/
def SemiAb (Z : Setup) : Prop :=
  ∀ V : Finset (Place Z.k), (∀ v, Z.Ram v → v ∈ V) → ∀ (m q : ℕ), q.Prime →
    ∀ φ : Z.G → ZMod q,
      (∀ g h, DeepOn Z V m g → DeepOn Z V m h → φ (g * h) = φ g + φ h) →
      ∃ n : ℕ, ∀ g, DeepOn Z V n g → φ g = 0

/-- The congruence kernel is trivial when every split finite place is inverted. -/
def SemiFull (Z : Setup) : Prop := Z.CSPW {v | ¬ Z.Ram v}

/-- Contract of the semilocal part. -/
def Semi (Z : Setup) : Prop := SemiAb Z ∧ SemiFull Z

/-- **Margulis' endgame** (Platonov–Rapinchuk, Lemmas 9.11 and 9.13 and the end of §9.2),
stated inside an ambient group `H`.

`F` and `N ≤ F` are normal in `H`, `F/N` is finite and `K` is central in `H`. Assume that
modulo `K N` the squares of elements of `H` are exactly the elements of `F`, that `F/N` has
no character of prime order, that every element of `F/N` is conjugate in `F/N` to its
inverse, and that for every normal subgroup `C` of finite index containing `K` and `N` and
every `x`, some coset `x N` meets an abelian subgroup `L` with `H = L F C`. Then `F ≤ N`. -/
def MargulisCrit : Prop :=
  ∀ (H : Type) [Group H] (F N K : Subgroup H),
    F.Normal → N.Normal → N ≤ F → N.relIndex F ≠ 0 → K ≤ Subgroup.center H →
    (∀ x : H, ∃ f ∈ F, ∃ s ∈ K, x * x = f * s) →
    (∀ f ∈ F, ∃ (x : H), ∃ s ∈ K, ∃ n ∈ N, f = x * x * s * n) →
    (∀ q : ℕ, q.Prime → ∀ φ : H → ZMod q,
      (∀ g ∈ F, ∀ h ∈ F, φ (g * h) = φ g + φ h) → (∀ n ∈ N, φ n = 0) → ∀ g ∈ F, φ g = 0) →
    (∀ f ∈ F, ∃ g ∈ F, g * f * g⁻¹ * f ∈ N) →
    (∀ C : Subgroup H, C.Normal → C.FiniteIndex → K ≤ C → N ≤ C →
      ∀ x : H, ∃ L : Subgroup H, (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) ∧
        (∃ n ∈ N, x * n ∈ L) ∧ ∀ h : H, ∃ l ∈ L, ∃ f ∈ F, ∃ c ∈ C, h = l * f * c) →
    F ≤ N

/-! ## Quadratic algebras in coordinates -/

section Coords

variable {R : Type} [CommRing R]

/-- The product of `x.1 + x.2 √d` and `y.1 + y.2 √d`. -/
def qmul (d : R) (x y : R × R) : R × R := (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The norm of `x.1 + x.2 √d`. -/
def qnrd (d : R) (x : R × R) : R := x.1 ^ 2 - d * x.2 ^ 2

/-- The conjugate of `x.1 + x.2 √d`. -/
def qconj (x : R × R) : R × R := (x.1, -x.2)

/-- `x.1 + x.2 r` in a quaternion algebra. -/
def telt {a b : R} (r : Quat a b) (x : R × R) : Quat a b := algebraMap R (Quat a b) x.1 + x.2 • r

/-- `h = α g α⁻¹`. -/
def IsConj {a b : R} (α : Quat a b) (g h : SL1 a b) : Prop := h.val * α = α * g.val

end Coords

section Arith

variable {k : Type} [Field k] [FFld k]

/-- Coordinates read in `k_v`. -/
def qloc (v : Place k) (x : k × k) : Kv v × Kv v :=
  (algebraMap k (Kv v) x.1, algebraMap k (Kv v) x.2)

/-- Both coordinates of `x - 1` lie in `ϖ_v^n O_v`. -/
def QNear (v : Place k) (n : ℕ) (x : k × k) : Prop := OrdGe v n (x.1 - 1) ∧ OrdGe v n x.2

/-- `x` is a unit of `O_v[√d]`. -/
def QUnit (v : Place k) (d : k) (x : k × k) : Prop :=
  OrdGe v 0 x.1 ∧ OrdGe v 0 x.2 ∧ v.valuation k (qnrd d x) = 1

/-- Places at which the local theory of extensions by `𝔽_q` applies. The case `q = p` is
included. -/
def Good (_q : ℕ) (v : Place k) : Prop := OddRes v ∧ 5 ≤ resCard v

/-! ## Tame symbols -/

/-- A tame symbol with values in `𝔽_q`: a power of the tame Hilbert symbol. Values at `0`
carry no meaning. -/
structure TameSym (v : Place k) {q : ℕ} (c : Kv v → Kv v → ZMod q) : Prop where
  mul_left : ∀ x x' y, x ≠ 0 → x' ≠ 0 → y ≠ 0 → c (x * x') y = c x y + c x' y
  mul_right : ∀ x y y', x ≠ 0 → y ≠ 0 → y' ≠ 0 → c x (y * y') = c x y + c x y'
  skew : ∀ x y, x ≠ 0 → y ≠ 0 → c y x = -c x y
  steinberg : ∀ x y, x ≠ 0 → y ≠ 0 → x + y = 1 → c x y = 0
  units : ∀ x y, VUnit v x → VUnit v y → c x y = 0
  deep : ∀ x y, x ≠ 0 → VDeep v 1 (y - 1) → c x y = 0
  dvd : ¬ q ∣ resCard v - 1 → ∀ x y, x ≠ 0 → y ≠ 0 → c x y = 0

/-- The symbol vanishes. -/
def SymZero {v : Place k} {q : ℕ} (c : Kv v → Kv v → ZMod q) : Prop :=
  ∀ x y, x ≠ 0 → y ≠ 0 → c x y = 0

/-! ## Reciprocity on a quadratic torus -/

/-- A chosen square root of `d` in `k_v`. -/
def rootAt (v : Place k) (d : k) : Kv v :=
  Classical.epsilon fun s : Kv v => s * s = algebraMap k (Kv v) d

/-- The image of `x` under `√d ↦ rootAt v d`. -/
def evAt (v : Place k) (d : k) (x : k × k) : Kv v :=
  (qloc v x).1 + (qloc v x).2 * rootAt v d

open Classical in
/-- The local term `c(x / x̄, y)` at a place split in `k(√d)`, and `0` elsewhere. -/
def term {q : ℕ} (v : Place k) (d : k) (c : Kv v → Kv v → ZMod q) (x y : k × k) : ZMod q :=
  if LocSq v d then c (evAt v d x / evAt v d (qconj x)) (evAt v d y) else 0

/-- The place that absorbs the defect of the product formula: a finite place outside `B`
split in `k(√d)`. -/
def Sink (_q : ℕ) (d : k) (B : Finset (Place k)) : Option (Place k) → Prop
  | some v => v ∉ B ∧ LocSq v d
  | none => False

/-- The places at which terms are counted. -/
def Counted (B : Finset (Place k)) (s : Option (Place k)) (v : Place k) : Prop :=
  v ∉ B ∧ s ≠ some v

open Classical in
variable (k) in
/-- **Uniqueness of the product formula** (Prasad–Rapinchuk 1996, Appendix B). Let `c v`
be tame symbols at the counted places, all of which are good and have `d` as a unit. If
the terms sum to zero for all `x ≠ 0` and all `y` of norm one that are close to `1` on
`B`, then every counted symbol at a place split in `k(√d)` vanishes. -/
def TorusRecip : Prop :=
  ∀ q : ℕ, q.Prime → ∀ d : k, ¬ IsSquare d → ∀ (B : Finset (Place k)) (n : ℕ)
    (s : Option (Place k)) (c : ∀ v : Place k, Kv v → Kv v → ZMod q),
    Sink q d B s →
    (∀ v, Counted B s v → Good q v ∧ v.valuation k d = 1 ∧ TameSym v (c v)) →
    (∀ x y : k × k, qnrd d x ≠ 0 → qnrd d y = 1 → (∀ v ∈ B, QNear v n x ∧ QNear v n y) →
      ∀ T : Finset (Place k), (∀ v ∉ T, Counted B s v → QUnit v d x ∧ QUnit v d y) →
        ∑ v ∈ T, (if Counted B s v then term v d (c v) x y else 0) = 0) →
    ∀ v, Counted B s v → LocSq v d → SymZero (c v)

variable (k) in
/-- Contract of the reciprocity part. -/
def Recip : Prop := TorusRecip k

end Arith

/-! ## Local central extensions -/

/-- A central extension of a group `A` by `𝔽_q`, pulled back along `j : G →* A`, with a
subgroup `σ` splitting it over a subgroup of `G`. -/
structure Cover (G A : Type) [Group G] [Group A] (q : ℕ) where
  E : Type
  [grp : Group E]
  θ : E →* A
  j : G →* A
  j_inj : Function.Injective j
  ι : ZMod q → E
  ι_add : ∀ a b, ι (a + b) = ι a * ι b
  cen : ∀ a e, e * ι a = ι a * e
  ι_inj : Function.Injective ι
  θ_ι : ∀ a, θ (ι a) = 1
  ker : ∀ e, θ e = 1 → ∃ a, ι a = e
  surj : ∀ g, ∃ e, θ e = j g
  σ : Subgroup E
  σ_inj : ∀ a, ι a ∈ σ → a = 0

attribute [instance] Cover.grp

/-- The cocycle description of a cover of `G_v`.

`sec` is a set-theoretic section with cocycle `coc`. Conjugation by `α ∈ D_v^*` lifts to
an automorphism of the cover fixing the kernel, and `shift α g` compares the image of
`sec g` with `sec (α g α⁻¹)`.

Intended global use: on global elements `g` close to `1` at the bad places, let
`δ g = ι(g) sec(g)⁻¹`, so that `δ (g h) = δ g + δ h + ∑ coc_v g h`. For fixed `α`,
`g ↦ δ (α g α⁻¹) - δ g - ∑ shift_v α g` is a homomorphism, hence vanishes near `1` by
`SemiAb`. For `g` commuting with `α` this gives `∑ shift_v α g = 0`. -/
structure LocData (Z : Setup) (v : Place Z.k) {A : Type} [Group A] {q : ℕ}
    (C : Cover (Z.Gv v) A q) where
  sec : Z.Gv v → C.E
  sec_over : ∀ g, C.θ (sec g) = C.j g
  sec_mem : ∀ g, Z.InK v 0 g → sec g ∈ C.σ
  coc : Z.Gv v → Z.Gv v → ZMod q
  coc_eq : ∀ g h, sec g * sec h = C.ι (coc g h) * sec (g * h)
  shift : Z.Dv v → Z.Gv v → ZMod q
  /-- `shift α` trivializes the difference of `coc` and its conjugate by `α`. -/
  shift_coc : ∀ α g h g' h', nrd α ≠ 0 → IsConj α g g' → IsConj α h h' →
    coc g' h' + shift α g + shift α h = coc g h + shift α (g * h)
  shift_unit : ∀ α g, α ∈ Z.Ocomp v → VUnit v (nrd α) → Z.InK v 0 g → shift α g = 0
  sym : Kv v → Kv v → ZMod q
  tame : TameSym v sym
  /-- On a split torus the pairing is the tame symbol. -/
  split : ∀ (r : Z.Dv v) (s : Kv v) (x y : Kv v × Kv v) (g : Z.Gv v),
    r.re = 0 → s ≠ 0 → r * r = algebraMap (Kv v) (Z.Dv v) (s * s) →
    nrd (telt r x) ≠ 0 → g.val = telt r y →
    shift (telt r x) g = sym ((x.1 + x.2 * s) / (x.1 - x.2 * s)) (y.1 + y.2 * s)
  /-- On an unramified inert torus through `K_v` the pairing vanishes. -/
  inert : ∀ (r : Z.Dv v) (d : Kv v) (x y : Kv v × Kv v) (g : Z.Gv v),
    r ∈ Z.Ocomp v → VUnit v d → ¬ IsSquare d → r * r = algebraMap (Kv v) (Z.Dv v) d →
    nrd (telt r x) ≠ 0 → g.val = telt r y → shift (telt r x) g = 0
  /-- A vanishing symbol means that `sec` is a homomorphism. -/
  trivial : SymZero sym → ∀ g h, coc g h = 0

/-- Contract of the local part (Prasad–Rapinchuk 1996, 1.11–1.12 and §3). -/
def LocExt (Z : Setup) : Prop :=
  ∀ q : ℕ, q.Prime → ∀ v : Place Z.k, v ∉ Z.S → ¬ Z.Ram v → Good q v →
    ∀ (A : Type) [Group A] (C : Cover (Z.Gv v) A q),
      (∀ g, Z.InK v 0 g → ∃ e ∈ C.σ, C.θ e = C.j g) → Nonempty (LocData Z v C)

/-! ## Approximation in tori -/

/-- **Almost strong approximation in norm-one tori** (Prasad–Rapinchuk 2015, §5).
For a Frobenius class `F` and a finite set `P0` there are a finite set `V0` of odd split
places outside `P0 ∪ S` and an exponent `N` with the following property. In every torus
`k(r)^1` split on `V0`, the `N`-th power of any family of local elements on a finite set
`V` is approximated by a global element of the torus that is integral at every place
outside `V ∪ (F.places \ P0)`. -/
def TorusApprox (Z : Setup) : Prop :=
  ∀ (F : Frob Z.k) (P0 : Finset (Place Z.k)),
    ∃ (V0 : Finset (Place Z.k)) (N : ℕ), 0 < N ∧
      (∀ v ∈ V0, v ∉ P0 ∧ v ∉ Z.S ∧ ¬ Z.Ram v ∧ OddRes v) ∧
      ∀ (d : Z.k) (r : Z.D), ¬ IsSquare d → IsRoot Z.toAlg d r → (∀ v ∈ V0, LocSq v d) →
      ∀ (V : Finset (Place Z.k)) (n : ℕ) (t : ∀ v : Place Z.k, Z.Gv v),
        (∀ v ∈ V, (t v).val * Z.loc v r = Z.loc v r * (t v).val) →
        ∃ g : Z.G, g.val * r = r * g.val ∧
          (∀ v ∈ V, Z.InK v n ((t v ^ N)⁻¹ * Z.toLoc v g)) ∧
          ∀ v, v ∉ V → v ∉ F.places \ (P0 : Set (Place Z.k)) → Z.InK v 0 (Z.toLoc v g)

/-- If almost all places of a Frobenius class lie in `Z(C/N)`, then `C/N` is central
(Prasad–Rapinchuk 2015, Theorem B, read inside the completion for `S`). -/
def CentralOfZ (Z : Setup) : Prop :=
  ∀ (X : Completion Z) (N : Subgroup X.E), X.IsLayer N → ∀ (F : Frob Z.k)
    (W : Set (Place Z.k)), Z.Admits F W → (∀ v ∈ W, X.InZ N v) → X.Central N

/-- Contract of the semilocal part. -/
def Contract.Semilocal : Prop := ∀ Z : Setup, Bg Z → Inputs.Semi Z

/-- Contract of the local part. -/
def Contract.Local : Prop := ∀ Z : Setup, Bg Z → LocExt Z

/-- Contract of the reciprocity and torus part. -/
def Contract.Tori : Prop := ∀ Z : Setup, Bg Z → Recip Z.k ∧ TorusApprox Z

/-- Contract for Lemmas 3 and 6. -/
def Contract.Central : Prop :=
  ∀ Z : Setup, Bg Z → Semi Z → LocExt Z → Recip Z.k → TorusApprox Z →
    NoCentral Z ∧ CentralOfZ Z

end

end Inputs
