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

public import QuaternionKernel.Iface.Weights
public import QuaternionKernel.Hyperbolic.Arch

/-!
# The geometry of the walk

`TreeSys Z` is the parity class `Tr₀` of the base vertex `o` in the product of the trees at
the places of `S`. The walk lives on `X = HArch Z.toAlg × Tr₀`, with the product of the
invariant measure and counting measure.
-/

@[expose] public section

open NumberField MeasureTheory
open QuaternionKernel.Hyperbolic

namespace QuaternionKernel

noncomputable section

/-! ## The hyperbolic factor -/

/-- The origin of `HArch Q`. -/
def hO (Q : Alg) : HArch Q := HInf.o

/-- Facts about `HArch Q` used in later modules. -/
structure HypApi (Q : Alg) : Prop where
  growth : ∀ w : Q.Inf, growth (ArchF (archB Q w)) = w.1.mult
  trace : ∀ (g : Q.G) (w : Q.Inf), ArchF.toC _ (tr2 (toGArch Q g w)) = w.1.embedding g.tr
  /-- Bounded displacement and bounded coordinates are equivalent. -/
  coord_le : ∀ (w : Q.Inf) (R : ℝ), ∃ M : ℝ, ∀ g : Q.G, HInf.d (hO Q) (g • hO Q) w ≤ R →
    w.1 g.val.re ≤ M ∧ w.1 g.val.imI ≤ M ∧ w.1 g.val.imJ ≤ M ∧ w.1 g.val.imK ≤ M
  disp_le : ∀ (w : Q.Inf) (M : ℝ), ∃ R : ℝ, ∀ g : Q.G,
    w.1 g.val.re ≤ M → w.1 g.val.imI ≤ M → w.1 g.val.imJ ≤ M → w.1 g.val.imK ≤ M →
      HInf.d (hO Q) (g • hO Q) w ≤ R
  /-- Coarse connectedness. -/
  chain : ∀ x y : HArch Q, Relation.ReflTransGen (fun a b : HArch Q => dist a b ≤ 1) x y
  /-- The flat of the centralizer of an element of large trace. -/
  flat : ∀ g : Q.G, (∀ w : Q.Inf, 2 < w.1 g.tr) →
    ∃ h : GArch Q, HInf.InFlatTorus h (toGArch Q g) ∧
      (∀ m : Q.G, m * g = g * m → HInf.InFlatTorus h (toGArch Q m)) ∧
      ∀ (w : Q.Inf) (τ : ℂ), τ ^ 2 - w.1.embedding g.tr * τ + 1 = 0 →
        |2 * Real.log ‖τ‖| = |HInf.lg h (toGArch Q g) w|

/-! ## The trees -/

/-- `b` is prime to every place of `S`. -/
def OffS (Z : Setup) (b : 𝓞 Z.k) : Prop := b ≠ 0 ∧ ∀ v ∈ Z.S, b ∉ v.asIdeal

/-- The parity class of the base vertex in the product of trees, with its kernel. -/
structure TreeSys (Z : Setup) where
  V : Type
  [act : MulAction Z.Gamma V]
  [count : Countable V]
  o : V
  /-- The distance in the tree at `i`. -/
  d : Z.Tv → V → V → ℕ
  d_even : ∀ i x y, Even (d i x y)
  d_self : ∀ i x, d i x x = 0
  d_comm : ∀ i x y, d i x y = d i y x
  d_tri : ∀ i x y z, d i x z ≤ d i x y + d i y z
  d_smul : ∀ i (g : Z.Gamma) x y, d i (g • x) (g • y) = d i x y
  ext_d : ∀ x y, (∀ i, d i x y = 0) → x = y
  /-- The vertices within `2n` of `x` in every tree. -/
  ball : ℕ → V → Finset V
  mem_ball : ∀ n x y, y ∈ ball n x ↔ ∀ i, d i x y ≤ 2 * n
  /-- Coarse connectedness. -/
  chain : ∃ n : ℕ, ∀ x y, Relation.ReflTransGen (fun a b => ∑ i, d i a b ≤ n) x y
  /-- The stabilizer of `o`. -/
  fix_iff : ∀ g : Z.Gamma, g • o = o ↔ (g : Z.G).val ∈ Z.O
  /-- Displacement from a denominator. -/
  d_le : ∀ (g : Z.Gamma) (i : Z.Tv) (s : Z.k) (a : ℕ), s ≠ 0 → s • (g : Z.G).val ∈ Z.O →
    ordv i.1 s ≤ a → d i o (g • o) ≤ 2 * a
  /-- Displacement from the trace. -/
  le_d : ∀ (g : Z.Gamma) (i : Z.Tv) (a : ℕ), (g : Z.G).tr ≠ 0 → ordv i.1 (g : Z.G).tr ≤ -a →
    2 * a ≤ d i o (g • o)
  /-- A denominator from bounded displacement. -/
  den : ∀ n : ℕ, ∃ s : 𝓞 Z.k, Supp (Z.S : Set (Place Z.k)) s ∧
    ∀ g : Z.Gamma, (∀ i, d i o (g • o) ≤ n) → s • (g : Z.G).val ∈ Z.O
  /-- The `t`-step kernel. -/
  W : ℕ → V → V → ℝ
  W_eq : ∀ t x y, W t x y = walkDens Z t fun i => d i x y / 2
  W_nonneg : ∀ t x y, 0 ≤ W t x y
  W_le_one : ∀ t x y, W t x y ≤ 1
  W_supp : ∀ t x y, W t x y ≠ 0 → y ∈ ball t x
  W_sum : ∀ t x, ∑ y ∈ ball t x, W t x y = 1
  W_add : ∀ s t x y, W (s + t) x y = ∑ z ∈ ball s x, W s x z * W t z y
  /-- A lower bound on the whole ball. -/
  W_ge : ∃ c : ℝ, 0 < c ∧ ∀ t x, ∀ y ∈ ball t x, c ^ t ≤ W t x y
  /-- The right ideal `L_x ⊆ O_S` of the vertex `x`, locally of the same size as `O`. -/
  lat : V → AddSubgroup Z.D
  lat_inS : ∀ x, ∀ y ∈ lat x, Z.InS y
  lat_nrd : ∀ x, ∀ y ∈ lat x, IsIntegral ℤ (nrd y)
  /-- `L_x` is generated at the places of `S` by one element `e` whose norm is a unit
  there: `L_x` contains every `y ∈ O_S` with `b y ∈ e O` for some `b` prime to `S`. -/
  lat_gen : ∀ x, ∃ e ∈ lat x, e ≠ 0 ∧ (∀ v ∈ Z.S, ordv v (nrd e) = 0) ∧
    ∀ y, Z.InS y → ∀ b : 𝓞 Z.k, OffS Z b → ∀ z ∈ Z.O, b • y = e * z → y ∈ lat x
  /-- If `g r ∈ L_x` for a fixed `r ≠ 0`, then `x` is close to `g o`. -/
  lat_near : ∀ r : Z.D, r ≠ 0 → ∃ n : ℕ, ∀ (g : Z.Gamma) x, (g : Z.G).val * r ∈ lat x →
    ∀ i, d i (g • o) x ≤ n

attribute [instance] TreeSys.act TreeSys.count

namespace TreeSys

variable {Z : Setup} (Tr : TreeSys Z)

instance : MeasurableSpace Tr.V := ⊤

instance : DiscreteMeasurableSpace Tr.V := ⟨fun _ => trivial⟩

/-- The sum of the tree distances. -/
def tot (x y : Tr.V) : ℕ := ∑ i, Tr.d i x y

/-- The space `X = HArch × Tr₀`. -/
abbrev X : Type := HArch Z.toAlg × Tr.V

instance actX : MulAction Z.Gamma Tr.X where
  smul g x := ((g : Z.G) • x.1, g • x.2)
  one_smul x := Prod.ext (one_smul Z.G x.1) (one_smul _ x.2)
  mul_smul g h x := Prod.ext (mul_smul (g : Z.G) h x.1) (mul_smul g h x.2)

/-- The base point. -/
def base : Tr.X := (hO Z.toAlg, Tr.o)

/-- The distance on `X`. -/
def dst (x y : Tr.X) : ℝ := dist x.1 y.1 + Tr.tot x.2 y.2

/-- The measure on `X`. -/
def ν : Measure Tr.X := (HInf.vol (archB Z.toAlg)).prod Measure.count

end TreeSys

/-! ## The lattice -/

/-- `Γ` acts properly and coboundedly on `X` and is finitely generated. -/
structure LatApi {Z : Setup} (Tr : TreeSys Z) : Prop where
  proper : ∀ R : ℝ, {g : Z.Gamma | Tr.dst Tr.base (g • Tr.base) ≤ R}.Finite
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Tr.X, ∃ g : Z.Gamma, Tr.dst (g • Tr.base) x ≤ C
  gens : ∃ F : Finset Z.Gamma, (1 : Z.Gamma) ∈ F ∧ Subgroup.closure (F : Set Z.Gamma) = ⊤
  /-- The orbit of `o` under the stabilizer of the tree vertex `o` is `ρ`-dense. -/
  dense : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ x : HArch Z.toAlg,
    ∃ g : Z.Gamma, g • Tr.o = Tr.o ∧ dist ((g : Z.G) • hO Z.toAlg) x ≤ ρ

/-! ## The kernel -/

/-- The product kernel on `X`. `P n` is the `(n+1)`-st power of the one-step kernel `P 0`,
and the kernel at time `T` is `P (T + 1)`. One step is bounded below on pairs within
`reach`, and the kernel at time `T` is bounded below on the windows of width `wid`. -/
structure KernSys {Z : Setup} (Tr : TreeSys Z) (reach wid : ℝ) extends WalkClock Z where
  P : ℕ → Tr.X → Tr.X → ℝ
  meas : Measurable (Function.uncurry (P 0))
  nonneg : ∀ n x y, 0 ≤ P n x y
  symm : ∀ n x y, P n x y = P n y x
  smul : ∀ n (g : Z.Gamma) x y, P n (g • x) (g • y) = P n x y
  int : ∀ x, Integrable (P 0 x) Tr.ν
  sum : ∀ x, ∫ y, P 0 x y ∂Tr.ν = 1
  bdd : ∃ C, ∀ x y, P 0 x y ≤ C
  range : ∃ R, ∀ x y, P 0 x y ≠ 0 → Tr.dst x y ≤ R
  succ : ∀ n x z, P (n + 1) x z = ∫ y, P n x y * P 0 y z ∂Tr.ν
  /-- Minorization. -/
  minor : ∃ c : ℝ, 0 < c ∧ ∀ x y, Tr.dst x y ≤ reach → c ≤ P 0 x y
  c₃ : ℝ
  c₃_pos : 0 < c₃
  /-- **Lemma 12** on the product. -/
  lower : ∀ T, T₀ ≤ T → ∀ (j : Z.Tv → ℕ) (x y : Tr.X), (∀ i, Tr.d i x.2 y.2 = 2 * j i) →
    (∀ w, (R w T : ℝ) ≤ HInf.d x.1 y.1 w ∧ HInf.d x.1 y.1 w ≤ R w T + wid) →
      c₃ * toWalkClock.dens T j ≤ P (T + 1) x y

/-- A product kernel exists for every range and every window width. -/
def KernFor {Z : Setup} (Tr : TreeSys Z) : Prop :=
  ∀ reach wid : ℝ, 0 ≤ wid → Nonempty (KernSys Tr reach wid)

/-! ## The assembled walk -/

/-- The assembled walk, as seen by Lemma 17. -/
structure WalkSys (Z : Setup) extends WalkData Z where
  decay : Criterion.Decay μ
  Tr : TreeSys Z
  K : ℕ → Tr.X → Tr.X → ℝ
  K_nonneg : ∀ T x y, 0 ≤ K T x y
  K_smul : ∀ T (g : Z.Gamma) x y, K T (g • x) (g • y) = K T x y
  μ_eq : ∀ T g, μ T g = K T Tr.base (g • Tr.base)
  ρ : ℝ
  ρ_nonneg : 0 ≤ ρ
  /-- The orbit of the base point is `ρ`-dense over the tree vertex `o`. -/
  dense : ∀ x : HArch Z.toAlg, ∃ g : Z.Gamma, (g • Tr.base).2 = Tr.o ∧
    ∀ w, HInf.d (g • Tr.base).1 x w ≤ ρ
  c₃ : ℝ
  c₃_pos : 0 < c₃
  lower : ∀ T, T₀ ≤ T → ∀ (j : Z.Tv → ℕ) (x : Tr.X) (g : Z.Gamma), x.2 = Tr.o →
    (∀ i, Tr.d i Tr.o (g • Tr.o) = 2 * j i) →
    (∀ w, (R w T : ℝ) ≤ HInf.d x.1 (g • x).1 w ∧ HInf.d x.1 (g • x).1 w ≤ R w T + 2 * ρ + 1) →
      c₃ * toWalkClock.dens T j ≤ K T x (g • x)

end

end QuaternionKernel
