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

public import Fried.Algebra

/-! Shared vocabulary of the construction and the statements joining its parts. Section and
lemma numbers refer to `PROOF.md`. -/

@[expose] public section


namespace Fried.Full

open Finset Filter Topology

noncomputable section

/-! ### Data and matrices (§4.1) -/

/-- A datum (Definition 4.1): shifts `D ∋ 0, 1` and counts `n i j l ≥ 2` for `l ∈ D`. -/
structure Datum where
  D : Finset ℤ
  n : Bool → Bool → ℤ → ℕ
  zero_mem : (0 : ℤ) ∈ D
  one_mem : (1 : ℤ) ∈ D
  two_le : ∀ i j, ∀ l ∈ D, 2 ≤ n i j l

namespace Datum
variable (d : Datum) {K : Type} [Field K]

/-- `M(x)`. -/
def M (x : K) : Matrix Bool Bool K := Matrix.of fun i j => ∑ l ∈ d.D, (d.n i j l : K) * x ^ l
/-- `M*(x)`. -/
def Ms (x : K) : Matrix Bool Bool K := (d.M x⁻¹).transpose
/-- `H(x) = M M*`. -/
def H (x : K) : Matrix Bool Bool K := d.M x * d.Ms x
/-- The datum lies below `m`: every shift has absolute value less than `m`. -/
def Below (m : ℕ) : Prop := ∀ l ∈ d.D, |l| < (m : ℤ)

/-- Equation (1): `p` solves the datum at `(x, m)`. -/
def Solves (x : ℝ) (m : ℕ) (p : Bool → ℝ) : Prop :=
  (d.M x).mulVec p = (x ^ m + (x ^ m)⁻¹) • p ∧ (d.Ms x).mulVec p = (x ^ m + (x ^ m)⁻¹) • p

end Datum

/-! ### Roots and coordinates (§7–9) -/

/-- The roots of `χ` (Lemma 7.3). -/
structure Roots where
  Θ : Type
  [fin : Fintype Θ]
  [dec : DecidableEq Θ]
  b : Θ → ℂ
  inj : Function.Injective b
  μ : ℝ
  hμ : 1 < μ
  o : Θ
  ho : b o = μ
  iv : Θ → Θ
  hiv : ∀ θ, b (iv θ) = (b θ)⁻¹
  cj : Θ → Θ
  hcj : ∀ θ, b (cj θ) = starRingEnd ℂ (b θ)
  inside : ∀ θ, θ ≠ o → θ ≠ iv o → μ⁻¹ < ‖b θ‖ ∧ ‖b θ‖ < μ
  /-- The roots are algebraic units: every power is an integral combination of the first ones. -/
  basis : ∀ k : ℤ, ∃ c : ℕ → ℤ, ∀ θ, b θ ^ k = ∑ l ∈ Finset.range (Fintype.card Θ), (c l : ℂ) * b θ ^ l

attribute [instance] Roots.fin Roots.dec

/-- `Sym σ w`: `w` is compatible with conjugation. -/
def Sym {J : Type} (σ : J → J) (w : J → ℂ) : Prop := ∀ j, w (σ j) = starRingEnd ℂ (w j)

/-- A combination of vectors with real coefficients. -/
def rcomb {I J : Type} [Fintype I] (g : I → J → ℂ) (c : I → ℝ) : J → ℂ := ∑ i, (c i : ℂ) • g i

/-- A combination of vectors with complex coefficients. -/
def comb {I J : Type} [Fintype I] (g : I → J → ℂ) (c : I → ℂ) : J → ℂ := ∑ i, c i • g i

/-- A term `(i, j, l)`. -/
abbrev Term := Bool × Bool × ℤ

namespace Roots
variable (R : Roots)

abbrev E := R.Θ → ℂ
/-- Coordinates of `ℰ`: `((false, i), θ)` is `X_i(θ)`, `((true, j), θ)` is `Y_j(θ)`. -/
abbrev J := (Bool × Bool) × R.Θ
abbrev V := R.J → ℂ
/-- `I`: `(i, j, s, ε)` with `ε = true` for `+1`. -/
abbrev I := Bool × Bool × Fin (Fintype.card R.Θ) × Bool

def σ (j : R.J) : R.J := (j.1, R.cj j.2)
def pw (k : ℤ) : R.E := fun θ => R.b θ ^ k
/-- `𝒪 = ℤ[ξ]`. -/
def O : Subring R.E := Subring.closure (Set.range R.pw)
def ι (z : R.E) : R.E := fun θ => z (R.iv θ)
def X (Z : R.V) (i : Bool) : R.E := fun θ => Z ((false, i), θ)
def Y (Z : R.V) (j : Bool) : R.E := fun θ => Z ((true, j), θ)
def mk' (X Y : Bool → R.E) : R.V := fun j => if j.1.1 then Y j.1.2 j.2 else X j.1.2 j.2

/-- `E_ij(z)`. -/
def gen (p : Bool → R.E) (i j : Bool) (z : R.E) : R.V :=
  R.mk' (fun r => if r = i then z * p j else 0) (fun r => if r = j then R.ι z * p i else 0)
/-- The generator `E_ij(ξ^l)` of the term `c = (i, j, l)`. -/
def G (p : Bool → R.E) (c : Term) : R.V := R.gen p c.1 c.2.1 (R.pw c.2.2)
/-- The target `(ξ^m + ξ^{-m}) (p, p)`. -/
def T (p : Bool → R.E) (m : ℕ) : R.V :=
  R.mk' (fun r => (R.pw m + R.pw (-m)) * p r) (fun r => (R.pw m + R.pw (-m)) * p r)
/-- Membership in `W(p)`. -/
def W (p : Bool → R.E) (Z : R.V) : Prop :=
  ∑ i, R.ι (p i) * R.X Z i = ∑ j, p j * R.ι (R.Y Z j)
/-- Every entry of `q` is nonzero at every root. -/
def Adm (q : Bool → R.E) : Prop := ∀ i θ, q i θ ≠ 0
/-- Both entries of `q` are compatible with conjugation. -/
def SymQ (q : Bool → R.E) : Prop := ∀ i, Sym R.cj (q i)

def onCircle (θ : R.Θ) : Prop := ‖R.b θ‖ = 1
open Classical in
/-- The factor `(θ♯)^{-t}`, or `1` on the circle. -/
def sc (t : ℕ) (θ : R.Θ) : ℂ :=
  if ‖R.b θ‖ = 1 then 1 else if 1 < ‖R.b θ‖ then (R.b θ ^ t)⁻¹ else R.b θ ^ t
/-- `ν 𝒩_t`. -/
def N (ν : ℝ) (t : ℕ) (Z : R.V) : R.V := fun j => (ν : ℂ) * R.sc t j.2 * Z j

/-- The term of index `τ` at scale `t`. -/
def term (t : ℕ) (τ : R.I) : Term :=
  (τ.1, τ.2.1, if τ.2.2.2 then (t : ℤ) - (τ.2.2.1 : ℕ) else -((t : ℤ) - (τ.2.2.1 : ℕ)))

/-- A point of the torus `Ω₁`, padded by `1` off the circle. -/
def Phase (ω : R.E) : Prop :=
  Sym R.cj ω ∧ ∀ θ, (R.onCircle θ → ‖ω θ‖ = 1) ∧ (¬ R.onCircle θ → ω θ = 1)
open Classical in
def phase (t : ℕ) : R.E := fun θ => if ‖R.b θ‖ = 1 then R.b θ ^ t else 1

open Classical in
/-- The coefficient of `E_ij` in the column `τ` of `L_{q,ω}`, as seen at `θ` on side `side`. -/
def coef (ω : R.E) (τ : R.I) (side : Bool) (θ : R.Θ) : ℂ :=
  let s : ℕ := τ.2.2.1
  let pos := τ.2.2.2
  if ‖R.b θ‖ = 1 then
    let φ := ω θ * (R.b θ ^ s)⁻¹
    if pos = !side then φ else φ⁻¹
  else if 1 < ‖R.b θ‖ then (if pos = !side then (R.b θ ^ s)⁻¹ else 0)
  else (if pos = side then R.b θ ^ s else 0)

/-- The columns of `L_{q,ω}`. -/
def L (q : Bool → R.E) (ω : R.E) (τ : R.I) : R.V :=
  R.mk' (fun r θ => if r = τ.1 then R.coef ω τ false θ * q τ.2.1 θ else 0)
    (fun r θ => if r = τ.2.1 then R.coef ω τ true θ * q τ.1 θ else 0)

/-- The columns of `L_t`. -/
def Lt (q : Bool → R.E) (t : ℕ) (τ : R.I) : R.V := R.N 1 t (R.G q (R.term t τ))

/-- `y_q`: the vector `(q, q)` at `μ` and `1/μ`, and zero at every other root. -/
def y (q : Bool → R.E) : R.V := fun j => if j.2 = R.o ∨ j.2 = R.iv R.o then q j.1.2 j.2 else 0

/-- What the lattice construction needs of `𝒪`. -/
structure Good : Prop where
  fin : ∀ B : ℝ, {f | f ∈ R.O ∧ ‖f‖ ≤ B}.Finite
  dense : ∀ f : R.E, Sym R.cj f → ∀ ε > 0, ∃ g ∈ R.O, ∃ k : ℕ, 0 < k ∧ ‖((k : ℂ))⁻¹ • g - f‖ < ε

end Roots

/-- Integral value of a combination of generators. -/
def val {Cl V : Type} [AddCommGroup V] (G : Cl → V) (f : Cl →₀ ℤ) : V := f.sum fun c k => k • G c
/-- `Z` lies in the lattice generated by the `G c`. -/
def Lat {Cl V : Type} [AddCommGroup V] (G : Cl → V) (Z : V) : Prop := ∃ f, val G f = Z

end

/-! ### Statements joining the parts of the proof -/

namespace Contract

/-- Lemmas 7.2–7.4: the roots attached to a bi-Perron number. -/
def BuildRoots : Prop := ∀ lam : ℝ, IsBiPerron lam → ∃ R : Roots, R.μ = mu lam ∧ R.Good

/-- Lemmas 8.1 and 8.2. -/
def Span : Prop := ∀ (R : Roots) (q : Bool → R.E), R.Adm q → R.SymQ q →
  (∃ C₁ β : ℝ, 1 < β ∧ ∀ t : ℕ, Fintype.card R.Θ ≤ t → ∀ τ, ‖R.Lt q t τ - R.L q (R.phase t) τ‖ ≤ C₁ / β ^ t) ∧
  (∀ t, R.Phase (R.phase t)) ∧ IsCompact {ω | R.Phase ω} ∧
  ∀ ω, R.Phase ω → (∀ τ, R.W q (R.L q ω τ) ∧ Sym R.σ (R.L q ω τ)) ∧
    ∀ Z, R.W q Z → ∃ c, comb (R.L q ω) c = Z

/-- Lemma 8.3 in uniform form. Near a system, systems of no larger rank have
uniformly bounded real solutions. -/
def Persist : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] (σ : J → J), Function.Involutive σ →
  ∀ g₀ : I → J → ℂ, (∀ i, Sym σ (g₀ i)) → ∃ κ > 0, ∃ ε > 0, ∀ g : I → J → ℂ,
    (∀ i, ‖g i - g₀ i‖ ≤ ε) → (∀ i, Sym σ (g i)) →
    Module.finrank ℂ (Submodule.span ℂ (Set.range g)) ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g₀)) →
    ∀ w ∈ Submodule.span ℂ (Set.range g), Sym σ w → ∃ c : I → ℝ, rcomb g c = w ∧ ‖c‖ ≤ κ * ‖w‖

/-- Lemma 8.4. -/
def Uniform : Prop := ∀ (R : Roots) (q : Bool → R.E), R.Adm q → R.SymQ q →
  ∃ (t₀ : ℕ) (κ ϱ : ℝ), 2 * Fintype.card R.Θ ≤ t₀ ∧ 0 < κ ∧ 0 ≤ ϱ ∧ ∀ t ≥ t₀,
    (∀ τ, ‖R.Lt q t τ‖ ≤ ϱ) ∧ ∀ Z, R.W q Z → Sym R.σ Z → ∃ c, rcomb (R.Lt q t) c = Z ∧ ‖c‖ ≤ κ * ‖Z‖

/-- Lemma 8.5. -/
def Choose : Prop := ∀ R : Roots, R.Good →
  ∃ (p : Bool → R.E) (ν δ : ℝ), (∀ i, p i ∈ R.O) ∧ 0 < ν ∧ 0 < δ ∧ R.Adm p ∧ (∀ i, 0 < (p i R.o).re) ∧
    ∀ ω, R.Phase ω → ∃ c : R.I → ℝ, (∀ τ, δ ≤ c τ) ∧
      rcomb (R.L (fun i => (ν : ℂ) • p i) ω) c = R.y (fun i => (ν : ℂ) • p i)

/-- §9 in abstract form. Solutions are needed only on the lattice, the top coefficients may
vary with `q`, and every used term of `C₀` and of the scales up to `q` gets a count of at
least `2`. -/
def Descent : Prop := ∀ (Cl I J V : Type) [Fintype I] [Fintype J] [AddCommGroup V]
  (G : Cl → V) (N : ℕ → V →+ (J → ℂ)) (col : ℕ → I → Cl) (μ κ B : ℝ),
  let L := fun t i => N t (G (col t i))
  1 ≤ μ → 0 < κ → 0 ≤ B →
  (∀ t Z, ‖N t Z‖ ≤ μ * ‖N (t + 1) Z‖) → (∀ t Z, ‖N (t + 1) Z‖ ≤ ‖N t Z‖) →
  (∀ t i, ‖L t i‖ ≤ B) →
  (∀ t Z, Lat G Z → ∃ c, rcomb (L t) c = N t Z ∧ ‖c‖ ≤ κ * ‖N t Z‖) →
  (∀ K : ℝ, {Z | Lat G Z ∧ ‖N 0 Z‖ ≤ K}.Finite) →
  ∀ (req : Finset Cl) (T' : Finset Cl → ℕ → V) (D' : Finset Cl → ℕ → ℝ) (δ : ℝ),
  (∀ C₀ q, Lat G (T' C₀ q)) → (∀ C₀ q, 0 < D' C₀ q) →
  (∀ C₀, Tendsto (fun q : ℕ => ((q : ℝ) + 1) / D' C₀ q) atTop (𝓝 0)) → 0 < δ →
  (∀ C₀, ∀ᶠ q in atTop, ∃ c : I → ℝ, (∀ i, δ ≤ c i) ∧ rcomb (L q) c = (((D' C₀ q)⁻¹ : ℝ) : ℂ) • N q (T' C₀ q)) →
  ∃ (C₀ : Finset Cl) (Q : ℕ), req ⊆ C₀ ∧ ∀ q ≥ Q, ∃ f : Cl →₀ ℤ, val G f = T' C₀ q ∧
    (∀ c ∈ C₀, 2 ≤ f c) ∧ (∀ t ≤ q, ∀ i, 2 ≤ f (col t i)) ∧
    ∀ c, f c ≠ 0 → c ∈ C₀ ∨ ∃ t ≤ q, ∃ i, col t i = c

/-- Proposition 9.3. -/
def Integral : Prop := ∀ R : Roots, R.Good →
  ∃ (d : Datum) (m : ℕ) (p : Bool → ℝ), d.Below m ∧ (∀ i, 0 < p i) ∧ d.Solves R.μ m p

/-- Theorem 7.1, the algebraic core: a datum for `mu lam`. -/
def Core : Prop := ∀ lam : ℝ, IsBiPerron lam →
  ∃ (d : Datum) (m : ℕ) (p : Bool → ℝ), d.Below m ∧ (∀ i, 0 < p i) ∧ d.Solves (mu lam) m p

end Contract

end Fried.Full
