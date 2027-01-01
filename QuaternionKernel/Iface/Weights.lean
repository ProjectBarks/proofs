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

public import QuaternionKernel.Iface.Local

/-!
# The walk as seen from Sections 7 and 8

`WalkData Z` is everything Proposition 19 sees of the walk: the weights `μ_T`, the windows
`R_w(T)` and the clock of the tree walk. Lemma 11 and Lemma 17 are stated here.
-/

@[expose] public section

open NumberField IsDedekindDomain

namespace QuaternionKernel

noncomputable section

/-! ## The tree walk -/

/-- The index set of the trees. -/
abbrev Setup.Tv (Z : Setup) : Type := {v // v ∈ Z.S}

/-- `q_i = Nm(p_i)`. -/
def treeQ (Z : Setup) (i : Z.Tv) : ℕ := resCard i.1

/-- `w_t(j)`. -/
def treeLaw (Z : Setup) (t : ℕ) (j : Z.Tv → ℕ) : ℝ := Crit.prodLaw (treeQ Z) t j

/-- `w_t(j) / n(j)`, the value of the `t`-step tree kernel at distances `2 j_i`. -/
def walkDens (Z : Setup) (t : ℕ) (j : Z.Tv → ℕ) : ℝ :=
  treeLaw Z t j / ∏ i : Z.Tv, (Crit.sphereSize (treeQ Z i) (j i) : ℝ)

/-- `ord_v(4)`. -/
def ord4 {k : Type} [Field k] [NumberField k] (v : Place k) : ℕ := (ordv v 4).toNat

/-- `(A) = ∏_i p_i ^ (j_i + ord_{p_i}(4))`. -/
def GenAt (Z : Setup) (j : Z.Tv → ℕ) (A : 𝓞 Z.k) : Prop :=
  Ideal.span {A} = ∏ i : Z.Tv, i.1.asIdeal ^ (j i + ord4 i.1)

/-- **Lemma 11.** For large `t` there are `j`, with `2 ≤ j_i ≤ t` and `q_i ^ j_i`
exponentially large, a generator `A`, and `w_t(j) ≥ c / (t+1)^{n_f}`. -/
def FarGen (Z : Setup) : Prop :=
  ∃ (c a : ℝ) (t₀ : ℕ), 0 < c ∧ 0 < a ∧ ∀ t : ℕ, t₀ ≤ t →
    ∃ (j : Z.Tv → ℕ) (A : 𝓞 Z.k), GenAt Z j A ∧
      c / ((t : ℝ) + 1) ^ Z.S.card ≤ treeLaw Z t j ∧
      ∀ i, 2 ≤ j i ∧ j i ≤ t ∧ a * (12 / 11 : ℝ) ^ t ≤ (treeQ Z i : ℝ) ^ j i

/-! ## Windows -/

/-- `om_T = ∏_w exp(-e_w R_w(T)) / T`. -/
def archOm (Q : Alg) (R : Q.Inf → ℕ → ℕ) (T : ℕ) : ℝ :=
  ∏ w : Q.Inf, Real.exp (-((w.1.mult : ℝ) * R w T)) / T

/-- Every root `τ` of `Z² - t Z + 1` has `|2 log ‖τ‖| ∈ [R, R + 1]`. -/
def InWin (R : ℝ) (t : ℂ) : Prop :=
  ∀ τ : ℂ, τ ^ 2 - t * τ + 1 = 0 →
    R ≤ |2 * Real.log ‖τ‖| ∧ |2 * Real.log ‖τ‖| ≤ R + 1

/-- The windows and the tree clock of a walk. -/
structure WalkClock (Z : Setup) where
  /-- The windows `R_w(T)`. -/
  R : Z.Inf → ℕ → ℕ
  /-- The number of tree steps at time `T`. -/
  clock : ℕ → ℕ
  a : ℕ
  le_clock : ∀ T, T ≤ clock T
  clock_le : ∀ T, clock T ≤ a * (T + 1)
  c₂ : ℝ
  C : ℝ
  T₀ : ℕ
  c₂_pos : 0 < c₂
  R_mem : ∀ T, T₀ ≤ T → ∀ w, c₂ * T ≤ R w T ∧ (R w T : ℝ) ≤ C * T

namespace WalkClock

variable {Z : Setup} (W : WalkClock Z)

/-- `(w_{clock T}(j) / n(j)) om_T`. -/
def dens (T : ℕ) (j : Z.Tv → ℕ) : ℝ := walkDens Z (W.clock T) j * archOm Z.toAlg W.R T

/-- The trace `t` lies in the window at every place of `Inf`. -/
def InWindow (T : ℕ) (t : Z.k) : Prop := ∀ w : Z.Inf, InWin (W.R w T) (w.1.embedding t)

end WalkClock

/-- The walk as seen by Proposition 19. -/
structure WalkData (Z : Setup) extends WalkClock Z where
  μ : ℕ → Z.Gamma → ℝ
  weights : Criterion.IsWeights μ

/-! ## Lemma 17 -/

/-- **Lemma 17.** For a member of the family in the window at time `T`, with `m₀ lev ∣ c`,
there is a finite set of elements of `Γ(lev)` of trace `tr t`, each commuting with an
element of trace `2x` for every deep unit `x + y√F`, whose mass is at least
`κ (w(j)/n(j)) om_T |Cl(L)| Reg_L`. -/
def OrbitalMass {Z : Setup} (B : Fixed Z) (W : WalkData Z) : Prop :=
  ∃ (κ : ℝ) (T₀ : ℕ), 0 < κ ∧ ∀ T : ℕ, T₀ ≤ T →
    ∀ (l : Z.Lev) (j : Z.Tv → ℕ) (A c z : 𝓞 Z.k),
      GenAt Z j A → (∀ i, 1 ≤ j i) → c ∈ Ideal.span {B.δ.m₀} * l.1 → B.Member A c z →
      W.InWindow T (famTr A c z) →
      ∀ (L : Type) [Field L] [NumberField L] [Algebra Z.k L], IsQuad (radF A c z : Z.k) L →
        ∃ E : Finset Z.Gamma,
          (∀ g ∈ E, g ∈ Z.cong l ∧ (g : Z.G).tr = famTr A c z ∧
            ∀ x y : Z.k, B.δ.DeepUnit (radF A c z) x y →
              ∃ g' : Z.Gamma, g' * g = g * g' ∧ (g' : Z.G).tr = 2 * x) ∧
          κ * W.dens T j * hR L ≤ ∑ g ∈ E, W.μ T g

end

end QuaternionKernel
