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

public import Fried.Final.Basic

/-! Pseudometrics, pseudometrics dual to a class of functions, coarse comparison and the
comparison of growth rates under two nearby maps. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology

noncomputable section

/-- A pseudometric. -/
structure Gauge (X : Type) where
  d : X → X → ℝ
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

namespace Gauge
variable {X : Type} (G : Gauge X)

instance : CoeFun (Gauge X) fun _ => X → X → ℝ := ⟨d⟩

lemma nonneg (x y : X) : 0 ≤ G x y := by
  have := G.tri x y x; rw [G.self, G.comm y x] at this; linarith

lemma abs_sub_le (x y z : X) : |G x y - G x z| ≤ G y z := by
  rw [abs_sub_le_iff]
  constructor
  · have := G.tri x z y; rw [G.comm z y] at this; linarith
  · have := G.tri x y z; linarith

lemma tri4 (a b c e : X) : G a e ≤ G a b + G b c + G c e := by
  linarith [G.tri a b e, G.tri b c e]

/-- Pull back a gauge. -/
def comap {Y : Type} (f : Y → X) : Gauge Y :=
  ⟨fun x y => G (f x) (f y), fun _ => G.self _, fun _ _ => G.comm _ _, fun _ _ _ => G.tri _ _ _⟩

@[simp] lemma comap_apply {Y : Type} (f : Y → X) (x y : Y) : G.comap f x y = G (f x) (f y) := rfl

/-- The gauge `|φ x - φ y|`. -/
def ofFun (φ : X → ℝ) : Gauge X :=
  ⟨fun x y => |φ x - φ y|, by simp, fun _ _ => abs_sub_comm _ _, fun _ _ _ => _root_.abs_sub_le _ _ _⟩

@[simp] lemma ofFun_apply (φ : X → ℝ) (x y : X) : ofFun φ x y = |φ x - φ y| := rfl

end Gauge

/-! ### Dual gauges -/

section Dual
variable {X : Type}

/-- A class of real functions suited to define a dual gauge. -/
structure Adm (X : Type) where
  P : (X → ℝ) → Prop
  zero : P fun _ => 0
  neg : ∀ φ, P φ → P fun x => -φ x
  bdd : ∀ x y, ∃ C, ∀ φ, P φ → φ y - φ x ≤ C

namespace Adm
variable (A : Adm X)

def vals (x y : X) : Set ℝ := (fun φ => φ y - φ x) '' {φ | A.P φ}

lemma bddAbove (x y : X) : BddAbove (A.vals x y) := by
  obtain ⟨C, hC⟩ := A.bdd x y
  exact ⟨C, by rintro _ ⟨φ, hφ, rfl⟩; exact hC φ hφ⟩

lemma nonempty (x y : X) : (A.vals x y).Nonempty := ⟨_, _, A.zero, rfl⟩

def dist (x y : X) : ℝ := sSup (A.vals x y)

lemma le_dist {φ : X → ℝ} (h : A.P φ) (x y : X) : φ y - φ x ≤ A.dist x y :=
  le_csSup (A.bddAbove x y) ⟨φ, h, rfl⟩

lemma dist_le {x y : X} {C : ℝ} (h : ∀ φ, A.P φ → φ y - φ x ≤ C) : A.dist x y ≤ C :=
  csSup_le (A.nonempty x y) (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ)

lemma dist_comm_le (x y : X) : A.dist x y ≤ A.dist y x :=
  A.dist_le fun φ hφ => by have := A.le_dist (A.neg φ hφ) y x; linarith

/-- The largest gauge for which all admissible functions are `1`-Lipschitz. -/
def gauge : Gauge X where
  d := A.dist
  self x := le_antisymm (A.dist_le fun _ _ => by simp) (by simpa using A.le_dist A.zero x x)
  comm x y := le_antisymm (A.dist_comm_le x y) (A.dist_comm_le y x)
  tri x y z := A.dist_le fun φ hφ => by linarith [A.le_dist hφ x y, A.le_dist hφ y z]

@[simp] lemma gauge_apply (x y : X) : A.gauge x y = A.dist x y := rfl

lemma abs_le_dist {φ : X → ℝ} (h : A.P φ) (x y : X) : |φ y - φ x| ≤ A.dist x y := by
  rw [abs_sub_le_iff]
  refine ⟨A.le_dist h x y, ?_⟩
  exact (A.le_dist h y x).trans (A.dist_comm_le y x)

/-- A map pulling admissible functions back to `μ` times admissible functions stretches the
dual gauge by at most `μ`. -/
lemma dist_map_le {Y : Type} (B : Adm Y) (f : X → Y) {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ φ, B.P φ → A.P fun x => φ (f x) / μ) (x y : X) : B.dist (f x) (f y) ≤ μ * A.dist x y :=
  B.dist_le fun φ hφ => by
    have := A.le_dist (h φ hφ) x y
    rw [← sub_div, div_le_iff₀ hμ] at this
    linarith

/-- Coarse comparison: if `A` contains every function that is locally `1`-Lipschitz for its
gauge, and `D` is bounded on small balls of that gauge, then `D` is coarsely dominated. -/
theorem coarse_le (D : Gauge X) {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hloc : ∀ x y, A.dist x y < r → D x y ≤ M)
    (hA : ∀ φ : X → ℝ, (∀ x y, A.dist x y < r / 2 → φ y - φ x ≤ A.dist x y) → A.P φ)
    (a b : X) : D a b ≤ 4 * M / r * A.dist a b + M := by
  set K := 4 * M / r with hK
  have hK0 : 0 < K := by positivity
  have hKr : K * r = 4 * M := by rw [hK]; field_simp
  let G := A.gauge
  let ψ := D a
  have hψ : ∀ x y, A.dist x y < r → ψ y - ψ x ≤ M := fun x y h => by
    have := D.tri a x y; have := hloc x y h; simp only [ψ]; linarith
  let V : X → Set ℝ := fun y => (fun z => ψ z + K * A.dist z y) '' {z | A.dist z y < r}
  have hVne : ∀ y, (V y).Nonempty := fun y => ⟨_, y, by
    change G y y < r; rwa [G.self], rfl⟩
  have hVlow : ∀ y, ∀ v ∈ V y, ψ y - M ≤ v := by
    rintro y _ ⟨z, hz, rfl⟩
    have := hψ z y hz
    have : 0 ≤ K * A.dist z y := mul_nonneg hK0.le (G.nonneg z y)
    simp only; linarith
  have hVb : ∀ y, BddBelow (V y) := fun y => ⟨_, hVlow y⟩
  let φ : X → ℝ := fun y => sInf (V y)
  have hφle : ∀ z y, A.dist z y < r → φ y ≤ ψ z + K * A.dist z y := fun z y h =>
    csInf_le (hVb y) ⟨z, h, rfl⟩
  have hφ1 : ∀ y, φ y ≤ ψ y := fun y => by
    have := hφle y y (by change G y y < r; rwa [G.self])
    have e : A.dist y y = 0 := G.self y
    rwa [e, mul_zero, add_zero] at this
  have hφ2 : ∀ y, ψ y - M ≤ φ y := fun y => le_csInf (hVne y) (hVlow y)
  have hlip : ∀ x y, A.dist x y < r / 2 → φ y - φ x ≤ K * A.dist x y := by
    intro x y hxy
    have : φ y - K * A.dist x y ≤ φ x := by
      refine le_csInf (hVne x) ?_
      rintro _ ⟨z, hz, rfl⟩
      simp only
      have htri : A.dist z y ≤ A.dist z x + A.dist x y := G.tri z x y
      by_cases h : A.dist z y < r
      · have := hφle z y h
        nlinarith
      · have h1 := hφle x y (by linarith)
        have h2 := hψ z x hz
        have h3 : r / 2 ≤ A.dist z x := by linarith
        nlinarith
    linarith
  have hP : A.P fun y => φ y / K := hA _ fun x y hxy => by
    rw [← sub_div, div_le_iff₀ hK0]; linarith [hlip x y hxy]
  have := A.le_dist hP a b
  rw [← sub_div, div_le_iff₀ hK0] at this
  have ha : ψ a = 0 := D.self a
  have : ψ b = D a b := rfl
  linarith [hφ1 a, hφ2 b]

end Adm
end Dual

/-! ### Growth under two nearby maps -/

/-- If `F` stretches `dx` by at least `lam`, `G` stretches `D` by at most `ρ`, the maps are
uniformly close and `dx` is coarsely dominated by `D`, then `lam ≤ ρ`. -/
theorem le_of_gauges {X : Type} (dx D : Gauge X) (F G : X → X) {lam ρ K C : ℝ}
    (hlam : 0 < lam) (hρ : 1 < ρ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hF : ∀ x y, lam * dx x y ≤ dx (F x) (F y))
    (hG : ∀ x y, D (G x) (G y) ≤ ρ * D x y + K)
    (hFG : ∀ x, D (F x) (G x) ≤ K)
    (hD : ∀ x y, dx x y ≤ C * D x y + C)
    {x y : X} (hxy : 0 < dx x y) : lam ≤ ρ := by
  have hρ0 : 0 < ρ := by linarith
  set E := 2 * K / (ρ - 1) with hE
  have hE0 : 0 ≤ E := div_nonneg (by linarith) (by linarith)
  have hEe : ρ * E = E + 2 * K := by
    have : ρ - 1 ≠ 0 := by linarith
    rw [hE]; field_simp; ring
  have step : ∀ {a b a' b' : ℝ}, a' ≤ ρ * a + b' → b' ≤ 2 * K → a + E ≤ b → a' + E ≤ ρ * b := by
    intro a b a' b' h1 h2 h3
    nlinarith
  have disc : ∀ n z, D (F^[n] z) (G^[n] z) + E ≤ E * ρ ^ n := by
    intro n z
    induction n with
    | zero => simp [D.self]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := D.tri (F (F^[n] z)) (G (F^[n] z)) (G (G^[n] z))
      have h2 := hFG (F^[n] z)
      have h3 := hG (F^[n] z) (G^[n] z)
      have := step (a' := D (F (F^[n] z)) (G (G^[n] z))) (b' := 2 * K) (by linarith) le_rfl ih
      rw [pow_succ]; linarith
  have grow : ∀ n, D (G^[n] x) (G^[n] y) + E ≤ (D x y + E) * ρ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have := step (hG (G^[n] x) (G^[n] y)) (by linarith) ih
      rw [pow_succ]; linarith
  have low : ∀ n, lam ^ n * dx x y ≤ dx (F^[n] x) (F^[n] y) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      have := hF (F^[n] x) (F^[n] y)
      nlinarith
  refine le_of_pow_le_mul (K := C * (D x y + 3 * E) + C) hlam hρ0 hxy
    (Eventually.of_forall fun n => ?_)
  have h1 := hD (F^[n] x) (F^[n] y)
  have h2 := D.tri4 (F^[n] x) (G^[n] x) (G^[n] y) (F^[n] y)
  rw [D.comm (G^[n] y)] at h2
  have h3 : D (F^[n] x) (F^[n] y) ≤ (D x y + 3 * E) * ρ ^ n := by
    linarith [disc n x, disc n y, grow n]
  have h4 : 1 ≤ ρ ^ n := one_le_pow₀ hρ.le
  have h5 := mul_le_mul_of_nonneg_left h3 hC
  nlinarith [low n]

end
end Fried.Invariance
