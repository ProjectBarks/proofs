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

public import QuaternionKernel.Criterion.Walk

/-!
# A friendlier front end

`Geom Γ X` is a measured space with a proper cobounded action and `Kern G` a bounded
symmetric invariant Markov kernel. From these and a finite generating set we build a `Space`
with its cutoff and minorization, and prove `Decay` for `k^{*(T+2)} (b, g • b)`.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset

noncomputable section

set_option linter.unusedSectionVars false

/-- A measured space with a proper cobounded action. -/
structure Geom (Γ X : Type) [Group Γ] [MulAction Γ X] [MeasurableSpace X] where
  ν : Measure X
  sfinite : SFinite ν
  smul_meas : ∀ g : Γ, Measurable fun x : X => g • x
  smul_pres : ∀ g : Γ, MeasurePreserving (fun x : X => g • x) ν ν
  d : X → X → ℝ
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  d_smul : ∀ (g : Γ) x y, d (g • x) (g • y) = d x y
  o : X
  proper : ∀ R : ℝ, {g : Γ | d o (g • o) ≤ R}.Finite
  /-- Covering radius. -/
  ρ : ℝ
  cover : ∀ x, ∃ g : Γ, d (g • o) x ≤ ρ
  ball_meas : MeasurableSet {x | d o x ≤ ρ}
  ball_pos : 0 < ν {x | d o x ≤ ρ}
  ball_fin : ν {x | d o x ≤ ρ} ≠ ⊤

/-- A bounded symmetric invariant Markov kernel of bounded range. -/
structure Kern {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X] (G : Geom Γ X) where
  k : X → X → ℝ
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ x y, 0 ≤ k x y
  symm : ∀ x y, k x y = k y x
  smul : ∀ (g : Γ) x y, k (g • x) (g • y) = k x y
  int : ∀ x, Integrable (k x) G.ν
  sum : ∀ x, ∫ y, k x y ∂G.ν = 1
  C : ℝ
  bdd : ∀ x y, k x y ≤ C
  R : ℝ
  range : ∀ x y, k x y ≠ 0 → G.d x y ≤ R

namespace Geom

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X] (G : Geom Γ X)

open Classical in
/-- Indicator of the covering ball. -/
def ind (x : X) : ℝ := if G.d G.o x ≤ G.ρ then 1 else 0

theorem ind_nonneg (x : X) : 0 ≤ G.ind x := by unfold ind; split_ifs <;> simp

theorem le_of_ind {x : X} (h : G.ind x ≠ 0) : G.d G.o x ≤ G.ρ := by
  unfold ind at h; split_ifs at h with h'; exacts [h', absurd rfl h]

theorem meas_ind : Measurable G.ind := by
  classical
  exact Measurable.ite G.ball_meas measurable_const measurable_const

/-- Group elements whose ball meets the covering ball. -/
def ov : Finset Γ := (G.proper (G.ρ + G.ρ)).toFinset

theorem mem_ov {g : Γ} {x : X} (hx : G.d G.o x ≤ G.ρ) (hg : G.ind (g⁻¹ • x) ≠ 0) : g ∈ G.ov := by
  have h := G.le_of_ind hg
  rw [← G.d_smul g, smul_inv_smul, G.d_comm] at h
  exact (G.proper _).mem_toFinset.2 ((G.d_tri _ x _).trans (add_le_add hx h))

/-- The number of translates of the ball containing `x`, valid on the ball. -/
def cnt (x : X) : ℝ := ∑ g ∈ G.ov, G.ind (g⁻¹ • x)

theorem cnt_eq {x : X} (hx : G.d G.o x ≤ G.ρ) : G.cnt x = ∑ᶠ g : Γ, G.ind (g⁻¹ • x) :=
  (finsum_eq_sum_of_support_subset _ fun _ hg => G.mem_ov hx hg).symm

theorem one_le_cnt {x : X} (hx : G.d G.o x ≤ G.ρ) : 1 ≤ G.cnt x := by
  have h1 : G.ind ((1 : Γ)⁻¹ • x) = 1 := by simp [ind, hx]
  rw [← h1]
  exact single_le_sum (f := fun g : Γ => G.ind (g⁻¹ • x)) (fun _ _ => G.ind_nonneg _)
    (G.mem_ov hx (by rw [h1]; exact one_ne_zero))

/-- The cutoff. -/
def χ (x : X) : ℝ := G.ind x / G.cnt x

theorem χ_nonneg (x : X) : 0 ≤ G.χ x :=
  div_nonneg (G.ind_nonneg x) (sum_nonneg fun _ _ => G.ind_nonneg _)

theorem le_of_χ {x : X} (h : G.χ x ≠ 0) : G.d G.o x ≤ G.ρ :=
  G.le_of_ind fun h0 => h (by simp [χ, h0])

theorem χ_le_one (x : X) : G.χ x ≤ 1 := by
  by_cases hx : G.d G.o x ≤ G.ρ
  · rw [χ, div_le_one (one_pos.trans_le (G.one_le_cnt hx))]
    simpa [ind, hx] using G.one_le_cnt hx
  · simp [χ, ind, hx]

theorem meas_χ : Measurable G.χ :=
  G.meas_ind.div (Finset.measurable_sum _ fun g _ => G.meas_ind.comp (G.smul_meas g⁻¹))

theorem χ_sum (x : X) : ∑ᶠ g : Γ, G.χ (g⁻¹ • x) = 1 := by
  obtain ⟨g₀, h₀⟩ := G.cover x
  have hx₀ : G.d G.o (g₀⁻¹ • x) ≤ G.ρ := by rwa [← G.d_smul g₀, smul_inv_smul]
  set N := ∑ᶠ g : Γ, G.ind (g⁻¹ • x)
  have hN : ∀ h : Γ, ∑ᶠ g : Γ, G.ind (g⁻¹ • h⁻¹ • x) = N := fun h => by
    refine (finsum_eq_of_bijective (h * ·) (Group.mulLeft_bijective h) fun g => ?_)
    simp [mul_smul]
  have hN1 : 1 ≤ N := by rw [← hN g₀, ← G.cnt_eq hx₀]; exact G.one_le_cnt hx₀
  have e : ∀ h : Γ, G.χ (h⁻¹ • x) = G.ind (h⁻¹ • x) * N⁻¹ := fun h => by
    by_cases hh : G.d G.o (h⁻¹ • x) ≤ G.ρ
    · rw [χ, G.cnt_eq hh, hN, div_eq_mul_inv]
    · simp [χ, ind, hh]
  simp only [e]
  rw [← finsum_mul, mul_inv_cancel₀ (one_pos.trans_le hN1).ne']

theorem int_ind : Integrable G.ind G.ν := by
  have : G.ind = {x | G.d G.o x ≤ G.ρ}.indicator fun _ => 1 := by
    funext x; simp [ind, Set.indicator]
  rw [this, integrable_indicator_iff G.ball_meas]
  exact integrableOn_const G.ball_fin

theorem int_χ : Integrable G.χ G.ν :=
  G.int_ind.mono' G.meas_χ.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (G.χ_nonneg x)]
    by_cases hx : G.d G.o x ≤ G.ρ
    · simpa [ind, hx] using G.χ_le_one x
    · simp [χ, ind, hx])

theorem vol_pos : 0 < ∫ x, G.χ x ∂G.ν := by
  refine (integral_pos_iff_support_of_nonneg G.χ_nonneg G.int_χ).2 ?_
  convert G.ball_pos using 2
  ext x
  by_cases hx : G.d G.o x ≤ G.ρ
  · have := G.one_le_cnt hx
    simp only [Function.mem_support, χ, Set.mem_ofPred_eq, hx, iff_true]
    rw [show G.ind x = 1 by simp [ind, hx]]
    positivity
  · simp [χ, ind, hx]

/-- The range needed for minorization along `S`. -/
def reach (S : Finset Γ) : ℝ := G.ρ + G.ρ + ∑ s ∈ S, G.d G.o (s • G.o)

theorem d_nonneg (x y : X) : 0 ≤ G.d x y := by
  have := G.d_tri x y x; rw [G.d_self, G.d_comm y x] at this; linarith

end Geom

namespace Kern

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X] {G : Geom Γ X} (Q : Kern G)

/-- The space with the cutoff built from the covering ball. -/
abbrev space : Space Γ X where
  ν := G.ν
  sfinite := G.sfinite
  smul_meas := G.smul_meas
  smul_pres := G.smul_pres
  d := G.d
  d_self := G.d_self
  d_comm := G.d_comm
  d_tri := G.d_tri
  d_smul := G.d_smul
  o := G.o
  proper := G.proper
  χ := G.χ
  χ_meas := G.meas_χ
  χ_nonneg := G.χ_nonneg
  χ_int := G.int_χ
  χ_sum := G.χ_sum
  R₀ := G.ρ
  χ_supp _ := G.le_of_χ
  vol_pos := G.vol_pos
  k := Q.k
  k_meas := Q.meas
  k_nonneg := Q.nonneg
  k_symm := Q.symm
  k_smul := Q.smul
  k_int := Q.int
  k_sum := Q.sum
  R₁ := Q.R
  k_supp := Q.range

/-- Minorization from a lower bound on pairs within `G.reach S`. -/
def minor (S : Finset Γ) (h1 : (1 : Γ) ∈ S) (hS : Subgroup.closure (S : Set Γ) = ⊤) {c : ℝ}
    (hc : 0 < c) (hlow : ∀ x y, G.d x y ≤ G.reach S → c ≤ Q.k x y) : Q.space.Minor :=
  have hV : 0 < Q.space.vol := G.vol_pos
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.2 (card_pos.2 ⟨1, h1⟩)
  { S := S
    one_mem := h1
    gen := hS
    ε := c * Q.space.vol / S.card
    ε_pos := by positivity
    le := fun x y hx => by
      change c * Q.space.vol / S.card * ∑ s ∈ S, Q.space.vol⁻¹ * G.χ (s⁻¹ • y) ≤ Q.k x y
      rw [← mul_sum, show ∀ r : ℝ, c * Q.space.vol / S.card * (Q.space.vol⁻¹ * r) =
        c * (r / S.card) from fun r => by field_simp]
      by_cases h0 : ∑ s ∈ S, G.χ (s⁻¹ • y) = 0
      · rw [h0, zero_div, mul_zero]; exact Q.nonneg _ _
      obtain ⟨s, hs, hsy⟩ := exists_ne_zero_of_sum_ne_zero h0
      have hy := G.le_of_χ hsy
      rw [← G.d_smul s, smul_inv_smul] at hy
      have hlen : G.d G.o (s • G.o) ≤ ∑ s ∈ S, G.d G.o (s • G.o) :=
        single_le_sum (f := fun s => G.d G.o (s • G.o)) (fun _ _ => G.d_nonneg _ _) hs
      have hd : G.d x y ≤ G.reach S := by
        have := G.le_of_χ hx
        rw [G.d_comm] at this
        unfold Geom.reach
        linarith [G.d_tri x G.o y, G.d_tri G.o (s • G.o) y]
      refine le_trans (mul_le_of_le_one_right hc.le ?_) (hlow x y hd)
      rw [div_le_one hcard]
      simpa using sum_le_sum fun s (_ : s ∈ S) => G.χ_le_one (s⁻¹ • y) }

theorem tame (b : X) : Q.space.Tame (Q.k b) :=
  ⟨⟨Q.nonneg b, Q.int b⟩, Q.meas.of_uncurry_left, ⟨_, Q.bdd b⟩,
    ⟨_, fun x hx => (G.d_tri _ b _).trans (add_le_add le_rfl (Q.range b x hx))⟩⟩

/-- `iter n` is the `(n+1)`-fold power of `k`, composed on the right. -/
def iter : ℕ → X → X → ℝ
  | 0 => Q.k
  | n + 1 => fun x z => ∫ y, iter n x y * Q.k y z ∂G.ν

theorem prof_eq (b : X) (t : ℕ) : Q.space.prof (Q.k b) t = Q.iter t b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Space.prof_succ, ih]
    funext x
    exact integral_congr_ae (ae_of_all _ fun y => by
      change Q.k x y * Q.iter t b y = Q.iter t b y * Q.k y x
      rw [Q.symm, mul_comm])

theorem iter_smul (t : ℕ) (g : Γ) (x y : X) : Q.iter t (g • x) (g • y) = Q.iter t x y := by
  induction t generalizing y with
  | zero => exact Q.smul g x y
  | succ t ih =>
    change ∫ z, Q.iter t (g • x) z * Q.k z (g • y) ∂G.ν = ∫ z, Q.iter t x z * Q.k z y ∂G.ν
    rw [← Q.space.integral_smul' g fun z => Q.iter t (g • x) z * Q.k z (g • y)]
    simp only [ih, Q.smul]

/-- The measure read at `b` is `k^{*(T+2)} (g • b, b)`. -/
theorem mu_eq (b : X) (T : ℕ) (g : Γ) : Q.space.mu (Q.k b) T g = Q.iter (T + 1) (g • b) b := by
  rw [Space.mu, Q.prof_eq]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change Q.k b y * Q.iter T b (g⁻¹ • y) = Q.iter T (g • b) y * Q.k y b
  rw [Q.symm, mul_comm, ← Q.iter_smul T g, smul_inv_smul]

/-- **Lemma 13** for a kernel bounded below on pairs within `G.reach S`. -/
theorem decay (S : Finset Γ) (h1 : (1 : Γ) ∈ S) (hS : Subgroup.closure (S : Set Γ) = ⊤)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ x y, G.d x y ≤ G.reach S → c ≤ Q.k x y) (b : X) :
    Decay (Q.space.mu (Q.k b)) :=
  (Q.minor S h1 hS hc hlow).decay (Q.tame b)

/-- The same for an externally given kernel `K T = k^{*(T+2)}` that is symmetric. -/
theorem decay_of_symm (S : Finset Γ) (h1 : (1 : Γ) ∈ S) (hS : Subgroup.closure (S : Set Γ) = ⊤)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ x y, G.d x y ≤ G.reach S → c ≤ Q.k x y) (b : X)
    {K : ℕ → X → X → ℝ} (hK : ∀ T x y, K T x y = Q.iter (T + 1) x y)
    (hKs : ∀ T x y, K T x y = K T y x) : Decay fun T (g : Γ) => K T b (g • b) := by
  have : (fun T (g : Γ) => K T b (g • b)) = Q.space.mu (Q.k b) := by
    funext T g; rw [Q.mu_eq, hKs, hK]
  rw [this]; exact Q.decay S h1 hS hc hlow b

end Kern

end

end QuaternionKernel.Criterion
