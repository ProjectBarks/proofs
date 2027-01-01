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

public import HyperbolicWaveMap.Spiral

/-!
# Mild solutions of transport systems

Existence, stability and local uniqueness of mild solutions of semilinear transport systems
in 1+1 dimensions.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-!
## Mild solutions of semilinear transport systems in 1+1 dimensions

Component `i` of `u : ℝ × ℝ → ι → F` moves with speed `v i`:
`u (t, x) i = u0 (x - v i * t) i + ∫ s in 0..t, N ((s, x - v i * (t - s)), u ...) i`.
The field `N` vanishes for `|t| > A`.
-/

open Set Filter Topology Real Metric
open scoped BoundedContinuousFunction

namespace WaveMapProof.Fwd


noncomputable section

/-! ### Weighted bounds for integrals from time `0` -/

/-- The weight `exp (κ * min |t| A)`. -/
def wt (κ A t : ℝ) : ℝ := exp (κ * min |t| A)

theorem one_le_wt {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (t : ℝ) : 1 ≤ wt κ A t :=
  one_le_exp (by positivity)

theorem wt_pos (κ A t : ℝ) : 0 < wt κ A t := exp_pos _

theorem wt_le {κ A : ℝ} (hκ : 0 ≤ κ) (t : ℝ) : wt κ A t ≤ exp (κ * A) :=
  exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ)

theorem continuous_wt (κ A : ℝ) : Continuous (wt κ A) := by unfold wt; fun_prop

section scalar
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_int_le_wt_pos {κ A m t : ℝ} {g : ℝ → F} (hκ : 0 < κ) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (ht : 0 ≤ t) (hg : Continuous g)
    (h : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ m * (κ * exp (κ * s)))
    (h0 : ∀ s ∈ Icc 0 t, A < s → g s = 0) :
    ‖∫ s in (0 : ℝ)..t, g s‖ ≤ m * wt κ A t := by
  have hτ0 : 0 ≤ min t A := le_min ht hA
  have hτt : min t A ≤ t := min_le_left _ _
  have hτA : min t A ≤ A := min_le_right _ _
  have e1 : ∫ s in (min t A)..t, g s = 0 := by
    have : ∫ s in (min t A)..t, g s = ∫ s in (min t A)..t, (0 : F) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
      rw [uIoc_of_le hτt] at hs
      refine h0 s ⟨hτ0.trans hs.1.le, hs.2⟩ ?_
      rcases min_choice t A with h1 | h1
      · rw [h1] at hs; linarith [hs.1, hs.2]
      · rw [h1] at hs; exact hs.1
    simpa using this
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := min t A)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _), e1, add_zero]
  have hd : ∀ s ∈ uIcc 0 (min t A), HasDerivAt (fun s => m * exp (κ * s))
      (m * (κ * exp (κ * s))) s := fun s _ => (hasDerivAt_exp_mul κ s).const_mul m
  have hc : Continuous fun s => m * (κ * exp (κ * s)) := by fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le hτ0
    (Eventually.of_forall fun s hs => h s ⟨hs.1.le, hs.2.trans hτt⟩)
    (hc.intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [wt, abs_of_nonneg ht, mul_zero, exp_zero, mul_one]
  linarith

/-- Weighted bound for an integral from `0` to `t`, for either sign of `t`. -/
theorem norm_int_le_wt {κ A m t : ℝ} {g : ℝ → F} (hκ : 0 < κ) (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hg : Continuous g) (h : ∀ s ∈ uIcc 0 t, ‖g s‖ ≤ m * (κ * wt κ A s))
    (h0 : ∀ s ∈ uIcc 0 t, A < |s| → g s = 0) :
    ‖∫ s in (0 : ℝ)..t, g s‖ ≤ m * wt κ A t := by
  have hw : ∀ s, m * (κ * wt κ A s) ≤ m * (κ * exp (κ * |s|)) := fun s => by
    unfold wt; gcongr; exact min_le_left _ _
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at h h0
    refine norm_int_le_wt_pos hκ hA hm ht hg (fun s hs => ?_) (fun s hs => ?_)
    · have := (h s hs).trans (hw s); rwa [abs_of_nonneg hs.1] at this
    · have := h0 s hs; rwa [abs_of_nonneg hs.1] at this
  · rw [uIcc_of_ge ht] at h h0
    have e : ∫ s in (0 : ℝ)..t, g s = -∫ s in (0 : ℝ)..(-t), g (-s) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    have hmem : ∀ s ∈ Icc 0 (-t), -s ∈ Icc t 0 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [e, norm_neg, show wt κ A t = wt κ A (-t) by simp [wt]]
    refine norm_int_le_wt_pos hκ hA hm (by linarith) (hg.comp continuous_neg)
      (fun s hs => ?_) (fun s hs => ?_)
    · have := (h _ (hmem s hs)).trans (hw _); rwa [abs_neg, abs_of_nonneg hs.1] at this
    · have := h0 _ (hmem s hs); rwa [abs_neg, abs_of_nonneg hs.1] at this

/-! ### Characteristic integrals -/

/-- The point at time `s` on the characteristic of speed `c` through `p`. -/
def cpt (c : ℝ) (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (s, p.2 - c * (p.1 - s))

theorem cpt_self (c : ℝ) (p : ℝ × ℝ) : cpt c p p.1 = p := by simp [cpt]

theorem continuous_cpt (c : ℝ) (p : ℝ × ℝ) : Continuous (cpt c p) := by unfold cpt; fun_prop

/-- Integral of `g` along the characteristic from time `0` to `p`. -/
def ch (c : ℝ) (g : ℝ × ℝ → F) (p : ℝ × ℝ) : F := ∫ s in (0 : ℝ)..p.1, g (cpt c p s)

theorem continuous_ch (c : ℝ) {g : ℝ × ℝ → F} (hg : Continuous g) : Continuous (ch c g) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p s => g (cpt c p s)) (by unfold cpt; fun_prop) continuous_fst

theorem ch_sub (c : ℝ) {g g' : ℝ × ℝ → F} (hg : Continuous g) (hg' : Continuous g') (p : ℝ × ℝ) :
    ch c (fun q => g q - g' q) p = ch c g p - ch c g' p :=
  intervalIntegral.integral_sub ((hg.comp (continuous_cpt c p)).intervalIntegrable _ _)
    ((hg'.comp (continuous_cpt c p)).intervalIntegrable _ _)

theorem ch_add (c : ℝ) {g g' : ℝ × ℝ → F} (hg : Continuous g) (hg' : Continuous g') (p : ℝ × ℝ) :
    ch c (fun q => g q + g' q) p = ch c g p + ch c g' p :=
  intervalIntegral.integral_add ((hg.comp (continuous_cpt c p)).intervalIntegrable _ _)
    ((hg'.comp (continuous_cpt c p)).intervalIntegrable _ _)

theorem ch_smul (c r : ℝ) (g : ℝ × ℝ → F) (p : ℝ × ℝ) :
    ch c (fun q => r • g q) p = r • ch c g p :=
  intervalIntegral.integral_smul _ _

theorem ch_shift (c h : ℝ) (g : ℝ × ℝ → F) (p : ℝ × ℝ) :
    ch c (fun q => g (q.1, q.2 + h)) p = ch c g (p.1, p.2 + h) := by
  unfold ch cpt; congr 1; funext s; dsimp only; congr 2; ring

theorem ch_congr (c : ℝ) {g g' : ℝ × ℝ → F} {p : ℝ × ℝ}
    (h : ∀ s ∈ uIcc 0 p.1, g (cpt c p s) = g' (cpt c p s)) : ch c g p = ch c g' p :=
  intervalIntegral.integral_congr h

@[simp] theorem ch_zero (c : ℝ) (g : ℝ × ℝ → F) (x : ℝ) : ch c g (0, x) = 0 := by simp [ch]

/-- Along a fixed characteristic the integral is a primitive. -/
theorem ch_line (c : ℝ) (g : ℝ × ℝ → F) (y t : ℝ) :
    ch c g (t, y + c * t) = ∫ s in (0 : ℝ)..t, g (s, y + c * s) := by
  unfold ch cpt; congr 1; funext s; congr 1; congr 1; ring

theorem hasDerivAt_ch_line [CompleteSpace F] (c : ℝ) {g : ℝ × ℝ → F} (hg : Continuous g)
    (y t : ℝ) : HasDerivAt (fun t => ch c g (t, y + c * t)) (g (t, y + c * t)) t := by
  simp only [ch_line]
  exact ((hg.comp (by fun_prop : Continuous fun s : ℝ => (s, y + c * s))).integral_hasStrictDerivAt
    0 t).hasDerivAt

/-- Fundamental theorem along a characteristic. -/
theorem ch_eq_sub [CompleteSpace F] (c : ℝ) {f g : ℝ × ℝ → F} (hg : Continuous g) (p : ℝ × ℝ)
    (h : ∀ s ∈ uIcc 0 p.1, HasDerivAt (fun s => f (cpt c p s)) (g (cpt c p s)) s) :
    ch c g p = f p - f (cpt c p 0) := by
  rw [ch, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((hg.comp (continuous_cpt c p)).intervalIntegrable _ _), cpt_self]

end scalar

/-- Abstract closure of a contraction estimate. -/
theorem le_two_mul_of_halving {α : Type} {D : Set α} {r : α → ℝ} {β M : ℝ} (hβ : 0 ≤ β)
    (hM : ∀ p ∈ D, r p ≤ M)
    (h : ∀ m, 0 ≤ m → (∀ p ∈ D, r p ≤ m) → ∀ p ∈ D, r p ≤ β + m / 2) : ∀ p ∈ D, r p ≤ 2 * β := by
  let S := insert 0 (r '' D)
  have hb : BddAbove S := ⟨max M 0, by
    rintro _ (rfl | ⟨p, hp, rfl⟩)
    · exact le_max_right _ _
    · exact (hM p hp).trans (le_max_left _ _)⟩
  have h0 : 0 ≤ sSup S := le_csSup hb (mem_insert _ _)
  have hle : ∀ p ∈ D, r p ≤ sSup S := fun p hp => le_csSup hb (mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  have : sSup S ≤ β + sSup S / 2 := by
    refine csSup_le (insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨p, hp, rfl⟩)
    · positivity
    · exact h _ h0 hle p hp
  exact fun p hp => by linarith [hle p hp]

/-! ### Systems -/

section system
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Free transport of the data. -/
def free (v : ι → ℝ) (u0 : ℝ → ι → F) (p : ℝ × ℝ) : ι → F := fun i => u0 (p.2 - v i * p.1) i

/-- Componentwise characteristic integral. -/
def chs (v : ι → ℝ) (g : ℝ × ℝ → ι → F) (p : ℝ × ℝ) : ι → F :=
  fun i => ch (v i) (fun q => g q i) p

/-- The source along `u`. -/
def src (N : (ℝ × ℝ) × (ι → F) → ι → F) (u : ℝ × ℝ → ι → F) (p : ℝ × ℝ) : ι → F := N (p, u p)

/-- The Duhamel operator. -/
def duh (v : ι → ℝ) (N : (ℝ × ℝ) × (ι → F) → ι → F) (u0 : ℝ → ι → F) (u : ℝ × ℝ → ι → F) :
    ℝ × ℝ → ι → F := fun p => free v u0 p + chs v (src N u) p

/-- A bounded continuous mild solution. -/
structure Mild (v : ι → ℝ) (N : (ℝ × ℝ) × (ι → F) → ι → F) (u0 : ℝ → ι → F)
    (u : ℝ × ℝ → ι → F) : Prop where
  cont : Continuous u
  bdd : ∃ R, ∀ p, ‖u p‖ ≤ R
  eq : ∀ p, u p = duh v N u0 u p

theorem continuous_free (v : ι → ℝ) {u0 : ℝ → ι → F} (h : Continuous u0) :
    Continuous (free v u0) :=
  continuous_pi fun i => (continuous_apply i).comp (h.comp (by fun_prop))

theorem continuous_chs (v : ι → ℝ) {g : ℝ × ℝ → ι → F} (h : Continuous g) :
    Continuous (chs v g) :=
  continuous_pi fun i => continuous_ch (v i) ((continuous_apply i).comp h)

theorem continuous_src {N : (ℝ × ℝ) × (ι → F) → ι → F} {u : ℝ × ℝ → ι → F} (hN : Continuous N)
    (hu : Continuous u) : Continuous (src N u) := hN.comp (continuous_id.prodMk hu)

theorem continuous_duh (v : ι → ℝ) {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u : ℝ × ℝ → ι → F} (hN : Continuous N) (h0 : Continuous u0) (hu : Continuous u) :
    Continuous (duh v N u0 u) :=
  (continuous_free v h0).add (continuous_chs v (continuous_src hN hu))

theorem chs_sub (v : ι → ℝ) {g g' : ℝ × ℝ → ι → F} (hg : Continuous g) (hg' : Continuous g')
    (p : ℝ × ℝ) : chs v (fun q => g q - g' q) p = chs v g p - chs v g' p :=
  funext fun i => ch_sub (v i) ((continuous_apply i).comp hg) ((continuous_apply i).comp hg') p

theorem chs_add (v : ι → ℝ) {g g' : ℝ × ℝ → ι → F} (hg : Continuous g) (hg' : Continuous g')
    (p : ℝ × ℝ) : chs v (fun q => g q + g' q) p = chs v g p + chs v g' p :=
  funext fun i => ch_add (v i) ((continuous_apply i).comp hg) ((continuous_apply i).comp hg') p

theorem chs_smul (v : ι → ℝ) (r : ℝ) (g : ℝ × ℝ → ι → F) (p : ℝ × ℝ) :
    chs v (fun q => r • g q) p = r • chs v g p :=
  funext fun i => ch_smul (v i) r (fun q => g q i) p

theorem chs_shift (v : ι → ℝ) (h : ℝ) (g : ℝ × ℝ → ι → F) (p : ℝ × ℝ) :
    chs v (fun q => g (q.1, q.2 + h)) p = chs v g (p.1, p.2 + h) :=
  funext fun i => ch_shift (v i) h (fun q => g q i) p

theorem norm_chs_le_wt (v : ι → ℝ) {κ A m : ℝ} {g : ℝ × ℝ → ι → F} {p : ℝ × ℝ} (hκ : 0 < κ)
    (hA : 0 ≤ A) (hm : 0 ≤ m) (hg : Continuous g)
    (h : ∀ i, ∀ s ∈ uIcc 0 p.1, ‖g (cpt (v i) p s) i‖ ≤ m * (κ * wt κ A s))
    (h0 : ∀ q : ℝ × ℝ, A < |q.1| → g q = 0) : ‖chs v g p‖ ≤ m * wt κ A p.1 :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg hm (wt_pos _ _ _).le)).2 fun i =>
    norm_int_le_wt (g := fun s => g (cpt (v i) p s) i) hκ hA hm
      ((continuous_apply i).comp (hg.comp (continuous_cpt _ p))) (h i)
      (fun s _ hs => by simp only [h0 (cpt (v i) p s) hs, Pi.zero_apply])

/-- `D` contains the backward characteristics of its points. -/
def Dep (v : ι → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, ∀ i, ∀ s ∈ uIcc 0 p.1, cpt (v i) p s ∈ D

theorem dep_univ (v : ι → ℝ) : Dep v univ := fun _ _ _ _ _ => mem_univ _

/-- The growth rate used for a Lipschitz constant `L`. -/
def kap (L : ℝ) : ℝ := 2 * (L + 1)

/-- The constant in the stability estimate. -/
def gain (L A : ℝ) : ℝ := 2 * exp (kap L * A)

theorem kap_pos {L : ℝ} (hL : 0 ≤ L) : 0 < kap L := by unfold kap; positivity

theorem gain_pos (L A : ℝ) : 0 < gain L A := by unfold gain; positivity

/-- One step of the weighted estimate. -/
theorem step_le (v : ι → ℝ) {A L η m : ℝ} {g : ℝ × ℝ → ι → F} {p : ℝ × ℝ} (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hm : 0 ≤ m) (hg : Continuous g)
    (h0 : ∀ q : ℝ × ℝ, A < |q.1| → g q = 0)
    (h : ∀ i, ∀ s ∈ uIcc 0 p.1, ‖g (cpt (v i) p s) i‖ ≤ L * (m * wt (kap L) A s) + η) :
    ‖chs v g p‖ ≤ (η + m / 2) * wt (kap L) A p.1 := by
  refine norm_chs_le_wt v (kap_pos hL) hA (by positivity) hg (fun i s hs => (h i s hs).trans ?_) h0
  have w1 := one_le_wt (kap_pos hL).le hA s
  have w0 := (wt_pos (kap L) A s).le
  have a1 : η ≤ η * wt (kap L) A s := le_mul_of_one_le_right hη w1
  have a2 : 0 ≤ m * wt (kap L) A s := by positivity
  have a3 : 0 ≤ (L + 1) * (η * wt (kap L) A s) := by positivity
  have a4 : η * wt (kap L) A s ≤ (L + 1) * (η * wt (kap L) A s) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have e : (η + m / 2) * (kap L * wt (kap L) A s) = 2 * ((L + 1) * (η * wt (kap L) A s)) +
      L * (m * wt (kap L) A s) + m * wt (kap L) A s := by unfold kap; ring
  rw [e]; linarith

/-- **Stability estimate.** If `d = d0 + chs g` on `D` with `‖d0‖ ≤ ε` and
`‖g‖ ≤ L ‖d‖ + η`, then `‖d‖ ≤ gain L A * (ε + η)` on `D`. -/
theorem stab (v : ι → ℝ) {D : Set (ℝ × ℝ)} (hD : Dep v D) {A L ε η M : ℝ}
    {d g : ℝ × ℝ → ι → F} (hA : 0 ≤ A) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hg : Continuous g) (h0 : ∀ q : ℝ × ℝ, A < |q.1| → g q = 0) (hM : ∀ p ∈ D, ‖d p‖ ≤ M)
    (hd : ∀ p ∈ D, ‖d p - chs v g p‖ ≤ ε) (hb : ∀ p ∈ D, ‖g p‖ ≤ L * ‖d p‖ + η) :
    ∀ p ∈ D, ‖d p‖ ≤ gain L A * (ε + η) := by
  have hκ := (kap_pos hL).le
  have hβ : 0 ≤ ε + η := by positivity
  have key := le_two_mul_of_halving (D := D) (r := fun p => ‖d p‖ / wt (kap L) A p.1)
    (β := ε + η) (M := M) hβ
    (fun p hp => by
      have h1 := hM p hp
      have h2 : 0 ≤ M := (norm_nonneg _).trans h1
      rw [div_le_iff₀ (wt_pos _ _ _)]
      exact h1.trans (le_mul_of_one_le_right h2 (one_le_wt hκ hA _)))
    (fun m hm hr p hp => by
      rw [div_le_iff₀ (wt_pos _ _ _)]
      have s1 : ‖chs v g p‖ ≤ (η + m / 2) * wt (kap L) A p.1 :=
        step_le v (p := p) hA hL hη hm hg h0 fun i s hs => by
          have hq := hD p hp i s hs
          have h1 : ‖d (cpt (v i) p s)‖ ≤ m * wt (kap L) A s :=
            (div_le_iff₀ (wt_pos _ _ _)).1 (hr _ hq)
          have h2 := mul_le_mul_of_nonneg_left h1 hL
          have h3 := hb _ hq
          have h4 := norm_le_pi_norm (g (cpt (v i) p s)) i
          linarith
      have s2 : ‖d p‖ ≤ ‖d p - chs v g p‖ + ‖chs v g p‖ := by
        simpa using norm_add_le (d p - chs v g p) (chs v g p)
      have s3 := le_mul_of_one_le_right hε (one_le_wt hκ hA p.1)
      have s4 := hd p hp
      linarith)
  intro p hp
  have h1 : ‖d p‖ ≤ 2 * (ε + η) * wt (kap L) A p.1 := (div_le_iff₀ (wt_pos _ _ _)).1 (key p hp)
  have h2 := mul_le_mul_of_nonneg_left (wt_le (A := A) hκ p.1)
    (show 0 ≤ 2 * (ε + η) by positivity)
  unfold gain; linarith

/-- A globally Lipschitz field supported in `|t| ≤ A`. -/
structure LipField (A L : ℝ) (N : (ℝ × ℝ) × (ι → F) → ι → F) : Prop where
  hA : 0 ≤ A
  hL : 0 ≤ L
  cont : Continuous N
  supp : ∀ p u, A < |p.1| → N (p, u) = 0
  lip : ∀ p u u', ‖N (p, u) - N (p, u')‖ ≤ L * ‖u - u'‖
  bdd : ∃ M, ∀ p, ‖N (p, 0)‖ ≤ M

theorem LipField.bound {A L : ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} (H : LipField A L N)
    (R : ℝ) : ∃ M, 0 ≤ M ∧ ∀ p u, ‖u‖ ≤ R → ‖N (p, u)‖ ≤ M := by
  obtain ⟨M, hM⟩ := H.bdd
  have := H.hL
  refine ⟨max (M + L * R) 0, le_max_right _ _, fun p u hu => le_trans ?_ (le_max_left _ _)⟩
  have h1 := H.lip p u 0
  rw [sub_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left hu H.hL
  have h3 : ‖N (p, u)‖ ≤ ‖N (p, u) - N (p, 0)‖ + ‖N (p, 0)‖ := by
    simpa using norm_add_le (N (p, u) - N (p, 0)) (N (p, 0))
  linarith [hM p]

theorem norm_free_le (v : ι → ℝ) {u0 : ℝ → ι → F} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖u0 x‖ ≤ B) (p : ℝ × ℝ) : ‖free v u0 p‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun i => (norm_le_pi_norm (u0 _) i).trans (h _)

theorem duh_sub (v : ι → ℝ) {N : (ℝ × ℝ) × (ι → F) → ι → F} (u0 : ℝ → ι → F)
    {u u' : ℝ × ℝ → ι → F} (hN : Continuous N) (hu : Continuous u) (hu' : Continuous u')
    (p : ℝ × ℝ) : duh v N u0 u p - duh v N u0 u' p = chs v (fun q => src N u q - src N u' q) p := by
  rw [chs_sub v (continuous_src hN hu) (continuous_src hN hu'), duh, duh]; abel

/-- Weighted contraction property of the Duhamel operator. -/
theorem LipField.contr {A L m : ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} (H : LipField A L N)
    (v : ι → ℝ) (u0 : ℝ → ι → F) {u u' : ℝ × ℝ → ι → F} (hu : Continuous u)
    (hu' : Continuous u') (hm : 0 ≤ m) (h : ∀ p, ‖u p - u' p‖ ≤ m * wt (kap L) A p.1)
    (p : ℝ × ℝ) : ‖duh v N u0 u p - duh v N u0 u' p‖ ≤ m / 2 * wt (kap L) A p.1 := by
  rw [duh_sub v u0 H.cont hu hu']
  have := step_le v (p := p) (g := fun q => src N u q - src N u' q) H.hA H.hL le_rfl hm
    ((continuous_src H.cont hu).sub (continuous_src H.cont hu'))
    (fun q hq => by simp [src, H.supp q _ hq])
    (fun i s _ => (norm_le_pi_norm (src N u (cpt (v i) p s) - src N u' (cpt (v i) p s)) i).trans
      ((H.lip _ _ _).trans (by
        rw [add_zero]; exact mul_le_mul_of_nonneg_left (h (cpt (v i) p s)) H.hL)))
  rwa [zero_add] at this

theorem LipField.duh_bound {A L B R : ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} (H : LipField A L N)
    (v : ι → ℝ) {u0 : ℝ → ι → F} (hB : 0 ≤ B) (hb : ∀ x, ‖u0 x‖ ≤ B) :
    ∃ M, ∀ u : ℝ × ℝ → ι → F, Continuous u → (∀ p, ‖u p‖ ≤ R) →
      ∀ p, ‖duh v N u0 u p‖ ≤ M := by
  obtain ⟨M, hM, hMb⟩ := H.bound R
  refine ⟨B + (M + 0 / 2) * exp (kap 0 * A), fun u hu hR p => (norm_add_le _ _).trans
    (add_le_add (norm_free_le v hB hb p) ?_)⟩
  refine (step_le v (m := 0) H.hA le_rfl hM le_rfl (continuous_src H.cont hu)
    (fun q hq => H.supp q _ hq) (fun i s _ => ?_)).trans
    (mul_le_mul_of_nonneg_left (wt_le (kap_pos le_rfl).le _) (by positivity))
  rw [zero_mul, zero_add]
  exact (norm_le_pi_norm _ i).trans (hMb _ _ (hR _))

/-- **Existence of mild solutions** for globally Lipschitz fields. -/
theorem LipField.exists_mild {A L B : ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} (H : LipField A L N)
    (v : ι → ℝ) {u0 : ℝ → ι → F} (h0 : Continuous u0) (hB : 0 ≤ B) (hb : ∀ x, ‖u0 x‖ ≤ B) :
    ∃ u, Mild v N u0 u := by
  have hκ := (kap_pos H.hL).le
  let W : ℝ × ℝ → ℝ := fun p => wt (kap L) A p.1
  have cW : Continuous W := (continuous_wt _ _).comp continuous_fst
  let un : ((ℝ × ℝ) →ᵇ (ι → F)) → ℝ × ℝ → ι → F := fun w p => W p • w p
  have cun : ∀ w, Continuous (un w) := fun w => cW.smul w.continuous
  have bun : ∀ w p, ‖un w p‖ ≤ exp (kap L * A) * ‖w‖ := fun w p => by
    simp only [un]
    rw [norm_smul, Real.norm_of_nonneg (wt_pos _ _ _).le]
    exact mul_le_mul (wt_le hκ _) (w.norm_coe_le_norm p) (norm_nonneg _) (exp_pos _).le
  let T0 : ((ℝ × ℝ) →ᵇ (ι → F)) → ℝ × ℝ → ι → F := fun w p => (W p)⁻¹ • duh v N u0 (un w) p
  have cT0 : ∀ w, Continuous (T0 w) := fun w =>
    (cW.inv₀ fun p => (wt_pos _ _ _).ne').smul (continuous_duh v H.cont h0 (cun w))
  have ninv : ∀ (p : ℝ × ℝ) (z : ι → F), ‖(W p)⁻¹ • z‖ = ‖z‖ / W p := fun p z => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (wt_pos _ _ _).le), inv_mul_eq_div]
  have bT0 : ∀ w, ∃ M, ∀ p, ‖T0 w p‖ ≤ M := fun w => by
    obtain ⟨M, hM⟩ := H.duh_bound (R := exp (kap L * A) * ‖w‖) v hB hb
    refine ⟨M, fun p => ?_⟩
    have h1 := hM _ (cun w) (bun w) p
    simp only [T0]; rw [ninv, div_le_iff₀ (wt_pos _ _ _)]
    exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) (one_le_wt hκ H.hA _))
  let T : ((ℝ × ℝ) →ᵇ (ι → F)) → ((ℝ × ℝ) →ᵇ (ι → F)) := fun w =>
    BoundedContinuousFunction.ofNormedAddCommGroup (T0 w) (cT0 w) _ (bT0 w).choose_spec
  have contr : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w w' => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun p => ?_
    show dist ((W p)⁻¹ • duh v N u0 (un w) p) ((W p)⁻¹ • duh v N u0 (un w') p) ≤ _
    rw [dist_eq_norm, ← smul_sub, ninv, div_le_iff₀ (wt_pos _ _ _)]
    have := H.contr v u0 (cun w) (cun w') (dist_nonneg (x := w) (y := w')) (fun q => by
      simp only [un]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (wt_pos _ _ _).le, mul_comm, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist q)
        (wt_pos _ _ _).le) p
    refine this.trans (le_of_eq ?_)
    change _ = _ * wt (kap L) A p.1; push_cast; ring
  let w := contr.fixedPoint T
  have fix : ∀ p, T0 w p = w p := fun p => congrArg (fun z : (ℝ × ℝ) →ᵇ (ι → F) => z p)
    contr.fixedPoint_isFixedPt
  refine ⟨un w, cun w, ⟨_, bun w⟩, fun p => ?_⟩
  show W p • w p = _
  rw [← fix p]
  simp only [T0]
  rw [smul_smul, mul_inv_cancel₀ (wt_pos _ _ _).ne', one_smul]

/-- Uniqueness on a dependence domain, given a Lipschitz bound along the two solutions. -/
theorem mild_unique (v : ι → ℝ) {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {D : Set (ℝ × ℝ)} (hD : Dep v D) {A L M : ℝ} {u u' : ℝ × ℝ → ι → F} (hA : 0 ≤ A)
    (hL : 0 ≤ L) (hN : Continuous N) (hsupp : ∀ p u, A < |p.1| → N (p, u) = 0)
    (hu : Continuous u) (hu' : Continuous u') (hM : ∀ p ∈ D, ‖u p - u' p‖ ≤ M)
    (e1 : ∀ p ∈ D, u p = duh v N u0 u p) (e2 : ∀ p ∈ D, u' p = duh v N u0 u' p)
    (hl : ∀ p ∈ D, ‖N (p, u p) - N (p, u' p)‖ ≤ L * ‖u p - u' p‖) : ∀ p ∈ D, u p = u' p := by
  have := stab v hD (d := fun p => u p - u' p) (g := fun p => src N u p - src N u' p)
    (ε := 0) (η := 0) hA hL le_rfl le_rfl
    ((continuous_src hN hu).sub (continuous_src hN hu'))
    (fun q hq => by simp [src, hsupp q _ hq]) hM
    (fun p hp => by rw [← duh_sub v u0 hN hu hu', ← e1 p hp, ← e2 p hp]; simp)
    (fun p hp => by rw [add_zero]; exact hl p hp)
  intro p hp
  simpa [sub_eq_zero] using this p hp

end system

end

end WaveMapProof.Fwd
end

section
/-! ## Global first order bounds for compactly supported smooth maps -/

open Set Filter Topology Metric
open scoped ContDiff

namespace WaveMapProof.Fwd


noncomputable section

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem smooth_fderiv {G : X → Y} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (fderiv ℝ G) :=
  hG.fderiv_right (m := ∞) (by simp)

theorem diff_of_smooth {G : X → Y} (hG : ContDiff ℝ ∞ G) : Differentiable ℝ G :=
  hG.differentiable (by simp)

theorem exists_bound_cs {G : X → Y} (hG : Continuous G) (hc : HasCompactSupport G) :
    ∃ C, 0 ≤ C ∧ ∀ z, ‖G z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hG.bounded_above_of_compact_support hc
  exact ⟨max C 0, le_max_right _ _, fun z => (hC z).trans (le_max_left _ _)⟩

theorem exists_lip_cs {G : X → Y} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∃ C, 0 ≤ C ∧ (∀ z, ‖fderiv ℝ G z‖ ≤ C) ∧ ∀ z z', ‖G z' - G z‖ ≤ C * ‖z' - z‖ := by
  obtain ⟨C, hC, hb⟩ := exists_bound_cs (smooth_fderiv hG).continuous (hc.fderiv ℝ)
  exact ⟨C, hC, hb, fun z z' => convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => diff_of_smooth hG z) (fun z _ => hb z) (mem_univ z) (mem_univ z')⟩

/-- Global bounds for a compactly supported smooth map. -/
structure TaylorB (G : X → Y) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bd : ∀ z, ‖G z‖ ≤ C
  dbd : ∀ z d, ‖fderiv ℝ G z d‖ ≤ C * ‖d‖
  lip : ∀ z z', ‖G z' - G z‖ ≤ C * ‖z' - z‖
  rem : ∀ z z', ‖G z' - G z - fderiv ℝ G z (z' - z)‖ ≤ C * ‖z' - z‖ * ‖z' - z‖

theorem exists_taylorB {G : X → Y} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∃ C, TaylorB G C := by
  obtain ⟨C0, h0, b0⟩ := exists_bound_cs hG.continuous hc
  obtain ⟨C1, h1, b1, l1⟩ := exists_lip_cs hG hc
  obtain ⟨C2, h2, -, l2⟩ := exists_lip_cs (smooth_fderiv hG) (hc.fderiv ℝ)
  refine ⟨C0 + C1 + C2, by positivity, fun z => (b0 z).trans (by linarith),
    fun z d => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((b1 z).trans (by linarith)) (norm_nonneg _)),
    fun z z' => (l1 z z').trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun z z' => ?_⟩
  have hb : ∀ y ∈ closedBall z ‖z' - z‖, ‖fderiv ℝ G y - fderiv ℝ G z‖ ≤
      (C0 + C1 + C2) * ‖z' - z‖ := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    exact (l2 z y).trans (mul_le_mul (by linarith) hy (norm_nonneg _) (by positivity))
  exact (convex_closedBall z ‖z' - z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ => (diff_of_smooth hG y).hasFDerivAt.hasFDerivWithinAt) hb
    (mem_closedBall_self (norm_nonneg _)) (by simp [mem_closedBall, dist_eq_norm])

/-- A compactly supported smooth map agreeing with `G` near a compact set. -/
theorem exists_cutoff [FiniteDimensional ℝ X] {G : X → Y} (hG : ContDiff ℝ ∞ G) {K : Set X}
    (hK : IsCompact K) : ∃ G' : X → Y, ContDiff ℝ ∞ G' ∧ HasCompactSupport G' ∧
      (∀ z, G z = 0 → G' z = 0) ∧ ∀ z ∈ K, G' =ᶠ[𝓝 z] G := by
  obtain ⟨G', h1, h2, -, h3, h4⟩ :=
    (hG.contDiffOn (s := univ)).exists_contDiff_eventuallyEq_on_isCompact (n := ⊤) hK
      isOpen_univ (subset_univ _)
  exact ⟨G', h1, h2, fun z hz => Function.notMem_support.1 fun h => h3 h hz, h4⟩

end

end WaveMapProof.Fwd
end

section
/-! ## Joint differentiability from derivatives along characteristics and in space -/

open Set Filter Topology Metric Asymptotics

namespace WaveMapProof.Fwd


noncomputable section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The linear map `(s, y) ↦ s • a + y • b`. -/
def jac (a b : F) : ℝ × ℝ →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

@[simp] theorem jac_apply (a b : F) (q : ℝ × ℝ) : jac a b q = q.1 • a + q.2 • b := rfl

theorem hasDerivAt_of_sq {f : ℝ → F} {f' : F} {x K : ℝ}
    (h : ∀ k, ‖f (x + k) - f x - k • f'‖ ≤ K * (k * k)) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun k => f (x + k) - f x - k • f') =O[𝓝 0] fun k => k ^ 2 :=
    IsBigO.of_bound K (Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg k), sq]; exact h k)
  exact h1.trans_isLittleO (isLittleO_pow_id one_lt_two)

/-- Mean value estimate on a segment. -/
theorem seg_le {f f' : ℝ → F} {a e ε : ℝ} {b : F} (hd : ∀ s, HasDerivAt f (f' s) s)
    (h : ∀ s ∈ uIcc a (a + e), ‖f' s - b‖ ≤ ε) : ‖f (a + e) - f a - e • b‖ ≤ ε * |e| := by
  have := (convex_uIcc a (a + e)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s - s • b) (f' := fun s => f' s - b)
    (fun s _ => ((hd s).sub ((hasDerivAt_id s).smul_const b)).hasDerivWithinAt.congr_deriv
      (by simp)) h left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs] at this
  convert this using 2
  simp only [add_smul]; abel

theorem hasFDerivAt_of_char (c : ℝ) {f g w : ℝ × ℝ → F} (hg : Continuous g) (hw : Continuous w)
    (hf : ∀ y t, HasDerivAt (fun t => f (t, y + c * t)) (g (t, y + c * t)) t)
    (hx : ∀ t x, HasDerivAt (fun x => f (t, x)) (w (t, x)) x) (p : ℝ × ℝ) :
    HasFDerivAt f (jac (g p - c • w p) (w p)) p := by
  obtain ⟨t, x⟩ := p
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have hc := abs_nonneg c
  set K := 2 + 2 * |c| with hK
  have hK0 : 0 < K := by positivity
  have hε' : 0 < ε / K := by positivity
  have near : ∀ᶠ q in 𝓝 (t, x), ‖g q - g (t, x)‖ ≤ ε / K ∧ ‖w q - w (t, x)‖ ≤ ε / K := by
    have a1 := (Metric.tendsto_nhds.1 (hg.tendsto (t, x))) _ hε'
    have a2 := (Metric.tendsto_nhds.1 (hw.tendsto (t, x))) _ hε'
    filter_upwards [a1, a2] with q h1 h2
    rw [dist_eq_norm] at h1 h2
    exact ⟨h1.le, h2.le⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 near
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (div_pos hδ hK0)] with ⟨e, k⟩ hq
  simp only [mem_ball, dist_zero_right] at hq
  set r := ‖(e, k)‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have he : |e| ≤ r := norm_fst_le (e, k)
  have hk : |k| ≤ r := norm_snd_le (e, k)
  have hKr : K * r < δ := by rwa [lt_div_iff₀' hK0] at hq
  have close : ∀ s y, |s - t| ≤ r → |y - x| ≤ K * r →
      ‖g (s, y) - g (t, x)‖ ≤ ε / K ∧ ‖w (s, y) - w (t, x)‖ ≤ ε / K := fun s y h1 h2 => by
    refine hball (lt_of_le_of_lt ?_ hKr)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (h1.trans (le_mul_of_one_le_left hr0 (by linarith))) h2
  have hseg : ∀ a d s : ℝ, s ∈ uIcc a (a + d) → |s - a| ≤ |d| := fun a d s hs => by
    simpa using abs_sub_left_of_mem_uIcc hs
  have hcr : |c| * |e| ≤ |c| * r := mul_le_mul_of_nonneg_left he hc
  -- along the characteristic
  have s1 := seg_le (a := t) (e := e) (b := g (t, x)) (hf (x - c * t)) fun s hs => by
    have h1 := (hseg _ _ _ hs).trans he
    refine (close s _ h1 ?_).1
    rw [show x - c * t + c * s - x = c * (s - t) by ring, abs_mul]
    have := mul_le_mul_of_nonneg_left h1 hc
    nlinarith
  rw [show x - c * t + c * t = x by ring,
    show x - c * t + c * (t + e) = x + c * e by ring] at s1
  -- horizontally
  have hce : |c * e| = |c| * |e| := abs_mul _ _
  have hke : |k - c * e| ≤ (1 + |c|) * r := by
    have := abs_sub k (c * e); rw [hce] at this; nlinarith
  have s2 := seg_le (a := x + c * e) (e := k - c * e) (b := w (t, x)) (hx (t + e)) fun y hy => by
    have h1 := hseg _ _ _ hy
    refine (close _ y (by simpa using he) ?_).2
    have := abs_sub_le y (x + c * e) x
    rw [add_sub_cancel_left, hce] at this
    nlinarith
  rw [show x + c * e + (k - c * e) = x + k by ring] at s2
  have eq : f ((t, x) + (e, k)) - f (t, x) - jac (g (t, x) - c • w (t, x)) (w (t, x)) (e, k) =
      (f (t + e, x + c * e) - f (t, x) - e • g (t, x)) +
      (f (t + e, x + k) - f (t + e, x + c * e) - (k - c * e) • w (t, x)) := by
    simp only [jac_apply, Prod.mk_add_mk, smul_sub, sub_smul, smul_smul, mul_comm e c]
    abel
  rw [eq]
  refine (norm_add_le_of_le s1 s2).trans ?_
  have : ε * r = ε / K * (K * r) := by field_simp
  rw [this, ← mul_add]
  gcongr
  nlinarith

end

end WaveMapProof.Fwd
end

end
