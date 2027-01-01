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
# Shadowing of the inner orbit

The reduced system in inner variables and the estimate showing that its solutions follow the
inner orbit.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-!
## The reduced system in inner variables

With `ε = exp (-τ)`, `e = ε²`, `σ = t + τ`, `ζ = exp σ`, put `X = G - z p` and `P = p / ε`.
Then `(X, q)` solves the inner system up to terms of size `e`, and the system makes sense at
`e = 0`. The argument `r` stands for `1 / (1 - e ζ²)`.
-/

open Set Filter Topology Real

namespace WaveMapProof.Fwd

noncomputable section

/-- Perturbation of the inner equation for `X`, divided by `e`. -/
def pX (w ζ r X q P : ℝ) : ℝ := -((ζ * P + ζ ^ 2 * X) * r * (2 * q - w - 1))

/-- Perturbation of the inner equation for `q`, divided by `e`. -/
def pQ (w ζ r X _q P : ℝ) : ℝ := r * (ζ ^ 2 * (X ^ 2 - w) - P ^ 2)

def fX (e w ζ r X q P : ℝ) : ℝ := X * (1 - q) + e * pX w ζ r X q P

def fQ (e w ζ r X q P : ℝ) : ℝ := X ^ 2 - q + e * pQ w ζ r X q P

def fP (e w ζ r X q P : ℝ) : ℝ := -(1 - q) * P + ζ * (X + e * ζ * P) * r * (2 * q - w - 1)

/-- `1 / (1 - e exp(σ)²)`. -/
def rr (e σ : ℝ) : ℝ := (1 - e * exp σ ^ 2)⁻¹

/-- `(X, q, P)` solves the system in inner variables at `σ`. -/
def SolAt (e w : ℝ) (X q P : ℝ → ℝ) (σ : ℝ) : Prop :=
  HasDerivAt X (fX e w (exp σ) (rr e σ) (X σ) (q σ) (P σ)) σ ∧
  HasDerivAt q (fQ e w (exp σ) (rr e σ) (X σ) (q σ) (P σ)) σ ∧
  HasDerivAt P (fP e w (exp σ) (rr e σ) (X σ) (q σ) (P σ)) σ

/-- Back to the original variables. -/
def toG (τ : ℝ) (X P : ℝ → ℝ) (t : ℝ) : ℝ := X (t + τ) + exp t * (exp (-τ) * P (t + τ))
def toQ (τ : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ := q (t + τ)
def toP (τ : ℝ) (P : ℝ → ℝ) (t : ℝ) : ℝ := exp (-τ) * P (t + τ)

/-- Algebraic translation of the right sides. -/
theorem rhs_eq {w t ζ ε X q P : ℝ} (hz : ζ * ε = exp t) (hne : 1 - exp t ^ 2 ≠ 0) :
    fX (ε ^ 2) w ζ (1 - exp t ^ 2)⁻¹ X q P +
        (exp t * (ε * P) + exp t * (ε * fP (ε ^ 2) w ζ (1 - exp t ^ 2)⁻¹ X q P)) =
      WaveMapProof.Frame.rhsG w t (X + exp t * (ε * P)) q (ε * P) ∧
    fQ (ε ^ 2) w ζ (1 - exp t ^ 2)⁻¹ X q P =
      WaveMapProof.Frame.rhsQ w t (X + exp t * (ε * P)) q (ε * P) ∧
    ε * fP (ε ^ 2) w ζ (1 - exp t ^ 2)⁻¹ X q P =
      WaveMapProof.Frame.rhsP w t (X + exp t * (ε * P)) q (ε * P) := by
  simp only [WaveMapProof.Frame.rhsG, WaveMapProof.Frame.rhsQ, WaveMapProof.Frame.rhsP, fX, fQ, fP, pX, pQ]
  rw [← hz] at hne ⊢
  generalize hL : 1 - (ζ * ε) ^ 2 = L at hne ⊢
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> subst hL <;> ring

theorem isSol_of_solAt {τ w : ℝ} {X q P : ℝ → ℝ} {I : Set ℝ}
    (hI : ∀ t ∈ I, t < 0) (h : ∀ t ∈ I, SolAt (exp (-τ) ^ 2) w X q P (t + τ)) :
    WaveMapProof.Frame.IsSol w (toG τ X P) (toQ τ q) (toP τ P) I := by
  intro t ht
  obtain ⟨h1, h2, h3⟩ := h t ht
  have hz : exp (t + τ) * exp (-τ) = exp t := by rw [← exp_add]; ring_nf
  have hlt : exp t ^ 2 < 1 := pow_lt_one₀ (exp_pos t).le (exp_lt_one_iff.2 (hI t ht)) two_ne_zero
  have hne : 1 - exp t ^ 2 ≠ 0 := by linarith
  have hr : rr (exp (-τ) ^ 2) (t + τ) = (1 - exp t ^ 2)⁻¹ := by
    rw [rr, ← mul_pow, mul_comm, hz]
  rw [hr] at h1 h2 h3
  obtain ⟨e1, e2, e3⟩ := rhs_eq (w := w) (X := X (t + τ)) (q := q (t + τ)) (P := P (t + τ)) hz hne
  have d1 := HasDerivAt.comp_add_const t τ h1
  have d2 := HasDerivAt.comp_add_const t τ h2
  have d3 := (HasDerivAt.comp_add_const t τ h3).const_mul (exp (-τ))
  exact ⟨(d1.add ((hasDerivAt_exp t).mul d3)).congr_deriv e1, d2.congr_deriv e2,
    d3.congr_deriv e3⟩

end

end WaveMapProof.Fwd
end

section
/-!
## Shadowing of the inner orbit (Lemma 7.2)

A solution of the system in inner variables with small `e` and `δ = w - 1` stays close to the
inner orbit, in the weighted energy `exp σ * nrm (X - G) (q - k)`, and `P` grows at most like
`exp (σ / 2)`.
-/

open Set Filter Topology Real

namespace WaveMapProof.Fwd


noncomputable section

/-! ### Elementary bounds -/

theorem amul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem aadd {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add hx hy)

theorem asub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x - y| ≤ a + b :=
  (abs_sub _ _).trans (add_le_add hx hy)

theorem apos {x y a b : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b :=
  amul (by rwa [abs_of_nonneg hx0]) hy

theorem ale {x a b : ℝ} (hx : |x| ≤ a) (h : a ≤ b) : |x| ≤ b := hx.trans h

theorem sq_le_of_abs_le {x a : ℝ} (hx : |x| ≤ a) : x ^ 2 ≤ a ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- Bound for a quadratic form. -/
theorem quad_le {c1 c2 c3 L d1 d2 : ℝ} (h1 : |c1| ≤ L) (h2 : |c2| ≤ L) (h3 : |c3| ≤ L) :
    c1 * d1 ^ 2 + c2 * (d1 * d2) + c3 * d2 ^ 2 ≤ 12 * L * nrm d1 d2 := by
  have hL : 0 ≤ L := (abs_nonneg _).trans h1
  obtain ⟨n1, n2⟩ := sq_le_nrm d1 d2
  have a1 : c1 * d1 ^ 2 ≤ L * d1 ^ 2 := mul_le_mul_of_nonneg_right (le_of_abs_le h1) (sq_nonneg _)
  have a3 : c3 * d2 ^ 2 ≤ L * d2 ^ 2 := mul_le_mul_of_nonneg_right (le_of_abs_le h3) (sq_nonneg _)
  have hm : |d1 * d2| ≤ d1 ^ 2 + d2 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs d1, sq_abs d2, sq_nonneg (|d1| - |d2|), abs_nonneg d1]
  have a2 : c2 * (d1 * d2) ≤ L * (d1 ^ 2 + d2 ^ 2) := le_of_abs_le (amul h2 hm)
  have := mul_le_mul_of_nonneg_left (show 2 * d1 ^ 2 + 2 * d2 ^ 2 ≤ 12 * nrm d1 d2 by linarith) hL
  linarith

/-! ### Exponentials -/

/-- `exp (t / 2)`. -/
def hv (t : ℝ) : ℝ := exp (1 / 2 * t)

/-- `exp (-t / 2)`. -/
def hu (t : ℝ) : ℝ := exp (-(1 / 2) * t)

theorem hv_pos (t : ℝ) : 0 < hv t := exp_pos _
theorem hu_pos (t : ℝ) : 0 < hu t := exp_pos _
theorem hu_mul_hv (t : ℝ) : hu t * hv t = 1 := by
  unfold hu hv; rw [← exp_add]; convert exp_zero using 2; ring
theorem exp_eq_hv (t : ℝ) : exp t = hv t * hv t := by
  unfold hv; rw [← exp_add]; congr 1; ring
theorem exp3_eq_hv (t : ℝ) : exp (3 * t) = (hv t * hv t) * (hv t * hv t) * (hv t * hv t) := by
  rw [← exp_eq_hv, ← exp_add, ← exp_add]; congr 1; ring
theorem hv_mono {s t : ℝ} (h : s ≤ t) : hv s ≤ hv t := exp_le_exp.2 (by linarith)
theorem hu_anti {s t : ℝ} (h : s ≤ t) : hu t ≤ hu s := exp_le_exp.2 (by linarith)
theorem hasDerivAt_hv (t : ℝ) : HasDerivAt hv (1 / 2 * hv t) t := hasDerivAt_exp_mul _ t
theorem hasDerivAt_hu (t : ℝ) : HasDerivAt hu (-(1 / 2) * hu t) t := hasDerivAt_exp_mul _ t

/-! ### Forced Gronwall -/

theorem gronwall_forced {E E' ψ ψ' χ χ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (E' t) t) (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (hχ : ∀ t ∈ Icc a b, HasDerivAt χ (χ' t) t) (hψ0 : ∀ t ∈ Icc a b, 0 ≤ ψ' t)
    (hχ0 : ∀ t ∈ Icc a b, 0 ≤ χ' t) (h : ∀ t ∈ Icc a b, E' t ≤ ψ' t * E t + χ' t) :
    E b ≤ (E a + (χ b - χ a)) * exp (ψ b - ψ a) := by
  have := le_mul_exp_of_deriv_le (f := fun t => E t + (χ b - χ t))
    (f' := fun t => E' t + -χ' t) hab (fun t ht => (hE t ht).add ((hχ t ht).const_sub (χ b))) hψ
    (fun t ht => by
      have h1 : χ t ≤ χ b := le_of_deriv_nonneg ht.2
        (fun s hs => hχ s ⟨ht.1.trans hs.1, hs.2⟩) (fun s hs => hχ0 s ⟨ht.1.trans hs.1, hs.2⟩)
      have h2 := mul_nonneg (hψ0 t ht) (sub_nonneg.2 h1)
      have h3 := h t ht
      linarith)
  simpa using this

/-! ### Pointwise estimates -/

/-- Derivative of `nrm` in the direction `(n1, n2)`. -/
def crs (d1 d2 n1 n2 : ℝ) : ℝ := (2 * d1 - d2 / 2) * n1 + (d2 - d1 / 2) * n2

theorem crs_hom_le {ξ h d1 d2 M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (hξ : |ξ| ≤ M * u)
    (hh : |h| ≤ M * u) (hd : |d1| ≤ u) :
    crs d1 d2 (-(ξ + d1) * d2 - h * d1) ((2 * ξ + d1) * d1) ≤ 100 * (M + 1) * u * nrm d1 d2 := by
  have e : crs d1 d2 (-(ξ + d1) * d2 - h * d1) ((2 * ξ + d1) * d1) =
      (-2 * h - ξ - d1 / 2) * d1 ^ 2 + (-d1 + h / 2) * (d1 * d2) + ((ξ + d1) / 2) * d2 ^ 2 := by
    unfold crs; ring
  rw [e]
  obtain ⟨a1, a2⟩ := abs_le.1 hξ
  obtain ⟨b1, b2⟩ := abs_le.1 hh
  obtain ⟨c1, c2⟩ := abs_le.1 hd
  have hMu := mul_nonneg hM hu
  have := quad_le (L := (4 * M + 4) * u) (c1 := -2 * h - ξ - d1 / 2) (c2 := -d1 + h / 2)
    (c3 := (ξ + d1) / 2) (d1 := d1) (d2 := d2) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have := mul_nonneg (show 0 ≤ (M + 1) * u by positivity) (nrm_nonneg d1 d2)
  linarith

/-- Constants. -/
def kD (M : ℝ) : ℝ := 2 * ((M + 1) ^ 2 + 1) * (2 * M + 3)

def kF (M K : ℝ) : ℝ := 3 * ((K + M + 1) * 2 * (2 * M + 5) + 2 * ((M + 1) ^ 2 + 2 + K ^ 2))

theorem crs_force_le {d1 d2 e n1 n2 A B : ℝ} (he : 0 ≤ e) (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1)
    (g1 : |n1| ≤ A) (g2 : |n2| ≤ B) : crs d1 d2 (e * n1) (e * n2) ≤ 3 * e * (A + B) := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have c1 : |2 * d1 - d2 / 2| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have c2 : |d2 - d1 / 2| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have := le_of_abs_le (aadd (amul c1 (apos he le_rfl g1)) (amul c2 (apos he le_rfl g2)))
  unfold crs; linarith

theorem pow_le_W {v : ℝ} (hv : 0 ≤ v) :
    v * v ≤ 1 + v * v * (v * v) ∧ v * v * v ≤ 1 + v * v * (v * v) := by
  have h1 : v * v ≤ 1 + v * v * (v * v) := by nlinarith [sq_nonneg (v * v - 1)]
  refine ⟨h1, ?_⟩
  rcases le_total v 1 with h | h
  · have : v * v * v ≤ v * v := mul_le_of_le_one_right (by positivity) h
    linarith
  · have : v * v * v ≤ v * v * v * v := le_mul_of_one_le_right (by positivity) h
    linarith

/-- Bound on the forcing terms. -/
theorem force_le {v e δ r X q P d1 d2 M K : ℝ} (hv : 0 < v) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hδ : |δ| ≤ 1 / 2) (hr0 : 0 ≤ r) (hr : r ≤ 2) (hX : |X| ≤ M + 1)
    (hq : |q| ≤ M + 1) (hP : |P| ≤ K * v) (h1 : |d1| ≤ 1) (h2 : |d2| ≤ 1) :
    crs d1 d2 (e * pX (1 + δ) (v * v) r X q P) (e * pQ (1 + δ) (v * v) r X q P) ≤
      e * kF M K * (1 + v * v * (v * v)) := by
  obtain ⟨W2, W3⟩ := pow_le_W hv.le
  set W := 1 + v * v * (v * v) with hW
  have hW0 : 0 ≤ W := by positivity
  have W4 : v * v * (v * v) ≤ W := by linarith
  have hc : |2 * q - (1 + δ) - 1| ≤ 2 * M + 5 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hq
    obtain ⟨b1, b2⟩ := abs_le.1 hδ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hw : |1 + δ| ≤ 2 := by
    obtain ⟨b1, b2⟩ := abs_le.1 hδ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have g1 : |pX (1 + δ) (v * v) r X q P| ≤ (K + M + 1) * 2 * (2 * M + 5) * W := by
    have s1 : |v * v * P| ≤ K * W := ale (apos (by positivity) le_rfl hP) (by
      have := mul_le_mul_of_nonneg_left W3 hK; linarith)
    have s2 : |v * v * (v * v) * X| ≤ W * (M + 1) := apos (by positivity) W4 hX
    have := amul (amul (aadd s1 s2) (show |r| ≤ 2 by rwa [abs_of_nonneg hr0])) hc
    unfold pX; rw [abs_neg, sq]; exact ale this (le_of_eq (by ring))
  have g2 : |pQ (1 + δ) (v * v) r X q P| ≤ 2 * ((M + 1) ^ 2 + 2 + K ^ 2) * W := by
    have s1 : |X ^ 2| ≤ (M + 1) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_of_abs_le hX
    have s2 : |P ^ 2| ≤ K ^ 2 * W := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul_of_nonneg_left W2 (sq_nonneg K)
      have := sq_le_of_abs_le hP
      linarith
    have := apos hr0 hr (asub (apos (by positivity) W4 (asub s1 hw)) s2)
    unfold pQ; rw [show (v * v) ^ 2 = v * v * (v * v) by ring]
    exact ale this (le_of_eq (by ring))
  exact (crs_force_le he h1 h2 g1 g2).trans (le_of_eq (by unfold kF; ring))

/-- Bound on the derivative of `X * P`. -/
theorem dXP_le {v u e δ r X q P M : ℝ} (hv : 0 < v) (huv : u * v = 1) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hM : 0 ≤ M) (hδ : |δ| ≤ u) (hr0 : 0 ≤ r) (hr : r ≤ 2) (hX : |X| ≤ M + 1)
    (hq : |q - 1| ≤ (M + 1) * u) (hP : e * P ^ 2 ≤ 1) :
    |v * v * r * (X ^ 2 - e * P ^ 2) * (2 * q - (1 + δ) - 1)| ≤ kD M * v := by
  have s1 : |X ^ 2| ≤ (M + 1) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_of_abs_le hX
  have s2 : |e * P ^ 2| ≤ 1 := by rwa [abs_of_nonneg (by positivity)]
  have hc : |2 * q - (1 + δ) - 1| ≤ (2 * M + 3) * u := by
    obtain ⟨a1, a2⟩ := abs_le.1 hq
    obtain ⟨b1, b2⟩ := abs_le.1 hδ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have := amul (amul (apos (x := v * v) (by positivity) le_rfl
    (show |r| ≤ 2 by rwa [abs_of_nonneg hr0])) (asub s1 s2)) hc
  refine ale this (le_of_eq ?_)
  unfold kD
  linear_combination (2 * ((M + 1) ^ 2 + 1) * (2 * M + 3) * v) * huv

/-! ### Bounds on the reference orbit -/

theorem abs_le_of_sq_le_mul {x N u : ℝ} (hN : 0 ≤ N) (hu : 0 ≤ u) (h : x ^ 2 ≤ N * u ^ 2) :
    |x| ≤ (N + 1) * u := by
  refine abs_le_of_sq_le_sq (h.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg u)

theorem orbit_bounds {G k : ℝ → ℝ} {a : ℝ} (hs : ∀ t, a ≤ t → InnerAt G k t)
    (hG : ∀ t, a ≤ t → 0 < G t) :
    ∃ lo M : ℝ, 0 < lo ∧ lo ≤ 1 ∧ 1 ≤ M ∧ ∀ t, a ≤ t →
      lo ≤ G t ∧ |G t| ≤ M ∧ |k t| ≤ M ∧ |G t - 1| ≤ M * hu t ∧ |k t - 1| ≤ M * hu t := by
  obtain ⟨l0, hi, -, hhi, hbd⟩ := nrm_bounds hs hG
  have hup : ∀ t, a ≤ t → exp t * nrm (G t - 1) (k t - 1) ≤ hi * nrm (G a - 1) (k a - 1) := fun t ht => (hbd t ht).2
  set E := energy (G a) (k a)
  have hE : 0 ≤ E := energy_nonneg _ (hG a le_rfl)
  set N := hi * nrm (G a - 1) (k a - 1)
  have hN : 0 ≤ N := mul_nonneg hhi.le (nrm_nonneg _ _)
  refine ⟨min (exp (-(E + 1))) 1, E + 3 + (4 * N + 1), lt_min (exp_pos _) one_pos,
    min_le_right _ _, by linarith, fun t ht => ?_⟩
  obtain ⟨b1, b2, b3⟩ := box_of_energy_le (hG t ht) (energy_anti hs hG le_rfl ht)
  have hu0 := (hu_pos t).le
  have hNt : nrm (G t - 1) (k t - 1) ≤ N * hu t ^ 2 := by
    have h1 := hup t ht
    have h2 : exp t * hu t ^ 2 = 1 := by
      rw [exp_eq_hv]; linear_combination (hu t * hv t + 1) * hu_mul_hv t
    calc _ = exp t * nrm (G t - 1) (k t - 1) * hu t ^ 2 := by
          linear_combination (-nrm (G t - 1) (k t - 1)) * h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  obtain ⟨n1, n2⟩ := sq_le_nrm (G t - 1) (k t - 1)
  have hle : (4 * N + 1) * hu t ≤ (E + 3 + (4 * N + 1)) * hu t :=
    mul_le_mul_of_nonneg_right (by linarith) hu0
  have hNu := mul_nonneg hN (sq_nonneg (hu t))
  refine ⟨(min_le_left _ _).trans b1, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (hG t ht)]; linarith
  · obtain ⟨c1, c2⟩ := abs_le.1 b3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact ale (abs_le_of_sq_le_mul (N := 4 * N) (by positivity) hu0 (by linarith)) hle
  · exact ale (abs_le_of_sq_le_mul (N := 4 * N) (by positivity) hu0 (by linarith)) hle

/-! ### Derivatives along solutions -/

/-- Weighted energy of the difference. -/
def wE (G k X q : ℝ → ℝ) (t : ℝ) : ℝ := exp t * nrm (X t - G t) (q t - k t)

def wE' (e δ : ℝ) (G k X q P : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp t * (crs (X t - G t) (q t - k t)
      (-(G t - 1 + (X t - G t)) * (q t - k t) - (k t - 1) * (X t - G t))
      ((2 * (G t - 1) + (X t - G t)) * (X t - G t)) +
    crs (X t - G t) (q t - k t) (e * pX (1 + δ) (hv t * hv t) (rr e t) (X t) (q t) (P t))
      (e * pQ (1 + δ) (hv t * hv t) (rr e t) (X t) (q t) (P t)))

def dXP (e δ : ℝ) (X q P : ℝ → ℝ) (t : ℝ) : ℝ :=
  hv t * hv t * rr e t * (X t ^ 2 - e * P t ^ 2) * (2 * q t - (1 + δ) - 1)

theorem hasDerivAt_wE {e δ t : ℝ} {G k X q P : ℝ → ℝ} (hi : InnerAt G k t)
    (hs : SolAt e (1 + δ) X q P t) : HasDerivAt (wE G k X q) (wE' e δ G k X q P t) t := by
  have h1 := hs.1.sub hi.1
  have h2 := hs.2.1.sub hi.2
  have := (hasDerivAt_exp t).mul
    (((h1.pow 2).sub ((h1.mul h2).div_const 2)).add ((h2.pow 2).div_const 2))
  refine this.congr_deriv ?_
  simp only [wE', nrm, crs, fX, fQ, ← exp_eq_hv, Pi.sub_apply, Pi.mul_apply, Pi.add_apply,
    Pi.pow_apply]
  push_cast; ring

theorem hasDerivAt_XP {e δ t : ℝ} {X q P : ℝ → ℝ} (hs : SolAt e (1 + δ) X q P t) :
    HasDerivAt (fun t => X t * P t) (dXP e δ X q P t) t := by
  refine (hs.1.mul hs.2.2).congr_deriv ?_
  simp only [dXP, fX, fP, pX, ← exp_eq_hv]; ring

theorem rr_bounds {e t : ℝ} (he : 0 ≤ e) (h : e * exp t ^ 2 ≤ 1 / 2) :
    0 ≤ rr e t ∧ rr e t ≤ 2 := by
  have h0 : 0 ≤ e * exp t ^ 2 := by positivity
  have h1 : 0 < 1 - e * exp t ^ 2 := by linarith
  refine ⟨inv_nonneg.2 h1.le, ?_⟩
  rw [rr, inv_le_comm₀ h1 two_pos]; linarith

/-! ### The bootstrap -/

/-- Bounds on the reference orbit. -/
structure Orb (G k : ℝ → ℝ) (a lo M : ℝ) : Prop where
  ha : exp a ≤ 1
  lo_pos : 0 < lo
  lo_le : lo ≤ 1
  one_le : 1 ≤ M
  sol : ∀ t, a ≤ t → InnerAt G k t
  bd : ∀ t, a ≤ t →
    lo ≤ G t ∧ |G t| ≤ M ∧ |k t| ≤ M ∧ |G t - 1| ≤ M * hu t ∧ |k t - 1| ≤ M * hu t

def kD' (M : ℝ) : ℝ := kD M + M + 1
def kK (lo M : ℝ) : ℝ := 8 * kD' M / lo
def kE (lo a : ℝ) : ℝ := (lo / 2 * hv a) ^ 2 / 4
def kC (lo M a : ℝ) : ℝ := exp (200 * (M + 1) * hu a) * (4 + 6 * kF M (kK lo M)) + 1
def kρ (lo M a : ℝ) : ℝ := min (min (1 / 2) (1 / (kK lo M ^ 2 + 1))) (kE lo a / (2 * kC lo M a))

/-- The smallness parameter. -/
def small (e δ b : ℝ) : ℝ := e * exp (3 * b) + |δ| * hv b

/-- The bootstrap assumption at time `t`. -/
def Boot (G k X q P : ℝ → ℝ) (a lo M t : ℝ) : Prop :=
  wE G k X q t ≤ kE lo a ∧ |P t| ≤ kK lo M * hv t

section
variable {G k X q P : ℝ → ℝ} {a b lo M e δ : ℝ}

theorem Orb.kD'_pos (o : Orb G k a lo M) : 0 < kD' M := by
  have := o.one_le; unfold kD' kD; positivity

theorem Orb.kK_pos (o : Orb G k a lo M) : 0 < kK lo M := by
  have := o.lo_pos; have := o.kD'_pos; unfold kK; positivity

theorem Orb.kE_pos (o : Orb G k a lo M) : 0 < kE lo a := by
  have := o.lo_pos; have := hv_pos a; unfold kE; positivity

theorem Orb.kF_pos (o : Orb G k a lo M) : 0 < kF M (kK lo M) := by
  have := o.one_le; have := o.kK_pos; unfold kF; positivity

theorem Orb.kC_pos (o : Orb G k a lo M) : 0 < kC lo M a := by
  have := o.kF_pos; unfold kC; positivity

theorem Orb.hv_le (o : Orb G k a lo M) : hv a ≤ 1 := by
  have h := o.ha; rw [exp_eq_hv] at h; nlinarith [hv_pos a]

theorem Orb.le_of_nonneg (o : Orb G k a lo M) (hb : 0 ≤ b) : a ≤ b :=
  (exp_le_one_iff.1 o.ha).trans hb

/-- Consequences of smallness. -/
theorem small_facts (o : Orb G k a lo M) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hθ : small e δ b ≤ kρ lo M a) :
    e + |δ| ≤ small e δ b ∧ small e δ b ≤ 1 / 2 ∧ kK lo M ^ 2 * small e δ b ≤ 1 ∧
      kC lo M a * small e δ b < kE lo a := by
  have h1 : 1 ≤ hv b := one_le_exp (by linarith)
  have h3 : 1 ≤ exp (3 * b) := one_le_exp (by linarith)
  have hθ0 : 0 ≤ small e δ b := by have := hv_pos b; unfold small; positivity
  have r1 : kρ lo M a ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : kρ lo M a ≤ 1 / (kK lo M ^ 2 + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : kρ lo M a ≤ kE lo a / (2 * kC lo M a) := min_le_right _ _
  have hC := o.kC_pos
  have hE := o.kE_pos
  refine ⟨?_, hθ.trans r1, ?_, ?_⟩
  · unfold small
    have := le_mul_of_one_le_right he h3
    have := le_mul_of_one_le_right (abs_nonneg δ) h1
    linarith
  · have := (le_div_iff₀ (by positivity)).1 (hθ.trans r2)
    linarith
  · have := (le_div_iff₀ (by positivity)).1 (hθ.trans r3)
    linarith

theorem small_facts' (hb : 0 ≤ b) (he : 0 ≤ e) {t : ℝ} (ht : t ≤ b) :
    e * exp t ≤ small e δ b ∧ e * exp t ^ 2 ≤ small e δ b ∧ |δ| ≤ small e δ b * hu t := by
  have h3 : 0 ≤ e * exp (3 * b) := by positivity
  have h1 : 0 ≤ |δ| * hv b := mul_nonneg (abs_nonneg _) (hv_pos b).le
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (exp_le_exp.2 (show t ≤ 3 * b by linarith)) he
    unfold small; linarith
  · have := mul_le_mul_of_nonneg_left (exp_le_exp.2 (show t + t ≤ 3 * b by linarith)) he
    rw [exp_add, ← sq] at this
    unfold small; linarith
  · have : |δ| * hv t ≤ small e δ b := by
      have := mul_le_mul_of_nonneg_left (hv_mono ht) (abs_nonneg δ)
      unfold small; linarith
    calc |δ| = |δ| * hv t * hu t := by linear_combination (-|δ|) * hu_mul_hv t
      _ ≤ _ := mul_le_mul_of_nonneg_right this (hu_pos t).le

/-- Pointwise consequences of the bootstrap assumption. -/
theorem boot_diff (o : Orb G k a lo M) {t : ℝ} (ht : a ≤ t) (h : wE G k X q t ≤ kE lo a) :
    |X t - G t| ≤ hu t ∧ |q t - k t| ≤ hu t ∧ |X t - G t| ≤ lo / 2 ∧ |q t - k t| ≤ lo / 2 := by
  have hlo := o.lo_pos
  have hlo1 := o.lo_le
  have hva := o.hv_le
  have hva0 := hv_pos a
  set m := lo / 2 * hv a with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := by rw [hm]; nlinarith
  have hmu : m * hu t ≤ lo / 2 := by
    calc m * hu t ≤ m * hu a := mul_le_mul_of_nonneg_left (hu_anti ht) hm0
      _ = lo / 2 := by rw [hm]; linear_combination (lo / 2) * hu_mul_hv a
  have hn : nrm (X t - G t) (q t - k t) * 4 ≤ (m * hu t) ^ 2 := by
    have h2 : exp t * hu t ^ 2 = 1 := by
      rw [exp_eq_hv]; linear_combination (hu t * hv t + 1) * hu_mul_hv t
    have h3 : wE G k X q t * 4 ≤ m ^ 2 := by unfold kE at h; rw [hm]; linarith
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (hu t))
    unfold wE at this
    calc _ = exp t * nrm (X t - G t) (q t - k t) * 4 * hu t ^ 2 := by
          linear_combination (-(nrm (X t - G t) (q t - k t) * 4)) * h2
      _ ≤ _ := by linarith
  obtain ⟨n1, n2⟩ := sq_le_nrm (X t - G t) (q t - k t)
  have hnn := nrm_nonneg (X t - G t) (q t - k t)
  have hpos : 0 ≤ m * hu t := mul_nonneg hm0 (hu_pos t).le
  have d1 : |X t - G t| ≤ m * hu t := abs_le_of_sq_le_sq (by linarith) hpos
  have d2 : |q t - k t| ≤ m * hu t := abs_le_of_sq_le_sq (by linarith) hpos
  have hmu1 : m * hu t ≤ hu t := mul_le_of_le_one_left (hu_pos t).le hm1
  exact ⟨d1.trans hmu1, d2.trans hmu1, d1.trans hmu, d2.trans hmu⟩

theorem boot_box (o : Orb G k a lo M) {t : ℝ} (ht : a ≤ t) (h : wE G k X q t ≤ kE lo a) :
    lo / 2 ≤ X t ∧ |X t| ≤ M + 1 ∧ |q t| ≤ M + 1 := by
  obtain ⟨-, -, d1, d2⟩ := boot_diff o ht h
  obtain ⟨b1, b2, b3, -, -⟩ := o.bd t ht
  have := o.lo_le
  have := o.lo_pos
  refine ⟨by linarith [(abs_le.1 d1).1], ?_, ?_⟩
  · exact ale (by simpa using aadd b2 d1) (by linarith)
  · exact ale (by simpa using aadd b3 d2) (by linarith)

/-- Differential inequalities under the bootstrap assumption. -/
theorem boot_deriv (o : Orb G k a lo M) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hθ : small e δ b ≤ kρ lo M a) {t : ℝ} (ht : t ∈ Icc a b) (h : Boot G k X q P a lo M t) :
    wE' e δ G k X q P t ≤ 100 * (M + 1) * hu t * wE G k X q t +
        e * kF M (kK lo M) * (exp t + 3 * exp (3 * t)) ∧
      |dXP e δ X q P t| ≤ kD' M * hv t := by
  obtain ⟨f1, f2, f3, -⟩ := small_facts o hb he hθ
  obtain ⟨g1, g2, g3⟩ := small_facts' (δ := δ) hb he ht.2
  obtain ⟨d1, d2, d3, d4⟩ := boot_diff o ht.1 h.1
  obtain ⟨-, bX, bq⟩ := boot_box o ht.1 h.1
  obtain ⟨-, -, -, bG, bk⟩ := o.bd t ht.1
  obtain ⟨r0, r2⟩ := rr_bounds he (g2.trans f2)
  have hM : 0 ≤ M := by linarith [o.one_le]
  have hlo1 := o.lo_le
  have hu0 := (hu_pos t).le
  have hv0 := hv_pos t
  have hK := o.kK_pos
  have hδ : |δ| ≤ 1 / 2 := by linarith
  constructor
  · have c1 := crs_hom_le (d2 := q t - k t) hM hu0 bG bk d1
    have c2 := force_le hv0 he hM hK.le hδ r0 r2 bX bq h.2 (d3.trans (by linarith))
      (d4.trans (by linarith))
    have := mul_le_mul_of_nonneg_left (add_le_add c1 c2) (exp_pos t).le
    have hF : 0 ≤ e * kF M (kK lo M) * exp (3 * t) := by have := o.kF_pos; positivity
    unfold wE' wE
    rw [exp3_eq_hv] at hF ⊢
    rw [exp_eq_hv] at this ⊢
    linarith
  · have hq : |q t - k t + (k t - 1)| ≤ hu t + M * hu t := aadd d2 bk
    rw [sub_add_sub_cancel] at hq
    have hδ' : |δ| ≤ hu t := g3.trans (mul_le_of_le_one_left hu0 (by linarith))
    have hP : e * P t ^ 2 ≤ 1 := by
      have p1 := mul_le_mul_of_nonneg_left (sq_le_of_abs_le h.2) he
      have p2 := mul_le_mul_of_nonneg_left g1 (sq_nonneg (kK lo M))
      rw [exp_eq_hv] at p2
      linarith
    exact ale (dXP_le hv0 (hu_mul_hv t) hu0 he hM hδ' r0 r2 bX (ale hq (by linarith)) hP)
      (mul_le_mul_of_nonneg_right (by unfold kD'; linarith) hv0.le)

/-- The energy bound on a subinterval. -/
theorem boot_energy (o : Orb G k a lo M) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hθ : small e δ b ≤ kρ lo M a) (i1 : |X a - G a| ≤ e + |δ|) (i2 : |q a - k a| ≤ e + |δ|)
    {t : ℝ} (ht : t ∈ Icc a b) (h : ∀ s ∈ Icc a t, Boot G k X q P a lo M s)
    (hs : ∀ s ∈ Icc a t, SolAt e (1 + δ) X q P s) :
    wE G k X q t ≤ (kC lo M a - 1) * small e δ b := by
  obtain ⟨f1, f2, -, -⟩ := small_facts o hb he hθ
  have hM : 0 ≤ M := by linarith [o.one_le]
  have hF := o.kF_pos
  set F := e * kF M (kK lo M) with hFdef
  have hF0 : 0 ≤ F := by positivity
  set κ := 200 * (M + 1) with hκ
  have key := gronwall_forced (E := wE G k X q) (E' := wE' e δ G k X q P)
    (ψ := fun s => -κ * hu s) (ψ' := fun s => 100 * (M + 1) * hu s)
    (χ := fun s => F * (exp s + exp (3 * s))) (χ' := fun s => F * (exp s + 3 * exp (3 * s)))
    ht.1 (fun s hs' => hasDerivAt_wE (o.sol s hs'.1) (hs s hs'))
    (fun s _ => ((hasDerivAt_hu s).const_mul (-κ)).congr_deriv (by rw [hκ]; ring))
    (fun s _ => ((hasDerivAt_exp s).add (hasDerivAt_exp_mul 3 s)).const_mul F)
    (fun s _ => by have := hu_pos s; positivity) (fun s _ => by positivity)
    (fun s hs' => (boot_deriv o hb he hθ ⟨hs'.1, hs'.2.trans ht.2⟩ (h s hs')).1)
  have hθ0 : 0 ≤ small e δ b := le_trans (by positivity) f1
  have hE0 : 0 ≤ wE G k X q a := mul_nonneg (exp_pos _).le (nrm_nonneg _ _)
  have hEa : wE G k X q a ≤ 4 * small e δ b := by
    have s1 := sq_le_of_abs_le i1
    have s2 := sq_le_of_abs_le i2
    have s3 := nrm_le (X a - G a) (q a - k a)
    have s4 : wE G k X q a ≤ nrm (X a - G a) (q a - k a) :=
      mul_le_of_le_one_left (nrm_nonneg _ _) o.ha
    have s5 : (e + |δ|) ^ 2 ≤ e + |δ| := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    linarith
  have hχ : F * (exp t + exp (3 * t)) - F * (exp a + exp (3 * a)) ≤
      6 * kF M (kK lo M) * small e δ b := by
    have s1 : exp t ≤ exp (3 * b) := exp_le_exp.2 (by linarith [ht.2])
    have s2 : exp (3 * t) ≤ exp (3 * b) := exp_le_exp.2 (by linarith [ht.2])
    have s3 := mul_le_mul_of_nonneg_left (add_le_add s1 s2) hF0
    have s4 : 0 ≤ F * (exp a + exp (3 * a)) := by positivity
    have s5 : e * exp (3 * b) ≤ small e δ b := by
      have : 0 ≤ |δ| * hv b := mul_nonneg (abs_nonneg _) (hv_pos b).le
      unfold small; linarith
    have s6 := mul_le_mul_of_nonneg_left s5 hF.le
    have s7 := mul_nonneg hF.le hθ0
    rw [hFdef] at s3 ⊢
    rw [hFdef] at s4
    linarith
  have hχ0 : 0 ≤ F * (exp t + exp (3 * t)) - F * (exp a + exp (3 * a)) := by
    have := ht.1
    rw [sub_nonneg]; gcongr
  have hψ : exp (-κ * hu t - -κ * hu a) ≤ exp (κ * hu a) := by
    apply exp_le_exp.2
    have : 0 ≤ κ * hu t := mul_nonneg (by positivity) (hu_pos t).le
    linarith
  calc _ ≤ _ := key
    _ ≤ ((4 + 6 * kF M (kK lo M)) * small e δ b) * exp (κ * hu a) :=
      mul_le_mul (by linarith) hψ (exp_pos _).le (by positivity)
    _ = _ := by unfold kC; rw [hκ]; ring

/-- The bound on `P` on a subinterval. -/
theorem boot_P (o : Orb G k a lo M) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hθ : small e δ b ≤ kρ lo M a) (i3 : |P a| ≤ exp a)
    {t : ℝ} (ht : t ∈ Icc a b) (h : ∀ s ∈ Icc a t, Boot G k X q P a lo M s)
    (hs : ∀ s ∈ Icc a t, SolAt e (1 + δ) X q P s) :
    |P t| ≤ kK lo M / 2 * hv t := by
  have hM : 0 ≤ M := by linarith [o.one_le]
  have hlo := o.lo_pos
  have hD := o.kD'_pos
  have hva := hv_pos a
  have hvt := hv_pos t
  have key := norm_sub_le_of_deriv_le (f := fun s => X s * P s) (f' := dXP e δ X q P)
    (ψ := fun s => 2 * kD' M * hv s) (ψ' := fun s => kD' M * hv s) ht.1
    (fun s hs' => hasDerivAt_XP (hs s hs'))
    (fun s _ => ((hasDerivAt_hv s).const_mul _).congr_deriv (by ring))
    (fun s hs' => (boot_deriv o hb he hθ ⟨hs'.1, hs'.2.trans ht.2⟩ (h s hs')).2)
  rw [Real.norm_eq_abs] at key
  have hPa : |P a| ≤ hv a := by
    refine i3.trans ?_
    rw [exp_eq_hv]; exact mul_le_of_le_one_left hva.le o.hv_le
  have h0 : |X a * P a| ≤ 2 * kD' M * hv a := by
    refine ale (amul (boot_box o le_rfl (h a ⟨le_rfl, ht.1⟩).1).2.1 hPa)
      (mul_le_mul_of_nonneg_right ?_ hva.le)
    have : 0 ≤ kD M := by unfold kD; positivity
    unfold kD'; linarith
  have h1 : |X t * P t| ≤ 2 * kD' M * hv t :=
    ale (by simpa using aadd key h0) (by linarith)
  have hX := (boot_box o ht.1 (h t ⟨ht.1, le_rfl⟩).1).1
  rw [abs_mul, abs_of_pos (show 0 < X t by linarith)] at h1
  have h2 : lo / 2 * |P t| ≤ 2 * kD' M * hv t :=
    (mul_le_mul_of_nonneg_right hX (abs_nonneg _)).trans h1
  have h3 : kK lo M / 2 * hv t * (lo / 2) = 2 * kD' M * hv t := by
    unfold kK; field_simp; ring
  refine le_of_mul_le_mul_left ?_ (half_pos hlo)
  linarith

theorem boot_init (o : Orb G k a lo M) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hθ : small e δ b ≤ kρ lo M a) (i1 : |X a - G a| ≤ e + |δ|) (i2 : |q a - k a| ≤ e + |δ|)
    (i3 : |P a| ≤ exp a) : Boot G k X q P a lo M a := by
  obtain ⟨f1, f2, -, f4⟩ := small_facts o hb he hθ
  have hF := o.kF_pos
  have hM : 0 ≤ M := by linarith [o.one_le]
  have hlo := o.lo_pos
  have hlo1 := o.lo_le
  have hva := hv_pos a
  constructor
  · have s1 := sq_le_of_abs_le i1
    have s2 := sq_le_of_abs_le i2
    have s3 := nrm_le (X a - G a) (q a - k a)
    have s4 : wE G k X q a ≤ nrm (X a - G a) (q a - k a) :=
      mul_le_of_le_one_left (nrm_nonneg _ _) o.ha
    have s5 : (e + |δ|) ^ 2 ≤ e + |δ| := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) (by linarith)
    have s6 : 4 ≤ kC lo M a := by
      have : 1 ≤ exp (200 * (M + 1) * hu a) := one_le_exp (by have := hu_pos a; positivity)
      have := le_mul_of_one_le_left (show 0 ≤ 4 + 6 * kF M (kK lo M) by positivity) this
      unfold kC; linarith
    have s7 := mul_le_mul_of_nonneg_right s6 (le_trans (by positivity) f1)
    linarith
  · have s1 : exp a ≤ hv a := by rw [exp_eq_hv]; exact mul_le_of_le_one_left hva.le o.hv_le
    have s2 : 1 ≤ kK lo M := by
      have : 0 ≤ kD M := by unfold kD; positivity
      rw [kK, le_div_iff₀ hlo]; unfold kD'; linarith
    exact (i3.trans s1).trans (le_mul_of_one_le_left hva.le s2)

end

theorem continuousOn_boot {G k X q P : ℝ → ℝ} {I : Set ℝ} {E K : ℝ} (hK : 0 < K)
    (cG : ContinuousOn G I) (ck : ContinuousOn k I)
    (cX : Continuous X) (cq : Continuous q) (cP : Continuous P) :
    ContinuousOn (fun t => max (wE G k X q t / E) (|P t| / (K * hv t))) I := by
  have d1 : ContinuousOn (fun t => X t - G t) I := cX.continuousOn.sub cG
  have d2 : ContinuousOn (fun t => q t - k t) I := cq.continuousOn.sub ck
  have n : ContinuousOn (fun t => nrm (X t - G t) (q t - k t)) I :=
    ((d1.pow 2).sub ((d1.mul d2).div_const 2)).add ((d2.pow 2).div_const 2)
  have w : ContinuousOn (wE G k X q) I := continuous_exp.continuousOn.mul n
  have cv : Continuous hv := continuous_exp.comp (continuous_const.mul continuous_id)
  have r : ContinuousOn (fun t => |P t| / (K * hv t)) I :=
    (cP.abs.div (continuous_const.mul cv) (fun t => (mul_pos hK (hv_pos t)).ne')).continuousOn
  exact (w.div_const E).sup r

/-- **Shadowing estimate.** -/
theorem shadow_estimate {G k : ℝ → ℝ} {a : ℝ} (ha : exp a ≤ 1)
    (hs : ∀ t, a ≤ t → InnerAt G k t) (hG : ∀ t, a ≤ t → 0 < G t) :
    ∃ B K C ρ : ℝ, 0 < B ∧ 0 < K ∧ 0 < C ∧ 0 < ρ ∧
      ∀ (e δ b : ℝ) (X q P : ℝ → ℝ), 0 ≤ b → 0 ≤ e → small e δ b ≤ ρ →
        Continuous X → Continuous q → Continuous P →
        |X a - G a| ≤ e + |δ| → |q a - k a| ≤ e + |δ| → |P a| ≤ exp a →
        (∀ t ∈ Icc a b, |X t| ≤ B → |q t| ≤ B → |P t| ≤ K * hv t → SolAt e (1 + δ) X q P t) →
        (∀ t ∈ Icc a b, SolAt e (1 + δ) X q P t) ∧
          wE G k X q b ≤ C * small e δ b ∧ |P b| ≤ K * hv b := by
  obtain ⟨lo, M, hlo, hlo1, hM, hbd⟩ := orbit_bounds hs hG
  have o : Orb G k a lo M := ⟨ha, hlo, hlo1, hM, hs, hbd⟩
  have hK := o.kK_pos
  have hE := o.kE_pos
  have hC := o.kC_pos
  refine ⟨M + 1, kK lo M, kC lo M a, kρ lo M a, by linarith, hK, hC, by unfold kρ; positivity,
    fun e δ b X q P hb he hθ cX cq cP i1 i2 i3 hsol => ?_⟩
  have hab := o.le_of_nonneg hb
  obtain ⟨f1, -, -, f4⟩ := small_facts o hb he hθ
  have hθ0 : 0 ≤ small e δ b := le_trans (by positivity) f1
  have sol : ∀ t ∈ Icc a b, Boot G k X q P a lo M t → SolAt e (1 + δ) X q P t := fun t ht h =>
    hsol t ht (boot_box o ht.1 h.1).2.1 (boot_box o ht.1 h.1).2.2 h.2
  let g : ℝ → ℝ := fun t => max (wE G k X q t / kE lo a) (|P t| / (kK lo M * hv t))
  have hKv : ∀ t, 0 < kK lo M * hv t := fun t => mul_pos hK (hv_pos t)
  have ofg : ∀ t, g t ≤ 1 → Boot G k X q P a lo M t := fun t h =>
    ⟨(div_le_one hE).1 (le_of_max_le_left h), (div_le_one (hKv t)).1 (le_of_max_le_right h)⟩
  have cG : ContinuousOn G (Icc a b) := fun t ht =>
    (hs t ht.1).1.continuousAt.continuousWithinAt
  have ck : ContinuousOn k (Icc a b) := fun t ht =>
    (hs t ht.1).2.continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := continuousOn_boot hK cG ck cX cq cP
  have init := boot_init o hb he hθ i1 i2 i3
  have sub : ∀ t ∈ Icc a b, ∀ s ∈ Icc a t, s ∈ Icc a b := fun t ht s h => ⟨h.1, h.2.trans ht.2⟩
  have boot := bootstrap_lt (M := 1) cg
    (max_le ((div_le_one hE).2 init.1) ((div_le_one (hKv a)).2 init.2)) (fun t ht h => by
      have hB := fun s hs => ofg s (h s hs)
      have hS := fun s hs => sol s (sub t ht s hs) (hB s hs)
      have e1 := boot_energy o hb he hθ i1 i2 ht hB hS
      have e2 := boot_P o hb he hθ i3 ht hB hS
      refine max_lt ((div_lt_one hE).2 (by linarith)) ((div_lt_one (hKv t)).2 ?_)
      linarith [hKv t])
  have hB := fun s hs => ofg s (boot s hs).le
  have hS := fun s hs => sol s hs (hB s hs)
  have hbb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨hS, ?_, (hB b hbb).2⟩
  have := boot_energy o hb he hθ i1 i2 hbb hB hS
  linarith

end

end WaveMapProof.Fwd
end

end
