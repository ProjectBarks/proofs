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

public import WaveKinetic.Interface

/-!
# The collision kernel

Pointwise theory of the symmetrized collision kernel and of the ramp kernel.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false

@[expose] public section

section
/-! ## Pointwise theory of the symmetrized collision kernel (Section 2 of `PROOF.md`).
`a ≤ b ≤ c` are the entries of a triple in increasing order. -/

namespace WaveKinetic.Ramp

open Real

noncomputable section

/-! ### Sorting -/

/-- The increasing rearrangement of a triple. -/
def sort3 (x y z : ℝ) : ℝ × ℝ × ℝ :=
  if x ≤ y then
    if y ≤ z then (x, y, z) else if x ≤ z then (x, z, y) else (z, x, y)
  else
    if x ≤ z then (y, x, z) else if y ≤ z then (y, z, x) else (z, y, x)

def lo3 (x y z : ℝ) : ℝ := (sort3 x y z).1
def mid3 (x y z : ℝ) : ℝ := (sort3 x y z).2.1
def hi3 (x y z : ℝ) : ℝ := (sort3 x y z).2.2

/-- Induction principle for sorted triples. -/
theorem sort3_ind {P : ℝ → ℝ → ℝ → Prop} (x y z : ℝ)
    (h1 : x ≤ y → y ≤ z → P x y z) (h2 : x ≤ z → z ≤ y → P x z y)
    (h3 : z ≤ x → x ≤ y → P z x y) (h4 : y ≤ x → x ≤ z → P y x z)
    (h5 : y ≤ z → z ≤ x → P y z x) (h6 : z ≤ y → y ≤ x → P z y x) :
    P (lo3 x y z) (mid3 x y z) (hi3 x y z) := by
  unfold lo3 mid3 hi3 sort3
  split_ifs <;> simp only <;> first
    | (apply h1 <;> linarith) | (apply h2 <;> linarith) | (apply h3 <;> linarith)
    | (apply h4 <;> linarith) | (apply h5 <;> linarith) | (apply h6 <;> linarith)

theorem sort3_le (x y z : ℝ) : lo3 x y z ≤ mid3 x y z ∧ mid3 x y z ≤ hi3 x y z :=
  sort3_ind (P := fun a b c => a ≤ b ∧ b ≤ c) x y z
    (fun h k => ⟨h, k⟩) (fun h k => ⟨h, k⟩) (fun h k => ⟨h, k⟩)
    (fun h k => ⟨h, k⟩) (fun h k => ⟨h, k⟩) (fun h k => ⟨h, k⟩)

theorem sort3_self {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : sort3 a b c = (a, b, c) := by
  simp [sort3, hab, hbc]

/-! ### Weights -/

/-- `1 / √(b c)`; zero when `b = 0`. -/
def w1 (b c : ℝ) : ℝ := 1 / √(b * c)

/-- `√((a+b-c)₊ / (a b c))`; zero when `a + b ≤ c` or `a = 0`. -/
def w2 (a b c : ℝ) : ℝ := √((a + b - c) / (a * b * c))

theorem w1_nonneg (b c : ℝ) : 0 ≤ w1 b c := by unfold w1; positivity
theorem w2_nonneg (a b c : ℝ) : 0 ≤ w2 a b c := sqrt_nonneg _

section sorted
variable {a b c : ℝ}

theorem w1_eq_zero (hb : b = 0) : w1 b c = 0 := by simp [w1, hb]

theorem w2_eq_zero (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (he : a + b - c ≤ 0) :
    w2 a b c = 0 := by
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  exact sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg he (by positivity))

theorem w2_pos_imp (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h : w2 a b c ≠ 0) :
    0 < a + b - c ∧ 0 < a ∧ 0 < b ∧ 0 < c := by
  have he : 0 < a + b - c := by
    by_contra hn; exact h (w2_eq_zero ha hab hbc (not_lt.1 hn))
  have ha' : 0 < a := by linarith
  exact ⟨he, ha', by linarith, by linarith⟩

theorem w2_eq (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    w2 a b c = √((a + b - c) / a) * w1 b c := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  rw [w2, w1, ← div_eq_mul_one_div, ← sqrt_div' _ (by positivity), div_div, mul_assoc]

theorem w2_le_w1 (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : w2 a b c ≤ w1 b c := by
  by_cases h : w2 a b c = 0
  · rw [h]; exact w1_nonneg _ _
  obtain ⟨he, ha', -, -⟩ := w2_pos_imp ha hab hbc h
  rw [w2_eq ha' hab hbc]
  refine mul_le_of_le_one_left (w1_nonneg _ _) ?_
  rw [sqrt_le_one, div_le_one ha']; linarith

/-- `t / √(b c) ≤ t / b` for `t ≥ 0`. -/
theorem w1_mul_le (hb : 0 ≤ b) (hbc : b ≤ c) {t : ℝ} (ht : 0 ≤ t) : w1 b c * t * b ≤ t := by
  rcases hb.eq_or_lt with h | hb
  · rw [w1_eq_zero h.symm]; simpa using ht
  have hc : 0 < c := hb.trans_le hbc
  have hs : b ≤ √(b * c) := le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √(b * c) := hb.trans_le hs
  unfold w1
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hs0]
  exact mul_le_mul_of_nonneg_left hs ht

theorem w1_mul_le_one (hb : 0 ≤ b) (hbc : b ≤ c) {t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    w1 b c * t ≤ 1 := by
  rcases hb.eq_or_lt with h | hb
  · rw [w1_eq_zero h.symm]; simp
  exact le_of_mul_le_mul_right (by simpa using (w1_mul_le hb.le hbc ht).trans htb) hb

/-- `t / √(b c) ≤ (3/2) t / c` when `c ≤ 2 b`. -/
theorem w1_mul_le_far (hc : 0 < c) (hb : c ≤ 2 * b) {t : ℝ} (ht : 0 ≤ t) :
    w1 b c * t ≤ 3 / 2 * (t / c) := by
  have hb0 : 0 < b := by linarith
  have hs : 2 / 3 * c ≤ √(b * c) := le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √(b * c) := lt_of_lt_of_le (by positivity) hs
  unfold w1
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hs0]
  calc t = 3 / 2 * (t / c) * (2 / 3 * c) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The kernels on sorted triples -/

/-- The second difference `φ(c+d) + φ(c-d) - 2φ(c)`. -/
def diff1 (φ : ℝ → ℝ) (a b c : ℝ) : ℝ := φ (c + (b - a)) + φ (c - (b - a)) - 2 * φ c

/-- The difference `φ(c) + φ(e) - φ(a) - φ(b)`. -/
def diff2 (φ : ℝ → ℝ) (a b c : ℝ) : ℝ := φ c + φ (a + b - c) - φ a - φ b

/-- Formula (2.1). -/
def Ks (φ : ℝ → ℝ) (a b c : ℝ) : ℝ := (w1 b c * diff1 φ a b c + w2 a b c * diff2 φ a b c) / 3

def ramp (r x : ℝ) : ℝ := max (r - x) 0

/-- The tent `T_r`. -/
def tent (r a b c : ℝ) : ℝ := max (b - a - |r - c|) 0

/-- The trapezoid `Π_r`. -/
def trap (r a b c : ℝ) : ℝ := max (min (r - (a + b - c)) (min (c - b) (c - r))) 0

/-- Formula (2.2). -/
def ks (r a b c : ℝ) : ℝ := (w1 b c * tent r a b c + w2 a b c * trap r a b c) / 3

theorem tent_nonneg (r a b c : ℝ) : 0 ≤ tent r a b c := le_max_right _ _
theorem trap_nonneg (r a b c : ℝ) : 0 ≤ trap r a b c := le_max_right _ _

theorem ks_nonneg (r a b c : ℝ) : 0 ≤ ks r a b c := by
  have := mul_nonneg (w1_nonneg b c) (tent_nonneg r a b c)
  have := mul_nonneg (w2_nonneg a b c) (trap_nonneg r a b c)
  unfold ks; linarith

theorem diff1_ramp (r : ℝ) (hab : a ≤ b) : diff1 (ramp r) a b c = tent r a b c := by
  unfold diff1 ramp tent
  rcases le_total r c with h | h
  · rw [abs_of_nonpos (by linarith)]
    simp only [max_def]; split_ifs <;> linarith
  · rw [abs_of_nonneg (by linarith)]
    simp only [max_def]; split_ifs <;> linarith

theorem diff2_ramp (r : ℝ) (hab : a ≤ b) (hbc : b ≤ c) : diff2 (ramp r) a b c = trap r a b c := by
  unfold diff2 ramp trap
  simp only [max_def, min_def]; split_ifs <;> linarith

theorem Ks_ramp (r : ℝ) (hab : a ≤ b) (hbc : b ≤ c) : Ks (ramp r) a b c = ks r a b c := by
  rw [Ks, ks, diff1_ramp r hab, diff2_ramp r hab hbc]

/-! ### Shape of tent and trapezoid -/

theorem tent_le (r : ℝ) (hab : a ≤ b) : tent r a b c ≤ b - a :=
  max_le (by linarith [abs_nonneg (r - c)]) (by linarith)

theorem tent_pos {r : ℝ} (h : 0 < tent r a b c) :
    c - (b - a) < r ∧ r < c + (b - a) ∧ tent r a b c ≤ r - (c - (b - a)) := by
  unfold tent at *
  rcases lt_max_iff.1 h with h | h
  · have h1 := le_abs_self (r - c)
    have h2 := neg_le_abs (r - c)
    exact ⟨by linarith, by linarith, max_le (by linarith) (by linarith)⟩
  · exact absurd h (lt_irrefl _)

theorem trap_le (r : ℝ) (hbc : b ≤ c) : trap r a b c ≤ c - b :=
  max_le ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)

theorem trap_pos {r : ℝ} (h : 0 < trap r a b c) :
    a + b - c < r ∧ r < c ∧ trap r a b c ≤ r - (a + b - c) := by
  unfold trap at *
  rcases lt_max_iff.1 h with h | h
  · simp only [lt_min_iff] at h
    exact ⟨by linarith, by linarith, max_le (min_le_left _ _) (by linarith)⟩
  · exact absurd h (lt_irrefl _)

theorem trap_term_le_one (r : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    w2 a b c * trap r a b c ≤ 1 := by
  by_cases h : w2 a b c = 0
  · simp [h]
  obtain ⟨he, -⟩ := w2_pos_imp ha hab hbc h
  exact (mul_le_mul_of_nonneg_right (w2_le_w1 ha hab hbc) (trap_nonneg _ _ _ _)).trans
    (w1_mul_le_one (ha.trans hab) hbc (trap_nonneg _ _ _ _) ((trap_le r hbc).trans (by linarith)))

/-! ### Lemma 2.1 -/

theorem ks_le_one (r : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) : ks r a b c ≤ 1 := by
  have h1 := w1_mul_le_one (ha.trans hab) hbc (tent_nonneg r a b c)
    ((tent_le (c := c) r hab).trans (by linarith))
  have h2 := trap_term_le_one r ha hab hbc
  unfold ks; linarith

theorem tent_eq_zero {r : ℝ} (h : r ≤ c - (b - a) ∨ c + (b - a) ≤ r) : tent r a b c = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) (tent_nonneg _ _ _ _)
  obtain ⟨h1, h2, -⟩ := tent_pos hp
  rcases h with h | h <;> linarith

theorem trap_eq_zero {r : ℝ} (h : r ≤ a + b - c ∨ c ≤ r) : trap r a b c = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) (trap_nonneg _ _ _ _)
  obtain ⟨h1, h2, -⟩ := trap_pos hp
  rcases h with h | h <;> linarith

theorem ks_eq_zero {r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h : 2 * c ≤ r) : ks r a b c = 0 := by
  rw [ks, tent_eq_zero (Or.inr (by linarith)), trap_eq_zero (Or.inr (by linarith))]; simp

/-- `θ_r(a) = min 1 √(r/a)` for `r > 0`, equal to `1` at `a = 0`. -/
def theta (r a : ℝ) : ℝ := √(r / max a r)

theorem theta_of_le {r : ℝ} (hr : 0 < r) (h : a ≤ r) : theta r a = 1 := by
  rw [theta, max_eq_right h, div_self hr.ne', sqrt_one]

theorem theta_of_ge {r : ℝ} (h : r ≤ a) : theta r a = √(r / a) := by
  rw [theta, max_eq_left h]

theorem theta_nonneg (r a : ℝ) : 0 ≤ theta r a := sqrt_nonneg _

theorem theta_le_one {r : ℝ} (hr : 0 < r) (a : ℝ) : theta r a ≤ 1 := by
  rw [theta, sqrt_le_one, div_le_one (hr.trans_le (le_max_right _ _))]; exact le_max_right _ _

theorem theta_mono {r r' : ℝ} (hr : 0 < r) (h : r ≤ r') (a : ℝ) : theta r a ≤ theta r' a := by
  rcases le_total a r' with h1 | h1
  · rw [theta_of_le (hr.trans_le h) h1]; exact theta_le_one hr a
  · rw [theta_of_ge h1, theta_of_ge (h.trans h1)]
    have : 0 < a := (hr.trans_le h).trans_le h1
    gcongr

theorem theta_anti {r : ℝ} (hr : 0 < r) (h : a ≤ b) : theta r b ≤ theta r a := by
  have : 0 < max a r := hr.trans_le (le_max_right _ _)
  unfold theta; gcongr

theorem sqrt_div_le_theta {r e : ℝ} (hr : 0 < r) (ha : 0 < a) (hea : e ≤ a) (her : e ≤ r) :
    √(e / a) ≤ theta r a := by
  rcases le_total a r with h | h
  · rw [theta_of_le hr h, sqrt_le_one, div_le_one ha]; exact hea
  · rw [theta_of_ge h]; gcongr

/-- Far-field bound on the first weight times a quantity bounded by `t`. -/
theorem far_tent {r t : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hbc : b ≤ c) (hc : 2 * r ≤ c) (hact : c - (b - a) < r)
    (ht : 0 ≤ t) : c < 2 * b ∧ w1 b c * t ≤ 3 / 2 * (t / c) * theta r a := by
  rw [theta_of_le hr (by linarith), mul_one]
  exact ⟨by linarith, w1_mul_le_far (by linarith) (by linarith) ht⟩

theorem far_trap {r t : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 2 * r ≤ c) (hw : w2 a b c ≠ 0) (hact : a + b - c ≤ r) (ht : 0 ≤ t) :
    c < 2 * b ∧ w2 a b c * t ≤ 3 / 2 * (t / c) * theta r a := by
  obtain ⟨he, ha', -, hc'⟩ := w2_pos_imp ha hab hbc hw
  refine ⟨by linarith, ?_⟩
  rw [w2_eq ha' hab hbc, mul_assoc, mul_comm]
  exact mul_le_mul (w1_mul_le_far hc' (by linarith) ht)
    (sqrt_div_le_theta hr ha' (by linarith) hact) (sqrt_nonneg _)
    (by have : 0 ≤ t / c := by positivity
        positivity)

/-- Lemma 2.1 (ii). -/
theorem ks_far {r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 2 * r ≤ c) : ks r a b c ≤ (if c < 2 * b then r / c * theta r a else 0) := by
  have hc0 : 0 < c := by linarith
  have key : ∀ {w t : ℝ}, 0 ≤ t → (0 < t → w ≠ 0 → c < 2 * b ∧ t ≤ r ∧
      w * t ≤ 3 / 2 * (t / c) * theta r a) →
      w * t ≤ (if c < 2 * b then 3 / 2 * (r / c) * theta r a else 0) := by
    intro w t ht H
    have hθ := theta_nonneg r a
    have hR : 0 ≤ (if c < 2 * b then 3 / 2 * (r / c) * theta r a else 0) := by
      split_ifs <;> positivity
    rcases ht.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hR
    by_cases hw : w = 0
    · rw [hw, zero_mul]; exact hR
    obtain ⟨hb, htr, hle⟩ := H h hw
    rw [ite_eq_left hb]
    refine hle.trans ?_
    gcongr
  have h1 := key (w := w1 b c) (tent_nonneg r a b c) fun h _ => by
    obtain ⟨h1, -, h3⟩ := tent_pos h
    exact ⟨(far_tent hr ha hbc hc h1 h.le).1, by linarith, (far_tent hr ha hbc hc h1 h.le).2⟩
  have h2 := key (w := w2 a b c) (trap_nonneg r a b c) fun h hw => by
    obtain ⟨h1, -, h3⟩ := trap_pos h
    have := far_trap hr ha hab hbc hc hw h1.le h.le
    exact ⟨this.1, by linarith [(w2_pos_imp ha hab hbc hw).1], this.2⟩
  unfold ks; split_ifs at * <;> linarith

/-- Lemma 2.1 (iii). -/
theorem ks_lower {r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (har : a ≤ r / 4) (hb : r ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 5 / 4 * r) : 2 / 15 ≤ ks r a b c := by
  have ht : r / 2 ≤ tent r a b c := by
    refine le_max_of_le_left ?_
    rw [abs_of_nonpos (by linarith)]; linarith
  have hb0 : 0 < b := hr.trans_le hb
  have hc0 : 0 < c := hb0.trans_le hbc
  have hs : √(b * c) ≤ 5 / 4 * r := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hs0 : 0 < √(b * c) := sqrt_pos.2 (by positivity)
  have h1 : 2 / 5 ≤ w1 b c * tent r a b c := by
    rw [w1, one_div, inv_mul_eq_div, le_div_iff₀ hs0]; linarith
  have h2 := mul_nonneg (w2_nonneg a b c) (trap_nonneg r a b c)
  unfold ks; linarith

/-- Separable majorant: `k_r ≤ θ_{2r}(a) θ_{2r}(b) θ_{2r}(c)`. -/
theorem ks_le_theta {r : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ks r a b c ≤ theta (2 * r) a * theta (2 * r) b * theta (2 * r) c := by
  have hr2 : 0 < 2 * r := by positivity
  rcases le_total c (2 * r) with hc | hc
  · rw [theta_of_le hr2 hc, theta_of_le hr2 (hbc.trans hc),
      theta_of_le hr2 (hab.trans (hbc.trans hc))]
    simpa using ks_le_one r ha hab hbc
  refine (ks_far hr ha hab hbc hc).trans ?_
  have h0 := theta_nonneg (2 * r) a
  have h1 := theta_nonneg (2 * r) b
  have h2 := theta_nonneg (2 * r) c
  split_ifs with hb
  · have hc0 : 0 < c := by linarith
    have hb0 : 0 < b := by linarith
    have hprod : r / c ≤ theta (2 * r) b * theta (2 * r) c := by
      have hcb := theta_anti hr2 (a := b) hbc
      calc r / c ≤ 2 * r / c := by gcongr; linarith
        _ = theta (2 * r) c * theta (2 * r) c := by
          rw [theta_of_ge hc, mul_self_sqrt (by positivity)]
        _ ≤ _ := by gcongr
    calc r / c * theta r a ≤ theta (2 * r) b * theta (2 * r) c * theta (2 * r) a :=
          mul_le_mul hprod (theta_mono hr (by linarith) a) (theta_nonneg _ _) (by positivity)
      _ = _ := by ring
  · positivity

/-! ### Variation in the radius (replacement for Lemma 2.2) -/

/-- Length of the overlap of `[u, v]` and `[l, h]`. -/
def overlap (l h u v : ℝ) : ℝ := max (min v h - max u l) 0

theorem overlap_nonneg (l h u v : ℝ) : 0 ≤ overlap l h u v := le_max_right _ _

theorem overlap_le {l h u v : ℝ} (huv : u ≤ v) : overlap l h u v ≤ v - u :=
  max_le (by linarith [min_le_left v h, le_max_left u l]) (by linarith)

theorem overlap_le' {l h : ℝ} (hlh : l ≤ h) (u v : ℝ) : overlap l h u v ≤ h - l :=
  max_le (by linarith [min_le_right v h, le_max_right u l]) (by linarith)

theorem overlap_eq_zero {l h u v : ℝ} (H : v ≤ l ∨ h ≤ u) : overlap l h u v = 0 := by
  refine max_eq_right ?_
  rcases H with H | H
  · linarith [min_le_left v h, le_max_right u l]
  · linarith [min_le_right v h, le_max_left u l]

/-- A `1`-Lipschitz function vanishing outside `(l, h)` varies by at most the overlap. -/
theorem abs_sub_le_overlap {f : ℝ → ℝ} {l h u v : ℝ} (hlh : l ≤ h) (huv : u ≤ v)
    (hlip : ∀ x y, x ≤ y → |f y - f x| ≤ y - x) (hz : ∀ x, x ≤ l ∨ h ≤ x → f x = 0) :
    |f v - f u| ≤ overlap l h u v := by
  have hcl : ∀ x, f x = f (max l (min x h)) := by
    intro x
    rcases le_total x l with h1 | h1
    · rw [max_eq_left ((min_le_left _ _).trans h1), hz x (Or.inl h1), hz l (Or.inl le_rfl)]
    rcases le_total h x with h2 | h2
    · rw [min_eq_right h2, max_eq_right hlh, hz x (Or.inr h2), hz h (Or.inr le_rfl)]
    rw [min_eq_left h2, max_eq_right h1]
  rw [hcl v, hcl u]
  refine (hlip _ _ (max_le_max le_rfl (min_le_min_right _ huv))).trans ?_
  unfold overlap
  simp only [max_def, min_def]; split_ifs <;> linarith

theorem abs_max_sub_le {x y x' y' t : ℝ} (h1 : |x - x'| ≤ t) (h2 : |y - y'| ≤ t) :
    |max x y - max x' y'| ≤ t := (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)

theorem abs_min_sub_le {x y x' y' t : ℝ} (h1 : |x - x'| ≤ t) (h2 : |y - y'| ≤ t) :
    |min x y - min x' y'| ≤ t := (abs_min_sub_min_le_max _ _ _ _).trans (max_le h1 h2)

theorem tent_lip (hab : a ≤ b) {u v : ℝ} (huv : u ≤ v) :
    |tent v a b c - tent u a b c| ≤ overlap (c - (b - a)) (c + (b - a)) u v := by
  refine abs_sub_le_overlap (f := fun r => tent r a b c) (by linarith) huv (fun x y hxy => ?_)
    (fun x => tent_eq_zero)
  refine abs_max_sub_le ?_ (by simp [hxy])
  have := abs_abs_sub_abs_le_abs_sub (y - c) (x - c)
  rw [show y - c - (x - c) = y - x by ring, abs_of_nonneg (sub_nonneg.2 hxy)] at this
  rw [show b - a - |y - c| - (b - a - |x - c|) = -(|y - c| - |x - c|) by ring, abs_neg]
  exact this

theorem trap_lip (hab : a ≤ b) (hbc : b ≤ c) {u v : ℝ} (huv : u ≤ v) :
    |trap v a b c - trap u a b c| ≤ overlap (a + b - c) c u v := by
  refine abs_sub_le_overlap (f := fun r => trap r a b c) (by linarith) huv (fun x y hxy => ?_)
    (fun x => trap_eq_zero)
  refine abs_max_sub_le (abs_min_sub_le ?_ (abs_min_sub_le (by simp [hxy]) ?_)) (by simp [hxy])
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

theorem abs_ks_sub_le (hab : a ≤ b) (hbc : b ≤ c) {u v : ℝ} (huv : u ≤ v) :
    |ks v a b c - ks u a b c| ≤
      (w1 b c * overlap (c - (b - a)) (c + (b - a)) u v +
        w2 a b c * overlap (a + b - c) c u v) / 3 := by
  have h1 := tent_lip (c := c) hab huv
  have h2 := trap_lip hab hbc huv
  have e : ks v a b c - ks u a b c =
      (w1 b c * (tent v a b c - tent u a b c) + w2 a b c * (trap v a b c - trap u a b c)) / 3 := by
    unfold ks; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  gcongr
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (w1_nonneg _ _)]; gcongr; exact w1_nonneg _ _
  · rw [abs_mul, abs_of_nonneg (w2_nonneg _ _ _)]; gcongr; exact w2_nonneg _ _ _

/-- Total variation majorant on `[u, v]`, `v ≤ R`. -/
theorem var_le (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) {u v R : ℝ} (hR : 0 < R) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ R) :
    (w1 b c * overlap (c - (b - a)) (c + (b - a)) u v +
        w2 a b c * overlap (a + b - c) c u v) / 3 ≤
      (if c < 2 * R then 2 else if c < 2 * b then R / c * theta R a else 0) := by
  have o1 := overlap_nonneg (c - (b - a)) (c + (b - a)) u v
  have o2 := overlap_nonneg (a + b - c) c u v
  split_ifs with hc hb
  · have h1 : w1 b c * overlap (c - (b - a)) (c + (b - a)) u v ≤ 2 := by
      have := w1_mul_le_one (ha.trans hab) hbc (t := b - a) (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left
        (overlap_le' (l := c - (b - a)) (h := c + (b - a)) (by linarith) u v) (w1_nonneg b c)
      nlinarith
    have h2 : w2 a b c * overlap (a + b - c) c u v ≤ 3 := by
      by_cases hw : w2 a b c = 0
      · simp [hw]
      obtain ⟨he, -, -, hc0⟩ := w2_pos_imp ha hab hbc hw
      calc _ ≤ w1 b c * (2 * c) := mul_le_mul (w2_le_w1 ha hab hbc)
            ((overlap_le' (by linarith) u v).trans (by linarith)) o2 (w1_nonneg _ _)
        _ ≤ 3 / 2 * (2 * c / c) := w1_mul_le_far hc0 (by linarith) (by positivity)
        _ = 3 := by field_simp
    linarith
  all_goals
    have hc' : 2 * R ≤ c := not_lt.1 hc
    have hc0 : 0 < c := by linarith
    have hθ := theta_nonneg R a
    have key : ∀ {w l h : ℝ}, 0 ≤ w → (l < R → w ≠ 0 → c < 2 * b ∧
        w * R ≤ 3 / 2 * (R / c) * theta R a) →
        w * overlap l h u v ≤ (if c < 2 * b then 3 / 2 * (R / c) * theta R a else 0) := by
      intro w l h hw0 H
      have hRHS : 0 ≤ (if c < 2 * b then 3 / 2 * (R / c) * theta R a else 0) := by
        split_ifs <;> positivity
      rcases le_or_gt R l with hl | hl
      · rw [overlap_eq_zero (Or.inl (hv.trans hl)), mul_zero]; exact hRHS
      by_cases hw : w = 0
      · rw [hw, zero_mul]; exact hRHS
      obtain ⟨hb', hle⟩ := H hl hw
      rw [ite_eq_left hb']
      exact (mul_le_mul_of_nonneg_left ((overlap_le huv).trans (by linarith)) hw0).trans hle
    have h1 := key (h := c + (b - a)) (w1_nonneg b c) fun hl _ => far_tent hR ha hbc hc' hl hR.le
    have h2 := key (h := c) (w2_nonneg a b c) fun hl hw =>
      far_trap hR ha hab hbc hc' hw hl.le hR.le
    simp only [hb, ite_true, ite_false] at h1 h2
    linarith

end sorted
end
end WaveKinetic.Ramp
end

section
/-! ## Unsorted kernels, the permutation formula (1.2), continuity and scaling. -/

namespace WaveKinetic.Ramp

open Real Set Filter Topology

noncomputable section

/-- Apply a function of sorted triples to an arbitrary triple. -/
def sym (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := F (lo3 x y z) (mid3 x y z) (hi3 x y z)

theorem sym_ind {P : ℝ → ℝ → ℝ → Prop} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (H : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → P a b c) :
    P (lo3 x y z) (mid3 x y z) (hi3 x y z) :=
  sort3_ind x y z (H _ _ _ hx) (H _ _ _ hx) (H _ _ _ hz) (H _ _ _ hy) (H _ _ _ hy) (H _ _ _ hz)

theorem sym_mul (f : ℝ → ℝ) (x y z : ℝ) :
    f (lo3 x y z) * f (mid3 x y z) * f (hi3 x y z) = f x * f y * f z :=
  sort3_ind (P := fun a b c => f a * f b * f c = f x * f y * f z) x y z
    (fun _ _ => by ring) (fun _ _ => by ring) (fun _ _ => by ring)
    (fun _ _ => by ring) (fun _ _ => by ring) (fun _ _ => by ring)

theorem hi3_eq (x y z : ℝ) : hi3 x y z = max x (max y z) :=
  sort3_ind (P := fun _ _ c => c = max x (max y z)) x y z
    (fun _ _ => by simp only [max_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [max_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [max_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [max_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [max_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [max_def]; split_ifs <;> linarith)

theorem lo3_eq (x y z : ℝ) : lo3 x y z = min x (min y z) :=
  sort3_ind (P := fun a _ _ => a = min x (min y z)) x y z
    (fun _ _ => by simp only [min_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [min_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [min_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [min_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [min_def]; split_ifs <;> linarith)
    (fun _ _ => by simp only [min_def]; split_ifs <;> linarith)

theorem mid3_eq (x y z : ℝ) : mid3 x y z = x + y + z - lo3 x y z - hi3 x y z :=
  sort3_ind (P := fun a b c => b = x + y + z - a - c) x y z
    (fun _ _ => by ring) (fun _ _ => by ring) (fun _ _ => by ring)
    (fun _ _ => by ring) (fun _ _ => by ring) (fun _ _ => by ring)

theorem continuous_sym {X : Type*} [TopologicalSpace X] {x y z : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun p => lo3 (x p) (y p) (z p)) ∧ Continuous (fun p => mid3 (x p) (y p) (z p)) ∧
      Continuous (fun p => hi3 (x p) (y p) (z p)) := by
  have h1 : Continuous (fun p => lo3 (x p) (y p) (z p)) := by
    simp only [lo3_eq]; fun_prop
  have h3 : Continuous (fun p => hi3 (x p) (y p) (z p)) := by
    simp only [hi3_eq]; fun_prop
  refine ⟨h1, ?_, h3⟩
  simp only [mid3_eq]; fun_prop

theorem measurable_sym {X : Type*} [MeasurableSpace X] {x y z : X → ℝ}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun p => lo3 (x p) (y p) (z p)) ∧ Measurable (fun p => mid3 (x p) (y p) (z p)) ∧
      Measurable (fun p => hi3 (x p) (y p) (z p)) := by
  have h1 : Measurable (fun p => lo3 (x p) (y p) (z p)) := by
    simp only [lo3_eq]; fun_prop
  have h3 : Measurable (fun p => hi3 (x p) (y p) (z p)) := by
    simp only [hi3_eq]; fun_prop
  refine ⟨h1, ?_, h3⟩
  simp only [mid3_eq]; fun_prop

/-- The kernel `K[φ]`. -/
def K (φ : ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := sym (Ks φ)

/-- The ramp kernel `k_r`. -/
def k (r : ℝ) : ℝ → ℝ → ℝ → ℝ := sym (ks r)

theorem k_nonneg (r x y z : ℝ) : 0 ≤ k r x y z := ks_nonneg _ _ _ _

theorem K_ramp (r x y z : ℝ) : K (ramp r) x y z = k r x y z :=
  Ks_ramp r (sort3_le x y z).1 (sort3_le x y z).2

theorem k_le_one (r : ℝ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : k r x y z ≤ 1 :=
  sym_ind (P := fun a b c => ks r a b c ≤ 1) hx hy hz fun _ _ _ => ks_le_one r

theorem k_le_theta {r x y z : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    k r x y z ≤ theta (2 * r) x * theta (2 * r) y * theta (2 * r) z := by
  rw [← sym_mul (theta (2 * r))]
  exact sym_ind (P := fun a b c => ks r a b c ≤ theta (2 * r) a * theta (2 * r) b *
    theta (2 * r) c) hx hy hz fun _ _ _ => ks_le_theta hr

theorem k_lower {r x y z : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxr : x ≤ r / 4)
    (hy : r ≤ y) (hy' : y ≤ 5 / 4 * r) (hz : r ≤ z) (hz' : z ≤ 5 / 4 * r) :
    2 / 15 ≤ k r x y z := by
  refine sort3_ind (P := fun a b c => 2 / 15 ≤ ks r a b c) x y z
    (fun _ h => ks_lower hr hx hxr hy h hz') (fun _ h => ks_lower hr hx hxr hz h hy')
    ?_ ?_ ?_ ?_ <;> intro _ _ <;> exfalso <;> linarith

/-! ### The permutation formula -/

/-- One term of (1.2). -/
def pterm (φ : ℝ → ℝ) (p q s : ℝ) : ℝ :=
  min (min √p √q) (min √s √(max (p + q - s) 0)) / √(p * q * s) *
    (φ (p + q - s) + φ s - φ p - φ q)

/-- Formula (1.2): the average over the six permutations. -/
def Kperm (φ : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (pterm φ x y z + pterm φ y x z + pterm φ x z y + pterm φ z x y + pterm φ y z x + pterm φ z y x) / 6

theorem ppterm_swap (φ : ℝ → ℝ) (p q s : ℝ) : pterm φ q p s = pterm φ p q s := by
  unfold pterm
  rw [min_comm √q, add_comm q p, mul_comm q p]; ring

section
variable {a b c : ℝ}

theorem pterm_a (φ : ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    pterm φ b c a = w1 b c * (φ (c + (b - a)) + φ a - φ b - φ c) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  unfold pterm
  rw [max_eq_left (by linarith), min_eq_left (sqrt_le_sqrt hbc),
    min_eq_left (sqrt_le_sqrt (by linarith)), min_eq_right (sqrt_le_sqrt hab),
    show b * c * a = a * (b * c) by ring, sqrt_mul ha.le, show b + c - a = c + (b - a) by ring,
    w1]
  have : 0 < √a := sqrt_pos.2 ha
  field_simp

theorem pterm_b (φ : ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    pterm φ a c b = w1 b c * (φ (c - (b - a)) + φ b - φ a - φ c) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  unfold pterm
  rw [max_eq_left (by linarith), min_eq_left (sqrt_le_sqrt (hab.trans hbc)),
    min_eq_left (le_min (sqrt_le_sqrt hab) (sqrt_le_sqrt (show a ≤ a + c - b by linarith))),
    show a * c * b = a * (b * c) by ring, sqrt_mul ha.le, show a + c - b = c - (b - a) by ring,
    w1]
  have : 0 < √a := sqrt_pos.2 ha
  field_simp

theorem pterm_c (φ : ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    pterm φ a b c = w2 a b c * diff2 φ a b c := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  unfold pterm
  have hp : 0 < a * b * c := by positivity
  rcases le_total (a + b - c) 0 with he | he
  · rw [w2_eq_zero ha.le hab hbc he, max_eq_right he, sqrt_zero,
      min_eq_right (sqrt_nonneg c), min_eq_right (le_min (sqrt_nonneg _) (sqrt_nonneg _))]
    simp
  rw [max_eq_left he, min_eq_left (sqrt_le_sqrt hab),
    min_eq_right (sqrt_le_sqrt (show a + b - c ≤ c by linarith)),
    min_eq_right (sqrt_le_sqrt (show a + b - c ≤ a by linarith)), w2, sqrt_div he, diff2]
  ring

/-- (1.2) = (2.1) on the open octant. -/
theorem Kperm_eq_K (φ : ℝ → ℝ) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Kperm φ x y z = K φ x y z := by
  have H : ∀ a b c, 0 < a → a ≤ b → b ≤ c → Kperm φ a b c = Ks φ a b c := by
    intro a b c ha hab hbc
    rw [Kperm, ppterm_swap φ a b c, ppterm_swap φ a c b, ppterm_swap φ b c a, pterm_a φ ha hab hbc,
      pterm_b φ ha hab hbc, pterm_c φ ha hab hbc, Ks, diff1]
    ring
  refine sort3_ind (P := fun a b c => Kperm φ x y z = Ks φ a b c) x y z ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro h1 h2 <;> rw [← H _ _ _ (by assumption) h1 h2] <;> unfold Kperm <;> ring

end

/-! ### Scaling -/

theorem ks_scale {l : ℝ} (hl : 0 < l) (r a b c : ℝ) :
    ks (l * r) (l * a) (l * b) (l * c) = ks r a b c := by
  have e1 : w1 (l * b) (l * c) = w1 b c / l := by
    rw [w1, w1, show l * b * (l * c) = l ^ 2 * (b * c) by ring, sqrt_mul (sq_nonneg _),
      sqrt_sq hl.le]; ring
  have e2 : w2 (l * a) (l * b) (l * c) = w2 a b c / l := by
    rw [w2, w2, show (l * a + l * b - l * c) / (l * a * (l * b) * (l * c)) =
      (a + b - c) / (a * b * c) / l ^ 2 by field_simp, sqrt_div' _ (sq_nonneg _), sqrt_sq hl.le]
  have e3 : tent (l * r) (l * a) (l * b) (l * c) = l * tent r a b c := by
    rw [tent, tent, mul_max_of_nonneg _ _ hl.le, mul_zero]
    congr 1
    rw [← mul_sub, ← mul_sub, abs_mul, abs_of_pos hl]; ring
  have e4 : trap (l * r) (l * a) (l * b) (l * c) = l * trap r a b c := by
    rw [trap, trap, mul_max_of_nonneg _ _ hl.le, mul_zero, mul_min_of_nonneg _ _ hl.le,
      mul_min_of_nonneg _ _ hl.le]
    congr 3 <;> ring
  rw [ks, ks, e1, e2, e3, e4]; field_simp

theorem sort3_scale {l : ℝ} (hl : 0 < l) (x y z : ℝ) :
    sort3 (l * x) (l * y) (l * z) = (l * lo3 x y z, l * mid3 x y z, l * hi3 x y z) := by
  unfold lo3 mid3 hi3 sort3
  simp only [mul_le_mul_iff_right₀ hl]
  split_ifs <;> rfl

theorem k_scale {l : ℝ} (hl : 0 < l) (r x y z : ℝ) :
    k (l * r) (l * x) (l * y) (l * z) = k r x y z := by
  simp only [k, sym, lo3, mid3, hi3, sort3_scale hl]
  exact ks_scale hl _ _ _ _

theorem K_scale {l : ℝ} (hl : 0 < l) (φ : ℝ → ℝ) (x y z : ℝ) :
    K φ (l * x) (l * y) (l * z) = K (fun t => φ (l * t)) x y z / l := by
  simp only [K, sym, lo3, mid3, hi3, sort3_scale hl]
  generalize (sort3 x y z).1 = a
  generalize (sort3 x y z).2.1 = b
  generalize (sort3 x y z).2.2 = c
  have e1 : w1 (l * b) (l * c) = w1 b c / l := by
    rw [w1, w1, show l * b * (l * c) = l ^ 2 * (b * c) by ring, sqrt_mul (sq_nonneg _),
      sqrt_sq hl.le]; ring
  have e2 : w2 (l * a) (l * b) (l * c) = w2 a b c / l := by
    rw [w2, w2, show (l * a + l * b - l * c) / (l * a * (l * b) * (l * c)) =
      (a + b - c) / (a * b * c) / l ^ 2 by field_simp, sqrt_div' _ (sq_nonneg _), sqrt_sq hl.le]
  have e3 : diff1 φ (l * a) (l * b) (l * c) = diff1 (fun t => φ (l * t)) a b c := by
    simp only [diff1, mul_add, mul_sub]
  have e4 : diff2 φ (l * a) (l * b) (l * c) = diff2 (fun t => φ (l * t)) a b c := by
    simp only [diff2, mul_add, mul_sub]
  rw [Ks, Ks, e1, e2, e3, e4]; ring

end
end WaveKinetic.Ramp
end

end
