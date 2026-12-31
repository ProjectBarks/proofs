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

public import Fried.NormalForm.Sample
public import Fried.Thurston.Orient

/-! Winding numbers of a complex field on the cover around the tiles, as the boundary of an integer cochain on edges. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique
  finite_smul_inter)

noncomputable section
open Classical

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

open Complex (exp log)
open Fried.Thurston (Wind IsLoop LoopHom tau lift_path exp_eq_iff tau_mul_inj exp_tau_mul cplx)

/-! ### Increments of the logarithm -/

/-- A path in `ℂ \ {0}` on `[0, 1]`. -/
structure NZ (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  ne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0

/-- The increment of a continuous logarithm along `γ`. -/
def dlog (γ : ℝ → ℂ) : ℂ :=
  if h : NZ γ then (lift_path h.cont h.ne).choose 1 - (lift_path h.cont h.ne).choose 0 else 0

lemma exists_dlog {γ : ℝ → ℂ} (h : NZ γ) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t ∈ Icc (0 : ℝ) 1, exp (ℓ t) = γ t) ∧ dlog γ = ℓ 1 - ℓ 0 := by
  refine ⟨_, (lift_path h.cont h.ne).choose_spec.1, (lift_path h.cont h.ne).choose_spec.2, ?_⟩
  rw [dlog, dite_eq_left h]

lemma dlog_eq {γ ℓ : ℝ → ℂ} (hℓ : ContinuousOn ℓ (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, exp (ℓ t) = γ t) : dlog γ = ℓ 1 - ℓ 0 := by
  have hn : NZ γ := ⟨(Complex.continuous_exp.comp_continuousOn hℓ).congr fun t ht => (h t ht).symm,
    fun t ht => h t ht ▸ Complex.exp_ne_zero _⟩
  obtain ⟨ℓ', c', h', e⟩ := exists_dlog hn
  have := Thurston.const_of_exp_eq_one (f := fun t => ℓ' (cl t) - ℓ (cl t))
    ((c'.comp continuous_cl).sub (hℓ.comp_continuous continuous_cl cl_mem))
    (fun t => by
      rw [Complex.exp_sub, h' _ (cl_mem t), h _ (cl_mem t), div_self (hn.ne _ (cl_mem t))]) 1 0
  simp only [cl_eq mem01, cl_eq mem11] at this
  rw [e]; linear_combination this

lemma dlog_congr {γ γ' : ℝ → ℂ} (h : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ' t) : dlog γ = dlog γ' := by
  by_cases hn : NZ γ
  · obtain ⟨ℓ, c, h1, e⟩ := exists_dlog hn
    rw [e, dlog_eq c.continuousOn fun t ht => (h1 t ht).trans (h t ht)]
  · have hn' : ¬ NZ γ' := fun h' => hn ⟨h'.cont.congr h, fun t ht => h t ht ▸ h'.ne t ht⟩
    rw [dlog, dlog, dite_eq_right hn, dite_eq_right hn']

lemma dlog_rev {γ : ℝ → ℂ} (h : NZ γ) : dlog (fun t => γ (1 - t)) = - dlog γ := by
  obtain ⟨ℓ, c, h1, e⟩ := exists_dlog h
  rw [e, dlog_eq (ℓ := fun t => ℓ (1 - t)) (by fun_prop) fun t ht => h1 _ (one_sub_mem ht)]
  simp

lemma tau_im (n : ℤ) : ((n : ℂ) * tau).im = n * (2 * Real.pi) := by simp [tau]

/-- The integer number of turns in `x`. -/
def turns (x : ℂ) : ℤ := round (x.im / (2 * Real.pi))

lemma turns_eq (n : ℤ) : turns (n * tau) = n := by
  rw [turns, tau_im, mul_div_cancel_right₀ _ (by positivity), round_intCast]

/-! ### Branches of the logarithm -/

/-- `j` quarter turns. -/
def qt (j : ℤ) : ℂ := j * (Real.pi / 2) * Complex.I

lemma qt_im (j : ℤ) : (qt j).im = j * (Real.pi / 2) := by simp [qt]

lemma qt_add (i j : ℤ) : qt (i + j) = qt i + qt j := by simp only [qt]; push_cast; ring

lemma qt_four (n : ℤ) : qt (4 * n) = n * tau := by simp only [qt, tau]; push_cast; ring

lemma exp_qt_one : exp (qt 1) = Complex.I := by
  rw [show qt 1 = Real.pi / 2 * Complex.I by simp [qt]]; exact Complex.exp_pi_div_two_mul_I

/-- The logarithm centered at `j` quarter turns. -/
def br (j : ℤ) (z : ℂ) : ℂ := qt j + log (z * exp (-qt j))

lemma exp_br (j : ℤ) {z : ℂ} (hz : z ≠ 0) : exp (br j z) = z := by
  rw [br, Complex.exp_add, Complex.exp_log (mul_ne_zero hz (Complex.exp_ne_zero _)),
    Complex.exp_neg]
  field_simp

lemma abs_br {j : ℤ} {z : ℂ} (h : 0 < (z * exp (-qt j)).re) :
    |(br j z - qt j).im| < Real.pi / 2 := by
  rw [br, add_sub_cancel_left, Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h)

lemma ne_of_re {j : ℤ} {z : ℂ} (h : 0 < (z * exp (-qt j)).re) : z ≠ 0 := by
  rintro rfl; simp at h

lemma eq_zero_of_im {x : ℂ} (h : exp x = 1) (hx : |x.im| < 2 * Real.pi) : x = 0 := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 h
  change |((n : ℂ) * tau).im| < _ at hx
  rw [tau_im, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hx
  have : |(n : ℝ)| < 1 := by
    by_contra hc; push Not at hc; nlinarith [Real.pi_pos]
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  simp [this]

/-- Nearby branches agree. -/
lemma br_eq {i j : ℤ} (hij : |i - j| ≤ 1) {z : ℂ} (hi : 0 < (z * exp (-qt i)).re)
    (hj : 0 < (z * exp (-qt j)).re) : br i z = br j z := by
  rw [← sub_eq_zero]
  have hz := ne_of_re hi
  refine eq_zero_of_im (by rw [Complex.exp_sub, exp_br i hz, exp_br j hz, div_self hz]) ?_
  have a := abs_lt.1 (abs_br hi); have b := abs_lt.1 (abs_br hj)
  simp only [Complex.sub_im, qt_im] at a b ⊢
  have hij' : |(i : ℝ) - j| ≤ 1 := by exact_mod_cast hij
  obtain ⟨c1, c2⟩ := abs_le.1 hij'
  have hp := Real.pi_pos
  rw [abs_lt]; constructor <;> nlinarith

lemma br_add (j n : ℤ) (z : ℂ) : br (j + 4 * n) z = br j z + n * tau := by
  rw [br, br, qt_add, qt_four, neg_add, Complex.exp_add, Complex.exp_neg (n * tau), exp_tau_mul]
  simp; ring

lemma dlog_br (j : ℤ) {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t * exp (-qt j)).re) : dlog γ = br j (γ 1) - br j (γ 0) :=
  dlog_eq (ℓ := fun t => br j (γ t))
    (continuousOn_const.add ((hc.mul continuousOn_const).clog fun t ht => .inl (h t ht)))
    fun t ht => exp_br j (ne_of_re (h t ht))

lemma exp_neg_qt (j : ℤ) (k : ℤ) (n : ℤ) (h : -j = k + 4 * n) : exp (-qt j) = exp (qt k) := by
  rw [show -qt j = qt (-j) by simp [qt], h, qt_add, qt_four, Complex.exp_add, exp_tau_mul, mul_one]

lemma re_q0 (z : ℂ) : (z * exp (-qt 0)).re = z.re := by simp [qt]

lemma re_q1 (z : ℂ) : (z * exp (-qt 1)).re = z.im := by
  rw [Complex.exp_neg, exp_qt_one]; simp

lemma exp_qt_two : exp (qt 2) = -1 := by
  rw [show (2 : ℤ) = 1 + 1 from rfl, qt_add, Complex.exp_add, exp_qt_one]; simp

lemma re_qm1 (z : ℂ) : (z * exp (-qt (-1))).re = -z.im := by
  rw [exp_neg_qt (-1) 1 0 rfl, exp_qt_one]; simp

lemma re_qm2 (z : ℂ) : (z * exp (-qt (-2))).re = -z.re := by
  rw [exp_neg_qt (-2) 2 0 rfl, exp_qt_two]; simp

/-! ### The cochain of a field -/

/-- The branch used on side `c`. -/
def side (c : ℤ) : ℤ := if c = 1 then 0 else -2

/-- The cochain counting turns of `Z` along edges, relative to branches chosen by `b`. -/
def wc (Z : Cov S → ℂ) (b : Cov S → ℤ) : Coch R := fun e T =>
  turns (dlog (fun t => Z (ept e T t)) - (br (b (c10 e T)) (Z (c10 e T)) - br (b (c00 T)) (Z (c00 T))))

/-- `Z` does not vanish on the edges. -/
def EdNZ (R : HalfRealization G S) (Z : Cov S → ℂ) : Prop :=
  ∀ e (T : Tile R), ∀ t ∈ Icc (0 : ℝ) 1, Z (ept e T t) ≠ 0

lemma ept_zero (e : Bool) (T : Tile R) : ept e T 0 = c00 T := fp_zero e T
lemma ept_one (e : Bool) (T : Tile R) : ept e T 1 = c10 e T := rfl

variable {Z : Cov S → ℂ}

lemma EdNZ.nz (hZ : EdNZ R Z) (hc : Continuous Z) (e : Bool) (T : Tile R) :
    NZ fun t => Z (ept e T t) := ⟨(hc.comp (continuous_ept e T)).continuousOn, hZ e T⟩

lemma wc_spec (hZ : EdNZ R Z) (hc : Continuous Z) (b : Cov S → ℤ) (e : Bool) (T : Tile R) :
    dlog (fun t => Z (ept e T t)) - (br (b (c10 e T)) (Z (c10 e T)) - br (b (c00 T)) (Z (c00 T))) =
      wc Z b e T * tau := by
  obtain ⟨ℓ, -, h1, e1⟩ := exists_dlog (hZ.nz hc e T)
  have n0 : Z (c00 T) ≠ 0 := ept_zero e T ▸ hZ e T 0 mem01
  obtain ⟨n, hn⟩ := exp_eq_iff.1 (show exp (dlog fun t => Z (ept e T t)) =
      exp (br (b (c10 e T)) (Z (c10 e T)) - br (b (c00 T)) (Z (c00 T))) by
    rw [e1, Complex.exp_sub, Complex.exp_sub, h1 1 mem11, h1 0 mem01, exp_br _ n0,
      exp_br _ (show Z (c10 e T) ≠ 0 from hZ e T 1 mem11), ept_zero, ept_one])
  have : dlog (fun t => Z (ept e T t)) -
      (br (b (c10 e T)) (Z (c10 e T)) - br (b (c00 T)) (Z (c00 T))) = n * tau := by
    rw [hn]; ring
  rw [wc, this, turns_eq]

lemma anti_wc (hZ : EdNZ R Z) (hc : Continuous Z) (b : Cov S → ℤ) : Anti (wc (R := R) Z b) := by
  intro e T
  apply tau_mul_inj
  rw [← wc_spec hZ hc, Int.cast_neg, neg_mul, ← wc_spec hZ hc,
    dlog_congr (γ' := fun t => Z (ept e T (1 - t))) fun t ht => by
      rw [ept, ept, rv_f e T ht], dlog_rev (hZ.nz hc e T), c00_rv, c10_rv]
  ring


/-! ### The boundary loop of a square -/

/-- The counterclockwise boundary loop of the unit square. -/
def bl (t : ℝ) : Plane := (cl (4 * t) - cl (4 * t - 2), cl (4 * t - 1) - cl (4 * t - 3))

@[fun_prop] lemma continuous_bl : Continuous bl := by unfold bl; fun_prop

lemma bl_0 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : bl (u / 4) = (u, 0) := by
  obtain ⟨a, b⟩ := hu
  rw [bl, cl_eq (by constructor <;> linarith), cl_of_nonpos (t := 4 * (u / 4) - 2) (by linarith),
    cl_of_nonpos (t := 4 * (u / 4) - 1) (by linarith), cl_of_nonpos (t := 4 * (u / 4) - 3) (by linarith)]
  ext <;> simp; ring

lemma bl_1 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : bl ((u + 1) / 4) = (1, u) := by
  obtain ⟨a, b⟩ := hu
  rw [bl, cl_of_one_le (by linarith), cl_of_nonpos (t := 4 * ((u + 1) / 4) - 2) (by linarith),
    cl_eq (t := 4 * ((u + 1) / 4) - 1) (by constructor <;> linarith),
    cl_of_nonpos (t := 4 * ((u + 1) / 4) - 3) (by linarith)]
  ext <;> simp; ring

lemma bl_2 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : bl ((u + 2) / 4) = (1 - u, 1) := by
  obtain ⟨a, b⟩ := hu
  rw [bl, cl_of_one_le (by linarith),
    cl_eq (t := 4 * ((u + 2) / 4) - 2) (by constructor <;> linarith),
    cl_of_one_le (t := 4 * ((u + 2) / 4) - 1) (by linarith),
    cl_of_nonpos (t := 4 * ((u + 2) / 4) - 3) (by linarith)]
  ext <;> simp; ring

lemma bl_3 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : bl ((u + 3) / 4) = (0, 1 - u) := by
  obtain ⟨a, b⟩ := hu
  rw [bl, cl_of_one_le (by linarith), cl_of_one_le (t := 4 * ((u + 3) / 4) - 2) (by linarith),
    cl_of_one_le (t := 4 * ((u + 3) / 4) - 1) (by linarith),
    cl_eq (t := 4 * ((u + 3) / 4) - 3) (by constructor <;> linarith)]
  ext <;> simp; ring

lemma bl_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc (0 : ℝ) 1,
    t = u / 4 ∨ t = (u + 1) / 4 ∨ t = (u + 2) / 4 ∨ t = (u + 3) / 4 := by
  obtain ⟨a, b⟩ := ht
  rcases le_total (4 * t) 1 with h | h
  · exact ⟨4 * t, ⟨by linarith, h⟩, .inl (by ring)⟩
  rcases le_total (4 * t) 2 with h' | h'
  · exact ⟨4 * t - 1, ⟨by linarith, by linarith⟩, .inr (.inl (by ring))⟩
  rcases le_total (4 * t) 3 with h'' | h''
  · exact ⟨4 * t - 2, ⟨by linarith, by linarith⟩, .inr (.inr (.inl (by ring)))⟩
  · exact ⟨4 * t - 3, ⟨by linarith, by linarith⟩, .inr (.inr (.inr (by ring)))⟩

lemma bl_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : bl t ∈ unitSq ∧ bl t ∉ openSq := by
  obtain ⟨u, hu, rfl | rfl | rfl | rfl⟩ := bl_cases ht
  · rw [bl_0 hu]; exact ⟨⟨hu, mem01⟩, fun h => lt_irrefl _ h.2.1⟩
  · rw [bl_1 hu]; exact ⟨⟨mem11, hu⟩, fun h => lt_irrefl _ h.1.2⟩
  · rw [bl_2 hu]; exact ⟨⟨one_sub_mem hu, mem11⟩, fun h => lt_irrefl _ h.2.2⟩
  · rw [bl_3 hu]; exact ⟨⟨mem01, one_sub_mem hu⟩, fun h => lt_irrefl _ h.1.1⟩

lemma bl_closed : bl 0 = bl 1 := by
  have a := bl_0 mem01; have b := bl_3 mem11
  norm_num at a b; rw [a, b]

/-- Concatenation of four increments. -/
lemma wind_bl {f : Plane → ℂ} {n : ℤ} (h0 : NZ fun u => f (u, 0)) (h1 : NZ fun u => f (1, u))
    (h2 : NZ fun u => f (1 - u, 1)) (h3 : NZ fun u => f (0, 1 - u))
    (hn : dlog (fun u => f (u, 0)) + dlog (fun u => f (1, u)) + dlog (fun u => f (1 - u, 1)) +
      dlog (fun u => f (0, 1 - u)) = n * tau) : Wind (fun t => f (bl t)) n := by
  obtain ⟨a, ca, ha, ea⟩ := exists_dlog h0
  obtain ⟨b, cb, hb, eb⟩ := exists_dlog h1
  obtain ⟨c, cc, hc, ec⟩ := exists_dlog h2
  obtain ⟨d, cd, hd, ed⟩ := exists_dlog h3
  rw [ea, eb, ec, ed] at hn
  let L : ℝ → ℂ := fun t => a (cl (4 * t)) + (b (cl (4 * t - 1)) - b 0) +
    (c (cl (4 * t - 2)) - c 0) + (d (cl (4 * t - 3)) - d 0)
  have z : ∀ {x : ℝ}, x ≤ 0 → cl x = 0 := cl_of_nonpos
  have o : ∀ {x : ℝ}, 1 ≤ x → cl x = 1 := cl_of_one_le
  have e1 : exp (a 1) = exp (b 0) := by rw [ha 1 mem11, hb 0 mem01]
  have e2 : exp (b 1) = exp (c 0) := by rw [hb 1 mem11, hc 0 mem01]; simp
  have e3 : exp (c 1) = exp (d 0) := by rw [hc 1 mem11, hd 0 mem01]; simp
  refine ⟨L, by simp only [L]; fun_prop, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl | rfl | rfl | rfl⟩ := bl_cases ht
    · have := hu.1; have := hu.2
      simp only [L]
      rw [bl_0 hu, show 4 * (u / 4) = u by ring, cl_eq hu, z (x := u - 1) (by linarith),
        z (x := u - 2) (by linarith), z (x := u - 3) (by linarith)]
      simp [ha u hu]
    · have := hu.1; have := hu.2
      simp only [L]
      rw [bl_1 hu, show 4 * ((u + 1) / 4) = u + 1 by ring, o (x := u + 1) (by linarith),
        add_sub_cancel_right, cl_eq hu, z (x := u + 1 - 2) (by linarith),
        z (x := u + 1 - 3) (by linarith)]
      simp only [sub_self, add_zero, Complex.exp_add, Complex.exp_sub, ← e1]
      rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _), hb u hu]
    · have := hu.1; have := hu.2
      simp only [L]
      rw [bl_2 hu, show 4 * ((u + 2) / 4) = u + 2 by ring, o (x := u + 2) (by linarith),
        o (x := u + 2 - 1) (by linarith), add_sub_cancel_right, cl_eq hu,
        z (x := u + 2 - 3) (by linarith)]
      simp only [sub_self, add_zero, Complex.exp_add, Complex.exp_sub, ← e1]
      rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _), ← e2,
        mul_div_cancel₀ _ (Complex.exp_ne_zero _), hc u hu]
    · have := hu.1; have := hu.2
      simp only [L]
      rw [bl_3 hu, show 4 * ((u + 3) / 4) = u + 3 by ring, o (x := u + 3) (by linarith),
        o (x := u + 3 - 1) (by linarith), o (x := u + 3 - 2) (by linarith),
        add_sub_cancel_right, cl_eq hu]
      simp only [Complex.exp_add, Complex.exp_sub, ← e1]
      rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _), ← e2,
        mul_div_cancel₀ _ (Complex.exp_ne_zero _), ← e3,
        mul_div_cancel₀ _ (Complex.exp_ne_zero _), hd u hu]
  · simp only [L]
    rw [z (x := 4 * 0) (by norm_num), z (x := 4 * 0 - 1) (by norm_num),
      z (x := 4 * 0 - 2) (by norm_num), z (x := 4 * 0 - 3) (by norm_num),
      o (x := 4 * 1) (by norm_num), o (x := 4 * 1 - 1) (by norm_num),
      o (x := 4 * 1 - 2) (by norm_num), o (x := 4 * 1 - 3) (by norm_num)]
    linear_combination hn

lemma ept_turn_f (T : Tile R) : ept false T.turn = fun u => T.f (1 - u, 1) := by
  funext u; simp [ept, turnPt]
lemma ept_turn_t (T : Tile R) : ept true T.turn = fun u => T.f (1, 1 - u) := by
  funext u; simp [ept, turnPt]

lemma NZ.rev {γ : ℝ → ℂ} (h : NZ γ) : NZ fun t => γ (1 - t) :=
  ⟨h.cont.comp (by fun_prop) fun _ ht => one_sub_mem ht, fun _ ht => h.ne _ (one_sub_mem ht)⟩

lemma sides_nz (hZ : EdNZ R Z) (hc : Continuous Z) (T : Tile R) :
    (NZ fun u => Z (T.f (u, 0))) ∧ (NZ fun u => Z (T.f (1, u))) ∧
      (NZ fun u => Z (T.f (1 - u, 1))) ∧ NZ fun u => Z (T.f (0, 1 - u)) := by
  have h1 := hZ.nz hc true T.turn
  have h2 := hZ.nz hc false T.turn
  rw [ept_turn_t] at h1; rw [ept_turn_f] at h2
  refine ⟨hZ.nz hc false T, ?_, h2, (hZ.nz hc true T).rev⟩
  simpa using h1.rev

lemma wind_aux {a b c d A B C D : ℂ} {i j k l : ℤ} (h0 : a - (B - A) = i * tau)
    (h1 : b - (B - C) = j * tau) (h2 : c - (D - C) = k * tau) (h3 : d - (D - A) = l * tau) :
    a + -b + c + -d = ((i - l + (k - j) : ℤ) : ℂ) * tau := by
  push_cast; linear_combination h0 - h1 + h2 - h3

/-- The boundary sum of the cochain is the winding number around the tile. -/
lemma wind_wc (hZ : EdNZ R Z) (hc : Continuous Z) (b : Cov S → ℤ) (T : Tile R) :
    Wind (fun t => Z (T.f (bl t))) (bd (wc Z b) T) := by
  obtain ⟨h0, h1, h2, h3⟩ := sides_nz hZ hc T
  refine wind_bl (f := fun p => Z (T.f p)) h0 h1 h2 h3 ?_
  have s0 := wc_spec hZ hc b false T
  have s1 := wc_spec hZ hc b true T.turn
  have s2 := wc_spec hZ hc b false T.turn
  have s3 := wc_spec hZ hc b true T
  have g1 := hZ.nz hc true T.turn
  rw [ept_turn_t] at s1 g1
  rw [ept_turn_f] at s2
  rw [c00_turn, c10_turn] at s1 s2
  have r1 := dlog_rev g1
  simp only [sub_sub_cancel] at r1
  have r3 := dlog_rev (hZ.nz hc true T)
  rw [r1, show dlog (fun u => Z (T.f (0, 1 - u))) = _ from r3]
  exact wind_aux s0 s1 s2 s3


/-! ### Winding around squares -/

/-- The point a fraction `r` of the way from `p` to `q`. -/
def mix (r : ℝ) (p q : Plane) : Plane := (lerp r p.1 q.1, lerp r p.2 q.2)

@[fun_prop] lemma continuous_mix {X : Type} [TopologicalSpace X] {r : X → ℝ} {p q : X → Plane}
    (hr : Continuous r) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x => mix (r x) (p x) (q x) := by unfold mix; fun_prop

lemma mix_zero (p q : Plane) : mix 0 p q = p := by simp [mix]
lemma mix_one (p q : Plane) : mix 1 p q = q := by simp [mix]

lemma mix_mem {r : ℝ} {p q : Plane} (hr : r ∈ Icc (0 : ℝ) 1) (hp : p ∈ unitSq) (hq : q ∈ unitSq) :
    mix r p q ∈ unitSq := ⟨lerp_mem hr hp.1 hq.1, lerp_mem hr hp.2 hq.2⟩

lemma mix_ne {r : ℝ} {p q : Plane} (hr : 0 < r) (h : q ≠ p) : mix r p q ≠ p := by
  intro e
  apply h
  have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
  simp only [mix, lerp, add_eq_left, mul_eq_zero, hr.ne', false_or, sub_eq_zero] at e1 e2
  exact Prod.ext e1 e2

lemma wind_const (z : ℂ) (hz : z ≠ 0) : Wind (fun _ => z) 0 :=
  ⟨fun _ => log z, continuous_const, fun _ _ => Complex.exp_log hz, by simp⟩

/-- A field without zeros on the square does not wind. -/
lemma wind_bl_zero {f : Plane → ℂ} (hc : Continuous f) (h : ∀ p ∈ unitSq, f p ≠ 0) :
    Wind (fun t => f (bl t)) 0 := by
  have hm : ((1 / 2, 1 / 2) : Plane) ∈ unitSq := ⟨half_mem, half_mem⟩
  refine LoopHom.wind ⟨fun st => f (mix st.1 (1 / 2, 1 / 2) (bl st.2)),
    (by fun_prop : Continuous _).continuousOn,
    fun s hs t ht => h _ (mix_mem hs hm (bl_mem ht).1), fun s _ => by simp only [bl_closed],
    fun t _ => by simp only [mix_zero], fun t _ => by simp only [mix_one]⟩ (wind_const _ (h _ hm))

/-- With a single zero inside, the winding is that of any shrunken copy of the boundary. -/
lemma wind_bl_shrink {f : Plane → ℂ} (hc : Continuous f) {p : Plane} (hp : p ∈ openSq)
    (h : ∀ q ∈ unitSq, q ≠ p → f q ≠ 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {n : ℤ}
    (hw : Wind (fun t => f (mix r p (bl t))) n) : Wind (fun t => f (bl t)) n := by
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, 0 < lerp s r 1 ∧ lerp s r 1 ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨(lerp_mem hs ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩).1.trans_lt' hr,
      lerp_mem hs ⟨hr.le, hr1⟩ mem11⟩
  refine LoopHom.wind ⟨fun st => f (mix (lerp st.1 r 1) p (bl st.2)),
    (by fun_prop : Continuous _).continuousOn,
    fun s hs t ht => h _ (mix_mem (hl s hs).2 (sq_sub hp) (bl_mem ht).1)
      (mix_ne (hl s hs).1 fun e => (bl_mem ht).2 (e ▸ hp)), fun s _ => by simp only [bl_closed],
    fun t _ => by simp only [lerp_zero], fun t _ => by simp only [lerp_one, mix_one]⟩ hw

end
end Fried.NormalForm
