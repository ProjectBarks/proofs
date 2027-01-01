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

public import HyperbolicWaveMap.Horizon
public import HyperbolicWaveMap.Assembly

/-!
# The radial exterior

Gluing the solutions on a sequence of horizons to one exterior field.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Gluing the horizons: the radial exterior from the solver -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame


noncomputable section

namespace Hor

/-- The common open slab. -/
def both (H H' : Hor) : Set (ℝ × ℝ) := {q | H.slab q ∧ H'.slab q}

variable {H H' : Hor}

theorem isOpen_both : IsOpen (both H H') := H.isOpen_slab.inter H'.isOpen_slab

theorem same_Zr (hS : H.toProf = H'.toProf) {q : ℝ × ℝ} (hq : q ∈ both H H') :
    H.Zr q = H'.Zr q := by
  rw [H.Zr_eq hq.1, H'.Zr_eq hq.2, hS]

theorem same_ev (hS : H.toProf = H'.toProf) {q : ℝ × ℝ} (hq : q ∈ both H H') :
    H.Zr =ᶠ[𝓝 q] H'.Zr :=
  eventually_of_mem (isOpen_both.mem_nhds hq) fun _ h => same_Zr hS h

theorem same_R (hS : H.toProf = H'.toProf) {q : ℝ × ℝ} (hq : q ∈ both H H') :
    H.R q = H'.R q := by
  simp only [R, ar, br, same_Zr hS hq, D_congr (same_ev hS hq)]

theorem same_zz {q : ℝ × ℝ} (hq : q ∈ both H H') : H.zz q = H'.zz q := by
  rw [zz, zz, H.slab_hh hq.1, H'.slab_hh hq.2]

theorem same_c0 (hS : H.toProf = H'.toProf) {q : ℝ × ℝ} (hq : q ∈ both H H') :
    H.c0 q = H'.c0 q := by
  have hc : H.chi q = H'.chi q := by rw [chi, chi, same_zz hq, hS]
  by_cases h : q.2 ≤ H.kk 1 * (2 - q.1)
  · have : H.chi q = 0 := step_zero (H.kk_lt (by norm_num)) (H.zz_le hq.1 h)
    rw [c0, c0, ← hc, this, zero_mul, zero_mul]
  · have h := (not_le.1 h).le
    have h' : H'.kk 1 * (2 - q.1) ≤ q.2 := by rw [← hS]; exact h
    rw [c0, c0, hc, H.kap_eq (H.far_axis (by norm_num) hq.1 h).1.le,
      H'.kap_eq (H'.far_axis (by norm_num) hq.2 h').1.le]

theorem same_coeff (hS : H.toProf = H'.toProf) {q : ℝ × ℝ} (hq : q ∈ both H H')
    (h1 : -3 ≤ q.2) (h2 : q.2 ≤ 20) : H.cf q = H'.cf q ∧ H.src q = H'.src q := by
  have hD : covD H.R q = covD H'.R q := by
    have : H.R =ᶠ[𝓝 q] H'.R :=
      eventually_of_mem (isOpen_both.mem_nhds hq) fun _ h => same_R hS h
    rw [covD, covD, this.fderiv_eq]
  rw [cf, cf, src, src, H.mu_one (H.slab_win hq.1 h1 h2), H'.mu_one (H'.slab_win hq.2 h1 h2),
    same_c0 hS hq, hD, same_R hS hq, theta, theta, same_zz hq, hS]
  exact ⟨rfl, rfl⟩

theorem same_X0 (hS : H.toProf = H'.toProf) : H.X0 = H'.X0 := by
  have hq : ∀ x, ((0:ℝ), x) ∈ both H H' := fun x =>
    ⟨⟨by norm_num, show (0:ℝ) < _ by linarith [H.e_le]⟩,
      ⟨by norm_num, show (0:ℝ) < _ by linarith [H'.e_le]⟩⟩
  have hZ : H.Z0 = H'.Z0 := funext fun x => by rw [Z0, Z0, same_Zr hS (hq x)]
  have hb : H.b0 = H'.b0 := funext fun x => by
    rw [b0, b0, br, br, same_Zr hS (hq x), D_congr (same_ev hS (hq x))]
  funext x
  simp only [X0, a0, hZ, hb]

end Hor

/-- Solutions on two horizons of one profile agree. -/
theorem Sol.compat {H H' : Hor} {X X' : ℝ × ℝ → St} (S : Sol H X) (S' : Sol H' X')
    (hS : H.toProf = H'.toProf) {t x : ℝ} (ht : 0 ≤ t) (h1 : t < 2 - 3 * H.e / 4)
    (h2 : t < 2 - 3 * H'.e / 4) (hx : -1 ≤ x) : X (t, x) = X' (t, x) := by
  by_cases hf : 4 < x - t
  · rw [S.far ht h1 hf, S'.far ht h2 hf]
  refine S.uniq X' t x ht S'.sm (fun y _ => by rw [S'.init, Hor.same_X0 hS]) fun p hp => ?_
  obtain ⟨a, b, c, d⟩ := mem_tri hp
  have := H.e_pos
  obtain ⟨e1, e2⟩ := Hor.same_coeff hS (q := p)
    ⟨S.slab_of a (by linarith), S'.slab_of a (by linarith)⟩ (by linarith) (by linarith)
  rw [CovAt, e1, e2]; exact S'.eq p

/-! ### The sequence of horizons -/

def hor (P : Prof) (n : ℕ) : Hor :=
  { P with
    e := 1 / (n + 2)
    e_pos := by positivity
    e_le := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0:ℝ) ≤ n := n.cast_nonneg
      linarith }

theorem hor_prof (P : Prof) (m n : ℕ) : (hor P m).toProf = (hor P n).toProf := rfl

theorem exists_hor (P : Prof) {τ : ℝ} (hτ : τ < 2) : ∃ n, τ < 2 - (hor P n).e := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 2 - τ by linarith)
  refine ⟨n, ?_⟩
  have : (hor P n).e ≤ 1 / (n + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

open Classical in
def idx (P : Prof) (τ : ℝ) : ℕ := if h : ∃ n, τ < 2 - (hor P n).e then Nat.find h else 0

theorem idx_spec (P : Prof) {τ : ℝ} (hτ : τ < 2) : τ < 2 - (hor P (idx P τ)).e := by
  rw [idx, dite_eq_left (exists_hor P hτ)]
  exact Nat.find_spec (exists_hor P hτ)

theorem slab_top (H : Hor) {τ : ℝ} (h : τ < 2 - H.e) : τ < 2 - 3 * H.e / 4 := by
  linarith [H.e_pos]

/-! ### The profile -/

theorem exists_prof {w η : ℝ} {g g1 g2 : ℝ → ℂ} (Pr : IsProfile w η g g1 g2) :
    ∃ P : Prof, P.w = w ∧ (1 + 10 * P.ε) ^ 2 ≤ 1 + η ∧
      ∀ s ∈ Icc 0 (1 + η), P.G s = g s := by
  obtain ⟨G, hG, hGe⟩ := Pr.extend
  have h0 : 0 < min η 1 := lt_min Pr.pos_η one_pos
  have h1 := min_le_left η 1
  have h2 := min_le_right η 1
  have hle : (1 + 10 * (min η 1 / 40)) ^ 2 ≤ 1 + η := by nlinarith
  have hm : ∀ s, 0 ≤ s → s ≤ (1 + 10 * (min η 1 / 40)) ^ 2 → s ∈ Icc 0 (1 + η) :=
    fun s a b => ⟨a, b.trans hle⟩
  refine ⟨⟨w, min η 1 / 40, G, by positivity, by linarith, hG, fun s a b => ?_,
    fun s a b => ?_⟩, rfl, hle, fun s hs => (hGe s hs).1⟩
  · rw [(hGe s (hm s a b)).1]; exact Pr.upper s (hm s a b)
  · obtain ⟨e0, e1, e2⟩ := hGe s (hm s a b)
    rw [e0, e2, e1]; exact Pr.ode s (hm s a b)

theorem reduction : Reduction := by
  intro hS w η g g1 g2 Pr
  obtain ⟨P, rfl, hle, hG⟩ := exists_prof Pr
  choose X hX using fun n => (hor P n).exists_sol hS
  let W : ℝ × ℝ → ℂ := fun p => fZ (X (idx P (p.1 + 2))) (p.1 + 2, p.2)
  have hk4 := P.one_lt_kk (j := 4) (by norm_num)
  have hk5 : P.kk 5 ^ 2 ≤ 1 + η := (P.kk_sq_lt (j := 10) (by norm_num) (by norm_num)).le.trans hle
  have hdom : ∀ p ∈ extDom (-3 / 2) (P.kk 4), 1 / 2 < p.1 + 2 ∧ p.1 + 2 < 2 ∧
      P.kk 4 * (2 - (p.1 + 2)) < p.2 ∧ 0 < p.2 := by
    rintro ⟨t, r⟩ ⟨a, b, c⟩
    dsimp only at *
    refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩
  -- local representation
  have hloc : ∀ p ∈ extDom (-3 / 2) (P.kk 4), ∃ n, p.1 + 2 < 2 - 3 * (hor P n).e / 4 ∧
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ EqOn W (shift 2 (fZ (X n))) U := by
    intro p hp
    obtain ⟨a, b, -, d⟩ := hdom p hp
    set n := idx P (p.1 + 2)
    have hn := slab_top _ (idx_spec P b)
    let U : Set (ℝ × ℝ) := {q | 0 < q.1 + 2 ∧ q.1 + 2 < 2 - 3 * (hor P n).e / 4 ∧ 0 < q.2}
    have o1 : IsOpen {q : ℝ × ℝ | 0 < q.1 + 2} := isOpen_lt continuous_const (by fun_prop)
    have o2 : IsOpen {q : ℝ × ℝ | q.1 + 2 < 2 - 3 * (hor P n).e / 4} :=
      isOpen_lt (by fun_prop) continuous_const
    have o3 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    refine ⟨n, hn, U, o1.inter (o2.inter o3), ⟨by linarith, hn, d⟩, fun q hq => ?_⟩
    obtain ⟨u1, u2, u3⟩ := hq
    have hm := slab_top _ (idx_spec P (show q.1 + 2 < 2 by linarith [(hor P n).e_pos]))
    simp only [W, shift, fZ]
    rw [(hX (idx P (q.1 + 2))).compat (hX n) (hor_prof P _ _) u1.le hm u2 (by linarith)]
  have hgood : ∀ n, ∀ p ∈ extDom (-3 / 2) (P.kk 4), p.1 + 2 < 2 - 3 * (hor P n).e / 4 →
      Sol.good (hor P n) (p.1 + 2, p.2) ∨ 4 < p.2 - (p.1 + 2) := by
    intro n p hp hn
    obtain ⟨a, b, c, d⟩ := hdom p hp
    by_cases h : p.2 ≤ p.1 + 2 + 5
    · exact Or.inl ⟨show 0 ≤ p.1 + 2 by linarith, hn, c.le, h⟩
    · exact Or.inr (by linarith)
  refine ⟨-3 / 2, P.kk 4, P.kk 5, 6, I, W, by norm_num, hk4.le, P.kk_lt (by norm_num), hk5,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp hk => ?_, fun p hp hr => ?_⟩
  · obtain ⟨n, -, U, hU, hpU, he⟩ := hloc p hp
    have : ContDiff ℝ ∞ (shift 2 (fZ (X n))) :=
      (hX n).smZ.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)
    exact (this.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hpU) he)).contDiffWithinAt
  · obtain ⟨n, hn, U, hU, hpU, he⟩ := hloc p hp
    rw [he hpU]
    rcases hgood n p hp hn with h | h
    · exact ((hX n).valid h).2
    · simp [shift, fZ, (hX n).far (show 0 ≤ p.1 + 2 by linarith [(hdom p hp).1]) hn h]
  · obtain ⟨n, hn, U, hU, hpU, he⟩ := hloc p hp
    rw [radialEq_congr hU he hpU, radialEq_shift]
    rcases hgood n p hp hn with h | h
    · exact (hX n).eqn h
    · let V : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < 2 - 3 * (hor P n).e / 4 ∧ 4 < q.2 - q.1}
      have o1 : IsOpen {q : ℝ × ℝ | 0 < q.1} := isOpen_lt continuous_const continuous_fst
      have o2 : IsOpen {q : ℝ × ℝ | q.1 < 2 - 3 * (hor P n).e / 4} :=
        isOpen_lt continuous_fst continuous_const
      have o3 : IsOpen {q : ℝ × ℝ | 4 < q.2 - q.1} := isOpen_lt continuous_const (by fun_prop)
      rw [radialEq_congr (O := V) (W' := fun _ => I) (o1.inter (o2.inter o3))
        (fun q hq => by simp [fZ, (hX n).far (le_of_lt hq.1) hq.2.1 hq.2.2])
        ⟨show 0 < p.1 + 2 by linarith [(hdom p hp).1], hn, h⟩]
      have e1 : dT (fun _ => I) = fun _ => 0 := funext fun _ => deriv_const _ _
      have e2 : dR (fun _ => I) = fun _ => 0 := funext fun _ => deriv_const _ _
      have e3 : dT (fun _ => 0) = fun _ => 0 := funext fun _ => deriv_const _ _
      have e4 : dR (fun _ => 0) = fun _ => 0 := funext fun _ => deriv_const _ _
      simp [RadialEq, e1, e2, e3, e4]
  · obtain ⟨a, b, c, d⟩ := hdom p hp
    set n := idx P (p.1 + 2)
    have hn := slab_top _ (idx_spec P b)
    have hs : (hor P n).slab (p.1 + 2, p.2) := ⟨show -1 / 4 < p.1 + 2 by linarith, hn⟩
    have hk' : p.2 ≤ P.kk 5 * (2 - (p.1 + 2)) := by rw [show 2 - (p.1 + 2) = -p.1 by ring]; exact hk.le
    have h6 : p.2 ≤ P.kk 6 * (2 - (p.1 + 2)) :=
      hk'.trans ((hor P n).kk_mul_le (i := 5) (j := 6) (by norm_num) hs)
    have h7 : p.2 ≤ P.kk 7 * (2 - (p.1 + 2)) :=
      hk'.trans ((hor P n).kk_mul_le (i := 5) (j := 7) (by norm_num) hs)
    have e := (hX n).agree (t := p.1 + 2) (by linarith) hn (by linarith) h6
    have e' := (hor P n).Zr_eqG hs d.le h7
    show (X n (p.1 + 2, p.2)).2.2 + I = _
    rw [e, Hor.R, sub_add_cancel, e']
    simp only [shift, ssf, iV, mm, selfSim, add_neg_cancel_right]
    have := (hor P n).phi_le (j := 5) hs d.le hk'
    simp only [add_neg_cancel_right] at this
    exact congrArg _ (hG _ ⟨by positivity, this.trans hk5⟩)
  · obtain ⟨a, b, c, d⟩ := hdom p hp
    have hn := slab_top _ (idx_spec P b)
    simp [W, fZ, (hX _).far (t := p.1 + 2) (x := p.2) (by linarith) hn (by linarith)]

end

end WaveMapProof.Frame
end

end
