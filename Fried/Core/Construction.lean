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

public import Fried.Core.Rounding

/-! The root data and the construction of a cyclic datum, adapted from the earlier formalization. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false
set_option maxHeartbeats 400000

namespace Fried.Core.Build

open Finset Filter Topology
open scoped Classical

/-! ### The root data -/

structure Roots where
  Θ : Type
  [fin : Fintype Θ]
  b : Θ → ℂ
  inj : Function.Injective b
  μ : ℝ
  hμ : 1 < μ
  o : Θ
  ho : b o = μ
  gt : ∀ θ, 1 < ‖b θ‖
  lt : ∀ θ, θ ≠ o → ‖b θ‖ < μ
  cj : Θ → Θ
  hcj : ∀ θ, b (cj θ) = starRingEnd ℂ (b θ)

attribute [instance] Roots.fin

namespace Roots
variable (R : Roots)

/-- The point `b θ` (side `false`) or its inverse (side `true`). -/
noncomputable def pt (x : R.Θ × Bool) : ℂ := if x.2 then (R.b x.1)⁻¹ else R.b x.1

abbrev E := R.Θ × Bool → ℂ
abbrev V := Bool → R.E
abbrev J := Fin 3 × R.Θ
abbrev I := Bool × Bool × Fin (Fintype.card R.Θ)

noncomputable def pw (k : ℤ) : R.E := fun x => R.pt x ^ k

lemma b_ne (θ : R.Θ) : R.b θ ≠ 0 := norm_pos_iff.1 (by linarith [R.gt θ])
lemma pt_ne (x : R.Θ × Bool) : R.pt x ≠ 0 := by
  unfold pt; split_ifs <;> simp [R.b_ne]
lemma μ_pos : 0 < R.μ := by linarith [R.hμ]
lemma b_le (θ : R.Θ) : ‖R.b θ‖ ≤ R.μ := by
  by_cases h : θ = R.o
  · rw [h, R.ho, Complex.norm_real, Real.norm_of_nonneg R.μ_pos.le]
  · exact (R.lt θ h).le
lemma pw_add (k l : ℤ) : R.pw (k + l) = R.pw k * R.pw l := by
  ext1 x; exact zpow_add₀ (R.pt_ne x) k l
lemma pw_zero : R.pw 0 = 1 := by ext1 x; simp [pw]

/-- An admissible ring of integral elements. -/
structure Lat where
  O : Subring R.E
  mem : ∀ k, R.pw k ∈ O
  sym : ∀ f ∈ O, ∀ θ s, f (R.cj θ, s) = starRingEnd ℂ (f (θ, s))
  fin : ∀ B : ℝ, {f | f ∈ O ∧ ‖f‖ ≤ B}.Finite

end Roots

def sel : Fin 3 → Bool × Bool := ![(false, false), (true, false), (true, true)]

namespace Roots
variable (R : Roots)

def σ (j : R.J) : R.J := (j.1, R.cj j.2)

/-- Scaled reduced coordinates. -/
noncomputable def N (ν : ℝ) (t : ℕ) : R.V →+ (R.J → ℂ) where
  toFun Z j := ν * (R.b j.2)⁻¹ ^ t * Z (sel j.1).1 (j.2, (sel j.1).2)
  map_zero' := by ext; simp
  map_add' Z W := by ext; simp [mul_add]

lemma N_apply (ν : ℝ) (t : ℕ) (Z : R.V) (j : R.J) :
    R.N ν t Z j = ν * (R.b j.2)⁻¹ ^ t * Z (sel j.1).1 (j.2, (sel j.1).2) := rfl

lemma N_succ (ν : ℝ) (t : ℕ) (Z : R.V) (j : R.J) : R.N ν (t + 1) Z j = (R.b j.2)⁻¹ * R.N ν t Z j := by
  simp only [N_apply]; ring

lemma N_down (ν : ℝ) (t : ℕ) (Z : R.V) : ‖R.N ν (t + 1) Z‖ ≤ ‖R.N ν t Z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [N_succ, norm_mul, norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (R.gt _).le)).trans
    (norm_le_pi_norm _ j)

lemma N_up (ν : ℝ) (t : ℕ) (Z : R.V) : ‖R.N ν t Z‖ ≤ R.μ * ‖R.N ν (t + 1) Z‖ := by
  have := R.μ_pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have : ‖R.N ν t Z j‖ = ‖R.b j.2‖ * ‖R.N ν (t + 1) Z j‖ := by
    rw [N_succ, norm_mul, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (R.b_ne _))]
  rw [this]
  exact mul_le_mul (R.b_le _) (norm_le_pi_norm _ j) (norm_nonneg _) R.μ_pos.le

noncomputable def G (p : Bool → R.E) (c : Col) : R.V := fun r => lgen R.pw p c r

noncomputable def T (p : Bool → R.E) (m : ℕ) : R.V := fun r => (R.pw m + R.pw (-m) - 2) * p r

lemma G_single (p : Bool → R.E) (i r : Bool) : R.G p (i, false, 0) r = if r = i then p i else 0 := by
  simp [G, lgen, csum_single, pw_zero]

lemma G_pair (p : Bool → R.E) (i j : Bool) (l : ℕ) (hl : 0 < l) (r : Bool) :
    R.G p (i, j, l) r = (if r = i then p i + R.pw l * p j else 0) +
      (if r = j then R.pw (-l) * p i + p j else 0) := by
  have : R.pw (-l) * R.pw l = 1 := by rw [← pw_add]; simp [pw_zero]
  simp only [G, lgen, csum_pair i j l hl, Nat.cast_zero, neg_zero, pw_zero, one_mul]
  split_ifs <;> first | ring1 | linear_combination p j * this

lemma lat_T (p : Bool → R.E) (m : ℕ) (hm : 0 < m) : Fried.Core.Build.Lat (R.G p) (R.T p m) := by
  have h : ∀ i, Fried.Core.Build.Lat (R.G p) (R.G p (i, i, m) - (4 : ℤ) • R.G p (i, false, 0)) := fun i =>
    (lat_gen _ _).sub ⟨Finsupp.single _ 4, val_single _ _ _⟩
  convert (h true).add (h false) using 1
  ext1 r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, G_pair R p _ _ m hm, G_single, T]
  cases r <;> simp <;> ring

/-- The relation satisfied on the lattice. -/
def Rel (p : Bool → R.E) (Z : R.V) : Prop := ∀ θ,
  p false (θ, true) * Z false (θ, false) + p true (θ, true) * Z true (θ, false) =
  p false (θ, false) * Z false (θ, true) + p true (θ, false) * Z true (θ, true)

lemma pw_swap (k : ℤ) (θ : R.Θ) : R.pw k (θ, true) = R.pw (-k) (θ, false) := by
  simp [pw, pt]

lemma rel_G (p : Bool → R.E) (c : Col) : R.Rel p (R.G p c) := by
  intro θ
  have key : ∀ s s' : Bool, (∀ k, R.pw k (θ, s') = R.pw (-k) (θ, s)) →
      p false (θ, s') * R.G p c false (θ, s) + p true (θ, s') * R.G p c true (θ, s) =
      csum c (fun i l => R.pw (-l) (θ, s) * p i (θ, s')) * csum c (fun j l => R.pw l (θ, s) * p j (θ, s)) := by
    intro s s' _
    simp only [G, lgen, csum, Fintype.sum_bool]
    generalize live c true = L1
    generalize live c false = L2
    rcases slot c true with ⟨i1, l1⟩
    rcases slot c false with ⟨i2, l2⟩
    by_cases L1 <;> by_cases L2 <;> cases i1 <;> cases i2 <;> simp [*] <;> ring
  rw [key false true (R.pw_swap · θ), key true false (fun k => by rw [R.pw_swap, neg_neg])]
  simp only [pw_swap, neg_neg]
  ring

lemma rel_lat (p : Bool → R.E) {Z : R.V} (h : Fried.Core.Build.Lat (R.G p) Z) : R.Rel p Z := by
  obtain ⟨f, rfl⟩ := h
  induction f using Finsupp.induction_linear with
  | zero => intro θ; simp [val_zero]
  | add f g hf hg =>
    intro θ; simp only [val_add, Pi.add_apply]; linear_combination hf θ + hg θ
  | single c k =>
    intro θ; simp only [val_single, Pi.smul_apply, zsmul_eq_mul]
    linear_combination (k : ℂ) * R.rel_G p c θ

end Roots
lemma vander {Θ : Type} [Fintype Θ] (a : Θ → ℂ) (ha : Function.Injective a) (w : Θ → ℂ) :
    ∃ c : Fin (Fintype.card Θ) → ℂ, ∀ θ, ∑ s : Fin (Fintype.card Θ), c s * a θ ^ (s : ℕ) = w θ := by
  let e := Fintype.equivFin Θ
  have hu : IsUnit (Matrix.vandermonde (a ∘ e.symm)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
      (Matrix.det_vandermonde_ne_zero_iff.2 (ha.comp e.symm.injective)))
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu (w ∘ e.symm)
  refine ⟨c, fun θ => ?_⟩
  have := congrFun hc (e θ)
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

namespace Roots
variable (R : Roots)

/-- The limiting generator map. -/
noncomputable def g (v : Bool → R.Θ → ℂ) (τ : R.I) (j : R.J) : ℂ :=
  (R.b j.2)⁻¹ ^ (τ.2.2 : ℕ) *
    (if (sel j.1).2 then (if (sel j.1).1 = τ.2.1 then v τ.1 j.2 else 0)
      else (if (sel j.1).1 = τ.1 then v τ.2.1 j.2 else 0))

noncomputable def idem (θ : R.Θ) : ℂ := if θ = R.o then 1 else 0

noncomputable def y (v : Bool → R.Θ → ℂ) (j : R.J) : ℂ := R.idem j.2 * v (sel j.1).1 j.2

noncomputable def vhat (i : Bool) (θ : R.Θ) : ℂ := if i then 2 * R.idem θ - 1 else 1

noncomputable def chat (τ : R.I) : ℝ := R.μ ^ (τ.2.2 : ℕ) / (2 * Fintype.card R.Θ)

lemma card_pos : 0 < Fintype.card R.Θ := Fintype.card_pos_iff.2 ⟨R.o⟩

lemma cj_o (θ : R.Θ) : R.cj θ = R.o ↔ θ = R.o := by
  have : R.cj R.o = R.o := R.inj (by rw [R.hcj, R.ho, Complex.conj_ofReal])
  constructor
  · intro h
    apply R.inj
    have := R.hcj θ
    rw [h, R.ho] at this
    rw [R.ho, ← Complex.conj_conj (R.b θ), ← this, Complex.conj_ofReal]
  · rintro rfl; exact this

lemma idem_cj (θ : R.Θ) : R.idem (R.cj θ) = starRingEnd ℂ (R.idem θ) := by
  unfold idem; simp only [cj_o]; split_ifs <;> simp

lemma g_sym {v : Bool → R.Θ → ℂ} (hv : ∀ i, Sym R.cj (v i)) (τ : R.I) : Sym R.σ (R.g v τ) := by
  rintro ⟨k, θ⟩
  simp only [σ, g, R.hcj, hv _ θ, map_mul, map_pow, map_inv]
  split_ifs <;> simp

lemma y_sym {v : Bool → R.Θ → ℂ} (hv : ∀ i, Sym R.cj (v i)) : Sym R.σ (R.y v) := by
  rintro ⟨k, θ⟩
  simp [σ, y, idem_cj, hv _ θ]

lemma comb_g (v : Bool → R.Θ → ℂ) (c : Bool → Bool → Fin (Fintype.card R.Θ) → ℂ) (k : Fin 3) (θ : R.Θ) :
    comb (R.g v) (fun τ => c τ.1 τ.2.1 τ.2.2) (k, θ) =
      if (sel k).2 then ∑ i, (∑ s : Fin (Fintype.card R.Θ), c i (sel k).1 s * (R.b θ)⁻¹ ^ (s : ℕ)) * v i θ
      else ∑ i, (∑ s : Fin (Fintype.card R.Θ), c (sel k).1 i s * (R.b θ)⁻¹ ^ (s : ℕ)) * v i θ := by
  simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, g, sum_mul,
    mul_assoc]
  generalize sel k = q
  obtain ⟨r, side⟩ := q
  cases side <;> cases r <;> simp

lemma model : rcomb (R.g R.vhat) R.chat = R.y R.vhat := by
  ext1 ⟨k, θ⟩
  have hc : (Fintype.card R.Θ : ℂ) ≠ 0 := by exact_mod_cast R.card_pos.ne'
  refine (R.comb_g R.vhat (fun _ _ s => (R.chat (true, true, s) : ℂ)) k θ).trans ?_
  have hs : vhat R true θ + vhat R false θ = 2 * R.idem θ := by simp [vhat]
  simp only [← mul_add, Fintype.sum_bool, hs, y]
  by_cases h : θ = R.o
  · subst h
    have e : ∀ s : Fin (Fintype.card R.Θ), (R.chat (true, true, s) : ℂ) * (R.b R.o)⁻¹ ^ (s : ℕ) =
        1 / (2 * Fintype.card R.Θ) := by
      intro s
      have : (R.μ : ℂ) ≠ 0 := by exact_mod_cast R.μ_pos.ne'
      simp only [chat]; rw [R.ho]; push_cast; rw [inv_pow]; field_simp
    simp only [e, sum_const, card_univ, Fintype.card_fin, ite_self, vhat, idem, ite_true]
    norm_num
    field_simp
  · simp [idem, h]

lemma g_surj {v : Bool → R.Θ → ℂ} (hv : ∀ θ, v false θ ≠ 0) (w : R.J → ℂ) :
    ∃ c, comb (R.g v) c = w := by
  have hinj : Function.Injective fun θ => (R.b θ)⁻¹ := inv_injective.comp R.inj
  obtain ⟨c2, h2⟩ := vander _ hinj fun θ => w (2, θ) / v false θ
  obtain ⟨c0, h0⟩ := vander _ hinj fun θ => (w (0, θ) - v true θ * (w (2, θ) / v false θ)) / v false θ
  obtain ⟨c1, h1⟩ := vander _ hinj fun θ => w (1, θ) / v false θ
  let c : Bool → Bool → Fin (Fintype.card R.Θ) → ℂ := fun i j =>
    match i, j with
    | false, false => c0
    | false, true => c2
    | true, false => c1
    | true, true => 0
  refine ⟨fun τ => c τ.1 τ.2.1 τ.2.2, ?_⟩
  ext1 ⟨k, θ⟩
  rw [comb_g]
  have hθ := hv θ
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  all_goals simp only [sel, Fintype.sum_bool, Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false]
  · change (∑ s : Fin (Fintype.card R.Θ), c2 s * (R.b θ)⁻¹ ^ (s : ℕ)) * v true θ +
      (∑ s : Fin (Fintype.card R.Θ), c0 s * (R.b θ)⁻¹ ^ (s : ℕ)) * v false θ = w (0, θ)
    rw [h0, h2]; field_simp; ring
  · change (∑ s : Fin (Fintype.card R.Θ), (0 : ℂ) * (R.b θ)⁻¹ ^ (s : ℕ)) * v true θ +
      (∑ s : Fin (Fintype.card R.Θ), c1 s * (R.b θ)⁻¹ ^ (s : ℕ)) * v false θ = w (1, θ)
    rw [h1]; simp; field_simp
  · change (∑ s : Fin (Fintype.card R.Θ), (0 : ℂ) * (R.b θ)⁻¹ ^ (s : ℕ)) * v true θ +
      (∑ s : Fin (Fintype.card R.Θ), c2 s * (R.b θ)⁻¹ ^ (s : ℕ)) * v false θ = w (2, θ)
    rw [h2]; simp; field_simp

lemma cont_g : Continuous R.g := by
  refine continuous_pi fun τ => continuous_pi fun j => ?_
  unfold g
  split_ifs <;> fun_prop

lemma cont_y : Continuous R.y := by unfold y; fun_prop

/-- Perturbation of the model. -/
lemma perturb (v : ℕ → Bool → R.Θ → ℂ) (hv : ∀ n i, Sym R.cj (v n i))
    (hlim : Tendsto v atTop (𝓝 R.vhat)) :
    ∃ n, (∀ θ, v n false θ ≠ 0) ∧ 0 < (v n true R.o).re ∧ 0 < (v n false R.o).re ∧
      ∃ cs : R.I → ℝ, ∃ δ > 0, (∀ τ, δ ≤ cs τ) ∧ rcomb (R.g (v n)) cs = R.y (v n) := by
  have hv0 : ∀ θ, R.vhat false θ ≠ 0 := by simp [vhat]
  obtain ⟨κ, hκ, ε, hε, hst⟩ := stable R.σ (R.g R.vhat) (R.g_surj hv0)
  have hcp := R.card_pos
  set δ : ℝ := 1 / (2 * Fintype.card R.Θ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hchat : ∀ τ, δ ≤ R.chat τ := fun τ =>
    div_le_div_of_nonneg_right (one_le_pow₀ R.hμ.le) (by positivity)
  have hg := (R.cont_g.tendsto _).comp hlim
  have hres : Tendsto (fun n => R.y (v n) - rcomb (R.g (v n)) R.chat) atTop (𝓝 0) := by
    have := ((R.cont_y.tendsto _).comp hlim).sub
      (((by unfold rcomb; fun_prop : Continuous fun g : R.I → R.J → ℂ => rcomb g R.chat).tendsto _).comp hg)
    rwa [R.model, sub_self] at this
  have hat : ∀ i, Tendsto (fun n => (v n i R.o).re) atTop (𝓝 1) := by
    intro i
    have := (Complex.continuous_re.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) R.o)
    have e : (R.vhat i R.o).re = 1 := by cases i <;> norm_num [vhat, idem]
    rwa [e] at this
  have hne : ∀ᶠ n in atTop, ∀ θ, v n false θ ≠ 0 := eventually_all.2 fun θ =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim false) θ).eventually_ne (hv0 θ)
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := ((Metric.tendsto_nhds.1 hg ε hε).and
    (((tendsto_zero_iff_norm_tendsto_zero.1 hres).eventually (gt_mem_nhds (show 0 < δ / (2 * κ) by positivity))).and
    (hne.and (((hat true).eventually (lt_mem_nhds one_pos)).and
      ((hat false).eventually (lt_mem_nhds one_pos)))))).exists
  obtain ⟨c, hc, hcn⟩ := hst (R.g (v n)) (fun τ => by
      rw [← dist_eq_norm]; exact ((dist_le_pi_dist _ _ τ).trans hn1.le))
    (R.g_sym (hv n)) (R.y (v n) - rcomb (R.g (v n)) R.chat) ((R.y_sym (hv n)).sub (Sym.rcomb _ (R.g_sym (hv n)) _))
  refine ⟨n, hn3, hn4, hn5, R.chat + c, δ / 2, by positivity, fun τ => ?_, ?_⟩
  · have h1 : |c τ| ≤ δ / 2 := by
      refine ((norm_le_pi_norm c τ).trans hcn).trans ?_
      have := (lt_div_iff₀ (by positivity)).1 hn2; linarith
    have := neg_abs_le (c τ); have := hchat τ
    simp only [Pi.add_apply]; linarith
  · rw [rcomb_add, hc, add_sub_cancel]

end Roots
namespace Roots
variable (R : Roots)

lemma tend_inv (θ : R.Θ) (a : ℂ) : Tendsto (fun t : ℕ => (R.b θ)⁻¹ ^ t * a) atTop (𝓝 0) := by
  have : ‖(R.b θ)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (R.gt θ)
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).mul_const a

lemma tend_idem (θ : R.Θ) : Tendsto (fun t : ℕ => (R.b θ / R.μ) ^ t) atTop (𝓝 (R.idem θ)) := by
  unfold idem
  have : (R.μ : ℂ) ≠ 0 := by exact_mod_cast R.μ_pos.ne'
  split_ifs with h
  · subst h; simp [R.ho, this]
  · refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg R.μ_pos.le, div_lt_one R.μ_pos]
    exact R.lt θ h

lemma tend_shift {α : Type} {l : Filter α} {f : ℕ → α} (h : Tendsto f atTop l) (d : ℕ) :
    Tendsto (fun t => f (t + d)) atTop l := h.comp (tendsto_add_atTop_nat d)

/-- Candidate eigenvectors. -/
noncomputable def cand (n : ℕ) (i : Bool) : R.E :=
  if i then 2 * (R.pw n + R.pw (-n)) - (⌈R.μ ^ n⌉ : ℤ) else (⌈R.μ ^ n⌉ : ℤ)

lemma cand_mem (A : R.Lat) (n : ℕ) (i : Bool) : R.cand n i ∈ A.O := by
  unfold cand; split_ifs
  · exact sub_mem (mul_mem (ofNat_mem _ 2) (add_mem (A.mem _) (A.mem _))) (intCast_mem _ _)
  · exact intCast_mem _ _

lemma cand_swap (n : ℕ) (i : Bool) (θ : R.Θ) (s : Bool) : R.cand n i (θ, s) = R.cand n i (θ, false) := by
  cases s <;> cases i <;> simp [cand, pw, pt, add_comm]

noncomputable def nv (n : ℕ) (i : Bool) (θ : R.Θ) : ℂ := (((R.μ ^ n)⁻¹ : ℝ) : ℂ) * R.cand n i (θ, false)

lemma tend_cand : Tendsto R.nv atTop (𝓝 R.vhat) := by
  have hμ := R.μ_pos
  have hceil : Tendsto (fun n : ℕ => (((R.μ ^ n)⁻¹ * ⌈R.μ ^ n⌉ : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (R.μ ^ n)⁻¹ * ⌈R.μ ^ n⌉) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 + (R.μ⁻¹) ^ n) atTop (𝓝 1) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hμ).le
          (inv_lt_one_of_one_lt₀ R.hμ)).const_add 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => ?_) (fun n => ?_)
      · rw [inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]; exact Int.le_ceil _
      · rw [inv_mul_eq_div, div_le_iff₀ (by positivity), add_mul, one_mul, inv_pow,
          inv_mul_cancel₀ (by positivity)]
        exact (Int.ceil_lt_add_one _).le
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h1
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun θ => ?_
  cases i
  · simpa [nv, cand, vhat] using hceil
  · have hinv : Tendsto (fun n : ℕ => (R.b θ * R.μ)⁻¹ ^ n) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
      exact inv_lt_one_of_one_lt₀ (one_lt_mul_of_lt_of_le (R.gt θ) R.hμ.le)
    have := (((R.tend_idem θ).add hinv).const_mul 2).sub hceil
    convert this using 1
    · ext1 n
      simp [nv, cand, pw, pt]
      ring
    · simp [vhat]

variable (p : Bool → R.E) (ν : ℝ)

noncomputable def vv (i : Bool) (θ : R.Θ) : ℂ := ν * p i (θ, false)

def col (t0 t : ℕ) (τ : R.I) : Col := (τ.1, τ.2.1, t + (t0 + Fintype.card R.Θ + 1) - τ.2.2)

lemma L_eq (hp : ∀ i θ, p i (θ, true) = p i (θ, false)) (t0 t : ℕ) (τ : R.I) (j : R.J) :
    L (R.G p) (fun t => R.N ν (t + (t0 + Fintype.card R.Θ + 1))) (R.col t0) t τ j =
      R.g (R.vv p ν) τ j + (R.b j.2)⁻¹ ^ (t + (t0 + Fintype.card R.Θ + 1)) *
        ((if (sel j.1).1 = τ.1 then R.vv p ν τ.1 j.2 else 0) +
          (if (sel j.1).1 = τ.2.1 then R.vv p ν τ.2.1 j.2 else 0)) +
      (R.b j.2)⁻¹ ^ (t + (t0 + Fintype.card R.Θ + 1)) * (R.b j.2)⁻¹ ^ (t + (t0 + Fintype.card R.Θ + 1) - τ.2.2) *
        (if (sel j.1).2 then (if (sel j.1).1 = τ.1 then R.vv p ν τ.2.1 j.2 else 0)
          else (if (sel j.1).1 = τ.2.1 then R.vv p ν τ.1 j.2 else 0)) := by
  obtain ⟨i, i', s⟩ := τ
  obtain ⟨k, θ⟩ := j
  obtain ⟨l, hl⟩ : ∃ l, t + (t0 + Fintype.card R.Θ + 1) = l + s + 1 :=
    ⟨t + t0 + Fintype.card R.Θ - s, by omega⟩
  have hl' : t + (t0 + Fintype.card R.Θ + 1) - s = l + 1 := by omega
  simp only [L, col, hl']
  rw [hl]
  have hb := R.b_ne θ
  have e1 : (R.b θ)⁻¹ ^ (l + s + 1) * R.b θ ^ (l + 1) = (R.b θ)⁻¹ ^ (s : ℕ) := by
    rw [show l + s + 1 = (l + 1) + s by ring, pow_add, inv_pow, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ hb), one_mul]
  have f1 : ∀ (n : ℕ), R.pw n (θ, false) = R.b θ ^ n ∧ R.pw (-n) (θ, false) = (R.b θ)⁻¹ ^ n ∧
      R.pw n (θ, true) = (R.b θ)⁻¹ ^ n ∧ R.pw (-n) (θ, true) = R.b θ ^ n := by
    intro n; simp [pw, pt]
  obtain ⟨f1, f2, f3, f4⟩ := f1 (l + 1)
  rw [N_apply, G_pair R p i i' (l + 1) l.succ_pos]
  simp only [g, vv, ← e1, Pi.add_apply, ite_apply, Pi.mul_apply, Pi.zero_apply, hp]
  generalize sel k = q
  obtain ⟨r, side⟩ := q
  cases side <;> simp only [f1, f2, f3, f4, hp] <;>
  generalize (R.b θ)⁻¹ ^ (l + s + 1) = u <;>
  generalize R.b θ ^ (l + 1) = a <;>
  generalize (R.b θ)⁻¹ ^ (l + 1) = a' <;> cases r <;> cases i <;> cases i' <;> simp only [eq_self_iff_true, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false] <;> ring

lemma L_tend (hp : ∀ i θ, p i (θ, true) = p i (θ, false)) (t0 : ℕ) :
    Tendsto (L (R.G p) (fun t => R.N ν (t + (t0 + Fintype.card R.Θ + 1))) (R.col t0)) atTop
      (𝓝 (R.g (R.vv p ν))) := by
  refine tendsto_pi_nhds.2 fun τ => tendsto_pi_nhds.2 fun j => ?_
  simp only [R.L_eq p ν hp]
  set d := t0 + Fintype.card R.Θ + 1
  have h1 := fun a => tend_shift (R.tend_inv j.2 a) d
  have h2 := fun a => (tend_shift (R.tend_inv j.2 1) d).mul (tend_shift (R.tend_inv j.2 a) (d - τ.2.2))
  have e2 : ∀ t, t + d - τ.2.2 = t + (d - τ.2.2) := fun t => by have := τ.2.2.2; omega
  simp only [e2, mul_assoc]
  simp only [mul_one, add_zero, zero_mul] at h1 h2
  convert ((h1 _).const_add (R.g (R.vv p ν) τ j)).add (h2 _) using 1
  simp

end Roots
namespace Roots
variable (R : Roots) (p : Bool → R.E) (ν : ℝ)

lemma lat_mem (A : R.Lat) (hp : ∀ i, p i ∈ A.O) {Z : R.V} (h : Fried.Core.Build.Lat (R.G p) Z) (r : Bool) :
    Z r ∈ A.O := by
  obtain ⟨f, rfl⟩ := h
  induction f using Finsupp.induction_linear with
  | zero => rw [val_zero]; exact zero_mem _
  | add f g hf hg => rw [val_add]; exact add_mem hf hg
  | single c k =>
    rw [val_single]
    have : R.G p c r ∈ A.O := gen_mem A.O R.pw A.mem p hp c r
    exact zsmul_mem this k

lemma N_sym (A : R.Lat) (hp : ∀ i, p i ∈ A.O) (t : ℕ) (Z : R.V) (h : Fried.Core.Build.Lat (R.G p) Z) :
    Sym R.σ (R.N ν t Z) := by
  rintro ⟨k, θ⟩
  simp only [σ, N_apply, R.hcj, A.sym _ (R.lat_mem p A hp h _) θ, map_mul, map_pow, map_inv,
    Complex.conj_ofReal]
  simp

lemma finite_lat (A : R.Lat) (hpO : ∀ i, p i ∈ A.O) (hp : ∀ i θ, p i (θ, true) = p i (θ, false))
    (hne : ∀ θ, p false (θ, false) ≠ 0) (hν : 0 < ν) (t : ℕ) (K : ℝ) :
    {Z | Fried.Core.Build.Lat (R.G p) Z ∧ ‖R.N ν t Z‖ ≤ K}.Finite := by
  set K' : ℝ := max K 0 * (ν⁻¹ * R.μ ^ t)
  have hμ := R.μ_pos
  have hK' : 0 ≤ K' := by positivity
  have h1 : ∀ Z, ‖R.N ν t Z‖ ≤ K → ∀ j : R.J, ‖Z (sel j.1).1 (j.2, (sel j.1).2)‖ ≤ K' := by
    intro Z hZ j
    have := (norm_le_pi_norm _ j).trans (hZ.trans (le_max_left K 0))
    rw [N_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le, norm_pow, norm_inv] at this
    have hb : 0 < ‖R.b j.2‖ := norm_pos_iff.2 (R.b_ne _)
    calc _ = (ν * ‖R.b j.2‖⁻¹ ^ t * ‖Z (sel j.1).1 (j.2, (sel j.1).2)‖) * (ν⁻¹ * ‖R.b j.2‖ ^ t) := by
          rw [inv_pow]; field_simp
      _ ≤ K' := mul_le_mul this (by have := R.b_le j.2; gcongr) (by positivity) (le_max_right _ _)
  let c : R.Θ → ℝ := fun θ => 3 * (‖p‖ * K') / ‖p false (θ, false)‖
  have hc : ∀ θ, 0 ≤ c θ := fun θ => by positivity
  set B := K' + ∑ θ, c θ
  have hB : K' ≤ B := le_add_of_nonneg_right (sum_nonneg fun θ _ => hc θ)
  have hpn : ∀ i θ, ‖p i (θ, false)‖ ≤ ‖p‖ := fun i θ => (norm_le_pi_norm (p i) _).trans (norm_le_pi_norm p i)
  refine (Set.Finite.pi (t := fun _ : Bool => {f | f ∈ A.O ∧ ‖f‖ ≤ B}) fun _ => A.fin B).subset ?_
  rintro Z ⟨hZ, hn⟩ r -
  refine ⟨R.lat_mem p A hpO hZ r, (pi_norm_le_iff_of_nonneg (hK'.trans hB)).2 ?_⟩
  rintro ⟨θ, s⟩
  have a0 : ‖Z false (θ, false)‖ ≤ K' := h1 Z hn (0, θ)
  have a1 : ‖Z true (θ, false)‖ ≤ K' := h1 Z hn (1, θ)
  have a2 : ‖Z true (θ, true)‖ ≤ K' := h1 Z hn (2, θ)
  rcases r with _ | _ <;> rcases s with _ | _
  · exact a0.trans hB
  · have hcb : c θ ≤ B := by
      have := single_le_sum (fun θ _ => hc θ) (mem_univ θ)
      linarith
    refine le_trans ?_ hcb
    have hr := R.rel_lat p hZ θ
    simp only [hp] at hr
    have e : p false (θ, false) * Z false (θ, true) = p false (θ, false) * Z false (θ, false) +
        p true (θ, false) * Z true (θ, false) - p true (θ, false) * Z true (θ, true) := by
      linear_combination -hr
    have m : ∀ i z, ‖z‖ ≤ K' → ‖p i (θ, false) * z‖ ≤ ‖p‖ * K' := fun i z hz => by
      rw [norm_mul]; exact mul_le_mul (hpn i θ) hz (norm_nonneg _) (norm_nonneg _)
    rw [le_div_iff₀' (norm_pos_iff.2 (hne θ)), ← norm_mul, e]
    linarith [norm_sub_le (p false (θ, false) * Z false (θ, false) +
        p true (θ, false) * Z true (θ, false)) (p true (θ, false) * Z true (θ, true)),
      norm_add_le (p false (θ, false) * Z false (θ, false)) (p true (θ, false) * Z true (θ, false)),
      m false _ a0, m true _ a1, m true _ a2]
  · exact a1.trans hB
  · exact a2.trans hB

lemma T_tend (hp : ∀ i θ, p i (θ, true) = p i (θ, false)) (s d : ℕ) :
    Tendsto (fun q : ℕ => (((R.μ ^ (q + d))⁻¹ : ℝ) : ℂ) • R.N ν (q + s) (R.T p (q + s + (q + d)))) atTop
      (𝓝 (R.y (R.vv p ν))) := by
  refine tendsto_pi_nhds.2 ?_
  rintro ⟨k, θ⟩
  have hμ : (R.μ : ℂ) ≠ 0 := by exact_mod_cast R.μ_pos.ne'
  have hb := R.b_ne θ
  have hinv : Tendsto (fun t : ℕ => (R.μ : ℂ)⁻¹ ^ t) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg R.μ_pos.le]
    exact inv_lt_one_of_one_lt₀ R.hμ
  have hi := tend_shift hinv d
  have hx := tend_shift (R.tend_inv θ 1) s
  simp only [mul_one] at hx
  have htail := (hx.mul (hi.mul (hx.mul (tend_shift (R.tend_inv θ 1) d)))).sub ((hi.mul hx).const_mul 2)
  simp only [mul_one, mul_zero, zero_mul, sub_zero] at htail
  have := ((tend_shift (R.tend_idem θ) d).add htail).mul_const (R.vv p ν (sel k).1 θ)
  rw [add_zero] at this
  refine this.congr fun q => ?_
  have f : ∀ (n : ℕ) (sd : Bool), R.pw n (θ, sd) + R.pw (-n) (θ, sd) = R.b θ ^ n + (R.b θ)⁻¹ ^ n := by
    intro n sd; cases sd <;> simp [pw, pt, add_comm]
  have hs : ∀ i sd, p i (θ, sd) = p i (θ, false) := by intro i sd; cases sd <;> simp [hp]
  simp only [Pi.smul_apply, smul_eq_mul, N_apply, T, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, f, hs, vv,
    Pi.ofNat_apply]
  push_cast
  have e : (R.b θ)⁻¹ ^ (q + s) * R.b θ ^ (q + s) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hb)]
  simp only [pow_add, div_eq_mul_inv, mul_pow, inv_pow] at e ⊢
  linear_combination (-(ν * p (sel k).1 (θ, false) * ((R.μ ^ q)⁻¹ * (R.μ ^ d)⁻¹) * (R.b θ ^ q * R.b θ ^ d))) * e

lemma real_o (A : R.Lat) {f : R.E} (hf : f ∈ A.O) : ((f (R.o, false)).re : ℂ) = f (R.o, false) := by
  have := A.sym f hf R.o false
  rw [(R.cj_o _).2 rfl] at this
  exact Complex.conj_eq_iff_re.1 this.symm

lemma main_aux (A : R.Lat) (hpO : ∀ i, p i ∈ A.O) (hp : ∀ i θ, p i (θ, true) = p i (θ, false))
    (hν : 0 < ν) (hne : ∀ θ, R.vv p ν false θ ≠ 0)
    (hpos : ∀ i, 0 < (R.vv p ν i R.o).re) (cs : R.I → ℝ) (δ : ℝ) (hδ : 0 < δ) (hcs : ∀ τ, δ ≤ cs τ)
    (hcs' : rcomb (R.g (R.vv p ν)) cs = R.y (R.vv p ν)) : Nonempty (CyclicDatum R.μ) := by
  have hne' : ∀ θ, p false (θ, false) ≠ 0 := fun θ h => hne θ (by simp [vv, h])
  have hμ := R.μ_pos
  obtain ⟨κ, hκ, ε, hε, hst⟩ := stable R.σ _ (R.g_surj hne)
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (R.L_tend p ν hp 0) ε hε)
  set s := t0 + Fintype.card R.Θ + 1 with hs
  have hL := R.L_tend p ν hp t0
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hL).exists_norm_le
  let dd : Finset Col → ℕ := fun C0 => s + 2 * C0.sup (·.2.2) + 3
  let req : Finset Col := {(false, false, 0), (false, false, 1), (true, true, 1), (false, true, 1)}
  obtain ⟨C0, Q, hQ⟩ := multiscale (R.G p) (fun t => R.N ν (t + s)) (R.col t0) R.σ R.μ κ (max B 0)
    R.hμ.le hκ (le_max_right _ _) (fun t Z => by simpa [add_right_comm] using R.N_up ν (t + s) Z)
    (fun t Z => by simpa [add_right_comm] using R.N_down ν (t + s) Z)
    (fun t i => (norm_le_pi_norm _ i).trans ((hB _ ⟨t, rfl⟩).trans (le_max_left _ _)))
    (fun t Z => R.N_sym p ν A hpO _ Z)
    (fun t => hst _ (fun τ => by
      have := ht0 (t + t0) (by omega)
      have e : L (R.G p) (fun t => R.N ν (t + (0 + Fintype.card R.Θ + 1))) (R.col 0) (t + t0) =
          L (R.G p) (fun t => R.N ν (t + s)) (R.col t0) t := by
        funext τ
        simp only [L, col, show t + t0 + (0 + Fintype.card R.Θ + 1) = t + s by omega,
          show t + t0 + (0 + Fintype.card R.Θ + 1) - τ.2.2 = t + (t0 + Fintype.card R.Θ + 1) - τ.2.2 by omega]
        rw [show t + s - τ.2.2 = t + (t0 + Fintype.card R.Θ + 1) - τ.2.2 from rfl]
      rw [e] at this
      rw [← dist_eq_norm]; exact (dist_le_pi_dist _ _ τ).trans this.le)
      (fun τ => R.N_sym p ν A hpO _ _ (lat_gen _ _)))
    (R.finite_lat p ν A hpO hp hne' hν _) req (fun C0 q => R.T p (q + s + (q + dd C0)))
    (fun C0 q => R.lat_T p _ (by omega)) (fun C0 q => R.μ ^ (q + dd C0)) (fun _ _ => by positivity)
    (fun C0 => by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 R.hμ
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt 0 R.hμ
      have := (h1.add h2).div_const (R.μ ^ dd C0)
      simp only [add_zero, zero_div] at this
      refine this.congr fun q => ?_
      simp only [pow_one, pow_zero, pow_add]; ring)
    _ cs δ hδ hcs hL (fun C0 => by rw [hcs']; exact R.T_tend p ν hp s _)
  obtain ⟨f, hf, hf0, hfr, hfs⟩ := hQ Q le_rfl
  have hdd : dd C0 = s + 2 * C0.sup (·.2.2) + 3 := rfl
  let pr : Bool → ℝ := fun i => (p i (R.o, false)).re
  have hpr : ∀ i, ((pr i : ℝ) : ℂ) = p i (R.o, false) := fun i => R.real_o A (hpO i)
  have hmem : ∀ c ∈ req, c ∈ f.support := fun c hc => Finsupp.mem_support_iff.2 (hfr c hc).ne'
  refine datum_of (Q + s + (Q + dd C0)) (by omega) f.support (fun c hc => ?_) (fun c => (f c).toNat)
    (fun c hc => by have := hf0 c; have := Finsupp.mem_support_iff.1 hc; omega)
    (hmem _ (by simp [req])) (hmem _ (by simp [req])) (hmem _ (by simp [req])) (hmem _ (by simp [req]))
    R.μ pr (fun i => ?_) (fun r => ?_)
  · rcases hfs c (Finsupp.mem_support_iff.1 hc) with h | ⟨t, ht, τ, rfl⟩
    · have : c.2.2 ≤ C0.sup (·.2.2) := le_sup (f := (·.2.2)) h
      omega
    · simp only [col]; omega
  · have := hpos i
    simp only [vv, ← hpr, ← Complex.ofReal_mul, Complex.ofReal_re] at this
    exact pos_of_mul_pos_right this hν.le
  · apply Complex.ofReal_injective
    have := congrFun (congrFun hf r) (R.o, false)
    simp only [val, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, T, G] at this
    have eT : ∀ m : ℕ, ((R.pw m + R.pw (-m) - 2) * p r) (R.o, false) =
        (((R.μ ^ m + (R.μ ^ m)⁻¹ - 2) * pr r : ℝ) : ℂ) := by
      intro m; push_cast; rw [hpr]; simp [pw, pt, R.ho]
    rw [← eT, ← this, Complex.ofReal_sum]
    refine sum_congr rfl fun c _ => ?_
    have : ((f c).toNat : ℝ) = f c := by exact_mod_cast Int.toNat_of_nonneg (hf0 c)
    rw [this, Complex.ofReal_mul]
    congr 1
    · have e1 := map_gen Complex.ofRealHom (fun l => R.μ ^ l) pr c r
      have e2 := map_gen (Pi.evalRingHom (fun _ : R.Θ × Bool => ℂ) (R.o, false)) R.pw p c r
      refine e1.trans (Eq.trans ?_ e2.symm)
      congr 1
      · ext1 k; simp [pw, pt, R.ho]
      · ext1 i; exact hpr i

lemma main (A : R.Lat) : Nonempty (CyclicDatum R.μ) := by
  have hμ := R.μ_pos
  obtain ⟨n, h1, h2, h3, cs, δ, hδ, hcs, hcs'⟩ := R.perturb R.nv (fun n i θ => by
    simp only [nv, A.sym _ (R.cand_mem A n i) θ, map_mul, Complex.conj_ofReal]) R.tend_cand
  exact R.main_aux (R.cand n) _ A (R.cand_mem A n) (fun i θ => R.cand_swap n i θ true) (by positivity)
    h1 (fun i => by cases i; exacts [h3, h2]) cs δ hδ hcs hcs'

end Roots

end Fried.Core.Build
