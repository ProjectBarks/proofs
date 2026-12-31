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

public import Fried.Full.Base
public import Fried.Core.Rounding

/-! Basic facts on the roots, the ring `𝒪`, the space `W(q)` and the scaling `𝒩_t`. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Fried.Full.Assemble

open Finset Filter Topology
open Fried.Core.Build (val_add val_sub val_zero val_single val_sum rcomb_add rcomb_sub rcomb_smul)

noncomputable section

/-! ### Combinations -/

section Comb
variable {I J : Type} [Fintype I] [Fintype J]

lemma rcomb_apply (g : I → J → ℂ) (c : I → ℝ) (j : J) : rcomb g c j = ∑ i, (c i : ℂ) * g i j := by
  simp [rcomb]

lemma sym_rcomb {σ : J → J} {g : I → J → ℂ} (hg : ∀ i, Sym σ (g i)) (c : I → ℝ) :
    Sym σ (rcomb g c) := Fried.Core.Build.Sym.rcomb g hg c

lemma sym_sub {σ : J → J} {w w' : J → ℂ} (h : Sym σ w) (h' : Sym σ w') : Sym σ (w - w') :=
  Fried.Core.Build.Sym.sub h h'

lemma sym_smul {σ : J → J} {w : J → ℂ} (h : Sym σ w) (a : ℝ) : Sym σ ((a : ℂ) • w) :=
  Fried.Core.Build.Sym.smul h a

end Comb

lemma val_induct {Cl V : Type} [AddCommGroup V] (G : Cl → V) {P : V → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hs : ∀ c (k : ℤ), P (k • G c)) (f : Cl →₀ ℤ) :
    P (val G f) := by
  induction f using Finsupp.induction_linear with
  | zero => rw [show val G 0 = 0 from val_zero G]; exact h0
  | add f g hf hg => rw [show val G (f + g) = val G f + val G g from val_add G f g]; exact hadd _ _ hf hg
  | single c k => rw [show val G (Finsupp.single c k) = k • G c from val_single G c k]; exact hs c k

lemma lat_sub {Cl V : Type} [AddCommGroup V] {G : Cl → V} {Z W : V} (h : Lat G Z) (h' : Lat G W) :
    Lat G (Z - W) := Fried.Core.Build.Lat.sub h h'

variable (R : Roots)

/-! ### Roots -/

lemma μ_pos : 0 < R.μ := by linarith [R.hμ]

lemma norm_o : ‖R.b R.o‖ = R.μ := by rw [R.ho, Complex.norm_real, Real.norm_of_nonneg (μ_pos R).le]

lemma norm_iv (θ : R.Θ) : ‖R.b (R.iv θ)‖ = ‖R.b θ‖⁻¹ := by rw [R.hiv, norm_inv]

lemma norm_cj (θ : R.Θ) : ‖R.b (R.cj θ)‖ = ‖R.b θ‖ := by rw [R.hcj, Complex.norm_conj]

lemma b_ne (θ : R.Θ) : R.b θ ≠ 0 := by
  have := μ_pos R
  refine norm_pos_iff.1 ?_
  by_cases h : θ = R.o
  · rw [h, norm_o]; exact this
  by_cases h' : θ = R.iv R.o
  · rw [h', norm_iv, norm_o]; positivity
  exact lt_trans (by positivity) (R.inside θ h h').1

lemma norm_pos' (θ : R.Θ) : 0 < ‖R.b θ‖ := norm_pos_iff.2 (b_ne R θ)

lemma iv_iv (θ : R.Θ) : R.iv (R.iv θ) = θ := R.inj (by rw [R.hiv, R.hiv, inv_inv])

lemma cj_o : R.cj R.o = R.o := R.inj (by rw [R.hcj, R.ho, Complex.conj_ofReal])

lemma iv_o_ne : R.iv R.o ≠ R.o := fun h => by
  have h1 := norm_iv R R.o
  rw [h, norm_o] at h1
  linarith [R.hμ, inv_lt_one_of_one_lt₀ R.hμ]

lemma two_le_card : 2 ≤ Fintype.card R.Θ :=
  Fintype.one_lt_card_iff.2 ⟨_, _, iv_o_ne R⟩

/-! ### The ring `𝒪` -/

lemma pw_mem (k : ℤ) : R.pw k ∈ R.O := Subring.subset_closure ⟨k, rfl⟩

lemma sym_pw (k : ℤ) : Sym R.cj (R.pw k) := fun θ => by simp [Roots.pw, R.hcj]

lemma sym_of_mem {f : R.E} (hf : f ∈ R.O) : Sym R.cj f := by
  induction hf using Subring.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact sym_pw R k
  | one => intro θ; simp
  | add x y _ _ hx hy => intro θ; simp [hx θ, hy θ]
  | zero => intro θ; simp
  | neg x _ hx => intro θ; simp [hx θ]
  | mul x y _ _ hx hy => intro θ; simp [hx θ, hy θ]

lemma ι_pw (k : ℤ) : R.ι (R.pw k) = R.pw (-k) := by
  ext θ; simp [Roots.ι, Roots.pw, R.hiv]

lemma real_o {f : R.E} (hf : Sym R.cj f) : ((f R.o).re : ℂ) = f R.o := by
  have := hf R.o
  rw [cj_o] at this
  exact Complex.conj_eq_iff_re.1 this.symm

/-! ### Coordinates -/

/-- The component of `Z` on side `k.1` and row `k.2`. -/
def comp (Z : R.V) (k : Bool × Bool) : R.E := fun θ => Z (k, θ)

@[simp] lemma mk'_apply (X Y : Bool → R.E) (s i : Bool) (θ : R.Θ) :
    R.mk' X Y ((s, i), θ) = if s then Y i θ else X i θ := rfl

lemma comp_G (p : Bool → R.E) (c : Term) (k : Bool × Bool) :
    comp R (R.G p c) k = if k.1 then (if k.2 = c.2.1 then R.pw (-c.2.2) * p c.1 else 0)
      else (if k.2 = c.1 then R.pw c.2.2 * p c.2.1 else 0) := by
  obtain ⟨_ | _, r⟩ := k <;> ext θ <;> simp [comp, Roots.G, Roots.gen, ι_pw]

lemma comp_G_mem {p : Bool → R.E} (hp : ∀ i, p i ∈ R.O) (c : Term) (k : Bool × Bool) :
    comp R (R.G p c) k ∈ R.O := by
  rw [comp_G]
  split_ifs
  exacts [mul_mem (pw_mem R _) (hp _), zero_mem _, mul_mem (pw_mem R _) (hp _), zero_mem _]

lemma comp_lat_mem {p : Bool → R.E} (hp : ∀ i, p i ∈ R.O) {Z : R.V} (h : Lat (R.G p) Z)
    (k : Bool × Bool) : comp R Z k ∈ R.O := by
  obtain ⟨f, rfl⟩ := h
  exact val_induct _ (P := fun Z => comp R Z k ∈ R.O) (zero_mem _) (fun _ _ => add_mem)
    (fun c n => zsmul_mem (comp_G_mem R hp c k) n) f

/-! ### Scaling -/

/-- `θ♯`, or `1` on the circle. -/
def amp (θ : R.Θ) : ℂ :=
  if ‖R.b θ‖ = 1 then 1 else if 1 < ‖R.b θ‖ then R.b θ else (R.b θ)⁻¹

lemma sc_eq (t : ℕ) (θ : R.Θ) : R.sc t θ = (amp R θ ^ t)⁻¹ := by
  unfold Roots.sc amp
  split_ifs <;> simp [inv_pow]

lemma one_le_amp (θ : R.Θ) : 1 ≤ ‖amp R θ‖ := by
  unfold amp
  split_ifs with h h'
  · simp
  · exact h'.le
  · rw [norm_inv]; exact (one_le_inv₀ (norm_pos' R θ)).2 (not_lt.1 h')

lemma amp_ne (θ : R.Θ) : amp R θ ≠ 0 := norm_pos_iff.1 (by linarith [one_le_amp R θ])

lemma amp_iv (θ : R.Θ) : amp R (R.iv θ) = amp R θ := by
  have h0 := norm_pos' R θ
  unfold amp
  rw [norm_iv, R.hiv]
  rcases lt_trichotomy ‖R.b θ‖ 1 with h | h | h
  · have : 1 < ‖R.b θ‖⁻¹ := (one_lt_inv₀ h0).2 h
    simp [h.ne, h.not_gt, this.ne', this]
  · simp [h]
  · have : ‖R.b θ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
    simp [h.ne', h, this.ne, this.not_gt]

lemma amp_cj (θ : R.Θ) : amp R (R.cj θ) = starRingEnd ℂ (amp R θ) := by
  unfold amp
  rw [norm_cj, R.hcj]
  split_ifs <;> simp

lemma amp_o : amp R R.o = R.μ := by
  simp [amp, norm_o, R.hμ, R.hμ.ne']; exact R.ho

lemma amp_lt {θ : R.Θ} (h : θ ≠ R.o) (h' : θ ≠ R.iv R.o) : ‖amp R θ‖ < R.μ := by
  obtain ⟨h1, h2⟩ := R.inside θ h h'
  unfold amp
  split_ifs
  · simpa using R.hμ
  · exact h2
  · rw [norm_inv]; exact (inv_lt_comm₀ (norm_pos' R θ) (μ_pos R)).2 h1

lemma amp_le (θ : R.Θ) : ‖amp R θ‖ ≤ R.μ := by
  have : ‖amp R R.o‖ = R.μ := by rw [amp_o, ← R.ho, norm_o]
  by_cases h : θ = R.o
  · rw [h, this]
  by_cases h' : θ = R.iv R.o
  · rw [h', amp_iv, this]
  exact (amp_lt R h h').le

/-- `ν 𝒩_t` as an additive map. -/
def Nh (ν : ℝ) (t : ℕ) : R.V →+ R.V where
  toFun := R.N ν t
  map_zero' := by ext; simp [Roots.N]
  map_add' Z W := by ext; simp [Roots.N, mul_add]

lemma Nh_apply (ν : ℝ) (t : ℕ) (Z : R.V) (j : R.J) :
    Nh R ν t Z j = ν * (amp R j.2 ^ t)⁻¹ * Z j := by
  change R.N ν t Z j = _
  rw [Roots.N, sc_eq]

lemma Nh_succ (ν : ℝ) (t : ℕ) (Z : R.V) (j : R.J) :
    Nh R ν (t + 1) Z j = (amp R j.2)⁻¹ * Nh R ν t Z j := by
  simp only [Nh_apply]; ring

lemma N_down (ν : ℝ) (t : ℕ) (Z : R.V) : ‖Nh R ν (t + 1) Z‖ ≤ ‖Nh R ν t Z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [Nh_succ, norm_mul, norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_amp R _))).trans
    (norm_le_pi_norm _ j)

lemma norm_N_succ (ν : ℝ) (t : ℕ) (Z : R.V) (j : R.J) :
    ‖Nh R ν t Z j‖ = ‖amp R j.2‖ * ‖Nh R ν (t + 1) Z j‖ := by
  rw [Nh_succ, norm_mul, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 (amp_ne R _))]

lemma N_up (ν : ℝ) (t : ℕ) (Z : R.V) : ‖Nh R ν t Z‖ ≤ R.μ * ‖Nh R ν (t + 1) Z‖ := by
  have := μ_pos R
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [norm_N_succ]
  exact mul_le_mul (amp_le R _) (norm_le_pi_norm _ j) (norm_nonneg _) this.le

lemma N_down_le (ν : ℝ) (t : ℕ) (Z : R.V) : ‖Nh R ν t Z‖ ≤ ‖Nh R ν 0 Z‖ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (N_down R ν t Z).trans ih

lemma finite_lat (hR : R.Good) {p : Bool → R.E} (hp : ∀ i, p i ∈ R.O) {ν : ℝ} (hν : 0 < ν)
    (t : ℕ) (K : ℝ) : {Z | Lat (R.G p) Z ∧ ‖Nh R ν t Z‖ ≤ K}.Finite := by
  have := μ_pos R
  set K' : ℝ := max K 0 * (ν⁻¹ * R.μ ^ t)
  have hK' : 0 ≤ K' := by positivity
  have hF := Set.Finite.pi (t := fun _ : Bool × Bool => {f | f ∈ R.O ∧ ‖f‖ ≤ K'}) fun _ => hR.fin K'
  refine (hF.image fun F (j : R.J) => F j.1 j.2).subset ?_
  rintro Z ⟨hZ, hn⟩
  refine ⟨comp R Z, fun k _ => ⟨comp_lat_mem R hp hZ k, (pi_norm_le_iff_of_nonneg hK').2 fun θ => ?_⟩, rfl⟩
  have h1 := (norm_le_pi_norm _ (k, θ)).trans (hn.trans (le_max_left K 0))
  rw [Nh_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le, norm_inv,
    norm_pow] at h1
  have hb : 0 < ‖amp R θ‖ := norm_pos_iff.2 (amp_ne R _)
  calc ‖comp R Z k θ‖ = (ν * (‖amp R θ‖ ^ t)⁻¹ * ‖Z (k, θ)‖) * (ν⁻¹ * ‖amp R θ‖ ^ t) := by
        unfold comp; field_simp
    _ ≤ K' := mul_le_mul h1 (by have := amp_le R θ; gcongr) (by positivity) (le_max_right _ _)

lemma sym_N {p : Bool → R.E} (hp : ∀ i, p i ∈ R.O) (ν : ℝ) (t : ℕ) {Z : R.V}
    (h : Lat (R.G p) Z) : Sym R.σ (Nh R ν t Z) := by
  rintro ⟨k, θ⟩
  have := sym_of_mem R (comp_lat_mem R hp h k) θ
  simp only [comp] at this
  simp [Roots.σ, Nh_apply, amp_cj, this]

/-! ### The scaled eigenvector -/

/-- `q = ν p`. -/
def qq (ν : ℝ) (p : Bool → R.E) : Bool → R.E := fun i => (ν : ℂ) • p i

lemma adm_qq {ν : ℝ} (hν : 0 < ν) {p : Bool → R.E} (hp : R.Adm p) : R.Adm (qq R ν p) :=
  fun i θ => mul_ne_zero (by exact_mod_cast hν.ne') (hp i θ)

lemma symQ_qq (ν : ℝ) {p : Bool → R.E} (hp : ∀ i, p i ∈ R.O) : R.SymQ (qq R ν p) :=
  fun i => sym_smul (sym_of_mem R (hp i)) ν

lemma Nh_G (ν : ℝ) (p : Bool → R.E) (t : ℕ) (τ : R.I) :
    Nh R ν t (R.G p (R.term t τ)) = R.Lt (qq R ν p) t τ := by
  ext ⟨⟨s, r⟩, θ⟩
  change R.N ν t _ _ = _
  simp only [Roots.Lt, Roots.N, Roots.G, Roots.gen, mk'_apply, qq]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp <;> ring

lemma Lt_eq (ν : ℝ) (p : Bool → R.E) (t : ℕ) :
    (fun τ => Nh R ν t (R.G p (R.term t τ))) = R.Lt (qq R ν p) t := funext (Nh_G R ν p t)

/-! ### The space `W(q)` -/

/-- The defect of the equation defining `W(q)`. -/
def gap (q : Bool → R.E) : R.V →+ R.E where
  toFun Z := (∑ i, R.ι (q i) * R.X Z i) - ∑ j, q j * R.ι (R.Y Z j)
  map_zero' := by ext; simp [Roots.X, Roots.Y, Roots.ι]
  map_add' Z W := by ext; simp [Roots.X, Roots.Y, Roots.ι]; ring

lemma W_iff (q : Bool → R.E) (Z : R.V) : R.W q Z ↔ gap R q Z = 0 := sub_eq_zero.symm

lemma W_N {ν : ℝ} {p : Bool → R.E} (t : ℕ) {Z : R.V} (h : R.W p Z) :
    R.W (qq R ν p) (Nh R ν t Z) := by
  rw [W_iff] at h ⊢
  ext θ
  have := congrFun h θ
  simp [gap, Roots.X, Roots.Y, Roots.ι, qq, Nh_apply, amp_iv] at this ⊢
  linear_combination ((ν : ℂ) * ν * (amp R θ ^ t)⁻¹) * this

lemma W_sub {q : Bool → R.E} {Z Z' : R.V} (h : R.W q Z) (h' : R.W q Z') : R.W q (Z - Z') := by
  rw [W_iff] at *; rw [map_sub, h, h', sub_zero]

lemma W_smul {q : Bool → R.E} {Z : R.V} (h : R.W q Z) (a : ℂ) : R.W q (a • Z) := by
  rw [W_iff] at *
  ext θ
  have := congrFun h θ
  simp [gap, Roots.X, Roots.Y, Roots.ι] at this ⊢
  linear_combination a * this

lemma W_rcomb {q : Bool → R.E} {I : Type} [Fintype I] {g : I → R.V} (h : ∀ i, R.W q (g i))
    (c : I → ℝ) : R.W q (rcomb g c) := by
  rw [W_iff, rcomb, map_sum]
  exact sum_eq_zero fun i _ => (W_iff R q _).1 (W_smul R (h i) _)

end

end Fried.Full.Assemble
