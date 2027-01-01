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

public import QuaternionKernel.Criterion.Loss
public import QuaternionKernel.Criterion.Gap

/-!
# Decay for a continuous walk read at one base point

`Z.prof f t = W^t f` and `Z.mu f T g = ∫ f(x) (W^T f)(g⁻¹ x) dx`.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset Crit Crit.Gap

noncomputable section

set_option linter.unusedSectionVars false

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X]

namespace Space

variable (Z : Space Γ X) {f : X → ℝ}

/-- The profile after `t` steps. -/
def prof (f : X → ℝ) (t : ℕ) : X → ℝ := Z.step^[t] f

/-- The weight of `g` at time `T`. -/
def mu (f : X → ℝ) (T : ℕ) (g : Γ) : ℝ := wm Z.ν f (tr g (Z.prof f T))

theorem prof_succ (f : X → ℝ) (t : ℕ) : Z.prof f (t + 1) = Z.step (Z.prof f t) :=
  Function.iterate_succ_apply' _ _ _

variable {Z}

theorem Tame.prof (hf : Z.Tame f) (t : ℕ) : Z.Tame (Z.prof f t) := by
  induction t with
  | zero => exact hf
  | succ t ih => rw [prof_succ]; exact ih.step

theorem wm_eq_zero {p q : X → ℝ} {B : Finset Γ}
    (hB : ∀ g x, p x ≠ 0 → tr g q x ≠ 0 → g ∈ B) {g : Γ} (hg : g ∉ B) :
    wm Z.ν p (tr g q) = 0 := by
  rw [wm_congr (g := fun _ => 0) fun x hx => by_contra fun h => hg (hB g x hx h), wm_const,
    mul_zero]

theorem Tame.cover_of (hf : Z.Tame f) {q : X → ℝ} (hq : Z.Tame q) :
    ∃ B : Finset Γ, ∀ g x, f x ≠ 0 → tr g q x ≠ 0 → g ∈ B := by
  obtain ⟨S, hS⟩ := hf.supp
  obtain ⟨B, hB⟩ := hq.local_fin Z.o S
  exact ⟨B, fun g x hx => hB g x (hS x hx)⟩

theorem Tame.isWeights (hf : Z.Tame f) : IsWeights (Z.mu f) := fun T => by
  obtain ⟨B, hB⟩ := hf.cover_of (hf.prof T)
  exact ⟨B.finite_toSet.subset fun g hg => by_contra fun h => hg (wm_eq_zero (Z := Z) hB h),
    fun g => wm_nonneg hf.wt fun _ => (hf.prof T).wt.nonneg _⟩

theorem Tame.per_prof_le (hf : Z.Tame f) {C : ℝ} (hC : ∀ (B : Finset Γ) x, ∑ g ∈ B, tr g f x ≤ C)
    (t : ℕ) (B : Finset Γ) (x : X) : ∑ g ∈ B, tr g (Z.prof f t) x ≤ C := by
  induction t generalizing x with
  | zero => exact hC B x
  | succ t ih =>
    have hb := fun g (_ : g ∈ B) => Z.bdd_tr (hf.prof t).bdd' g
    simp only [prof_succ, ← Z.step_tr]
    exact (wm_fsum (Z.wt_k x) B hb).symm.trans_le (Z.step_le (Bdd.sum B hb) ih x)

theorem Tame.total_le (hf : Z.Tame f) {C : ℝ} (hC : ∀ (B : Finset Γ) x, ∑ g ∈ B, tr g f x ≤ C)
    (T : ℕ) : mass (Z.mu f) T Set.univ ≤ (∫ x, f x ∂Z.ν) * C := by
  rw [mass_univ hf.isWeights]
  have hb := fun g (_ : g ∈ Criterion.supp hf.isWeights T) => Z.bdd_tr (hf.prof T).bdd' g
  rw [← wm_const]
  exact (wm_fsum hf.wt _ hb).symm.trans_le
    (wm_mono hf.wt (Bdd.sum _ hb) (Bdd.const C) fun x _ => hf.per_prof_le hC T _ x)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {H : Subgroup Γ} (σ : URep H E) (v : E)

/-- The section after `t` steps. -/
def Ψ (Z : Space Γ X) (f : X → ℝ) (t : ℕ) : X → E := sec (Z.prof f t) (coef σ v)

theorem Tame.isSec (hf : Z.Tame f) (t : ℕ) : Sec σ (Z.Ψ σ v f t) :=
  ⟨(hf.prof t).bdd_sec (norm_nonneg v) (norm_coef_le σ v),
    fun h x => (hf.prof t).sec_smul h (σ h) (coef_mul σ v h) x⟩

theorem Tame.vstep_Ψ (hf : Z.Tame f) (t : ℕ) : Z.vstep (Z.Ψ σ v f t) = Z.Ψ σ v f (t + 1) := by
  funext x; rw [Ψ, Ψ, prof_succ]; exact (hf.prof t).wv_k_sec _ x

theorem Tame.bdd_vstep (hf : Z.Tame f) (t : ℕ) : Bdd (Z.vstep (Z.Ψ σ v f t)) := by
  rw [hf.vstep_Ψ]; exact (hf.isSec σ v (t + 1)).bdd

/-- The trajectory started from `v`. -/
def Minor.traj [H.FiniteIndex] (m : Z.Minor) (hf : Z.Tame f) : Traj σ m.S m.K where
  N t := Z.N H (Z.Ψ σ v f t)
  u t := Z.u (Z.Ψ σ v f t)
  N_nonneg t := csum_nonneg (f := fun g => wm Z.ν (tr g Z.w) fun x => ‖Z.Ψ σ v f t x‖ ^ 2)
    fun g => wm_nonneg (Z.wt_tr Z.wt_w g) fun _ => sq_nonneg _
  drop t := by
    rw [← sub_nonneg, ← hf.vstep_Ψ σ v, (hf.isSec σ v t).drop_eq (hf.bdd_vstep σ v t)]
    exact csum_nonneg fun g => wm_nonneg (Z.wt_tr Z.wt_w g) (loss_nonneg (hf.isSec σ v t).bdd)
  equiv t := (hf.isSec σ v t).u_mul
  excess t := by
    rw [← hf.vstep_Ψ σ v]
    exact m.excess (hf.isSec σ v t) (hf.bdd_vstep σ v t)
  jump t g s hs := by
    rw [← hf.vstep_Ψ σ v]
    exact m.jump (hf.isSec σ v t) (hf.bdd_vstep σ v t) g hs

open Classical in
/-- The `H`-periodization of `f`. -/
def perH (H : Subgroup Γ) (f : X → ℝ) (x : X) : ℝ := ∑ᶠ g : Γ, if g ∈ H then tr g f x else 0

open Classical in
theorem perH_eq {x : X} {B : Finset Γ} (hB : ∀ g, tr g f x ≠ 0 → g ∈ B) :
    perH H f x = ∑ g ∈ B, if g ∈ H then tr g f x else 0 :=
  finsum_eq_sum_of_support_subset _ fun g hg => hB g fun h0 => hg (by simp [h0])

theorem Tame.N_zero_le [H.FiniteIndex] (hf : Z.Tame f) {C : ℝ}
    (hC : ∀ (B : Finset Γ) x, ∑ g ∈ B, tr g f x ≤ C) :
    Z.N H (Z.Ψ σ v f 0) ≤ Z.vol⁻¹ * ((∫ x, f x ∂Z.ν) * (C * ‖v‖ ^ 2)) := by
  classical
  obtain ⟨S, hS⟩ := hf.supp
  have hB : ∀ x g, tr g f x ≠ 0 → g ∈ Z.near x S := fun x g hg =>
    Z.mem_near.2 (Tame.tr_supp hS hg)
  -- `perH` is the real part of a scalar section
  let c : Γ → ℂ := fun g => if g ∈ H then 1 else 0
  have hc : ∀ g, ‖c g‖ ≤ 1 := fun g => by simp only [c]; split_ifs <;> simp
  have e : perH H f = fun x => (sec f c x).re := by
    funext x
    rw [perH_eq (hB x), sec_eq c (hB x), comb, Complex.re_sum]
    refine sum_congr rfl fun g _ => ?_
    simp only [c]; split_ifs <;> simp
  have hb : Bdd (perH H f) := e ▸ (hf.bdd_sec zero_le_one hc).comp (φ := Complex.re)
    Complex.continuous_re fun D => ⟨D, fun y hy => (Complex.abs_re_le_norm y).trans hy⟩
  have hpt : ∀ x, ‖Z.Ψ σ v f 0 x‖ ^ 2 ≤ C * ‖v‖ ^ 2 * perH H f x := fun x => by
    have h1 : ‖Z.Ψ σ v f 0 x‖ ≤ perH H f x * ‖v‖ := by
      refine (hf.norm_sec_le (coef σ v) (hB x)).trans_eq ?_
      rw [perH_eq (hB x), sum_mul]
      refine sum_congr rfl fun g _ => ?_
      unfold coef; split_ifs <;> simp
    have h2 : perH H f x ≤ C := by
      rw [perH_eq (hB x)]
      refine le_trans (sum_le_sum fun g _ => ?_) (hC _ x)
      split_ifs; exacts [le_rfl, hf.wt.nonneg _]
    have h3 : 0 ≤ perH H f x := by
      rw [perH_eq (hB x)]
      exact sum_nonneg fun g _ => by split_ifs; exacts [hf.wt.nonneg _, le_rfl]
    calc _ ≤ (perH H f x * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = perH H f x * ‖v‖ ^ 2 * perH H f x := by ring
      _ ≤ _ := by gcongr
  rw [N, J_eq, mul_comm _ (C * _), ← Z.I_per (H := H) (F := perH H f) hf fun x B hB => perH_eq hB,
    I, I]
  rw [← csum_mul_left (C * ‖v‖ ^ 2)]
  refine mul_le_mul_of_nonneg_left (csum_mono (H := H) fun g => ?_) (inv_nonneg.2 Z.vol_pos.le)
  rw [← wm_cmul]
  exact wm_mono (Z.wt_tr Z.tame_χ.wt g) (hf.isSec σ v 0).bdd.nsq (hb.cmul _) fun x _ => hpt x

theorem Tame.avg_eq (hf : Z.Tame f) (T : ℕ) :
    avg (Z.mu f) T σ v = wv Z.ν f (Z.Ψ σ v f T) := by
  classical
  obtain ⟨S, hS⟩ := hf.supp
  obtain ⟨B, hB, e⟩ := (hf.prof T).wv_sec hf.wt hS (coef σ v)
  rw [Ψ, e, avg_eq_sum_of T σ v (B.subtype (· ∈ H)) fun h hh =>
    mem_subtype.2 (by_contra fun hn => hh (wm_eq_zero hB hn))]
  rw [← sum_filter_of_ne (p := (· ∈ H)) fun g _ hg => by_contra fun hn => hg (by
    simp [coef_of_notMem σ v hn]), ← sum_subtype_eq_sum_filter]
  refine sum_congr rfl fun h _ => ?_
  rw [coef_coe, Complex.coe_smul]; rfl

theorem Tame.readout_le [H.FiniteIndex] (hf : Z.Tame f) {C M : ℝ} {A : Finset Γ} (hC : ∀ x, f x ≤ C) (hM : 0 < M) (hMf : ∫ x, f x ∂Z.ν ≤ M)
    (hA : ∀ x, f x ≠ 0 → ∑ a ∈ A, tr a Z.χ x = 1) (T : ℕ) :
    ‖avg (Z.mu f) T σ v‖ ^ 2 ≤ M * (C * (A.card * (Z.vol * Z.N H (Z.Ψ σ v f T)))) := by
  have hΨ := hf.isSec σ v T
  rw [hf.avg_eq]
  refine (nsq_wv_le' hf.wt hM hMf hΨ.bdd).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  have hC0 : 0 ≤ C := (hf.wt.nonneg Z.o).trans (hC _)
  have hw : ∀ a ∈ A, Wt Z.ν (tr a Z.χ) := fun a _ => Z.wt_tr Z.tame_χ.wt a
  refine (wm_le_wm hf.wt ((Wt.sum A hw).scale hC0) hΨ.bdd.nsq (fun _ => sq_nonneg _)
    fun x => ?_).trans ?_
  · by_cases hx : f x = 0
    · rw [hx]; exact mul_nonneg hC0 (sum_nonneg fun a _ => Z.χ_nonneg _)
    · rw [hA x hx, mul_one]; exact hC x
  rw [wm_scale, wm_sum A hw hΨ.bdd.nsq]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [N, J_eq, vol, mul_inv_cancel_left₀ Z.vol_pos.ne']
  exact le_csum (Z.leftInv_cell hΨ.invH) (fun g => wm_nonneg (Z.wt_tr Z.tame_χ.wt g)
    fun _ => sq_nonneg _) a

/-- **Lemma 13 for a continuous walk.** -/
theorem Minor.decay (m : Z.Minor) (hf : Z.Tame f) : Decay (Z.mu f) := by
  obtain ⟨P, hP0, hP⟩ := hf.per_le
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨A, hA⟩ := Z.exists_cover hf
  have hC0 : 0 ≤ C := (hf.wt.nonneg Z.o).trans (hC _)
  have hI0 : 0 ≤ ∫ x, f x ∂Z.ν := integral_nonneg hf.wt.nonneg
  have hV : 0 < Z.vol := Z.vol_pos
  set M := (∫ x, f x ∂Z.ν) + 1
  have hM : 0 < M := by positivity
  set a₀ := Z.vol⁻¹ * ((∫ x, f x ∂Z.ν) * P)
  set a₁ := M * (C * (A.card * Z.vol))
  have ha₀ : 0 ≤ a₀ := by positivity
  have ha₁ : 0 ≤ a₁ := by positivity
  refine decay_of_traj hf.isWeights m.gen m.K_pos.le (A := Real.sqrt (a₀ + a₁))
    (Real.sqrt_nonneg _) (fun T _ => hf.total_le hP T) fun H _ E _ _ _ σ v => ?_
  refine ⟨m.traj σ v hf, ?_, fun T => ?_⟩
  · change Real.sqrt (Z.N H (Z.Ψ σ v f 0)) ≤ _
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (add_nonneg ha₀ ha₁)]
    refine Real.sqrt_le_sqrt ((hf.N_zero_le σ v hP).trans ?_)
    calc _ = a₀ * ‖v‖ ^ 2 := by simp only [a₀]; ring
      _ ≤ _ := by gcongr; linarith
  · change _ ≤ _ * Real.sqrt (Z.N H (Z.Ψ σ v f T))
    have hN : 0 ≤ Z.N H (Z.Ψ σ v f T) := (m.traj σ v hf).N_nonneg T
    rw [← Real.sqrt_mul (add_nonneg ha₀ ha₁)]
    refine Real.le_sqrt_of_sq_le ((hf.readout_le σ v hC hM (by simp [M]) hA T).trans ?_)
    calc _ = a₁ * Z.N H (Z.Ψ σ v f T) := by simp only [a₁]; ring
      _ ≤ _ := by gcongr; linarith

end Space

end

end QuaternionKernel.Criterion
