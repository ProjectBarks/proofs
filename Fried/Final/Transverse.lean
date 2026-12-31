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

public import Fried.Invariance.Shear
public import Fried.StretchBound

/-! Two reductions of `StretchLeGrowth`: to one nonconstant function on the universal cover that
is `1`-Lipschitz for the transverse measure `|dx|` of the vertical foliation, or to one pair of
points whose flat distance grows like `lam ^ n` under a lift. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Final

open Set Filter Topology Fried.Invariance

noncomputable section

variable {S : Surface} {F : FlatStructure S}

lemma act_stretch_inv {l : ℝ} (hl : l ≠ 0) (p : Plane) :
    act (stretch l⁻¹) (act (stretch l) p) = p := by
  ext <;> simp [hl]

/-- The inverse of an affine automorphism with derivative `±diag(l, 1/l)`. -/
lemma isAffine_symm {f : S ≃ₜ S} {l : ℝ} (hl : l ≠ 0) (hf : F.IsAffine f (stretch l)) :
    F.IsAffine f.symm (stretch l⁻¹) := by
  intro y hy hx
  obtain ⟨c, hc, c', hc', h1, h2, h⟩ := hf (f.symm y) hx (by simpa using hy)
  rw [f.apply_symm_apply] at h2
  have ht : Tendsto (fun q => f.symm (c'.symm q)) (𝓝 (c' y)) (𝓝 (f.symm y)) :=
    (f.symm.continuous.tendsto y).comp (chart_tendsto_symm c' h2)
  have key : ∀ M N : Mat2, (∀ p, act N (act M p) = p) →
      AffineNear (fun p => c' (f (c.symm p))) M (c (f.symm y)) →
      AffineNear (fun p => c (f.symm (c'.symm p))) N (c' y) := by
    rintro M N hN ⟨d, hd⟩
    refine ⟨-act N d, ?_⟩
    filter_upwards [((c.continuousAt h1).tendsto.comp ht).eventually hd,
      ht.eventually (c.open_source.mem_nhds h1),
      c'.open_target.mem_nhds (c'.map_source h2)] with q e1 e2 e3
    dsimp only [Function.comp_apply] at e1
    rw [c.left_inv e2, f.apply_symm_apply, c'.right_inv e3] at e1
    conv_rhs => rw [e1]
    rw [act_add, add_neg_cancel_right, hN]
  refine ⟨c', hc', c, hc, h2, h1, h.imp (key _ _ (act_stretch_inv hl)) (key _ _ fun p => ?_)⟩
  ext <;> simp [hl]

/-- The inverse of a lift. -/
lemma exists_lifts_inv {f : S ≃ₜ S} {T : C(Cov S, Cov S)} (hT : Lifts T f) :
    ∃ U : C(Cov S, Cov S), Lifts U f.symm ∧ ∀ u, U (T u) = u := by
  let u : Cov S := above (base S)
  obtain ⟨U, hU0, hU⟩ := exists_lift ((Fried.toC f.symm).comp ⟨pr, continuous_pr⟩) (T u) u
    (by change pr u = f.symm (pr (T u)); rw [hT, f.symm_apply_apply])
  have hU' : Lifts U f.symm := hU
  exact ⟨U, hU', congrFun (lift_unique (g₁ := fun v => U (T v)) (g₂ := id)
    (U.continuous.comp T.continuous) continuous_id (fun v => by rw [hU', hT, f.symm_apply_apply]; rfl) u hU0)⟩

lemma flip_mono {φ : Cov S → ℝ} (h : FLip F 1 0 φ) : FLip F 1 1 φ :=
  ⟨h.1, fun c a b γ hs => (h.2 c a b γ hs).trans (by unfold l1; simp)⟩

variable (F) in
/-- Functions `1`-Lipschitz for `|dx|`. -/
def xadm : Adm (Cov S) :=
  ⟨FLip F 1 0, flip_const 0 zero_le_one le_rfl, fun _ => FLip.neg, fun x y =>
    (flip_bdd (F := F) one_pos one_pos x y).imp fun _ h φ hφ => h φ (flip_mono hφ)⟩

lemma xadm_smul_le (δ : Deck S) (x y : Cov S) :
    (xadm F).dist (δ • x) (δ • y) ≤ (xadm F).dist x y :=
  (xadm F).dist_le fun _ hφ => (xadm F).le_dist (FLip.smul hφ δ) x y

/-- A nonconstant function `1`-Lipschitz for `|dx|` gives an expanding gauge. -/
theorem expanding_of_flip {f : S ≃ₜ S} {lam : ℝ} (hl : 0 < lam)
    (hf : F.IsAffine f (stretch lam)) {φ : Cov S → ℝ} (hφ : FLip F 1 0 φ) {x y : Cov S}
    (hxy : φ x ≠ φ y) {T : C(Cov S, Cov S)} (hT : Lifts T f) :
    ∃ dx : Gauge (Cov S), GoodGauge dx ∧ (∀ x y, lam * dx x y ≤ dx (T x) (T y)) ∧
      ∃ x y, 0 < dx x y := by
  obtain ⟨U, hU, hUT⟩ := exists_lifts_inv hT
  refine ⟨(xadm F).gauge, ⟨fun δ a b => le_antisymm (xadm_smul_le δ a b) ?_, fun u => ⟨1, ?_⟩⟩,
    fun a b => ?_, x, y, (abs_pos.2 (sub_ne_zero.2 hxy.symm)).trans_le
      ((xadm F).abs_le_dist hφ x y)⟩
  · simpa using xadm_smul_le (F := F) δ⁻¹ (δ • a) (δ • b)
  · exact ((locCtl (F := F) one_pos one_pos u).small 1 one_pos).mono fun v hv =>
      (xadm F).dist_le fun ψ hψ => (le_abs_self _).trans (hv ψ (flip_mono hψ))
  · have := (xadm F).dist_map_le (xadm F) U (inv_pos.2 hl) (fun ψ hψ =>
      FLip.pull (isAffine_symm hl.ne' hf) hU (inv_pos.2 hl)
        (fun v => by rw [l1_stretch (inv_pos.2 hl)]; simp [l1]) hψ) (T a) (T b)
    rw [hUT, hUT, inv_mul_eq_div, le_div_iff₀' hl] at this
    exact this

/-- On every flat structure carrying a pseudo-Anosov map, the transverse measure of the
vertical foliation is nondegenerate on the universal cover. -/
def TransversePos : Prop :=
  ∀ (S : Surface) (F : FlatStructure S) (f : S ≃ₜ S) (lam : ℝ), 1 < lam →
    F.IsAffine f (stretch lam) → ∃ φ, FLip F 1 0 φ ∧ ∃ x y, φ x ≠ φ y

theorem stretchLeGrowth_of (h : TransversePos) : Contract.StretchLeGrowth := by
  rintro a b Q G S R t core w f lam ρ ht - hw ⟨hl, F, hf⟩ hfg hρ1 hρ - -
  obtain ⟨φ, hφ, x, y, hxy⟩ := h S F f lam hl hf
  exact le_of_expanding ht hw hfg (by linarith) hρ1 hρ fun T hT =>
    expanding_of_flip (by linarith) hf hφ hxy hT

/-! ### The coarse reduction -/

/-- The infimum of a sequence of gauges decreasing pointwise. -/
def infGauge {X : Type} (G : ℕ → Gauge X) (hG : ∀ x y, Antitone fun n => G n x y) : Gauge X where
  d x y := ⨅ n, G n x y
  self x := by simp only [Gauge.self, ciInf_const]
  comm x y := by simp only [Gauge.comm _ x y]
  tri x y z := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨m, hm⟩ := exists_lt_of_ciInf_lt (f := fun n => G n x y) (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨n, hn⟩ := exists_lt_of_ciInf_lt (f := fun n => G n y z) (lt_add_of_pos_right _ (half_pos hε))
    have h1 : (⨅ n, G n x z) ≤ G (max m n) x z :=
      ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (G k).nonneg _ _⟩ _
    have h2 : G (max m n) x y ≤ G m x y := hG x y (le_max_left _ _)
    have h3 : G (max m n) y z ≤ G n y z := hG y z (le_max_right _ _)
    linarith [(G (max m n)).tri x y z]

/-- The flat metric with unit weights. -/
abbrev fd1 (F : FlatStructure S) : Gauge (Cov S) := fd F one_pos one_pos

/-- If one pair of points of the cover separates like `lam ^ n` under the lift `T`, then the
limit of `lam ^ (-n) fd (T^n x) (T^n y)` is an expanding gauge. -/
theorem expanding_of_growth {f : S ≃ₜ S} {lam : ℝ} (hl : 1 < lam)
    (hf : F.IsAffine f (stretch lam)) {T : C(Cov S, Cov S)} (hT : Lifts T f) {x y : Cov S}
    {c C : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, c * lam ^ n - C ≤ fd1 F ((T : Cov S → Cov S)^[n] x) ((T : Cov S → Cov S)^[n] y)) :
    ∃ dx : Gauge (Cov S), GoodGauge dx ∧ (∀ x y, lam * dx x y ≤ dx (T x) (T y)) ∧
      ∃ x y, 0 < dx x y := by
  have hl0 : 0 < lam := by linarith
  let I : ℕ → Cov S → Cov S := fun n => (T : Cov S → Cov S)^[n]
  let G : ℕ → Gauge (Cov S) := fun n =>
    ⟨fun a b => fd1 F (I n a) (I n b) / lam ^ n, fun a => by simp [Gauge.self],
      fun a b => by rw [Gauge.comm], fun a b c => by
        rw [← add_div]; exact div_le_div_of_nonneg_right ((fd1 F).tri _ _ _) (by positivity)⟩
  have hGa : ∀ n a b, G n a b = fd1 F (I n a) (I n b) / lam ^ n := fun _ _ _ => rfl
  have hanti : ∀ a b, Antitone fun n => G n a b := fun a b => antitone_nat_of_succ_le fun n => by
    simp only [hGa, I, Function.iterate_succ_apply']
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have := mul_le_mul_of_nonneg_right (fd_map_le one_pos one_pos hl.le hf hT
      ((T : Cov S → Cov S)^[n] a) ((T : Cov S → Cov S)^[n] b)) (by positivity : 0 ≤ lam ^ n)
    linarith
  have hbdd : ∀ a b, BddBelow (range fun n => G n a b) := fun a b =>
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (G k).nonneg _ _⟩
  have hinv : ∀ n (δ : Deck S) a b, fd1 F (I n (δ • a)) (I n (δ • b)) = fd1 F (I n a) (I n b) := by
    intro n δ a b
    have : ∀ n, ∃ γ : Deck S, I n (δ • a) = γ • I n a ∧ I n (δ • b) = γ • I n b := by
      intro n
      induction n with
      | zero => exact ⟨δ, rfl, rfl⟩
      | succ n ih =>
        obtain ⟨γ, h1, h2⟩ := ih
        exact ⟨push T γ, by simp only [I] at *; rw [Function.iterate_succ_apply',
          Function.iterate_succ_apply', h1, push_spec hT], by simp only [I] at *; rw [
          Function.iterate_succ_apply', Function.iterate_succ_apply', h2, push_spec hT]⟩
    obtain ⟨γ, h1, h2⟩ := this n
    rw [h1, h2, fd_smul]
  refine ⟨infGauge G hanti, ⟨fun δ a b => ?_, fun u => ⟨1, ?_⟩⟩, fun a b => ?_, x, y, ?_⟩
  · change (⨅ n, G n _ _) = ⨅ n, G n _ _
    simp only [hGa, hinv]
  · refine (fd_small (F := F) one_pos one_pos u one_pos).mono fun v hv => ?_
    refine (ciInf_le (hbdd u v) 0).trans ?_
    simpa [hGa, I] using hv.le
  · change lam * (⨅ n, G n a b) ≤ ⨅ n, G n (T a) (T b)
    refine le_ciInf fun n => ?_
    have e : G n (T a) (T b) = lam * G (n + 1) a b := by
      simp only [hGa, I, Function.iterate_succ_apply, pow_succ]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (ciInf_le (hbdd a b) _) hl0.le
  · change 0 < ⨅ n, G n x y
    refine lt_of_lt_of_le (half_pos hc) (le_ciInf fun n => ?_)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * C / c) hl
    refine le_trans ?_ (hanti x y (le_max_left n m))
    have hm' : 2 * C / c < lam ^ max n m := hm.trans_le (pow_le_pow_right₀ hl.le (le_max_right _ _))
    rw [div_lt_iff₀ hc] at hm'
    change _ ≤ G (max n m) x y
    rw [hGa, le_div_iff₀ (by positivity)]
    have := h (max n m)
    simp only [I]
    linarith

/-- Under every lift of a pseudo-Anosov map, some pair of points of the universal cover
separates in the flat metric like `lam ^ n`, up to an additive constant. -/
def FlatGrowth : Prop :=
  ∀ (S : Surface) (F : FlatStructure S) (f : S ≃ₜ S) (lam : ℝ), 1 < lam →
    F.IsAffine f (stretch lam) → ∀ T : C(Cov S, Cov S), Lifts T f →
      ∃ (x y : Cov S) (c C : ℝ), 0 < c ∧ ∀ n : ℕ,
        c * lam ^ n - C ≤ fd1 F ((T : Cov S → Cov S)^[n] x) ((T : Cov S → Cov S)^[n] y)

theorem stretchLeGrowth_of_growth (h : FlatGrowth) : Contract.StretchLeGrowth := by
  rintro a b Q G S R t core w f lam ρ ht - hw ⟨hl, F, hf⟩ hfg hρ1 hρ - -
  exact le_of_expanding ht hw hfg (by linarith) hρ1 hρ fun T hT =>
    let ⟨_, _, _, _, hc, hg⟩ := h S F f lam hl hf T hT
    expanding_of_growth hl hf hT hc hg

end
end Fried.Final
