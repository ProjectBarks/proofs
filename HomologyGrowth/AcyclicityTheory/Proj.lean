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

public import HomologyGrowth.AcyclicityTheory.Mean

@[expose] public section

/-!
# Orthogonal projections relative to a frame
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory

noncomputable section

variable {n : ℕ}

abbrev Sb (n : ℕ) := Submodule ℝ (VR n)

/-- `P` is the projection onto `W` orthogonal for the form `G`. -/
structure IsPr (G : MR n) (W : Sb n) (P : MR n) : Prop where
  mem : ∀ v, P *ᵥ v ∈ W
  orth : ∀ v, ∀ w ∈ W, bil G w (v - P *ᵥ v) = 0

theorem exists_isPr1 (W : Sb n) : ∃ P, IsPr 1 W P := by
  let e := (WithLp.linearEquiv 2 ℝ (VR n)).symm
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.comap e.symm.toLinearMap
  let P : MR n := toEuclideanLin.symm U.starProjection.toLinearMap
  have hP : ∀ v, e (P *ᵥ v) = U.starProjection (e v) := fun v => by
    have := LinearEquiv.apply_symm_apply toEuclideanLin U.starProjection.toLinearMap
    exact congrArg (fun f => f (e v)) this
  refine ⟨P, fun v => ?_, fun v w hw => ?_⟩
  · have : e (P *ᵥ v) ∈ U := by rw [hP]; exact U.starProjection_apply_mem _
    exact this
  · have := U.starProjection_inner_eq_zero (e v) (e w) hw
    rw [← hP, ← map_sub] at this
    rw [bil_one]
    exact this

theorem exists_isPr (F : Fr n) (W : Sb n) : ∃ P, IsPr (gr F) W P := by
  obtain ⟨P, hP⟩ := exists_isPr1 (W.map (toLin' F.A))
  have e : ∀ v, F.A *ᵥ cj F.inv P *ᵥ v = P *ᵥ F.A *ᵥ v := fun v => by
    change F.A *ᵥ (F.B * P * F.A) *ᵥ v = _
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, F.AB, one_mul, mulVec_mulVec]
  refine ⟨cj F.inv P, fun v => ?_, fun v w hw => ?_⟩
  · obtain ⟨w, hw, h⟩ := hP.mem (F.A *ᵥ v)
    rw [toLin'_apply, ← e] at h
    have := congrArg (F.B *ᵥ ·) h
    simp only [F.B_A] at this
    rwa [← this]
  · have := hP.orth (F.A *ᵥ v) _ ⟨w, hw, rfl⟩
    rwa [← e, ← mulVec_sub, toLin'_apply, ← bil_mul, mul_one] at this

/-- The orthogonal projection. -/
def op (F : Fr n) (W : Sb n) : MR n := (exists_isPr F W).choose

theorem isPr (F : Fr n) (W : Sb n) : IsPr (gr F) W (op F W) := (exists_isPr F W).choose_spec

theorem bil_gr (F : Fr n) (x y : VR n) : bil (gr F) x y = (F.A *ᵥ x) ⬝ᵥ (F.A *ᵥ y) := by
  rw [← bil_one, ← bil_mul, mul_one]; rfl

theorem gr_sep (F : Fr n) {x : VR n} (h : bil (gr F) x x = 0) : x = 0 := by
  by_contra hx
  have := q_pos F hx
  rw [← qf_gr, qf, h] at this; exact lt_irrefl _ this

namespace IsPr
variable {F : Fr n} {W W' : Sb n} {P P' : MR n} (h : IsPr (gr F) W P)
include h

theorem eq_of {v u : VR n} (hu : u ∈ W) (ho : ∀ w ∈ W, bil (gr F) w (v - u) = 0) :
    P *ᵥ v = u := by
  rw [← sub_eq_zero]
  apply gr_sep F
  have hm := W.sub_mem (h.mem v) hu
  have e : P *ᵥ v - u = (v - u) - (v - P *ᵥ v) := by abel
  nth_rewrite 2 [e]
  rw [bil, mulVec_sub, dotProduct_sub, ← bil, ← bil, ho _ hm, h.orth _ _ hm, sub_zero]

theorem fix {w : VR n} (hw : w ∈ W) : P *ᵥ w = w :=
  h.eq_of hw fun _ _ => by simp [bil]

theorem uniq (h' : IsPr (gr F) W P') : P = P' := ext_mv fun v => h.eq_of (h'.mem v) (h'.orth v)

theorem idem : P * P = P := ext_mv fun v => by rw [← mulVec_mulVec, h.fix (h.mem v)]

theorem bil_l' (x y : VR n) : bil (gr F) (P *ᵥ x) y = bil (gr F) (P *ᵥ x) (P *ᵥ y) := by
  have := h.orth y _ (h.mem x)
  rw [bil, mulVec_sub, dotProduct_sub, ← bil, ← bil] at this; linarith

theorem adj : Adj (gr F) P P := adj_of_bil fun x y => by
  have := h.bil_l' y x
  rw [symm_bil (gr_t F) _ x, symm_bil (gr_t F) _ (P *ᵥ x)] at this
  rw [h.bil_l', this]

theorem pyth (v : VR n) {w : VR n} (hw : w ∈ W) :
    F.q (v - w) = F.q (P *ᵥ v - w) + (F.q v - F.q (P *ᵥ v)) := by
  have key : ∀ u ∈ W, F.q (u + (v - P *ᵥ v)) = F.q u + F.q (v - P *ᵥ v) := fun u hu => by
    rw [← qf_gr, ← qf_gr, ← qf_gr, qf_addv (gr_t F), h.orth v u hu]; ring
  have h1 := key _ (h.mem v)
  have h2 := key _ (W.sub_mem (h.mem v) hw)
  rw [add_sub_cancel] at h1
  rw [show P *ᵥ v - w + (v - P *ᵥ v) = v - w by abel] at h2
  linarith

theorem absorb (h' : IsPr (gr F) W' P') (hle : W' ≤ W) : P * P' = P' :=
  ext_mv fun v => by rw [← mulVec_mulVec, h.fix (hle (h'.mem v))]

theorem absorb' (h' : IsPr (gr F) W' P') (hle : W' ≤ W) : P' * P = P' := by
  have e : (P * P')ᵀ * gr F = gr F * (P' * P) := by
    rw [transpose_mul, mul_assoc, h.adj, ← mul_assoc, h'.adj, mul_assoc]
  rw [h.absorb h' hle, h'.adj] at e
  have := congrArg (gri F * ·) e
  simpa only [← mul_assoc, gri_gr, one_mul] using this.symm

/-- Operators preserving `W` together with their adjoint preserve the projection. -/
theorem comm {a b : MR n} (hab : Adj (gr F) b a) (ha : ∀ w ∈ W, a *ᵥ w ∈ W)
    (hb : ∀ w ∈ W, b *ᵥ w ∈ W) : P * a = a * P := ext_mv fun v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.eq_of (ha _ (h.mem v)) fun w hw => ?_
  rw [← mulVec_sub, ← hab.bil]; exact h.orth v _ (hb w hw)

end IsPr

/-! ### Scalar quantities -/

/-- Squared length of the projection of `v` to `W`. -/
def pr (F : Fr n) (W : Sb n) (v : VR n) : ℝ := F.q (op F W *ᵥ v)

theorem pr_nonneg (F : Fr n) (W : Sb n) (v : VR n) : 0 ≤ pr F W v := F.q_nonneg _

theorem q_zero (F : Fr n) : F.q 0 = 0 := by simp [Fr.q, nsq]

theorem pr_le_q (F : Fr n) (W : Sb n) (v : VR n) : pr F W v ≤ F.q v := by
  have := (isPr F W).pyth v W.zero_mem
  rw [sub_zero, sub_zero] at this
  have := F.q_nonneg (v - op F W *ᵥ v)
  have h2 := (isPr F W).pyth v ((isPr F W).mem v)
  rw [sub_self, q_zero] at h2
  unfold pr; linarith

theorem le_q_sub (F : Fr n) {W : Sb n} (v : VR n) {w : VR n} (hw : w ∈ W) :
    F.q v - pr F W v ≤ F.q (v - w) := by
  rw [(isPr F W).pyth v hw]; unfold pr; linarith [F.q_nonneg (op F W *ᵥ v - w)]

theorem q_sub_op (F : Fr n) (W : Sb n) (v : VR n) :
    F.q (v - op F W *ᵥ v) = F.q v - pr F W v := by
  rw [(isPr F W).pyth v ((isPr F W).mem v), sub_self, q_zero, zero_add]; rfl

theorem pr_of_mem (F : Fr n) {W : Sb n} {v : VR n} (hv : v ∈ W) : pr F W v = F.q v := by
  rw [pr, (isPr F W).fix hv]

/-- Stability of `pr`. -/
theorem pr_cmp {F G : Fr n} {W W' : Sb n} (hle : W ≤ W') {e : ℝ} (he : 0 ≤ e)
    (h1 : ∀ x, F.q x ≤ (1 + e) * G.q x) (h2 : ∀ x, G.q x ≤ (1 + e) * F.q x) (v : VR n) :
    pr G W v ≤ pr F W' v + e * (G.q v + F.q v) := by
  have a1 := le_q_sub F v (hle ((isPr G W).mem v))
  have a2 := h1 (v - op G W *ᵥ v)
  rw [q_sub_op] at a2
  have a3 := h2 v
  have a4 := mul_nonneg he (pr_nonneg G W v)
  nlinarith

theorem pr_mono (F : Fr n) {W W' : Sb n} (hle : W ≤ W') (v : VR n) : pr F W v ≤ pr F W' v := by
  have := le_q_sub F v (hle ((isPr F W).mem v)); rw [q_sub_op] at this; linarith

theorem pr_congr {F G : Fr n} (e : ∀ x, F.q x = G.q x) (W : Sb n) (v : VR n) :
    pr F W v = pr G W v := by
  have : IsPr (gr G) W (op F W) := gr_eq e ▸ isPr F W
  rw [pr, pr, this.uniq (isPr G W), e]

/-! ### The dual quantity -/

/-- The Cartan involution of `F`. -/
def sw (J : MR n) (F : Fr n) : MR n := gri F * J

theorem bil_sw (J : MR n) (F : Fr n) (x y : VR n) : bil (gr F) x (sw J F *ᵥ y) = bil J x y := by
  rw [← bil_r, sw, ← mul_assoc, gr_gri, one_mul]

theorem sw_sw {J : MR n} {F : Fr n} (h : SD J F) (x : VR n) : sw J F *ᵥ sw J F *ᵥ x = x := by
  rw [mulVec_mulVec, show sw J F * sw J F = 1 by
    rw [sw, mul_assoc, ← mul_assoc J, (sd_iff _ _).1 h, gri_gr], one_mulVec]

theorem q_sw {J : MR n} {F : Fr n} (hJ : Jᵀ = J) (h : SD J F) (x : VR n) :
    F.q (sw J F *ᵥ x) = F.q x := by
  rw [← qf_gr, ← qf_gr, ← qf_congr, sw, transpose_mul, hJ, gri_t]
  congr 1
  calc _ = J * gri F * (gr F * gri F) * J := by simp only [mul_assoc]
    _ = _ := by rw [gr_gri, mul_one, (sd_iff _ _).1 h]

/-- Squared dual length. -/
def du (J : MR n) (F : Fr n) (W : Sb n) (v : VR n) : ℝ := pr F W (sw J F *ᵥ v)

theorem bil_du (J : MR n) (F : Fr n) {W : Sb n} (v : VR n) {w : VR n} (hw : w ∈ W) :
    bil J w v = bil (gr F) w (op F W *ᵥ sw J F *ᵥ v) := by
  rw [← bil_sw J F]
  conv_lhs => rw [← (isPr F W).fix hw, (isPr F W).bil_l', (isPr F W).fix hw]

theorem bil_sq_le (F : Fr n) (x y : VR n) : bil (gr F) x y ^ 2 ≤ F.q x * F.q y := by
  rw [bil_gr]; exact dot_sq_le _ _

theorem le_du (J : MR n) (F : Fr n) {W : Sb n} (v : VR n) {w : VR n} (hw : w ∈ W) :
    bil J w v ^ 2 ≤ F.q w * du J F W v := by
  rw [bil_du J F v hw]; exact bil_sq_le _ _ _

theorem bil_du_self (J : MR n) (F : Fr n) (W : Sb n) (v : VR n) :
    bil J (op F W *ᵥ sw J F *ᵥ v) v = du J F W v := by
  rw [bil_du J F v ((isPr F W).mem _), du, pr, ← qf_gr]; rfl

/-- `du` is bounded through its characterization. -/
theorem du_le {J : MR n} {F : Fr n} {W : Sb n} {v : VR n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w ∈ W, bil J w v ^ 2 ≤ F.q w * c) : du J F W v ≤ c := by
  have := h _ ((isPr F W).mem (sw J F *ᵥ v))
  rw [bil_du_self] at this
  change _ ≤ du J F W v * c at this
  have h0 : 0 ≤ du J F W v := pr_nonneg _ _ _
  nlinarith

theorem du_cmp (J : MR n) {F G : Fr n} {W W' : Sb n} (hle : W ≤ W') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, F.q x ≤ c * G.q x) (v : VR n) : du J G W v ≤ c * du J F W' v :=
  du_le (mul_nonneg hc (pr_nonneg _ _ _)) fun w hw => by
    refine (le_du J F v (hle hw)).trans ?_
    rw [mul_left_comm, ← mul_assoc c]
    exact mul_le_mul_of_nonneg_right (h w) (pr_nonneg _ _ _)

/-- Isotropy. -/
def Isot (J : MR n) (W : Sb n) : Prop := ∀ x ∈ W, ∀ y ∈ W, bil J x y = 0

theorem du_of_isot {J : MR n} (F : Fr n) {W W' : Sb n} (h : Isot J W') (hle : W ≤ W')
    {v : VR n} (hv : v ∈ W') : du J F W v = 0 :=
  le_antisymm (du_le le_rfl fun w hw => by simp [h w (hle hw) v hv]) (pr_nonneg _ _ _)

theorem op_du_zero {J : MR n} {F : Fr n} {W : Sb n} {v : VR n} (h : du J F W v = 0) :
    op F W *ᵥ sw J F *ᵥ v = 0 := gr_sep F (by rw [← qf, qf_gr]; exact h)

end

end AcyclicityTheory.Iso
