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

public import ThinPart.OrbitGeom.InvForm

@[expose] public section

set_option linter.all false

/-!
# The Riemannian distance controls operator norms

Let `M` be an inner product on `𝔤` invariant under the maximal compact subgroup `K` and `Q` an
invariant metric. There is `C` such that `M((g⁻¹ h) u, (g⁻¹ h) u) ≤ exp (C r) M(u, u)` whenever
`dist g h ≤ r`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace OrbitGeom

open Matrix Finset ThinPart MeasureTheory Filter Topology Set
open scoped ENNReal

variable {n : ℕ} {c : Bracket n ℝ} {K : Subgroup (AdjointGroup c)} {M Q : Mat n ℝ}

/-! ### The inverse through the Killing form -/

/-- The adjoint for the Killing form, inverse to `g` on automorphisms. -/
noncomputable def kinv (c : Bracket n ℝ) (g : Mat n ℝ) : Mat n ℝ :=
  (killingMat c)⁻¹ * gᵀ * killingMat c

theorem form_killingMat (x y : Vec n ℝ) : form (killingMat c) x y = killing c x y :=
  (killing_eq_dot c x y).symm

theorem kinv_mat (hc : IsSemisimple c) (g : AdjointGroup c) : kinv c (mat g) = mat g⁻¹ := by
  have h : (mat g)ᵀ * killingMat c * mat g = killingMat c := by
    refine Matrix.ext fun i j => ?_
    have := killing_mat g (Pi.single i 1) (Pi.single j 1)
    rwa [← form_killingMat, ← form_killingMat, ← form_transpose_mul, ← form_mul, form_single,
      form_single] at this
  have h2 : kinv c (mat g) * mat g = 1 := by
    rw [kinv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (mat g)ᵀ, h,
      nonsing_inv_mul _ hc.nondeg]
  calc kinv c (mat g) = kinv c (mat g) * (mat g * mat g⁻¹) := by rw [mat_mul_inv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- `g ↦ kinv c g u` as a linear map. -/
noncomputable def kinvL (c : Bracket n ℝ) (u : Vec n ℝ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] Vec n ℝ where
  toFun g := kinv c (Matrix.of g) *ᵥ u
  map_add' g h := by
    change kinv c (Matrix.of g + Matrix.of h) *ᵥ u = _
    simp only [kinv, transpose_add, Matrix.mul_add, Matrix.add_mul, add_mulVec]
  map_smul' r g := by
    change kinv c (r • Matrix.of g) *ᵥ u = _
    simp only [kinv, transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec,
      RingHom.id_apply]

/-! ### Grönwall's inequality -/

/-- If `f' ≤ C ℓ f` on `[0, 1]` with `ℓ` continuous, then `f 1 ≤ exp (C ∫ ℓ) f 0`. -/
theorem le_exp_integral {f f' ℓ : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hℓ : ContinuousOn ℓ (Icc 0 1)) (hle : ∀ t ∈ Icc (0 : ℝ) 1, f' t ≤ C * ℓ t * f t) :
    f 1 ≤ Real.exp (C * ∫ t in (0 : ℝ)..1, ℓ t) * f 0 := by
  let l : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict ℓ)
  have hl : Continuous l := hℓ.domRestrict.Icc_extend'
  have hleq : ∀ t ∈ Icc (0 : ℝ) 1, l t = ℓ t := fun t ht => IccExtend_of_mem _ _ ht
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, l s
  have hF : ∀ t, HasDerivAt F (l t) t := fun t =>
    (hl.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = ∫ t in (0 : ℝ)..1, ℓ t :=
    intervalIntegral.integral_congr fun t ht => hleq t (by rwa [Set.uIcc_of_le zero_le_one] at ht)
  let g : ℝ → ℝ := fun t => f t * Real.exp (-C * F t)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (f' t * Real.exp (-C * F t) + f t * (Real.exp (-C * F t) * (-C * l t))) (Icc 0 1) t :=
    fun t ht => (hf t ht).mul ((hF t).const_mul (-C)).exp.hasDerivWithinAt
  have hanti : AntitoneOn g (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).mono interior_subset) fun t ht => by
        have ht' := interior_subset ht
        rw [hleq t ht']
        have := mul_le_mul_of_nonneg_right (hle t ht') (Real.exp_pos (-C * F t)).le
        linarith
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [g, hF0, mul_zero, Real.exp_zero, mul_one, hF1] at this
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)] at this
  exact this

/-! ### Along a path -/

theorem pathLength_nonneg (Q : Mat n ℝ) (v : ℝ → Vec n ℝ) : 0 ≤ pathLength Q v :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _

/-- Along a path, the inner product of `γ(t)⁻¹ u` grows at most exponentially in the length. -/
theorem path_bound (hc : IsSemisimple c) (hM : IsInvInner K M) {C : ℝ}
    (hC : ∀ x u, |form M (ad c x *ᵥ u) u + form M u (ad c x *ᵥ u)| ≤
      C * Real.sqrt (form Q x x) * form M u u)
    {g h : AdjointGroup c} {γ : ℝ → Fin n → Fin n → ℝ} {v : ℝ → Vec n ℝ}
    (hp : IsPath c K g h γ v) (u : Vec n ℝ) :
    form M (mat h⁻¹ *ᵥ u) (mat h⁻¹ *ᵥ u) ≤
        Real.exp (C * pathLength Q v) * form M (mat g⁻¹ *ᵥ u) (mat g⁻¹ *ᵥ u) ∧
      form M (mat g⁻¹ *ᵥ u) (mat g⁻¹ *ᵥ u) ≤
        Real.exp (C * pathLength Q v) * form M (mat h⁻¹ *ᵥ u) (mat h⁻¹ *ᵥ u) := by
  obtain ⟨h0, ⟨k, hk, h1⟩, hin, hv, hd⟩ := hp
  let w : ℝ → Vec n ℝ := fun t => kinvL c u (γ t)
  have hw : ∀ t (x : AdjointGroup c), γ t = mat x → w t = mat x⁻¹ *ᵥ u := fun t x hx => by
    change kinv c (Matrix.of (γ t)) *ᵥ u = _
    rw [hx]; exact congrArg (· *ᵥ u) (kinv_mat hc x)
  let f : ℝ → ℝ := fun t => form M (w t) (w t)
  let f' : ℝ → ℝ := fun t =>
    -(form M (ad c (v t) *ᵥ w t) (w t) + form M (w t) (ad c (v t) *ᵥ w t))
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t := fun t ht => by
    obtain ⟨x, hx⟩ := hin t ht
    have hdw : HasDerivWithinAt w (-(ad c (v t) *ᵥ w t)) (Icc 0 1) t := by
      let A : Mat n ℝ := Matrix.of (γ t) * ad c (v t)
      have hdA : HasDerivWithinAt γ (A : Fin n → Fin n → ℝ) (Icc 0 1) t := hd t ht
      have hdw0 : HasDerivWithinAt w (kinvL c u A) (Icc 0 1) t :=
        (kinvL c u).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hdA
      refine hdw0.congr_deriv (eq_neg_of_add_eq_zero_right ?_)
      have hconst : HasDerivWithinAt (fun s => Matrix.of (γ s) *ᵥ w s)
          (A *ᵥ w t + Matrix.of (γ t) *ᵥ kinvL c u A) (Icc 0 1) t :=
        hasDerivWithinAt_pi.2 fun i =>
          hasDerivWithinAt_dot (u := fun s => γ s i) (hasDerivWithinAt_pi.1 hdA i) hdw0
      have hu : ∀ s ∈ Icc (0 : ℝ) 1, Matrix.of (γ s) *ᵥ w s = u := fun s hs => by
        obtain ⟨y, hy⟩ := hin s hs
        have : Matrix.of (γ s) = mat y := hy
        rw [this, hw s y hy, mulVec_mulVec, mat_mul_inv, one_mulVec]
      have hz : HasDerivWithinAt (fun s => Matrix.of (γ s) *ᵥ w s) 0 (Icc 0 1) t :=
        (hasDerivWithinAt_const t _ u).congr hu (hu t ht)
      have h3 := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hconst hz
      have e : Matrix.of (γ t) = mat x := hx
      simp only [A, e] at h3 ⊢
      have h4 := congrArg (mat x⁻¹ *ᵥ ·) h3
      simpa only [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mat_inv_mul, Matrix.one_mul,
        one_mulVec, mulVec_zero] using h4
    have := hasDerivWithinAt_form M hdw hdw
    rwa [form_neg_left, form_neg_right, ← neg_add] at this
  let ℓ : ℝ → ℝ := fun t => Real.sqrt (form Q (v t) (v t))
  have hℓ : ContinuousOn ℓ (Icc 0 1) := ((continuous_form_self Q).comp_continuousOn hv).sqrt
  have hf0 : f 0 = form M (mat g⁻¹ *ᵥ u) (mat g⁻¹ *ᵥ u) := by simp only [f, hw 0 g h0]
  have hf1 : f 1 = form M (mat h⁻¹ *ᵥ u) (mat h⁻¹ *ᵥ u) := by
    simp only [f, hw 1 _ h1, _root_.mul_inv_rev, mat_mul, ← mulVec_mulVec,
      hM.inv _ (K.inv_mem hk)]
  rw [← hf0, ← hf1]
  refine ⟨le_exp_integral hf hℓ fun t _ => (neg_le_abs _).trans (hC _ _), ?_⟩
  have := le_exp_integral (f := fun t => -f t) (C := -C) (fun t ht => (hf t ht).neg) hℓ
    fun t _ => by
      simp only [f', neg_neg]
      have := (le_abs_self _).trans (hC (v t) (w t))
      simp only [f]; linarith
  rw [neg_mul, Real.exp_neg, mul_neg, neg_le_neg_iff, inv_mul_le_iff₀
    (Real.exp_pos _)] at this
  exact this

/-! ### Consequences for the distance -/

/-- A closed condition on the lengths of all paths passes to the distance. -/
theorem le_of_dist_le {g h : AdjointGroup c} {a b C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hb : 0 ≤ b)
    (H : ∀ γ v, IsPath c K g h γ v → a ≤ Real.exp (C * pathLength Q v) * b)
    (hd : ThinPart.dist c K Q g h ≤ ENNReal.ofReal r) : a ≤ Real.exp (C * r) * b := by
  have key : ∀ s, r < s → a ≤ Real.exp (C * s) * b := fun s hs => by
    have hlt : ThinPart.dist c K Q g h < ENNReal.ofReal s :=
      hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs)).2 hs)
    simp only [ThinPart.dist, iInf_lt_iff] at hlt
    obtain ⟨γ, v, hp, hl⟩ := hlt
    rw [ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hs)] at hl
    exact (H γ v hp).trans (by gcongr)
  have ht : Tendsto (fun s => Real.exp (C * s) * b) (𝓝[>] r) (𝓝 (Real.exp (C * r) * b)) :=
    ((by fun_prop : Continuous fun s => Real.exp (C * s) * b).tendsto r).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

/-- The distance controls the distortion of an invariant inner product. -/
theorem IsInvInner.exists_form_le (hc : IsSemisimple c) (hM : IsInvInner K M)
    (hQ : IsInvMetric c K Q) : ∃ C : ℝ, 0 < C ∧ ∀ (g h : AdjointGroup c) (r : ℝ), 0 ≤ r →
      ThinPart.dist c K Q g h ≤ ENNReal.ofReal r → ∀ u,
        form M (mat (g⁻¹ * h) *ᵥ u) (mat (g⁻¹ * h) *ᵥ u) ≤ Real.exp (C * r) * form M u u ∧
        form M (mat (h⁻¹ * g) *ᵥ u) (mat (h⁻¹ * g) *ᵥ u) ≤ Real.exp (C * r) * form M u u := by
  obtain ⟨C, hC, hrate⟩ := hM.exists_rate_le hQ
  refine ⟨C, hC, fun g h r hr hd u => ⟨?_, ?_⟩⟩
  · refine le_of_dist_le hC.le hr (hM.nonneg u) (fun γ v hp => ?_) hd
    have := (path_bound hc hM hrate hp (mat h *ᵥ u)).2
    simpa only [mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one, one_mulVec] using this
  · refine le_of_dist_le hC.le hr (hM.nonneg u) (fun γ v hp => ?_) hd
    have := (path_bound hc hM hrate hp (mat g *ᵥ u)).1
    simpa only [mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one, one_mulVec] using this

/-- **The Riemannian distance controls operator norms.** There is `C` such that
`‖(g⁻¹ h) u‖ ≤ exp (C (r + 1)) ‖u‖` and `‖(h⁻¹ g) u‖ ≤ exp (C (r + 1)) ‖u‖` whenever
`dist g h ≤ r`. -/
theorem exists_norm_le_of_dist_le (hc : IsSemisimple c) (hK : IsMaxCompact K)
    (hQ : IsInvMetric c K Q) : ∃ C : ℝ, 0 < C ∧ ∀ (g h : AdjointGroup c) (r : ℝ), 0 ≤ r →
      ThinPart.dist c K Q g h ≤ ENNReal.ofReal r → ∀ u,
        ‖mat (g⁻¹ * h) *ᵥ u‖ ≤ Real.exp (C * (r + 1)) * ‖u‖ ∧
        ‖mat (h⁻¹ * g) *ᵥ u‖ ≤ Real.exp (C * (r + 1)) * ‖u‖ := by
  obtain ⟨M, hM⟩ := exists_isInvInner hK.prop
  obtain ⟨C, hC, hle⟩ := hM.exists_form_le hc hQ
  obtain ⟨D, hD, hDle⟩ := hM.exists_le
  set S := ∑ i, ∑ j, |M i j| with hS
  have hS0 : 0 ≤ S := by positivity
  have key : ∀ (x u : Vec n ℝ) (r : ℝ), 0 ≤ r → form M x x ≤ Real.exp (C * r) * form M u u →
      ‖x‖ ≤ Real.exp ((C + D * S) * (r + 1)) * ‖u‖ := fun x u r hr hx => by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h1 : form M u u ≤ S * ‖u‖ ^ 2 := by
      have := (le_abs_self _).trans (abs_form_le M u u); rw [← hS] at this; linarith
    have h2 : D * S * Real.exp (C * r) ≤ Real.exp ((C + D * S) * (r + 1)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      calc D * S * Real.exp (C * r) ≤ Real.exp (D * S) * Real.exp (C * r) := by
            gcongr; linarith [Real.add_one_le_exp (D * S)]
        _ ≤ _ := by
            rw [← Real.exp_add, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg (mul_nonneg hD.le hS0) hr, mul_nonneg hC.le hr,
              mul_nonneg hD.le hS0]
    calc ‖x‖ ^ 2 ≤ D * form M x x := hDle x
      _ ≤ D * (Real.exp (C * r) * (S * ‖u‖ ^ 2)) := by
          gcongr; exact hx.trans (by gcongr)
      _ = D * S * Real.exp (C * r) * ‖u‖ ^ 2 := by ring
      _ ≤ _ := by rw [mul_pow]; gcongr
  exact ⟨C + D * S, by positivity, fun g h r hr hd u =>
    ⟨key _ _ r hr (hle g h r hr hd u).1, key _ _ r hr (hle g h r hr hd u).2⟩⟩

end OrbitGeom
