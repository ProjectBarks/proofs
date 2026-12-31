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

public import Fried.Geometry

/-! Affine maps of positive determinant preserve orientation. -/

@[expose] public section


namespace Fried

open Set Filter Topology Real

theorem det_mat2 (M : Mat2) : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M

@[simp] theorem act_one (p : Plane) : act 1 p = p := by simp [act]

@[simp] theorem act_neg (M : Mat2) (p : Plane) : act (-M) p = -act M p := by
  ext <;> simp [act] <;> ring

theorem act_mul (M N : Mat2) (p : Plane) : act (M * N) p = act M (act N p) := by
  ext <;> simp [act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem act_add (M : Mat2) (p q : Plane) : act M (p + q) = act M p + act M q := by
  ext <;> simp [act] <;> ring

theorem act_sub (M : Mat2) (p q : Plane) : act M (p - q) = act M p - act M q := by
  ext <;> simp [act] <;> ring

theorem act_smul (M : Mat2) (r : ℝ) (p : Plane) : act M (r • p) = r • act M p := by
  ext <;> simp [act] <;> ring

@[simp] theorem act_stretch (l : ℝ) (p : Plane) : act (stretch l) p = (l * p.1, l⁻¹ * p.2) := by
  simp [act, stretch]

theorem continuous_act (M : Mat2) : Continuous (act M) := by unfold act; fun_prop

theorem continuous_unitLoop : Continuous unitLoop := by unfold unitLoop; fun_prop

theorem unitLoop_sq (t : ℝ) : (unitLoop t).1 ^ 2 + (unitLoop t).2 ^ 2 = 1 := by
  simp [unitLoop]

theorem unitLoop_ne_zero (t : ℝ) : unitLoop t ≠ 0 := by
  intro h; have := unitLoop_sq t; rw [h] at this; simp at this

theorem unitLoop_one : unitLoop 1 = unitLoop 0 := by simp [unitLoop]

theorem WindsOnce.congr {γ γ' : ℝ → Plane} (h : WindsOnce γ) (e : ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ t) :
    WindsOnce γ' := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  exact ⟨H, h1, h2, h3, h4, fun t ht => (h5 t ht).trans (e t ht).symm⟩

/-- A linear image of the circle under a map of positive determinant winds once. -/
theorem windsOnce_linear (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    WindsOnce fun t => (a * (unitLoop t).1 + b * (unitLoop t).2,
      c * (unitLoop t).1 + d * (unitLoop t).2) := by
  set z : ℂ := ⟨a, c⟩
  set ρ := ‖z‖ with hρ
  have hz : z ≠ 0 := by
    intro h
    have ha : a = 0 := congrArg Complex.re h
    have hc : c = 0 := congrArg Complex.im h
    simp [ha, hc] at hdet
  have hρ0 : 0 < ρ := norm_pos_iff.2 hz
  set θ := Complex.arg z
  have hcos : ρ * cos θ = a := Complex.norm_mul_cos_arg z
  have hsin : ρ * sin θ = c := Complex.norm_mul_sin_arg z
  set u := (a * b + c * d) / ρ
  set v := (a * d - b * c) / ρ
  have hv : 0 < v := div_pos hdet hρ0
  have hρ2 : ρ ^ 2 = a ^ 2 + c ^ 2 := by
    rw [← hcos, ← hsin]; linear_combination (-ρ ^ 2) * sin_sq_add_cos_sq θ
  -- coordinates in the rotated frame
  let X : ℝ → ℝ → ℝ := fun s t => (1 + s * (ρ - 1)) * (unitLoop t).1 + s * u * (unitLoop t).2
  let Y : ℝ → ℝ → ℝ := fun s t => (1 + s * (v - 1)) * (unitLoop t).2
  let H : ℝ × ℝ → Plane := fun st =>
    (cos (st.1 * θ) * X st.1 st.2 - sin (st.1 * θ) * Y st.1 st.2,
     sin (st.1 * θ) * X st.1 st.2 + cos (st.1 * θ) * Y st.1 st.2)
  have hcont : Continuous H := by
    have := continuous_unitLoop
    simp only [H, X, Y]; fun_prop
  refine ⟨H, hcont.continuousOn, ?_, ?_, ?_, ?_⟩
  · rintro s ⟨hs0, hs1⟩ t - h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [H, Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hX : X s t = 0 := by
      linear_combination cos (s * θ) * h1 + sin (s * θ) * h2 - X s t * sin_sq_add_cos_sq (s * θ)
    have hY : Y s t = 0 := by
      linear_combination -sin (s * θ) * h1 + cos (s * θ) * h2 - Y s t * sin_sq_add_cos_sq (s * θ)
    have p1 : 0 < 1 + s * (ρ - 1) := by nlinarith [mul_nonneg hs0 hρ0.le]
    have p2 : 0 < 1 + s * (v - 1) := by nlinarith [mul_nonneg hs0 hv.le]
    have e2 : (unitLoop t).2 = 0 := (mul_eq_zero.1 hY).resolve_left p2.ne'
    simp only [X, e2, mul_zero, add_zero] at hX
    have e1 := (mul_eq_zero.1 hX).resolve_left p1.ne'
    have := unitLoop_sq t
    simp [e1, e2] at this
  · intro s _; simp [H, X, Y, unitLoop_one]
  · intro t _; simp [H, X, Y]
  · intro t _
    have hu : ρ * u = a * b + c * d := mul_div_cancel₀ _ hρ0.ne'
    have hv' : ρ * v = a * d - b * c := mul_div_cancel₀ _ hρ0.ne'
    have k1 : cos θ * u - sin θ * v = b := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hρ0.ne')
      linear_combination ρ * u * hcos - ρ * v * hsin + a * hu - c * hv' - b * hρ2
    have k2 : sin θ * u + cos θ * v = d := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hρ0.ne')
      linear_combination ρ * u * hsin + ρ * v * hcos + c * hu + a * hv' - d * hρ2
    simp only [H, X, Y, one_mul, add_sub_cancel]
    ext
    · simp only; linear_combination (unitLoop t).1 * hcos + (unitLoop t).2 * k1
    · simp only; linear_combination (unitLoop t).1 * hsin + (unitLoop t).2 * k2

theorem windsOnce_act {M : Mat2} (hM : 0 < M.det) {r : ℝ} (hr : 0 < r) :
    WindsOnce fun t => act M (r • unitLoop t) := by
  rw [det_mat2] at hM
  refine (windsOnce_linear (r * M 0 0) (r * M 0 1) (r * M 1 0) (r * M 1 1)
    (by nlinarith [mul_pos (mul_pos hr hr) hM])).congr fun t _ => ?_
  ext <;> simp [act] <;> ring

/-- A disc about an interior point inside a given neighborhood. -/
theorem exists_disc {U : Set Plane} {p : Plane} (hU : U ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Plane, v.1 ^ 2 + v.2 ^ 2 ≤ r ^ 2 → p + v ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, by positivity, fun v hv => h ?_⟩
  have h1 : |v.1| ≤ ε / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v.2]) (by positivity)
  have h2 : |v.2| ≤ ε / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v.1]) (by positivity)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  simp only [Prod.fst_add, Prod.snd_add, Real.dist_eq, add_sub_cancel_left]
  constructor <;> linarith

theorem disc_unitLoop (r : ℝ) (t : ℝ) :
    (r • unitLoop t).1 ^ 2 + (r • unitLoop t).2 ^ 2 ≤ r ^ 2 := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  nlinarith [unitLoop_sq t]

/-- Maps that are affine near `p` with positive determinant preserve orientation at `p`. -/
theorem orientationPreservingAt_of_affine {g : Plane → Plane} {U : Set Plane} {p : Plane}
    {M : Mat2} (hU : U ∈ 𝓝 p) (hM : 0 < M.det) (hg : AffineNear g M p) :
    OrientationPreservingAt g U p := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨r, hr, hd⟩ := exists_disc (inter_mem hU hc)
  refine ⟨r, hr, fun v hv => (hd v hv).1, (windsOnce_act hM hr).congr fun t _ => ?_⟩
  have h0 : g p = act M p + c := hc.self_of_nhds
  have h1 : g (p + r • unitLoop t) = _ := (hd _ (disc_unitLoop r t)).2
  rw [h0, h1, act_add]; abel

theorem orientationPreservingAt_of_eventuallyEq {g : Plane → Plane} {U : Set Plane} {p : Plane}
    (hU : U ∈ 𝓝 p) (hg : ∀ᶠ q in 𝓝 p, g q = q) : OrientationPreservingAt g U p :=
  orientationPreservingAt_of_affine (M := 1) hU (by simp) ⟨0, by simpa using hg⟩

theorem transition_mem_nhds {X : Type} [TopologicalSpace X] {e e' : Chart X} {x : X}
    (hx : x ∈ e.source ∩ e'.source) :
    {p | p ∈ e.target ∧ e.symm p ∈ e'.source} ∈ 𝓝 (e x) :=
  (e.isOpen_inter_preimage_symm e'.open_source).mem_nhds
    ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hx.2⟩

theorem chartsAgreeAt_of_affine {X : Type} [TopologicalSpace X] {e e' : Chart X} {x : X}
    {M : Mat2} (hx : x ∈ e.source ∩ e'.source) (hM : 0 < M.det)
    (h : AffineNear (fun p => e' (e.symm p)) M (e x)) : ChartsAgreeAt e e' x :=
  orientationPreservingAt_of_affine (transition_mem_nhds hx) hM h

theorem HalfTransNear.chartsAgreeAt {X : Type} [TopologicalSpace X] {e e' : Chart X} {x : X}
    (hx : x ∈ e.source ∩ e'.source) (h : HalfTransNear e e' x) : ChartsAgreeAt e e' x := by
  rcases h with h | h
  · exact chartsAgreeAt_of_affine hx (by simp) h
  · exact chartsAgreeAt_of_affine hx (by simp [det_mat2]) h

/-- `g` is positive at `p` when, read in one chart of the atlas, it is affine with positive
determinant. -/
theorem Surface.positiveAt_of_affine {S : Surface} {g : Plane → S} {U : Set Plane} {p : Plane}
    {e : Chart S} {M : Mat2} (he : e ∈ S.atlas) (hp : g p ∈ e.source)
    (hU : {q | q ∈ U ∧ g q ∈ e.source} ∈ 𝓝 p) (hM : 0 < M.det)
    (h : AffineNear (fun q => e (g q)) M p) : S.PositiveAt g U p :=
  ⟨e, he, hp, orientationPreservingAt_of_affine hU hM h⟩

theorem preservesOrientation_of_affine {S : Surface} {f : S ≃ₜ S} {e e' : Chart S} {p : Plane}
    {M : Mat2} (he : e ∈ S.atlas) (he' : e' ∈ S.atlas) (hp : p ∈ e.target)
    (hfp : f (e.symm p) ∈ e'.source) (hM : 0 < M.det)
    (h : AffineNear (fun q => e' (f (e.symm q))) M p) : PreservesOrientation f :=
  ⟨e, he, p, hp, Surface.positiveAt_of_affine (g := fun q => f (e.symm q)) he' hfp
    ((e.isOpen_inter_preimage_symm (e'.open_source.preimage f.continuous)).mem_nhds ⟨hp, hfp⟩) hM h⟩
end Fried
