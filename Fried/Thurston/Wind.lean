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

public import Fried.Thurston.Flat

/-! Winding numbers of loops in the punctured plane and the local degree of a continuous
injective map. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology Complex
open Function (Periodic)
open scoped Real unitInterval

/-- One full turn in logarithmic coordinates. -/
noncomputable def tau : ℂ := 2 * π * Complex.I

theorem tau_ne : tau ≠ 0 := by simp [tau, Real.pi_ne_zero]

theorem exp_tau_mul (n : ℤ) : cexp (n * tau) = 1 := exp_eq_one_iff.2 ⟨n, rfl⟩

theorem exp_eq_iff {x y : ℂ} : cexp x = cexp y ↔ ∃ n : ℤ, x = y + n * tau :=
  exp_eq_exp_iff_exists_int

theorem tau_mul_inj {n m : ℤ} (h : (n : ℂ) * tau = m * tau) : n = m := by
  exact_mod_cast mul_right_cancel₀ tau_ne h

/-- Clamp to `[0, 1]`. -/
noncomputable def cl (t : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one t

theorem cl_mem (t : ℝ) : cl t ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2

theorem cl_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : cl t = t := by
  simp [cl, projIcc_of_mem _ h]

theorem continuous_cl : Continuous cl := continuous_subtype_val.comp continuous_projIcc

theorem continuous_cl_comp {Y : Type} [TopologicalSpace Y] {γ : ℝ → Y}
    (h : ContinuousOn γ (Icc 0 1)) : Continuous fun t => γ (cl t) :=
  h.comp_continuous continuous_cl cl_mem

theorem zero_mem01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem one_mem01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- A loop in `ℂ \ {0}` on `[0, 1]`. -/
structure IsLoop (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  ne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0
  closed : γ 0 = γ 1

/-- `γ` winds `n` times around `0`. -/
def Wind (γ : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t ∈ Icc (0 : ℝ) 1, cexp (ℓ t) = γ t) ∧ ℓ 1 = ℓ 0 + n * tau

/-- A homotopy of loops in `ℂ \ {0}`. -/
def LoopHom (γ γ' : ℝ → ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ' t

theorem lift_path {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ ∀ t ∈ Icc (0 : ℝ) 1, cexp (ℓ t) = γ t := by
  let Γ : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨γ t, hne t t.2⟩, (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _⟩
  obtain ⟨ℓ, h1, -⟩ := isCoveringMap_exp.exists_path_lifts Γ (log (γ 0))
    (Subtype.ext (exp_log (hne 0 zero_mem01)).symm)
  refine ⟨IccExtend zero_le_one ℓ, ℓ.continuous.Icc_extend', fun t ht => ?_⟩
  rw [IccExtend_of_mem _ _ ht]
  exact congrArg Subtype.val (congrFun h1 ⟨t, ht⟩)

theorem IsLoop.exists_wind {γ : ℝ → ℂ} (h : IsLoop γ) : ∃ n, Wind γ n := by
  obtain ⟨ℓ, h1, h2⟩ := lift_path h.cont h.ne
  obtain ⟨n, hn⟩ := exp_eq_iff.1 (show cexp (ℓ 1) = cexp (ℓ 0) by
    rw [h2 1 one_mem01, h2 0 zero_mem01, h.closed])
  exact ⟨n, ℓ, h1, h2, hn⟩

theorem const_of_exp_eq_one {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] {f : Y → ℂ}
    (hf : Continuous f) (h : ∀ y, cexp (f y) = 1) (a b : Y) : f a = f b :=
  isCoveringMap_exp.const_of_comp hf (fun y y' => Subtype.ext ((h y).trans (h y').symm)) a b

theorem Wind.unique {γ : ℝ → ℂ} {n m : ℤ} (h : Wind γ n) (h' : Wind γ m) : n = m := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  obtain ⟨ℓ', k1, k2, k3⟩ := h'
  have : ℓ 1 - ℓ' 1 = ℓ 0 - ℓ' 0 :=
    const_of_exp_eq_one (f := fun t => ℓ (cl t) - ℓ' (cl t))
      ((h1.comp continuous_cl).sub (k1.comp continuous_cl))
      (fun t => by rw [exp_sub, h2 _ (cl_mem t), k2 _ (cl_mem t), div_self (k2 _ (cl_mem t) ▸ exp_ne_zero _)])
      1 0 |> fun e => by simpa [cl_eq one_mem01, cl_eq zero_mem01] using e
  rw [h3, k3] at this
  exact tau_mul_inj (by linear_combination this)

theorem Wind.congr {γ γ' : ℝ → ℂ} {n : ℤ} (h : Wind γ n) (e : ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ t) :
    Wind γ' n := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  exact ⟨ℓ, h1, fun t ht => (h2 t ht).trans (e t ht).symm, h3⟩

theorem LoopHom.wind {γ γ' : ℝ → ℂ} (h : LoopHom γ γ') {n : ℤ} (hw : Wind γ n) : Wind γ' n := by
  obtain ⟨H, c1, c2, c3, c4, c5⟩ := h
  obtain ⟨ℓ, h1, h2, h3⟩ := hw
  let HH : C(I × I, {z : ℂ // z ≠ 0}) :=
    ⟨fun st => ⟨H (st.1, st.2), c2 _ st.1.2 _ st.2.2⟩,
      (c1.comp_continuous (f := fun st : I × I => ((st.1 : ℝ), (st.2 : ℝ))) (by fun_prop)
        fun st => ⟨st.1.2, st.2.2⟩).subtype_mk _⟩
  let f0 : C(I, ℂ) := ⟨fun t => ℓ t, by fun_prop⟩
  have h0 : ∀ a, HH (0, a) = ⟨cexp (f0 a), exp_ne_zero _⟩ := fun a =>
    Subtype.ext ((c4 _ a.2).trans (h2 _ a.2).symm)
  let Λ := isCoveringMap_exp.liftHomotopy HH f0 h0
  have hΛ : ∀ s t : I, cexp (Λ (s, t)) = H (s, t) := fun s t =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts HH f0 h0) (s, t))
  have hΛ0 : ∀ t : I, Λ (0, t) = ℓ t := isCoveringMap_exp.liftHomotopy_zero HH f0 h0
  have := const_of_exp_eq_one (f := fun s : I => Λ (s, 1) - Λ (s, 0)) (by fun_prop)
    (fun s => by
      have e : cexp (Λ (s, 1)) = cexp (Λ (s, 0)) := (hΛ s 1).trans ((c3 _ s.2).symm.trans (hΛ s 0).symm)
      rw [exp_sub, e, div_self (exp_ne_zero _)]) 1 0
  rw [hΛ0, hΛ0] at this
  refine ⟨IccExtend zero_le_one fun t => Λ (1, t), Continuous.Icc_extend' (by fun_prop),
    fun t ht => ?_, ?_⟩
  · rw [IccExtend_of_mem _ _ ht, hΛ]; exact c5 t ht
  · rw [IccExtend_right, IccExtend_left]
    change Λ (1, 1) = Λ (1, 0) + _
    change Λ (1, 1) - Λ (1, 0) = ℓ 1 - ℓ 0 at this
    linear_combination this + h3

theorem LoopHom.symm {γ γ' : ℝ → ℂ} (h : LoopHom γ γ') : LoopHom γ' γ := by
  obtain ⟨H, c1, c2, c3, c4, c5⟩ := h
  have m : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun st => H (1 - st.1, st.2), c1.comp (f := fun st : ℝ × ℝ => (1 - st.1, st.2))
    (by fun_prop) fun st hst => ⟨m _ hst.1, hst.2⟩, fun s hs => c2 _ (m s hs),
    fun s hs => c3 _ (m s hs), fun t ht => by simpa using c5 t ht, fun t ht => by simpa using c4 t ht⟩

theorem LoopHom.congr {γ γ' δ δ' : ℝ → ℂ} (h : LoopHom γ γ')
    (e : ∀ t ∈ Icc (0 : ℝ) 1, δ t = γ t) (e' : ∀ t ∈ Icc (0 : ℝ) 1, δ' t = γ' t) : LoopHom δ δ' := by
  obtain ⟨H, c1, c2, c3, c4, c5⟩ := h
  exact ⟨H, c1, c2, c3, fun t ht => (c4 t ht).trans (e t ht).symm,
    fun t ht => (c5 t ht).trans (e' t ht).symm⟩

/-- Straight-line interpolation of lifts. -/
noncomputable def lerp (ℓ ℓ' : ℝ → ℂ) (st : ℝ × ℝ) : ℂ :=
  cexp (ℓ st.2 + (st.1 : ℂ) * (ℓ' st.2 - ℓ st.2))

theorem continuous_lerp {ℓ ℓ' : ℝ → ℂ} (h : Continuous ℓ) (h' : Continuous ℓ') :
    Continuous (lerp ℓ ℓ') := by unfold lerp; fun_prop

theorem lerp_closed {ℓ ℓ' : ℝ → ℂ} {n : ℤ} (h : ℓ 1 = ℓ 0 + n * tau) (h' : ℓ' 1 = ℓ' 0 + n * tau)
    (s : ℝ) : lerp ℓ ℓ' (s, 0) = lerp ℓ ℓ' (s, 1) := by
  unfold lerp; symm; rw [exp_eq_iff]; refine ⟨n, ?_⟩; simp only [h, h']; ring

theorem loopHom_of_wind {γ γ' : ℝ → ℂ} {n : ℤ} (h : Wind γ n) (h' : Wind γ' n) : LoopHom γ γ' := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  obtain ⟨ℓ', k1, k2, k3⟩ := h'
  exact ⟨lerp ℓ ℓ', (continuous_lerp h1 k1).continuousOn, fun _ _ _ _ => exp_ne_zero _,
    fun s _ => lerp_closed h3 k3 s, fun t ht => by simpa [lerp] using h2 t ht,
    fun t ht => by simpa [lerp] using k2 t ht⟩

/-- The circle of radius `cexp a` run `n` times. -/
noncomputable def circ (a : ℝ) (n : ℤ) (t : ℝ) : ℂ := cexp ((a : ℂ) + (t : ℂ) * (n * tau))

theorem wind_circ (a : ℝ) (n : ℤ) : Wind (circ a n) n :=
  ⟨fun t : ℝ => (a : ℂ) + (t : ℂ) * (n * tau), continuous_const.add (continuous_ofReal.mul continuous_const), fun _ _ => rfl, by simp⟩

theorem norm_circ (a : ℝ) (n : ℤ) (t : ℝ) : ‖circ a n t‖ = Real.exp a := by
  simp [circ, norm_exp, tau]

theorem continuous_circ (a : ℝ) (n : ℤ) : Continuous (circ a n) :=
  continuous_exp.comp (continuous_const.add (continuous_ofReal.mul continuous_const))

theorem circ_closed (a : ℝ) (n : ℤ) : circ a n 0 = circ a n 1 := by
  simp [circ, exp_add, exp_tau_mul]

theorem circ_ne (a : ℝ) (n : ℤ) (t : ℝ) : circ a n t ≠ 0 := exp_ne_zero _

theorem isLoop_circ (a : ℝ) (n : ℤ) : IsLoop (circ a n) :=
  ⟨(continuous_circ a n).continuousOn, fun t _ => circ_ne a n t, circ_closed a n⟩

/-- Extend a lift on `[0, 1]` quasi-periodically to `ℝ`. -/
theorem extend_lift {γ : ℝ → ℂ} (hper : Periodic γ 1) {n : ℤ} (h : Wind γ n) :
    ∃ Λ : ℝ → ℂ, Continuous Λ ∧ (∀ t, cexp (Λ t) = γ t) ∧ ∀ (k : ℤ) t, Λ (t + k) = Λ t + k * (n * tau) := by
  obtain ⟨ℓ, h1, h2, h3⟩ := h
  let Λ : ℝ → ℂ := fun t => ℓ (Int.fract t) + (⌊t⌋ : ℤ) * (n * tau)
  have fr : ∀ t, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t => ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have per : ∀ (k : ℤ) t, γ (t + k) = γ t := fun k t => by simpa using hper.int_mul k t
  have onI : ∀ (k : ℤ) t, t ∈ Icc (k : ℝ) (k + 1) → Λ t = ℓ (t - k) + k * (n * tau) := by
    intro k t ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · have : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨ht.1, hlt⟩
      simp only [Λ]; rw [Int.fract, this]
    · have : ⌊(k : ℝ) + 1⌋ = k + 1 := by exact_mod_cast Int.floor_intCast (R := ℝ) (k + 1)
      simp only [Λ]; rw [Int.fract, this]; simp only [add_sub_cancel_left, h3]
      push_cast; ring
  refine ⟨Λ, ?_, fun t => ?_, fun k t => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    have key : ∀ k : ℤ, ContinuousOn Λ (Icc (k : ℝ) (k + 1)) := fun k =>
      ContinuousOn.congr (f := fun t => ℓ (t - k) + k * (n * tau)) (by fun_prop) (onI k)
    have := (key (⌊t⌋ - 1)).union_of_isClosed (key ⌊t⌋) isClosed_Icc isClosed_Icc
    push_cast at this
    rw [sub_add_cancel, Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this
    exact this.continuousAt (Icc_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t))
  · simp only [Λ]
    rw [exp_add, ← mul_assoc, show ((⌊t⌋ : ℤ) : ℂ) * n = ((⌊t⌋ * n : ℤ) : ℂ) by push_cast; rfl,
      exp_tau_mul, mul_one, h2 _ (fr t), ← per ⌊t⌋ (Int.fract t), Int.fract_add_floor]
  · simp only [Λ, Int.fract_add_intCast, Int.floor_add_intCast]
    push_cast; ring

theorem wind_mul_param {γ : ℝ → ℂ} (hper : Periodic γ 1) {n : ℤ} (h : Wind γ n) (k : ℤ) :
    Wind (fun t => γ (k * t)) (k * n) := by
  obtain ⟨Λ, h1, h2, h3⟩ := extend_lift hper h
  refine ⟨fun t => Λ (k * t), by fun_prop, fun t _ => h2 _, ?_⟩
  have := h3 k 0
  simp only [zero_add] at this
  simp only [mul_one, mul_zero, this]; push_cast; ring

theorem circ_per (a : ℝ) (n : ℤ) : Periodic (circ a n) 1 := by
  intro t; unfold circ; rw [exp_eq_iff]; exact ⟨n, by push_cast; ring⟩

theorem circ_mul (a : ℝ) (n : ℤ) (t : ℝ) : circ a n t = circ a 1 (n * t) := by
  unfold circ; congr 1; push_cast; ring

end Fried.Thurston
