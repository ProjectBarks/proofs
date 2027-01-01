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

public import TernaryKernel.Kneser.Quad
public import TernaryKernel.Orbits.Alg

/-! # The `V`-adic topology on `K` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Kn

noncomputable section

open TernaryKernel CoreLib OrbitLib Filter Topology
open scoped Matrix

scoped instance factK (Z : Setup) : Fact (∀ r : ℚ, r ^ 2 ≠ -(Z.δ : ℚ) + 0 * r) := ⟨fun r h ↦ by
  have : (0 : ℚ) < Z.δ := Nat.cast_pos.2 Z.pos.1
  nlinarith [sq_nonneg r]⟩

/-- `x ∈ v^n ℤ_v[√-δ]` for all `v ∈ V`. -/
def Dp (V : Finset Place) (n : ℕ) {δ : ℕ} (x : QA ℚ δ) : Prop :=
  ∀ v ∈ V, VDeep v n (x.re : Kv v) ∧ VDeep v n (x.im : Kv v)

/-- The places carrying the topology. -/
class Pl where
  V : Finset Place

/-- The coordinates of `x` at the places of `V`. -/
abbrev Co (V : Finset Place) : Type := ∀ v : V, Kv v.1 × Kv v.1

def co (V : Finset Place) {δ : ℕ} (x : QA ℚ δ) : Co V := fun v ↦ ((x.re : Kv v.1), (x.im : Kv v.1))

/-- Neighbourhoods of `0` in `ℚ_v`. -/
theorem hasBasis_v (v : Place) : (𝓝 (0 : Kv v)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ {x | VDeep v n x} := by
  refine Metric.nhds_basis_closedBall.to_hasBasis (fun ε hε ↦ ?_) fun n _ ↦ ?_
  · obtain ⟨m, hm⟩ := exists_depth_le v hε
    exact ⟨m, trivial, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (vdeep_iff_norm.1 hx).trans hm.le⟩
  · exact ⟨_, pow_pos (Full.Algebra.norm_pi_pos v) n, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; exact vdeep_iff_norm.2 hx⟩

theorem eventually_vdeep {v : Place} (n : ℕ) (x₀ : Kv v) : ∀ᶠ x in 𝓝 x₀, VDeep v n (x - x₀) :=
  (tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually ((hasBasis_v v).mem_of_mem (i := n) trivial)

/-- The filter of `V`-adic neighbourhoods. -/
def flt {X : Type} (D : ℕ → X → Prop) : Filter X := ⨅ n : ℕ, 𝓟 {x | D n x}

theorem eventually_flt {X : Type} {D : ℕ → X → Prop} (hD : ∀ m n x, m ≤ n → D n x → D m x)
    {P : X → Prop} : (∀ᶠ x in flt D, P x) ↔ ∃ n, ∀ x, D n x → P x := by
  rw [Filter.Eventually, flt, mem_iInf_of_directed]
  · rfl
  · intro m n
    exact ⟨max m n, principal_mono.2 fun x h ↦ hD _ _ x (le_max_left _ _) h,
      principal_mono.2 fun x h ↦ hD _ _ x (le_max_right _ _) h⟩

theorem flt_le {X : Type} {D : ℕ → X → Prop} (n : ℕ) : ∀ᶠ x in flt D, D n x :=
  mem_iInf_of_mem n (mem_principal_self _)

theorem tendsto_v {X : Type} {l : Filter X} {v : Place} {f : X → Kv v} {x₀ : Kv v}
    (h : ∀ n : ℕ, ∀ᶠ x in l, VDeep v n (f x - x₀)) : Tendsto f l (𝓝 x₀) :=
  tendsto_sub_nhds_zero_iff.1 ((hasBasis_v v).tendsto_right_iff.2 fun n _ ↦ h n)

section T
variable [Pl] {δ : ℕ}

scoped instance topK : TopologicalSpace (QA ℚ δ) := .induced (co Pl.V) inferInstance

theorem tendsto_co {X : Type} {l : Filter X} {f : X → QA ℚ δ} {x₀ : QA ℚ δ} :
    Tendsto f l (𝓝 x₀) ↔ ∀ v ∈ Pl.V, Tendsto (fun x ↦ ((f x).re : Kv v)) l (𝓝 (x₀.re : Kv v)) ∧
      Tendsto (fun x ↦ ((f x).im : Kv v)) l (𝓝 (x₀.im : Kv v)) := by
  rw [show 𝓝 x₀ = comap (co Pl.V) (𝓝 (co Pl.V x₀)) from nhds_induced _ _, tendsto_comap_iff,
    tendsto_pi_nhds]
  simp only [Prod.tendsto_iff, Subtype.forall]
  rfl

theorem eventually_dp (n : ℕ) (x₀ : QA ℚ δ) : ∀ᶠ x in 𝓝 x₀, Dp Pl.V n (x - x₀) := by
  have h := tendsto_co.1 (tendsto_id (x := 𝓝 x₀))
  refine (eventually_all_finset _).2 fun v hv ↦ ?_
  filter_upwards [(h v hv).1.eventually (eventually_vdeep n _),
    (h v hv).2.eventually (eventually_vdeep n _)] with x h1 h2
  simpa using And.intro h1 h2

theorem tendsto_of_dp {X : Type} {l : Filter X} {f : X → QA ℚ δ} {x₀ : QA ℚ δ}
    (h : ∀ n : ℕ, ∀ᶠ x in l, Dp Pl.V n (f x - x₀)) : Tendsto f l (𝓝 x₀) :=
  tendsto_co.2 fun v hv ↦ ⟨tendsto_v fun n ↦ (h n).mono fun x hx ↦ by simpa using (hx v hv).1,
    tendsto_v fun n ↦ (h n).mono fun x hx ↦ by simpa using (hx v hv).2⟩

/-- Continuity through coordinates. -/
theorem cont_of_co {X : Type} [TopologicalSpace X] {f : X → QA ℚ δ}
    (h : ∀ v ∈ Pl.V, Continuous (fun x ↦ ((f x).re : Kv v)) ∧
      Continuous fun x ↦ ((f x).im : Kv v)) : Continuous f :=
  continuous_iff_continuousAt.2 fun _ ↦ tendsto_co.2 fun v hv ↦
    ⟨(h v hv).1.continuousAt, (h v hv).2.continuousAt⟩

theorem c_re {X : Type} [TopologicalSpace X] {v : Place} (hv : v ∈ Pl.V) {f : X → QA ℚ δ}
    (hf : Continuous f) : Continuous fun x ↦ ((f x).re : Kv v) :=
  continuous_iff_continuousAt.2 fun _ ↦ (tendsto_co.1 hf.continuousAt v hv).1

theorem c_im {X : Type} [TopologicalSpace X] {v : Place} (hv : v ∈ Pl.V) {f : X → QA ℚ δ}
    (hf : Continuous f) : Continuous fun x ↦ ((f x).im : Kv v) :=
  continuous_iff_continuousAt.2 fun _ ↦ (tendsto_co.1 hf.continuousAt v hv).2

theorem c_pair {v : Place} (hv : v ∈ Pl.V) :
    Continuous (fun x : QA ℚ δ × QA ℚ δ ↦ (x.1.re : Kv v)) ∧
    Continuous (fun x : QA ℚ δ × QA ℚ δ ↦ (x.1.im : Kv v)) ∧
    Continuous (fun x : QA ℚ δ × QA ℚ δ ↦ (x.2.re : Kv v)) ∧
    Continuous (fun x : QA ℚ δ × QA ℚ δ ↦ (x.2.im : Kv v)) :=
  ⟨c_re hv continuous_fst, c_im hv continuous_fst, c_re hv continuous_snd, c_im hv continuous_snd⟩

scoped instance ringK : IsTopologicalRing (QA ℚ δ) where
  continuous_add := cont_of_co fun v hv ↦ by
    obtain ⟨a, b, c, d⟩ := c_pair (δ := δ) hv
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Rat.cast_add]
    exact ⟨a.add c, b.add d⟩
  continuous_mul := cont_of_co fun v hv ↦ by
    obtain ⟨a, b, c, d⟩ := c_pair (δ := δ) hv
    simp only [qa_re_mul, qa_im_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    exact ⟨(a.mul c).sub (continuous_const.mul (b.mul d)), (a.mul d).add (b.mul c)⟩
  continuous_neg := cont_of_co fun v hv ↦ by
    simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, Rat.cast_neg]
    exact ⟨(c_re (δ := δ) hv continuous_id').neg, (c_im (δ := δ) hv continuous_id').neg⟩

@[fun_prop] theorem c_cj {X : Type} [TopologicalSpace X] {f : X → QA ℚ δ} (hf : Continuous f) :
    Continuous fun x ↦ cjQ (f x) := cont_of_co fun v hv ↦ by
  simp only [cjQ_re, cjQ_im, Rat.cast_neg]
  exact ⟨c_re hv hf, (c_im hv hf).neg⟩

theorem nq_cast (v : Place) (x : QA ℚ δ) :
    ((nq x : ℚ) : Kv v) = (x.re : Kv v) ^ 2 + δ * (x.im : Kv v) ^ 2 := by simp [nq]

theorem tendsto_nq {X : Type} {l : Filter X} {f : X → QA ℚ δ} {x₀ : QA ℚ δ} {v : Place}
    (hv : v ∈ Pl.V) (hf : Tendsto f l (𝓝 x₀)) :
    Tendsto (fun x ↦ ((nq (f x) : ℚ) : Kv v)) l (𝓝 ((nq x₀ : ℚ) : Kv v)) := by
  obtain ⟨h1, h2⟩ := tendsto_co.1 hf v hv
  simp only [nq_cast]
  exact (h1.pow 2).add (tendsto_const_nhds.mul (h2.pow 2))

end T

theorem inv_re_im {Z : Setup} (x : Z.K) : (x⁻¹).re = x.re / nq x ∧ (x⁻¹).im = -x.im / nq x := by
  have e : QuadraticAlgebra.norm x = nq x := by rw [QuadraticAlgebra.norm_def, nq]; ring
  change ((QuadraticAlgebra.norm x)⁻¹ • star x).re = _ ∧ ((QuadraticAlgebra.norm x)⁻¹ • star x).im = _
  rw [e]; simp [div_eq_inv_mul]

theorem nq_nonneg {Z : Setup} (x : Z.K) : 0 ≤ nq x := by unfold nq; positivity

theorem nq_ne {Z : Setup} {x : Z.K} (h : x ≠ 0) : nq x ≠ 0 := fun h0 ↦ h (by
  have := inv_inv x
  have h1 : x⁻¹ = 0 := QuadraticAlgebra.ext (by simp [(inv_re_im x).1, h0])
    (by simp [(inv_re_im x).2, h0])
  rw [h1, inv_zero] at this; exact this.symm)

section T2
variable [Pl] {Z : Setup}

scoped instance invK : ContinuousInv₀ Z.K := ⟨fun x₀ hx ↦ tendsto_co.2 fun v hv ↦ by
  obtain ⟨h1, h2⟩ := tendsto_co.1 (tendsto_id (x := 𝓝 x₀)) v hv
  have hn := tendsto_nq hv (tendsto_id (x := 𝓝 x₀))
  have h0 : ((nq x₀ : ℚ) : Kv v) ≠ 0 := Rat.cast_ne_zero.2 (nq_ne hx)
  simp only [(inv_re_im _).1, (inv_re_im _).2, Rat.cast_div, Rat.cast_neg]
  exact ⟨h1.div hn h0, h2.neg.div hn h0⟩⟩

end T2

end

end TorusLib.Kn
