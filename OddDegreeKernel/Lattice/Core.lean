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

public import OddDegreeKernel.Lattice.Cut
import all OddDegreeKernel.Lattice.Cut

/-! # Integration against a cutoff -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open MeasureTheory Filter Topology Finset LayerPart.Sh
variable {n : ℕ}

namespace Lt

variable {Q : Type} [Group Q] {pr : (GZ n) →* Q} [Fintype Q]

/-- The section `per (cut (n := n) r)`. -/
def core (r : ℝ) : (lat (n := n)).sec pr := (lat (n := n)).psec pr (fun _ ↦ 1) (cc_cut r)

theorem core_apply (r : ℝ) (x : (GR n)) (q : Q) : (core r : (lat (n := n)).sec pr).1 x q = (lat (n := n)).per (cut (n := n) r) x := by
  simp [core, psec, pfun, per]

/-- Integration over the core. -/
def J (r : ℝ) (f : (lat (n := n)).sec pr) : ℝ := sip (core r) f

theorem J_eq (r : ℝ) (f : (lat (n := n)).sec pr) : J r f = ∫ y, cut (n := n) r y * ∑ q, f.1 y q ∂haar := by
  simp [J, core, sip_psec]

theorem J_add (r : ℝ) (f g : (lat (n := n)).sec pr) : J r (f + g) = J r f + J r g := map_add (sipL _) f g
theorem J_sub (r : ℝ) (f g : (lat (n := n)).sec pr) : J r (f - g) = J r f - J r g := map_sub (sipL _) f g
theorem J_smul (r c : ℝ) (f : (lat (n := n)).sec pr) : J r (c • f) = c * J r f := map_smul (sipL _) c f

theorem J_cst (r c : ℝ) : J r (cst c : (lat (n := n)).sec pr) = c * (Fintype.card Q * ∫ x, cut (n := n) r x ∂haar) := by
  rw [J_eq]; simp [cst]; rw [integral_mul_const]; ring

theorem J_mono (r : ℝ) {f g : (lat (n := n)).sec pr} (h : ∀ x q, f.1 x q ≤ g.1 x q) : J r f ≤ J r g :=
  mean_mono fun x q ↦ by
    change (core r : (lat (n := n)).sec pr).1 x q * _ ≤ (core r : (lat (n := n)).sec pr).1 x q * _
    rw [core_apply]; exact mul_le_mul_of_nonneg_left (h x q) (per_cut_nonneg _ _)

theorem J_le_mean (r : ℝ) {f : (lat (n := n)).sec pr} (h : ∀ x q, 0 ≤ f.1 x q) : J r f ≤ mean f :=
  mean_mono fun x q ↦ by
    change (core r : (lat (n := n)).sec pr).1 x q * _ ≤ _
    rw [core_apply]; exact mul_le_of_le_one_left (h x q) (per_cut_le _ _)

/-- The tail mass. -/
def tail (Q : Type) [Fintype Q] (r : ℝ) : ℝ := vol (lat (n := n)) Q - Fintype.card Q * ∫ x, cut (n := n) r x ∂haar

theorem mean_tail (r : ℝ) (f : (lat (n := n)).sec pr) : mean (f - prod (core r) f) = mean f - J r f :=
  mean_sub _ _

theorem tail_le (r : ℝ) {f : (lat (n := n)).sec pr} {M : ℝ} (hM : ∀ x q, f.1 x q ≤ M) :
    mean f - J r f ≤ M * tail (n := n) Q r := by
  have h := mean_mono (f := f - prod (core r) f) (g := cst M - prod (core r) (cst M)) fun x q ↦ by
    change f.1 x q - (core r : (lat (n := n)).sec pr).1 x q * f.1 x q ≤
      M - (core r : (lat (n := n)).sec pr).1 x q * M
    rw [core_apply]
    nlinarith [per_cut_le r x, hM x q]
  rw [mean_tail, mean_tail, mean_cst] at h
  change _ ≤ _ - J r (cst M) at h
  rw [J_cst] at h
  unfold tail; linarith

theorem abs_tail_le (r : ℝ) {f : (lat (n := n)).sec pr} {M : ℝ} (hM : ∀ x q, |f.1 x q| ≤ M) :
    |mean f - J r f| ≤ M * tail (n := n) Q r := by
  have h1 := tail_le r fun x q ↦ (le_abs_self _).trans (hM x q)
  have h2 := tail_le r (f := (-1 : ℝ) • f) (M := M) fun x q ↦ by
    change -1 * f.1 x q ≤ M; linarith [(abs_le.1 (hM x q)).1]
  rw [mean_smul, J_smul] at h2
  rw [abs_le]; constructor <;> linarith

/-- The variance identity in the core. -/
theorem J_var (r t : ℝ) (f : (lat (n := n)).sec pr) :
    J r (prod (cst t - f) (cst t - f)) =
      t * t * (Fintype.card Q * ∫ x, cut (n := n) r x ∂haar) - 2 * t * J r f + J r (prod f f) := by
  have : prod (cst t - f) (cst t - f) = cst (t * t) - (2 * t) • f + prod f f := by
    ext x q
    change (t - f.1 x q) * (t - f.1 x q) = t * t - 2 * t * f.1 x q + f.1 x q * f.1 x q
    ring
  rw [this, J_add, J_sub, J_smul, J_cst]

theorem cc_J (r : ℝ) {F : (GR n) → ℝ} (hF : Continuous F) : Integrable (fun y ↦ cut (n := n) r y * F y) haar :=
  ((cc_cut r).mul_right hF).int

theorem cont_sum (f : (lat (n := n)).sec pr) : Continuous fun y ↦ ∑ q, f.1 y q := (gd_fsum f).cont

/-- The double integral of squared differences over the core. -/
theorem J_double (r : ℝ) (f : (lat (n := n)).sec pr) :
    ∫ x, cut (n := n) r x * ∑ q, J r (prod (cst (f.1 x q) - f) (cst (f.1 x q) - f)) ∂haar =
      2 * ((Fintype.card Q * ∫ x, cut (n := n) r x ∂haar) * J r (prod f f) - J r f * J r f) := by
  set W := Fintype.card Q * ∫ x, cut (n := n) r x ∂haar
  set A := J r (prod f f)
  set B := J r f
  have : ∀ x, cut (n := n) r x * ∑ q, J r (prod (cst (f.1 x q) - f) (cst (f.1 x q) - f)) =
      cut (n := n) r x * ∑ q, (W • prod f f - (2 * B) • f + cst A : (lat (n := n)).sec pr).1 x q := fun x ↦ by
    congr 1; refine sum_congr rfl fun q _ ↦ ?_
    rw [J_var]
    change _ = W * (f.1 x q * f.1 x q) - 2 * B * f.1 x q + A
    ring
  simp only [this]
  rw [← J_eq, J_add, J_sub, J_smul, J_smul, J_cst]; ring

end Lt

end

end DirectPart.K
