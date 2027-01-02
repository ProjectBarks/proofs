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

public import ThinPart.GapTheory.WordBridge

@[expose] public section

set_option linter.all false

/-!
# Effective reduction on the adjoint group
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix MeasureTheory ThinPart Shared
open OrbitGeom (opLen continuous_opLen finite_opLen_le)

theorem dst_mul_left {A : Amb} (g x y : A.G) : A.pdist.dst (g * x) (g * y) = A.pdist.dst x y := by
  change (opLen A.c).len _ = (opLen A.c).len _
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem continuous_dst (A : Amb) (y : A.G) : Continuous fun x : A.G => A.pdist.dst x y :=
  continuous_opLen.comp (continuous_inv.mul continuous_const)

theorem measurable_disp {A : Amb} (g : A.G) : Measurable fun x : A.G => A.pdist.dst x (g * x) :=
  (continuous_opLen.comp (continuous_inv.mul (continuous_const.mul continuous_id))).measurable

theorem finite_short {A : Amb} (Λ : Lat A) (R : ℝ) (x : A.G) :
    (@short Λ.Γ _ _ A.pdist _ R x).Finite :=
  haveI := Λ.discrete
  finite_opLen_le A.adm.2.1 Λ.Γ R x

theorem good_mono {A : Amb} {P : Arith A} (r : Rat P) (q : ℕ) {R R' : ℝ} (h : R ≤ R') :
    r.good q R ⊆ r.good q R' := fun x hx =>
  le_antisymm env_le_envTop (le_trans (le_of_eq hx.symm) (env_mono fun _ hg => le_trans hg h))

/-- **Effective reduction.** -/
theorem reductionC (A : Amb) : ReductionC A := by
  intro q
  let := A.pdist
  have : NbhdMeas A.G := NbhdMeas.of_continuous (continuous_dst A)
  let J := max 1 (Module.finrank ℝ (Matrix (Fin q → SlotI (Fin A.n)) (Fin q → SlotI (Fin A.n)) ℝ))
  obtain ⟨C, δ, hC, hδ, hsc, H⟩ := (cartanFam A).exists_reduction.{0, 0, 0}
    (Transport.word (coords A).rep q) (measurable_wordR A q) (opLen A.c).len
    (fun x g => by change (opLen A.c).len _ ≤ _; rw [inv_mul_cancel_left])
    dst_mul_left measurable_disp J
  refine ⟨C, δ, hC, hδ, fun P r R L hR hL => ?_⟩
  have := A.haar.1
  have := countable_lat P.toLat
  have := isMulRightInvariant_lat P.toLat
  have : IsFiniteMeasure (A.μ.restrict P.F) := isFiniteMeasure_restrict.2 P.fin
  have hJ : Module.finrank ℝ (envTop ℝ ((wordR (coords A).rep q).comp P.Γ.subtype)) ≤ J :=
    (Submodule.finrank_le _).trans (le_max_right _ _)
  have hL0 : 0 < L := one_pos.trans_le hL
  refine (H (latData P.toLat) (wordBridge r q) hJ (finite_short P.toLat) R L hR hL0).trans ?_
  refine add_le_add (measure_mono fun x hx => good_mono r q ?_ (env_tens_eq_top r hx)) le_rfl
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast le_max_left 1 _
  exact (le_mul_of_one_le_left (by positivity) h1).trans (hsc R L hR hL0.le)

end GapTheory
