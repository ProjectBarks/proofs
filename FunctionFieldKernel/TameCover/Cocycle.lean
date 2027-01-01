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

public import FunctionFieldKernel.TameCover.Torus

/-!
# Tame covers in cocycle form

`C.sec` is a section of the cover that lies in `σ` over `SL₂(O)` and is a homomorphism when
the Steinberg cocycle vanishes. `C.coc` is its cocycle and `C.shift M g` compares the image
of `sec g` under the lift of conjugation by `M` with `sec (M g M⁻¹)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace TameCover

open LocalGroup

variable {F A E : Type} [Field F] [LField F] [Group A] [Group E] {n : ℕ}

namespace Cov

variable (C : Cov F A E n)

/-- Every homomorphic section lies in `σ` over `SL₂(O)`. -/
theorem section_mem_σ (s : G F →* E) (hs : ∀ g, C.Over (s g) g) : K F ≤ C.σ.comap s := by
  have key : ∀ {u : F → G F} (hu : Par u) t, Sm 0 t → u t ∈ C.σ.comap s := fun {u} hu t ht => by
    have : C.can hu t = s (u t) := by
      rw [can_eq hu (hs _) (hs _), ← C.cm_pre hu t]; simp [cm]
    rw [Subgroup.mem_comap, ← this]; exact can_mem_σ hu ht
  exact K_le_of_un_lo (key par_un) (key par_lo)

theorem exists_sec : ∃ s : G F → E, (∀ g, C.Over (s g) g) ∧ (∀ g ∈ K F, s g ∈ C.σ) ∧
    ((∀ a b, C.c a b = 0) → ∀ g h, s (g * h) = s g * s h) := by
  classical
  by_cases h0 : ∀ a b, C.c a b = 0
  · obtain ⟨s, hs⟩ := C.exists_section h0
    exact ⟨s, hs, fun _ hg => C.section_mem_σ s hs hg, fun _ => map_mul s⟩
  · refine ⟨fun g => if hg : g ∈ K F then (C.σ_surj g hg).choose else C.lf g, fun g => ?_,
      fun g hg => ?_, fun h => absurd h h0⟩
    · by_cases hg : g ∈ K F
      · simp only [dite_eq_left hg]; exact (C.σ_surj g hg).choose_spec.2
      · simp only [dite_eq_right hg]; exact C.over_lf g
    · simp only [dite_eq_left hg]; exact (C.σ_surj g hg).choose_spec.1

/-- The section. -/
def sec : G F → E := C.exists_sec.choose

theorem over_sec (g : G F) : C.Over (C.sec g) g := C.exists_sec.choose_spec.1 g

theorem sec_mem {g : G F} (hg : g ∈ K F) : C.sec g ∈ C.σ := C.exists_sec.choose_spec.2.1 g hg

/-- The cocycle of the section. -/
def coc (g h : G F) : ZMod n := C.df (C.sec g * C.sec h) (C.sec (g * h))

theorem coc_eq (g h : G F) : C.sec g * C.sec h = C.ι (C.coc g h) * C.sec (g * h) :=
  df_spec ((C.over_sec g).mul (C.over_sec h)) (C.over_sec _)

theorem coc_eq_zero (h0 : ∀ a b, C.c a b = 0) (g h : G F) : C.coc g h = 0 := by
  rw [coc, sec, C.exists_sec.choose_spec.2.2 h0, df_self]

/-- The image of `sec g` under the lift of conjugation by `M`. -/
def actS (M : M2 F) (g : G F) : E := ((C.isLift M).ex' (C.over_sec g)).choose

theorem actS_mem (M : M2 F) (g : G F) : (C.sec g, C.actS M g) ∈ C.lft (cj M) :=
  ((C.isLift M).ex' (C.over_sec g)).choose_spec

/-- The difference between the image of `sec g` and `sec (M g M⁻¹)`. -/
def shift (M : M2 F) (g : G F) : ZMod n := C.df (C.actS M g) (C.sec (cj M g))

theorem shift_eq (M : M2 F) (g : G F) : C.actS M g = C.ι (C.shift M g) * C.sec (cj M g) :=
  df_spec ((C.isLift M).over' (C.actS_mem M g) (C.over_sec g)) (C.over_sec _)

theorem shift_coc (M : M2 F) (g h : G F) :
    C.coc (cj M g) (cj M h) + C.shift M g + C.shift M h = C.coc g h + C.shift M (g * h) := by
  have h1 := mul_mem (C.actS_mem M g) (C.actS_mem M h)
  rw [Prod.mk_mul_mk, C.coc_eq g h] at h1
  have h2 := (C.isLift M).uniq h1 (mul_mem ((C.isLift M).ι_mem _) (C.actS_mem M (g * h)))
  change _ = C.ι _ * C.actS M (g * h) at h2
  rw [shift_eq, shift_eq, shift_eq, mul_assoc, C.mul_ι', C.ι_ι, C.ι_ι, C.coc_eq, C.ι_ι,
    map_mul] at h2
  rw [← C.ι_inj (mul_right_cancel h2)]; ring

theorem shift_eq_tp {M : M2 F} {g : G F} (hg : cj M g = g) : C.shift M g = C.tp M g := by
  have := C.actS_mem M g
  rw [shift_eq, hg] at this
  exact (eq_tp hg (C.over_sec g) this).symm

theorem shift_eq_zero {M : M2 F} (hM : ∀ g ∈ K F, cj M g ∈ K F) {g : G F} (hg : g ∈ K F) :
    C.shift M g = 0 := by
  obtain ⟨e, f, h1, h2, h3, he⟩ := C.exists_lft_σ hM hg
  rw [he.eq_of_σ (C.over_sec g) h2 (C.sec_mem hg),
    ((C.isLift M).over' h1 (C.over_sec g)).eq_of_σ (C.over_sec _) h3 (C.sec_mem (hM g hg))] at h1
  rw [shift, (C.isLift M).uniq (C.actS_mem M g) h1, df_self]

end Cov

end TameCover

end
