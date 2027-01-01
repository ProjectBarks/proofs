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

public import FunctionFieldKernel.Group.Setup

/-!
# Further facts about levels and components
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField Filter Topology

noncomputable section

variable {Z : Setup}

theorem inK_one (v : Place Z.k) (n : ℕ) : Z.InK v n 1 := mem_Kloc.1 (one_mem _)

theorem expo_eq_zero {k : Type} [Field k] [FFld k] {I : Ideal (OInt k)} (hI : I ≠ ⊥) (v : Place k) :
    expo v I = 0 ↔ ¬ I ≤ v.asIdeal := by
  rw [← ordI_eq v hI, ← Ideal.dvd_iff_le, ← ordI_ne_zero v hI, not_not]

/-- The places dividing a level. -/
def suppL (l : Z.Lev) : Finset Z.Out := (sys Z).supp l

theorem inKl_of_notMem {l : Z.Lev} {v : Z.Out} (hv : v ∉ suppL l) {g : Z.Gv v.1} :
    Z.InKl v.1 l g ↔ Z.InK v.1 0 g := by
  rw [← mem_K, ← mem_K_one, (sys Z).supp_spec l v hv]

theorem Kl_inter (l m : Z.Lev) : ∃ n : Z.Lev, ∀ (v : Z.Out) g,
    Z.InKl v.1 n g → Z.InKl v.1 l g ∧ Z.InKl v.1 m g :=
  let ⟨n, hn⟩ := (sys Z).inter l m
  ⟨n, fun v _ h => let h' := hn v (mem_K.2 h); ⟨mem_K.1 h'.1, mem_K.1 h'.2⟩⟩

/-- One level refines any finite choice of local depths. -/
theorem exists_lev (T : Finset Z.Out) (n : Z.Out → ℕ) :
    ∃ l : Z.Lev, ∀ v ∈ T, n v ≤ expo v.1 l.1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨levOne _, by simp⟩
  | insert v T _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨levMul l (levPow v.2 (n v)), fun w hw => ?_⟩
    change _ ≤ expo w.1 (l.1 * (levPow v.2 (n v)).1)
    rw [← ordI_eq _ (mul_ne_zero l.2.1 (levPow v.2 (n v)).2.1),
      ordI_mul _ l.2.1 (levPow v.2 (n v)).2.1]
    rcases Finset.mem_insert.1 hw with rfl | hw
    · rw [ordI_levPow]; omega
    · have := hl w hw
      rw [← ordI_eq _ l.2.1] at this; omega

theorem eq_one_of_inK {v : Z.Out} {g : Z.Gv v.1} (h : ∀ n, Z.InK v.1 n g) : g = 1 :=
  (sys Z).sep v g fun _ => mem_K.2 (h _)

theorem finite_not_inK (g : Z.G) : {v : Place Z.k | ¬ Z.InK v 0 (Z.toLoc v g)}.Finite :=
  (finite_not_mem_cpl (isLat_of_isOrder Z.isOrder) g.val).subset fun _ hv h => hv (inK_zero.2 h)

variable {X : Completion Z}

theorem finite_bad (x : X.A) : {v : Z.Out | ¬ Z.InK v.1 0 (X.comp v x)}.Finite :=
  (X.range fun v => X.comp v x).1 ⟨x, fun _ => rfl⟩

open Classical in
/-- The components of `x` in `W`. -/
def partA (W : Set Z.Out) (x : X.A) : X.A :=
  ((X.range fun v => if v ∈ W then X.comp v x else 1).2 ((finite_bad x).subset fun v hv => by
    by_cases h : v ∈ W
    · simpa [h] using hv
    · exact absurd (by rw [ite_eq_right h]; exact inK_one _ _) hv)).choose

open Classical in
theorem comp_partA (W : Set Z.Out) (x : X.A) (v : Z.Out) :
    X.comp v (partA W x) = if v ∈ W then X.comp v x else 1 :=
  Exists.choose_spec (p := fun y => ∀ v, X.comp v y = if v ∈ W then X.comp v x else 1) _ v

theorem comp_partA_of_mem {W : Set Z.Out} (x : X.A) {v : Z.Out} (h : v ∈ W) :
    X.comp v (partA W x) = X.comp v x := by rw [comp_partA, ite_eq_left h]

theorem comp_partA_of_notMem {W : Set Z.Out} (x : X.A) {v : Z.Out} (h : v ∉ W) :
    X.comp v (partA W x) = 1 := by rw [comp_partA, ite_eq_right h]

theorem partA_mul_compl (W : Set Z.Out) (x : X.A) : partA W x * partA Wᶜ x = x :=
  X.ext _ _ fun v => by
    rw [map_mul]
    by_cases h : v ∈ W
    · rw [comp_partA_of_mem x h, comp_partA_of_notMem (W := Wᶜ) x (not_not.2 h), mul_one]
    · rw [comp_partA_of_notMem x h, comp_partA_of_mem (W := Wᶜ) x h, one_mul]

theorem isOpen_Khat (l : Z.Lev) : IsOpen ((Kl X l).comap X.θ : Set X.E) := (toExt X).isOpen_Khat l

theorem isOpen_K0hat : IsOpen ((K0 X).comap X.θ : Set X.E) := (toExt X).isOpen_Khat _

theorem isCompact_Khat (l : Z.Lev) : IsCompact ((Kl X l).comap X.θ : Set X.E) :=
  (toExt X).isCompact_Khat l

theorem isCompact_K0 : IsCompact (K0 X : Set X.A) := by
  have := (toExt X).compact.image X.continuous_θ
  convert this using 1
  exact (Set.image_preimage_eq _ X.surjective_θ).symm

end

end KernelCore.Group
