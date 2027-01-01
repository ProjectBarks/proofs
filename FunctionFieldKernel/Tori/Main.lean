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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Tori.Core

/-! Almost strong approximation in norm-one tori. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Tori

open KernelCore
open KernelCore.Algebra (emb)
open Inputs.Quadratic (pl locSq_iff finite_ord_ne oddRes)

noncomputable section

open Classical

theorem torusApprox (Z : Setup) (hB : Inputs.Bg Z) : Inputs.TorusApprox Z := by
  intro F P0
  have hram : {v : Place Z.k | Z.Ram v}.Finite := hB.ord.finite_ram
  obtain ⟨V0, hV0, hind⟩ := exists_detect F (P0 ∪ Z.S ∪ hram.toFinset)
  refine ⟨V0, 2 * expo F, Nat.mul_pos two_pos (Nat.factorial_pos _), fun v hv => ?_,
    fun d r hd hr hsq V n t ht => ?_⟩
  · have h1 := hV0 v hv
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2, oddRes v⟩
  have hr : r * r = algebraMap Z.k _ d := hr
  have hd0 : d ≠ 0 := KernelCore.Embed.ne_zero_of_not_isSquare hd
  let du : Z.kˣ := Units.mk0 d hd0
  have : Fact (¬ IsSquare (du : Z.k)) := ⟨hd⟩
  have h0 := re_root hd hr
  have hind' := hind du hd fun v hv => (locSq_iff v du).1 (hsq v hv)
  -- places where closeness is imposed
  have hbad := ((finite_ord_ne du).preimage (Inputs.Quadratic.pl_inj (k := Z.k)).injOn).union
    (KernelCore.Group.finite_not_mem_cpl (KernelCore.Group.isLat_of_isOrder Z.isOrder) r)
  set W := V ∪ hbad.toFinset
  let t' : ∀ v : Place Z.k, Z.Gv v := fun v => if v ∈ V then t v else 1
  have h0v : ∀ v, ((qmap (emb v) r)).re = 0 := fun v => by
    change emb v r.re = 0; rw [h0, map_zero]
  have hrv : ∀ v, (qmap (emb v) r) * (qmap (emb v) r) = algebraMap (Kv v) _ (emb v d) := fun v =>
    root_qmap (emb v) hr
  have hτ : ∀ v, ∃ z : QA (emb v d), hom (hrv v) z = (t' v).val := fun v => by
    refine exists_hom ((map_ne_zero _).2 hd0) (h0v v) (hrv v) ?_
    simp only [t']
    split_ifs with hv
    · exact ht v hv
    · rw [SL1.val_one, one_mul, mul_one]
  choose τ hτ using hτ
  obtain ⟨z, hz, hz1, hz2⟩ := core (d := du) hind' P0 W
    (fun v hv => not_not.1 fun h => hv (Finset.mem_union_right _ (hbad.mem_toFinset.2 (Or.inl h))))
    τ (fun v _ => norm_of_hom (h0v v) (hrv v) (hτ v))
    (fun v => {p | ∀ g : Z.Gv v, g.val = hom (hrv v) (ofPr p) → Z.InK v n g})
    (fun v _ => exists_inK_near (hrv v) n)
  have key : ∀ v ∈ W, Z.InK v n ((t' v ^ (2 * expo F))⁻¹ * Z.toLoc v (homG h0 hr z hz)) :=
    fun v hv => by
    refine hz1 v hv _ ?_
    rw [SL1.val_mul, SL1.val_inv, KernelCore.Approx.val_pow, ← hτ v]
    change star (hom (hrv v) (τ v) ^ (2 * expo F)) * qmap (emb v) (hom hr z) =
      hom (hrv v) (star (τ v ^ (2 * expo F)) * bc (emb v) d z)
    rw [map_mul, ← star_hom (h0v v), map_pow, qmap_hom (emb v) hr z]
  refine ⟨homG h0 hr z hz, ?_, fun v hv => ?_, fun v hv hvF => ?_⟩
  · exact hom_comm hr z
  · have := key v (Finset.mem_union_left _ hv)
    simpa only [t', ite_eq_left hv] using this
  · by_cases hW : v ∈ W
    · have := key v hW
      simp only [t', ite_eq_right hv, one_pow, inv_one, one_mul] at this
      exact KernelCore.Group.inK_mono (Nat.zero_le n) this
    · obtain ⟨h1, h2⟩ := hz2 v hW hvF
      have hm : (qmap (emb v) r) ∈ Z.Ocomp v := by
        by_contra h
        exact hW (Finset.mem_union_right _ (hbad.mem_toFinset.2 (Or.inr h)))
      exact inK_of_int (hrv v) (z := bc (emb v) d z) hm h1 h2 (qmap_hom (emb v) hr z)

end

end Tori
