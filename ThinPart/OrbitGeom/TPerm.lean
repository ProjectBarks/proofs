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

public import ThinPart.OrbitGeom.TLoss

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G M ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [Fintype ι] (H : Subgroup G)

/-- The permutation lattice `ℤ[G/H]`. -/
abbrev perm : AddSubgroup ((G ⧸ H) → ℤ) := ⊤

theorem stable_top {X : Type} [MulAction G X] : (pact G X ℤ).Stable ⊤ := fun _ _ _ => trivial

theorem ten_top {X : Type} (f : X → M) : f ∈ ten ⊤ M := fun _ => trivial

/-- Evaluation at the base point. -/
def ev0 (M : Type) [AddCommGroup M] : ((G ⧸ H) → M) →+ M :=
  Pi.evalAddMonoidHom (fun _ => M) ((1 : G) : G ⧸ H)

theorem ev0_app (f : (G ⧸ H) → M) : ev0 H M f = f ((1 : G) : G ⧸ H) := rfl

theorem smul_one_coset (g : G) : g • ((1 : G) : G ⧸ H) = g := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

theorem coset_fix {g : G} (hg : g ∈ H) : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  rw [smul_one_coset, QuotientGroup.eq]; simpa using hg

theorem ev0_mem (a : Act G M) {f : (G ⧸ H) → M} (hf : f ∈ (a.diag _).inv) :
    ev0 H M f ∈ a.fix H := fun g hg => by
  conv_rhs => rw [← hf g trivial]
  rw [ev0_app, ev0_app, Act.diag_app, coset_fix H (inv_mem hg)]

theorem perm_app (a : Act G M) {f : (G ⧸ H) → M} (hf : f ∈ (a.diag _).inv) (g : G) :
    f g = a g (ev0 H M f) := by
  conv_lhs => rw [← hf g trivial]
  rw [Act.diag_app, ← smul_one_coset, inv_smul_smul]; rfl

theorem ev0_inj (a : Act G M) {f : (G ⧸ H) → M} (hf : f ∈ (a.diag _).inv)
    (e : ev0 H M f = 0) : f = 0 := by
  ext x; induction x using QuotientGroup.induction_on with | H g => rw [perm_app H a hf, e, map_zero]; rfl

/-- The invariant tensor with prescribed value. -/
def ext0 (a : Act G M) (m : M) : (G ⧸ H) → M := fun x => a x.out m

theorem ext0_app (a : Act G M) {m : M} (hm : m ∈ a.fix H) (g : G) : ext0 H a m g = a g m := by
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ H))
  rw [ext0, ← mul_inv_cancel_left (Quotient.out (g : G ⧸ H)) g, Act.mul_app, hm _ this, mul_inv_cancel_left]

theorem ext0_mem (a : Act G M) {m : M} (hm : m ∈ a.fix H) : ext0 H a m ∈ tinv a (perm H) := by
  refine ⟨ten_top _, fun g _ => funext fun x => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H k => rw [Act.diag_app, MulAction.Quotient.smul_coe, smul_eq_mul, ext0_app H a hm,
      ext0_app H a hm, ← Act.mul_app, mul_inv_cancel_left]

theorem ev0_ext0 (a : Act G M) {m : M} (hm : m ∈ a.fix H) : ev0 H M (ext0 H a m) = m := by
  rw [ev0_app, ext0_app H a hm, Act.one_app]

theorem map_ev0 (a : Act G M) : (tinv a (perm H)).map (ev0 H M) = a.fix H := by
  ext m
  exact ⟨fun ⟨f, hf, e⟩ => e ▸ ev0_mem H a hf.2, fun h => ⟨_, ext0_mem H a h, ev0_ext0 H a h⟩⟩

/-- Shapiro's lemma for the class number. -/
theorem Emb.h_perm {a : Act G M} (E : Emb a ι) :
    E.h (perm H) = ((a.fix H).map E.j).relIndex ((fact G ι).fix H) := by
  rw [Emb.h, ← idx_map_of_inj (ev0 H _) (E.lo_le _) fun f hf => ev0_inj H _ hf.2, map_ev0,
    ← map_ev0 H a, Emb.lo, map_map, map_map]
  rfl

end

end OrbitGeom.Tor
