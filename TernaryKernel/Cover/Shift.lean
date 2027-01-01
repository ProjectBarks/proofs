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

public import TernaryKernel.Cover.Decomp

/-!
# The product formula for the shifts
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open Full Full.Group QInputs QMetaplectic NumberField IsDedekindDomain
open Full.Algebra (qinv mul_qinv qinv_mul nrd_qinv val_emb finite_norm_ne_one norm_emb_eq_one_iff)

namespace HQm

noncomputable section

open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

variable {α : Z.D} (hα : nrd α ≠ 0)

namespace HDec

variable {P : HQ X q} (D : HDec P)

/-- The local shift on global elements. -/
def sh (v : Place Z.k) (α : Z.D) (g : Z.G) : ZMod q := D.lsh v (Z.loc v α) (Z.toLoc v g)

/-- The sum of the local shifts. -/
def ssum (g : Z.G) : ZMod q := ∑ v ∈ usupp hα ∪ supp g, D.sh v α g

variable {D}

theorem sh_eq_zero {v : Place Z.k} {g : Z.G} (hv : v ∉ usupp hα)
    (hg : Z.InK v 0 (Z.toLoc v g)) : D.sh v α g = 0 := by
  by_cases h : D.Ok v
  · rw [sh, D.lsh_of h]
    exact (D.dat h).shift_unit _ _ (of_notMem_usupp hα hv).1 (of_notMem_usupp hα hv).2 hg
  · exact dite_eq_right h

theorem ssum_eq {T : Finset (Place Z.k)} {g : Z.G} (hT : ∀ v ∉ T, D.sh v α g = 0) :
    D.ssum hα g = ∑ v ∈ T, D.sh v α g := by
  have h1 : ∀ v ∉ usupp hα ∪ supp g, D.sh v α g = 0 := fun v hv =>
    sh_eq_zero hα (fun h => hv (Finset.mem_union_left _ h))
      (inK_of_notMem_supp fun h => hv (Finset.mem_union_right _ h))
  rw [ssum, Finset.sum_subset (Finset.subset_union_left (s₂ := T)) fun v _ hv => h1 v hv,
    Finset.sum_subset (Finset.subset_union_right (s₁ := usupp hα ∪ supp g))
      fun v _ hv => hT v hv]

theorem sh_coc (v : Place Z.k) (g h : Z.G) :
    D.coc v (cj α hα g) (cj α hα h) + D.sh v α g + D.sh v α h =
      D.coc v g h + D.sh v α (g * h) := by
  by_cases hv : D.Ok v
  · simp only [coc, sh, D.lc_of hv, D.lsh_of hv, map_mul]
    exact (D.dat hv).shift_coc _ _ _ _ _ (nrd_loc_ne hα v) (isConj_loc (isConj_cj hα g) v)
      (isConj_loc (isConj_cj hα h) v)
  · simp [coc, sh, lc, lsh, hv]

/-- The defect of conjugation by `α`. -/
def ψ (D : HDec P) (g : Z.G) : ZMod q := D.δ (cj α hα g) - D.δ g - D.ssum hα g

/-- The defect of conjugation by `α` is additive. -/
theorem ψ_mul (hα' : ∀ v ∈ D.B, Z.loc v α ∈ Z.Ocomp v ∧ Z.loc v (qinv α) ∈ Z.Ocomp v)
    {g h : Z.G} (hg : DeepOn Z D.B D.m g) (hh : DeepOn Z D.B D.m h) :
    D.ψ hα (g * h) = D.ψ hα g + D.ψ hα h := by
  let T := usupp hα ∪ supp g ∪ supp h ∪ supp (cj α hα g) ∪ supp (cj α hα h)
  have hT : ∀ v ∉ T, v ∉ usupp hα ∧ Z.InK v 0 (Z.toLoc v g) ∧ Z.InK v 0 (Z.toLoc v h) ∧
      Z.InK v 0 (Z.toLoc v (cj α hα g)) ∧ Z.InK v 0 (Z.toLoc v (cj α hα h)) := fun v hv => by
    simp only [T, Finset.mem_union, not_or] at hv
    exact ⟨hv.1.1.1.1, inK_of_notMem_supp hv.1.1.1.2, inK_of_notMem_supp hv.1.1.2,
      inK_of_notMem_supp hv.1.2, inK_of_notMem_supp hv.2⟩
  have d2 : ∀ x, DeepOn Z D.B D.m x → DeepOn Z D.B D.m (cj α hα x) :=
    fun x hx v hv => cj_deep hα (hα' v hv).1 (hα' v hv).2 (hx v hv)
  simp only [ψ]
  rw [map_mul, δ_mul (T := T) hg hh fun v _ hv => ⟨(hT v hv).2.1, (hT v hv).2.2.1⟩,
    δ_mul (T := T) (d2 g hg) (d2 h hh) fun v _ hv => (hT v hv).2.2.2,
    ssum_eq hα (T := T) (g := g) fun v hv => sh_eq_zero hα (hT v hv).1 (hT v hv).2.1,
    ssum_eq hα (T := T) (g := h) fun v hv => sh_eq_zero hα (hT v hv).1 (hT v hv).2.2.1,
    ssum_eq hα (T := T) (g := g * h) fun v hv => sh_eq_zero hα (hT v hv).1 (mem_Kloc.1 (by
      rw [map_mul]
      exact mul_mem (mem_Kloc.2 (hT v hv).2.1) (mem_Kloc.2 (hT v hv).2.2.1)))]
  have := Finset.sum_congr (s₁ := T) rfl fun v _ => sh_coc (D := D) hα v g h
  simp only [Finset.sum_add_distrib] at this
  linear_combination this

/-- **Product formula for the shifts.** Let `α` be a unit of the local orders on `B`. For
`g` commuting with `α` and close to `1` on `B`, the local shifts sum to zero. The depth
does not depend on `α`. -/
theorem exists_sum_sh (hS : SemiAb Z) : ∃ n : ℕ, ∀ (α : Z.D) (_hα : nrd α ≠ 0),
    (∀ v ∈ D.B, Z.loc v α ∈ Z.Ocomp v ∧ Z.loc v (qinv α) ∈ Z.Ocomp v) →
    ∀ g : Z.G, DeepOn Z D.B n g → g.val * α = α * g.val →
    ∀ T : Finset (Place Z.k), (∀ v ∉ T, D.sh v α g = 0) → ∑ v ∈ T, D.sh v α g = 0 := by
  obtain ⟨n, hn⟩ := semiAb_unif hS D.ram D.m P.prime
  refine ⟨n, fun α hα hα' g hg hc T hT => ?_⟩
  have := hn _ (fun _ _ => ψ_mul (D := D) hα hα') g hg
  simp only [ψ, cj_of_comm hα hc, sub_self, zero_sub, neg_eq_zero] at this
  rwa [← ssum_eq hα hT]

end HDec

end

end HQm
