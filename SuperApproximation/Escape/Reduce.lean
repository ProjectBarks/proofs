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

public import SuperApproximation.Expansion.Shrink
public import SuperApproximation.Escape.Local

/-!
# Escape on lines of an arbitrary rational representation

Induction along a composition series reduces escape on the lines of a finite-dimensional
rational representation with polynomial coefficients to escape for cocycles with values in
its nontrivial irreducible factors.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Module Finset Expansion

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {Ω : Finset G} {R : Rigid G} (ρ : G →* Module.End ℚ V)

/-- Vectors whose displacements lie in `M`. -/
def Disp (M : Submodule ℚ V) (v : V) : Prop := ∀ g, ρ g v - v ∈ M

/-- Non-fixed vectors with displacements in `M` escape. -/
def Good (Ω : Finset G) (M : Submodule ℚ V) (c : ℝ) : Prop :=
  ∀ v, Disp ρ M v → (∃ g, ρ g v ≠ v) → ∀ x : G,
    Escapes Ω c fun g => ∃ a : ℚ, ρ g v = a • ρ x v

/-- The quotient of `M` by `M'` in coordinates. -/
structure Factor (M M' : Submodule ℚ V) where
  m : ℕ
  τ : G →* Module.End ℚ (Fin m → ℚ)
  q : V →ₗ[ℚ] (Fin m → ℚ)
  ker : ∀ w ∈ M, q w = 0 ↔ w ∈ M'
  surj : ∀ y, ∃ w ∈ M, q w = y
  equi : ∀ g, ∀ w ∈ M, q (ρ g w) = τ g (q w)

theorem nonempty_factor {M M' : Submodule ℚ V} (hM : Inv ρ M) (hM' : Inv ρ M') :
    Nonempty (Factor ρ M M') := by
  let U : Submodule ℚ M := M'.comap M.subtype
  have hU : ∀ g, U ≤ U.comap (subRep ρ M hM g) := fun g w hw => hM' g w hw
  let σ : G →* Module.End ℚ (M ⧸ U) :=
    { toFun := fun g => U.mapQ U (subRep ρ M hM g) (hU g)
      map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun w =>
        congrArg U.mkQ (rep_one_apply _ w))
      map_mul' := fun g h => Submodule.linearMap_qext _ (LinearMap.ext fun w =>
        congrArg U.mkQ (rep_mul_apply _ g h w)) }
  let E := (Module.finBasis ℚ (M ⧸ U)).equivFun
  have hr : ∀ w : M, retr M w = w := fun w => Subtype.ext (retr_apply M w.2)
  refine ⟨⟨_, conjRep σ E, E.toLinearMap ∘ₗ U.mkQ ∘ₗ retr M, fun w hw => ?_, fun y => ?_,
    fun g w hw => ?_⟩⟩
  · change E (U.mkQ (retr M (⟨w, hw⟩ : M))) = 0 ↔ _
    rw [hr, E.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
  · obtain ⟨w, hw⟩ := U.mkQ_surjective (E.symm y)
    refine ⟨w, w.2, ?_⟩
    change E (U.mkQ (retr M w)) = y
    rw [hr, hw, E.apply_symm_apply]
  · change E (U.mkQ (retr M (subRep ρ M hM g ⟨w, hw⟩ : M))) =
      E (σ g (E.symm (E (U.mkQ (retr M (⟨w, hw⟩ : M))))))
    rw [hr, hr, E.symm_apply_apply]; rfl

variable {ρ}

theorem Factor.irred {M M' : Submodule ℚ V} (F : Factor ρ M M') (hM : Inv ρ M) (hlt : M' < M)
    (hmax : ∀ U, Inv ρ U → M' ≤ U → U ≤ M → U = M' ∨ U = M) : Irred F.τ := by
  constructor
  · obtain ⟨w, hw, hw'⟩ := IsConcreteLE.exists_of_lt hlt
    exact ⟨⟨F.q w, 0, fun h => hw' ((F.ker w hw).1 h)⟩⟩
  intro W hW
  let U := M ⊓ W.comap F.q
  have hU : Inv ρ U := fun g w hw => ⟨hM g w hw.1, show F.q _ ∈ W by
    rw [F.equi g w hw.1]; exact hW g _ hw.2⟩
  have hle : M' ≤ U := fun w hw => ⟨hlt.le hw, show F.q w ∈ W by
    rw [(F.ker w (hlt.le hw)).2 hw]; exact W.zero_mem⟩
  rcases hmax U hU hle inf_le_left with h | h
  · left; rw [eq_bot_iff]; intro y hy
    obtain ⟨w, hw, rfl⟩ := F.surj y
    exact (F.ker w hw).2 (h ▸ (show w ∈ U from ⟨hw, hy⟩))
  · right; rw [eq_top_iff]; intro y _
    obtain ⟨w, hw, rfl⟩ := F.surj y
    exact (h.symm ▸ hw : w ∈ U).2

theorem Factor.prep {M M' : Submodule ℚ V} (F : Factor ρ M M') (hP : R.PRep ρ) :
    R.PRep F.τ := fun y => by
  obtain ⟨w, hw, rfl⟩ := F.surj y
  exact ((hP w).map F.q).congr fun g => F.equi g w hw

/-- The cocycle attached to a vector with displacements in `M`. -/
def Factor.coc {M M' : Submodule ℚ V} (F : Factor ρ M M') (v : V) (g : G) : Fin F.m → ℚ :=
  F.q (ρ g v - v)

theorem Factor.isCoc {M M' : Submodule ℚ V} (F : Factor ρ M M') {v : V} (hv : Disp ρ M v) :
    IsCoc F.τ (F.coc v) := fun g h => by
  rw [coc, coc, coc, ← F.equi g _ (hv h), ← map_add]
  congr 1
  rw [map_sub, rep_mul_apply]; abel

theorem Factor.coc_act {M M' : Submodule ℚ V} (F : Factor ρ M M') (v : V) (g h : G) :
    F.coc v (h * g) - F.coc v g = F.coc (ρ g v) h := by
  rw [coc, coc, coc, ← map_sub, rep_mul_apply, sub_sub_sub_cancel_right]

theorem Factor.disp_of_coc {M M' : Submodule ℚ V} (F : Factor ρ M M') {v : V}
    (hv : Disp ρ M v) (h : F.coc v = 0) : Disp ρ M' v := fun g =>
  (F.ker _ (hv g)).1 (congrFun h g)

theorem exists_good (hΩ : GenSet Ω) (hP : R.PRep ρ) (M : Submodule ℚ V) (hM : Inv ρ M) :
    ∃ c > 0, Good ρ Ω M c := by
  induction M using WellFoundedLT.induction with
  | ind M ih =>
  by_cases hM0 : M = ⊥
  · subst hM0
    exact ⟨1, one_pos, fun v hv ⟨g, hg⟩ _ => absurd (sub_eq_zero.1 (hv g)) hg⟩
  obtain ⟨M', ⟨hlt, hM'⟩, hmax⟩ := exists_max_sub (P := fun U => U < M ∧ Inv ρ U)
    ⟨⊥, bot_lt_iff_ne_bot.2 hM0, fun g x hx => by
      rw [(Submodule.mem_bot ℚ).1 hx, map_zero]; exact zero_mem _⟩
  obtain ⟨c, hc, H⟩ := ih M' hlt hM'
  obtain ⟨F⟩ := nonempty_factor ρ hM hM'
  have hirr := F.irred hM hlt fun U hU h1 h2 => by
    rcases h2.eq_or_lt with h | h
    · exact Or.inr h
    · exact Or.inl (hmax U ⟨h, hU⟩ h1)
  have hpf : ∀ v, R.PF ℚ (F.coc v) := fun v => ((hP v).sub (Rigid.PF.const v)).map F.q
  by_cases hnt : ∃ g, F.τ g ≠ 1
  · obtain ⟨c', hc', H'⟩ := cocEscapes hΩ hirr (F.prep hP) hnt
    refine ⟨min c c', lt_min hc hc', fun v hv hnf x => ?_⟩
    by_cases h0 : F.coc v = 0
    · exact (H v (F.disp_of_coc hv h0) hnf x).mono (min_le_left _ _) fun _ => id
    · refine (H' _ (F.coc (ρ x v)) (F.isCoc hv) (hpf v) h0).mono (min_le_right _ _)
        fun g ⟨a, ha⟩ => ⟨a, fun h => ?_⟩
      rw [F.coc_act, ha, Factor.coc, Factor.coc, map_smul, ← smul_sub, map_smul]
  · push Not at hnt
    refine ⟨c, hc, fun v hv hnf x => H v (F.disp_of_coc hv (funext fun g => ?_)) hnf x⟩
    exact (hpf v).hom_eq_zero (fun g h => by rw [F.isCoc hv, hnt, one_apply_eq_self]) g

/-- **Escape on lines.** In a finite-dimensional rational representation with polynomial
coefficients, the walk escapes exponentially, and uniformly, from the event that a non-fixed
vector is moved to a multiple of a given translate. -/
theorem escapes_lines (hΩ : GenSet Ω) (hP : R.PRep ρ) :
    ∃ c > 0, ∀ v : V, (∃ g, ρ g v ≠ v) → ∀ x : G,
      Escapes Ω c fun g => ∃ a : ℚ, ρ g v = a • ρ x v := by
  obtain ⟨c, hc, H⟩ := exists_good hΩ hP ⊤ fun _ _ _ => trivial
  exact ⟨c, hc, fun v => H v fun _ => trivial⟩

end
end Calculus.Esc
