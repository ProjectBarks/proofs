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

public import TernaryKernel.Quaternion.Group.Setup
public import TernaryKernel.Quaternion.Group.Reduce

/-!
# Passage to larger sets of places
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Full.Group

open NumberField

noncomputable section

theorem aniso_ne_zero {F : Type} [Field F] {a b : F} (h : Aniso a b) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro rfl
    exact one_ne_zero (congrArg QuaternionAlgebra.imI (h ⟨0, 1, 0, 0⟩ (by simp [nrd])))
  · rintro rfl
    exact one_ne_zero (congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩ (by simp [nrd])))

/-- At a split place `G_v ≅ SL₂(k_v)`. -/
theorem nonempty_equiv_SL2 (Q : Alg) {v : Place Q.k} (hv : ¬ Q.Ram v) :
    Nonempty (Q.Gv v ≃* Matrix.SpecialLinearGroup (Fin 2) (Kv v)) := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap Q.k (Kv v)).injective
  obtain ⟨ha, hb⟩ := aniso_ne_zero Q.aniso
  have ha' := (map_ne_zero (algebraMap Q.k (Kv v))).2 ha
  have hb' := (map_ne_zero (algebraMap Q.k (Kv v))).2 hb
  unfold Alg.Ram Aniso at hv
  push Not at hv
  obtain ⟨x, hx, hx0⟩ := hv
  obtain ⟨e⟩ := (Full.Algebra.splits_iff_equiv ha' hb').1
    ((Full.Algebra.splits_iff_isotropic ha' hb').2 ⟨x, hx0, hx⟩)
  exact ⟨Full.Algebra.slEquiv e⟩

/-- At a split place `G_v` has no proper subgroup of finite index. -/
theorem noFiniteIndex_Gv (Q : Alg) {v : Place Q.k} (hv : ¬ Q.Ram v) : NoFiniteIndex (Q.Gv v) := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap Q.k (Kv v)).injective
  obtain ⟨e⟩ := nonempty_equiv_SL2 Q hv
  exact (noFiniteIndex_SL2 (Kv v)).of_surjective e.symm.toMonoidHom e.symm.surjective

variable {Z : Setup}

theorem gammaW_eq (W : Set (Place Z.k)) :
    Z.GammaW W = (sys Z).gamW {v | v.1 ∈ W} (sys Z).one := by
  ext g; simp only [mem_gammaW_out, Sys.mem_gamW, mem_K_one, sys_loc, Set.mem_ofPred_eq]

/-- The congruence subgroup property passes to `S ∪ W` for any set `W` of split places, in
the form for all finite-index subgroups. -/
theorem cspW_full (hs : Approx Z) (hc : Z.CSP) {W : Set (Place Z.k)}
    (hW : ∀ v ∈ W, v ∉ Z.S → ¬ Z.Ram v) (H : Subgroup (Z.GammaW W)) (hH : H.FiniteIndex) :
    ∃ l : Level ((Z.S : Set (Place Z.k)) ∪ W), congW Z.isOrder _ l.1 ≤ H := by
  have h := Sys.cspW_of_csp (approx_iff.2 hs) (csp_iff.2 hc) {v | v.1 ∈ W}
    fun v hv => noFiniteIndex_Gv Z.toAlg (hW v.1 hv v.2)
  obtain ⟨m, hm⟩ := transport_csp (gammaW_eq W).symm
    (fun m g => g ∈ (sys Z).gamW {v | v.1 ∈ W} m) h H hH
  refine ⟨levOut _ m.2.1, fun g hg => hm g fun v hv => ?_⟩
  have := (mem_congW_out (levOut _ m.2.1).2.1).1 hg v hv
  rw [← ordI_eq _ (levOut _ m.2.1).2.1, ordI_levOut _ (not_or.2 ⟨v.2, hv⟩),
    ordI_eq _ m.2.1] at this
  exact mem_K.2 this

theorem cspW_of_csp (hs : Approx Z) (hc : Z.CSP) {W : Set (Place Z.k)}
    (hW : ∀ v ∈ W, v ∉ Z.S → ¬ Z.Ram v) : Z.CSPW W := fun N _ hN => cspW_full hs hc hW N hN

/-- Passing from `S₀` to a larger finite set `S` of split places. -/
theorem csp_of_subset {S₀ S : Finset (Place Z.k)} (hsub : S₀ ⊆ S) (hS : ∀ v ∈ S, ¬ Z.Ram v)
    (hs : Approx (Z.withS S₀)) (hc : (Z.withS S₀).CSP) : (Z.withS S).CSP := by
  have key : ∀ (T : Set (Place Z.k)), T = (S₀ : Set (Place Z.k)) ∪ (S : Set (Place Z.k)) →
      ∀ H : Subgroup (gammaW Z.isOrder T), H.FiniteIndex →
        ∃ l : Level T, congW Z.isOrder T l.1 ≤ H := by
    rintro _ rfl
    exact cspW_full (Z := Z.withS S₀) hs hc fun v hv _ => hS v hv
  exact key _ (Set.union_eq_right.2 (Finset.coe_subset.2 hsub)).symm

theorem reduced_inScope {Q : Alg} {S : Finset (Place Q.k)} (h : Q.Reduced S) : Q.InScope S := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · rcases h2 with h | h | h <;> omega
  · rw [← Finset.card_pos]
    rcases h2 with h | h | h
    · left; omega
    · exact Or.inr h.2.1
    · left; omega

/-- Every admissible set contains a reduced subset. -/
theorem exists_reduced_subset {Q : Alg} {S : Finset (Place Q.k)} (h : Q.InScope S) :
    ∃ S₀ ⊆ S, Q.Reduced S₀ := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [← Finset.card_pos] at h3
  by_cases hr : Q.nInf ≤ 1
  · obtain ⟨S₀, hsub, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 - Q.nInf) (by omega)
    exact ⟨S₀, hsub, fun v hv => h1 v (hsub hv), Or.inl ⟨hr, by omega⟩⟩
  by_cases hR : Q.HasReal
  · exact ⟨∅, Finset.empty_subset _, by simp, Or.inr (Or.inl ⟨by omega, hR, rfl⟩)⟩
  · obtain ⟨S₀, hsub, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := 1)
      (h3.resolve_right hR)
    exact ⟨S₀, hsub, fun v hv => h1 v (hsub hv), Or.inr (Or.inr ⟨by omega, hR, hc⟩)⟩

/-- Passage to larger sets of places, finite-index form. -/
theorem reduction (hs : ∀ S, Z.Reduced S → Approx (Z.withS S))
    (hc : ∀ S, Z.Reduced S → (Z.withS S).CSP) (hZ : Z.InScope Z.S) : Z.CSP := by
  obtain ⟨S₀, hsub, h0⟩ := exists_reduced_subset hZ
  exact csp_of_subset (S := Z.S) hsub hZ.1 (hs S₀ h0) (hc S₀ h0)

/-- Passage to larger sets of places, in terms of congruence kernels. -/
theorem reduction_C (hs : ∀ S, Z.Reduced S → Approx (Z.withS S))
    (hc : ∀ S, Z.Reduced S → ∀ X : Completion (Z.withS S), X.C = ⊥) (hZ : Z.InScope Z.S)
    (X : Completion Z) : X.C = ⊥ :=
  (C_eq_bot_iff X).2 (reduction hs (fun S h => (C_eq_bot_iff _).1 (hc S h (build (hs S h)))) hZ)

end

end Full.Group
