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

public import SuperApproximation.Escape.Reduce

/-!
# Escape from stabilizers of subspaces

The Plücker embedding reduces escape from cosets of stabilizers of non-invariant subspaces
to escape on lines of exterior powers.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Module Finset Expansion exteriorPower

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Plucker
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {Ω : Finset G} {R : Rigid G} (ρ : G →* Module.End ℚ V)

/-- The exterior power of a representation. -/
def extRep (k : ℕ) : G →* Module.End ℚ (⋀[ℚ]^k V) where
  toFun g := exteriorPower.map k (ρ g)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp _ _

theorem extRep_apply {k : ℕ} (g : G) (w : Fin k → V) :
    extRep ρ k g (ιMulti ℚ k w) = ιMulti ℚ k fun i => ρ g (w i) :=
  exteriorPower.map_apply_ιMulti _ _

variable {ρ}

theorem prep_extRep (hP : R.PRep ρ) (k : ℕ) : R.PRep (extRep ρ k) := fun v => by
  have hv : v ∈ Submodule.span ℚ (Set.range (ιMulti ℚ k (M := V))) := by
    rw [ιMulti_span]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, rfl⟩ := hv
    let b := Module.finBasis ℚ V
    refine (pf_sum univ fun r : Fin k → Fin (finrank ℚ V) =>
      pf_smul (f := ∏ i, fun g => b.repr (ρ g (w i)) (r i))
        (prod_mem fun i _ => hP (w i) (b.coord (r i))) (ιMulti ℚ k fun i => b (r i))).congr
      fun g => ?_
    rw [extRep_apply]
    conv_rhs => rw [show (fun i => ρ g (w i)) = fun i => ∑ j, b.repr (ρ g (w i)) j • b j from
      funext fun i => (b.sum_repr _).symm]
    rw [show ιMulti ℚ k (fun i => ∑ j, b.repr (ρ g (w i)) j • b j) = _ from
      (ιMulti ℚ k (M := V)).toMultilinearMap.map_sum fun i j => b.repr (ρ g (w i)) j • b j]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.prod_apply]
    exact ((ιMulti ℚ k (M := V)).map_smul_univ _ _).symm
  | zero => exact (Rigid.PF.const 0).congr fun g => (map_zero _).symm
  | add v v' _ _ h h' => exact (h.add h').congr fun g => (map_add _ _ _).symm
  | smul c v _ h => exact (h.map (c • LinearMap.id)).congr fun g => (map_smul (extRep ρ k g) c v).symm

variable {W : Submodule ℚ V} {k : ℕ} (b : Basis (Fin k) ℚ W)

/-- The Plücker vector of a basis of a subspace. -/
def plk : ⋀[ℚ]^k V := ιMulti ℚ k fun i => (b i : V)

theorem plk_ne_zero : plk b ≠ 0 := fun h => by
  have := congrArg (alternatingMapToDual ℚ V k fun j => b.coord j ∘ₗ retr W) h
  rw [plk, alternatingMapToDual_apply_ιMulti, map_zero] at this
  have hr : ∀ w : W, retr W w = w := fun w => Subtype.ext (retr_apply W w.2)
  have e : (Matrix.of fun i j => (b.coord j ∘ₗ retr W) (b i)) = (1 : Matrix (Fin k) (Fin k) ℚ) := by
    ext i j
    simp [hr, Matrix.one_apply, Finsupp.single_apply]
  rw [e, Matrix.det_one] at this
  exact one_ne_zero this

theorem plk_smul {f : Module.End ℚ V} (hf : ∀ w ∈ W, f w ∈ W) :
    ιMulti ℚ k (fun i => f (b i)) = b.det (fun i => ⟨f (b i), hf _ (b i).2⟩) • plk b := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
  intro l
  let A := (l ∘ₗ exteriorPower.map k W.subtype).compAlternatingMap (ιMulti ℚ k)
  have hA : ∀ w : Fin k → W, A w = l (ιMulti ℚ k fun i => (w i : V)) := fun w => by
    simp [A, Function.comp_def]
  have := congrArg (fun A' => A' fun i => (⟨f (b i), hf _ (b i).2⟩ : W)) (A.eq_smul_basis_det b)
  simp only [hA, _root_.smul_apply, smul_eq_mul] at this
  rw [map_sub, map_smul, this, plk, smul_eq_mul, mul_comm, sub_self]

theorem le_of_plk {f : Module.End ℚ V} (h : ιMulti ℚ k (fun i => f (b i)) = plk b) :
    ∀ w ∈ W, f w ∈ W := by
  have key : ∀ i, f (b i) ∈ W := fun i => by
    by_contra hi
    obtain ⟨l, hl, hlW⟩ := Submodule.exists_le_ker_of_notMem hi
    let T : Module.End ℚ V := LinearMap.id - ((l (f (b i)))⁻¹ • l).smulRight (f (b i))
    have hT : ∀ w ∈ W, T w = w := fun w hw => by
      simp [T, LinearMap.mem_ker.1 (hlW hw)]
    have hT0 : T (f (b i)) = 0 := by simp [T, hl]
    have := congrArg (exteriorPower.map k T) h
    rw [plk, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      (ιMulti ℚ k).map_coord_zero (m := T ∘ fun i => f (b i)) i hT0] at this
    exact plk_ne_zero b (by
      rw [plk]; convert this.symm using 2; ext j; exact (hT _ (b j).2).symm)
  have : Submodule.span ℚ (Set.range b) ≤ (W.comap f).comap W.subtype :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact key i)
  rw [b.span_eq] at this
  exact fun w hw => this (Submodule.mem_top (x := ⟨w, hw⟩))

/-- Escape from stabilizers of subspaces of a fixed dimension. -/
theorem escapes_sub_dim (hΩ : GenSet Ω) (hP : R.PRep ρ) (k : ℕ) :
    ∃ c > 0, ∀ W : Submodule ℚ V, finrank ℚ W = k → (∃ g, W.map (ρ g) ≠ W) → ∀ x : G,
      Escapes Ω c fun g => W.map (ρ g) = W.map (ρ x) := by
  obtain ⟨c, hc, H⟩ := escapes_lines hΩ (prep_extRep hP k)
  refine ⟨c, hc, fun W hk ⟨g₀, hg₀⟩ x => ?_⟩
  let b := finBasisOfFinrankEq ℚ W hk
  have hstab : ∀ g, W.map (ρ g) = W → ∀ w ∈ W, ρ g w ∈ W := fun g h w hw => h ▸ ⟨w, hw, rfl⟩
  have hnf : ∃ g, extRep ρ k g (plk b) ≠ plk b := by
    by_contra hne; push Not at hne
    have hle : ∀ g, W.map (ρ g) ≤ W := fun g => by
      rintro _ ⟨w, hw, rfl⟩
      exact le_of_plk b ((extRep_apply ρ g _).symm.trans (hne g)) w hw
    exact hg₀ (le_antisymm (hle g₀) fun w hw => (mem_map_rep ρ g₀ W w).2
      (hle _ ⟨w, hw, rfl⟩))
  refine (H _ hnf x).mono le_rfl fun g hg => ?_
  have h1 : W.map (ρ (x⁻¹ * g)) = W := by
    ext w
    have := mem_map_rep ρ x W (ρ x w)
    rw [rep_inv_apply, ← hg, mem_map_rep] at this
    rw [mem_map_rep, ← this, ← rep_mul_apply]; simp
  refine ⟨b.det fun i => ⟨ρ (x⁻¹ * g) (b i), hstab _ h1 _ (b i).2⟩, ?_⟩
  rw [← map_smul, ← plk_smul b (hstab _ h1), ← extRep_apply, ← rep_mul_apply,
    mul_inv_cancel_left, plk, extRep_apply]

/-- **Escape from stabilizers of subspaces.** -/
theorem escapes_sub (hΩ : GenSet Ω) (hP : R.PRep ρ) :
    ∃ c > 0, ∀ W : Submodule ℚ V, (∃ g, W.map (ρ g) ≠ W) → ∀ x : G,
      Escapes Ω c fun g => W.map (ρ g) = W.map (ρ x) := by
  obtain ⟨c, hc, H⟩ := exists_common_rate (range (finrank ℚ V + 1))
    (P := fun k c => ∀ W : Submodule ℚ V, finrank ℚ W = k → (∃ g, W.map (ρ g) ≠ W) →
      ∀ x : G, Escapes Ω c fun g => W.map (ρ g) = W.map (ρ x))
    (fun k c c' h H W hk hW x => (H W hk hW x).mono h fun _ => id)
    fun k _ => escapes_sub_dim hΩ hP k
  exact ⟨c, hc, fun W => H _ (mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_le W))) W rfl⟩

end Plucker

open Shared SuperApproximation

/-- The representation attached to a homomorphism to `GL_r(ℚ)`. -/
def glRep {G : Type*} [Group G] {r : ℕ} (ρ : G →* GL (Fin r) ℚ) :
    G →* Module.End ℚ (Fin r → ℚ) :=
  (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin r)).toMonoidHom.comp ((Units.coeHom _).comp ρ)

end

end Calculus.Esc

namespace Calculus

open Shared SuperApproximation Expansion Calculus.Esc

/-- Uniform exponential escape from points and from cosets of stabilizers of non-invariant
subspaces. -/
theorem escape (hZ : ZariskiC) : EscapeC := by
  intro d r Ω ρ hs hc
  by_cases hne : Ω.Nonempty
  swap
  · have h1 : ∀ g : gen Ω, g = 1 := fun ⟨g, hg⟩ => Subtype.ext (by
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      change g ∈ Subgroup.closure _ at hg
      simpa using hg)
    refine ⟨1, one_pos, fun n _ => ⟨fun h => absurd ?_ h, fun W ⟨g, hg⟩ => absurd ?_ hg⟩⟩
    · rw [eq_bot_iff]; rintro _ ⟨g, rfl⟩; rw [h1 g, map_one]; exact one_mem _
    · rw [h1 g, map_one, actSub, Units.val_one, Matrix.toLin'_one, Submodule.map_id]
  have hΩ : GenSet (Shared.gens Ω) := by
    refine ⟨?_, inv_mem_gens hs, ?_⟩
    · obtain ⟨g, hg⟩ := hne; exact ⟨⟨g, Subgroup.subset_closure hg⟩, mem_gens.2 hg⟩
    · have : ((Shared.gens Ω : Finset (gen Ω)) : Set (gen Ω)) = Subtype.val ⁻¹' (Ω : Set _) := by
        ext g; exact mem_gens
      rw [this]; exact Subgroup.closure_closure_coe_preimage
  let R := rigidOf ρ hZ hc
  have hP : R.PRep (glRep ρ) := fun v => pf_pi fun i => by
    have : (fun g => glRep ρ g v i) =
        ∑ j, v j • fun g => (ρ g : Matrix (Fin r) (Fin r) ℚ) i j := by
      funext g
      change (ρ g : Matrix (Fin r) (Fin r) ℚ).mulVec v i = _
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [this]
    exact sum_mem fun j _ => Subalgebra.smul_mem _ (R.lift_mem (entry_mem ρ hZ hc i j)) _
  obtain ⟨c, hc1, H⟩ := escapes_sub hΩ hP
  obtain ⟨c', hc2, H'⟩ := escapes_lines hΩ hP
  refine ⟨min c c', lt_min hc1 hc2, fun n hn => ⟨fun hr x => ?_, fun W hW x => ?_⟩⟩
  · rw [walk_eq_pr]
    have : ∃ v, ∃ g, glRep ρ g v ≠ v := by
      by_contra h; push Not at h
      refine hr (eq_bot_iff.2 ?_)
      rintro _ ⟨g, rfl⟩
      exact Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => by
        rw [Units.val_one, Matrix.toLin'_one]; exact h v g))
    obtain ⟨v, hv⟩ := this
    by_cases hx : ∃ y, ρ y = x
    · obtain ⟨y, rfl⟩ := hx
      exact (H' v hv y).mono (min_le_right _ _) (fun g hg => ⟨1, by
        rw [one_smul]; exact congrArg (fun A : GL (Fin r) ℚ => A.1.mulVec v) hg⟩) n hn
    · exact escapes_false _ _ (fun g hg => hx ⟨g, hg⟩) n hn
  · rw [walk_eq_pr]
    exact (H W hW x).mono (min_le_left _ _) (fun _ => id) n hn

end Calculus
