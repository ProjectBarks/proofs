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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CountCover.Mt.Lift
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The product formula for the shifts of conjugation -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.all false

noncomputable section
namespace CountCover.Mt

open DegreeSixKernel KernelCore KernelCore.Ord
open Cov (Shf shf_one dsub inj_dsub shf_of_dsub)
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

theorem nearOn_mono {V : Finset Place} {m n : ℕ} (h : m ≤ n) {g : Z.G} (hg : Z.NearOn V n g) :
    Z.NearOn V m g := fun v hv => Ksub_anti h (hg v hv)

/-- A uniform version of `SemiAbOn`: one depth kills every character. This follows from the
Baire category theorem in the compact group of all characters. -/
theorem semiAb_unif (hS : SemiAbOn Z) {V : Finset Place} (hV : ∀ v, Z.An v → v ∈ V)
    (m : ℕ) (hq : q.Prime) : ∃ n : ℕ, m ≤ n ∧ ∀ φ : Z.G → ZMod q,
      (∀ g h, Z.NearOn V m g → Z.NearOn V m h → φ (g * h) = φ g + φ h) →
      ∀ g, Z.NearOn V n g → φ g = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let Φ : AddSubgroup (Z.G → ZMod q) :=
    { carrier := {φ | ∀ g h, Z.NearOn V m g → Z.NearOn V m h → φ (g * h) = φ g + φ h}
      zero_mem' := fun _ _ _ _ => (add_zero _).symm
      add_mem' := fun ha hb g h hg hh => by
        simp only [Pi.add_apply, ha g h hg hh, hb g h hg hh]; abel
      neg_mem' := fun ha g h hg hh => by
        simp only [Pi.neg_apply, ha g h hg hh]; abel }
  have hΦ : IsClosed (Φ : Set (Z.G → ZMod q)) := by
    change IsClosed {φ : Z.G → ZMod q | ∀ g h, Z.NearOn V m g → Z.NearOn V m h →
      φ (g * h) = φ g + φ h}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply _)
        ((continuous_apply g).add (continuous_apply h))
  have : CompactSpace Φ := isCompact_iff_compactSpace.1 hΦ.isCompact
  let K : ℕ → AddSubgroup Φ := fun n =>
    { carrier := {φ | ∀ g, Z.NearOn V n g → φ.1 g = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb g hg => by
        change _ + _ = (0 : ZMod q); rw [ha g hg, hb g hg, add_zero]
      neg_mem' := fun ha g hg => by
        change -_ = (0 : ZMod q); rw [ha g hg, neg_zero] }
  have hK : ∀ n, IsClosed (K n : Set Φ) := fun n => by
    change IsClosed {φ : Φ | ∀ g, Z.NearOn V n g → φ.1 g = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply g).comp continuous_subtype_val) continuous_const
  obtain ⟨n, φ₀, h₀⟩ := nonempty_interior_of_iUnion_of_closed hK
    (Set.eq_univ_of_forall fun φ => Set.mem_iUnion.2 (hS V hV m q hq φ.1 φ.2))
  have hO : IsOpen (K n : Set Φ) := (K n).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)
  have : Finite (Φ ⧸ K n) := AddSubgroup.quotient_finite_of_isOpen _ hO
  choose N hN using fun c : Φ ⧸ K n => hS V hV m q hq c.out.1 c.out.2
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨max m (max n M), le_max_left _ _, fun φ hφ g hg => ?_⟩
  have hg := nearOn_mono (le_max_right _ _) hg
  let c : Φ ⧸ K n := (⟨φ, hφ⟩ : Φ)
  have h1 : φ g - c.out.1 g = 0 := by
    have := (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' c)) g
      (nearOn_mono (le_max_left _ _) hg)
    change -c.out.1 g + φ g = 0 at this
    rw [sub_eq_neg_add]; exact this
  rw [sub_eq_zero.1 h1]
  exact hN c g (nearOn_mono ((hM ⟨c, rfl⟩).trans (le_max_right _ _)) hg)

namespace Gl.LSec

variable {E : Type} [Group E] {P : Gl X q E} {V : Finset Place} (L : P.LSec V)
  [NeZero q] (hL : LocalApi Z) (hA : X.Api)

theorem df_mul {d : ℕ} (hK : ∀ g, Z.NearOn V d g → ∀ v ∈ V, Z.toLoc v g ∈ P.Kl v)
    (g h : Z.G) (hg : Z.NearOn V d g) (hh : Z.NearOn V d h) :
    L.df hL hA (g * h) = L.df hL hA g + L.df hL hA h := by
  obtain ⟨e, he, e1⟩ := L.exists_all hL hA (hK g hg)
  obtain ⟨f, hf, e2⟩ := L.exists_all hL hA (hK h hh)
  have hgh : ∀ v ∈ V, Z.toLoc v (g * h) ∈ P.Kl v := fun v hv => by
    rw [map_mul]; exact mul_mem (hK g hg v hv) (hK h hh v hv)
  have e3 : P.cov.θ (e * f) = X.θ (X.ι (g * h)) := by simp [e1, e2]
  refine L.df_eq hL hA hgh (mul_mem he hf) e3 ?_
  rw [map_mul, L.df_spec hL hA (hK g hg) he e1, L.df_spec hL hA (hK h hh) hf e2, mul_assoc,
    P.cov.mul_ι, P.cov.ι_ι]

end Gl.LSec

namespace PQ

variable (P : PQ X q)

/-- A common bound for the depths of `lev` on `V`. -/
def dep (V : Finset Place) : ℕ := V.sup fun v => ordN v P.lev

theorem mem_Kl_of_dep {V : Finset Place} {g : Z.G} (hg : Z.NearOn V (P.dep V) g) {v : Place}
    (hv : v ∈ V) : Z.toLoc v g ∈ P.Kl v :=
  Ksub_anti (Finset.le_sup (f := fun v => ordN v P.lev) hv) (hg v hv)

/-- The gluing data of the difference cover, with trivial levels on `T`. -/
abbrev dG (α : Z.Dˣ) (T : Finset Place) (hα : ∀ v ∉ T, OU α v) :
    Gl X q (P.cov.Diff (cja X α)) where
  cov := P.dc α
  σ := dsub P.cov (cja X α) P.σ
  inj_σ := inj_dsub P.inj_σ
  Kl v := if v ∈ T then ⊥ else P.Kl v
  exists_σ a ha := by
    have h1 : a ∈ X.Kn P.lev := fun v => by
      have := ha v
      split_ifs at this
      · rw [Subgroup.mem_bot.1 this]; exact one_mem (P.Kl v)
      · exact this
    have h2 : cja X α a ∈ X.Kn P.lev := fun v => by
      have := ha v
      rw [comp_cja]
      split_ifs at this with hv
      · rw [Subgroup.mem_bot.1 this, map_one]; exact one_mem (P.Kl v)
      · exact (hα v hv).cjv this
    obtain ⟨e, he, e1⟩ := P.exists_σ h1
    obtain ⟨f, hf, e2⟩ := P.exists_σ h2
    exact ⟨Cov.cls e f (by rw [e1, e2]), ⟨e, he, f, hf, _, rfl⟩, e1⟩
  gl := P.dgl α
  θ_gl := P.θ_dgl α

variable [NeZero q] (hL : LocalApi Z) (hA : X.Api)

theorem shf_hd {α : Z.Dˣ} {T V : Finset Place} {hα : ∀ v ∉ T, OU α v}
    (L : (P.dG α T hα).LSec V) {a : X.A} (c : Place → ZMod q) (U : Finset Place)
    (hU : ∀ v ∈ U, Shf (L.s v (X.comp v a)) (c v)) : Shf (L.hd hL hA U a) (∑ v ∈ U, c v) := by
  induction U using Finset.induction_on with
  | empty => rw [L.hd_empty, Finset.sum_empty]; exact shf_one
  | insert v U hv ih =>
    rw [L.hd_insert hL hA hv, Finset.sum_insert hv]
    exact (hU v (Finset.mem_insert_self _ _)).mul (ih fun w hw => hU w (Finset.mem_insert_of_mem hw))

/-- **The product formula for shifts.** -/
theorem sum_shf (hL : LocalApi Z) (hA : X.Api) {V : Finset Place} {m : ℕ} 
    (hm : P.dep V ≤ m)
    (hunif : ∀ φ : Z.G → ZMod q,
      (∀ g h, Z.NearOn V (P.dep V) g → Z.NearOn V (P.dep V) h → φ (g * h) = φ g + φ h) →
      ∀ g, Z.NearOn V m g → φ g = 0)
    (α : Z.Dˣ) (T : Finset Place) (hT : ∀ v ∈ T, v ∉ V ∧ ¬ Z.An v) (hV : ∀ v ∉ T, P.Bad v → v ∈ V) (hα : ∀ v ∉ T, OU α v)
    (g : Z.G) (hfix : cjg α g = g) (hg : Z.NearOn V m g)
    (hgK : ∀ v ∉ T, v ∉ V → Z.toLoc v g ∈ Ksub Z v 0)
    (c : Place → ZMod q)
    (hc : ∀ v ∈ T, ∃ t : Z.Gv v →* P.cov.Diff (cja X α),
      (∀ x, (P.dc α).θ (t x) = X.incl v x) ∧ Shf (t (Z.toLoc v g)) (c v)) :
    ∑ v ∈ T, c v = 0 := by
  have hgood : ∀ v ∉ T, v ∉ V → ¬ P.Bad v := fun v hv' hv h => hv (hV v hv' h)
  have hKl : ∀ v ∉ T, (P.dG α T hα).Kl v = P.Kl v := fun v hv => if_neg hv
  have hKl' : ∀ v ∈ T, (P.dG α T hα).Kl v = ⊥ := fun v hv => if_pos hv
  have key : ∀ v, ∃ s : Z.Gv v →* P.cov.Diff (cja X α), (v ∈ V → ∀ x, s x = 1) ∧
      (v ∉ V → (∀ x, (P.dc α).θ (s x) = X.incl v x) ∧
        ∀ x ∈ (P.dG α T hα).Kl v, s x ∈ dsub P.cov (cja X α) P.σ) ∧
      (v ∈ T → Shf (s (Z.toLoc v g)) (c v)) := fun v => by
    by_cases hv : v ∈ V
    · exact ⟨1, fun _ _ => rfl, fun h => absurd hv h, fun h => absurd hv (hT v h).1⟩
    by_cases hvT : v ∈ T
    · obtain ⟨t, ht, ht'⟩ := hc v hvT
      refine ⟨t, fun h => absurd h hv, fun _ => ⟨ht, fun x hx => ?_⟩, fun _ => ht'⟩
      rw [hKl' v hvT, Subgroup.mem_bot] at hx
      rw [hx, map_one]; exact one_mem _
    obtain ⟨t, ht⟩ := P.exists_dsec α (mdl (not_ram (hgood v hvT hv)))
    refine ⟨t, fun h => absurd h hv, fun _ => ⟨ht, fun x hx => ?_⟩, fun h => absurd h hvT⟩
    rw [hKl v hvT, P.Kl_eq (lev_zero (hgood v hvT hv))] at hx
    exact P.dsec_mem α (mdl (not_ram (hgood v hvT hv))) (lev_zero (hgood v hvT hv)) (q_zero (hgood v hvT hv)) (hα v hvT) ht hx
  choose s hs using key
  let L : (P.dG α T hα).LSec V :=
    ⟨fun v hv => by
      by_cases h : v ∈ T
      exacts [(hT v h).2, not_an (not_ram (hgood v h hv))],
      fun g => ((finite_not_inK g X).union T.finite_toSet).subset fun v hv => by
        by_contra h
        rw [Set.mem_union, not_or] at h
        refine hv.2 ?_
        rw [hKl v h.2, P.Kl_eq (lev_zero (hgood v h.2 hv.1))]
        exact not_not.1 h.1, s,
      fun v hv => ((hs v).2.1 hv).1, fun v hv => (hs v).1 hv, fun v hv => ((hs v).2.1 hv).2⟩
  have hVT : ∀ v ∈ V, v ∉ T := fun v hv h => (hT v h).1 hv
  have hK : ∀ g, Z.NearOn V (P.dep V) g → ∀ v ∈ V, Z.toLoc v g ∈ (P.dG α T hα).Kl v :=
    fun g hg v hv => by rw [hKl v (hVT v hv)]; exact P.mem_Kl_of_dep hg hv
  have h0 := hunif (L.df hL hA) (L.df_mul hL hA hK) g hg
  have hg' := hK g (nearOn_mono hm hg)
  obtain ⟨e, he, e1⟩ := L.exists_glue hL hA (T := T) (a := X.θ (X.ι g)) fun v hv => by
    rw [X.θ_ι]
    by_cases hvV : v ∈ V
    · exact hg' v hvV
    rw [hKl v fun h => hv ⟨h, hvV⟩, P.Kl_eq (lev_zero (hgood v (fun h => hv ⟨h, hvV⟩) hvV))]
    exact hgK v (fun h => hv ⟨h, hvV⟩) hvV
  have e2 := L.df_spec hL hA hg' ⟨T, he⟩ e1
  rw [h0, Cov.ι_zero, one_mul] at e2
  obtain ⟨f, hf, e3⟩ := he
  rw [e1] at e3
  have hsh := P.shf_hd hL hA L c T fun v hv => by rw [X.θ_ι]; exact (hs v).2.2 hv
  have hfixa : cja X α (X.θ (X.ι g)) = X.θ (X.ι g) := by rw [cja_ι, hfix]
  have hff : cja X α ((P.dc α).θ f) = (P.dc α).θ f := X.ext _ _ fun v => by
    rw [comp_cja]
    by_cases hv : v ∈ T
    · have : X.comp v ((P.dc α).θ f) = 1 := (hf.2 v).2 hv (hT v hv).1
      rw [this, map_one]
    · have : X.comp v ((P.dc α).θ e) = X.comp v ((P.dc α).θ f) := L.comp_tail hL hA
        (e := e) (by rw [e1]; exact e3) hv
      rw [← this, show (P.dc α).θ e = _ from e1, ← comp_cja, hfixa]
  have := hsh.mul (shf_of_dsub P.inj_σ hf.1 hff)
  rw [add_zero, ← e3, ← e2] at this
  exact this.eq (P.shf_dgl α hfix)

end PQ

end CountCover.Mt

end
end
