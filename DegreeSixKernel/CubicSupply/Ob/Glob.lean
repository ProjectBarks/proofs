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
public import DegreeSixKernel.CubicSupply.Ob.Gam
public import DegreeSixKernel.KernelCore.AM.Real
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Global targets and their realization -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
  {f : Cub} {V : Finset Place} {k : ℕ}

/-! ## Total classes -/

/-- The total class of a target. -/
def tot (E : Eich I V k) (x : Place → Z.D) : E.Cl := ∏ᶠ v, E.cl v (x v)

theorem fin_cl (E : Eich I V k) {x : Place → Z.D} (hx : Tgt I x) :
    (Function.mulSupport fun v => E.cl v (x v)).Finite :=
  hx.2.subset fun v hv h => hv (by simp only [h, cl_one])

theorem tgt_mul {x y : Place → Z.D} (hx : Tgt I x) (hy : Tgt I y) :
    Tgt I fun v => x v * y v :=
  ⟨fun v => unc_mul (hx.1 v) (hy.1 v), (hx.2.union hy.2).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv (by simp [h])⟩

theorem tgt_inv {x : Place → Z.D} (hx : Tgt I x) : Tgt I fun v => (x v)⁻¹ :=
  ⟨fun v => unc_inv (hx.1 v), by simpa using hx.2⟩

theorem tot_mul (E : Eich I V k) {x y : Place → Z.D} (hx : Tgt I x) (hy : Tgt I y) :
    tot E (fun v => x v * y v) = tot E x * tot E y := by
  rw [tot, tot, tot, ← finprod_mul_distrib (fin_cl E hx) (fin_cl E hy)]
  exact finprod_congr fun v => E.cl_mul v _ _ (hx.1 v) (hy.1 v)

theorem tot_inv (E : Eich I V k) {x : Place → Z.D} (hx : Tgt I x) :
    tot E (fun v => (x v)⁻¹) = (tot E x)⁻¹ := by
  rw [tot, tot, ← finprod_inv_distrib]
  exact finprod_congr fun v => cl_inv E v (hx.1 v)

theorem tot_congr (E : Eich I V k) {x y : Place → Z.D} (hx : Tgt I x) (hy : Tgt I y)
    (c : Place → E.Cl) (h1 : ∀ v ∈ E.Aux, E.cl v (y v) = E.cl v (x v) * c v)
    (h2 : ∀ v ∉ E.Aux, y v = x v) : tot E y = tot E x * ∏ v ∈ E.Aux, c v := by
  classical
  let d : Place → E.Cl := fun v => if v ∈ E.Aux then c v else 1
  have hd : Function.mulSupport d ⊆ E.Aux := fun v hv => by
    by_contra h; exact hv (if_neg h)
  have hc : ∏ v ∈ E.Aux, c v = ∏ᶠ v, d v := by
    rw [finprod_eq_prod_of_mulSupport_subset d hd]
    exact Finset.prod_congr rfl fun v hv => (if_pos hv).symm
  rw [tot, tot, hc,
    ← finprod_mul_distrib (fin_cl E hx) (E.Aux.finite_toSet.subset hd)]
  refine finprod_congr fun v => ?_
  by_cases hv : v ∈ E.Aux
  · simp only [d, if_pos hv]; exact h1 v hv
  · simp only [d, if_neg hv, mul_one, h2 v hv]

/-! ## The base targets -/

/-- A family of local pairs, trivial on `V`. -/
structure Fam (M : QMod I w) (V : Finset Place) (x y : Place → Z.D) : Prop where
  pr : ∀ v, Pr M v (x v) (y v)
  tx : Tgt I x
  ty : Tgt I y
  fix : ∀ v ∈ V, x v = 1 ∧ y v = 1

theorem Pr.compat {M : QMod I w} {x y : Z.D} (h : Pr M v x y) :
    GQ v 0 (nrdQ x / nrdQ y) ∧ GQ v 0 (nrdQ y / nrdQ x) := by
  have h1 := gd_nrd h.g.2.1
  have h2 := h.g.nrd
  rw [map_mul, map_mul, nrdQ_inv, nrdQ_val, mul_one] at h1 h2
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact ⟨by rwa [mul_inv, inv_inv, mul_comm] at h2, h1⟩

theorem Fam.compat {M : QMod I w} {x y : Place → Z.D} (h : Fam M V x y) : Compat V x y :=
  fun v => ⟨fun hv => by rw [(h.fix v hv).1, (h.fix v hv).2], (h.pr v).compat⟩

/-- Base targets of trivial class. -/
theorem exists_fam (Q : QM I w) (E : Eich I V k) (F : Cf f L w) (G : ∀ v ∉ V, GoodPl I v)
    (hV : ∀ v ∈ V, GD v 0 (val Q.M.g) ∧ ∀ z : 𝓞 L, GD v 0 (Q.M.ψ z))
    (H : ∀ v ∈ E.Aux, AR v E.e f) :
    ∃ x y, Fam Q.M V x y ∧ tot E x = 1 ∧ tot E y = 1 := by
  classical
  let C : Place → Z.D → Z.D → Prop := fun v x y => ∀ i i', i < E.e → i' < E.e →
    ∃ x' y', Pr Q.M v x' y' ∧
      E.cl v x' = E.cl v x * E.cn v (E.π v) ^ (i + i') ∧
      E.cl v y' = E.cl v y * (E.cn v (star (E.π v)) ^ i * E.cn v (E.π v) ^ i')
  let T : Set Place := {v | ¬ (GD v 0 (val Q.M.g) ∧ ∀ z : 𝓞 L, GD v 0 (Q.M.ψ z))}
  have hT : T.Finite := ((finite_not_gd (val Q.M.g)).union (finite_not_gd_emb Q.M.ψ)).subset
    fun v hv => not_and_or.1 hv
  have loc : ∀ v, ∃ x y, Pr Q.M v x y ∧ (v ∈ E.Aux → C v x y) ∧
      (v ∉ E.Aux → v ∉ T → x = 1 ∧ y = 1) := fun v => by
    by_cases ha : v ∈ E.Aux
    · obtain ⟨x, y, h, h'⟩ := exists_aux Q E ha (G v (E.aux v ha).1) F (H v ha)
      exact ⟨x, y, h, fun _ => h', fun h => absurd ha h⟩
    by_cases ht : v ∈ T
    · obtain ⟨x, y, h⟩ := Q.exists_pr_good (G v fun hv => ht (hV v hv))
      exact ⟨x, y, h, fun h => absurd h ha, fun _ h => absurd ht h⟩
    · have := not_not.1 ht
      exact ⟨1, 1, pr_one this.1 this.2, fun h => absurd h ha, fun _ _ => ⟨rfl, rfl⟩⟩
  choose x y hp hc h1 using loc
  have hfin : {v | v ∈ E.Aux ∨ v ∈ T}.Finite := E.Aux.finite_toSet.union hT
  have one : ∀ v, ¬ (v ∈ E.Aux ∨ v ∈ T) → x v = 1 ∧ y v = 1 := fun v hv =>
    h1 v (fun h => hv (Or.inl h)) fun h => hv (Or.inr h)
  have hfix : ∀ v ∈ V, ¬ (v ∈ E.Aux ∨ v ∈ T) := fun v hv h =>
    h.elim (fun h => (E.aux v h).1 hv) fun h => h (hV v hv)
  have B : Fam Q.M V x y := ⟨hp, ⟨fun v => (hp v).ux, hfin.subset fun v hv =>
    Classical.byContradiction fun h => hv (one v h).1⟩, ⟨fun v => (hp v).uy, hfin.subset fun v hv =>
    Classical.byContradiction fun h => hv (one v h).2⟩, fun v hv => one v (hfix v hv)⟩
  obtain ⟨i, j, hij, s1, s2⟩ := E.solve x y B.tx B.ty B.compat
  have loc' : ∀ v, ∃ x' y', Pr Q.M v x' y' ∧ (v ∈ E.Aux →
      E.cl v x' = E.cl v (x v) * E.cn v (E.π v) ^ (i v + j v) ∧
      E.cl v y' = E.cl v (y v) * (E.cn v (star (E.π v)) ^ i v * E.cn v (E.π v) ^ j v)) ∧
      (v ∉ E.Aux → x' = x v ∧ y' = y v) := fun v => by
    by_cases ha : v ∈ E.Aux
    · obtain ⟨x', y', h, a, b⟩ := hc v ha (i v) (j v) (hij v).1 (hij v).2
      exact ⟨x', y', h, fun _ => ⟨a, b⟩, fun h => absurd ha h⟩
    · exact ⟨_, _, hp v, fun h => absurd h ha, fun _ => ⟨rfl, rfl⟩⟩
  choose x' y' hp' hc' h1' using loc'
  have one' : ∀ v, ¬ (v ∈ E.Aux ∨ v ∈ T) → x' v = 1 ∧ y' v = 1 := fun v hv => by
    rw [(h1' v fun h => hv (Or.inl h)).1, (h1' v fun h => hv (Or.inl h)).2]; exact one v hv
  have B' : Fam Q.M V x' y' := ⟨hp', ⟨fun v => (hp' v).ux, hfin.subset fun v hv =>
    Classical.byContradiction fun h => hv (one' v h).1⟩, ⟨fun v => (hp' v).uy, hfin.subset fun v hv =>
    Classical.byContradiction fun h => hv (one' v h).2⟩, fun v hv => one' v (hfix v hv)⟩
  exact ⟨x', y', B', (tot_congr E B.tx B'.tx _ (fun v hv => (hc' v hv).1)
    fun v hv => (h1' v hv).1).trans s1, (tot_congr E B.ty B'.ty _ (fun v hv => (hc' v hv).2)
    fun v hv => (h1' v hv).2).trans s2⟩

/-! ## Translation by elements of `L` -/

theorem unc_emb' (M : QMod I w) {l : L} (hl : l ≠ 0) : UnC I (M.ψ l) := ⟨M.cs l, emb_ne _ hl⟩

theorem Pr.trans (Q : QM I w) {x y : Z.D} (h : Pr Q.M v x y) {l : L} (hl : l ≠ 0) :
    Pr Q.M v (Q.M.ψ l * x) (Q.M.ψ l * y) := by
  have hu := unc_emb' Q.M hl
  refine ⟨unc_mul hu h.ux, unc_mul hu h.uy, ?_, fun z => ?_⟩
  · rw [corr_id h.ux.2 (val_ne Q.M.g), ← (Q.comm_g l).eq, mul_inv_cancel_right₀ (val_ne _),
      inv_mul_cancel₀ hu.2, mul_one, inv_mul_cancel₀ h.ux.2, one_mul]
    exact h.g
  · rw [corr_conj hu.2 ((Commute.all (z : L) l).map Q.M.ψ)]; exact h.o z

theorem Fam.trans (Q : QM I w) {x y : Place → Z.D} (h : Fam Q.M V x y) {l : Place → L}
    (hl : ∀ v, l v ≠ 0) (ht : Tgt I fun v => Q.M.ψ (l v)) (hf : ∀ v ∈ V, l v = 1) :
    Fam Q.M V (fun v => Q.M.ψ (l v) * x v) (fun v => Q.M.ψ (l v) * y v) :=
  ⟨fun v => (h.pr v).trans Q (hl v), tgt_mul ht h.tx, tgt_mul ht h.ty,
    fun v hv => by simpa [hf v hv] using h.fix v hv⟩

end

end CubicSupply.Ob
end
