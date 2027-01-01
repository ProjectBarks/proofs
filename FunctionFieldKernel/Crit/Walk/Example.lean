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

public import FunctionFieldKernel.Crit.Walk.Product

/-!
# A concrete instance of the hypotheses of `TreeWalk`

The Cayley graph of a free group of rank `r ≥ 2` is a regular tree of degree `2r`. The
subgroup of elements of even length acts freely on it with two orbits, preserving
distances and parity classes. Products of such actions satisfy every hypothesis of
`TreeWalk`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Walk

open Finset

/-! ### Trees from parent functions -/

/-- A rooted tree structure on a graph: a height and a parent map such that the edges
join each non-root vertex to its parent. -/
structure Rooted {W : Type*} (G : SimpleGraph W) where
  root : W
  ht : W → ℕ
  par : W → W
  ht_par : ∀ w, w ≠ root → ht (par w) + 1 = ht w
  par_root : par root = root
  adj_par : ∀ w, w ≠ root → G.Adj (par w) w
  adj_iff : ∀ v w, G.Adj v w → (w ≠ root ∧ par w = v) ∨ (v ≠ root ∧ par v = w)

namespace Rooted
variable {W : Type*} {G : SimpleGraph W} (R : Rooted G)

/-- `w` lies in the subtree below `v`. -/
def Below (v w : W) : Prop := ∃ k, R.par^[k] w = v

theorem ht_iterate_le (k : ℕ) (w : W) : R.ht (R.par^[k] w) ≤ R.ht w := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans ?_
    by_cases hw : w = R.root
    · rw [hw, R.par_root]
    · have := R.ht_par w hw; omega

theorem below_iff {v w : W} (hne : w ≠ v) :
    R.Below v w ↔ R.Below v (R.par w) := by
  constructor
  · rintro ⟨_ | k, hk⟩
    · exact absurd hk hne
    · exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k + 1, hk⟩

theorem isBridge_par {v : W} (hv : v ≠ R.root) : G.IsBridge s(R.par v, v) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have key : ∀ {a b : W}, (G.deleteEdges {s(R.par v, v)}).Walk a b →
      (R.Below v a ↔ R.Below v b) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a c b hac _ ih =>
      refine Iff.trans ?_ ih
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hac
      have step : ∀ {c : W}, s(R.par c, c) ≠ s(R.par v, v) →
          (R.Below v c ↔ R.Below v (R.par c)) := fun hne =>
        R.below_iff fun e => hne (by rw [e])
      rcases R.adj_iff _ _ hac.1 with ⟨hc, rfl⟩ | ⟨ha, rfl⟩
      · exact (step hac.2).symm
      · exact step (by rw [Sym2.eq_swap]; exact hac.2)
  obtain ⟨k, hk⟩ := (key p).mpr ⟨0, rfl⟩
  have h1 := R.ht_iterate_le k (R.par v)
  rw [hk] at h1
  have := R.ht_par v hv
  omega

theorem reachable_root (w : W) : G.Reachable R.root w := by
  induction h : R.ht w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = R.root
    · rw [hw]
    · have := R.ht_par w hw
      exact (ih _ (by omega) (R.par w) rfl).trans (R.adj_par w hw).reachable

include R in
theorem isTree : G.IsTree := by
  refine ⟨{ preconnected := fun a b => (R.reachable_root a).symm.trans (R.reachable_root b),
            nonempty := ⟨R.root⟩ }, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  intro v w h
  rcases R.adj_iff v w h with ⟨hw, rfl⟩ | ⟨hv, rfl⟩
  · exact R.isBridge_par hw
  · rw [Sym2.eq_swap]; exact R.isBridge_par hv

end Rooted

/-! ### The Cayley tree of a free group -/

namespace FreeTree
open FreeGroup

variable {α : Type} [DecidableEq α]

/-- The group element given by one letter. -/
def letter (s : α × Bool) : FreeGroup α := mk [s]

omit [DecidableEq α] in
theorem letter_inv (s : α × Bool) : (letter s)⁻¹ = letter (s.1, !s.2) := by
  simp [letter, inv_mk, invRev]

theorem norm_letter (s : α × Bool) : norm (letter s) = 1 := by
  simp [FreeGroup.norm, letter]

theorem letter_injective : Function.Injective (letter (α := α)) := by
  intro s t h
  have := congrArg toWord h
  simpa [letter, toWord_mk, reduce_singleton] using this

/-- The Cayley graph of a free group with respect to its free generators. -/
def graph (α : Type) [DecidableEq α] : SimpleGraph (FreeGroup α) :=
  SimpleGraph.mulCayley (Set.range letter)

theorem adj_iff {x y : FreeGroup α} : (graph α).Adj x y ↔ ∃ s, x * letter s = y := by
  rw [graph, SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨-, ⟨s, hs⟩ | ⟨s, hs⟩⟩
    · exact ⟨s, by rw [hs, mul_inv_cancel_left]⟩
    · exact ⟨(s.1, !s.2), by rw [← letter_inv, hs]; group⟩
  · rintro ⟨s, rfl⟩
    refine ⟨fun h => ?_, Or.inl ⟨s, by simp⟩⟩
    have : letter s = 1 := by simpa using h.symm
    have h1 := norm_letter s
    rw [this, FreeGroup.norm_one] at h1
    exact absurd h1 (by norm_num)

/-- The word with its last letter removed. -/
def parent (x : FreeGroup α) : FreeGroup α := mk x.toWord.dropLast

theorem exists_last {x : FreeGroup α} (hx : x ≠ 1) :
    ∃ (L : List (α × Bool)) (s : α × Bool), x.toWord = L ++ [s] := by
  rcases List.eq_nil_or_concat x.toWord with h | ⟨L, s, h⟩
  · exact absurd (toWord_eq_nil_iff.mp h) hx
  · exact ⟨L, s, by rw [h, List.concat_eq_append]⟩

theorem toWord_parent {x : FreeGroup α} {L : List (α × Bool)} {s : α × Bool}
    (h : x.toWord = L ++ [s]) : (parent x).toWord = L := by
  rw [parent, h, List.dropLast_concat, toWord_mk]
  have := isReduced_toWord (x := x)
  rw [h] at this
  exact (IsReduced.reduce_eq (List.IsChain.left_of_append this))

theorem parent_mul {x : FreeGroup α} {L : List (α × Bool)} {s : α × Bool}
    (h : x.toWord = L ++ [s]) : parent x * letter s = x := by
  rw [parent, h, List.dropLast_concat, letter, mul_mk, ← h, mk_toWord]

theorem step_cases (x : FreeGroup α) (s : α × Bool) :
    (x ≠ 1 ∧ parent x = x * letter s) ∨ (x * letter s ≠ 1 ∧ parent (x * letter s) = x) := by
  obtain ⟨a, b⟩ := s
  have hw := toWord_mul_mk_eq a b x
  change (x * letter (a, b)).toWord = _ at hw
  split_ifs at hw with hl
  · left
    refine ⟨fun h => by simp [h] at hl, toWord_injective ?_⟩
    obtain ⟨L, t, ht⟩ := exists_last (x := x) fun h => by simp [h] at hl
    rw [toWord_parent ht, hw, ht, List.dropLast_concat]
  · right
    have ht : (x * letter (a, b)).toWord = x.toWord ++ [(a, b)] := by
      rw [hw, List.concat_eq_append]
    refine ⟨fun h => by simp [h] at ht, toWord_injective (toWord_parent ht)⟩

theorem norm_parent {x : FreeGroup α} (hx : x ≠ 1) : norm (parent x) + 1 = norm x := by
  obtain ⟨L, s, h⟩ := exists_last hx
  simp [FreeGroup.norm, toWord_parent h, h]

/-- The Cayley graph rooted at the identity. -/
def rooted (α : Type) [DecidableEq α] : Rooted (graph α) where
  root := 1
  ht := norm
  par := parent
  ht_par _ := norm_parent
  par_root := by simp [parent]; rfl
  adj_par x hx := by
    obtain ⟨L, s, h⟩ := exists_last hx
    exact adj_iff.mpr ⟨s, parent_mul h⟩
  adj_iff x y h := by
    obtain ⟨s, rfl⟩ := adj_iff.mp h
    exact (step_cases x s).symm

theorem isTree : (graph α).IsTree := (rooted α).isTree

theorem isRegularTree {r : ℕ} (hr : 2 ≤ r) :
    IsRegularTree (graph (Fin r)) (2 * r - 1) := by
  refine ⟨by omega, isTree, fun x => ?_⟩
  have : (graph (Fin r)).neighborSet x = Set.range fun s => x * letter s := by
    ext y; exact adj_iff
  rw [this]
  refine ⟨Set.finite_range _, ?_⟩
  rw [Set.ncard_range_of_injective (f := fun s => x * letter s)
    ((mul_right_injective x).comp letter_injective)]
  simp; omega

theorem norm_adj {x y : FreeGroup α} (h : (graph α).Adj x y) :
    norm x = norm y + 1 ∨ norm y = norm x + 1 := by
  rcases (rooted α).adj_iff x y h with ⟨hy, rfl⟩ | ⟨hx, rfl⟩
  · exact Or.inr (norm_parent hy).symm
  · exact Or.inl (norm_parent hx).symm

theorem norm_le_length {x y : FreeGroup α} (p : (graph α).Walk x y) :
    norm y ≤ norm x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases norm_adj h with h | h <;> omega

theorem dist_one (x : FreeGroup α) : (graph α).dist 1 x = norm x := by
  induction h : norm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    apply le_antisymm
    · by_cases hx : x = 1
      · simp [hx]
      · have hp := norm_parent hx
        have hadj : (graph α).Adj (parent x) x := (rooted α).adj_par x hx
        have := (isTree (α := α)).connected.dist_triangle (u := 1) (v := parent x) (w := x)
        rw [ih (norm (parent x)) (by omega) _ rfl, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this
        omega
    · obtain ⟨p, hp⟩ := (isTree (α := α)).connected.exists_walk_length_eq_dist 1 x
      have := norm_le_length p
      rw [FreeGroup.norm_one, hp] at this
      omega

/-- Left translation as an automorphism of the Cayley graph. -/
def shift (g : FreeGroup α) : graph α ≃g graph α where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := by
    intro x y
    simp [adj_iff, mul_assoc]

theorem dist_eq_norm (x y : FreeGroup α) : (graph α).dist x y = norm (x⁻¹ * y) := by
  rw [← dist_one, ← (shift x⁻¹).dist_eq x y]
  simp [shift]

/-- The parity of the word length. -/
def parity (α : Type) : FreeGroup α →* Multiplicative (ZMod 2) :=
  lift fun _ => Multiplicative.ofAdd 1

omit [DecidableEq α] in
theorem parity_letter (s : α × Bool) : parity α (letter s) = Multiplicative.ofAdd 1 := by
  obtain ⟨a, _ | _⟩ := s <;> simp [parity, letter] ; decide

theorem parity_eq (x : FreeGroup α) : parity α x = Multiplicative.ofAdd (norm x : ZMod 2) := by
  induction h : norm x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = 1
    · subst hx; rw [← h]; simp
    · obtain ⟨L, s, hs⟩ := exists_last hx
      have hp := norm_parent hx
      rw [← h, ← hp]
      conv_lhs => rw [← parent_mul hs]
      rw [MonoidHom.map_mul, parity_letter, ih (norm (parent x)) (by omega) _ rfl]
      push_cast; rfl

theorem parity_eq_one_iff (x : FreeGroup α) : parity α x = 1 ↔ Even (norm x) := by
  rw [parity_eq, ← ZMod.natCast_eq_zero_iff_even]
  rfl

/-- The subgroup of elements of even length. -/
def evenSub (α : Type) : Subgroup (FreeGroup α) := (parity α).ker

instance : MulAction (evenSub α) (FreeGroup α) := MulAction.compHom _ (evenSub α).subtype

omit [DecidableEq α] in
theorem evenSub_smul (g : evenSub α) (x : FreeGroup α) : g • x = (g : FreeGroup α) * x := rfl

theorem even_dist_smul (g : evenSub α) (x : FreeGroup α) :
    Even ((graph α).dist x (g • x)) := by
  have hg : parity α g = 1 := g.2
  rw [dist_eq_norm, ← parity_eq_one_iff, evenSub_smul, MonoidHom.map_mul, MonoidHom.map_mul, hg, one_mul,
    ← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one]

theorem dist_smul (g : evenSub α) (x y : FreeGroup α) :
    (graph α).dist (g • x) (g • y) = (graph α).dist x y :=
  (shift (g : FreeGroup α)).dist_eq x y

end FreeTree

/-! ### Products -/

section
variable {ι : Type} (r : ι → ℕ)

/-- The product of the Cayley trees of free groups of ranks `r i`. -/
abbrev freeTrees (i : ι) : SimpleGraph (FreeGroup (Fin (r i))) := FreeTree.graph _

/-- The product of the even subgroups. -/
abbrev FreeEven : Type := ∀ i, FreeTree.evenSub (Fin (r i))

theorem freeEven_finite_stab (x : ∀ i, FreeGroup (Fin (r i))) :
    Finite (MulAction.stabilizer (FreeEven r) x) := by
  have : Subsingleton (MulAction.stabilizer (FreeEven r) x) := ⟨fun a b => by
    have ha : a.1 • x = x := a.2
    have hb : b.1 • x = x := b.2
    refine Subtype.ext (funext fun i => Subtype.ext ?_)
    exact mul_right_cancel ((congrFun ha i).trans (congrFun hb i).symm)⟩
  infer_instance

theorem freeEven_finite_orbits [Finite ι] :
    Finite (MulAction.orbitRel.Quotient (FreeEven r) (∀ i, FreeGroup (Fin (r i)))) := by
  let c : (∀ i, FreeGroup (Fin (r i))) → ι → Multiplicative (ZMod 2) :=
    fun x i => FreeTree.parity _ (x i)
  let f : (ι → Multiplicative (ZMod 2)) →
      MulAction.orbitRel.Quotient (FreeEven r) (∀ i, FreeGroup (Fin (r i))) :=
    fun k => Quotient.mk'' (Classical.epsilon fun x => c x = k)
  refine Finite.of_surjective f fun o => ?_
  induction o using Quotient.inductionOn' with
  | h x =>
    refine ⟨c x, Quotient.sound' ?_⟩
    set y := Classical.epsilon fun z => c z = c x
    have hy : c y = c x := Classical.epsilon_spec (p := fun z => c z = c x) ⟨x, rfl⟩
    refine MulAction.orbitRel_apply.mpr ⟨fun i => ⟨y i * (x i)⁻¹, ?_⟩, ?_⟩
    · change FreeTree.parity _ (y i * (x i)⁻¹) = 1
      have : FreeTree.parity _ (y i) = FreeTree.parity _ (x i) := congrFun hy i
      rw [MonoidHom.map_mul, MonoidHom.map_inv, this, mul_inv_cancel]
    · funext i
      exact inv_mul_cancel_right (y i) (x i)

/-- Every product of Cayley trees of free groups of ranks at least two, acted on by the
even subgroups, satisfies the hypotheses of `TreeWalk` and carries a model. -/
theorem exists_freeModel [Fintype ι] (hr : ∀ i, 2 ≤ r i) :
    ∃ M : Model (FreeEven r) (∀ i, FreeGroup (Fin (r i))),
      M.kernel = prodStep (freeTrees r) fun i => 2 * r i - 1 :=
  (treeWalk.2 ι _ (freeTrees r) _ fun i => FreeTree.isRegularTree (hr i)).2.2 (FreeEven r)
    (fun g x y i => FreeTree.dist_smul (g i) (x i) (y i))
    (fun g x i => FreeTree.even_dist_smul (g i) (x i))
    (freeEven_finite_stab r) (freeEven_finite_orbits r)

end

/-- A concrete instance of all hypotheses of `TreeWalk`: an infinite group acting on a
product of two infinite regular trees, of degrees 4 and 6. -/
theorem exists_treeWalk_instance :
    ∃ (V : Fin 2 → Type) (G : ∀ i, SimpleGraph (V i)) (q : Fin 2 → ℕ) (Γ : Type)
      (_ : Group Γ) (_ : MulAction Γ (∀ i, V i)),
      Infinite Γ ∧ (∀ i, IsRegularTree (G i) (q i)) ∧
      (∀ (g : Γ) (x y : ∀ i, V i) i,
        (G i).dist ((g • x) i) ((g • y) i) = (G i).dist (x i) (y i)) ∧
      (∀ (g : Γ) (x : ∀ i, V i) i, Even ((G i).dist (x i) ((g • x) i))) ∧
      (∀ x : ∀ i, V i, Finite (MulAction.stabilizer Γ x)) ∧
      Finite (MulAction.orbitRel.Quotient Γ (∀ i, V i)) ∧
      ∃ M : Model Γ (∀ i, V i), M.kernel = prodStep G q := by
  let r : Fin 2 → ℕ := fun i => i + 2
  have hr : ∀ i, 2 ≤ r i := fun i => Nat.le_add_left _ _
  have hinf : Infinite (FreeEven r) := by
    let f : ℕ → FreeEven r := fun n i =>
      ⟨FreeGroup.of ⟨0, by have := hr i; omega⟩ ^ (2 * n),
        (FreeTree.parity_eq_one_iff _).mpr (by rw [FreeGroup.norm_of_pow]; exact even_two_mul n)⟩
    refine Infinite.of_injective f fun m n h => ?_
    have := congrArg (fun g : FreeEven r => FreeGroup.norm (g 0 : FreeGroup (Fin (r 0)))) h
    simp only [f, FreeGroup.norm_of_pow] at this
    omega
  exact ⟨_, freeTrees r, fun i => 2 * r i - 1, FreeEven r, inferInstance, inferInstance, hinf,
    fun i => FreeTree.isRegularTree (hr i),
    fun g x y i => FreeTree.dist_smul (g i) (x i) (y i),
    fun g x i => FreeTree.even_dist_smul (g i) (x i),
    freeEven_finite_stab r, freeEven_finite_orbits r, exists_freeModel r hr⟩

end Crit.Walk
