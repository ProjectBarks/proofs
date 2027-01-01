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

public import FunctionFieldKernel.Trees.Lines
public import FunctionFieldKernel.Crit.Walk.Example

/-!
# The Bruhat-Tits tree of `GL₂(K)`

Vertices are the cosets `GL₂(K) / Kˣ GL₂(𝒪)`, that is, homothety classes of
`𝒪`-lattices in `K²`. Two vertices are adjacent when one class has a lattice
contained with index `q` in a lattice of the other.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

variable {K : Type} [Field K] [DVal K]

/-- Vertices of the Bruhat-Tits tree: homothety classes of lattices in `K²`. -/
def Vert (K : Type) [Field K] [DVal K] : Type := G2 K ⧸ stab K

instance vertAct : MulAction (G2 K) (Vert K) := inferInstanceAs (MulAction (G2 K) (G2 K ⧸ stab K))

/-- The class of the lattice `g 𝒪²`. -/
def vert (g : G2 K) : Vert K := (g : G2 K ⧸ stab K)

/-- A representative of a vertex. -/
def rep (x : Vert K) : G2 K := Quotient.out (s := QuotientGroup.leftRel (stab K)) x

@[simp] theorem vert_rep (x : Vert K) : vert (rep x) = x :=
  Quotient.out_eq (s := QuotientGroup.leftRel (stab K)) x

theorem vert_eq {g h : G2 K} : vert g = vert h ↔ len (g⁻¹ * h) = 0 :=
  QuotientGroup.eq (s := stab K)

@[simp] theorem smul_vert (g h : G2 K) : g • vert h = vert (g * h) := rfl

theorem Vert.ind {P : Vert K → Prop} (h : ∀ g, P (vert g)) (x : Vert K) : P x :=
  vert_rep x ▸ h (rep x)

/-- The base vertex, the class of `𝒪²`. -/
def root (K : Type) [Field K] [DVal K] : Vert K := vert 1

theorem smul_root (g : G2 K) : g • root K = vert g := by rw [root, smul_vert, mul_one]

/-- The distance between two vertices. -/
def dst (x y : Vert K) : ℕ := len ((rep x)⁻¹ * rep y)

@[simp] theorem dst_vert (g h : G2 K) : dst (vert g) (vert h) = len (g⁻¹ * h) := by
  have h1 := vert_eq.1 (vert_rep (vert g))
  have h2 : len (h⁻¹ * rep (vert h)) = 0 := vert_eq.1 (vert_rep (vert h)).symm
  unfold dst
  rw [← len_mul_right h2 (g⁻¹ * h), ← len_mul_left h1 (g⁻¹ * h * (h⁻¹ * rep (vert h)))]
  congr 1; group

@[simp] theorem dst_root (g : G2 K) : dst (root K) (vert g) = len g := by
  rw [root, dst_vert, inv_one, one_mul]

theorem dst_self (x : Vert K) : dst x x = 0 := by rw [dst, inv_mul_cancel, len_one]

theorem dst_eq_zero {x y : Vert K} : dst x y = 0 ↔ x = y := by
  rw [dst, ← vert_eq, vert_rep, vert_rep]

theorem dst_comm (x y : Vert K) : dst x y = dst y x := by
  rw [dst, dst, ← len_inv, mul_inv_rev, inv_inv]

theorem dst_triangle (x y z : Vert K) : dst x z ≤ dst x y + dst y z := by
  have := len_mul_le ((rep x)⁻¹ * rep y) ((rep y)⁻¹ * rep z)
  rwa [show (rep x)⁻¹ * rep y * ((rep y)⁻¹ * rep z) = (rep x)⁻¹ * rep z by group] at this

@[simp] theorem dst_smul (g : G2 K) (x y : Vert K) : dst (g • x) (g • y) = dst x y := by
  induction x using Vert.ind with | h a =>
  induction y using Vert.ind with | h b =>
  rw [smul_vert, smul_vert, dst_vert, dst_vert]; congr 1; group

/-- The Bruhat-Tits tree. -/
def tree (K : Type) [Field K] [DVal K] : SimpleGraph (Vert K) where
  Adj x y := dst x y = 1
  symm := ⟨fun x y h => by rwa [dst_comm]⟩
  loopless := ⟨fun x h => by rw [dst_self] at h; exact absurd h (by decide)⟩

theorem tree_adj {x y : Vert K} : (tree K).Adj x y ↔ dst x y = 1 := Iff.rfl

theorem exists_prim (x : Vert K) : ∃ g, Prim g ∧ vert g = x :=
  ⟨_, prim_scale (rep x), (vert_eq.2 (len_inv_mul_scale _ _)).symm.trans (vert_rep x)⟩

/-- The neighbours of `root K` are the `vert (nb l)`. -/
theorem dst_root_eq_one {y : Vert K} : dst (root K) y = 1 ↔ ∃ l, vert (nb l) = y := by
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := exists_prim y
    rw [dst_root] at h
    obtain ⟨l, hl⟩ := exists_nb_of_len_one hg h
    exact ⟨l, vert_eq.2 hl⟩
  · rintro ⟨l, rfl⟩; rw [dst_root, len_nb]

theorem vert_nb_injective : Function.Injective fun l : Line K => vert (nb l) :=
  fun _ _ h => nb_injective (vert_eq.1 h)

theorem dst_vert_eq_one {g : G2 K} {y : Vert K} :
    dst (vert g) y = 1 ↔ ∃ l, vert (g * nb l) = y := by
  rw [← dst_smul g⁻¹, smul_vert, inv_mul_cancel, ← root, dst_root_eq_one]
  refine exists_congr fun l => ?_
  rw [eq_inv_smul_iff, smul_vert]

theorem neighborSet_eq (g : G2 K) :
    (tree K).neighborSet (vert g) = Set.range fun l => vert (g * nb l) := by
  ext y; exact dst_vert_eq_one

theorem exists_parent {x : Vert K} (hx : x ≠ root K) :
    ∃ y, dst y x = 1 ∧ dst (root K) y + 1 = dst (root K) x := by
  obtain ⟨g, hg, rfl⟩ := exists_prim x
  have hpos : 0 < len g := by
    rw [← dst_root]; exact Nat.pos_of_ne_zero fun h => hx (dst_eq_zero.1 h).symm
  obtain ⟨l, hl⟩ := exists_kills (hg.red_det hpos)
  refine ⟨vert (g * nb l), ?_, ?_⟩
  · rw [dst_comm]; exact dst_vert_eq_one.2 ⟨l, rfl⟩
  · rw [dst_root, dst_root]; exact (len_mul_nb hg l).1 hl

theorem parent_unique {x y z : Vert K} (hy : dst y x = 1) (hz : dst z x = 1)
    (hy' : dst (root K) y + 1 = dst (root K) x) (hz' : dst (root K) z + 1 = dst (root K) x) :
    y = z := by
  obtain ⟨g, hg, rfl⟩ := exists_prim x
  rw [dst_comm] at hy hz
  obtain ⟨l, rfl⟩ := dst_vert_eq_one.1 hy
  obtain ⟨m, rfl⟩ := dst_vert_eq_one.1 hz
  rw [dst_root, dst_root] at hy' hz'
  have key : ∀ l, len (g * nb l) + 1 = len g → Kills (red (mat g)) l := fun l h => by
    by_contra hk; have := (len_mul_nb hg l).2 hk; omega
  rw [kills_unique hg.red_ne (key l hy') (key m hz')]

theorem dst_root_adj {x y : Vert K} (h : dst x y = 1) :
    dst (root K) y + 1 = dst (root K) x ∨ dst (root K) x + 1 = dst (root K) y := by
  have h1 := dst_triangle (root K) x y
  have h2 := dst_triangle (root K) y x
  rw [dst_comm y x] at h2
  induction x using Vert.ind with | h a =>
  induction y using Vert.ind with | h b =>
  simp only [dst_root, dst_vert] at *
  have := len_mul_mod_two a (a⁻¹ * b)
  rw [mul_inv_cancel_left, h] at this
  omega

open Classical in
/-- The neighbour of `x` towards the root. -/
def parent (x : Vert K) : Vert K := if h : x = root K then x else (exists_parent h).choose

theorem parent_spec {x : Vert K} (h : x ≠ root K) :
    dst (parent x) x = 1 ∧ dst (root K) (parent x) + 1 = dst (root K) x := by
  rw [parent, dite_eq_right h]; exact (exists_parent h).choose_spec

theorem parent_eq {x y : Vert K} (h : dst y x = 1)
    (h' : dst (root K) y + 1 = dst (root K) x) : x ≠ root K ∧ parent x = y := by
  have hx : x ≠ root K := by rintro rfl; rw [dst_self] at h'; omega
  exact ⟨hx, parent_unique (parent_spec hx).1 h (parent_spec hx).2 h'⟩

/-- The tree rooted at the standard lattice. -/
def rooted (K : Type) [Field K] [DVal K] : Crit.Walk.Rooted (tree K) where
  root := root K
  ht := dst (root K)
  par := parent
  ht_par _ h := (parent_spec h).2
  par_root := dite_eq_left rfl
  adj_par _ h := (parent_spec h).1
  adj_iff x y h := by
    rcases dst_root_adj h with h' | h'
    · exact Or.inr (parent_eq (by rwa [dst_comm]) h')
    · exact Or.inl (parent_eq h h')

theorem isTree : (tree K).IsTree := (rooted K).isTree

theorem isRegularTree : Crit.IsRegularTree (tree K) (qres K) := by
  refine ⟨two_le_qres K, isTree, fun x => ?_⟩
  induction x using Vert.ind with | h g =>
  rw [neighborSet_eq]
  refine ⟨Set.finite_range _, ?_⟩
  rw [Set.ncard_range_of_injective (f := fun l => vert (g * nb l)) fun l m h =>
    vert_nb_injective (MulAction.injective g h)]
  rw [Finite.card_option, qres]

theorem dst_le_length {x y : Vert K} (w : (tree K).Walk x y) : dst x y ≤ w.length := by
  induction w with
  | nil => rw [dst_self]; exact le_rfl
  | @cons a b c h w ih =>
    have := dst_triangle a b c
    rw [tree_adj] at h
    rw [SimpleGraph.Walk.length_cons]; omega

theorem dist_root (x : Vert K) : (tree K).dist (root K) x = dst (root K) x := by
  induction h : dst (root K) x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    apply le_antisymm
    · by_cases hx : x = root K
      · rw [hx, SimpleGraph.dist_self]; exact Nat.zero_le _
      · obtain ⟨h1, h2⟩ := parent_spec hx
        have hadj : (tree K).Adj (parent x) x := h1
        have := (isTree (K := K)).connected.dist_triangle (u := root K) (v := parent x) (w := x)
        rw [ih _ (by omega) (parent x) rfl, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this
        omega
    · obtain ⟨w, hw⟩ := isTree.connected.exists_walk_length_eq_dist (root K) x
      rw [← h, ← hw]; exact dst_le_length w

/-- Left translation as an automorphism of the tree. -/
def shift (g : G2 K) : tree K ≃g tree K where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    change dst (g • x) (g • y) = 1 ↔ dst x y = 1
    rw [dst_smul]

theorem dist_eq_dst (x y : Vert K) : (tree K).dist x y = dst x y := by
  induction x using Vert.ind with | h g =>
  rw [← (shift g⁻¹).dist_eq, ← dst_smul g⁻¹]
  change (tree K).dist (g⁻¹ • vert g) (g⁻¹ • y) = _
  rw [smul_vert, inv_mul_cancel]
  exact dist_root _

@[simp] theorem dist_vert (g h : G2 K) : (tree K).dist (vert g) (vert h) = len (g⁻¹ * h) := by
  rw [dist_eq_dst, dst_vert]

theorem dist_root_vert (g : G2 K) : (tree K).dist (root K) (vert g) = len g := by
  rw [dist_eq_dst, dst_root]

theorem dist_smul (g : G2 K) (x y : Vert K) : (tree K).dist (g • x) (g • y) = (tree K).dist x y := by
  rw [dist_eq_dst, dist_eq_dst, dst_smul]

/-- The parity of the displacement of `g` is the parity of the valuation of `det g`. -/
theorem even_dist_smul_iff (g : G2 K) (x : Vert K) :
    Even ((tree K).dist x (g • x)) ↔ Even (dex g) := by
  induction x using Vert.ind with | h a =>
  rw [smul_vert, dist_vert, Nat.even_iff, Int.even_iff]
  have := len_mod_two (a⁻¹ * (g * a))
  rw [dex_mul, dex_mul, dex_inv] at this
  omega

theorem even_dist_root_iff (g : G2 K) : Even ((tree K).dist (root K) (vert g)) ↔ Even (dex g) := by
  rw [← smul_root]; exact even_dist_smul_iff g _

/-- The stabilizer of the base vertex consists of the scalar multiples of elements of
`GL₂(𝒪)`. -/
theorem smul_root_eq_iff (g : G2 K) :
    g • root K = root K ↔ ∃ k : ℤ, MBd 0 (mat (scale k g)) ∧ MBd 0 (mat (scale k g)⁻¹) := by
  have key : ∀ h : G2 K, len h = 0 ∧ dex h = 0 ↔ MBd 0 (mat h) ∧ MBd 0 (mat h⁻¹) := by
    intro h
    rw [mbd_iff (det_ne h), mbd_iff (det_ne h⁻¹)]
    have h1 := len_eq h
    have h2 := len_eq h⁻¹
    rw [len_inv, dex_inv] at h2
    omega
  rw [smul_root, eq_comm, ← dst_eq_zero, dst_root]
  constructor
  · intro h
    refine ⟨top (mat g), (key _).1 ⟨?_, ?_⟩⟩
    · have := len_mul_right (len_inv_mul_scale (top (mat g)) g) g
      rwa [mul_inv_cancel_left, h] at this
    · have := (prim_scale g).len_eq
      have h3 := len_mul_right (len_inv_mul_scale (top (mat g)) g) g
      rw [mul_inv_cancel_left, h] at h3
      omega
  · rintro ⟨k, hk⟩
    have := len_mul_right (len_inv_mul_scale k g) g
    rw [mul_inv_cancel_left, ((key _).2 hk).1] at this
    exact this.symm

end

end KernelCore.Trees
