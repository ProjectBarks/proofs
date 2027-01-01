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

public import QuaternionKernel.Crit.Walk.Radial
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.IntervalCases

/-!
# The walk on one regular tree

A `RegTree V q` is a tree on `V`, in the sense of `SimpleGraph.IsTree`, in which every vertex
has `q + 1` neighbours. We count spheres, define the averaging operators `R_l` and the lazy
walk `(1 + R_1)/2`, and prove that the `t`-th power of the walk is `∑_l w_t(l) R_l`.
-/

@[expose] public section

namespace Crit.Walk

open Finset

/-- A regular tree of degree `q + 1` with `q ≥ 2`, such as the Bruhat–Tits tree of `SL₂`. -/
structure RegTree (V : Type*) (q : ℕ) where
  /-- The underlying graph. -/
  graph : SimpleGraph V
  isTree : graph.IsTree
  /-- The neighbours of a vertex. -/
  nbr : V → Finset V
  mem_nbr : ∀ x y, y ∈ nbr x ↔ graph.Adj x y
  card_nbr : ∀ x, (nbr x).card = q + 1
  two_le : 2 ≤ q

namespace RegTree

variable {V : Type*} {q : ℕ}

/-- Build a `RegTree` from a tree whose neighbourhoods all have `q + 1` elements. -/
noncomputable def ofIsTree (G : SimpleGraph V) (hG : G.IsTree) (hq : 2 ≤ q)
    (hdeg : ∀ x, (G.neighborSet x).ncard = q + 1) : RegTree V q where
  graph := G
  isTree := hG
  nbr x := (Set.finite_of_ncard_ne_zero (s := G.neighborSet x) (by rw [hdeg]; omega)).toFinset
  mem_nbr x y := by simp
  card_nbr x := by rw [← Set.ncard_eq_toFinset_card _ _, hdeg]
  two_le := hq

variable (Tr : RegTree V q)

/-- Graph distance. -/
noncomputable abbrev dist (x y : V) : ℕ := Tr.graph.dist x y

theorem dist_comm (x y : V) : Tr.dist x y = Tr.dist y x := SimpleGraph.dist_comm

theorem dist_self (x : V) : Tr.dist x x = 0 := SimpleGraph.dist_self

theorem dist_eq_zero {x y : V} : Tr.dist x y = 0 ↔ x = y :=
  Tr.isTree.connected.dist_eq_zero_iff

theorem dist_eq_one {x y : V} : Tr.dist x y = 1 ↔ Tr.graph.Adj x y :=
  SimpleGraph.dist_eq_one_iff_adj

theorem adj_dist (o : V) {x y : V} (h : Tr.graph.Adj x y) :
    Tr.dist o x = Tr.dist o y + 1 ∨ Tr.dist o y = Tr.dist o x + 1 :=
  Tr.isTree.dist_eq_dist_add_one_of_adj o h

/-- Every vertex other than the root has a neighbour closer to the root. -/
theorem exists_parent {o x : V} {k : ℕ} (h : Tr.dist o x = k + 1) :
    ∃ a, Tr.graph.Adj a x ∧ Tr.dist o a = k := by
  obtain ⟨p, hp⟩ := Tr.isTree.connected.exists_walk_length_eq_dist x o
  rw [SimpleGraph.dist_comm] at hp
  change p.length = Tr.dist o x at hp
  cases p with
  | nil => rw [SimpleGraph.Walk.length_nil, h] at hp; omega
  | cons hadj p =>
    rename_i a
    refine ⟨a, hadj.symm, ?_⟩
    have h1 := SimpleGraph.dist_le p
    rw [SimpleGraph.dist_comm] at h1
    change Tr.dist o a ≤ p.length at h1
    rw [SimpleGraph.Walk.length_cons, h] at hp
    rcases Tr.adj_dist o hadj with h2 | h2 <;> omega

/-- The neighbour closer to the root is unique. -/
theorem parent_unique {o x a b : V} (ha : Tr.graph.Adj a x) (hb : Tr.graph.Adj b x)
    (ha' : Tr.dist o a + 1 = Tr.dist o x) (hb' : Tr.dist o b + 1 = Tr.dist o x) : a = b := by
  obtain ⟨p, -, hp⟩ := Tr.isTree.connected.exists_path_of_dist o a
  obtain ⟨r, -, hr⟩ := Tr.isTree.connected.exists_path_of_dist o b
  change p.length = Tr.dist o a at hp
  change r.length = Tr.dist o b at hr
  have h1 : (p.concat ha).IsPath := (p.concat ha).isPath_of_length_eq_dist (by
    rw [SimpleGraph.Walk.length_concat, hp]; exact ha')
  have h2 : (r.concat hb).IsPath := (r.concat hb).isPath_of_length_eq_dist (by
    rw [SimpleGraph.Walk.length_concat, hr]; exact hb')
  obtain ⟨_, -, hu⟩ := Tr.isTree.existsUnique_path o x
  exact (SimpleGraph.Walk.concat_inj ((hu _ h1).trans (hu _ h2).symm)).1

open Classical in
/-- The vertices at distance `k` from `o`. -/
noncomputable def sphere (o : V) : ℕ → Finset V
  | 0 => {o}
  | k + 1 => ((sphere o k).biUnion Tr.nbr).filter fun y => Tr.dist o y = k + 1

theorem mem_sphere {o y : V} {k : ℕ} : y ∈ Tr.sphere o k ↔ Tr.dist o y = k := by
  classical
  induction k generalizing y with
  | zero => rw [sphere, mem_singleton, Tr.dist_eq_zero, eq_comm]
  | succ k ih =>
    rw [sphere, mem_filter, mem_biUnion]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨a, ha, hak⟩ := Tr.exists_parent h
    exact ⟨a, ih.mpr hak, (Tr.mem_nbr a y).mpr ha⟩

theorem sphere_one (o : V) : Tr.sphere o 1 = Tr.nbr o := by
  ext y; rw [mem_sphere, mem_nbr, dist_eq_one]

open Classical in
/-- The neighbours of `x` farther from `o`. -/
noncomputable def children (o x : V) : Finset V :=
  (Tr.nbr x).filter fun y => Tr.dist o y = Tr.dist o x + 1

theorem mem_children {o x y : V} :
    y ∈ Tr.children o x ↔ Tr.graph.Adj x y ∧ Tr.dist o y = Tr.dist o x + 1 := by
  classical
  rw [children, mem_filter, mem_nbr]

theorem children_self (o : V) : Tr.children o o = Tr.nbr o := by
  ext y
  rw [mem_children, mem_nbr, dist_self]
  exact ⟨And.left, fun h => ⟨h, Tr.dist_eq_one.mpr h⟩⟩

open Classical in
theorem nbr_eq_insert {o x a : V} (ha : Tr.graph.Adj a x)
    (ha' : Tr.dist o a + 1 = Tr.dist o x) : Tr.nbr x = insert a (Tr.children o x) := by
  ext y
  rw [mem_insert, mem_nbr, mem_children]
  constructor
  · intro h
    rcases Tr.adj_dist o h with h2 | h2
    · exact Or.inl (Tr.parent_unique h.symm ha h2.symm ha')
    · exact Or.inr ⟨h, h2⟩
  · rintro (rfl | h)
    · exact ha.symm
    · exact h.1

theorem notMem_children {o x a : V} (ha' : Tr.dist o a + 1 = Tr.dist o x) :
    a ∉ Tr.children o x := by
  rw [mem_children]; omega

theorem card_children {o x : V} {k : ℕ} (h : Tr.dist o x = k + 1) :
    (Tr.children o x).card = q := by
  classical
  obtain ⟨a, ha, hak⟩ := Tr.exists_parent h
  have ha' : Tr.dist o a + 1 = Tr.dist o x := by rw [hak, h]
  have := Tr.card_nbr x
  rw [Tr.nbr_eq_insert ha ha', card_insert_of_notMem (Tr.notMem_children ha')] at this
  omega

open Classical in
theorem sphere_succ (o : V) (k : ℕ) :
    Tr.sphere o (k + 1) = (Tr.sphere o k).biUnion (Tr.children o) := by
  ext y
  rw [mem_biUnion, mem_sphere]
  constructor
  · intro h
    obtain ⟨a, ha, hak⟩ := Tr.exists_parent h
    exact ⟨a, Tr.mem_sphere.mpr hak, Tr.mem_children.mpr ⟨ha, by rw [h, hak]⟩⟩
  · rintro ⟨a, ha, hy⟩
    rw [(Tr.mem_children.mp hy).2, Tr.mem_sphere.mp ha]

theorem children_disjoint (o : V) (s : Finset V) :
    (s : Set V).PairwiseDisjoint (Tr.children o) := by
  intro a _ b _ hab
  refine disjoint_left.mpr fun y hya hyb => hab ?_
  obtain ⟨h1, h2⟩ := Tr.mem_children.mp hya
  obtain ⟨h3, h4⟩ := Tr.mem_children.mp hyb
  exact Tr.parent_unique h1 h3 h2.symm h4.symm

theorem sum_sphere_succ (o : V) (k : ℕ) (f : V → ℝ) :
    ∑ y ∈ Tr.sphere o (k + 1), f y = ∑ x ∈ Tr.sphere o k, ∑ y ∈ Tr.children o x, f y := by
  classical
  rw [sphere_succ, sum_biUnion (Tr.children_disjoint o _)]

theorem card_sphere_succ (o : V) (k : ℕ) : (Tr.sphere o (k + 1)).card = (q + 1) * q ^ k := by
  classical
  induction k with
  | zero => rw [sphere_one, card_nbr]; simp
  | succ k ih =>
    rw [sphere_succ, card_biUnion (Tr.children_disjoint o _),
      sum_const_nat (m := q) fun x hx => Tr.card_children (Tr.mem_sphere.mp hx), ih]
    ring

/-- The sphere of radius `2l` has `n_i(l)` vertices. -/
theorem card_sphere_even (o : V) (l : ℕ) : (Tr.sphere o (2 * l)).card = shellSize q l := by
  cases l with
  | zero => simp [sphere, shellSize]
  | succ l =>
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, card_sphere_succ, shellSize]

/-- Sum over the neighbours of `x`. -/
noncomputable def nbrSum (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ Tr.nbr x, f y

/-- The neighbour sum acting on functions of the distance to a root. -/
def radSum (q : ℕ) (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => (q + 1) * F 1
  | k + 1 => F k + q * F (k + 2)

theorem nbrSum_radial (o : V) (F : ℕ → ℝ) (x : V) :
    Tr.nbrSum (fun y => F (Tr.dist o y)) x = radSum q F (Tr.dist o x) := by
  classical
  unfold nbrSum
  cases h : Tr.dist o x with
  | zero =>
    obtain rfl := Tr.dist_eq_zero.mp h
    rw [sum_congr rfl (g := fun _ => F 1) fun y hy => congrArg F (Tr.dist_eq_one.mpr ((Tr.mem_nbr _ _).mp hy)),
      sum_const, card_nbr, radSum, nsmul_eq_mul]
    push_cast; rfl
  | succ k =>
    obtain ⟨a, ha, hak⟩ := Tr.exists_parent h
    have ha' : Tr.dist o a + 1 = Tr.dist o x := by rw [hak, h]
    rw [Tr.nbr_eq_insert ha ha', sum_insert (Tr.notMem_children ha'),
      sum_congr rfl (g := fun _ => F (k + 1 + 1)) fun y hy => by rw [(Tr.mem_children.mp hy).2, h],
      sum_const, Tr.card_children h, hak, radSum, nsmul_eq_mul]

/-- Two neighbour sums: `q + 1` returns plus one visit to each vertex at distance two. -/
theorem nbrSum_nbrSum (f : V → ℝ) (x : V) :
    Tr.nbrSum (Tr.nbrSum f) x = (q + 1) * f x + ∑ y ∈ Tr.sphere x 2, f y := by
  classical
  have h1 : ∀ a ∈ Tr.nbr x, Tr.nbrSum f a = f x + ∑ y ∈ Tr.children x a, f y := by
    intro a ha
    have hadj := (Tr.mem_nbr x a).mp ha
    have ha' : Tr.dist x x + 1 = Tr.dist x a := by rw [dist_self, Tr.dist_eq_one.mpr hadj]
    unfold nbrSum
    rw [Tr.nbr_eq_insert hadj ha', sum_insert (Tr.notMem_children ha')]
  rw [show (2 : ℕ) = 1 + 1 from rfl, sum_sphere_succ, sphere_one]
  change ∑ a ∈ Tr.nbr x, Tr.nbrSum f a = _
  rw [sum_congr rfl h1, sum_add_distrib, sum_const, card_nbr, nsmul_eq_mul]
  push_cast; rfl

/-- The averaging operator `R_l`: the mean over the sphere of radius `2l`. -/
noncomputable def avg (l : ℕ) (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ Tr.sphere x (2 * l), f y) / shellSize q l

/-- One step `(1 + R_1)/2` of the walk. -/
noncomputable def step (f : V → ℝ) (x : V) : ℝ := (f x + Tr.avg 1 f x) / 2

/-- The `t`-th power of `step`. -/
noncomputable def walk (t : ℕ) (f : V → ℝ) : V → ℝ := (Tr.step)^[t] f

/-- The kernel of the `t`-th power of the walk, as a function of the distance. -/
noncomputable def kerAt (q t d : ℕ) : ℝ := if d % 2 = 0 then density q t (d / 2) else 0

/-- The kernel `W_t(x, y)` of the walk on one tree. -/
noncomputable def ker (t : ℕ) (x y : V) : ℝ := kerAt q t (Tr.dist x y)

theorem kerAt_even (t l : ℕ) : kerAt q t (2 * l) = density q t l := by
  rw [kerAt, ite_eq_left (by omega), Nat.mul_div_cancel_left _ two_pos]

theorem kerAt_odd {t d : ℕ} (h : d % 2 = 1) : kerAt q t d = 0 := by
  rw [kerAt, ite_eq_right (by omega)]

/-- On law functions at even distance, `step` is the law chain. -/
theorem step_radial {o x : V} {l : ℕ} (h : Tr.dist o x = 2 * l) (g : ℕ → ℝ) :
    Tr.step (fun y => g (Tr.dist o y / 2)) x = radialStep q g l := by
  have h2 := two_le_cast Tr.two_le
  have key := Tr.nbrSum_nbrSum (fun y => g (Tr.dist o y / 2)) x
  have e : Tr.nbrSum (fun y => g (Tr.dist o y / 2)) =
      fun y => radSum q (fun d => g (d / 2)) (Tr.dist o y) :=
    funext fun y => Tr.nbrSum_radial o (fun d => g (d / 2)) y
  rw [e, Tr.nbrSum_radial o (radSum q fun d => g (d / 2)) x, h] at key
  have key' : ∑ y ∈ Tr.sphere x (2 * 1), g (Tr.dist o y / 2) =
      radSum q (radSum q fun d => g (d / 2)) (2 * l) - (q + 1) * g (2 * l / 2) := by
    rw [key]; ring
  simp only [step, avg, key', h, shellSize]
  cases l with
  | zero =>
    simp only [radSum, radialStep, up, stay, down]
    push_cast; norm_num; field_simp; ring
  | succ l =>
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring]
    simp only [radSum, radialStep, up, stay, down]
    rw [show (2 * l + 1 + 1 + 1 + 1) / 2 = l + 1 + 1 by omega,
      show (2 * l + 1 + 1) / 2 = l + 1 by omega, show 2 * l / 2 = l by omega,
      Nat.add_sub_cancel]
    push_cast; field_simp; ring

theorem step_congr {f g : V → ℝ} {x : V}
    (h : ∀ y, Tr.dist x y = 0 ∨ Tr.dist x y = 2 → f y = g y) : Tr.step f x = Tr.step g x := by
  unfold step avg
  rw [h x (Or.inl (Tr.dist_self x)),
    sum_congr rfl fun y hy => h y (Or.inr (Tr.mem_sphere.mp hy))]

theorem dist_mod_two {o x y : V} (h : Tr.dist x y = 0 ∨ Tr.dist x y = 2) :
    Tr.dist o y % 2 = Tr.dist o x % 2 := by
  rcases h with h | h
  · rw [Tr.dist_eq_zero.mp h]
  · obtain ⟨a, ha, hak⟩ := Tr.exists_parent (k := 1) h
    have h1 := Tr.adj_dist o (Tr.dist_eq_one.mp hak)
    have h2 := Tr.adj_dist o ha
    omega

theorem step_kerAt (o : V) (t : ℕ) (x : V) :
    Tr.step (fun y => kerAt q t (Tr.dist o y)) x = kerAt q (t + 1) (Tr.dist o x) := by
  rcases Nat.mod_two_eq_zero_or_one (Tr.dist o x) with h | h
  · obtain ⟨l, hl⟩ : ∃ l, Tr.dist o x = 2 * l := ⟨_, (Nat.two_mul_div_two_of_even
      (Nat.even_iff.mpr h)).symm⟩
    rw [hl, kerAt_even, ← radialStep_density Tr.two_le, ← Tr.step_radial hl]
    refine Tr.step_congr fun y hy => ?_
    rw [kerAt, ite_eq_left ((Tr.dist_mod_two hy).trans h)]
  · rw [kerAt_odd h, Tr.step_congr (g := fun _ => 0) fun y hy =>
      kerAt_odd ((Tr.dist_mod_two hy).trans h)]
    simp [step, avg]

theorem ker_comm (t : ℕ) (x y : V) : Tr.ker t x y = Tr.ker t y x := by
  rw [ker, ker, dist_comm]

theorem ker_even {x y : V} {l : ℕ} (h : Tr.dist x y = 2 * l) (t : ℕ) :
    Tr.ker t x y = law q t l / shellSize q l := by
  rw [ker, h, kerAt_even, density]

theorem ker_odd {x y : V} (h : Tr.dist x y % 2 = 1) (t : ℕ) : Tr.ker t x y = 0 := kerAt_odd h

theorem ker_zero_left (x y : V) [Decidable (x = y)] :
    Tr.ker 0 x y = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h; rw [Tr.ker_even (l := 0) (Tr.dist_self x)]; simp [law, shellSize]
  · unfold ker kerAt density
    have : Tr.dist x y ≠ 0 := fun h' => h (Tr.dist_eq_zero.mp h')
    split_ifs with h2
    · rw [law_eq_zero (by omega)]; simp
    · rfl

/-- The Chapman–Kolmogorov step, applied on the left. -/
theorem ker_succ (t : ℕ) (x y : V) : Tr.ker (t + 1) x y = Tr.step (fun z => Tr.ker t z y) x := by
  have : (fun z => Tr.ker t z y) = fun z => kerAt q t (Tr.dist y z) :=
    funext fun z => Tr.ker_comm t z y
  rw [this, step_kerAt, ker_comm, ker]

theorem ker_nonneg (t : ℕ) (x y : V) : 0 ≤ Tr.ker t x y := by
  unfold ker kerAt density
  split_ifs
  · exact div_nonneg (law_nonneg Tr.two_le _ _) (Nat.cast_nonneg _)
  · exact le_rfl

open Classical in
/-- The union of the spheres of even radius at most `2t`. -/
noncomputable def supp (t : ℕ) (x : V) : Finset V :=
  (range (t + 1)).biUnion fun l => Tr.sphere x (2 * l)

theorem mem_supp {t : ℕ} {x y : V} :
    y ∈ Tr.supp t x ↔ ∃ l ≤ t, Tr.dist x y = 2 * l := by
  classical
  simp only [supp, mem_biUnion, mem_range, mem_sphere, Nat.lt_succ_iff]

theorem ker_eq_zero {t : ℕ} {x y : V} (h : y ∉ Tr.supp t x) : Tr.ker t x y = 0 := by
  rw [mem_supp] at h
  unfold ker kerAt density
  split_ifs with h2
  · rw [law_eq_zero (by by_contra hc; exact h ⟨_, not_lt.mp hc, by omega⟩)]; simp
  · rfl

theorem sum_supp (t : ℕ) (x : V) (f : V → ℝ) :
    ∑ y ∈ Tr.supp t x, f y = ∑ l ∈ range (t + 1), ∑ y ∈ Tr.sphere x (2 * l), f y := by
  classical
  refine sum_biUnion fun a _ b _ hab => disjoint_left.mpr fun y hya hyb => hab ?_
  have := (Tr.mem_sphere.mp hya).symm.trans (Tr.mem_sphere.mp hyb)
  omega

theorem sum_ker_mul (t : ℕ) (x : V) (f : V → ℝ) :
    ∑ y ∈ Tr.supp t x, Tr.ker t x y * f y = ∑ l ∈ range (t + 1), law q t l * Tr.avg l f x := by
  rw [sum_supp]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun y => law q t l / shellSize q l * f y) fun y hy => by
    rw [Tr.ker_even (Tr.mem_sphere.mp hy) t], ← mul_sum, avg]
  ring

theorem avg_one (l : ℕ) (x : V) : Tr.avg l (fun _ => 1) x = 1 := by
  have : (0 : ℝ) < shellSize q l := by
    exact_mod_cast shellSize_pos (le_trans one_le_two Tr.two_le) l
  rw [avg, sum_const, card_sphere_even, nsmul_eq_mul, mul_one, div_self this.ne']

theorem sum_ker (t : ℕ) (x : V) : ∑ y ∈ Tr.supp t x, Tr.ker t x y = 1 := by
  have := Tr.sum_ker_mul t x fun _ => 1
  simp only [mul_one, avg_one] at this
  rw [this, sum_law Tr.two_le]

/-- Enlarging the range of summation does not change a sum against the kernel. -/
theorem sum_ker_mul_of_subset {t : ℕ} {x : V} {s : Finset V} (hs : Tr.supp t x ⊆ s)
    (f : V → ℝ) : ∑ y ∈ s, Tr.ker t x y * f y = ∑ y ∈ Tr.supp t x, Tr.ker t x y * f y :=
  (sum_subset hs fun y _ hy => by rw [Tr.ker_eq_zero hy, zero_mul]).symm

theorem supp_mono {s t : ℕ} (h : s ≤ t) (x : V) : Tr.supp s x ⊆ Tr.supp t x := by
  intro y hy
  obtain ⟨l, hl, hd⟩ := Tr.mem_supp.mp hy
  exact Tr.mem_supp.mpr ⟨l, hl.trans h, hd⟩

theorem supp_trans {s t : ℕ} {x y z : V} (hy : y ∈ Tr.supp s x) (hz : z ∈ Tr.supp t y) :
    z ∈ Tr.supp (s + t) x := by
  obtain ⟨a, ha, hxa⟩ := Tr.mem_supp.mp hy
  obtain ⟨b, hb, hyb⟩ := Tr.mem_supp.mp hz
  have htri : Tr.dist x z ≤ Tr.dist x y + Tr.dist y z := Tr.isTree.connected.dist_triangle
  have hpar : ∀ (b : ℕ) (z : V), Tr.dist y z = 2 * b → Tr.dist x z % 2 = Tr.dist x y % 2 := by
    intro b
    induction b with
    | zero => intro z hz; rw [Tr.dist_eq_zero.mp hz]
    | succ b ih =>
      intro z hz
      obtain ⟨c, hc, hcd⟩ := Tr.exists_parent (k := 2 * b + 1) (by rw [hz]; ring)
      obtain ⟨d, hd, hdd⟩ := Tr.exists_parent hcd
      have h1 := Tr.adj_dist x hd
      have h2 := Tr.adj_dist x hc
      have := ih d hdd
      omega
  have := hpar b z hyb
  exact Tr.mem_supp.mpr ⟨Tr.dist x z / 2, by omega, by omega⟩

/-- `step` is integration against the one-step kernel. -/
theorem step_eq_sum (f : V → ℝ) (x : V) :
    Tr.step f x = ∑ y ∈ Tr.supp 1 x, Tr.ker 1 x y * f y := by
  rw [sum_ker_mul]
  have h0 : Tr.avg 0 f x = f x := by simp [avg, sphere, shellSize]
  simp only [sum_range_succ, sum_range_zero, zero_add, h0, step]
  simp [law, up, stay, down]
  ring

/-- `ker t` is the kernel of the `t`-fold iterate of `step`. -/
theorem walk_eq_sum (t : ℕ) (f : V → ℝ) (x : V) :
    Tr.walk t f x = ∑ y ∈ Tr.supp t x, Tr.ker t x y * f y := by
  induction t generalizing x with
  | zero =>
    rw [sum_ker_mul]; simp [walk, law, avg, sphere, shellSize]
  | succ t ih =>
    have hw : Tr.walk (t + 1) f x = Tr.step (Tr.walk t f) x :=
      congrFun (Function.iterate_succ_apply' _ _ _) x
    rw [hw, step_eq_sum]
    simp_rw [Tr.ker_succ t x, Tr.step_eq_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    rw [ih, ← Tr.sum_ker_mul_of_subset (s := Tr.supp (t + 1) x) (fun y hy => by rw [add_comm]; exact Tr.supp_trans hz hy), mul_sum]
    exact sum_congr rfl fun y _ => by ring

/-- On one tree, `W_t = ∑_l w_t(l) R_l`. -/
theorem walk_eq_sum_avg (t : ℕ) (f : V → ℝ) (x : V) :
    Tr.walk t f x = ∑ l ∈ range (t + 1), law q t l * Tr.avg l f x := by
  rw [walk_eq_sum, sum_ker_mul]

/-- The Chapman–Kolmogorov equations. -/
theorem ker_add (s t : ℕ) (x y : V) :
    Tr.ker (s + t) x y = ∑ z ∈ Tr.supp s x, Tr.ker s x z * Tr.ker t z y := by
  classical
  have h : ∀ r x, Tr.ker r x y = Tr.walk r (fun z => if z = y then 1 else 0) x := by
    intro r x
    rw [walk_eq_sum]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
    split_ifs with hy
    · rfl
    · exact Tr.ker_eq_zero hy
  rw [h, ← walk_eq_sum, show (fun z => Tr.ker t z y) = Tr.walk t fun z => if z = y then 1 else 0
    from funext (h t)]
  unfold walk
  rw [Function.iterate_add_apply]

/-- Lower bound on the kernel: `t` steps reach every vertex at even distance `≤ 2t`
with probability at least `(2q(q+1))^(-t)`. -/
theorem ker_ge {t l : ℕ} {x y : V} (hl : l ≤ t) (h : Tr.dist x y = 2 * l) :
    (1 / (2 * (q * (q + 1))) : ℝ) ^ t ≤ Tr.ker t x y := by
  have h2 := two_le_cast Tr.two_le
  have hc : (0 : ℝ) ≤ 1 / (2 * (q * (q + 1))) := by positivity
  induction t generalizing l x with
  | zero =>
    obtain rfl : l = 0 := by omega
    obtain rfl := Tr.dist_eq_zero.mp h
    classical
    rw [ker_zero_left, ite_eq_left rfl, pow_zero]
  | succ t ih =>
    rw [ker_succ, step_eq_sum, pow_succ']
    -- choose a next vertex `z`
    obtain ⟨z, m, hz, hm, hzy⟩ : ∃ z m, z ∈ Tr.supp 1 x ∧ m ≤ t ∧ Tr.dist z y = 2 * m := by
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · exact ⟨x, 0, Tr.mem_supp.mpr ⟨0, by omega, Tr.dist_self x⟩, by omega, h⟩
      · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        rw [dist_comm] at h
        obtain ⟨c, hc1, hcd⟩ := Tr.exists_parent (k := 2 * m + 1) (by rw [h]; ring)
        obtain ⟨d, hd, hdd⟩ := Tr.exists_parent hcd
        have h4 := Tr.adj_dist x hd.symm
        rw [Tr.dist_eq_one.mpr hc1.symm] at h4
        have hne : Tr.dist x d ≠ 0 := by
          intro h5; rw [← Tr.dist_eq_zero.mp h5] at hdd; omega
        have hdy : Tr.dist d y = 2 * m := by rw [dist_comm, hdd]
        have hxd : Tr.dist x d = 2 * 1 := by omega
        exact ⟨d, m, Tr.mem_supp.mpr ⟨1, le_rfl, hxd⟩, Nat.le_of_succ_le_succ hl, hdy⟩
    have hk : (1 / (2 * (q * (q + 1))) : ℝ) ≤ Tr.ker 1 x z := by
      obtain ⟨a, ha, hxa⟩ := Tr.mem_supp.mp hz
      rw [Tr.ker_even hxa]
      interval_cases a
      · have : law q 1 0 / shellSize q 0 = 1 / 2 := by simp [law, stay, down, shellSize]
        rw [this]; gcongr; nlinarith
      · simp [law, up, stay, down, shellSize]
        apply le_of_eq; field_simp
    calc (1 / (2 * (q * (q + 1))) : ℝ) * (1 / (2 * (q * (q + 1)))) ^ t
        ≤ Tr.ker 1 x z * Tr.ker t z y :=
          mul_le_mul hk (ih hm hzy) (by positivity) (Tr.ker_nonneg _ _ _)
      _ ≤ _ := single_le_sum (f := fun z => Tr.ker 1 x z * Tr.ker t z y)
          (fun z _ => mul_nonneg (Tr.ker_nonneg _ _ _) (Tr.ker_nonneg _ _ _)) hz

/-- Any map preserving distances preserves the kernel. -/
theorem ker_map {φ : V → V} (hφ : ∀ x y, Tr.dist (φ x) (φ y) = Tr.dist x y) (t : ℕ) (x y : V) :
    Tr.ker t (φ x) (φ y) = Tr.ker t x y := by
  rw [ker, ker, hφ]

end RegTree
end Crit.Walk
