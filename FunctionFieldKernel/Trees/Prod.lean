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

public import FunctionFieldKernel.Trees.Endo
public import FunctionFieldKernel.Trees.Walk

/-!
# Products of Bruhat-Tits trees

`Tr F = ∏ᵢ Tr_i` for a family of discretely valued fields `F i`, acted on by
`Gf F = ∏ᵢ SL₂(F i)`. The orbits of `Gf F` are the `2^{n_f}` parity classes.
For empty `ι`, `Tr F` is a point.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

open Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ### One tree -/

section One
variable {K : Type} [Field K] [DVal K]

/-- `SL₂(K)`. -/
abbrev S2 (K : Type) [Field K] := Matrix.SpecialLinearGroup (Fin 2) K

/-- The inclusion `SL₂(K) → GL₂(K)`. -/
abbrev toG : S2 K →* G2 K := Matrix.SpecialLinearGroup.toGL

instance slAct : MulAction (S2 K) (Vert K) := MulAction.compHom _ toG

theorem sl_smul (g : S2 K) (x : Vert K) : g • x = toG g • x := rfl

theorem dex_toG (g : S2 K) : dex (toG g) = 0 := dex_of_det_one g.2

theorem dst_mod_two (x y z : Vert K) : dst x z % 2 = (dst x y + dst y z) % 2 := by
  have := len_mul_mod_two ((rep x)⁻¹ * rep y) ((rep y)⁻¹ * rep z)
  rwa [show (rep x)⁻¹ * rep y * ((rep y)⁻¹ * rep z) = (rep x)⁻¹ * rep z by group] at this

theorem even_dst_smul {g : G2 K} (hg : dex g = 0) (x : Vert K) : Even (dst x (g • x)) := by
  rw [← dist_eq_dst, even_dist_smul_iff, hg]; exact ⟨0, rfl⟩

theorem even_dst_smul_left {g : G2 K} (hg : dex g = 0) (x y : Vert K) :
    Even (dst x (g • y)) ↔ Even (dst x y) := by
  have h1 := even_dst_smul hg y
  have h2 := dst_mod_two x y (g • y)
  simp only [Nat.even_iff] at *; omega

/-- The parity class of a vertex: `true` at odd distance from the root. -/
def odd1 (x : Vert K) : Bool := decide (dst (root K) x % 2 = 1)

theorem odd1_eq_iff {x y : Vert K} : odd1 x = odd1 y ↔ Even (dst x y) := by
  have := dst_mod_two (root K) x y
  rw [odd1, odd1, Nat.even_iff, decide_eq_decide]; omega

/-- The representative of a parity class. -/
def rep1 (K : Type) [Field K] [DVal K] (b : Bool) : Vert K :=
  if b then vert (nb none) else root K

theorem dst_rep1 (b : Bool) : dst (root K) (rep1 K b) = if b then 1 else 0 := by
  cases b
  · exact dst_self _
  · rw [rep1, ite_eq_left rfl, dst_root, len_nb]; rfl

theorem odd1_rep1 (b : Bool) : odd1 (rep1 K b) = b := by
  rw [odd1, dst_rep1]; cases b <;> rfl

theorem exists_sl_smul_iff {x y : Vert K} : (∃ g : S2 K, g • x = y) ↔ Even (dst x y) := by
  constructor
  · rintro ⟨g, rfl⟩; exact even_dst_smul (dex_toG g) x
  · intro h
    obtain ⟨g, hg, rfl⟩ := exists_det_one_smul h
    let s : S2 K := ⟨mat g, hg⟩
    refine ⟨s, ?_⟩
    rw [sl_smul, show toG s = g from Units.ext rfl]

/-- The vertices at distance `n` from `x`. -/
def sph (x : Vert K) (n : ℕ) : Finset (Vert K) := (Crit.Walk.treeOf isRegularTree).sphere x n

theorem mem_sph {x y : Vert K} {n : ℕ} : y ∈ sph x n ↔ dst x y = n := by
  rw [sph, Crit.Walk.RegTree.mem_sphere, ← dist_eq_dst]; rfl

theorem finite_ball1 (x : Vert K) (n : ℕ) : {y | dst x y ≤ n}.Finite := by
  refine ((range (n + 1)).finite_toSet.biUnion fun m _ => (sph x m).finite_toSet).subset ?_
  intro y hy
  exact Set.mem_biUnion (x := dst x y) (by simpa [Nat.lt_succ_iff] using hy) (mem_sph.2 rfl)

/-- A step from `y` towards `x`. -/
theorem exists_step {x y : Vert K} (h : x ≠ y) :
    ∃ z, dst z y = 1 ∧ dst x z + 1 = dst x y := by
  induction x using Vert.ind with | h g =>
  have hne : g⁻¹ • y ≠ root K := by
    rintro e; apply h; rw [← smul_root, ← e, smul_inv_smul]
  obtain ⟨z, h1, h2⟩ := exists_parent hne
  refine ⟨g • z, ?_, ?_⟩
  · rwa [← dst_smul g⁻¹, inv_smul_smul]
  · rwa [← smul_root, dst_smul, ← dst_smul g⁻¹ (g • root K) y, inv_smul_smul]

end One

/-! ### The product -/

variable {ι : Type} (F : ι → Type) [∀ i, Field (F i)] [∀ i, DVal (F i)]

/-- `Tr = ∏ᵢ Tr_i`. -/
abbrev Tr : Type := ∀ i, Vert (F i)

/-- `G_f = ∏ᵢ SL₂(F i)`. -/
abbrev Gf : Type := ∀ i, S2 (F i)

/-- The trees. -/
def treeF (i : ι) : SimpleGraph (Vert (F i)) := tree (F i)

/-- `q_i`. -/
def qs (i : ι) : ℕ := qres (F i)

/-- The base point `o`. -/
def o : Tr F := fun i => root (F i)

theorem isRegularTrees (i : ι) : Crit.IsRegularTree (treeF F i) (qs F i) := isRegularTree

theorem two_le_qs (i : ι) : 2 ≤ qs F i := two_le_qres _

/-- The representative of the parity class `b`. -/
def repOf (b : ι → Bool) : Tr F := fun i => rep1 (F i) (b i)

variable {F}

theorem dist_trees (i : ι) (x y : Vert (F i)) : (treeF F i).dist x y = dst x y := dist_eq_dst x y

/-- The parity class of a point. -/
def cls (x : Tr F) : ι → Bool := fun i => odd1 (x i)

/-- `x` and `y` lie in the same component. -/
def Same (x y : Tr F) : Prop := ∀ i, Even (dst (x i) (y i))

theorem cls_eq_iff {x y : Tr F} : cls x = cls y ↔ Same x y := by
  rw [funext_iff]; exact forall_congr' fun i => odd1_eq_iff

theorem cls_repOf (b : ι → Bool) : cls (repOf F b) = b := funext fun _ => odd1_rep1 _

theorem repOf_injective : Function.Injective (repOf F) := fun a b h => by
  rw [← cls_repOf (F := F) a, h, cls_repOf]

theorem cls_o : cls (o F) = fun _ => false := funext fun _ => odd1_rep1 false

theorem gf_smul_apply (g : Gf F) (x : Tr F) (i : ι) : (g • x) i = toG (g i) • x i := rfl

theorem dst_gf_smul (g : Gf F) (x y : Tr F) (i : ι) :
    dst ((g • x) i) ((g • y) i) = dst (x i) (y i) := dst_smul _ _ _

theorem same_gf_smul (g : Gf F) (x : Tr F) : Same x (g • x) := fun i =>
  even_dst_smul (dex_toG (g i)) _

/-- The orbits of `G_f` are the parity classes. -/
theorem exists_gf_smul_iff {x y : Tr F} : (∃ g : Gf F, g • x = y) ↔ Same x y := by
  constructor
  · rintro ⟨g, rfl⟩; exact same_gf_smul g x
  · intro h
    choose g hg using fun i => exists_sl_smul_iff.2 (h i)
    exact ⟨g, funext hg⟩

theorem existsUnique_repOf (x : Tr F) : ∃! b : ι → Bool, ∃ g : Gf F, g • repOf F b = x := by
  refine ⟨cls x, ?_, fun b hb => ?_⟩
  · change ∃ g : Gf F, _
    rw [exists_gf_smul_iff, ← cls_eq_iff, cls_repOf]
  · have hb' := cls_eq_iff.2 (exists_gf_smul_iff.1 hb)
    rwa [cls_repOf] at hb' 

/-- `G_f` has `2^{n_f}` orbits. -/
theorem card_orbits [Finite ι] : Nat.card (MulAction.orbitRel.Quotient (Gf F) (Tr F)) = 2 ^ Nat.card ι := by
  have hb : Function.Bijective fun b : ι → Bool =>
      (Quotient.mk'' (repOf F b) : MulAction.orbitRel.Quotient (Gf F) (Tr F)) := by
    constructor
    · intro a b h
      have h' : repOf F a ∈ MulAction.orbit (Gf F) (repOf F b) := Quotient.exact' h
      rw [← cls_repOf (F := F) a, ← cls_repOf (F := F) b]
      exact (cls_eq_iff.2 (exists_gf_smul_iff.1 h')).symm
    · intro c
      induction c using Quotient.inductionOn' with | h x =>
      exact ⟨cls x, Quotient.sound' (exists_gf_smul_iff.2
        (cls_eq_iff.1 (by rw [cls_repOf])) : repOf F (cls x) ∈ MulAction.orbit (Gf F) x)⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_fun]; simp

/-- The stabilizer of `x` in `G_f`. -/
theorem gf_smul_eq_iff (g : Gf F) (x : Tr F) :
    g • x = x ↔ ∀ i, Pres (x i) (g i : M2 (F i)) := by
  rw [funext_iff]; exact forall_congr' fun i => smul_eq_iff_pres (dex_toG (g i)) _

variable [Fintype ι]

open Classical in
variable (F) in
/-- `Rep`: one point in each orbit of `G_f`. -/
def reps : Finset (Tr F) := univ.image (repOf F)

theorem mem_reps {x : Tr F} : x ∈ reps F ↔ ∃ b, repOf F b = x := by
  classical
  simp [reps]

theorem card_reps : (reps F).card = 2 ^ Fintype.card ι := by
  classical
  rw [reps, card_image_of_injective _ repOf_injective, card_univ, Fintype.card_fun,
    Fintype.card_bool]

theorem exists_mem_reps (x : Tr F) : ∃ r ∈ reps F, ∃ g : Gf F, g • r = x :=
  ⟨_, mem_reps.2 ⟨cls x, rfl⟩, exists_gf_smul_iff.2 (cls_eq_iff.1 (cls_repOf _))⟩

theorem reps_unique {r r' : Tr F} (hr : r ∈ reps F) (hr' : r' ∈ reps F) (g : Gf F)
    (h : g • r = r') : r = r' := by
  obtain ⟨a, rfl⟩ := mem_reps.1 hr
  obtain ⟨b, rfl⟩ := mem_reps.1 hr'
  have := cls_eq_iff.2 (exists_gf_smul_iff.1 ⟨g, h⟩)
  rw [cls_repOf, cls_repOf] at this; rw [this]

/-- The sum of the distances in all factors. -/
def tot (x y : Tr F) : ℕ := ∑ i, dst (x i) (y i)

theorem tot_self (x : Tr F) : tot x x = 0 := by simp [tot, dst_self]

theorem tot_comm (x y : Tr F) : tot x y = tot y x := sum_congr rfl fun _ _ => dst_comm _ _

theorem tot_triangle (x y z : Tr F) : tot x z ≤ tot x y + tot y z := by
  rw [tot, tot, tot, ← sum_add_distrib]; exact sum_le_sum fun _ _ => dst_triangle _ _ _

theorem dst_le_tot (x y : Tr F) (i : ι) : dst (x i) (y i) ≤ tot x y :=
  single_le_sum (f := fun i => dst (x i) (y i)) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem tot_eq_zero {x y : Tr F} : tot x y = 0 ↔ x = y := by
  refine ⟨fun h => funext fun i => dst_eq_zero.1 ?_, fun h => h ▸ tot_self x⟩
  have := dst_le_tot x y i; omega

theorem tot_congr {x y x' y' : Tr F} (h : ∀ i, dst (x i) (y i) = dst (x' i) (y' i)) :
    tot x y = tot x' y' := sum_congr rfl fun i _ => h i

theorem finite_ball (x : Tr F) (n : ℕ) : {y | tot x y ≤ n}.Finite :=
  (Set.Finite.pi fun i => finite_ball1 (x i) n).subset fun y hy i _ =>
    (dst_le_tot x y i).trans hy

/-- Any two points are joined by a chain of steps of total length `1`. -/
theorem chain_one (x y : Tr F) : Relation.ReflTransGen (fun a b => tot a b ≤ 1) x y := by
  classical
  induction h : tot x y generalizing y with
  | zero => rw [tot_eq_zero.1 h]
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc
      rw [funext hc, tot_self] at h; omega
    obtain ⟨z, h1, h2⟩ := exists_step hi
    have e1 : tot (Function.update y i z) y = 1 := by
      rw [tot, sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj, dst_self])
        (by simp), Function.update_self, h1]
    have e2 : tot x (Function.update y i z) = n := by
      have : tot x (Function.update y i z) + tot (Function.update y i z) y = tot x y := by
        rw [tot, tot, tot, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj; rw [Function.update_self, h1, h2]
        · rw [Function.update_of_ne hj, dst_self, add_zero]
      omega
    exact (ih _ e2).tail e1.le

/-- Points of one component are joined by a chain of steps of total length `2`. -/
theorem chain_two {x y : Tr F} (hs : Same x y) :
    Relation.ReflTransGen (fun a b => tot a b ≤ 2 ∧ Same a b) x y := by
  classical
  induction h : tot x y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · rw [hxy]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    obtain ⟨z, h1, h2⟩ := exists_step hi
    obtain ⟨m, hm⟩ := hs i
    have hi' : x i ≠ z := by rintro e; rw [← e, dst_self] at h2; omega
    obtain ⟨w, h3, h4⟩ := exists_step hi'
    have hw : dst w (y i) = 2 := by
      have := dst_triangle w z (y i)
      have := dst_triangle (x i) w (y i); omega
    have e1 : tot (Function.update y i w) y = 2 := by
      rw [tot, sum_eq_single i (fun j _ hj => by rw [Function.update_of_ne hj, dst_self])
        (by simp), Function.update_self, hw]
    have e2 : tot x (Function.update y i w) + 2 = n := by
      rw [← e1, ← h, tot, tot, tot, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, hw]; omega
      · rw [Function.update_of_ne hj, dst_self, add_zero]
    refine (ih _ (by omega) (fun j => ?_) rfl).tail ⟨e1.le, fun j => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact ⟨m - 1, by omega⟩
      · rw [Function.update_of_ne hj]; exact hs j
    · by_cases hj : j = i
      · subst hj; rw [Function.update_self, hw]; exact ⟨1, rfl⟩
      · rw [Function.update_of_ne hj, dst_self]; exact ⟨0, rfl⟩

/-! ### The walk on `Tr` -/

/-- `W_T` on `Tr`. -/
abbrev Wt (T : ℕ) (x y : Tr F) : ℝ := W (treeF F) (qs F) T x y

theorem Wt_eq_dens (T : ℕ) {j : ι → ℕ} {x y : Tr F} (h : ∀ i, dst (x i) (y i) = 2 * j i) :
    Wt T x y = dens (qs F) T j :=
  W_eq_dens (isRegularTrees F) T fun i => (dist_trees i _ _).trans (h i)

theorem Wt_gf_smul (T : ℕ) (g : Gf F) (x y : Tr F) : Wt T (g • x) (g • y) = Wt T x y :=
  W_map (isRegularTrees F) T (fun i => (toG (g i) • ·)) (fun _ a b => dist_smul _ a b) x y

theorem same_of_Wt_ne {T : ℕ} {x y : Tr F} (h : Wt T x y ≠ 0) (i : ι) :
    ∃ l ≤ T, dst (x i) (y i) = 2 * l := by
  by_cases hm : y ∈ supp (isRegularTrees F) T x
  · simpa only [dist_trees] using (mem_supp (isRegularTrees F)).1 hm i
  · exact absurd (W_eq_zero_of_notMem _ hm) h

open Classical in
/-- The points at distances `2 j_i` from `x`. -/
def sphT (x : Tr F) (j : ι → ℕ) : Finset (Tr F) :=
  Fintype.piFinset fun i => sph (x i) (2 * j i)

theorem mem_sphT {x y : Tr F} {j : ι → ℕ} : y ∈ sphT x j ↔ ∀ i, dst (x i) (y i) = 2 * j i := by
  classical
  rw [sphT, Fintype.mem_piFinset]; exact forall_congr' fun _ => mem_sph

theorem card_sphT (x : Tr F) (j : ι → ℕ) : (sphT x j).card = sphere (qs F) j := by
  classical
  rw [sphT, Fintype.card_piFinset, sphere_eq_prodSize]
  exact prod_congr rfl fun i _ => Crit.Walk.RegTree.card_sphere_even _ _ _

/-- The discrete model of `Crit` on `Tr`, given finiteness of stabilizers and orbits. -/
def model (Γ : Type) [Group Γ] [MulAction Γ (Tr F)]
    (hiso : ∀ (g : Γ) (x y : Tr F) i, dst ((g • x) i) ((g • y) i) = dst (x i) (y i))
    (heven : ∀ (g : Γ) (x : Tr F), Same x (g • x))
    (hfin : ∀ x : Tr F, Finite (MulAction.stabilizer Γ x))
    (hco : Finite (MulAction.orbitRel.Quotient Γ (Tr F))) : Crit.Model Γ (Tr F) :=
  Crit.Walk.prodModel (isRegularTrees F) Γ
    (fun g x y i => by rw [dist_trees, dist_trees, hiso])
    (fun g x i => by rw [dist_trees]; exact heven g x i) hfin hco

end

end KernelCore.Trees
