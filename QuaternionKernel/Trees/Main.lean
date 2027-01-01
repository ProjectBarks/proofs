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

public import QuaternionKernel.Trees.Ideal
public import QuaternionKernel.Iface.WalkContracts

/-!
# The parity class of `o` and Lemma 11, in the form of the contract
-/

@[expose] public section

namespace QuaternionKernel.Trees

open NumberField Finset

noncomputable section

set_option linter.unusedSectionVars false

theorem Same.refl' {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    (x : Tr F) : Same x x := fun i => by rw [dst_self]; exact ⟨0, rfl⟩

theorem Same.trans' {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    {x y z : Tr F} (h : Same x y) (h' : Same y z) : Same x z :=
  cls_eq_iff.1 ((cls_eq_iff.2 h).trans (cls_eq_iff.2 h'))

theorem Same.symm' {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, DVal (F i)]
    {x y : Tr F} (h : Same x y) : Same y x := cls_eq_iff.1 (cls_eq_iff.2 h).symm

variable (Z : Setup)

theorem treeQ_eq : treeQ Z = qs (FZ Z) := (qs_eq Z).symm

theorem walkDens_eq (t : ℕ) (j : Z.Tv → ℕ) : walkDens Z t j = dens (qs (FZ Z)) t j := by
  rw [walkDens, treeLaw, dens, sphere, Nat.cast_prod, treeQ_eq]

/-! ### Lemma 11 -/

/-- **Lemma 11.** -/
theorem farGen : FarGen Z := by
  set h := classNumber Z.k
  have hh : 1 ≤ h := classNumber_pos Z.k
  have hq : ∀ i, 2 ≤ treeQ Z i := fun i => treeQ_eq Z ▸ two_le_qs (FZ Z) i
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * ((∑ i, treeQ Z i : ℕ) : ℝ))
    (by norm_num : (1 : ℝ) < 12 / 11)
  refine ⟨(1 / (2 * 3 ^ h)) ^ Fintype.card Z.Tv, 1 / (4 * (12 / 11) ^ h), h + N,
    by positivity, by positivity, fun t ht => ?_⟩
  obtain ⟨j, hj, hji⟩ := Crit.Walk.lemma11 (treeQ Z) hq hh (fun i => (ordv i.1 2).toNat) (T := t)
    (by omega)
  have h4 : ∀ i : Z.Tv, ord4 i.1 = 2 * (ordv i.1 2).toNat := fun i => by
    have e : ordv i.1 (4 : Z.k) = 2 * ordv i.1 2 := by
      rw [show (4 : Z.k) = 2 ^ 2 by norm_num, ordv_pow]; rfl
    have h0 : 0 ≤ ordv i.1 (2 : Z.k) := (valuation_le_one_iff _ _).1 (by
      exact_mod_cast i.1.valuation_le_one (K := Z.k) (2 : 𝓞 Z.k))
    change (ordv i.1 4).toNat = _
    omega
  obtain ⟨A, -, hA, -⟩ := exists_supp_ordv Z.S (fun i => j i + ord4 i.1) fun i => by
    rw [h4]; exact (hji i).2.2
  refine ⟨j, A, hA, ?_, fun i => ⟨?_, (hji i).1, ?_⟩⟩
  · rwa [treeLaw, Crit.Walk.prodLaw_eq, ← Fintype.card_coe]
  · have h1 := (hji i).2.1
    have h2 : (12 / 11 : ℝ) ^ N ≤ (12 / 11) ^ (t - h) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (treeQ Z i : ℝ) ≤ ((∑ i, treeQ Z i : ℕ) : ℝ) := by
      exact_mod_cast single_le_sum (f := treeQ Z) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h5 : (2 : ℝ) ≤ treeQ Z i := by exact_mod_cast hq i
    by_contra hc
    have h6 : (treeQ Z i : ℝ) ^ j i ≤ (treeQ Z i : ℝ) ^ 1 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at h6
    linarith
  · refine le_trans (le_of_eq ?_) (hji i).2.1
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ t by omega)
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp

/-! ### The parity class of `o` -/

/-- `Tr₀`, the parity class of `o`. -/
abbrev Tr₀ : Type := {x : TZ Z // Same (o (FZ Z)) x}

variable {Z}

theorem same₀ (x y : Tr₀ Z) : Same x.1 y.1 := x.2.symm'.trans' y.2

theorem finite_ball₀ (n : ℕ) (x : Tr₀ Z) : {y : Tr₀ Z | ∀ i, dst (x.1 i) (y.1 i) ≤ 2 * n}.Finite :=
  ((finite_ball x.1 (∑ _i : Z.S, 2 * n)).preimage Subtype.val_injective.injOn).subset
    fun _ hy => sum_le_sum fun i _ => hy i

/-- The ball of radius `2n` in `Tr₀`. -/
def ball₀ (n : ℕ) (x : Tr₀ Z) : Finset (Tr₀ Z) := (finite_ball₀ n x).toFinset

theorem mem_ball₀ {n : ℕ} {x y : Tr₀ Z} : y ∈ ball₀ n x ↔ ∀ i, dst (x.1 i) (y.1 i) ≤ 2 * n :=
  Set.Finite.mem_toFinset _

instance count₀ : Countable (Tr₀ Z) := by
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n =>
    (finite_ball₀ n ⟨o (FZ Z), Same.refl' _⟩).countable).mono fun y _ => ?_)
  exact Set.mem_iUnion.2 ⟨tot (o (FZ Z)) y.1, fun i => (dst_le_tot _ _ i).trans (Nat.le_mul_of_pos_left _ two_pos)⟩

theorem sum_ball₀ (n : ℕ) (x : Tr₀ Z) (f : TZ Z → ℝ) :
    ∑ y ∈ ball₀ n x, f y.1 = ∑ y ∈ supp (isRegularTrees (FZ Z)) n x.1, f y := by
  refine sum_nbij Subtype.val (fun y hy => (mem_supp (isRegularTrees (FZ Z))).2 fun i => ?_)
    Subtype.val_injective.injOn (fun y hy => ?_) fun _ _ => rfl
  · obtain ⟨l, hl⟩ := same₀ x y i
    have := mem_ball₀.1 hy i
    exact ⟨l, by omega, by rw [dist_trees]; omega⟩
  · have h := (mem_supp (isRegularTrees (FZ Z))).1 (mem_coe.1 hy)
    simp only [dist_trees] at h
    have hs : Same x.1 y := fun i => let ⟨l, _, e⟩ := h i; e ▸ even_two_mul l
    exact ⟨⟨y, x.2.trans' hs⟩, mem_ball₀.2 fun i => let ⟨l, hl, e⟩ := h i; by
      change dst _ (y i) ≤ _; omega, rfl⟩

theorem chain₀ (x y : Tr₀ Z) :
    Relation.ReflTransGen (fun a b : Tr₀ Z => tot a.1 b.1 ≤ 2) x y := by
  suffices ∀ z, Relation.ReflTransGen (fun a b => tot a b ≤ 2 ∧ Same a b) x.1 z →
      ∀ hz : Same (o (FZ Z)) z, Relation.ReflTransGen (fun a b : Tr₀ Z => tot a.1 b.1 ≤ 2) x ⟨z, hz⟩
    from this _ (chain_two (same₀ x y)) y.2
  intro z hz
  induction hz with
  | refl => exact fun _ => .refl
  | tail _ hab ih => exact fun hc => (ih (hc.trans' hab.2.symm')).tail hab.1

variable [Split Z]

instance act₀ : MulAction Z.Gamma (Tr₀ Z) where
  smul g x := ⟨act g.1 x.1, x.2.trans' (same_act g.1 x.1)⟩
  one_smul x := Subtype.ext (act_one x.1)
  mul_smul g h x := Subtype.ext (act_mul g.1 h.1 x.1)

variable (Z) in
/-- The base vertex. -/
def o₀ : Tr₀ Z := ⟨o (FZ Z), Same.refl' _⟩

variable (Z) in
/-- The trees of `Z` with their kernel. -/
def treeSys : TreeSys Z where
  V := Tr₀ Z
  o := o₀ Z
  d i x y := dst (x.1 i) (y.1 i)
  d_even i x y := same₀ x y i
  d_self i x := dst_self (x.1 i)
  d_comm i x y := dst_comm (x.1 i) (y.1 i)
  d_tri i x y z := dst_triangle (x.1 i) (y.1 i) (z.1 i)
  d_smul i g x y := dst_act g.1 x.1 y.1 i
  ext_d _ _ h := Subtype.ext (funext fun i => dst_eq_zero.1 (h i))
  ball := ball₀
  mem_ball _ _ _ := mem_ball₀
  chain := ⟨2, chain₀⟩
  fix_iff g := by
    rw [Subtype.ext_iff, ← ord_o]; exact act_eq_iff g _
  d_le g i s a hs h ha :=
    Sys.dst_mv_le_of_mem (S := sys Z) (g := toU g.1) g.1.norm_eq hs (O_le_ord_o h) i
      (by rw [ordF_eq]; exact ha)
  le_d g i a ht ha :=
    Sys.le_dst_mv_of_trd (S := sys Z) (g := toU g.1) g.1.norm_eq _ i ht (by rw [ordF_eq]; exact ha)
  den n := by
    obtain ⟨s, hs, h⟩ := exists_den_of_dst_le (o (FZ Z)) n
    exact ⟨s, hs, fun g hg => ord_o (Z := Z) ▸ h g fun i => (hg i).trans (by omega)⟩
  W t x y := Wt t x.1 y.1
  W_eq t x y := by
    rw [walkDens_eq]
    exact Wt_eq_dens t fun i => let ⟨l, hl⟩ := same₀ x y i; by omega
  W_nonneg t x y := W_nonneg (isRegularTrees (FZ Z)) t x.1 y.1
  W_le_one t x y := by
    by_cases h : Wt t x.1 y.1 = 0
    · rw [h]; exact zero_le_one
    · rw [← sum_W (isRegularTrees (FZ Z)) t x.1]
      refine single_le_sum (f := Wt t x.1) (fun z _ => W_nonneg (isRegularTrees (FZ Z)) t x.1 z) ?_
      by_contra hn; exact h (W_eq_zero_of_notMem (isRegularTrees (FZ Z)) hn)
  W_supp t x y h := mem_ball₀.2 fun i => let ⟨l, hl, e⟩ := same_of_Wt_ne h i; by omega
  W_sum t x := (sum_ball₀ t x (Wt t x.1)).trans (sum_W (isRegularTrees (FZ Z)) t x.1)
  W_add s t x y := (W_add (isRegularTrees (FZ Z)) s t x.1 y.1).trans
    (sum_ball₀ s x fun z => Wt s x.1 z * Wt t z y.1).symm
  W_ge := by
    refine ⟨∏ i : Z.S, (1 / (2 * (qs (FZ Z) i * (qs (FZ Z) i + 1))) : ℝ), ?_, fun t x y hy => ?_⟩
    · simpa using Crit.Walk.prodBound_pos (isRegularTrees (FZ Z)) 1
    · rw [← prod_pow]
      exact le_W (isRegularTrees (FZ Z)) fun i => by rw [dist_trees]; exact ⟨same₀ x y i, mem_ball₀.1 hy i⟩
  lat x := (lat x.1).toAddSubgroup
  lat_inS _ _ h := h.1
  lat_nrd _ _ h := isIntegral_nrd_of_mem_lat h
  lat_gen x := by
    obtain ⟨e, he, -, hv⟩ := exists_gen_lat x.2
    exact ⟨e, he, e.ne_zero, fun v hv' => hv ⟨v, hv'⟩, fun y hy b hb z hz e' =>
      mem_lat_of_smul hy hb.1 hb.2 (e' ▸ mul_mem_lat he hz)⟩
  lat_near r hr :=
    let ⟨n, h⟩ := exists_dst_le_of_mem_lat hr
    ⟨n, fun g x => h g.1 x.1⟩

/-- **The contract of `trees`.** -/
theorem trees : QuaternionKernel.Contract.Trees := fun Z hZ _ =>
  haveI := Split.of_reduced hZ
  ⟨⟨treeSys Z⟩, farGen Z⟩

end

end QuaternionKernel.Trees
