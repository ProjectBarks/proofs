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

public import OddDegreeKernel.NonabelianLayers.Cycles

/-!
# The linear algebra of the rank bound

A family of independent subspaces `Z x`, `x ∈ G`, permuted by two operators `t`
and `s` through multiplication by `a` and `b`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.AB

open LayerPart.NA

open Finset Module

variable {G : Type*} [CommGroup G] [Fintype G] {k V : Type*} [Field k] [AddCommGroup V]
  [Module k V]

/-- The sum of `t^j w` over one period. -/
def orbitSum (t : Module.End k V) (r : ℕ) (w : V) : V := ∑ j ∈ range r, (t ^ j) w

theorem orbitSum_fixed {t : Module.End k V} {r : ℕ} {w : V} (h : (t ^ r) w = w) :
    t (orbitSum t r w) = orbitSum t r w := by
  have h1 := sum_range_succ' (fun j => (t ^ j) w) r
  rw [sum_range_succ, h] at h1
  simp only [pow_zero, Module.End.one_apply] at h1
  rw [orbitSum, map_sum]
  simp only [pow_succ', Module.End.mul_apply] at h1
  exact (add_right_cancel h1).symm

theorem pow_apply_mem {Z : G → Submodule k V} {t : Module.End k V} {a : G}
    (ht : ∀ x, ∀ w ∈ Z x, t w ∈ Z (a * x)) (j : ℕ) {x : G} {w : V} (hw : w ∈ Z x) :
    (t ^ j) w ∈ Z (a ^ j * x) := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    rw [pow_succ' t, Module.End.mul_apply, pow_succ' a, mul_assoc]; exact ht _ _ ih

/-- A sum of vectors in distinct components vanishes only if each term does. -/
theorem eq_zero_of_sum_eq_zero {ι : Type*} {Z : G → Submodule k V} (hZ : iSupIndep Z)
    (S : Finset ι) (f : ι → G) (hf : Set.InjOn f S) (w : ι → V) (hw : ∀ i ∈ S, w i ∈ Z (f i))
    (h : ∑ i ∈ S, w i = 0) : ∀ i ∈ S, w i = 0 := by
  classical
  let g : G → V := fun x => ∑ i ∈ S, if f i = x then w i else 0
  have hg : ∀ i ∈ S, g (f i) = w i := fun i hi => by
    simp only [g]
    rw [sum_eq_single i (fun j hj hne => ite_eq_right fun e => hne (hf hj hi e))
      (fun e => absurd hi e), ite_eq_left rfl]
  have hgm : ∀ x, g x ∈ Z x := fun x => Submodule.sum_mem _ fun i hi => by
    split_ifs with e
    · exact e ▸ hw i hi
    · exact zero_mem _
  have hs : ∑ x ∈ S.image f, g x = 0 := by
    rw [sum_image hf, ← h]; exact sum_congr rfl hg
  intro i hi
  rw [← hg i hi]
  exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Z).1 hZ _ g (fun x _ => hgm x) hs _
    (mem_image_of_mem f hi)

/-- **The rank bound**, abstract form. If `t` permutes the independent nonzero subspaces `Z x`
along the cycles of `a`, `t^(orderOf a)` fixes them, and `s` moves
every cycle, then `s - 1` has rank at least `n/3` on the fixed space of `t`, `n` the number
of cycles. -/
theorem exists_rank_sub_one [FiniteDimensional k V] {Z : G → Submodule k V} (hZ : iSupIndep Z)
    (hne : ∀ x, Z x ≠ ⊥) {t s : Module.End k V} {a b : G}
    (ht : ∀ x, ∀ w ∈ Z x, t w ∈ Z (a * x)) (hs : ∀ x, ∀ w ∈ Z x, s w ∈ Z (b * x))
    (hfix : ∀ x, ∀ w ∈ Z x, (t ^ orderOf a) w = w)
    (hba : b ∉ Subgroup.zpowers a) :
    ∃ W : Submodule k V, W ≤ LinearMap.range ((s - 1) ∘ₗ (LinearMap.ker (t - 1)).subtype) ∧
      Nat.card (G ⧸ Subgroup.zpowers a) ≤ 3 * finrank k W := by
  classical
  have : Fintype (G ⧸ Subgroup.zpowers a) := Fintype.ofFinite _
  obtain ⟨S, hS, hcard⟩ := exists_matching (cycPerm a b)
  rw [filter_true_of_mem fun c _ => cycPerm_ne hba c, card_univ] at hcard
  choose w hw hw0 using fun x => (Submodule.ne_bot_iff (Z x)).1 (hne x)
  set r := orderOf a with hr
  have hr0 : 0 < r := orderOf_pos a
  let u : S → V := fun c => orbitSum t r (w c.1.out)
  have hu : ∀ c, u c ∈ LinearMap.ker (t - 1) := fun c => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    exact orbitSum_fixed (hfix _ _ (hw _))
  let f : S → V := fun c => (s - 1) (u c)
  have hli : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro l hl c
    -- index the terms by (c, side, j)
    let pt : S × Bool × Fin r → G := fun p =>
      (if p.2.1 then b else 1) * (a ^ (p.2.2 : ℕ) * p.1.1.out)
    let val : S × Bool × Fin r → V := fun p =>
      if p.2.1 then l p.1 • s ((t ^ (p.2.2 : ℕ)) (w p.1.1.out))
      else -(l p.1 • (t ^ (p.2.2 : ℕ)) (w p.1.1.out))
    have hsum : ∑ p, val p = 0 := by
      rw [← hl, Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [val, f, u, orbitSum, ite_true, Bool.false_eq_true, ite_false,
        LinearMap.sub_apply, Module.End.one_apply, map_sum, smul_sub, smul_sum,
        sum_neg_distrib, ← sub_eq_add_neg]
      rw [Fin.sum_univ_eq_sum_range (fun j => l c • s ((t ^ j) (w c.1.out))),
        Fin.sum_univ_eq_sum_range (fun j => l c • (t ^ j) (w c.1.out)), sum_sub_distrib]
    have hcy : ∀ p, ((pt p : G) : G ⧸ Subgroup.zpowers a) =
        if p.2.1 then cycPerm a b p.1.1 else p.1.1 := by
      rintro ⟨c, _ | _, j⟩
      · simp only [pt, Bool.false_eq_true, ite_false, one_mul, cycle_pow_mul,
          QuotientGroup.out_eq']
      · simp only [pt, ite_true]
        rw [← cycPerm_apply a b, cycle_pow_mul, QuotientGroup.out_eq']

    have hpowinj : ∀ i j : Fin r, a ^ (i : ℕ) = a ^ (j : ℕ) → i = j := fun i j h =>
      Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 h)
    have hinj : Function.Injective pt := by
      intro p p' h
      have hc := congrArg (QuotientGroup.mk (s := Subgroup.zpowers a)) h
      rw [hcy, hcy] at hc
      obtain ⟨⟨c, hc1⟩, _ | _, i⟩ := p <;> obtain ⟨⟨d, hd1⟩, _ | _, j⟩ := p' <;>
        simp at hc
      · subst hc; simp only [pt, Bool.false_eq_true, ite_false, mul_right_inj,
          mul_left_inj] at h; rw [hpowinj i j h]
      · exact absurd (hc ▸ hc1) (hS d hd1).2
      · exact absurd (hc ▸ hd1) (hS c hc1).2
      · subst hc; simp only [pt, ite_true, mul_right_inj, mul_left_inj] at h
        rw [hpowinj i j h]
    have hmem : ∀ p ∈ (univ : Finset _), val p ∈ Z (pt p) := by
      rintro ⟨c, _ | _, j⟩ _
      · simpa [val, pt] using (Z _).neg_mem ((Z _).smul_mem (l c)
          (pow_apply_mem ht j (hw c.1.out)))
      · simpa [val, pt] using (Z _).smul_mem (l c) (hs _ _ (pow_apply_mem ht j (hw c.1.out)))
    have := eq_zero_of_sum_eq_zero hZ univ pt hinj.injOn val hmem hsum (c, false, ⟨0, hr0⟩)
      (mem_univ _)
    simpa [val, hw0] using this
  refine ⟨Submodule.span k (Set.range f), Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; exact ⟨⟨u c, hu c⟩, rfl⟩
  · rw [finrank_span_eq_card hli, Fintype.card_coe, Nat.card_eq_fintype_card]; exact hcard

end LayerPart.AB
