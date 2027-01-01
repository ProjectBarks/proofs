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

public import OddDegreeKernel.Density.Ind
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import all OddDegreeKernel.Density.Ind
import all TauCeti.Algebra.Group.Subgroup.Centralizer
import all TauCeti.Algebra.Group.Torsion
import all TauCeti.LinearAlgebra.Matrix.Diagonal
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-! # The base level -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.D

open Matrix Finset Inputs
open LayerPart.Pencil (so orth mem_orth card_orth two_ne so_sq_le)

attribute [local instance] Classical.propDecidable

noncomputable section

/-- A bound for the order of `SO_{2r+1}(𝔽_p)`. -/
def so' (r p : ℕ) : ℕ := if p = 2 then 2 ^ ((2 * r + 1) * (2 * r + 1)) else so p r

/-- Slack at `p = 2`. -/
def sl2 (r p : ℕ) : ℕ :=
  if p = 2 then (2 ^ ((2 * r + 1) * (2 * r + 1))) ^ 2 * 2 ^ (2 * r) else 1

theorem prod_sl2_le (r : ℕ) (S : Finset ℕ) : ∏ p ∈ S, sl2 r p ≤ sl2 r 2 := by
  unfold sl2
  rw [prod_ite_eq', ite_eq_left rfl]
  split_ifs
  · exact le_rfl
  · exact Nat.mul_pos (by positivity) (by positivity)

theorem card_le_so' {r p : ℕ} [hp : Fact p.Prime] {A : Mat (2 * r + 1) (ZMod p)} (hA : Unimod A)
    (SO : Finset (Mat (2 * r + 1) (ZMod p))) (hSO : ∀ g ∈ SO, g.det = 1 ∧ pb g A = A) :
    SO.card ≤ so' r p := by
  unfold so'
  split_ifs with h2
  · subst h2
    exact (card_le_univ _).trans (le_of_eq (by
      rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod, Nat.card_fin]))
  have hSO' : 2 * SO.card ≤ 2 * so p r := by
    rw [← card_orth h2 hA.1 (by simp [hA.2])]
    have hne : (1 : ZMod p) ≠ -1 := fun h => two_ne h2 (by linear_combination h)
    have hdisj : Disjoint SO (SO.image (- ·)) := by
      rw [Finset.disjoint_left]; rintro g hg hg'
      obtain ⟨g', hg'', rfl⟩ := mem_image.1 hg'
      have h1 := (hSO _ hg).1
      rw [det_neg, (hSO g' hg'').1, Fintype.card_fin, Odd.neg_one_pow ⟨r, rfl⟩,
        mul_one] at h1
      exact hne h1.symm
    have hsub : SO ∪ SO.image (- ·) ⊆ orth A := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact mem_orth.2 (hSO g hg).2
      · obtain ⟨g', hg'', rfl⟩ := mem_image.1 hg
        have := (hSO g' hg'').2
        rw [mem_orth]; simpa [pb] using this
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective] at this
    omega
  omega

theorem so'_sq_le {r p : ℕ} [hp : Fact p.Prime] :
    so' r p ^ 2 * p ^ (2 * r) ≤ sl2 r p * Nat.card (SLn (2 * r + 1) (ZMod p)) := by
  unfold so' sl2
  split_ifs with h2
  · subst h2
    exact Nat.le_mul_of_pos_right _ Nat.card_pos
  rw [one_mul, Matrix.card_SL_field, ZMod.card,
    Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.out.one_lt)]
  exact so_sq_le p r hp.out.pos

variable {r q n p : ℕ} [NeZero q]

theorem unimod_cm {B : Mat (2 * r + 1) ℤ} (hB : Unimod B) (n : ℕ) : Unimod (cm n B) :=
  LayerPart.Lift.unimod_castM _ hB

theorem rd_mem_fr {B : Mat (2 * r + 1) ℤ} [Fact p.Prime] (hp : p ∣ q) {y : Gq (2 * r + 1) q} (hy : y ∈ iso _ q B) :
    (rd p y).det = 1 ∧ pb (rd p y) (cm p B) = cm p B := by
  refine ⟨det_rd hp y, ?_⟩
  have : cm q (pb (lf (mt y)) B) = cm q B := by
    rw [cm, cm_pb]; exact (congrArg (pb · _) (cm_lf _)).trans (mem_iso.1 hy)
  have := cm_congr hp this
  rwa [cm, cm_pb] at this

theorem rd_mul_eq (hc : n.Coprime p) {y z : Gq (2 * r + 1) q} (h : rd n y = rd n z) (e : rd p y = rd p z) :
    rd (n * p) y = rd (n * p) z :=
  cm_eq_iff.2 fun i j => by
    push_cast
    exact (Nat.isCoprime_iff_coprime.2 hc).mul_dvd (cm_eq_iff.1 h i j) (cm_eq_iff.1 e i j)

/-- Reduction of an integral element. -/
def ofZ (q : ℕ) : SLn (2 * r + 1) ℤ →* Gq (2 * r + 1) q := SpecialLinearGroup.map (zc (ZMod q))

theorem rd_ofZ (h : n ∣ q) (g : SLn (2 * r + 1) ℤ) : rd n (ofZ q g) = cm n g.1 := rd_eq h rfl

/-- Integral elements congruent to `1` modulo `n`. -/
def krZ {n : ℕ} : Subgroup (SLn (2 * r + 1) ℤ) := (SpecialLinearGroup.map (n := Fin (2 * r + 1)) (zc (ZMod n))).ker

theorem exists_ofZ [Fact p.Prime] (hc : n.Coprime p) (g : SLn (2 * r + 1) (ZMod p)) :
    ∃ x ∈ krZ (n := n), SpecialLinearGroup.map (zc (ZMod p)) x = g := by
  have : (krZ (r := r) (n := n)).map (SpecialLinearGroup.map (zc (ZMod p))) = ⊤ := by
    rw [eq_top_iff, ← SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    have hn : (n : ZMod p) ≠ 0 := fun h =>
      (Fact.out : p.Prime).one_lt.ne' (hc.symm.eq_one_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 h))
    set t : ℤ := ((c / n).val : ℤ)
    have ht : ((n * t : ℤ) : ZMod p) = c := by simp [t]; field_simp
    refine ⟨SpecialLinearGroup.transvection hij (n * t), ?_, ?_⟩
    · change SpecialLinearGroup.map _ _ = 1
      rw [SpecialLinearGroup.map_transvection]; simp
    · rw [SpecialLinearGroup.map_transvection]
      change SpecialLinearGroup.transvection hij ((n * t : ℤ) : ZMod p) = _
      rw [ht]; rfl
  exact (Subgroup.mem_map.1 (this ▸ Subgroup.mem_top g))

theorem le_nc_cop [Fact p.Prime] (hk : n * p ∣ q) (hc : n.Coprime p) :
    Nat.card (SLn (2 * r + 1) (ZMod p)) ≤ nc (n * p) (kr (2 * r + 1) q n) := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have hn := (dvd_mul_right n p).trans hk
  have hp := (dvd_mul_left p n).trans hk
  choose x hx e using fun g : SLn (2 * r + 1) (ZMod p) => exists_ofZ hc g
  have e' : ∀ g, rd p (ofZ q (x g)) = g.1 := fun g => by rw [rd_ofZ hp]; exact congrArg Subtype.val (e g)
  refine card_le_card_of_injOn (fun g => rd (n * p) (ofZ q (x g))) (fun g _ => ?_)
    fun g _ g' _ h => Subtype.ext ?_
  · exact mem_image_of_mem _ (mem_kr.2 (by rw [rd_ofZ hn]; exact congrArg Subtype.val (hx g)))
  · rw [← e', ← e']; exact rd_congr (dvd_mul_left p n) h

theorem nc_one (T : Finset (Gq (2 * r + 1) q)) (hT : T.Nonempty) : nc 1 T = 1 :=
  le_antisymm (card_le_one.2 fun _ _ _ _ => Subsingleton.elim _ _) (nc_pos hT)

/-- The base level: a product of distinct primes. -/
theorem base {B : Mat (2 * r + 1) ℤ} (hB : Unimod B) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hq : ∏ p ∈ S, p ∣ q) :
    nc (∏ p ∈ S, p) (iso _ q B) * (∏ p ∈ S, p) ^ (2 * r) * ∏ p ∈ S, so' r p ≤
      (∏ p ∈ S, sl2 r p) * nc (∏ p ∈ S, p) (univ : Finset (Gq (2 * r + 1) q)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [nc_one _ univ_nonempty, nc_one (iso _ q B) ⟨1, mem_iso.2 (by rw [mt_one, pb_one])⟩]
  | insert p S hpS ih =>
    rw [prod_insert hpS] at hq
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have := Fact.mk (hS p (mem_insert_self _ _))
    have hp : p.Prime := Fact.out
    have hc : (∏ r ∈ S, r).Coprime p := Nat.Coprime.prod_left fun r hr =>
      (Nat.coprime_primes (hS' r hr) hp).2 fun e => hpS (e ▸ hr)
    have ih := ih hS' ((dvd_mul_left _ p).trans hq)
    simp only [prod_insert hpS]
    rw [mul_comm p] at hq ⊢
    have u := iso_step_le (B := B) hq
    have u' : nc ((∏ r ∈ S, r) * p) (ki _ q (∏ r ∈ S, r) B) ≤ so' r p :=
      (nc_le_of_code _ (rd p) ((univ : Finset (Mat (2 * r + 1) (ZMod p))).filter fun g => g.det = 1 ∧ pb g (cm p B) = cm p B)
        (fun y hy => mem_filter.2 ⟨mem_univ _, rd_mem_fr ((dvd_mul_left p _).trans hq)
        (mem_inter.1 hy).2⟩) fun y hy z hz e => rd_mul_eq hc
          ((mem_kr.1 (mem_inter.1 hy).1).trans (mem_kr.1 (mem_inter.1 hz).1).symm) e).trans
        (card_le_so' (unimod_cm hB p) _ fun g hg => (mem_filter.1 hg).2)
    have v := (Nat.mul_le_mul_right _ (le_nc_cop (r := r) hq hc)).trans (univ_step_ge (d := 2 * r + 1) hq)
    have u := u.trans (Nat.mul_le_mul_right _ u')
    have w := so'_sq_le (r := r) (p := p)
    generalize nc ((∏ r ∈ S, r) * p) (iso _ q B) = a1 at *
    generalize nc ((∏ r ∈ S, r) * p) (univ : Finset (Gq (2 * r + 1) q)) = g1 at *
    generalize nc (∏ r ∈ S, r) (iso _ q B) = a0 at *
    generalize nc (∏ r ∈ S, r) (univ : Finset (Gq (2 * r + 1) q)) = g0 at *
    generalize ∏ r ∈ S, r = n at *
    generalize ∏ p ∈ S, so' r p = s at *
    generalize ∏ p ∈ S, sl2 r p = c at *
    generalize Nat.card (SLn (2 * r + 1) (ZMod p)) = l at *
    generalize so' r p = t at *
    generalize sl2 r p = d at *
    calc a1 * (n * p) ^ (2 * r) * (t * s) ≤ (t * a0) * (n * p) ^ (2 * r) * (t * s) := by gcongr
      _ = (t ^ 2 * p ^ (2 * r)) * (a0 * n ^ (2 * r) * s) := by ring
      _ ≤ (d * l) * (c * g0) := Nat.mul_le_mul w ih
      _ = d * c * (l * g0) := by ring
      _ ≤ _ := by gcongr

end

end DirectPart.D
