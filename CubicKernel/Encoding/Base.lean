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

public import CubicKernel.Base
public import CubicKernel.Encoding.Ind
public import CubicKernel.Encoding.Size

@[expose] public section

/-! # The base level -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

variable {q n p : ℕ} [NeZero q]

theorem unimod_cm {B : M3 ℤ} (hB : Unimod B) (n : ℕ) : Unimod (cm n B) :=
  ⟨by rw [cm, ← mmap_transpose, hB.1], by rw [cm, det_mmap, hB.2, map_one]⟩

theorem rd_mem_fr {B : M3 ℤ} [Fact p.Prime] (hp : p ∣ q) {y : Gq q} (hy : y ∈ iso q B) :
    rd p y ∈ fr (cm p B) (cm p B) := by
  refine mem_fr.2 ⟨det_rd hp y, ?_⟩
  have : cm q (pb (lf (mt y)) B) = cm q B := by
    rw [cm, cm_pb]; exact (congrArg (pb · _) (cm_lf _)).trans (mem_iso.1 hy)
  have := cm_congr hp this
  rwa [cm, cm_pb] at this

theorem rd_mul_eq (hc : n.Coprime p) {y z : Gq q} (h : rd n y = rd n z) (e : rd p y = rd p z) :
    rd (n * p) y = rd (n * p) z :=
  cm_eq_iff.2 fun i j => by
    push_cast
    exact (Nat.isCoprime_iff_coprime.2 hc).mul_dvd (cm_eq_iff.1 h i j) (cm_eq_iff.1 e i j)

/-- Reduction of an integral element. -/
def ofZ (q : ℕ) : SL3 ℤ →* Gq q := SpecialLinearGroup.map (zc (ZMod q))

theorem rd_ofZ (h : n ∣ q) (g : SL3 ℤ) : rd n (ofZ q g) = cm n g.1 := rd_eq h rfl

/-- Integral elements congruent to `1` modulo `n`. -/
def krZ {n : ℕ} : Subgroup (SL3 ℤ) := (SpecialLinearGroup.map (n := Fin 3) (zc (ZMod n))).ker

theorem exists_ofZ [Fact p.Prime] (hc : n.Coprime p) (g : SL3 (ZMod p)) :
    ∃ x ∈ krZ (n := n), SpecialLinearGroup.map (zc (ZMod p)) x = g := by
  have : (krZ (n := n)).map (SpecialLinearGroup.map (zc (ZMod p))) = ⊤ := by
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
    Nat.card (SL3 (ZMod p)) ≤ nc (n * p) (kr q n) := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have hn := (dvd_mul_right n p).trans hk
  have hp := (dvd_mul_left p n).trans hk
  choose x hx e using fun g : SL3 (ZMod p) => exists_ofZ hc g
  have e' : ∀ g, rd p (ofZ q (x g)) = g.1 := fun g => by rw [rd_ofZ hp]; exact congrArg Subtype.val (e g)
  refine card_le_card_of_injOn (fun g => rd (n * p) (ofZ q (x g))) (fun g _ => ?_)
    fun g _ g' _ h => Subtype.ext ?_
  · exact mem_image_of_mem _ (mem_kr.2 (by rw [rd_ofZ hn]; exact congrArg Subtype.val (hx g)))
  · rw [← e', ← e']; exact rd_congr (dvd_mul_left p n) h

theorem nc_one (T : Finset (Gq q)) (hT : T.Nonempty) : nc 1 T = 1 :=
  le_antisymm (card_le_one.2 fun _ _ _ _ => Subsingleton.elim _ _) (nc_pos hT)

/-- The base level: a product of distinct primes. -/
theorem base {B : M3 ℤ} (hB : Unimod B) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hq : ∏ p ∈ S, p ∣ q) :
    nc (∏ p ∈ S, p) (iso q B) * (∏ p ∈ S, p) ^ 2 * ∏ p ∈ S, so p ≤
      (∏ p ∈ S, sl2 p) * nc (∏ p ∈ S, p) (univ : Finset (Gq q)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [nc_one _ univ_nonempty, nc_one (iso q B) ⟨1, mem_iso.2 (by rw [mt_one, pb_one])⟩]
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
    have u' : nc ((∏ r ∈ S, r) * p) (ki q (∏ r ∈ S, r) B) ≤ so p :=
      (nc_le_of_code _ (rd p) _ (fun y hy => rd_mem_fr ((dvd_mul_left p _).trans hq)
        (mem_inter.1 hy).2) fun y hy z hz e => rd_mul_eq hc
          ((mem_kr.1 (mem_inter.1 hy).1).trans (mem_kr.1 (mem_inter.1 hz).1).symm) e).trans
        (card_fr_le_so (unimod_cm hB p))
    have v := (Nat.mul_le_mul_right _ (le_nc_cop hq hc)).trans (univ_step_ge hq)
    have u := u.trans (Nat.mul_le_mul_right _ u')
    have w := so_sq_le (p := p)
    generalize nc ((∏ r ∈ S, r) * p) (iso q B) = a1 at *
    generalize nc ((∏ r ∈ S, r) * p) (univ : Finset (Gq q)) = g1 at *
    generalize nc (∏ r ∈ S, r) (iso q B) = a0 at *
    generalize nc (∏ r ∈ S, r) (univ : Finset (Gq q)) = g0 at *
    generalize ∏ r ∈ S, r = n at *
    generalize ∏ r ∈ S, so r = s at *
    generalize ∏ r ∈ S, sl2 r = c at *
    generalize Nat.card (SL3 (ZMod p)) = l at *
    generalize so p = t at *
    generalize sl2 p = d at *
    calc a1 * (n * p) ^ 2 * (t * s) ≤ (t * a0) * (n * p) ^ 2 * (t * s) := by gcongr
      _ = (t ^ 2 * p ^ 2) * (a0 * n ^ 2 * s) := by ring
      _ ≤ (d * l) * (c * g0) := Nat.mul_le_mul w ih
      _ = d * c * (l * g0) := by ring
      _ ≤ _ := by gcongr

end

end CubicKernel.Arith.En
