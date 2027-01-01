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

public import QuaternionKernel.Embed.Global

/-!
# The binorm principle for two quadratic extensions

`c` is a product of a norm from `K(√a)` and a norm from `K(√b)` exactly when this holds at
every place. The proof reduces the statement to the embedding criterion for `(a, c)` and
`K(√(a b))`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Semilocal

open QuaternionKernel.Embed NumberField InfinitePlace Subgroup
open QuaternionKernel.Local (emb)

section Field

variable {K : Type*} [Field K] [CharZero K]

theorem isNorm_neg_self (a : K) : IsNorm a (-a) := ⟨0, 1, by ring⟩

theorem mem_sup_nrms {a b : K} {c : Kˣ} :
    c ∈ nrms a ⊔ nrms b ↔ ∃ m : Kˣ, IsNorm a m ∧ IsNorm b (c * m) := by
  rw [mem_sup]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩
    refine ⟨m, mem_nrms.1 hm, ?_⟩
    have := (mem_nrms.1 hn).mul (isNorm_sq b m)
    convert this using 1
    simp only [Units.val_mul]; ring
  · rintro ⟨m, hm, hn⟩
    refine ⟨m⁻¹, inv_mem (mem_nrms.2 hm), c * m, mem_nrms.2 hn, ?_⟩
    rw [mul_comm, mul_inv_cancel_right]

theorem sup_nrms_of_rep {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {c : Kˣ} (h : Rep a c (a * b)) :
    c ∈ nrms a ⊔ nrms b := by
  by_cases hsa : IsSquare a
  · exact mem_sup_left (mem_nrms.2 (isNorm_of_isSquare ha hsa _))
  by_cases hsb : IsSquare b
  · exact mem_sup_right (mem_nrms.2 (isNorm_of_isSquare hb hsb _))
  obtain ⟨x, y, z, h⟩ := h
  have hm : y ^ 2 - a * z ^ 2 ≠ 0 := fun h0 => by
    obtain ⟨rfl, rfl⟩ := sq_sub_mul_sq_eq_zero hsa h0
    exact hsb ⟨x, mul_left_cancel₀ ha (by linear_combination -h)⟩
  refine mem_sup_nrms.2 ⟨Units.mk0 _ hm * Units.mk0 (-a) (neg_ne_zero.2 ha), ?_, ?_⟩
  · exact IsNorm.mul ⟨y, z, rfl⟩ (isNorm_neg_self a)
  · refine ⟨a * x, a, ?_⟩
    simp only [Units.val_mul, Units.val_mk0]
    linear_combination (-a) * h

end Field

variable {K : Type} [Field K] [NumberField K]

/-- **The binorm principle.** -/
theorem mem_sup_nrms_of_forall {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {c : Kˣ}
    (hfin : ∀ v : QuaternionKernel.Squares.Pl K, c ∈ lnmF a v ⊔ lnmF b v)
    (hinf : ∀ w : InfinitePlace K, c ∈ lnmI a w ⊔ lnmI b w) : c ∈ nrms a ⊔ nrms b := by
  by_cases hab : IsSquare (a * b)
  · refine mem_sup_left (mem_nrms.2 (isNorm_of_forall_lnm ha c.ne_zero ?_))
    rw [Units.mk0_val]
    rintro (v | w)
    · have hle : lnmF b v ≤ lnmF a v := fun x hx => mem_lnmF.2
        (isNorm_left_of_isSquare_mul (emb_ne_zero v hb) (emb_ne_zero v ha) (mem_lnmF.1 hx)
          (by rw [← map_mul]; exact hab.map _))
      exact (sup_le le_rfl hle) (hfin v)
    · have hle : lnmI b w ≤ lnmI a w := fun x hx => mem_lnmI.2 ((mem_lnmI.1 hx).imp_left
        fun hs => (mem_iff_of_mul_mem (x := Units.mk0 a ha) (y := Units.mk0 b hb)
          (sqs_le_lsqI w (mem_sqs_units.2 hab))).2 hs)
      exact (sup_le le_rfl hle) (hinf w)
  refine sup_nrms_of_rep ha hb (rep_of_forall_place ha c.ne_zero hab (fun v hv hs => ?_)
    fun w hw h1 h2 => ?_)
  · have hs' : IsSquare (emb v b * emb v a) := by rw [mul_comm, ← map_mul]; exact hs
    have hle : lnmF b v ≤ lnmF a v := fun x hx => mem_lnmF.2
      (isNorm_left_of_isSquare_mul (emb_ne_zero v hb) (emb_ne_zero v ha) (mem_lnmF.1 hx)
        (by rwa [mul_comm]))
    exact hv (mem_lnmF.1 ((sup_le le_rfl hle) (hfin v)))
  · have hna : ¬ QuaternionKernel.Squares.SplitInf w a := fun h => absurd ((splitInf_iff hw a).1 h) h1.not_gt
    have hnc : c ∉ lsqI w := fun h => absurd ((splitInf_iff hw _).1 h) h2.not_gt
    have hA : lnmI a w = lsqI w := by unfold lnmI; exact ite_eq_right hna
    by_contra hpos
    have hnb : ¬ QuaternionKernel.Squares.SplitInf w b := fun h => by
      have := (splitInf_iff hw b).1 h
      rw [map_mul] at hpos
      exact hpos (mul_neg_of_neg_of_pos h1 this)
    have hB : lnmI b w = lsqI w := by unfold lnmI; exact ite_eq_right hnb
    have := hinf w
    rw [hA, hB, sup_idem] at this
    exact hnc this

end Semilocal
