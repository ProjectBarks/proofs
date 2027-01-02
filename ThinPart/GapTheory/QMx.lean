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

public import ThinPart.GapTheory.QSup

@[expose] public section

set_option linter.all false

/-!
# Matrix coordinates on a split quaternion algebra adapted to the standard order
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord M2 coord_smul bas trd_mul_bas gram_ne_zero star_eq_sub
  sc_mul trd_mul_comm equiv_det equiv_trace)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-- Matrix coordinates, sheared by `y`. -/
structure Mx (a b : K) where
  e : Q K a b ≃ₐ[K] M2 K
  y : K

namespace Mx

variable (E : Mx a b)

/-- The element with matrix `!![p, q; r, s]`. -/
def el (p q r s : K) : Q K a b :=
  E.e.symm !![p - q * E.y, q; E.y * (p - q * E.y) + (r - s * E.y), E.y * q + s]

theorem el_mul (p q r s p' q' r' s' : K) : E.el p q r s * E.el p' q' r' s' =
    E.el (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  rw [el, el, el, ← map_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem el_add (p q r s p' q' r' s' : K) :
    E.el p q r s + E.el p' q' r' s' = E.el (p + p') (q + q') (r + r') (s + s') := by
  rw [el, el, el, ← map_add]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem el_sub (p q r s p' q' r' s' : K) :
    E.el p q r s - E.el p' q' r' s' = E.el (p - p') (q - q') (r - r') (s - s') := by
  rw [el, el, el, ← map_sub]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem el_smul (c p q r s : K) :
    c • E.el p q r s = E.el (c * p) (c * q) (c * r) (c * s) := by
  rw [el, el, ← map_smul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem el_one : E.el 1 0 0 1 = 1 := by
  rw [el, ← map_one E.e.symm]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem nrd_el (p q r s : K) : nrd (E.el p q r s) = p * s - q * r := by
  rw [← equiv_det E.e, el, AlgEquiv.apply_symm_apply, det_fin_two_of]; ring

theorem trd_el (p q r s : K) : trd (E.el p q r s) = p + s := by
  rw [← equiv_trace E.e, el, AlgEquiv.apply_symm_apply, trace_fin_two_of]; ring

theorem el_star (p q r s : K) : star (E.el p q r s) = E.el s (-q) (-r) p := by
  rw [star_eq_sub, trd_el, ← mul_one (sc _), sc_mul, ← E.el_one, el_smul, el_sub]
  congr 1 <;> ring

theorem el_inj {p q r s p' q' r' s' : K} (h : E.el p q r s = E.el p' q' r' s') :
    p = p' ∧ q = q' ∧ r = r' ∧ s = s' := by
  have h' := E.e.symm.injective h
  have h00 : p - q * E.y = p' - q' * E.y := congrFun (congrFun h' 0) 0
  have h01 : q = q' := congrFun (congrFun h' 0) 1
  have h10 : E.y * (p - q * E.y) + (r - s * E.y) = E.y * (p' - q' * E.y) + (r' - s' * E.y) :=
    congrFun (congrFun h' 1) 0
  have h11 : E.y * q + s = E.y * q' + s' := congrFun (congrFun h' 1) 1
  subst h01
  have := sub_left_injective h00
  have := add_left_cancel h11
  subst_vars
  exact ⟨rfl, rfl, by linear_combination h10, rfl⟩

theorem exists_el (x : Q K a b) : ∃ p q r s, x = E.el p q r s := by
  set m := E.e x
  refine ⟨m 0 0 + m 0 1 * E.y, m 0 1, m 1 0 - E.y * m 0 0 + (m 1 1 - E.y * m 0 1) * E.y,
    m 1 1 - E.y * m 0 1, ?_⟩
  rw [el, AlgEquiv.eq_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [m] <;> ring

theorem el_comb (p q r s : K) : E.el p q r s =
    p • E.el 1 0 0 0 + q • E.el 0 1 0 0 + r • E.el 0 0 1 0 + s • E.el 0 0 0 1 := by
  simp only [el_smul, el_add]; congr 1 <;> ring

end Mx

/-- The denominator of a good idempotent. -/
def mu (a b : K) : K := 2 * a * b

theorem mu_ne (ha : a ≠ 0) (hb : b ≠ 0) : mu a b ≠ 0 := by simp [mu, ha, hb]

theorem mu_int (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) : IsIntegral ℤ (mu a b) :=
  ((intOfNat 2).mul ia).mul ib

theorem oq_bas (i : Fin 4) : OQ (bas i : Q K a b) := fun j => by
  rw [bas, QF.Algebra.coord_ofCoord, Pi.single_apply]
  split_ifs
  exacts [isIntegral_one, isIntegral_zero]

/-- Elements of the dual lattice are integral up to `mu`. -/
theorem oq_mu (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    {x : Q K a b} (h : ∀ z : Q K a b, OQ z → IsIntegral ℤ (trd (z * x))) : OQ (mu a b • x) :=
  fun i => by
  have hi := h _ (oq_bas i)
  rw [trd_mul_comm, trd_mul_bas] at hi
  rw [coord_smul]
  obtain ⟨c, hc, e⟩ : ∃ c : K, IsIntegral ℤ c ∧ mu a b = c * QF.Algebra.gram a b i := by
    fin_cases i
    · exact ⟨_, ia.mul ib, by simp [mu, QF.Algebra.gram]; ring⟩
    · exact ⟨_, ib, by simp [mu, QF.Algebra.gram]; ring⟩
    · exact ⟨_, ia, by simp [mu, QF.Algebra.gram]; ring⟩
    · exact ⟨_, isIntegral_one.neg, by simp [mu, QF.Algebra.gram]⟩
  rw [e, mul_assoc]; exact hc.mul hi

/-- An idempotent in the dual of the standard order, inside a given left ideal. -/
theorem exists_good_idem (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) {v w₀ : Q K a b}
    (hv : OQ v) (hw₀ : OQ w₀) (h0 : trd (w₀ * v) ≠ 0) :
    ∃ (w : Q K a b) (α : K), α ≠ 0 ∧ trd (w * v) = α ∧
      ∀ z : Q K a b, OQ z → IsIntegral ℤ (trd (z * (α⁻¹ • (w * v)))) := by
  let P : Ideal (𝓞 K) :=
    { carrier := {c | ∃ y : Q K a b, OQ y ∧ trd (y * v) = c}
      add_mem' := by
        rintro _ _ ⟨y, hy, e⟩ ⟨y', hy', e'⟩
        exact ⟨y + y', hy.add hy', by rw [add_mul, QF.Algebra.trd_add, e, e']; simp⟩
      zero_mem' := ⟨0, oq_zero, by simp⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, e⟩
        exact ⟨(c : K) • y, hy.smul c.2, by rw [smul_mul_assoc, QF.Algebra.trd_smul, e]; rfl⟩ }
  let α : 𝓞 K := ⟨_, (hw₀.mul ia ib hv).trd⟩
  have hα : α ∈ P := ⟨w₀, hw₀, rfl⟩
  obtain ⟨J, hJ⟩ : P ∣ Ideal.span {α} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hα)
  have key : ∀ c ∈ P * J, ∃ w : Q K a b, OQ w ∧ trd (w * v) = c ∧
      ∀ z : Q K a b, OQ z → InI (P * J) (trd (z * (w * v))) := by
    intro c hc
    refine Submodule.mul_induction_on hc ?_ ?_
    · rintro _ ⟨y, hy, e⟩ j hj
      refine ⟨(j : K) • y, hy.smul j.2, by rw [smul_mul_assoc, QF.Algebra.trd_smul, e]; simp [mul_comm],
        fun z hz => ⟨⟨_, ((hz.mul ia ib hy).mul ia ib hv).trd⟩ * j,
          Ideal.mul_mem_mul (show _ ∈ P from ⟨z * y, hz.mul ia ib hy, rfl⟩) hj, ?_⟩⟩
      change trd (z * y * v) * (j : K) = _
      rw [smul_mul_assoc, mul_smul_comm, QF.Algebra.trd_smul, ← mul_assoc z, mul_comm]
    · rintro _ _ ⟨w, hw, e, h⟩ ⟨w', hw', e', h'⟩
      refine ⟨w + w', hw.add hw', by rw [add_mul, QF.Algebra.trd_add, e, e']; simp,
        fun z hz => ?_⟩
      rw [add_mul, mul_add, QF.Algebra.trd_add]; exact (h z hz).add (h' z hz)
  obtain ⟨w, -, e, h⟩ := key α (hJ ▸ Ideal.mem_span_singleton_self α)
  refine ⟨w, α, h0, e, fun z hz => ?_⟩
  obtain ⟨c, hc, ec⟩ := h z hz
  rw [← hJ] at hc
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hc
  rw [mul_smul_comm, QF.Algebra.trd_smul, ← ec]
  change IsIntegral ℤ ((trd (w₀ * v))⁻¹ * (trd (w₀ * v) * (d : K)))
  rw [inv_mul_cancel_left₀ h0]; exact d.2

/-- Matrix coordinates in which the first idempotent is integral up to `mu`. -/
theorem exists_mx (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    (h : QF.Algebra.Splits a b) : ∃ E : Mx a b, OQ (E.el (mu a b) 0 0 0) := by
  obtain ⟨e⟩ := (QF.Algebra.splits_iff_equiv ha hb).1 h
  let E₀ : Mx a b := ⟨e, 0⟩
  obtain ⟨n, hn, hv⟩ := exists_denQ (E₀.el 0 0 1 0)
  obtain ⟨m, hm, hw⟩ := exists_denQ (E₀.el 0 1 0 0)
  rw [Mx.el_smul] at hv hw
  obtain ⟨w, α, hα, e1, h2⟩ := exists_good_idem ia ib hv hw (by
    rw [Mx.el_mul, Mx.trd_el]; simp [hn.ne', hm.ne'])
  obtain ⟨p, q, r, s, rfl⟩ := E₀.exists_el w
  simp only [Mx.el_mul, Mx.trd_el, Mx.el_smul] at e1 h2
  have h3 := oq_mu ha hb ia ib h2
  rw [Mx.el_smul] at h3
  refine ⟨⟨e, s * n / α⟩, ?_⟩
  have e2 : α⁻¹ * (q * n) = 1 := by rw [inv_mul_eq_one₀ hα, ← e1]; ring
  convert h3 using 1
  simp only [Mx.el, E₀]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp
  all_goals first | ring1 | linear_combination (-mu a b) * e2

end

end GapTheory
