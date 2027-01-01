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

public import FunctionFieldKernel.Squares.Poly
public import FunctionFieldKernel.Squares.Detect

/-!
# A good element in a fresh square class
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace SquareClasses

open KernelCore IsDedekindDomain Polynomial UniqueFactorizationMonoid
open scoped Classical

noncomputable section

/-- The descent of `UnitDescent.Ctx.exists_new`, with an arbitrary witness for the pole at `P`. -/
theorem exists_new' {F : Type} [Field F] [Finite F] {Z : UnitDescent.Ctx F} {τ σ : UnitDescent.El F}
    (hτ : Z.nm τ ≠ 0) (hσ : Z.Good σ) (hσP : 0 < Z.pP σ) :
    ∃ α, Z.Good α ∧ ¬ Z.Triv α ∧ ¬ Z.Triv (Z.mul α τ) := by
  obtain ⟨m, hm⟩ := Z.even
  obtain ⟨x, y, hy, hxy⟩ := Polys.pell Z.two Z.mon (hm.trans (two_mul m).symm) Z.ns
  have hI : Z.Int 0 (x, y) := by
    rw [UnitDescent.Ctx.Int, show Z.nm (x, y) = 1 from hxy]; exact ⟨one_dvd _, one_dvd _⟩
  obtain ⟨u, ⟨gu, u0, u1⟩, umin⟩ := UnitDescent.Ctx.exists_min (f := Z.pI)
    (A := fun α => Z.Good α ∧ Z.pP α = 0 ∧ 0 < Z.pI α)
    ⟨(x, y), ⟨by rw [show Z.nm (x, y) = 1 from hxy]; exact one_ne_zero, 0, hI⟩,
      Nat.le_zero.1 (UnitDescent.Ctx.pP_le hI), UnitDescent.Ctx.pI_pos hy hxy⟩
  obtain ⟨a, ⟨ga, a1⟩, amin⟩ := UnitDescent.Ctx.exists_min (f := Z.pP)
    (A := fun α => Z.Good α ∧ 0 < Z.pP α) ⟨σ, hσ, hσP⟩
  have nP : ∀ β, Z.Good β → Z.pP β = Z.pP a → ¬ Z.Triv β := fun β gβ e t => by
    obtain ⟨δ, gδ, e1, -⟩ := UnitDescent.Ctx.half gβ t
    have := amin δ ⟨gδ, by omega⟩
    omega
  have nu : ¬ Z.Triv u := fun t => by
    obtain ⟨δ, gδ, e1, e2⟩ := UnitDescent.Ctx.half gu t
    have := umin δ ⟨gδ, by omega, by omega⟩
    omega
  by_cases hu : Z.Triv (Z.mul u τ)
  · exact ⟨a, ga, nP a ga rfl, fun ha => nP _ (ga.mul gu) (UnitDescent.Ctx.pP_mul ga gu u0)
      (UnitDescent.Ctx.triv_trans hτ ha hu)⟩
  · exact ⟨u, gu, nu, hu⟩

variable {K : Type} [Field K] [FFld K] [RatF K]

theorem exists_nonsq_fq : ∃ ε : Fq K, ¬ IsSquare ε := by
  have := Fintype.ofFinite (Fq K)
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := Fq K) FFld.odd
  exact ⟨a, quadraticChar_neg_one_iff_not_isSquare.1 ha⟩

/-- `f = D s²` with `D` monic squarefree of even degree. -/
theorem exists_norm_form {f : Pol K} (hf : f ≠ 0) (h : InfSq (pk f)) :
    ∃ D s : Pol K, D.Monic ∧ Squarefree D ∧ Even D.natDegree ∧ s ≠ 0 ∧ f = D * (s * s) := by
  obtain ⟨he, hl⟩ := of_infSq hf h
  obtain ⟨ε, hε⟩ := exists_nonsq_fq (K := K)
  obtain ⟨i, D, s, hi, hD, hsq, rfl⟩ := Polys.exists_kernel hε hf
  have hs : s ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hf)
  have hss := mul_ne_zero hs hs
  have hC : C (ε ^ i) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ (Polys.eps_ne hε))
  rw [natDegree_mul (mul_ne_zero hC hD.ne_zero) hss, natDegree_mul hC hD.ne_zero,
    natDegree_C, natDegree_mul hs hs] at he
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hD.leadingCoeff,
    mul_one] at hl
  interval_cases i
  · obtain ⟨m, hm⟩ := he
    exact ⟨D, s, hD, hsq, ⟨m - s.natDegree, by omega⟩, hs, by simp⟩
  · obtain ⟨r, hr⟩ := hl
    have := leadingCoeff_ne_zero.2 hs
    exact absurd ⟨r / s.leadingCoeff, by rw [pow_one] at hr; field_simp; linear_combination hr⟩ hε

theorem intAt_div_pk (v : Pl K) {f g : Pol K} {k : ℕ} {P : Pol K} (hP : Polys.IsPl P)
    (hne : gen v ≠ P) (hf : f ≠ 0) (h : f ∣ P ^ k * g) : IntAt v (pk g / pk f) := by
  by_cases hg : g = 0
  · rw [hg, map_zero, zero_div]; exact intAt_zero v
  apply intAt_of_nonneg
  rw [ord_div v (pk_ne.2 hg) (pk_ne.2 hf), ord_pk v hg, ord_pk v hf]
  have hPk : P ^ k ≠ 0 := pow_ne_zero _ hP.2.ne_zero
  have := UnitDescent.ord_le_of (isPl_gen v) (mul_ne_zero hPk hg) h
  rw [Polys.ord_mul _ hPk hg, Polys.ord_pow,
    Polys.ord_eq_zero hP.2.ne_zero ((isPl_gen v).not_dvd hP hne)] at this
  omega

/-- **Lemma 4.** -/
theorem exists_fresh {f : Pol K} {v : Pl K} (hns : ¬ IsSquare (pk f)) (hinf : InfSq (pk f))
    (hv : SqAt v (pk f)) {τ : QF (pk f)} (hτ : nm τ ≠ 0) :
    ∃ α : QF (pk f), Good {v} α ∧ ¬ IsSquare (nm α) ∧ ¬ IsSquare (nm (α * τ)) ∧
      ¬ IsSquare (nm (α * rt (pk f))) ∧ ¬ IsSquare (nm (α * (τ * rt (pk f)))) := by
  have hf : f ≠ 0 := pk_ne.1 (hv.ne_zero v)
  obtain ⟨D, s, hD, hsq, he, hs, rfl⟩ := exists_norm_form hf hinf
  have hD0 := hD.ne_zero
  have hs' := pk_ne.2 hs
  have ef : pk (D * (s * s)) = pk D * (pk s * pk s) := by simp
  have hns' : ¬ IsSquare D := fun h => hns (by rw [ef, isSquare_mul_iff hs']; exact isSquare_pk.2 h)
  have hvD : SqAt v (pk D) := by rwa [ef, sqAt_mul_sq v hs'] at hv
  have hPD : ¬ gen v ∣ D := fun h => by
    obtain ⟨i, hi⟩ := hvD.even v
    rw [ord_pk v hD0] at hi
    have := UnitDescent.ord_pos_of (isPl_gen v) hD0 h
    have := Polys.ord_le_one (w := gen v) hsq
    omega
  obtain ⟨r₀, hr₀⟩ := (resSq_pk v D).1 ((sqAt_coe_iff v (mt (mem_iff_dvd v D).1 hPD)).1 hvD)
  let Z : UnitDescent.Ctx (Fq K) := ⟨D, gen v, two_ne_fq, neg_one_sq, hsq, hD, he, hns', isPl_gen v, hPD⟩
  obtain ⟨σ, hσ, hσP⟩ := UnitDescent.Ctx.exists_pole (Z := Z) hr₀
  -- transport `τ`
  obtain ⟨a, b, hb, ea⟩ := exists_frac_pk τ.re
  obtain ⟨a', b', hb', ea'⟩ := exists_frac_pk (τ.im * pk s)
  let τ' : UnitDescent.El (Fq K) := (a * b', a' * b)
  have eτ : pk (Z.nm τ') = nm τ * (pk (b * b') * pk (b * b')) := by
    change pk (a * b' * (a * b') - D * (a' * b * (a' * b))) = _
    simp only [map_sub, map_mul, ← ea, ← ea', nm]
    ring
  have hbb : pk (b * b') ≠ 0 := pk_ne.2 (mul_ne_zero hb hb')
  have hτ0 : Z.nm τ' ≠ 0 := fun e => mul_ne_zero hτ (mul_ne_zero hbb hbb) (by
    rw [← eτ, e, map_zero])
  obtain ⟨α, gα, t1, t2⟩ := exists_new' hτ0 hσ hσP
  let β : QF (pk (D * (s * s))) := ⟨pk α.1, pk α.2 / pk s⟩
  have eβ : pk α.1 * pk α.1 - pk (D * (s * s)) * (pk α.2 / pk s * (pk α.2 / pk s)) =
      pk (Z.nm α) := by
    change _ = pk (α.1 * α.1 - D * (α.2 * α.2))
    simp only [map_sub, map_mul]; field_simp
  have nβ : nm β = pk (Z.nm α) := eβ
  have n0 : nm β ≠ 0 := nβ ▸ pk_ne.2 gα.1
  have nD : nm (rt (pk (D * (s * s)))) = -1 * (pk D * (pk s * pk s)) := by rw [nm_rt, ef]; ring
  have key : ∀ (x : K) (g : Pol K) (c : K), c ≠ 0 → pk g = x * (c * c) → ¬ (IsSquare g ∨ IsSquare (g * Z.D)) →
      ¬ IsSquare x ∧ ¬ IsSquare (x * nm (rt (pk (D * (s * s))))) := by
    intro x g c hc e t
    rw [not_or, ← isSquare_pk (K := K), ← isSquare_pk (K := K), map_mul, e] at t
    refine ⟨fun h => t.1 ((isSquare_mul_iff hc).2 h), fun h => t.2 ?_⟩
    rw [nD] at h
    have h' := h.mul (neg_one_sq' (K := K))
    rw [show x * (-1 * (pk D * (pk s * pk s))) * -1 = x * pk D * (pk s * pk s) by ring,
      isSquare_mul_iff hs'] at h'
    rw [show x * (c * c) * pk Z.D = x * pk D * (c * c) by change _ * pk D = _; ring,
      isSquare_mul_iff hc]
    exact h'
  obtain ⟨k1, k3⟩ := key (nm β) (Z.nm α) 1 one_ne_zero (by rw [nβ]; ring) t1
  obtain ⟨k2, k4⟩ := key (nm (β * τ)) (Z.nm (Z.mul α τ')) _ hbb (by
    rw [Z.nm_mul, map_mul, eτ, nm_mul, nβ]; ring) t2
  refine ⟨β, ⟨n0, fun w hw => ?_⟩, k1, k2, by rwa [nm_mul], by rwa [nm_mul, nm_mul, ← mul_assoc,
    ← nm_mul]⟩
  obtain ⟨k, hk, -⟩ := gα.2
  have e : trq β = 2 * (pk (Z.tr α) / pk (Z.nm α)) := by
    rw [trq, quo_re, nβ]
    change 2 * ((pk α.1 * pk α.1 + pk (D * (s * s)) * (pk α.2 / pk s * (pk α.2 / pk s))) / _) =
      2 * (pk (α.1 * α.1 + D * (α.2 * α.2)) / _)
    congr 2
    simp only [map_add, map_mul]; field_simp
  rw [e]
  exact (intAt_ofNat w 2).mul w (intAt_div_pk w (isPl_gen v)
    (fun e => hw (by rw [gen_inj e]; simp)) gα.1 hk)

end

end SquareClasses
