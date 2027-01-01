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

public import GapLabelling.Arith.DatMain

@[expose] public section

section
noncomputable section

namespace GapLabelling.Arith.Dat

open GapLabelling.Shared GapLabelling.Oper Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory

lemma ct_diag {D : Type} [DecidableEq D] (K : Ctx D) (l s : Fin 3) (c : Cell D) :
    pent K.L (navOf K.R) .ct l s c c (incl 0 1) 0 = ((K.P l s c).card : ℂ)⁻¹ := by
  unfold pent
  split_ifs with h
  · change incl  0 (((K.P l s c).card : ℂ)⁻¹ * (incl (0 : ℕ) (1 : ℂ) : Fib) 0) 0 = _
    simp
  · have : K.P l s c = ∅ := pat_empty _ fun e => h (K.mem_self e)
    simp [this]

section Trace
variable {o : Off} (S : Surf o) (M : Model) (L : LocFam M.sq)

lemma on_zero (t : Fin S.n) (p : Pl) : On S p (t, 0) ↔ (S.st t p).isSome := by
  simp [On, linksAt]

/-- The diagonal coefficient of `c i`. -/
def dc (i : Fin 3) (t : Ty S.n) (p : Pl) : ℂ := (pOp S M L .ct i).ker.dco t 0 p

lemma int_dc (i : Fin 3) (t : Ty S.n) : Integrable (dc S M L i t) :=
  integrable_cutC ((pOp S M L .ct i).ker.isCut_dco t 0)

lemma dc_on (i : Fin 3) {p : Pl} (d : Dt S p) (c : Fin 4 × Fin 4) (s : Fin 3) :
    (pOp S M L .ct i).ker.k p (emb S (d, c) s) (emb S (d, c) s) (incl 0 1) 0 =
      ((pat (rsys S p) i s (d, c)).card : ℂ)⁻¹ := by
  change (mkKer S _ _ (pE_ok S M L .ct i)).k p _ _ _ _ = _
  rw [mkKer_k, pE, if_pos rfl, pent_up]
  exact ct_diag (ctx S M L p) i s (d, c)

/-- Sum of the diagonal coefficients of one dart type. -/
def dsum (i : Fin 3) (t : Fin S.n) (p : Pl) : ℂ := ∑ c : Fin 4 × Fin 4, ∑ s : Fin 3,
  dc S M L i (t, c, s) p

lemma int_dsum (i : Fin 3) (t : Fin S.n) : Integrable (dsum S M L i t) :=
  integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun s _ => int_dc S M L i _

lemma dsum_on (i : Fin 3) (t : Fin S.n) {p : Pl} (h : On S p (t, 0)) :
    dsum S M L i t p = (share (rsys S p) i ⟨(t, 0), h⟩ : ℂ) := by
  unfold dsum share
  push_cast
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s _ => ?_
  rw [one_div]
  exact dc_on S M L i ⟨(t, 0), h⟩ c s

lemma dsum_off (i : Fin 3) (t : Fin S.n) {p : Pl} (h : ¬ On S p (t, 0)) :
    dsum S M L i t p = 0 := by
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun s _ => ?_
  unfold dc Ker.dco
  rw [pOp_k, gate_off _ _ fun e => h e.1]
  rfl

lemma ktr_c (i : Fin 3) : ktr {0} (pOp S M L .ct i).ker =
    ∑ t : Fin S.n, (∫ p, dsum S M L i t p).re := by
  unfold ktr
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold dsum
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun s _ => int_dc S M L i (t, c, s),
    Fintype.sum_prod_type, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun s _ => int_dc S M L i (t, c, s), Complex.re_sum]
  simp [dc]

lemma weight_eq (t : Fin S.n) (p : Pl) : S.weight t p =
    (dsum S M L 0 t p - dsum S M L 1 t p + dsum S M L 2 t p).re := by
  unfold Surf.weight
  by_cases h : On S p (t, 0)
  · rw [if_pos ((on_zero S t p).1 h), dsum_on S M L 0 t h, dsum_on S M L 1 t h,
      dsum_on S M L 2 t h, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re,
      share_sum, per_rotS, per_nxS]
  · rw [if_neg (mt (on_zero S t p).2 h), dsum_off S M L 0 t h, dsum_off S M L 1 t h,
      dsum_off S M L 2 t h]; simp

lemma euler_eq : (datum S M L).euler = S.euler := by
  change ktr {0} (pOp S M L .ct 0).ker - ktr {0} (pOp S M L .ct 1).ker +
    ktr {0} (pOp S M L .ct 2).ker = _
  rw [ktr_c, ktr_c, ktr_c, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [weight_eq S M L]
  have h01 : Integrable fun p => dsum S M L 0 t p - dsum S M L 1 t p :=
    (int_dsum S M L 0 t).sub (int_dsum S M L 1 t)
  have h2 : Integrable fun p => dsum S M L 0 t p - dsum S M L 1 t p + dsum S M L 2 t p :=
    h01.add (int_dsum S M L 2 t)
  have := integral_re h2
  simp only [RCLike.re_to_complex] at this
  rw [this, integral_add h01 (int_dsum S M L 2 t),
    integral_sub (int_dsum S M L 0 t) (int_dsum S M L 1 t)]
  simp

end Trace

end GapLabelling.Arith.Dat

/-- Every surface family yields a valid datum with the same Euler characteristic. -/
theorem GapLabelling.Arith.datumExists : GapLabelling.Shared.DatumExists := fun M L _ S =>
  ⟨_, inferInstance, GapLabelling.Arith.Dat.datum S M L, GapLabelling.Arith.Dat.valid S M L,
    GapLabelling.Arith.Dat.euler_eq S M L⟩
end
end
