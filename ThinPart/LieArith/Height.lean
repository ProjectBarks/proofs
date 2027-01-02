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

public import ThinPart.LieArith.Curve
public import ThinPart.LieArith.TorDisc

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # The discriminant of the splitting field of a short element -/

open Shared GapTheory Real NumberField
open OrbitGeom (Pl plSet displ trProf)

/-- The norm of an algebraic integer through the complex embeddings. -/
theorem nm_eq_prod_emb {k : Type} [Field k] [NumberField k] (d : 𝓞 k) :
    nm d = ‖∏ σ : k →+* ℂ, σ (d : k)‖ := by
  have hprod : ∏ σ : k →+* ℂ, σ (d : k) = algebraMap ℚ ℂ (Algebra.norm ℚ (d : k)) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (d : k)]
    exact Fintype.prod_equiv (RingHom.equivRatAlgHom k ℂ) _ _ fun _ => rfl
  rw [hprod, ← _root_.Algebra.coe_norm_int, nm, Ideal.absNorm_span_singleton, Nat.cast_natAbs]
  simp

/-- The relative discriminant in terms of absolute discriminants. -/
theorem relDisc_eq_div (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L] : |(discr L : ℝ)| / |(discr k : ℝ)| ^ finrank k L = relDisc k L := by
  change dsc L / dsc k ^ _ = _
  rw [dsc_eq_relDisc_mul (k := k) (L := L), mul_div_cancel_right₀ _ (pow_ne_zero _ dsc_pos.ne')]

/-- A bound for the Hankel determinant at one embedding. -/
theorem norm_hgram_le {k : Type} [Field k] [NumberField k] {D m : ℕ} (σ : k →+* ℂ) {M : Mat D k} {b : ℝ}
    (h : ∀ j < 2 * m, ‖σ (M ^ j).trace‖ ≤ exp b) : ‖σ (hgram m M)‖ ≤ exp (m * (b + m)) := by
  have := Matrix.det_le (A := Matrix.of fun i j : Fin m => (M ^ ((i : ℕ) + j)).trace)
    (abv := OrbitGeom.embAbs σ) (x := exp b) fun i j => h _ (by have := i.2; have := j.2; omega)
  rw [Fintype.card_fin, nsmul_eq_mul] at this
  refine this.trans ?_
  rw [exp_nat_mul, exp_add, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    _ ≤ exp m ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (natCast_le_exp _) _

variable {A : Amb} {P : Arith A}

theorem displ_pow_le {g x : A.G} {R : ℝ} (h : displ g x ≤ R) (j : ℕ) : displ (g ^ j) x ≤ j * R := by
  induction j with
  | zero => simp [displ, (OrbitGeom.opLen A.c).len_one]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact (OrbitGeom.displ_mul_le _ _ _).trans (add_le_add ih h)

theorem card_pl_le (P : Arith A) : Fintype.card (Pl P.pr) ≤ A.n :=
  (Fintype.card_subtype _).trans_le (OrbitGeom.card_plSet_le (multFree P))

theorem finrank_SF_le {r : Rat P} {γ : P.Γ} (G : TorOf r γ) :
    finrank P.k (SF (r.σ γ)) ≤ A.n.factorial := by
  have := G.R.card_eq
  have := dim_le_n P
  exact G.finrank_le.trans (Nat.factorial_le (by omega))

/-- The constant in the discriminant bound. -/
def discC (n : ℕ) : ℝ := (n.factorial : ℝ) ^ 2 * ((n + 1) * (2 * n + 1 + n * (2 * n)))

theorem discC_nonneg (n : ℕ) : 0 ≤ discC n := by unfold discC; positivity

theorem disc_num {n R d t : ℝ} (hR : 0 ≤ R) (hd : 1 ≤ d) (hn : 0 ≤ n)
    (ht : t ≤ n * d + n * (2 * n * R)) :
    (n + 1) * (t + d * (n + 1)) ≤ (n + 1) * (2 * n + 1 + n * (2 * n)) * (R + d) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg hn hR, mul_nonneg (mul_nonneg hn hn) (zero_le_one.trans hd)]

/-- The relative discriminant of the splitting field of a short element. -/
theorem log_relDisc_le_of_displ {r : Rat P} {γ : P.Γ} (G : TorOf r γ) {R : ℝ} (hR : 0 ≤ R)
    {x : A.G} (hx : displ (γ : A.G) x ≤ R) :
    log (relDisc P.k (SF (r.σ γ))) ≤ discC A.n * (R + P.deg) := by
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  have ht : ∀ n, IsIntegral ℤ (r.σ γ ^ n).trace := fun n => by
    rw [← map_pow]; exact r.integral _
  have hr := G.R.r_pos P.simple.1
  obtain ⟨d, hd, hd0, hlog⟩ := G.log_relDisc_le_hgram hr
    (isIntegral_trans _ (isIntegral_of_preserves r.isLattice.1 r.isLattice.2 (r.stable γ))) ht
  have hcard := G.R.card_eq
  have hD := dim_le_n P
  have hdeg := P.one_le_deg
  have hR2 : (0 : ℝ) ≤ 2 * A.n * R := by positivity
  let f : (P.k →+* ℂ) → ℝ := fun σ => (A.n + 1) * (trProf P.pr (2 * A.n * R) σ + (A.n + 1))
  have hf0 : ∀ σ, 0 ≤ f σ := fun σ => by
    have := OrbitGeom.trProf_nonneg P.pr hR2 σ; positivity
  have hd0' : (d : P.k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hd0
  have hf : ∀ σ, log ‖σ (d : P.k)‖ ≤ f σ := fun σ => by
    have h0 := OrbitGeom.trProf_nonneg P.pr hR2 σ
    rw [log_le_iff_le_exp (by simpa using hd0'), hd]
    have := norm_hgram_le σ (M := r.σ γ) (m := G.S.m + 1) (b := trProf P.pr (2 * A.n * R) σ) ?_
    · refine this.trans ?_
      have hm : ((G.S.m + 1 : ℕ) : ℝ) ≤ A.n + 1 := by exact_mod_cast (by omega : G.S.m + 1 ≤ A.n + 1)
      simp only [f]
      gcongr
    intro j hj
    have hle : (j : ℝ) ≤ 2 * A.n := by exact_mod_cast (by omega : j ≤ 2 * A.n)
    have hdisp : displ ((γ ^ j : P.Γ) : A.G) x ≤ 2 * A.n * R := by
      rw [SubgroupClass.coe_pow]
      exact (displ_pow_le hx _).trans (mul_le_mul_of_nonneg_right hle hR)
    have := Q.tr_le A.adm.1 (r.aut _) (r.real_eq _) hdisp σ
    rwa [map_pow] at this
  have hsum := (OrbitGeom.sum_negLog_le (Δ := (d : P.k)) d.2 hd0' f hf0 hf).1
  rw [← nm_eq_prod_emb] at hsum
  have hfs : ∑ σ, f σ ≤ (A.n + 1) * (2 * A.n + 1 + A.n * (2 * A.n)) * (R + P.deg) := by
    simp only [f]
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Embeddings.card, nsmul_eq_mul]
    exact disc_num hR hdeg (Nat.cast_nonneg _) (OrbitGeom.sum_trProf_le (multFree P) hR2)
  refine hlog.trans ?_
  rw [discC, mul_assoc]
  refine mul_le_mul ?_ (hsum.trans hfs) (log_nm_nonneg hd0) (by positivity)
  gcongr
  exact_mod_cast finrank_SF_le G

end

end LieArith
