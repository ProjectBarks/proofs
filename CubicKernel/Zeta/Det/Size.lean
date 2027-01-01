/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from the Lean development for quaternion division algebras cited in README.md
-- (namespaces renamed).
-- Adapted from github.com/DrMurphyIsIn/boundaries-of-class (commit d7d82c36, Apache-2.0), files
-- ELEM/Size/Bound.lean and ELEM/Size/Embedding.lean. Changes: the order is Z[sqrt(-q)] and the
-- bounds are simpler.
-- This file was also given a `module` header and its declarations were made public.

public import CubicKernel.Base
public import CubicKernel.Zeta.Det.Defs
public import CubicKernel.Zeta.Det.Leibniz

@[expose] public section

/-!
# Size of a minor
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicKernel.Arith.Zeta.Det

open Finset

theorem norm_eq {q : ℕ} (z : OK q) : QuadraticAlgebra.norm z = z.re * z.re + q * (z.im * z.im) := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem norm_nonneg' {q : ℕ} (z : OK q) : 0 ≤ QuadraticAlgebra.norm z := by
  rw [norm_eq]; nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im, Int.natCast_nonneg q]

theorem norm_pos' {q : ℕ} (hq : 0 < q) {z : OK q} (hz : z ≠ 0) : 0 < QuadraticAlgebra.norm z := by
  rw [norm_eq]
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  by_cases h : z.im = 0
  · have : z.re ≠ 0 := fun h' => hz (QuadraticAlgebra.ext h' h)
    rw [h]; simpa using mul_self_pos.mpr this
  · nlinarith [mul_self_nonneg z.re, mul_self_pos.mpr h]

/-- The complex embedding. -/
noncomputable def emb (q : ℕ) : OK q →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨⟨0, Real.sqrt q⟩, by
    apply Complex.ext <;> simp [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)]⟩

theorem norm_emb_sq {q : ℕ} (z : OK q) :
    ‖emb q z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, norm_eq, Complex.normSq_apply]
  simp [emb]
  linear_combination ((z.im : ℝ) ^ 2) * Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) q)

/-- Bound on the norm of a node. -/
def Uof (q R : ℕ) : ℕ := (q + 1) * R

theorem norm_node_le (q R : ℕ) (n : Node q R) :
    QuadraticAlgebra.norm (node q R n) ≤ Uof q R := by
  have h : ∀ i : Fin (Gof R), ((i : ℕ) : ℤ) * (i : ℕ) ≤ R := fun i => by
    have hi : (i : ℕ) ≤ Nat.sqrt R := Nat.lt_succ_iff.mp i.isLt
    exact_mod_cast (Nat.mul_le_mul hi hi).trans (Nat.sqrt_le R)
  rw [norm_eq]
  unfold Uof node
  push_cast
  nlinarith [h n.1, h n.2, Int.natCast_nonneg q]

/-- Bound on the squared modulus of an entry in row `i`. -/
def rowB (q R : ℕ) (i : Row R) : ℕ := R ^ (2 * Jof R) * Uof q R ^ ((i.1 : ℕ) + i.2)

theorem norm_entry_le (q R : ℕ) (i : Row R) (j : Col q R) :
    QuadraticAlgebra.norm (M q R i j) ≤ rowB q R i := by
  obtain ⟨r, s⟩ := i
  obtain ⟨n, k⟩ := j
  have hU : (1 : ℤ) ≤ Uof q R := by
    have := r.pos; exact_mod_cast Nat.mul_pos (Nat.succ_pos q) this
  have hR : (1 : ℤ) ≤ R := by exact_mod_cast r.pos
  have hk : (k : ℕ) ≤ Jof R := k.isLt.le
  unfold M rowB
  simp only [map_mul, map_pow, QuadraticAlgebra.norm_natCast, QuadraticAlgebra.norm_star]
  push_cast
  have hd : (((r : ℕ).descFactorial k : ℕ) : ℤ) ^ 2 ≤ (R : ℤ) ^ (2 * Jof R) := by
    rw [pow_mul']
    gcongr
    exact_mod_cast ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left r.isLt.le _)).trans
        (Nat.pow_le_pow_right r.pos hk)
  rw [mul_assoc, ← pow_add]
  have hz := norm_node_le q R n
  have hz0 := norm_nonneg' (node q R n)
  gcongr
  exact (pow_le_pow_left₀ hz0 hz _).trans (pow_le_pow_right₀ hU (by omega))

theorem two_mul_sum_rows (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := sum_range_id_mul_two R
  have hS := sum_range_id_mul_two S
  have e : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i ∈ range R, i + R * ∑ i ∈ range S, i := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => i) R,
      ← Fin.sum_univ_eq_sum_range (fun i => i) S]
    simp [sum_add_distrib, mul_sum]
  rw [e]
  calc 2 * (S * ∑ i ∈ range R, i + R * ∑ i ∈ range S, i)
      = S * ((∑ i ∈ range R, i) * 2) + R * ((∑ i ∈ range S, i) * 2) := by ring
    _ = S * (R * (R - 1)) + R * (S * (S - 1)) := by rw [hR, hS]
    _ ≤ S * (R * R) + R * (S * S) := by gcongr <;> omega
    _ = _ := by ring

theorem norm_minor_le (q R : ℕ) (f : Row R → Col q R) :
    Delta q R f ≤ (((R * Sof R).factorial : ℝ)) ^ 2 * ∏ i : Row R, (rowB q R i : ℝ) := by
  have h := Size.norm_det_le_factorial_mul_prod
    ((emb q : OK q →+* ℂ).mapMatrix ((M q R).submatrix id f)) (fun i => Real.sqrt (rowB q R i))
    (fun i j => by
      apply Real.le_sqrt_of_sq_le
      change ‖emb q (M q R i (f j))‖ ^ 2 ≤ _
      rw [norm_emb_sq]; exact_mod_cast norm_entry_le q R i (f j))
  have hcard : Fintype.card (Row R) = R * Sof R := by simp
  rw [hcard, ← RingHom.map_det] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, ← prod_pow] at h2
  simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at h2
  unfold Delta minor
  rw [← norm_emb_sq]
  exact h2

/-- `log Δ ≤ R S ((4 + 2 S) log R + (R + S)/2 log U)`. -/
theorem log_Delta_le {q R : ℕ} (hR : 16 ≤ R) (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤ (R : ℝ) * Sof R *
      ((4 + 2 * Sof R) * Real.log R + (R + Sof R) / 2 * Real.log (Uof q R)) := by
  have hS : 0 < Sof R := Nat.div_pos hR (by norm_num)
  have hR0 : 0 < R := by omega
  have hU0 : 0 < Uof q R := Nat.mul_pos (Nat.succ_pos q) hR0
  set N := R * Sof R with hN
  set E := ∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) with hE
  have hE2 : 2 * E ≤ N * (R + Sof R) := two_mul_sum_rows R (Sof R)
  have hprod : ∏ i : Row R, (rowB q R i : ℝ) = ((R ^ (2 * Sof R * N) * Uof q R ^ E : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    congr 1
    unfold rowB
    rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← pow_mul]
    simp [hN, hE]
  have hfac : (N.factorial) ^ 2 ≤ R ^ (4 * N) := by
    have : N ≤ R ^ 2 := by rw [hN, sq]; exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    calc N.factorial ^ 2 ≤ ((R ^ 2) ^ N) ^ 2 :=
          Nat.pow_le_pow_left ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left this _)) _
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring_nf
  have hmain : Delta q R f ≤ (R : ℝ) ^ ((4 + 2 * Sof R) * N) * (Uof q R : ℝ) ^ E := by
    refine (norm_minor_le q R f).trans ?_
    rw [hprod]
    have : (N.factorial) ^ 2 * (R ^ (2 * Sof R * N) * Uof q R ^ E) ≤
        R ^ ((4 + 2 * Sof R) * N) * Uof q R ^ E := by
      rw [add_mul (4 : ℕ), pow_add, mul_assoc (R ^ (4 * N))]
      exact Nat.mul_le_mul_right _ hfac
    exact_mod_cast this
  have hpos : (0 : ℝ) < (R : ℝ) ^ ((4 + 2 * Sof R) * N) * (Uof q R : ℝ) ^ E := by positivity
  have hNc : (N : ℝ) = R * Sof R := by simp [hN]
  have hlog : Real.log (Delta q R f) ≤ ((4 + 2 * Sof R) * N) * Real.log R + E * Real.log (Uof q R) := by
    have e := Real.log_mul (x := (R : ℝ) ^ ((4 + 2 * Sof R) * N)) (y := (Uof q R : ℝ) ^ E)
      (by positivity) (by positivity)
    rw [Real.log_pow, Real.log_pow] at e
    push_cast at e
    rw [← e]
    rcases (show (0 : ℝ) ≤ Delta q R f by unfold Delta; exact_mod_cast norm_nonneg' _).eq_or_lt
      with h0 | h0
    · rw [← h0, Real.log_zero]
      apply Real.log_nonneg
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hR0))
        (one_le_pow₀ (by exact_mod_cast hU0))
    · exact Real.log_le_log h0 hmain
  refine hlog.trans ?_
  have hE' : (E : ℝ) ≤ N * (R + Sof R) / 2 := by
    have : (2 : ℝ) * E ≤ N * (R + Sof R) := by exact_mod_cast hE2
    linarith
  have := mul_le_mul_of_nonneg_right hE' (Real.log_natCast_nonneg (Uof q R))
  rw [← hNc]
  linarith

end CubicKernel.Arith.Zeta.Det
