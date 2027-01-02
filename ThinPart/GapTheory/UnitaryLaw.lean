/-
Copyright 2026 Brandon Barker.
The lemma `norm_lie_le` and the opening lines of `exists_pow_ulen_le` in this file are adapted from
https://github.com/constantterm/gln, ArtinConjecture/GaloisFields/GroupTheory/JordanTheorem/
(SmallElementsCommute.lean and UnitaryCase.lean), released under the Apache License 2.0.
Modifications: names, a more general statement for `norm_lie_le`, and a different radius.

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

public import ThinPart.GapTheory.AlmostLaw

@[expose] public section

set_option linter.all false

/-!
# An almost law for the unitary group `U(n)`

`exists_unitary_law`: for each `n` and `ε > 0` there is a tree of commutators `t` with distinct
variables such that `|tr(t(a, v) u) - tr u| ≤ ε` for all unitary `a`, `u` and conjugators `v`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open scoped Matrix.Norms.L2Operator

/-- Unitary `n × n` matrices. -/
abbrev UG (n : ℕ) := unitary (Matrix (Fin n) (Fin n) ℂ)

variable {n : ℕ}

/-- Distance to the identity in the operator norm. -/
noncomputable def ulen (g : UG n) : ℝ := ‖(g : Matrix (Fin n) (Fin n) ℂ) - 1‖

theorem norm_sub_one_eq (g x y : UG n) (h : g * y = x) :
    ulen g = ‖(x : Matrix (Fin n) (Fin n) ℂ) - y‖ := by
  rw [ulen, ← CStarRing.norm_mul_coe_unitary _ y, sub_mul, one_mul, ← Submonoid.coe_mul, h]

theorem ulen_comm (g h : UG n) :
    ulen (comm g h) = ‖(g : Matrix (Fin n) (Fin n) ℂ) * h - h * g‖ := by
  rw [norm_sub_one_eq (comm g h) (g * h) (h * g) (by unfold comm; group)]; rfl

theorem norm_lie_le {A : Type*} [SeminormedRing A] (a b : A) :
    ‖a * b - b * a‖ ≤ 2 * ‖a - 1‖ * ‖b - 1‖ := by
  have e : a * b - b * a = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by noncomm_ring
  rw [e]
  calc _ ≤ ‖(a - 1) * (b - 1)‖ + ‖(b - 1) * (a - 1)‖ := norm_sub_le _ _
    _ ≤ ‖a - 1‖ * ‖b - 1‖ + ‖b - 1‖ * ‖a - 1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem ulen_comm_left (g h : UG n) : ulen (comm g h) ≤ 2 * ulen g := by
  rw [ulen_comm]
  set a : Matrix (Fin n) (Fin n) ℂ := g.1
  have e : a * h - h * a = (a - 1) * h - h * (a - 1) := by noncomm_ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  change _ ≤ 2 * ‖a - 1‖
  linarith

/-- The bi-invariant length on `U(n)`. -/
noncomputable def uBiLen (n : ℕ) : BiLen (UG n) where
  len := ulen
  nonneg _ := norm_nonneg _
  conj c g := by
    rw [norm_sub_one_eq (cnj c g) (c * g) c (by unfold cnj; group), Submonoid.coe_mul]
    have e : (c : Matrix (Fin n) (Fin n) ℂ) * g - c = c * ((g : Matrix (Fin n) (Fin n) ℂ) - 1) := by
      rw [mul_sub, mul_one]
    rw [e, CStarRing.norm_coe_unitary_mul]; rfl
  comm_mul g h := by rw [ulen_comm]; exact norm_lie_le _ _
  comm_left := ulen_comm_left
  comm_right g h := by
    have := ulen_comm_left h g
    rwa [ulen_comm, norm_sub_rev, ← ulen_comm] at this

/-- Some bounded positive power of every unitary matrix is close to `1`. -/
theorem exists_pow_ulen_le (n : ℕ) :
    ∃ q : ℕ, ∀ g : UG n, ∃ m, 0 < m ∧ m ≤ q ∧ ulen (g ^ m) ≤ 1 / 8 := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖)
    (by norm_num : (0 : ℝ) < 1 / 16)
  have := ht.fintype
  refine ⟨Fintype.card t, fun g => ?_⟩
  have hc : ∀ i : ℕ, ∃ y ∈ t, dist ((g ^ i : UG n) : Matrix (Fin n) (Fin n) ℂ) y < 1 / 16 := by
    intro i
    have hmem : ((g ^ i : UG n) : Matrix (Fin n) (Fin n) ℂ) ∈
        Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
      have e := CStarRing.norm_mul_coe_unitary (1 : Matrix (Fin n) (Fin n) ℂ) (g ^ i)
      rw [one_mul] at e
      rw [mem_closedBall_zero_iff, e]
    simpa [Metric.mem_ball] using Set.mem_iUnion₂.1 (hcov hmem)
  choose c hct hcd using hc
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card t + 1) => (⟨c i, hct i⟩ : t)) (by simp)
  have key : ∀ i j : ℕ, i < j → j ≤ Fintype.card t → c i = c j →
      ∃ m, 0 < m ∧ m ≤ Fintype.card t ∧ ulen (g ^ m) ≤ 1 / 8 := by
    intro i j hlt hj he
    refine ⟨j - i, by omega, by omega, ?_⟩
    rw [norm_sub_one_eq _ (g ^ j) (g ^ i) (by rw [← pow_add, Nat.sub_add_cancel hlt.le]),
      ← dist_eq_norm]
    have h1 := hcd i
    have h2 := hcd j
    rw [he] at h1
    have := dist_triangle_right ((g ^ j : UG n) : Matrix (Fin n) (Fin n) ℂ)
      ((g ^ i : UG n) : Matrix (Fin n) (Fin n) ℂ) (c j)
    linarith
  have he' : c i = c j := congrArg Subtype.val he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h (by omega) he'
  · exact key j i h (by omega) he'.symm

/-- The trace is bounded by a multiple of the operator norm. -/
theorem exists_norm_trace_le (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ, ‖A.trace‖ ≤ C * ‖A‖ := by
  let T := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  exact ⟨‖T‖ + 1, by positivity, fun A =>
    (T.le_opNorm A).trans (by gcongr; linarith)⟩

/-- **Almost law for `U(n)`.** -/
theorem exists_unitary_law (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : CTree, t.vars.Nodup ∧ t.Pos ∧ ∀ (a u : UG n) (v : ℕ → UG n),
      ‖((t.eval a v * u : UG n) : Matrix (Fin n) (Fin n) ℂ).trace -
        (u : Matrix (Fin n) (Fin n) ℂ).trace‖ ≤ ε := by
  obtain ⟨q, hq⟩ := exists_pow_ulen_le n
  obtain ⟨C, hC, htr⟩ := exists_norm_trace_le n
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨CTree.law q k, CTree.nodup_law q k, CTree.pos_law q k, fun a u v => ?_⟩
  obtain ⟨m, hm1, hm2, hm⟩ := hq a
  have h := CTree.law_small (uBiLen n) q k a v ⟨m, hm1, hm2.trans Nat.lt_two_pow_self.le, hm⟩
  rw [← Matrix.trace_sub, Submonoid.coe_mul, ← sub_one_mul]
  refine (htr _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary]
  rw [lt_div_iff₀ hC] at hk
  calc C * ulen _ ≤ C * (1 / 2) ^ k := by gcongr; exact h
    _ ≤ ε := by linarith

end GapTheory
