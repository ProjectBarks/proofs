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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Good
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Elements with prescribed reduced norm at split places. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open KernelCore.DT KernelCore.DT.Flt

section Mat
variable {K : Type} [Field K] {Φ : Flt K}

/-- The idempotent `diag(1, 0, 0)`. -/
def e11 : M3 K := Matrix.diagonal ![1, 0, 0]

theorem trace_e11_pow (n : ℕ) : ((e11 : M3 K) ^ (n + 1)).trace = 1 := by
  have h : IsIdempotentElem (e11 : M3 K) := by
    rw [IsIdempotentElem, e11, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  rw [h.pow_succ_eq, e11, Matrix.trace_diagonal, Fin.sum_univ_three]; simp

theorem nb_trace_pow (n k : ℕ) : Nb Φ (e11 : M3 K) fun M ↦ Φ.sm k ((M ^ (n + 1)).trace - 1) :=
  ((cm_id.pow (n + 1)) k).imp fun M h ↦ by
    have : Φ.sm k (M ^ (n + 1) - e11 ^ (n + 1)).trace := Φ.sum _ fun i _ ↦ h i i
    rwa [Matrix.trace_sub, trace_e11_pow] at this

end Mat

section Loc
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
  {m : ℕ}

/-- An approximate rank one idempotent above `m`. -/
theorem exists_idem_near (hm : m ≠ 0)
    (hs : ∀ u : Pl F, Abv m u → Nonempty (A →ₐ[F] M3 (u.adicCompletion F))) (k : ℕ) :
    ∃ e : A, Nr m k (tr F e) ∧ Nr m k (tr F (e ^ 2)) ∧ Nr m k (tr F (e ^ 3)) := by
  classical
  let ι := {u : Pl F // Abv m u}
  have : Fintype ι := (finite_abv (K := F) hm).fintype
  let ρ : ∀ u : ι, A →ₐ[F] M3 (u.1.adicCompletion F) := fun u ↦ (hs u.1 u.2).some
  let Φ : ∀ u : ι, Flt (u.1.adicCompletion F) := fun u ↦ cflt hm u.1 u.2
  choose c hc using fun u ↦ exists_msm_of_sum (ρ u) (Φ u)
  choose j hj using fun u ↦ (nb_trace_pow (Φ := Φ u) 0 k).and
    ((nb_trace_pow (Φ := Φ u) 1 k).and (nb_trace_pow (Φ := Φ u) 2 k))
  choose a ha using fun i ↦ exists_approx_c hm
    (Finset.univ.sup j + Finset.univ.sup c) fun u ↦ crd (ρ u) i e11
  let e : A := ∑ i, a i • ob F A i
  have key : ∀ u, (Φ u).sm k (algebraMap F _ (tr F e - 1)) ∧
      (Φ u).sm k (algebraMap F _ (tr F (e ^ 2) - 1)) ∧
      (Φ u).sm k (algebraMap F _ (tr F (e ^ 3) - 1)) := fun u ↦ by
    have h1 := Finset.le_sup (f := c) (Finset.mem_univ u)
    have h2 := Finset.le_sup (f := j) (Finset.mem_univ u)
    have h := hc u (j u) (fun i ↦ algebraMap F _ (a i) - crd (ρ u) i e11)
      fun i ↦ (Φ u).mono (by omega) (ha i u)
    simp only [sub_smul, Finset.sum_sub_distrib, sum_crd, algebraMap_smul] at h
    have h' : (Φ u).msm (j u) (ρ u e - e11) := by
      rwa [map_sum, show (∑ i, ρ u (a i • ob F A i)) = ∑ i, a i • ρ u (ob F A i) by
        simp only [map_smul]]
    have := hj u _ h'
    simp only [zero_add, pow_one, ← map_pow, trace_rep (ρ u)] at this
    simpa only [map_sub, map_one] using this
  exact ⟨e, fun u hu ↦ (cflt_alg hm hu k _).1 (key ⟨u, hu⟩).1,
    fun u hu ↦ (cflt_alg hm hu k _).1 (key ⟨u, hu⟩).2.1,
    fun u hu ↦ (cflt_alg hm hu k _).1 (key ⟨u, hu⟩).2.2⟩

theorem mid_add_one (x : A) : mid F (x + 1) = mid F x + 2 * tr F x + 3 := by
  have h2 : (x + 1) ^ 2 = x ^ 2 + (2 : F) • x + 1 := by
    rw [two_smul]; noncomm_ring
  simp only [mid, h2, map_add, map_smul, tr_one, smul_eq_mul]; ring

/-- An element whose norm is close to a given unit and whose characteristic polynomial is
integral. -/
theorem exists_nr_near (hm : m ≠ 0)
    (hs : ∀ u : Pl F, Abv m u → Nonempty (A →ₐ[F] M3 (u.adicCompletion F))) {c : F}
    (hc0 : c ≠ 0) (hc : Sm m 0 c) (hc' : Sm m 0 c⁻¹) (k : ℕ) :
    ∃ a : A, Nr m k (nr F a / c) ∧ Sm m 0 (tr F a) ∧ Sm m 0 (mid F a) ∧ Sm m 0 (nr F a) := by
  obtain ⟨b, hb⟩ := exists_sm_mul hm (6⁻¹ : F)
  obtain ⟨e, h1, h2, h3⟩ := exists_idem_near hm hs (k + b)
  have hmid : Sm m k (mid F e) := by
    have := Sm.mul_bd hm (Sm.mul_left (sm_ofNat 3) (Sm.sub (h1.pow 2) h2)) hb
    convert this using 1; rw [mid]; ring
  have hnr : Sm m k (nr F e) := by
    have h4 : Sm m (k + b) ((tr F e ^ 3 - 1) - 3 * (tr F e * tr F (e ^ 2) - 1) +
        2 * (tr F (e ^ 3) - 1)) :=
      (Sm.sub (h1.pow 3) (Sm.mul_left (sm_ofNat 3) (h1.mul h2))).add (Sm.mul_left (sm_ofNat 2) h3)
    convert Sm.mul_bd hm h4 hb using 1; rw [nr_apply]; ring
  have htr : Sm m k (tr F e - 1) := Sm.mono h1 (Nat.le_add_right _ _)
  set t := c - 1 with ht
  have ht0 : Sm m 0 t := hc.sub sm_one
  have hmid' : Sm m k (mid F (t • e)) := by rw [mid_smul]; exact Sm.mul_left (ht0.pow 2) hmid
  have hnr' : Sm m k (nr F (t • e)) := by rw [nr_smul]; exact Sm.mul_left (ht0.pow 3) hnr
  have htr' : Sm m k (tr F (t • e) - t) := by
    rw [map_smul, smul_eq_mul, ← mul_sub_one]; exact Sm.mul_left ht0 htr
  have hN : Sm m k (nr F (t • e + 1) - c) := by
    convert (hmid'.add htr').add hnr' using 1; rw [nr_add_one, ht]; ring
  have hN' : Nr m k (nr F (t • e + 1) / c) := by
    rw [Nr, div_sub_one hc0, div_eq_mul_inv]; exact hN.mul_right hc'
  have htr0 : Sm m 0 (tr F (t • e)) := by simpa using (htr'.mono (Nat.zero_le _)).add ht0
  have hmid0 : Sm m 0 (mid F (t • e)) := hmid'.mono (Nat.zero_le _)
  refine ⟨t • e + 1, hN', ?_, ?_, by simpa using (hN.mono (Nat.zero_le _)).add hc⟩
  · rw [map_add, tr_one]; exact htr0.add (sm_ofNat 3)
  · rw [mid_add_one]; exact (hmid0.add ((sm_ofNat 2).mul htr0)).add (sm_ofNat 3)

end Loc

end

end LatticeDecay.Ei
end
