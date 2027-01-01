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
public import DegreeSixKernel.KernelCore.AM.Split
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Moving an element of `G` into a maximal subfield split on `T`, keeping it integral. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain WithZero TensorProduct DegreeSixKernel KernelCore KernelCore.MN KernelCore.DT KernelCore.Ord KernelCore.Ap KernelCore.Dg

noncomputable section
variable {Z : Setup} {v : Place}

/-- Distinct rational units at `v` with product `1`. -/
theorem exists_units (v : Place) (m : ℕ) (hm : m ≠ 0) :
    ∃ r : Fin (m + 1) → ℚ, Function.Injective r ∧ ∏ i, r i = 1 ∧
      ∀ i, Valued.v (kv v (r i)) = 1 := by
  let t : Fin m → ℕ := fun i ↦ v.prime * (i + 1) + 1
  have hp := prime_prime v
  have ht : ∀ i, 1 < t i := fun i ↦
    Nat.succ_lt_succ (Nat.mul_pos hp.pos (Nat.succ_pos (i : ℕ)))
  have hu : ∀ i, Valued.v ((t i : ℕ) : Kv v) = 1 := fun i ↦ valued_natCast_of_not_dvd fun h ↦
    hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right _ _)).1 h)
  set P : ℕ := ∏ i, t i with hP
  have hP1 : 1 < P := (ht ⟨0, Nat.pos_of_ne_zero hm⟩).trans_le (Nat.le_of_dvd
    (Finset.prod_pos fun i _ ↦ Nat.succ_pos _) (Finset.dvd_prod_of_mem t (Finset.mem_univ _)))
  have hPu : Valued.v ((P : ℕ) : Kv v) = 1 := by
    rw [hP, Nat.cast_prod, map_prod]; exact Finset.prod_eq_one fun i _ ↦ hu i
  refine ⟨Fin.cons (P : ℚ)⁻¹ fun i ↦ (t i : ℚ), ?_, ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨fun ⟨i, h⟩ ↦ ?_, fun i j h ↦ Fin.ext ?_⟩
    · have h1 : (1 : ℚ) < t i := by exact_mod_cast ht i
      have h2 : (P : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hP1)
      simp only at h; linarith
    · have : t i = t j := Nat.cast_injective (R := ℚ) h
      simpa [t, hp.ne_zero] using this
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Nat.cast_prod, ← hP, inv_mul_cancel₀ (by positivity)]
  · refine Fin.cases ?_ fun i ↦ ?_
    · rw [Fin.cons_zero, kv_inv, map_inv₀, kv_nat, hPu, inv_one]
    · rw [Fin.cons_succ, kv_nat]; exact hu i

theorem exists_full_int {n : ℕ} (hn : 2 ≤ n) :
    ∃ (M : Mat n (Kv v)) (k : ℕ), M.det = 1 ∧ MDp v 0 M ∧
      ∀ B, MDp v k (B - M) → Full n B.charpoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨q, hq, hprod, hu⟩ := exists_units v m (by omega)
  let r : Fin (m + 1) → Zv v := fun i ↦ ⟨kv v (q i), mem_Zv.2 (vdeep_zero_iff.2 (hu i).le)⟩
  have hr : Function.Injective r := fun i j h ↦
    hq ((algebraMap ℚ (Kv v)).injective (congrArg Subtype.val h))
  obtain ⟨δ, hδ, H⟩ := exists_stable hr
  have hδ' : (δ : Kv v) ≠ 0 := fun h ↦ hδ (Subtype.ext h)
  obtain ⟨k, hk⟩ := exists_scale hδ'
  refine ⟨Matrix.diagonal fun i ↦ (r i : Kv v), k, ?_, fun i j ↦ ?_, fun B hB ↦ ?_⟩
  · rw [Matrix.det_diagonal]
    change ∏ i, algebraMap ℚ (Kv v) (q i) = 1
    rw [← map_prod, hprod, map_one]
  · rw [Matrix.diagonal_apply]; split_ifs
    exacts [vdeep_coe _, vdeep_null _]
  · have hI : MDp v 0 ((δ : Kv v)⁻¹ • (B - Matrix.diagonal fun i ↦ (r i : Kv v))) :=
      fun i j ↦ hk _ (hB i j)
    obtain ⟨z, hz, hzr⟩ := H (toInt hI)
    have e1 : (Ov v).subtype.mapMatrix (Matrix.diagonal r + δ • toInt hI) = B := by
      have : (Ov v).subtype.mapMatrix (δ • toInt hI) =
          B - Matrix.diagonal fun i ↦ (r i : Kv v) := by
        refine Matrix.ext fun i j ↦ ?_
        change (δ : Kv v) * ((δ : Kv v)⁻¹ * _) = _
        rw [mul_inv_cancel_left₀ hδ']
      rw [map_add, map_diag, this, add_sub_cancel]
    refine ⟨fun i ↦ z i, fun i j h ↦ hz (Subtype.ext h), fun i ↦ ?_⟩
    rw [← e1, RingHom.mapMatrix_apply, Matrix.charpoly_map]
    exact (hzr i).map (f := (Ov v).subtype)

/-- A local coset on which `x y` is integral with distinct eigenvalues. -/
theorem exists_loc_int (hv : ¬ Z.Ram v) (x : Z.G) :
    ∃ (g : Z.Gv v) (k : ℕ), ∀ y : Z.G, g⁻¹ * Z.toLoc v y ∈ Ksub Z v k →
      Full Z.n (castQ (Kv v) (chr (val (x * y)))) ∧ At v (val (x * y)) := by
  obtain ⟨M⟩ := nonempty_model hv
  obtain ⟨B, k, hB, hB0, H⟩ := exists_full_int (v := v) (show 2 ≤ Z.n by have := Z.five_le; omega)
  let c : Z.Gv v := mkGv (M.ψ.symm B) (by rw [← det_algEquiv M.ψ, AlgEquiv.apply_symm_apply, hB])
  have hc : Dp v 0 (Z.lval c) := by
    exact (mdp_model M (n := 0)).1 (by rw [lval_mkGv, AlgEquiv.apply_symm_apply]; exact hB0)
  refine ⟨(Z.toLoc v x)⁻¹ * c, k, fun y hy ↦ ?_⟩
  rw [mul_inv_rev, inv_inv, mul_assoc, ← map_mul] at hy
  have h1 := dp_sub_of_inv_mul hc hy
  rw [lval_toLoc] at h1
  refine ⟨?_, by simpa [At] using (h1.mono (Int.natCast_nonneg k)).add hc⟩
  rw [← M.charpoly _ _ (hasChar _)]
  refine H _ ?_
  rwa [← mdp_model M, map_sub, lval_mkGv, AlgEquiv.apply_symm_apply] at h1

/-- Moving `x` by an element of `N` into a maximal subfield split on `T`, keeping `x z`
integral outside `S.V`. -/
theorem Kills.oracle_int (hO : OrderApi Z) {S : Md} {k : ℕ} {N : Subgroup Z.G}
    (hN : Kills S k N) (hV : ∀ v, Z.Ram v → v ∈ S.V) (x : Z.G)
    (hx : ∀ v ∉ S.V, At v (val x)) (T : Finset Place) (hT0 : T.Nonempty)
    (hT : ∀ v ∈ T, v ∉ S.V) (n : ℕ) {P : Prop}
    (H : ∀ z ∈ N, (S.F Z).nr n (val z) → (∀ v ∉ S.V, At v (val (x * z))) →
      ∀ (L : Type) [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D) (pb : PowerBasis ℚ L),
      Module.finrank ℚ L = Z.n → f pb.gen = val (x * z) →
      (∀ v ∈ T, SplAt (minpoly ℚ pb.gen) v) → P) : P := by
  classical
  obtain ⟨v₀, hv₀⟩ := hT0
  have key : ∀ v : Place, ∃ (g : Z.Gv v) (k : ℕ), v ∈ T →
      ∀ y : Z.G, g⁻¹ * Z.toLoc v y ∈ Ksub Z v k →
        Full Z.n (castQ (Kv v) (chr (val (x * y)))) ∧ At v (val (x * y)) :=
    fun v ↦ by
      by_cases hv : v ∈ T
      · obtain ⟨g, k, h⟩ := exists_loc_int (mt (hV v) (hT v hv)) x
        exact ⟨g, k, fun _ ↦ h⟩
      · exact ⟨1, 0, fun h ↦ (hv h).elim⟩
  choose g j hj using key
  obtain ⟨z, hz, h1, h2, h3⟩ := hN.move hO hV T hT g (T.sup j + n)
  have hf := fun v (hv : v ∈ T) ↦
    hj v hv z (Ksub_anti ((Finset.le_sup (f := j) hv).trans (Nat.le_add_right _ _)) (h1 v hv))
  have hint : ∀ v ∉ S.V, At v (val (x * z)) := fun v hv ↦ by
    by_cases hvT : v ∈ T
    · exact (hf v hvT).2
    · exact (hx v hv).mul (h3 v hv hvT)
  refine with_maxSub (val (x * z)) fun L _ _ f y hL hy ↦ ?_
  have hf' : ∀ v ∈ T, Full Z.n (castQ (Kv v) (chr (f y))) := fun v hv ↦ hy ▸ (hf v hv).1
  obtain ⟨pb, rfl, hpb⟩ := exists_pb (mt (hV v₀) (hT v₀ hv₀)) f hL (hf' v₀ hv₀)
  exact H z hz ((S.F Z).nr_mono (Nat.le_add_left _ _) h2) hint L f pb hL hy
    fun v hv ↦ hpb ▸ splAt_of_full (hf' v hv)

end
end KernelCore.AM
end
