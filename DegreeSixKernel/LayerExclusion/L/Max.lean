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
public import DegreeSixKernel.LayerExclusion.L.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Maximality of `SL₆(ℤ_v)`, through the Cartan decomposition. Uses `Matrix.exists_mul_mul_eq_diagonal` from TauCeti (Apache 2.0). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open Matrix

variable {v : Place}

theorem exists_third (i j : Ix) : ∃ l : Ix, i ≠ l ∧ j ≠ l := by revert i j; decide

/-- The entries `u` at one place and `1` elsewhere. -/
def oneAt (u : Kv v) : Ix → Kv v := fun i => if i = .inl false then u else 1

theorem prod_oneAt (u : Kv v) : ∏ i, oneAt u i = u := by simp [oneAt]

theorem det_mapO (A : M6 (Ov v)) :
    ((Ov v).subtype.mapMatrix A).det = ((A.det : Ov v) : Kv v) := ((Ov v).subtype.map_det A).symm

/-- An element of `K_v` from an integral matrix of determinant one. -/
theorem exists_of_matO {A : M6 (Kv v)} (hA : A.det = 1) (h : ∀ i j, A i j ∈ Ov v) :
    ∃ k ∈ Cg v 0, mat k = A := ⟨⟨A, hA⟩, mem_Cg0.2 h, rfl⟩

theorem oneAt_mem {u : Kv v} (hu : u ∈ Ov v) (i : Ix) : oneAt u i ∈ Ov v := by
  unfold oneAt; split_ifs; exacts [hu, one_mem _]

theorem diag_mem {d : Ix → Kv v} (hd : ∀ i, d i ∈ Ov v) (i j : Ix) : diagonal d i j ∈ Ov v := by
  rw [diagonal_apply]; split_ifs; exacts [hd i, zero_mem _]

theorem mul_memO {A B : M6 (Kv v)} (hA : ∀ i j, A i j ∈ Ov v) (hB : ∀ i j, B i j ∈ Ov v)
    (i j : Ix) : (A * B) i j ∈ Ov v :=
  Dp.zero_iff.1 (MDp.mul_left (fun i j => Dp.zero_iff.2 (hB i j))
    (fun i j => Dp.zero_iff.2 (hA i j)) i j)

theorem inv_det_mem {A : M6 (Ov v)} (hA : IsUnit A.det) : ((A.det : Ov v) : Kv v)⁻¹ ∈ Ov v := by
  obtain ⟨u, hu⟩ := hA
  have : ((A.det : Ov v) : Kv v) * (((u⁻¹ : (Ov v)ˣ) : Ov v) : Kv v) = 1 := by
    rw [← hu]; exact congrArg Subtype.val u.mul_inv
  rw [← eq_inv_of_mul_eq_one_right this]; exact ((u⁻¹ : (Ov v)ˣ) : Ov v).2

/-- **Cartan decomposition.** -/
theorem exists_cartan (g : G6 v) : ∃ k ∈ Cg v 0, ∃ k' ∈ Cg v 0, ∃ d : Ix → Kv v,
    IsDg (k * g * k') d := by
  obtain ⟨n, hn⟩ := exists_vdeep_all fun p : Ix × Ix => mat g p.1 p.2
  have hint : ∀ i j, pp v n * mat g i j ∈ Ov v := fun i j => by
    have := (vdeep_zpow_mul (m := n)).2 (hn (i, j))
    rw [zpow_natCast, add_neg_cancel] at this
    exact Dp.zero_iff.1 (Dp.vdeep.2 this)
  let A : M6 (Ov v) := Matrix.of fun i j => ⟨_, hint i j⟩
  obtain ⟨L, R, d, hL, hR, h⟩ := exists_mul_mul_eq_diagonal A
  let φ := (Ov v).subtype.mapMatrix (m := Ix)
  have hA : φ A = pp v n • mat g := rfl
  have hd : φ (diagonal d) = diagonal fun i => (d i : Kv v) := diagonal_map (map_zero _)
  have h' : φ L * (pp v n • mat g) * φ R = diagonal fun i => (d i : Kv v) := by
    rw [← hA, ← hd, ← h, map_mul, map_mul]
  have hL0 : ((L.det : Ov v) : Kv v) ≠ 0 := by exact_mod_cast hL.ne_zero
  have hR0 : ((R.det : Ov v) : Kv v) ≠ 0 := by exact_mod_cast hR.ne_zero
  obtain ⟨k, hk, ek⟩ := exists_of_matO (A := diagonal (oneAt ((L.det : Ov v) : Kv v)⁻¹) * φ L)
    (by rw [det_mul, det_diagonal, prod_oneAt, det_mapO, inv_mul_cancel₀ hL0])
    (mul_memO (diag_mem (oneAt_mem (inv_det_mem hL))) fun i j => (L i j).2)
  obtain ⟨k', hk', ek'⟩ := exists_of_matO (A := φ R * diagonal (oneAt ((R.det : Ov v) : Kv v)⁻¹))
    (by rw [det_mul, det_diagonal, prod_oneAt, det_mapO, mul_inv_cancel₀ hR0])
    (mul_memO (fun i j => (R i j).2) (diag_mem (oneAt_mem (inv_det_mem hR))))
  refine ⟨k, hk, k', hk', fun i => oneAt ((L.det : Ov v) : Kv v)⁻¹ i * ((pp v n)⁻¹ * d i) *
    oneAt ((R.det : Ov v) : Kv v)⁻¹ i, ?_⟩
  have h2 : φ L * mat g * φ R = diagonal fun i => (pp v n)⁻¹ * (d i : Kv v) := by
    have := congrArg ((pp v n)⁻¹ • ·) h'
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (pp_ne n),
      one_smul] at this
    rw [this, ← diagonal_smul]; rfl
  change mat k * mat g * mat k' = _
  rw [ek, ek', ← diagonal_mul_diagonal, ← diagonal_mul_diagonal, ← h2]
  simp only [Matrix.mul_assoc]

section
variable {H : Subgroup (G6 v)} (hK : Cg v 0 ≤ H)
include hK

theorem mem_of_tv_mem (hH : H ≠ ⊤) {i j : Ix} (h : i ≠ j) {a : Kv v} (ha : tv h a ∈ H) :
    a ∈ Ov v := by
  by_contra h'
  obtain ⟨l, h1, h2⟩ := exists_third i j
  exact hH (eq_top_of_big_tv hK h h1 h2 h' ha)

/-- If a conjugate of `K_v` by `g` lies in a proper overgroup of `K_v`, then `g ∈ K_v`. -/
theorem mem_Cg0_of_conj (hH : H ≠ ⊤) {g : G6 v} (hg : ∀ k ∈ Cg v 0, g * k * g⁻¹ ∈ H) :
    g ∈ Cg v 0 := by
  obtain ⟨k, hk, k', hk', d, hd⟩ := exists_cartan g
  have hconj : ∀ x ∈ Cg v 0, k * g * k' * x * (k * g * k')⁻¹ ∈ H := fun x hx => by
    have := mul_mem (mul_mem (hK hk) (hg _ (mul_mem (mul_mem hk' hx) (inv_mem hk'))))
      (inv_mem (hK hk))
    convert this using 1; group
  have hrat : ∀ i j, i ≠ j → d i / d j ∈ Ov v := fun i j hij => by
    refine mem_of_tv_mem hK hH hij ?_
    have := hconj _ (tv_mem_Cg0 hij (one_mem _))
    rwa [mul_inv_eq_iff_eq_mul.2 (hd.mul_tv hij (c' := d i / d j)
      (by rw [mul_one, div_mul_cancel₀ _ (isDiag_ne hd j)]))] at this
  have hmem : k * g * k' ∈ Cg v 0 := (isDiag_mem_Cg hd).2 fun i => by
    refine Dp.zero_iff.2 (sub_mem ?_ (one_mem _))
    have : d i ^ 6 = ∏ j, d i / d j := by
      rw [Finset.prod_div_distrib, isDiag_det hd, div_one, Finset.prod_const]; rfl
    have h6 : d i ^ 6 ∈ Ov v := by
      rw [this]
      refine prod_mem fun j _ => ?_
      by_cases e : i = j
      · rw [e, div_self (isDiag_ne hd j)]; exact one_mem _
      · exact hrat i j e
    rw [← norm_le_one_iff_mem] at h6 ⊢
    rw [norm_pow] at h6
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h6
  exact (Subgroup.mul_mem_cancel_left _ hk).1 ((Subgroup.mul_mem_cancel_right _ hk').1 hmem)

/-- **Maximality of `K_v`.** -/
theorem mem_Cg0_of_ne_top (hH : H ≠ ⊤) {g : G6 v} (hg : g ∈ H) : g ∈ Cg v 0 :=
  mem_Cg0_of_conj hK hH fun _ hk => mul_mem (mul_mem hg (hK hk)) (inv_mem hg)

end

end

end LayerExclusion.L
end
