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

public import SuperApproximation.Product.Main
public import SuperApproximation.Perfect.Lattices
public import SuperApproximation.Return.NilMat

/-!
# Coordinates on the radical

`RCoord q₀ R N φ` is a parametrization `emb : ℚ^N → R` with a section `co`, scaled so that
for integral `z` the matrices `emb z`, `exp (emb z)` and the vector `φ (emb z)` are integral.
The rank `N` can be taken to be the total rank of a `NilSys`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Finset Module
open Shared (QMat QVec)
open ModelSetup.PO (pj pj_mem pj_fix)
open IsNilpotent (exp)

noncomputable section

variable {q₀ d r n N : ℕ} {R : Submodule ℚ (QMat d)}

/-! ### Dimension -/

theorem finrank_layC {W W' : Submodule ℚ (QMat d)} (C : LayC W W' n) :
    finrank ℚ W ≤ n + finrank ℚ W' := by
  have h : W ≤ LinearMap.range C.emb ⊔ W' := fun x hx => by
    rw [← add_sub_cancel (C.emb (C.co x)) x]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (C.sub_mem x hx)
  have h1 := (LinearMap.finrank_range_le C.emb).trans (finrank_fin_fun ℚ).le
  exact (Submodule.finrank_mono h).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_right h1 _))

theorem finrank_le_totRank (S : NilSys q₀ R r n) : finrank ℚ R ≤ totRank r S.D := by
  have key : ∀ j ≤ r, finrank ℚ (lcs R (r - j)) ≤ ∑ i ∈ Ico (r - j) r, S.D i := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, S.nil.lcs_bot le_rfl, finrank_bot]; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [show r - j = r - (j + 1) + 1 by omega] at h1
      rw [sum_eq_sum_Ico_succ_bot (by omega)]
      exact (finrank_layC (S.L _)).trans (Nat.add_le_add_left h1 _)
  have := key r le_rfl
  rwa [Nat.sub_self, ← range_eq_Ico] at this

/-- Coordinates on `R` in any dimension at least that of `R`. -/
theorem exists_coord (R : Submodule ℚ (QMat d)) (hN : finrank ℚ R ≤ N) :
    ∃ (emb : QVec N →ₗ[ℚ] QMat d) (co : QMat d →ₗ[ℚ] QVec N),
      (∀ z, emb z ∈ R) ∧ ∀ x ∈ R, emb (co x) = x := by
  let b := (finBasis ℚ R).equivFun
  let up : QVec (finrank ℚ R) →ₗ[ℚ] QVec N :=
    { toFun := fun v i => if h : (i : ℕ) < finrank ℚ R then v ⟨i, h⟩ else 0
      map_add' := fun v w => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v => by ext i; simp only [Pi.smul_apply]; split_ifs <;> simp }
  let dn : QVec N →ₗ[ℚ] QVec (finrank ℚ R) := LinearMap.funLeft ℚ ℚ (Fin.castLE hN)
  have e : ∀ v, dn (up v) = v := fun v => by ext i; simp [dn, up]
  refine ⟨R.subtype ∘ₗ b.symm.toLinearMap ∘ₗ dn,
    up ∘ₗ b.toLinearMap ∘ₗ (pj R).codRestrict R (pj_mem R), fun z => (b.symm _).2, fun x hx => ?_⟩
  have : (pj R).codRestrict R (pj_mem R) x = ⟨x, hx⟩ := Subtype.ext (pj_fix hx)
  simp [this, e]

/-! ### Integrality -/

/-- An integer vector over `ℚ`. -/
def zq (z : Fin N → ℕ) : QVec N := fun i => z i

theorem exists_exp_int (hn : NilLie R r) (q₀ : ℕ) : ∃ c : ℕ, 0 < c ∧
    ∀ x ∈ R, x ∈ mL q₀ d → exp (c • x) ∈ mL q₀ d := by
  obtain ⟨c, hc, z, hz⟩ := clear_den fun k : Fin r => expC k
  refine ⟨c, hc, fun x hx hi => ?_⟩
  rw [← sub_add_cancel (exp (c • x)) 1, hn.exp_eq (nsmul_mem hx c)]
  refine add_mem (sum_mem fun k hk => ?_) mL_one
  rw [pow_succ', smul_mul_assoc, smul_comm, nsmul_smul_int (hz ⟨k, mem_range.1 hk⟩)]
  exact zsmul_mem (mL_mul hi (mL_pow (nsmul_mem hi c) k)) _

theorem zq_mem (z : Fin N → ℕ) : zq z ∈ vL q₀ N := fun i => natCast_mem _ _

/-- Integral coordinates on `R`. -/
structure RCoord (q₀ : ℕ) (R : Submodule ℚ (QMat d)) (N : ℕ) (φ : QMat d →ₗ[ℚ] QVec n) where
  emb : QVec N →ₗ[ℚ] QMat d
  co : QMat d →ₗ[ℚ] QVec N
  mem : ∀ z, emb z ∈ R
  emb_co : ∀ x ∈ R, emb (co x) = x
  int_exp : ∀ z, exp (emb (zq z)) ∈ mL q₀ d
  int_phi : ∀ z, φ (emb (zq z)) ∈ vL q₀ n

theorem nonempty_rcoord (hn : NilLie R r) (q₀ : ℕ) (hN : finrank ℚ R ≤ N)
    (φ : QMat d →ₗ[ℚ] QVec n) : Nonempty (RCoord q₀ R N φ) := by
  obtain ⟨emb, co, h1, h2⟩ := exists_coord R hN
  obtain ⟨a, ha, hA⟩ := exists_bnd_v (q₀ := q₀) mL_closed exists_mL_den emb
  obtain ⟨b, hb, hB⟩ := exists_exp_int hn q₀
  obtain ⟨c, hc, hC⟩ := exists_bnd_v (q₀ := q₀) vL_closed exists_vL_den (φ ∘ₗ emb)
  have hC0 : ((c * (b * a) : ℕ) : ℚ) ≠ 0 := by positivity
  have e : ∀ z, ((c * (b * a) : ℕ) • emb) z = c • b • a • emb z := fun z => by
    rw [LinearMap.smul_apply, mul_smul, mul_smul]
  refine ⟨⟨(c * (b * a) : ℕ) • emb, ((c * (b * a) : ℕ) : ℚ)⁻¹ • co, fun z => nsmul_mem (h1 z) _,
    fun x hx => ?_, fun z => ?_, fun z => ?_⟩⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, mul_inv_cancel₀ hC0, one_smul, h2 x hx]
  · rw [e, smul_comm c b]
    exact hB _ (nsmul_mem (nsmul_mem (h1 _) _) _)
      (nsmul_mem (InM.one_iff.1 (hA 1 _ (InM.one_iff.2 (zq_mem z)))) _)
  · rw [LinearMap.smul_apply, map_nsmul, mul_comm, mul_smul]
    exact nsmul_mem (InM.one_iff.1 (hC 1 _ (InM.one_iff.2 (zq_mem z)))) _

end

end ProductTheory.Ret.Loc
