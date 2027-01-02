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

public import ThinPart.OrbitGeom.TRz
public import ThinPart.OrbitGeom.TH90

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open NumberField NumberField.Units NumberField.InfinitePlace AddSubgroup

section gen
variable {G M Ω : Type} [Group G] [Fintype G] [AddCommGroup M] [MulAction G Ω] [Fintype Ω]

/-- The integer combinations of the rows of `A`. -/
def rowE (A : Ω → Ω → ℝ) : (Ω → ℤ) →+ (Ω → ℝ) :=
  (Fintype.linearCombination ℤ A).toAddMonoidHom

theorem rowE_app (A : Ω → Ω → ℝ) (c : Ω → ℤ) : rowE A c = cmb A fun i => (c i : ℝ) := by
  simp [rowE, Fintype.linearCombination_apply, cmb, Int.cast_smul_eq_zsmul]

theorem rowE_single (A : Ω → Ω → ℝ) (i : Ω) : rowE A (Pi.single i 1) = A i := by
  simp [rowE]

/-- The inverse of the matrix with rows `A`. -/
def rowInv (A : Ω → Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) := (Matrix.of A)⁻¹.vecMulLinear

theorem rowInv_cmb {A : Ω → Ω → ℝ} (hA : adet A ≠ 0) (c : Ω → ℝ) : rowInv A (cmb A c) = c := by
  have e : cmb A c = Matrix.vecMul c (Matrix.of A) := by
    ext j; simp [cmb, Matrix.vecMul, dotProduct]
  rw [e, rowInv, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (abs_ne_zero.1 hA)), Matrix.vecMul_one]

theorem cmb_rowInv {A : Ω → Ω → ℝ} (hA : adet A ≠ 0) (c : Ω → ℝ) : cmb A (rowInv A c) = c := by
  have e : ∀ c, cmb A c = Matrix.vecMul c (Matrix.of A) := fun c => by
    ext j; simp [cmb, Matrix.vecMul, dotProduct]
  rw [e, rowInv, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (abs_ne_zero.1 hA)), Matrix.vecMul_one]

theorem emb_rowE {A : Ω → Ω → ℝ} (hA : adet A ≠ 0) : Emb' (rowE A) :=
  Emb'.of_basis (Pi.basisFun ℤ Ω) (rowInv A) fun i => by
    rw [rowE_app, rowInv_cmb hA]; ext j; simp [std, Pi.single_apply, eq_comm]

theorem vol_rowE (A : Ω → Ω → ℝ) : vol (rowE A) ⊤ = adet A := by
  rw [vol_eq _ ((Pi.basisFun ℤ Ω).map AddSubgroup.topEquiv.symm.toIntLinearEquiv)]
  exact congrArg adet (funext fun i => rowE_single A i)

/-- The action induced through an injective homomorphism with stable range. -/
def indAct (b : Act G (Ω → ℝ)) (e : M →+ (Ω → ℝ)) (he : Function.Injective e)
    (hs : b.Stable e.range) : Act G M :=
  let φ := AddMonoidHom.ofInjective he
  have hφ : ∀ y, e (φ.symm y) = y := fun y => congrArg Subtype.val (φ.apply_symm_apply y)
  { toFun := fun g => AddMonoidHom.mk' (fun x => φ.symm ⟨b g (e x), hs g _ ⟨x, rfl⟩⟩)
      fun x y => he (by simp only [map_add, hφ])
    map_one' := AddMonoidHom.ext fun x => he ((hφ _).trans (b.one_app _))
    map_mul' := fun g h => AddMonoidHom.ext fun x => he (by
      change e (φ.symm _) = e (φ.symm ⟨b g (e (φ.symm _)), _⟩)
      rw [hφ]; simp only [hφ]; exact b.mul_app _ _ _) }

theorem hom_indAct (b : Act G (Ω → ℝ)) (e : M →+ (Ω → ℝ)) (he : Function.Injective e)
    (hs : b.Stable e.range) : Hom (indAct b e he hs) b e := fun g x =>
  congrArg Subtype.val ((AddMonoidHom.ofInjective he).apply_symm_apply _)

variable (G) in
/-- The realization spanned by the rows of `A`. -/
def rzOf (A : Ω → Ω → ℝ) (hA : adet A ≠ 0) (hs : (pact G Ω ℝ).Stable (rowE A).range) :
    Rz G Ω (Ω → ℤ) where
  a := indAct _ _ (emb_rowE hA).inj hs
  e := rowE A
  hom := hom_indAct _ _ _ hs
  emb := emb_rowE hA
  full := eq_top_iff.2 fun u _ => by
    rw [← cmb_rowInv hA u]
    exact cmb_mem (v := A) (U := Submodule.span ℝ _)
      (fun i => Submodule.subset_span (Set.mem_range.2 ⟨_, rowE_single A i⟩)) _

end gen

section fld
variable {K : Type} [Field K] [NumberField K]

/-- The logarithm of `x` at `w`. -/
def lgH (w : InfinitePlace K) : Fld K →+ ℝ :=
  AddMonoidHom.mk' (fun x => log (w x.val)) fun x y => by
    rw [val_add, map_mul, log_mul (pos_iff.2 x.toMul.ne_zero).ne' (pos_iff.2 y.toMul.ne_zero).ne']

theorem lgH_app (w : InfinitePlace K) (x : Fld K) : lgH w x = log (w x.val) := rfl

variable (K) in
/-- The place indexing the extra direction. -/
abbrev w0 : InfinitePlace K := dirichletUnitTheorem.w₀

variable (K) in
/-- The unit attached to the index `i`. -/
def gen (i : InfinitePlace K) : Fld K :=
  if h : i = w0 K then 0 else ofU (.ofMul (fundSystem K ((equivFinRank K).symm ⟨i, h⟩)))

variable (K) in
/-- The matrix of the extended unit lattice. -/
def umat (i w : InfinitePlace K) : ℝ :=
  if h : i = w0 K then (w.mult : ℝ)
  else w.mult * (w (fundSystem K ((equivFinRank K).symm ⟨i, h⟩))).log

theorem adet_umat : adet (umat K) = finrank ℚ K * regulator K :=
  (finrank_mul_regulator_eq_det K (w0 K) (equivFinRank K).symm).symm

theorem adet_umat_ne : adet (umat K) ≠ 0 := by
  rw [adet_umat]
  exact mul_ne_zero (Nat.cast_ne_zero.2 finrank_pos.ne') (regulator_ne_zero K)

variable (K) in
/-- The unit underlying a point of the extended unit lattice. -/
def uval : (InfinitePlace K → ℤ) →+ Fld K := (Fintype.linearCombination ℤ (gen K)).toAddMonoidHom

/-- The extra coordinate. -/
def uext (c : InfinitePlace K → ℤ) : ℤ := c (w0 K)

/-- The weighted logarithms, shifted by `t`. -/
def wlog (x : Fld K) (t : ℤ) (w : InfinitePlace K) : ℝ := w.mult * (lgH w x + t)

theorem wlog_add (x y : Fld K) (s t : ℤ) : wlog (x + y) (s + t) = wlog x s + wlog y t := by
  ext w; simp [wlog]; ring

theorem wlog_zero : wlog (0 : Fld K) 0 = 0 := by ext w; simp [wlog]

theorem wlog_zsmul (n : ℤ) (x : Fld K) (t : ℤ) : wlog (n • x) (n * t) = n • wlog x t := by
  ext w; simp [wlog]; ring

theorem umat_eq (i : InfinitePlace K) :
    umat K i = wlog (gen K i) (if i = w0 K then 1 else 0) := by
  ext w; unfold umat gen wlog; split_ifs <;> simp [lgH_app, ofU_val, val_zero]

theorem uemb_eq (c : InfinitePlace K → ℤ) : rowE (umat K) c = wlog (uval K c) (uext c) := by
  let f : (InfinitePlace K → ℤ) →+ (InfinitePlace K → ℝ) :=
    AddMonoidHom.mk' (fun c => wlog (uval K c) (uext c)) fun c d => by
      rw [map_add, ← wlog_add]; rfl
  change _ = f c
  rw [← Finset.univ_sum_single c, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (c i) : _ → ℤ) = c i • Pi.single i 1 by rw [← Pi.single_smul]; simp,
    map_zsmul, map_zsmul, rowE_single, umat_eq]
  congr 1
  change _ = wlog (uval K _) ((Pi.single i 1 : _ → ℤ) (w0 K))
  simp [uval, Pi.single_apply, eq_comm]

theorem uval_mem (c : InfinitePlace K → ℤ) : uval K c ∈ ofU.range := by
  change ∑ i, c i • gen K i ∈ _
  refine sum_mem fun i _ => zsmul_mem ?_ _
  unfold gen; split_ifs
  · exact zero_mem _
  · exact ⟨_, rfl⟩

theorem exists_uval {x : Fld K} (hx : x ∈ ofU.range) (t : ℤ) :
    ∃ c : InfinitePlace K → ℤ, uext c = t ∧ rowE (umat K) c = wlog x t := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨⟨⟨ζ, hζ⟩, a⟩, hu, -⟩ := exist_unique_eq_mul_prod K u.toMul
  dsimp only at hu
  let c : InfinitePlace K → ℤ := fun i =>
    if h : i = w0 K then t else a ((equivFinRank K).symm ⟨i, h⟩)
  have hc : uext c = t := dif_pos rfl
  refine ⟨c, hc, ?_⟩
  rw [uemb_eq, hc]
  have e : uval K c = ofU (.ofMul (∏ i, fundSystem K i ^ a i)) := by
    change ∑ i, c i • gen K i = _
    rw [ofMul_prod, map_sum, Fintype.sum_eq_add_sum_subtype_ne _ (w0 K)]
    simp only [gen, dif_pos, smul_zero, zero_add]
    refine Fintype.sum_equiv (equivFinRank K).symm _ _ fun i => ?_
    simp [c, i.2]
  rw [e, show u = .ofMul u.toMul from rfl, hu, ofMul_mul, map_add]
  unfold wlog
  ext w
  have z : lgH w (ofU (.ofMul ζ)) = 0 := by rw [lgH_app, ofU_val, (mem_torsion K).1 hζ w, log_one]
  rw [map_add, z, zero_add]

theorem mem_uemb {v : InfinitePlace K → ℝ} :
    v ∈ (rowE (umat K)).range ↔ ∃ x ∈ ofU.range, ∃ t, v = wlog x t :=
  ⟨fun ⟨c, e⟩ => ⟨_, uval_mem c, _, e ▸ uemb_eq c⟩, fun ⟨_, hx, t, e⟩ =>
    let ⟨c, _, h⟩ := exists_uval hx t; ⟨c, h.trans e.symm⟩⟩

theorem sum_wlog {x : Fld K} (hx : x ∈ ofU.range) (t : ℤ) :
    ∑ w, wlog x t w = finrank ℚ K * t := by
  obtain ⟨u, rfl⟩ := hx
  have := sum_mult_mul_log u.toMul
  simp only [wlog, mul_add, sum_add_distrib, ← sum_mul, lgH_app]
  rw [show ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (ofU u).val) = 0 from this, zero_add,
    ← sum_mult_eq (K := K)]
  push_cast; rfl

end fld

section gal
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

theorem mult_smul (g : L ≃ₐ[k] L) (w : InfinitePlace L) : (g • w).mult = w.mult := by
  simp only [mult, isReal_smul_iff]

theorem wlog_gact (g : L ≃ₐ[k] L) (x : Fld L) (t : ℤ) :
    wlog (gact k L g x) t = pact _ _ ℝ g (wlog x t) := by
  ext w
  rw [pact_app, wlog, wlog, mult_smul]; rfl

theorem stable_uemb : (pact (L ≃ₐ[k] L) (InfinitePlace L) ℝ).Stable (rowE (umat L)).range :=
  fun g v hv => by
    obtain ⟨x, hx, t, rfl⟩ := mem_uemb.1 hv
    exact mem_uemb.2 ⟨_, gact_stable_ofU g x hx, t, (wlog_gact g x t).symm⟩

variable (k L) in
/-- The extended unit lattice of `L`. -/
def urz : Rz (L ≃ₐ[k] L) (InfinitePlace L) (InfinitePlace L → ℤ) :=
  rzOf _ (umat L) adet_umat_ne stable_uemb

theorem urz_e (c : InfinitePlace L → ℤ) : (urz k L).e c = wlog (uval L c) (uext c) := uemb_eq c

end gal

end

end Shared.Tm
