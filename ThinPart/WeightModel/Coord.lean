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

public import ThinPart.WeightModel.Cyc

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst)

noncomputable section

/-! # Canonical coordinates on cyclic modules and the construction of blocks -/

/-- An integer matrix over a field. -/
abbrev mz {n : ℕ} (F : Type) [Field F] (A : Matrix (Fin n) (Fin n) ℤ) : Mat n F :=
  A.map (Int.cast : ℤ → F)

theorem det_mz {n : ℕ} {F : Type} [Field F] (A : Matrix (Fin n) (Fin n) ℤ) :
    (mz F A).det = A.det := ((Int.castRingHom F).map_det A).symm

/-- The value of the scaled projection on the top vector. -/
def kap {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (K : ℕ) : ℤ := gst C ^ K * K.factorial

theorem kap_ne (S : RSys) (K : ℕ) : kap S.C K ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (gst_pos S).ne') (by exact_mod_cast K.factorial_ne_zero)

section Proj
variable {S : RSys} {D n : ℕ} {F : Type} [Field F] {c : Bracket D F} (R : RFr S c)
  (M : LRep c n) (lam : Fin S.r → ℤ)

/-- The scaled projection onto the top line. -/
def prj : ℕ → Mat n F
  | 0 => 1
  | K + 1 => prj K * (M.τ (hμ R (gμ S.C)) -
      ((lam ⬝ᵥ gμ S.C - gst S.C * (K + 1) : ℤ) : F) • 1)

variable {R M lam} {v : Vec n F}

theorem IsTop.prj_low (hv : IsTop R M lam v) (K : ℕ) (w : Wd S.r) :
    prj R M lam K *ᵥ (low R M w *ᵥ v) =
      ((∏ k ∈ range K, gst S.C * ((k : ℤ) + 1 - w.length) : ℤ) : F) • (low R M w *ᵥ v) := by
  induction K with
  | zero => simp [prj]
  | succ K ih =>
    rw [prj, ← mulVec_mulVec, sub_mulVec, hv.g_low, smul_mulVec, one_mulVec, ← sub_smul,
      mulVec_smul, ih, smul_smul, prod_range_succ]
    congr 1; push_cast; ring

theorem IsTop.prj_v (hv : IsTop R M lam v) (K : ℕ) :
    prj R M lam K *ᵥ v = (kap S.C K : F) • v := by
  have := hv.prj_low K []
  simp only [low_nil, one_mulVec, List.length_nil, Nat.cast_zero, sub_zero] at this
  rw [this, kap, prod_mul_distrib, prod_const, card_range, ← prod_range_add_one_eq_factorial]
  push_cast; rfl

theorem IsTop.prj_zero (hv : IsTop R M lam v) {K : ℕ} {w : Wd S.r} (h0 : w ≠ [])
    (hK : w.length ≤ K) : prj R M lam K *ᵥ (low R M w *ᵥ v) = 0 := by
  have : 0 < w.length := List.length_pos_iff.2 h0
  rw [hv.prj_low, prod_eq_zero (i := w.length - 1) (mem_range.2 (by omega))
    (by rw [Nat.cast_sub this]; simp), Int.cast_zero, zero_smul]

theorem prj_mem (A : Subalgebra F (Mat n F)) (hA : M.τ (hμ R (gμ S.C)) ∈ A) (K : ℕ) :
    prj R M lam K ∈ A := by
  induction K with
  | zero => exact one_mem _
  | succ K ih => exact mul_mem ih (sub_mem hA (A.smul_mem (one_mem _) _))

theorem low_mem_alg (w : Wd S.r) : low R M w ∈ M.alg := by
  induction w with
  | nil => exact one_mem _
  | cons j w ih => exact mul_mem (M.mem_alg _) ih

theorem up_mem_alg (u : Wd S.r) : up R M u ∈ M.alg := by
  induction u with
  | nil => exact one_mem _
  | cons j w ih => exact mul_mem ih (M.mem_alg _)

end Proj

section Compress
variable {D n k : ℕ} {F : Type} [Field F] {c : Bracket D F} (M : LRep c n)
  (ι : Vec k F →ₗ[F] Vec n F) (p : Vec n F →ₗ[F] Vec k F)

/-- Compression of matrices. -/
def cmpL : Mat n F →ₗ[F] Mat k F where
  toFun A := LinearMap.toMatrix' (p ∘ₗ toLin' A ∘ₗ ι)
  map_add' A B := by rw [map_add, LinearMap.add_comp, LinearMap.comp_add, map_add]
  map_smul' t A := by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, map_smul]; rfl

theorem cmpL_apply (A : Mat n F) (t : Vec k F) : cmpL ι p A *ᵥ t = p (A *ᵥ ι t) := by
  simp [cmpL]

theorem cmpL_mul {A B : Mat n F} (h : ∀ t, ι (p (B *ᵥ ι t)) = B *ᵥ ι t) :
    cmpL ι p (A * B) = cmpL ι p A * cmpL ι p B :=
  toLin'.injective (LinearMap.ext fun t => by
    simp only [toLin'_apply, ← mulVec_mulVec, cmpL_apply, h])

/-- The representation on a summand. -/
def LRep.compress (_ : ∀ t, p (ι t) = t) (h : ∀ x t, ι (p (M.τ x *ᵥ ι t)) = M.τ x *ᵥ ι t) :
    LRep c k where
  τ := cmpL ι p ∘ₗ M.τ
  hom x y := by
    simp only [LinearMap.comp_apply, M.hom, map_sub, cmpL_mul ι p (h x), cmpL_mul ι p (h y)]

theorem LRep.compress_apply (h1 : ∀ t, p (ι t) = t)
    (h : ∀ x t, ι (p (M.τ x *ᵥ ι t)) = M.τ x *ᵥ ι t) (x : Vec D F) (t : Vec k F) :
    (M.compress ι p h1 h).τ x *ᵥ t = p (M.τ x *ᵥ ι t) := cmpL_apply _ _ _ _

end Compress

namespace Top
variable {S : RSys} {D n : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} {R : RFr S c}
  {M : LRep c n} {lam : Fin S.r → ℤ} (T : Top R M lam)

theorem grm_eq {k : ℕ} (u w : Fin k → Wd S.r) :
    (Matrix.of fun a b => T.g (u a) (T.f (w b))) = mz F (grm S.C lam u w) := by
  ext a b; exact T.g_f _ _

include T in
theorem le_of_good (k : ℕ) (p : (Fin k → Wd S.r) × (Fin k → Wd S.r)) (hp : Good S.C lam p) :
    k ≤ finrank F (cyc R M T.v) :=
  le_finrank_of_minor T.f T.g p.1 p.2 (by rw [T.grm_eq, det_mz]; exact_mod_cast hp.1)

include T in
theorem good : Good S.C lam (sel S.C lam) := good_sel T.le_of_good

theorem rk_eq : rk S.C lam = finrank F (cyc R M T.v) := by
  refine le_antisymm (T.le_of_good _ _ T.good) ?_
  obtain ⟨u, w, h⟩ := exists_minor T.f T.g fun x hx h => T.eq_zero hx h
  rw [T.grm_eq, det_mz] at h
  obtain ⟨u', hu'⟩ := exists_good (Int.cast_ne_zero.1 h)
  exact le_rk T.le_of_good hu'

/-- The embedding of canonical coordinates. -/
def emb : Vec (rk S.C lam) F →ₗ[F] Vec n F :=
  Fintype.linearCombination F fun b => T.f ((sel S.C lam).2 b)

/-- The functionals of the canonical minor. -/
def obs : Vec n F →ₗ[F] Vec (rk S.C lam) F := LinearMap.pi fun a => T.g ((sel S.C lam).1 a)

/-- Canonical coordinates. -/
def crd : Vec n F →ₗ[F] Vec (rk S.C lam) F := toLin' (mz F (G0 S.C lam))⁻¹ ∘ₗ T.obs

theorem emb_apply (t : Vec (rk S.C lam) F) :
    T.emb t = ∑ b, t b • T.f ((sel S.C lam).2 b) := Fintype.linearCombination_apply _ _ _

theorem obs_emb (t : Vec (rk S.C lam) F) : T.obs (T.emb t) = mz F (G0 S.C lam) *ᵥ t := by
  rw [G0, ← T.grm_eq]
  ext a
  simp [obs, emb_apply, mulVec, dotProduct, mul_comm]

include T in
theorem isUnit_G0 : IsUnit (mz F (G0 S.C lam)).det := by
  rw [det_mz]; exact (Int.cast_ne_zero.2 T.good.1).isUnit

theorem crd_emb (t : Vec (rk S.C lam) F) : T.crd (T.emb t) = t := by
  rw [crd, LinearMap.comp_apply, obs_emb, toLin'_apply, mulVec_mulVec,
    nonsing_inv_mul _ T.isUnit_G0, one_mulVec]

theorem emb_mem (t : Vec (rk S.C lam) F) : T.emb t ∈ cyc R M T.v := by
  rw [emb_apply]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (low_mem _ _)

theorem emb_crd {x : Vec n F} (hx : x ∈ cyc R M T.v) : T.emb (T.crd x) = x := by
  have hinj : Function.Injective T.emb := Function.LeftInverse.injective T.crd_emb
  have : LinearMap.range T.emb = cyc R M T.v :=
    Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨t, rfl⟩; exact T.emb_mem t)
      (by rw [LinearMap.finrank_range_of_inj hinj, ← T.rk_eq]; simp)
  rw [← this] at hx
  obtain ⟨t, rfl⟩ := hx
  rw [crd_emb]

theorem f_eq_zero {w : Wd S.r} (hw : dep S.C lam < w.length) : T.f w = 0 := by
  have : T.obs (T.f w) = 0 := funext fun a => by
    change T.g _ _ = 0
    rw [g_f, Int.cast_eq_zero]
    by_contra h
    have h1 := (shap_spec _ _ h).length_eq
    have h2 := (sel_perm T.good a).length_eq
    have := le_dep S.C lam a
    omega
  rw [← T.emb_crd (x := T.f w) (low_mem _ w), crd, LinearMap.comp_apply, this, map_zero, map_zero]

/-- The scaled projection acts through the top functional. -/
theorem prj_apply {x : Vec n F} (hx : x ∈ cyc R M T.v) :
    prj R M lam (dep S.C lam) *ᵥ x = ((kap S.C (dep S.C lam) : F) * T.π x) • T.v := by
  refine T.ind (P := fun x => prj R M lam (dep S.C lam) *ᵥ x =
    ((kap S.C (dep S.C lam) : F) * T.π x) • T.v) (by simp)
    (fun x y h1 h2 => by rw [mulVec_add, h1, h2, map_add, mul_add, add_smul])
    (fun t x h => by rw [mulVec_smul, h, map_smul, smul_smul, smul_eq_mul, mul_left_comm])
    (fun w => ?_) hx
  rcases w with _ | ⟨i, w⟩
  · rw [f_nil, T.hv.prj_v, T.π_v, mul_one]
  · rw [T.π_low, mul_zero, zero_smul]
    by_cases hK : (i :: w).length ≤ dep S.C lam
    · exact T.hv.prj_zero (by simp) hK
    · rw [T.f_eq_zero (not_le.1 hK), mulVec_zero]

/-- The rank one operators of the canonical minor. -/
def op (R : RFr S c) (M : LRep c n) (lam : Fin S.r → ℤ) (b a : Fin (rk S.C lam)) : Mat n F :=
  low R M ((sel S.C lam).2 b) * prj R M lam (dep S.C lam) * up R M ((sel S.C lam).1 a)

theorem op_mem (b a : Fin (rk S.C lam)) : op R M lam b a ∈ M.alg :=
  mul_mem (mul_mem (low_mem_alg _) (prj_mem _ (M.mem_alg _) _)) (up_mem_alg _)

theorem op_apply (b a : Fin (rk S.C lam)) {x : Vec n F} (hx : x ∈ cyc R M T.v) :
    op R M lam b a *ᵥ x = ((kap S.C (dep S.C lam) : F) * T.obs x a) • T.f ((sel S.C lam).2 b) := by
  have hup : ∀ u : Wd S.r, up R M u *ᵥ x ∈ cyc R M T.v := fun u => by
    induction u generalizing x with
    | nil => simpa using hx
    | cons i u ih => rw [up_cons_apply]; exact ih (T.hv.inv T.hc T.hs _ _ hx)
  rw [op, ← mulVec_mulVec, ← mulVec_mulVec, T.prj_apply (hup _), mulVec_smul]; rfl

/-- Every operator in canonical coordinates is a combination of the rank one operators. -/
theorem sum_op (A : Mat (rk S.C lam) F) {x : Vec n F} (hx : x ∈ cyc R M T.v) :
    (∑ b, ∑ a, (A * (mz F (G0 S.C lam))⁻¹) b a • op R M lam b a) *ᵥ x =
      (kap S.C (dep S.C lam) : F) • T.emb (A *ᵥ T.crd x) := by
  rw [emb_apply, smul_sum, sum_mulVec, crd, LinearMap.comp_apply, toLin'_apply, mulVec_mulVec]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_mulVec, smul_mulVec, T.op_apply b _ hx, smul_smul, ← sum_smul]
  congr 1
  rw [mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-! ### The block -/

/-- The representation in canonical coordinates. -/
def rep : LRep c (rk S.C lam) :=
  M.compress T.emb T.crd T.crd_emb fun x t => T.emb_crd (T.hv.inv T.hc T.hs x _ (T.emb_mem t))

theorem rep_apply (x : Vec D F) (t : Vec (rk S.C lam) F) :
    T.rep.τ x *ᵥ t = T.crd (M.τ x *ᵥ T.emb t) := M.compress_apply _ _ _ _ x t

theorem emb_rep (x : Vec D F) (t : Vec (rk S.C lam) F) :
    T.emb (T.rep.τ x *ᵥ t) = M.τ x *ᵥ T.emb t := by
  rw [rep_apply, T.emb_crd (T.hv.inv T.hc T.hs _ _ (T.emb_mem t))]

theorem emb_low (w : Wd S.r) (t : Vec (rk S.C lam) F) :
    T.emb (low R T.rep w *ᵥ t) = low R M w *ᵥ T.emb t := by
  induction w with
  | nil => simp
  | cons j w ih => rw [low_cons_apply, low_cons_apply, emb_rep, ih]

theorem emb_inj : Function.Injective T.emb := Function.LeftInverse.injective T.crd_emb

theorem emb_single (b : Fin (rk S.C lam)) :
    T.emb (Pi.single b 1) = T.f ((sel S.C lam).2 b) := by simp [emb]

theorem isTop_rep : IsTop R T.rep lam (T.crd T.v) where
  ne h := T.hv.ne (by rw [← T.emb_crd (self_mem _), h, map_zero])
  wt j := T.emb_inj (by rw [emb_rep, map_smul, T.emb_crd (self_mem _), T.hv.wt])
  kill j := T.emb_inj (by rw [emb_rep, map_zero, T.emb_crd (self_mem _), T.hv.kill])

theorem gen_rep : cyc R T.rep (T.crd T.v) = ⊤ := by
  have : cyc R M T.v ≤ (cyc R T.rep (T.crd T.v)).map T.emb := cyc_le fun w =>
    ⟨_, low_mem _ w, by rw [emb_low, T.emb_crd (self_mem _)]⟩
  refine eq_top_iff.2 fun t _ => ?_
  obtain ⟨t', ht', e⟩ := this (T.emb_mem t)
  rwa [← T.emb_inj e]

theorem diag_rep (j : Fin S.r) :
    T.rep.τ (hS R j) = diagonal fun a => (wwt S.C lam ((sel S.C lam).2 a) j : F) :=
  toLin'.injective <| (Pi.basisFun F _).ext fun b => by
    simp only [Pi.basisFun_apply, toLin'_apply, diagonal_mulVec_single, mul_one]
    refine T.emb_inj ?_
    have e : (Pi.single b (wwt S.C lam ((sel S.C lam).2 b) j : F) : Vec _ F) =
        (wwt S.C lam ((sel S.C lam).2 b) j : F) • Pi.single b 1 := by
      ext a; by_cases h : a = b <;> simp [h]
    rw [e, emb_rep, map_smul, emb_single]
    exact T.hv.wt_low _ j

theorem alg_eq_top (hgen : cyc R M T.v = ⊤) : M.alg = ⊤ := by
  refine eq_top_iff.2 fun B _ => ?_
  let A := LinearMap.toMatrix' (T.crd ∘ₗ toLin' B ∘ₗ T.emb)
  have hmem : (∑ b, ∑ a, (A * (mz F (G0 S.C lam))⁻¹) b a • op R M lam b a) ∈ M.alg :=
    sum_mem fun b _ => sum_mem fun a _ => M.alg.smul_mem (op_mem b a) _
  have hk : (kap S.C (dep S.C lam) : F) ≠ 0 := Int.cast_ne_zero.2 (kap_ne S _)
  have e : (∑ b, ∑ a, (A * (mz F (G0 S.C lam))⁻¹) b a • op R M lam b a) =
      (kap S.C (dep S.C lam) : F) • B := toLin'.injective (LinearMap.ext fun x => by
    have hx : x ∈ cyc R M T.v := hgen ▸ Submodule.mem_top
    rw [toLin'_apply, toLin'_apply, T.sum_op A hx, smul_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [LinearMap.comp_apply, toLin'_apply, T.emb_crd hx]
    rw [T.emb_crd (hgen ▸ Submodule.mem_top)])
  rw [e] at hmem
  simpa [hk] using M.alg.smul_mem hmem (kap S.C (dep S.C lam) : F)⁻¹

/-- The block cut out by a highest weight vector. -/
def blk' : Blk R lam where
  n := rk S.C lam
  rep := T.rep
  wt a := wwt S.C lam ((sel S.C lam).2 a)
  diag := T.diag_rep
  top := T.crd T.v
  isTop := T.isTop_rep
  gen := T.gen_rep
  full := by
    obtain ⟨T', hT'⟩ := T.isTop_rep.exists_top T.hc T.hs
    exact T'.alg_eq_top (by rw [hT', gen_rep])

end Top

end

end WeightModel.HW
