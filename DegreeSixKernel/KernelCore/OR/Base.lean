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
public import DegreeSixKernel.KernelCore.OR.DivLat
public import DegreeSixKernel.KernelCore.Ap.Fin
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conjugating an integral element into the order at finitely many places -/

set_option autoImplicit false
set_option linter.all false

namespace KernelCore.OR

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Loc KernelCore.Ap KernelCore.Mv WithZero Polynomial
  Matrix Module

noncomputable section
variable {Z : Setup} {v : Place}

/-! ## A homogeneous function without zeros is proper -/

section Homog

variable {ι : Type} [Fintype ι] {F : (ι → Kv v) → Kv v}

theorem exists_homog_bound (hF : Continuous F) (h0 : ∀ c, F c = 0 → c = 0) :
    ∃ k : ℕ, ∀ c : ι → Kv v,
      (∀ i, VDeep v 0 (c i)) → VDeep v k (F c) → ∀ i, VDeep v 1 (c i) := by
  by_contra H
  push Not at H
  let t : ℕ → Set (ι → Kv v) := fun k ↦
    {c | (∀ i, VDeep v 0 (c i)) ∧ ¬ (∀ i, VDeep v 1 (c i))} ∩ F ⁻¹' {x | VDeep v k x}
  have hc0' : IsClosed {c : ι → Kv v | ∀ i, VDeep v 0 (c i)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (isClosed_vdeep (v := v) 0).preimage (continuous_apply (A := fun _ : ι ↦ Kv v) i)
  have h1 : IsOpen {c : ι → Kv v | ∀ i, VDeep v 1 (c i)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ (isOpen_vdeep (v := v) 1).preimage (continuous_apply (A := fun _ : ι ↦ Kv v) i)
  have hcl : ∀ k, IsClosed (t k) := fun k ↦
    (hc0'.inter h1.isClosed_compl).inter ((isClosed_vdeep k).preimage hF)
  have hc0 : IsCompact (t 0) :=
    (isCompact_univ_pi fun _ : ι ↦ isCompact_vdeep (v := v) 0).of_isClosed_subset (hcl 0)
      fun c hc i _ ↦ hc.1.1 i
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun k c hc ↦ ⟨hc.1, vd_mono hc.2 (by omega)⟩)
    (fun k ↦ let ⟨c, a, b, d⟩ := H k; ⟨c, ⟨a, fun h ↦ let ⟨i, hi⟩ := d; hi (h i)⟩, b⟩) hc0 hcl
  rw [Set.mem_iInter] at hc
  have hz : c = 0 := h0 c (eq_zero_of_forall_vdeep fun k ↦ (hc k).2)
  exact (hc 0).1.2 fun i ↦ by rw [hz]; exact vdeep_null _

theorem exists_homog_proper {d : ℕ} (hd : 0 < d) (hF : Continuous F) (h0 : ∀ c, F c = 0 → c = 0)
    (hs : ∀ (t : Kv v) c, F (t • c) = t ^ d * F c) :
    ∃ k : ℕ, ∀ c, VDeep v 0 (F c) → ∀ i, VDeep v (-k) (c i) := by
  classical
  obtain ⟨k, hk⟩ := exists_homog_bound hF h0
  refine ⟨k, fun c hFc ↦ ?_⟩
  by_contra H
  have hex : ∃ j : ℕ, ∀ i, VDeep v (-(j : ℤ)) (c i) := exists_vdeep_all c
  have hj := Nat.find_spec hex
  have hjk : k < Nat.find hex := by
    by_contra h
    exact H fun i ↦ vd_mono (hj i) (by omega)
  have hval := valued_pw (v := v) (Nat.find hex)
  set s : Kv v := pw v (Nat.find hex)
  have hA : ∀ i, VDeep v 0 ((s • c) i) := fun i ↦ by
    simpa using (vdeep_mul_of_eq hval).2 (hj i)
  have hB : VDeep v k (F (s • c)) := by
    rw [hs]
    have : VDeep v ((Nat.find hex * d : ℕ) : ℤ) (s ^ d) := by
      rw [show s ^ d = pw v (Nat.find hex * d) from (pow_mul _ _ _).symm]
      exact vdeep_self (valued_pw _)
    exact vd_mul0' (vd_mono this (Int.ofNat_le.2 (hjk.le.trans
      (Nat.le_mul_of_pos_right _ hd)))) hFc
  refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) fun i ↦ ?_
  have := hk _ hA hB i
  change VDeep v 1 (s * c i) at this
  rw [show (1 : ℤ) = Nat.find hex + (1 - Nat.find hex) by ring, vdeep_mul_of_eq hval] at this
  exact vd_mono this (by omega)

end Homog

/-! ## The division algebra at `v` -/

variable {Δ : Type} [DivisionRing Δ] [Algebra (Kv v) Δ] [Algebra.IsCentral (Kv v) Δ]
  [FiniteDimensional (Kv v) Δ] {r : ℕ} (e : Z.Dv v ≃ₐ[Kv v] Matrix (Fin r) (Fin r) Δ)
  (o : Fin r)

theorem intg_iff' {x : Kv v} : Intg x ↔ VDeep v 0 x := by
  have := finite_res v
  rw [← mem_Zv, Intg]
  exact (v.mem_adicCompletionIntegers_iff_valuation_le_one x).symm

/-- The valuation on `Δ`. -/
def dvOf : DV v Δ where
  ν := nrdD e o
  d := TauCeti.Algebra.deg (Kv v) Δ
  d_pos := TauCeti.Algebra.deg_pos _ _
  scal t := by
    have := finite_res v
    obtain ⟨M, _, _, f, -, _, hM, -⟩ := exists_maxSub (F := Kv v) (0 : Δ)
    rw [← f.commutes, isNrd_nrdD e o M f hM, Algebra.norm_algebraMap, hM]
  add a b n ha hb := by
    have := finite_res v
    have hν := isNrd_nrdD e o
    have key : ∀ a b : Δ, Valued.v (nrdD e o b) ≤ Valued.v (nrdD e o a) →
        Valued.v (nrdD e o (a + b)) ≤ Valued.v (nrdD e o a) := fun a b h ↦ by
      rcases eq_or_ne a 0 with rfl | ha0
      · rwa [zero_add]
      have hn : nrdD e o a ≠ 0 := ((Ne.isUnit ha0).map _).ne_zero
      have hi : nrdD e o a⁻¹ = (nrdD e o a)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ ha0, map_one])
      have h1 : VDeep v 0 (nrdD e o (a⁻¹ * b)) := by
        rw [map_mul, hi, ← div_eq_inv_mul]; exact vdeep_div hn h
      have h2 := vdeep_zero_iff.1 (intg_iff'.1 (hν.intg_one_add (intg_iff'.2 h1)))
      rw [show a + b = a * (1 + a⁻¹ * b) by rw [mul_add, mul_one, mul_inv_cancel_left₀ ha0],
        map_mul, map_mul]
      exact mul_le_of_le_one_right' h2
    rcases le_total (Valued.v (nrdD e o b)) (Valued.v (nrdD e o a)) with h | h
    · exact (key a b h).trans ha
    · rw [add_comm]; exact (key b a h).trans hb

/-- The matrix unit `(i, j)` inside `D_v`. -/
def emb (i j : Fin r) : Δ →ₗ[Kv v] Z.Dv v :=
  e.symm.toLinearMap ∘ₗ Matrix.singleLinearMap (Kv v) i j

/-- The entry `(i, j)`. -/
def ent (i j : Fin r) : Z.Dv v →ₗ[Kv v] Δ :=
  Matrix.entryLinearMap (Kv v) Δ i j ∘ₗ e.toLinearMap

theorem emb_apply (i j : Fin r) (a : Δ) : emb e i j a = e.symm (Matrix.single i j a) := rfl

theorem ent_apply (i j : Fin r) (x : Z.Dv v) : ent e i j x = e x i j := rfl

theorem ent_emb (a : Δ) : ent e o o (emb e o o a) = a := by
  rw [ent_apply, emb_apply, AlgEquiv.apply_symm_apply, Matrix.single_apply_same]

theorem dgm_eq (a : Δ) : e.symm (dgm o a) = emb e o o a + e.symm (dgm o 0) := by
  have := dgm_line (F := Kv v) o 1 a 0
  rw [one_smul, add_zero, one_smul] at this
  rw [this, map_add]; rfl

/-- The valuation ring of `Δ` is bounded. -/
theorem exists_dp_emb : ∃ k : ℕ, ∀ a, a ∈ (dvOf e o).R → Dp v (-k) (emb e o o a) := by
  let b := finBasis (Kv v) Δ
  let L : (Fin (finrank (Kv v) Δ) → Kv v) →ₗ[Kv v] (Ix Z → Kv v) :=
    (co (Kv v)).toLinearMap ∘ₗ emb e o o ∘ₗ b.equivFun.symm.toLinearMap
  let F : (Fin (finrank (Kv v) Δ) → Kv v) → Kv v := fun c ↦
    nrdC Z v (L c + co (Kv v) (e.symm (dgm o 0)))
  have hFe : ∀ c, F c = (dvOf e o).ν (b.equivFun.symm c) := fun c ↦ by
    change _ = nrdB (e.symm (dgm o _))
    rw [dgm_eq, nrdB_apply, map_add]; rfl
  have hL : Continuous L := by
    refine continuous_pi fun i ↦ ?_
    have : (fun c ↦ L c i) = fun c ↦ ∑ j, c j * L (Pi.single j 1) i := funext fun c ↦ by
      conv_lhs => rw [pi_eq_sum_univ' c]
      simp [map_sum, Finset.sum_apply]
    rw [this]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const
  obtain ⟨k, hk⟩ := exists_homog_proper (F := F) (dvOf e o).d_pos
    (continuous_nrdC.comp (hL.add continuous_const))
    (fun c hc ↦ by
      rw [hFe] at hc
      by_contra h
      exact (dvOf e o).ν_ne (fun h' ↦ h (b.equivFun.symm.map_eq_zero_iff.1 h')) hc)
    (fun t c ↦ by rw [hFe, hFe, map_smul, DV.ν_smul])
  obtain ⟨l, hl⟩ := exists_dp_all fun j ↦ emb e o o (b j)
  refine ⟨k + l, fun a ha ↦ ?_⟩
  have := hk (b.equivFun a) (by rw [hFe, LinearEquiv.symm_apply_apply]; exact ha)
  rw [← b.sum_repr a, map_sum]
  refine dp_sum _ fun j _ ↦ ?_
  rw [map_smul]
  exact (Dp.smul (this j) (hl j)).mono (by push_cast; omega)

/-- Bounded elements of `Δ` have bounded valuation. -/
theorem exists_dv_ent (i j : Fin r) : ∃ k : ℕ, ∀ x, Dp v 0 x → (dvOf e o).Dp' (-k) (ent e i j x) := by
  obtain ⟨k, hk⟩ := exists_vdeep_all fun l ↦ (dvOf e o).ν (ent e i j (Z.loc v (ob Z l)))
  set m := ordN v (cond Z)
  refine ⟨(m * (dvOf e o).d) + k, fun x hx ↦ ?_⟩
  rw [← sum_co' x, map_sum]
  refine (dvOf e o).sum' _ fun l _ ↦ ?_
  rw [map_smul, ← (dvOf e o).smul_pw m, ← mul_smul]
  have h1 : VDeep v 0 (pw v m * co (Kv v) x l) := by
    have := (vdeep_mul_of_eq (valued_pw m)).2 (hx.cd l)
    rwa [show (m : ℤ) + (0 - (ordN v (cond Z) : ℤ)) = 0 by simp [m]] at this
  exact (dvOf e o).mono' ((dvOf e o).smul' h1 (hk l)) (by push_cast; omega)

/-- The column `o` of `e x`. -/
def colOf (x : Z.Dv v) : Fin r → Δ := fun i ↦ e x i o

theorem colOf_mul (x y : Z.Dv v) : colOf e o (x * y) = e x *ᵥ colOf e o y := by
  unfold colOf; rw [map_mul]; rfl

/-- The lattice generated by the columns of `O_v`. -/
def latO : AddSubgroup (Fin r → Δ) := (dvOf e o).gen (colOf e o '' {x | Dp v 0 x})

theorem colOf_mem {x : Z.Dv v} (hx : Dp v 0 x) : colOf e o x ∈ latO e o :=
  (dvOf e o).mem_gen ⟨x, hx, rfl⟩

theorem lat_latO : (dvOf e o).Lat (latO e o) where
  rs_mem w hw c hc := (dvOf e o).rs_mem_gen hw hc
  full i := by
    obtain ⟨m, hm⟩ := exists_pw_smul (emb e i o 1)
    refine ⟨algebraMap (Kv v) Δ (pw v m), (_root_.map_ne_zero _).2 (pw_ne m), ?_⟩
    convert colOf_mem e o hm
    ext l
    unfold colOf; rw [emb_apply, ← map_smul, AlgEquiv.apply_symm_apply, Matrix.smul_apply,
      Matrix.single_apply, Pi.single_apply]
    by_cases h : l = i
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [h, Ne.symm h]
  bdd := by
    choose K hK using fun i ↦ exists_dv_ent e o i o
    refine ⟨Finset.univ.sup K, fun w hw ↦ (dvOf e o).vb_gen ?_ hw⟩
    rintro _ ⟨x, hx, rfl⟩ i
    have : K i ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ _)
    exact (dvOf e o).mono' (hK i x hx) (by omega)

/-- The stabilizer of `latO`. -/
def stabO : Subring (Z.Dv v) where
  carrier := {x | ∀ w ∈ latO e o, e x *ᵥ w ∈ latO e o}
  mul_mem' ha hb w hw := by rw [map_mul, ← mulVec_mulVec]; exact ha _ (hb w hw)
  one_mem' w hw := by rwa [map_one, one_mulVec]
  add_mem' ha hb w hw := by rw [map_add, add_mulVec]; exact add_mem (ha w hw) (hb w hw)
  zero_mem' w _ := by rw [map_zero, zero_mulVec]; exact zero_mem _
  neg_mem' ha w hw := by rw [map_neg, neg_mulVec]; exact neg_mem (ha w hw)

theorem mem_stabO {x : Z.Dv v} (hx : Dp v 0 x) : x ∈ stabO e o := fun w hw ↦
  (dvOf e o).gen_mulVec (lat_latO e o).rs_mem (by
    rintro _ ⟨y, hy, rfl⟩
    rw [← colOf_mul]; exact colOf_mem e o (hx.mul' hy)) hw

/-- Matrices with integral entries are bounded. -/
theorem exists_dp_of_entries : ∃ k : ℕ, ∀ A : Matrix (Fin r) (Fin r) Δ,
    (∀ i j, (dvOf e o).Dp' 0 (A i j)) → Dp v (-k) (e.symm A) := by
  obtain ⟨k, hk⟩ := exists_dp_emb e o
  choose l hl using fun p : Fin r × Fin r ↦
    exists_dp_linear' (emb e p.1 p.2 ∘ₗ ent e o o)
  refine ⟨k + Finset.univ.sup l, fun A hA ↦ ?_⟩
  rw [matrix_eq_sum_single A, map_sum]
  refine dp_sum _ fun i _ ↦ ?_
  rw [map_sum]
  refine dp_sum _ fun j _ ↦ ?_
  have h1 := hl (i, j) _ _ (hk _ (hA i j))
  rw [LinearMap.comp_apply, ent_emb] at h1
  have : l (i, j) ≤ Finset.univ.sup l := Finset.le_sup (Finset.mem_univ _)
  exact h1.mono (by push_cast; omega)

/-- Conjugation `g⁻¹ x g`. -/
def cjl {A : Type} [Monoid A] (g : Aˣ) (x : A) : A := ((g⁻¹ : Aˣ) : A) * x * (g : A)

theorem cjl_cjl {A : Type} [Monoid A] (g h : Aˣ) (x : A) : cjl h (cjl g x) = cjl (g * h) x := by
  simp only [cjl, _root_.mul_inv_rev, Units.val_mul, mul_assoc]

theorem cjl_glE (g : GL (Fin r) Δ) (x : Z.Dv v) : e (cjl ((glE e).symm g) x) = cjl g (e x) := by
  rw [cjl, cjl, map_mul, map_mul]
  congr 2
  · exact e.apply_symm_apply _
  · exact e.apply_symm_apply _

theorem map_aevalZ {A B F : Type} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (x : A) (p : ℤ[X]) : f (aeval x p) = aeval (f x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, map_mul, map_pow]
    congr 1
    simp [eq_intCast]

include e o in
/-- Locally, every integral element is conjugate into the order. -/
theorem exists_loc_conj_of {x : Z.Dv v} {p : ℤ[X]} (hp : p.Monic) (hx : aeval x p = 0) :
    ∃ g : (Z.Dv v)ˣ, Dp v 0 (cjl g x) := by
  obtain ⟨g0, hg0⟩ := (lat_latO e o).exists_basis _
  obtain ⟨g1, hg1⟩ := (dvOf e o).exists_conj (U := e x) hp
    (by rw [← map_aevalZ e, hx, map_zero])
  obtain ⟨k, hk⟩ := exists_dp_of_entries e o
  let u0 := (glE e).symm g0
  let u1 := (glE e).symm g1
  obtain ⟨l, hl⟩ := exists_dp_linear' (LinearMap.mulLeftRight (Kv v)
    ((u0 : Z.Dv v), ((u0⁻¹ : (Z.Dv v)ˣ) : Z.Dv v)))
  have hmem : ∀ z : Z.Dv v, z ∈ stabO e o ↔ ∀ i j, (dvOf e o).Dp' 0 (e (cjl u0 z) i j) :=
    fun z ↦ by rw [cjl_glE]; exact (dvOf e o).stab_iff hg0 _
  refine ⟨u1 * u0⁻¹, dp_of_overorder (stabO e o) (k + l) (fun _ ↦ mem_stabO e o)
    (fun z hz ↦ ?_) ((hmem _).2 ?_)⟩
  · have := hl _ _ (hk _ ((hmem z).1 hz))
    rw [AlgEquiv.symm_apply_apply, LinearMap.mulLeftRight_apply] at this
    simp only [cjl, ← mul_assoc, Units.mul_inv, one_mul] at this
    rw [Units.mul_inv_cancel_right] at this
    exact this.mono (by push_cast; omega)
  · rw [cjl_cjl, inv_mul_cancel_right, cjl_glE]; exact hg1

theorem exists_loc_conj {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ g : (Z.Dv v)ˣ, Dp v 0 (cjl g (Z.loc v x)) := by
  obtain ⟨r, _, Δ, _, _, _, _, ⟨e⟩⟩ := exists_wedderburn (Z := Z) v
  obtain ⟨p, hp, hpx⟩ := hx
  refine exists_loc_conj_of e 0 hp ?_
  have : aeval x p = 0 := hpx
  rw [← map_aevalZ (Z.loc v), this, map_zero]

/-- Every global element close enough to a suitable local element conjugates `x` into the
local order. -/
theorem exists_near_conj {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ (g : Z.Dv v) (n : ℕ), ∀ y : Z.D, Dp v n (g - Z.loc v y) →
      y ≠ 0 ∧ At v (y⁻¹ * x * y) := by
  obtain ⟨u, hdp⟩ := exists_loc_conj (v := v) hx
  unfold cjl at hdp
  set g : Z.Dv v := (u : Z.Dv v)
  set h : Z.Dv v := ((u⁻¹ : (Z.Dv v)ˣ) : Z.Dv v)
  have hgh : g * h = 1 := u.mul_inv
  have hhg : h * g = 1 := u.inv_mul
  obtain ⟨l, hl⟩ := exists_dp h
  refine ⟨g, 1 + l, fun y hy ↦ ?_⟩
  have hw1 : Dp v 1 (h * Z.loc v y - 1) := by
    have := (hl.mul hy).neg
    rw [← mul_neg, neg_sub, mul_sub, hhg] at this
    exact this.mono (by push_cast; omega)
  have hw0 : Dp v 0 (h * Z.loc v y) := by
    simpa using (hw1.mono (by omega)).add (dp_one (Z := Z) (v := v))
  have hy0 : y ≠ 0 := fun h0 ↦ not_dp_one (Z := Z) (v := v) (by
    rw [h0, map_zero, mul_zero, zero_sub] at hw1; simpa using hw1.neg)
  set w := h * Z.loc v y with hw
  set w' := Z.loc v y⁻¹ * g with hw'
  have e2 : w * w' = 1 := by
    rw [hw, hw', mul_assoc, ← mul_assoc (Z.loc v y), ← map_mul, mul_inv_cancel₀ hy0, map_one,
      one_mul, hhg]
  have e2' : w' * w = 1 := by
    rw [hw, hw', mul_assoc, ← mul_assoc g, hgh, one_mul, ← map_mul, inv_mul_cancel₀ hy0, map_one]
  have e5 : x * y = y * (y⁻¹ * x * y) := by simp [mul_assoc, hy0]
  have e4 : (h * Z.loc v x * g) * w = w * Z.loc v (y⁻¹ * x * y) := by
    have e6 : Z.loc v y * Z.loc v (y⁻¹ * x * y) = Z.loc v x * Z.loc v y := by
      rw [← map_mul, ← e5, map_mul]
    rw [hw, mul_assoc h (Z.loc v y), e6, mul_assoc (h * Z.loc v x), ← mul_assoc g, hgh, one_mul,
      mul_assoc]
  have e3 : Z.loc v (y⁻¹ * x * y) = w' * (h * Z.loc v x * g) * w := by
    rw [mul_assoc w', e4, ← mul_assoc, e2', one_mul]
  refine ⟨hy0, ?_⟩
  rw [At, e3]
  exact ((dp_inv_of_near hw1 e2).mul' hdp).mul' hw0

/-- Some global conjugate of an integral element is integral at every place of `V`. -/
theorem exists_base (V : Finset Place) {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ g : Z.Dˣ, ∀ v ∈ V, At v (((g⁻¹ : Z.Dˣ) : Z.D) * x * (g : Z.D)) := by
  choose g n hn using fun v : Place ↦ exists_near_conj (v := v) hx
  obtain ⟨y, hy⟩ := exists_approx_k V g (V.sup n)
  have hy' : ∀ v ∈ V, y ≠ 0 ∧ At v (y⁻¹ * x * y) := fun v hv ↦
    hn v y ((hy v hv).mono (Int.ofNat_le.2 (Finset.le_sup hv)))
  by_cases h0 : y = 0
  · exact ⟨1, fun v hv ↦ absurd h0 (hy' v hv).1⟩
  · exact ⟨Units.mk0 y h0, fun v hv ↦ by simpa using (hy' v hv).2⟩

end

end KernelCore.OR
end
