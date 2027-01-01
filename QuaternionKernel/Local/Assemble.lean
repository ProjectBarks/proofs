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

public import QuaternionKernel.Local.Roots
public import QuaternionKernel.Local.Structure
public import QuaternionKernel.Local.Global
public import QuaternionKernel.Iface.Local

/-!
# The local structure theory

Assembly of `QuaternionKernel.SqCriteria` and of `QuaternionKernel.SplitLoc Z v` for every odd split place `v`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace QuaternionKernel.Local

open NumberField

section Sq

variable {k : Type} [Field k] [NumberField k] {v : Place k}

theorem locSq_iff {x : k} : LocSq v x ↔ ∃ z : Kv v, z ^ 2 = emb v x :=
  isSquare_iff_exists_sqrt _

theorem unitSq_iff' (hv : OddRes v) (x : k) :
    QuaternionKernel.UnitSq v x ↔ v.valuation k x = 1 ∧ LocSq v x := by
  rw [locSq_iff, ← val_emb]; exact unitSq_iff v hv x

theorem sqAt_iff (hv : OddRes v) (x : k) : SqAt v x ↔ x ≠ 0 ∧ LocSq v x := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨hu, z, hz⟩ := (unitSq_iff v hv _).1 h
    have hc' : emb v c ≠ 0 := (_root_.map_ne_zero _).2 hc
    refine ⟨fun e => ne_zero_of_unit hu (by simp [e]), locSq_iff.2 ⟨z / emb v c, ?_⟩⟩
    rw [div_pow, hz, map_mul, map_mul]; field_simp
  · rintro ⟨hx, h⟩
    obtain ⟨z, hz⟩ := locSq_iff.1 h
    have hz0 : z ≠ 0 := fun e => (_root_.map_ne_zero (emb v)).2 hx (by rw [← hz, e]; simp)
    obtain ⟨u, hu⟩ := v.valuation_exists_uniformizer k
    have hu0 : u ≠ 0 := fun e => by rw [e, map_zero] at hu; exact WithZero.exp_ne_zero hu.symm
    have ou : ord (emb v u) = 1 := by rw [ord, vl_adic, val_emb, hu]; simp
    refine ⟨u ^ (-ord z), zpow_ne_zero _ hu0, (unitSq_iff v hv _).2 ⟨?_, z * emb v (u ^ (-ord z)), ?_⟩⟩
    · have hc : emb v (u ^ (-ord z)) ≠ 0 := (_root_.map_ne_zero _).2 (zpow_ne_zero _ hu0)
      refine vl_eq_one_iff.2 ⟨(_root_.map_ne_zero _).2 (mul_ne_zero hx
        (mul_ne_zero (zpow_ne_zero _ hu0) (zpow_ne_zero _ hu0))), ?_⟩
      rw [map_mul, map_mul, ← hz, ord_mul (pow_ne_zero _ hz0) (mul_ne_zero hc hc),
        ord_mul hc hc, ord_pow, map_zpow₀, ord_zpow, ou]
      push_cast; ring
    · rw [mul_pow, hz, map_mul, map_mul, sq (emb v _)]

variable (k) in
/-- The criteria for squares in completions. -/
theorem sqCriteria : SqCriteria k where
  unitSq _ hv := unitSq_iff' hv
  sqAt _ hv := sqAt_iff hv
  hensel v _ hd := locSq_iff.trans (exists_sqrt_emb_iff v hd)
  four_mul v _ _ hy h := locSq_iff.2 (exists_sqrt_of_mem_four_mul v hy h)
  depth v _ hd := (exists_depth_sqrt_iff v hd).imp fun _ h d' hd' =>
    locSq_iff.trans ((h d' hd').trans locSq_iff.symm)

theorem q_eq_resCard : q (Kv v) = resCard v := q_adic v

theorem rc_eq_resChar : rc (Kv v) = resChar v := by
  have : CharP (Res (Kv v)) (rc (Kv v)) := ringChar.charP _
  obtain ⟨n, hn, h⟩ := FiniteField.card (Res (Kv v)) (rc (Kv v))
  rw [resChar, ← q_eq_resCard, ← card_res, h, hn.pow_minFac n.ne_zero]

end Sq

section Mat

variable {k : Type} [Field k] [NumberField k] {v : Place k}

theorem slCong_iff {m : ℕ} {g : SL2v v} : g ∈ cong (Kv v) m ↔ SLCong m g := Iff.rfl

theorem isDiag_dg (u : (Kv v)ˣ) : IsDiagSL (dg u) u := ⟨rfl, dg_11 u, rfl, rfl⟩

theorem eq_dg_of_isDiag {d : SL2v v} {w : Kv v} (h : IsDiagSL d w) :
    ∃ u : (Kv v)ˣ, (u : Kv v) = w ∧ d = dg u := by
  obtain ⟨h0, h3, h1, h2⟩ := h
  have hw : w ≠ 0 := by
    rintro rfl
    have := det_eq d
    change ent d 0 0 * ent d 1 1 - ent d 0 1 * ent d 1 0 = 1 at this
    rw [h0, h1] at this; simp at this
  exact ⟨Units.mk0 w hw, rfl, ext2 h0 h1 h2 (h3.trans (dg_11 (Units.mk0 w hw)).symm)⟩

theorem slShallow_iff {g : SL2v v} : SLShallow g ↔ Shal g := by
  constructor
  · rintro ⟨c, d, w, hc, hd, hdiag, h, rfl⟩
    obtain ⟨u, rfl, rfl⟩ := eq_dg_of_isDiag hdiag
    exact ⟨c, hc, u, unit_of_dg_mem_K hd, h, rfl⟩
  · rintro ⟨c, hc, u, hu, h, rfl⟩
    exact ⟨c, dg u, u, hc, dg_mem_K hu, isDiag_dg u, h, rfl⟩

end Mat

variable {Z : Setup} {v : Place Z.k}

theorem trc_model (M : MatModel Z v) (g : Z.Gv v) : trc (M.e g) = g.tr := by
  rw [SL1.tr, ← M.trace, Matrix.trace_fin_two, ← M.e_eq]; rfl

theorem gamma_mem_K (hO : OrderApi Z) (M : MatModel Z v) (hS : v ∉ Z.S) (g : Z.Gamma) :
    M.e (Z.toLoc v g) ∈ K (Kv v) := by
  refine mem_K.2 fun i j => ?_
  have h := (M.mem _).1 ((hO.inOS_iff _ _).1 g.2.1 v hS) i j
  exact (congrFun (congrFun (M.e_eq (Z.toLoc v g)) i) j).symm ▸ h

theorem shallow_iff (hO : OrderApi Z) (M : MatModel Z v) (hS : v ∉ Z.S) (hv : OddRes v)
    (g : Z.Gamma) : SLShallow (M.e (Z.toLoc v g)) ↔ Shallow v g := by
  rw [slShallow_iff]
  refine shal_iff_unitSq v hv (gamma_mem_K hO M hS g) ?_
  rw [trc_model]
  change 2 * emb v (g : Z.G).val.re = emb v (2 * (g : Z.G).val.re)
  rw [map_mul, map_ofNat]

/-- The splitting at an odd split place outside `S`. -/
def splitLoc (hO : OrderApi Z) (M : MatModel Z v) (hS : v ∉ Z.S) (hv : OddRes v) :
    SplitLoc Z v where
  e := M.e
  trace := trc_model M
  K := cong (Kv v)
  mem_K _ _ := slCong_iff
  mem_K_iff := M.mem_K
  ϖ := π (Kv v)
  ϖ_val := vl_π
  b := b
  b_diag := isDiag_dg πu
  exists_diag w hw := ⟨_, isDiag_dg (Units.mk0 w hw)⟩
  normal_le N _ := normal_eq_top_or N
  no_finiteIndex H _ := eq_top_of_finiteIndex H
  normalClosure_un := eq_top_of_normal_of_un _
    (Subgroup.subset_normalClosure ⟨1, transvection_eq_un _ 1⟩)
  maximal := maximal_K
  K_anti _ _ h := cong_anti h
  K_conj _ _ hc _ hg := conj_mem_cong hc hg
  K_index m := q_eq_resCard (v := v) ▸ relIndex_cong_le m
  K_pow m n hm _ hg := ⟨n, rc_eq_resChar (v := v) ▸
    cong_anti (Nat.le_add_left n m) (pow_rc_pow_mem_cong hm hg n)⟩
  inter_le m n _ := (cong_le_J m n).trans inf_le_right
  inter_index m n hm := by
    have := relIndex_J_le (F := Kv v) hm n
    rwa [J, Subgroup.inf_relIndex_left, q_eq_resCard] at this
  shallow_iff := shallow_iff hO M hS hv
  sphere := sphere (Kv v)
  sphere_eq _ := rfl
  sphere_card l _ := ⟨finite_sphere l, q_eq_resCard (v := v) ▸ le_ncard_sphere l⟩
  sphere_fix _ _ hg _ hy := sphere_fix hg hy
  sphere_moves _ hl _ hg := sphere_moves hl (slShallow_iff.1 hg)
  roots _ hn := exists_root_uniform hn.ne'

/-- The local structure theory for one setup. -/
theorem localTheory_of (hO : OrderApi Z) : LocalTheory Z :=
  ⟨sqCriteria Z.k, fun v hS hr hv => ⟨splitLoc hO (hO.model v hr).some hS hv⟩⟩

end QuaternionKernel.Local

end
