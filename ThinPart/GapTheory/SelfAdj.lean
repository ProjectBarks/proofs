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

public import ThinPart.GapTheory.Transport

@[expose] public section

set_option linter.all false

/-!
# Cartan families from self-adjoint matrix Lie algebras

Let `L` be a Lie algebra of real matrices stable under transposition, with trivial center and
without nonzero ideals consisting of skew-symmetric matrices.  Then a basis `A` of the
symmetric part of `L` satisfies `lieSpan A = L` and `Generated3 A`, so it is a Cartan family
for every group that normalizes `L` and contains the exponentials of symmetric elements of `L`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Submodule Set
open NormedSpace (exp)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The Frobenius inner product -/

/-- The Frobenius inner product `tr (Xᵀ Y)`. -/
def mdot (X Y : Matrix n n ℝ) : ℝ := flat n X ⬝ᵥ flat n Y

theorem mdot_eq_trace (X Y : Matrix n n ℝ) : mdot X Y = (Xᵀ * Y).trace := by
  simp only [mdot, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; rfl

theorem mdot_comm (X Y : Matrix n n ℝ) : mdot X Y = mdot Y X := dotProduct_comm _ _

theorem mdot_add_left (X Y Z : Matrix n n ℝ) : mdot (X + Y) Z = mdot X Z + mdot Y Z :=
  add_dotProduct _ _ _
theorem mdot_sub_left (X Y Z : Matrix n n ℝ) : mdot (X - Y) Z = mdot X Z - mdot Y Z :=
  sub_dotProduct _ _ _
theorem mdot_smul_left (c : ℝ) (X Y : Matrix n n ℝ) : mdot (c • X) Y = c * mdot X Y :=
  smul_dotProduct c (flat n X) (flat n Y)
theorem mdot_zero_left (X : Matrix n n ℝ) : mdot 0 X = 0 := zero_dotProduct _
theorem mdot_add_right (X Y Z : Matrix n n ℝ) : mdot X (Y + Z) = mdot X Y + mdot X Z :=
  dotProduct_add _ _ _
theorem mdot_sub_right (X Y Z : Matrix n n ℝ) : mdot X (Y - Z) = mdot X Y - mdot X Z :=
  dotProduct_sub _ _ _
theorem mdot_smul_right (c : ℝ) (X Y : Matrix n n ℝ) : mdot X (c • Y) = c * mdot X Y :=
  dotProduct_smul c (flat n X) (flat n Y)
theorem mdot_zero_right (X : Matrix n n ℝ) : mdot X 0 = 0 := dotProduct_zero _

theorem eq_zero_of_mdot_self {X : Matrix n n ℝ} (h : mdot X X = 0) : X = 0 :=
  (flat n).map_eq_zero_iff.1 (dotProduct_self_eq_zero.1 h)

theorem mdot_transpose (X Y : Matrix n n ℝ) : mdot Xᵀ Yᵀ = mdot X Y := by
  rw [mdot_eq_trace, mdot_eq_trace, transpose_transpose, ← trace_transpose, transpose_mul,
    transpose_transpose, trace_mul_comm]

/-- `⟨[X, Y], Z⟩ = ⟨Y, [Xᵀ, Z]⟩`. -/
theorem mdot_brk_left (X Y Z : Matrix n n ℝ) : mdot (brk X Y) Z = mdot Y (brk Xᵀ Z) := by
  simp only [mdot_eq_trace, brk, transpose_sub, transpose_mul, sub_mul, mul_sub, trace_sub,
    mul_assoc]
  rw [← mul_assoc Yᵀ Z, trace_mul_comm (Yᵀ * Z)]

theorem brk_comm (X Y : Matrix n n ℝ) : brk X Y = -brk Y X := by rw [brk, brk, neg_sub]

theorem mdot_brk_right (X Y Z : Matrix n n ℝ) : mdot (brk X Y) Z = mdot X (brk Z Yᵀ) := by
  rw [brk_comm, brk_comm Z, ← neg_one_smul ℝ (brk Y X), ← neg_one_smul ℝ (brk Yᵀ Z),
    mdot_smul_left, mdot_smul_right, mdot_brk_left]

theorem transpose_brk (X Y : Matrix n n ℝ) : (brk X Y)ᵀ = brk Yᵀ Xᵀ := by
  simp [brk, transpose_mul]

theorem brk_jacobi (X Y Z : Matrix n n ℝ) :
    brk X (brk Y Z) = brk (brk X Y) Z + brk Y (brk X Z) := by
  simp only [brk]; noncomm_ring

theorem brk_add_left (X Y Z : Matrix n n ℝ) : brk (X + Y) Z = brk X Z + brk Y Z := by
  simp only [brk]; noncomm_ring
theorem brk_add_right (X Y Z : Matrix n n ℝ) : brk X (Y + Z) = brk X Y + brk X Z := by
  simp only [brk]; noncomm_ring
theorem brk_sub_left (X Y Z : Matrix n n ℝ) : brk (X - Y) Z = brk X Z - brk Y Z := by
  simp only [brk]; noncomm_ring
theorem brk_sub_right (X Y Z : Matrix n n ℝ) : brk X (Y - Z) = brk X Y - brk X Z := by
  simp only [brk]; noncomm_ring
theorem brk_smul_left (c : ℝ) (X Y : Matrix n n ℝ) : brk (c • X) Y = c • brk X Y := by
  simp [brk, smul_sub]
theorem brk_smul_right (c : ℝ) (X Y : Matrix n n ℝ) : brk X (c • Y) = c • brk X Y := by
  simp [brk, smul_sub]
theorem brk_zero_left (X : Matrix n n ℝ) : brk 0 X = 0 := by simp [brk]
theorem brk_zero_right (X : Matrix n n ℝ) : brk X 0 = 0 := by simp [brk]
theorem brk_neg_left (X Y : Matrix n n ℝ) : brk (-X) Y = -brk X Y := by
  simp only [brk]; noncomm_ring
theorem brk_neg_right (X Y : Matrix n n ℝ) : brk X (-Y) = -brk X Y := by
  simp only [brk]; noncomm_ring

/-- The bracket as a bilinear map. -/
def brkL : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  LinearMap.mk₂ ℝ brk brk_add_left brk_smul_left brk_add_right brk_smul_right

/-- The span of brackets. -/
def bspan (U V : Submodule ℝ (Matrix n n ℝ)) : Submodule ℝ (Matrix n n ℝ) := map₂ brkL U V

theorem brk_mem_bspan {U V : Submodule ℝ (Matrix n n ℝ)} {X Y : Matrix n n ℝ} (hX : X ∈ U)
    (hY : Y ∈ V) : brk X Y ∈ bspan U V := apply_mem_map₂ brkL hX hY

theorem bspan_le {U V W : Submodule ℝ (Matrix n n ℝ)}
    (h : ∀ X ∈ U, ∀ Y ∈ V, brk X Y ∈ W) : bspan U V ≤ W := map₂_le.2 h

theorem bspan_comm (U V : Submodule ℝ (Matrix n n ℝ)) : bspan U V = bspan V U := by
  have key : ∀ U V : Submodule ℝ (Matrix n n ℝ), bspan U V ≤ bspan V U := fun U V =>
    bspan_le fun X hX Y hY => by rw [brk_comm]; exact neg_mem (brk_mem_bspan hY hX)
  exact le_antisymm (key _ _) (key _ _)

/-! ### Orthogonal complements -/

/-- The orthogonal of `W` in all matrices. -/
def morth (W : Submodule ℝ (Matrix n n ℝ)) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | ∀ Y ∈ W, mdot X Y = 0}
  add_mem' ha hb Y hY := by rw [mdot_add_left, ha Y hY, hb Y hY, add_zero]
  zero_mem' Y _ := mdot_zero_left Y
  smul_mem' c X h Y hY := by rw [mdot_smul_left, h Y hY, mul_zero]

theorem mem_morth {W : Submodule ℝ (Matrix n n ℝ)} {X : Matrix n n ℝ} :
    X ∈ morth W ↔ ∀ Y ∈ W, mdot X Y = 0 := Iff.rfl

theorem eq_zero_of_mem_morth {W : Submodule ℝ (Matrix n n ℝ)} {X : Matrix n n ℝ} (h : X ∈ W)
    (h' : X ∈ morth W) : X = 0 := eq_zero_of_mdot_self (h' X h)

theorem morth_bspan {U V : Submodule ℝ (Matrix n n ℝ)} {Z : Matrix n n ℝ}
    (h : ∀ X ∈ U, ∀ Y ∈ V, mdot Z (brk X Y) = 0) : Z ∈ morth (bspan U V) := by
  let K : Submodule ℝ (Matrix n n ℝ) := morth (ℝ ∙ Z)
  have : bspan U V ≤ K := bspan_le fun X hX Y hY W hW => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hW
    rw [mdot_smul_right, mdot_comm, h X hX Y hY, mul_zero]
  intro W hW
  rw [mdot_comm]; exact this hW Z (mem_span_singleton_self Z)

theorem exists_sub_mem_morth (W : Submodule ℝ (Matrix n n ℝ)) (X : Matrix n n ℝ) :
    ∃ Y ∈ W, X - Y ∈ morth W := by
  set e := frame (flatSub W)
  have he := frame_indep (flatSub W)
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (det_pairM_self_ne_zero he).isUnit) fun i => flat n X ⬝ᵥ e i
  have hp : (∑ l, x l • e l) ∈ flatSub W :=
    sum_mem fun l _ => smul_mem _ _ (span_frame (flatSub W) ▸ subset_span ⟨l, rfl⟩)
  obtain ⟨Y, hY, hYe⟩ := hp
  refine ⟨Y, hY, fun Z hZ => ?_⟩
  have hZ' : flat n Z ∈ span ℝ (range e) := by
    rw [span_frame]; exact flat_mem_flatSub.2 hZ
  change (flat n X - flat n Y) ⬝ᵥ flat n Z = 0
  rw [show flat n Y = _ from hYe]
  generalize flat n Z = z at hZ'
  induction hZ' using span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    rw [sub_dotProduct, ← pairM_mulVec, hx, sub_self]
  | zero => simp
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]

theorem sup_inf_morth {U W : Submodule ℝ (Matrix n n ℝ)} (h : W ≤ U) :
    W ⊔ (U ⊓ morth W) = U := by
  refine le_antisymm (sup_le h inf_le_left) fun X hX => ?_
  obtain ⟨Y, hY, hXY⟩ := exists_sub_mem_morth W X
  exact mem_sup.2 ⟨Y, hY, X - Y, ⟨sub_mem hX (h hY), hXY⟩, add_sub_cancel _ _⟩

theorem le_of_inf_morth {U W : Submodule ℝ (Matrix n n ℝ)} (h : W ≤ U)
    (h0 : ∀ X ∈ U, X ∈ morth W → X = 0) : U ≤ W := by
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := exists_sub_mem_morth W X
  rwa [sub_eq_zero.1 (h0 _ (sub_mem hX (h hY)) hXY)]

/-! ### Symmetric and skew parts -/

/-- Matrices with `Xᵀ = c • X`. -/
def trEig (c : ℝ) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | Xᵀ = c • X}
  add_mem' {a b} ha hb := by
    change (a + b)ᵀ = c • (a + b); rw [transpose_add, ha, hb, smul_add]
  zero_mem' := by simp
  smul_mem' d X h := by
    change (d • X)ᵀ = c • d • X; rw [transpose_smul, h, smul_comm]

/-- The symmetric part. -/
def symP (L : Submodule ℝ (Matrix n n ℝ)) : Submodule ℝ (Matrix n n ℝ) := L ⊓ trEig 1
/-- The skew-symmetric part. -/
def skewP (L : Submodule ℝ (Matrix n n ℝ)) : Submodule ℝ (Matrix n n ℝ) := L ⊓ trEig (-1)

theorem mem_symP {L : Submodule ℝ (Matrix n n ℝ)} {X : Matrix n n ℝ} :
    X ∈ symP L ↔ X ∈ L ∧ Xᵀ = X := by
  change X ∈ L ∧ Xᵀ = (1 : ℝ) • X ↔ _; rw [one_smul]

theorem mem_skewP {L : Submodule ℝ (Matrix n n ℝ)} {X : Matrix n n ℝ} :
    X ∈ skewP L ↔ X ∈ L ∧ Xᵀ = -X := by
  change X ∈ L ∧ Xᵀ = (-1 : ℝ) • X ↔ _; rw [neg_one_smul]

theorem decomp_sym_skew (X : Matrix n n ℝ) :
    (1 / 2 : ℝ) • (X + Xᵀ) + (1 / 2 : ℝ) • (X - Xᵀ) = X := by module

theorem mdot_sym_skew {X Y : Matrix n n ℝ} (hX : Xᵀ = X) (hY : Yᵀ = -Y) : mdot X Y = 0 := by
  have := mdot_transpose X Y
  rw [hX, hY, ← neg_one_smul ℝ Y, mdot_smul_right] at this
  linarith

/-- An ideal of `L`. -/
def IsIdeal (L I : Submodule ℝ (Matrix n n ℝ)) : Prop := I ≤ L ∧ ∀ X ∈ L, ∀ Y ∈ I, brk X Y ∈ I

/-- A centerless self-adjoint matrix Lie algebra without compact ideals. -/
structure SelfAdjLie (L : Submodule ℝ (Matrix n n ℝ)) : Prop where
  brk_mem : ∀ X ∈ L, ∀ Y ∈ L, brk X Y ∈ L
  tr_mem : ∀ X ∈ L, Xᵀ ∈ L
  center : ∀ X ∈ L, (∀ Y ∈ L, brk X Y = 0) → X = 0
  noCompact : ∀ I, IsIdeal L I → I ≤ skewP L → I = ⊥

namespace SelfAdjLie

variable {L : Submodule ℝ (Matrix n n ℝ)} (hL : SelfAdjLie L)
include hL

theorem sup_eq : symP L ⊔ skewP L = L := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun X hX => ?_
  refine mem_sup.2 ⟨_, mem_symP.2 ⟨smul_mem _ _ (add_mem hX (hL.tr_mem X hX)), ?_⟩, _,
    mem_skewP.2 ⟨smul_mem _ _ (sub_mem hX (hL.tr_mem X hX)), ?_⟩, decomp_sym_skew X⟩
  · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

theorem bspan_le_self {U V : Submodule ℝ (Matrix n n ℝ)} (hU : U ≤ L) (hV : V ≤ L) :
    bspan U V ≤ L := bspan_le fun X hX Y hY => hL.brk_mem X (hU hX) Y (hV hY)

theorem brk_eq_zero_of_morth {U V : Submodule ℝ (Matrix n n ℝ)} (hU : U ≤ L) (hV : V ≤ L)
    {Z : Matrix n n ℝ} (hZ : Z ∈ L) (h : Z ∈ morth (bspan U V))
    {Y : Matrix n n ℝ} (hY : Y ∈ V)
    (hU' : brk Z Yᵀ ∈ U) : brk Z Yᵀ = 0 := by
  refine eq_zero_of_mdot_self ?_
  rw [← mdot_brk_right, mdot_comm]; exact h _ (brk_mem_bspan hU' hY)

/-- `L` is perfect. -/
theorem perfect : L ≤ bspan L L := by
  refine le_of_inf_morth (hL.bspan_le_self le_rfl le_rfl) fun Z hZ h => hL.center Z hZ ?_
  intro Y hY
  have := hL.brk_eq_zero_of_morth le_rfl le_rfl hZ h (hL.tr_mem Y hY)
  rw [transpose_transpose] at this
  exact this (hL.brk_mem Z hZ Y hY)

theorem sym_sym {X Y : Matrix n n ℝ} (hX : X ∈ symP L) (hY : Y ∈ symP L) :
    brk X Y ∈ skewP L := by
  rw [mem_symP] at hX hY
  exact mem_skewP.2 ⟨hL.brk_mem _ hX.1 _ hY.1, by rw [transpose_brk, hX.2, hY.2, brk_comm]⟩

theorem skew_sym {X Y : Matrix n n ℝ} (hX : X ∈ skewP L) (hY : Y ∈ symP L) :
    brk X Y ∈ symP L := by
  rw [mem_skewP] at hX; rw [mem_symP] at hY
  exact mem_symP.2 ⟨hL.brk_mem _ hX.1 _ hY.1, by
    rw [transpose_brk, hX.2, hY.2, brk_neg_right, brk_comm, neg_neg]⟩

theorem skew_skew {X Y : Matrix n n ℝ} (hX : X ∈ skewP L) (hY : Y ∈ skewP L) :
    brk X Y ∈ skewP L := by
  rw [mem_skewP] at hX hY
  exact mem_skewP.2 ⟨hL.brk_mem _ hX.1 _ hY.1, by
    rw [transpose_brk, hX.2, hY.2, brk_neg_left, brk_neg_right, neg_neg, brk_comm]⟩

theorem sym_le : symP L ≤ bspan (skewP L) (symP L) := by
  set Q := bspan (skewP L) (symP L)
  have hQ : Q ≤ symP L := bspan_le fun X hX Y hY => hL.skew_sym hX hY
  have hmix : ∀ X ∈ symP L, ∀ Y ∈ skewP L, brk X Y ∈ Q := fun X hX Y hY => by
    rw [brk_comm]; exact neg_mem (brk_mem_bspan hY hX)
  have hall : bspan L L ≤ Q ⊔ skewP L := by
    conv_lhs => rw [← hL.sup_eq]
    simp only [bspan, map₂_sup_left, map₂_sup_right]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact le_sup_of_le_right (bspan_le fun X hX Y hY => hL.sym_sym hX hY)
    · exact le_sup_left
    · exact le_sup_of_le_left (bspan_le hmix)
    · exact le_sup_of_le_right (bspan_le fun X hX Y hY => hL.skew_skew hX hY)
  intro X hX
  obtain ⟨hXL, hXs⟩ := mem_symP.1 hX
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := mem_sup.1 (hall (hL.perfect hXL))
  have hZs := (mem_skewP.1 hZ).2
  have h0 : Z = 0 := by
    refine eq_zero_of_mdot_self ?_
    have := mdot_sym_skew hXs hZs
    rwa [mdot_add_left, mdot_sym_skew (mem_symP.1 (hQ hY)).2 hZs, zero_add] at this
  rwa [h0, add_zero]

/-- The brackets of symmetric elements. -/
def kk (L : Submodule ℝ (Matrix n n ℝ)) : Submodule ℝ (Matrix n n ℝ) := bspan (symP L) (symP L)

theorem kk_le : kk L ≤ skewP L := bspan_le fun X hX Y hY => hL.sym_sym hX hY

theorem brk_mem_kk {K X : Matrix n n ℝ} (hK : K ∈ skewP L) (hX : X ∈ kk L) :
    brk K X ∈ kk L := by
  have : kk L ≤ (kk L).comap (brkL K) := bspan_le fun Y hY Z hZ => by
    change brk K (brk Y Z) ∈ kk L
    rw [brk_jacobi]
    exact add_mem (brk_mem_bspan (hL.skew_sym hK hY) hZ) (brk_mem_bspan hY (hL.skew_sym hK hZ))
  exact this hX

theorem skew_le : skewP L ≤ kk L := by
  set Zs := skewP L ⊓ morth (kk L)
  have hcen : ∀ Z ∈ Zs, ∀ Y ∈ symP L, brk Z Y = 0 := fun Z hZ Y hY => by
    have hYL := (mem_symP.1 hY).1
    have := hL.brk_eq_zero_of_morth (U := symP L) (V := symP L) inf_le_left inf_le_left
      hZ.1.1 hZ.2 hY
    rw [(mem_symP.1 hY).2] at this
    exact this (hL.skew_sym hZ.1 hY)
  have hid : IsIdeal L Zs := by
    refine ⟨inf_le_left.trans inf_le_left, fun X hX Z hZ => ?_⟩
    rw [← hL.sup_eq] at hX
    obtain ⟨P, hP, K, hK, rfl⟩ := mem_sup.1 hX
    rw [brk_add_left, brk_comm P, hcen Z hZ P hP, neg_zero, zero_add]
    refine ⟨hL.skew_skew hK hZ.1, fun W hW => ?_⟩
    rw [mdot_brk_left, (mem_skewP.1 hK).2, brk_neg_left, ← neg_one_smul ℝ (brk K W),
      mdot_smul_right, hZ.2 _ (hL.brk_mem_kk hK hW), mul_zero]
  have := hL.noCompact Zs hid inf_le_left
  exact le_of_inf_morth hL.kk_le fun X hX h => (mem_bot ℝ).1 (this ▸ (⟨hX, h⟩ : X ∈ Zs))

/-! ### The family -/

end SelfAdjLie

/-- A basis of the symmetric part. -/
noncomputable def symBasis (L : Submodule ℝ (Matrix n n ℝ)) :
    Fin (Module.finrank ℝ (symP L)) → Matrix n n ℝ := fun i => Module.finBasis ℝ (symP L) i

theorem symBasis_mem (L : Submodule ℝ (Matrix n n ℝ)) (i) : symBasis L i ∈ symP L :=
  (Module.finBasis ℝ (symP L) i).2

theorem span_symBasis (L : Submodule ℝ (Matrix n n ℝ)) : span ℝ (range (symBasis L)) = symP L := by
  have := congrArg (Submodule.map (symP L).subtype) (Module.finBasis ℝ (symP L)).span_eq
  rw [Submodule.map_span, ← Set.range_comp, map_subtype_top] at this
  exact this

namespace SelfAdjLie

variable {L : Submodule ℝ (Matrix n n ℝ)} (hL : SelfAdjLie L)

theorem kk_le_brkSpan : kk L ≤ brkSpan (symBasis L) := bspan_le fun X hX Y hY => by
  rw [← span_symBasis] at hX hY; exact brk_mem_brkSpan hX hY

include hL

theorem lieSpan_eq : lieSpan (symBasis L) = L := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [span_symBasis]; exact inf_le_left
  · rw [brkSpan, span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hL.brk_mem _ (symBasis_mem L i).1 _ (symBasis_mem L j).1
  · conv_lhs => rw [← hL.sup_eq]
    exact sup_le_sup (span_symBasis L).ge (hL.skew_le.trans kk_le_brkSpan)

theorem gen3 : Generated3 (symBasis L) := by
  intro i
  have : bspan (skewP L) (symP L) ≤ brk3Span (symBasis L) := bspan_le fun X hX Y hY => by
    rw [← span_symBasis] at hY; exact brk_mem_brk3Span (kk_le_brkSpan (hL.skew_le hX)) hY
  exact this (hL.sym_le (symBasis_mem L i))

/-- The Cartan family of a group normalizing `L`. -/
noncomputable def fam {G : Type*} [Group G] (ρ : G →* Matrix n n ℝ)
    (hconj : ∀ g, ∀ X ∈ L, conjLin ρ g X ∈ L)
    (hex : ∀ X ∈ L, Xᵀ = X → ∃ g, ρ g = exp X) :
    CartanFam (Fin (Module.finrank ℝ (symP L))) ρ where
  A := symBasis L
  symm i := (mem_symP.1 (symBasis_mem L i)).2
  gen3 := hL.gen3
  ex i t := (hex _ (smul_mem L t (symBasis_mem L i).1)
    (by rw [transpose_smul, (mem_symP.1 (symBasis_mem L i)).2])).choose
  ex_spec i t := (hex _ (smul_mem L t (symBasis_mem L i).1)
    (by rw [transpose_smul, (mem_symP.1 (symBasis_mem L i)).2])).choose_spec
  conj g i := by rw [hL.lieSpan_eq]; exact hconj g _ (symBasis_mem L i).1

end SelfAdjLie

end GapTheory
