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

public import ThinPart.GapTheory.AdjDensity
public import ThinPart.GapTheory.ExpGen
public import ThinPart.OrbitGeom.BlockGeom

@[expose] public section

set_option linter.all false

/-!
# The envelope bridge for `wordRep` on the adjoint group

Envelopes are taken in a fixed real representation `wordR` of the adjoint group, the `q`-th
tensor power of the sum of the trivial representation, the adjoint representation and its dual.
Fullness of an envelope there implies fullness of the envelope in `wordRep` over `k`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset Submodule MeasureTheory ThinPart Shared
open scoped TensorProduct

/-! ### Forms on matrices -/

section Forms

variable {m κ : Type*} [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ]

/-- The complex-valued form on real matrices with coefficients `C`. -/
def cform (C : Matrix m m ℂ) : Matrix m m ℝ →ₗ[ℝ] ℂ where
  toFun X := ∑ i, ∑ j, C i j * X i j
  map_add' X Y := by simp [mul_add, sum_add_distrib]
  map_smul' r X := by simp [mul_sum, mul_left_comm]

theorem cform_apply (C : Matrix m m ℂ) (X : Matrix m m ℝ) :
    cform C X = ∑ i, ∑ j, C i j * X i j := rfl

/-- The coefficients of a form. -/
def ccoef (L : Matrix m m ℝ →ₗ[ℝ] ℂ) : Matrix m m ℂ := of fun i j => L (single i j 1)

theorem cform_ccoef (L : Matrix m m ℝ →ₗ[ℝ] ℂ) (X : Matrix m m ℝ) : cform (ccoef L) X = L X := by
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, cform_apply, ccoef, of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Complex.real_smul, ← map_smul, smul_single, smul_eq_mul, mul_one]

/-- The tensor product of a family of coefficient matrices. -/
def ctpow (C : κ → Matrix m m ℂ) : Matrix (κ → m) (κ → m) ℂ :=
  of fun f g => ∏ i, C i (f i) (g i)

theorem cform_ctpow (C : κ → Matrix m m ℂ) (M : κ → Matrix m m ℝ) :
    cform (ctpow C) (tpow M) = ∏ i, cform (C i) (M i) := by
  simp only [cform_apply, ctpow, tpow_apply, of_apply, prod_univ_sum, Fintype.piFinset_univ,
    prod_mul_distrib, Complex.ofReal_prod]

/-- The trace pairing with a complex matrix. -/
def ctrace (C : Matrix m m ℂ) : Matrix m m ℝ →ₗ[ℝ] ℂ where
  toFun X := (C * X.map Complex.ofReal).trace
  map_add' X Y := by rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, trace_add]
  map_smul' r X := by
    rw [RingHom.id_apply, ← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul]
    congr 2; ext i j; simp

/-- Every form on a tensor power is a combination of products of forms. -/
theorem exists_forms_tprod {F B : Type*} [Field F] [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] {q : ℕ} (ℓ : (⨂[F] _ : Fin q, B) →ₗ[F] F) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → F) (l : ι → Fin q → B →ₗ[F] F),
      ∀ x : B, ℓ (PiTensorProduct.tprod F fun _ => x) = ∑ i, a i * ∏ s, l i s x := by
  let b := Module.finBasis F B
  let b' := Basis.piTensorProduct fun _ : Fin q => b
  refine ⟨Fin q → Fin (Module.finrank F B), inferInstance, fun i => ℓ (b' i),
    fun i s => b.coord (i s), fun x => ?_⟩
  conv_lhs => rw [← b'.sum_repr (PiTensorProduct.tprod F fun _ => x)]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, Basis.piTensorProduct_repr_tprod_apply]
  rfl

/-- Descent of membership from a real tensor power to a tensor power over `F`. -/
theorem mem_span_of_tpow {F B Γ : Type*} [Field F] [AddCommGroup B] [Module F B]
    [FiniteDimensional F B] {q : ℕ} (e : F →+* ℂ) (x : Γ → B) (M : Γ → Matrix m m ℝ)
    (h : ∀ ℓ : B →ₗ[F] F, ∃ L : Matrix m m ℝ →ₗ[ℝ] ℂ, ∀ g, L (M g) = e (ℓ (x g)))
    {S : Set Γ} {g : Γ}
    (hg : tpowHom (Fin q) (M g) ∈ span ℝ ((fun g => tpowHom (Fin q) (M g)) '' S)) :
    (PiTensorProduct.tprod F fun _ : Fin q => x g) ∈
      span F ((fun g => PiTensorProduct.tprod F fun _ : Fin q => x g) '' S) := by
  by_contra hn
  obtain ⟨ℓ, hℓ, hW⟩ := exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨ι, _, a, l, hl⟩ := exists_forms_tprod ℓ
  choose L hL using h
  let L' : Matrix (Fin q → m) (Fin q → m) ℝ →ₗ[ℝ] ℂ :=
    ∑ i, e (a i) • cform (ctpow fun s => ccoef (L (l i s)))
  have hL' : ∀ g, L' (tpowHom (Fin q) (M g)) = e (ℓ (PiTensorProduct.tprod F fun _ => x g)) := by
    intro g
    simp only [L', LinearMap.sum_apply, LinearMap.smul_apply, tpowHom_apply, cform_ctpow,
      cform_ccoef, hL, hl, map_sum, map_mul, map_prod, smul_eq_mul]
  have hle : span ℝ ((fun g => tpowHom (Fin q) (M g)) '' S) ≤ LinearMap.ker L' := by
    rw [span_le]
    rintro _ ⟨g, hg, rfl⟩
    have : ℓ (PiTensorProduct.tprod F fun _ : Fin q => x g) = 0 := by
      rw [← mem_bot F, ← hW]; exact ⟨_, subset_span ⟨g, hg, rfl⟩, rfl⟩
    change L' _ = 0
    rw [hL', this, map_zero]
  have := hle hg
  rw [LinearMap.mem_ker, hL'] at this
  exact hℓ ((map_eq_zero e).1 this)

end Forms

/-! ### The real representation -/

section Rep

variable {G m : Type*} [Group G] [Fintype m] [DecidableEq m]

/-- Index type of one slot. -/
abbrev SlotI (m : Type*) := Unit ⊕ (m ⊕ m)

/-- The sum of the trivial representation, `ρ` and its dual. -/
def slotR (ρ : G →* Matrix m m ℝ) : G →* Matrix (SlotI m) (SlotI m) ℝ :=
  sumRep (1 : G →* Matrix Unit Unit ℝ) (sumRep ρ (dualRep ρ))

/-- Transport to the trivial representation. -/
def Transport.triv (ρ : G →* Matrix m m ℝ) : Transport ρ (1 : G →* Matrix Unit Unit ℝ) where
  D := 0
  map_brk _ _ := by simp [brk]
  map_transpose _ := by simp
  map_exp _ _ _ := by simp
  intertwine _ _ _ _ := by simp

/-- Transport to `slotR`. -/
def Transport.slot (ρ : G →* Matrix m m ℝ) : Transport ρ (slotR ρ) :=
  (Transport.triv ρ).sum ((Transport.refl ρ).sum (Transport.dual ρ))

/-- The `q`-th tensor power of `slotR`. -/
def wordR (ρ : G →* Matrix m m ℝ) (q : ℕ) : G →* Matrix (Fin q → SlotI m) (Fin q → SlotI m) ℝ :=
  (tpowHom (Fin q)).comp (slotR ρ)

/-- Transport to `wordR`. -/
def Transport.word (ρ : G →* Matrix m m ℝ) (q : ℕ) : Transport ρ (wordR ρ q) :=
  (Transport.tensor (slotR ρ) (Fin q)).comp (Transport.slot ρ)

theorem measurable_slotR [MeasurableSpace G] [MeasurableInv G] {ρ : G →* Matrix m m ℝ}
    (hρ : ∀ i j, Measurable fun x => ρ x i j) (i j : SlotI m) :
    Measurable fun x => slotR ρ x i j := by
  change Measurable fun x => fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
    (fromBlocks (ρ x) 0 0 (ρ x⁻¹)ᵀ) i j
  rcases i with i | i | i <;> rcases j with j | j | j
  all_goals first
    | exact measurable_const
    | exact hρ _ _
    | exact (hρ _ _).comp measurable_inv

/-- Reading the block of `ρ`. -/
def slotRPos : Matrix (SlotI m) (SlotI m) ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun X := of fun i j => X (.inr (.inl i)) (.inr (.inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reading the block of `ρ g⁻¹`. -/
def slotRNeg : Matrix (SlotI m) (SlotI m) ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun X := of fun i j => X (.inr (.inr j)) (.inr (.inr i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reading the trivial block. -/
def slotRConst : Matrix (SlotI m) (SlotI m) ℝ →ₗ[ℝ] ℂ where
  toFun X := X (.inl ()) (.inl ())
  map_add' _ _ := Complex.ofReal_add _ _
  map_smul' _ _ := Complex.ofReal_mul _ _

theorem slotRPos_apply (ρ : G →* Matrix m m ℝ) (g : G) : slotRPos (slotR ρ g) = ρ g := rfl
theorem slotRNeg_apply (ρ : G →* Matrix m m ℝ) (g : G) : slotRNeg (slotR ρ g) = ρ g⁻¹ := rfl
theorem slotRConst_apply (ρ : G →* Matrix m m ℝ) (g : G) : slotRConst (slotR ρ g) = 1 :=
  Complex.ofReal_one

end Rep

/-! ### The bridge -/

variable {n : ℕ} {c : Bracket n ℝ}

/-- Every derived representation takes values in the algebra generated by the Lie algebra. -/
theorem Coords.mem_genAlg (K : Coords c) (hc : IsSemisimple c) {m : Type*} [Fintype m]
    [DecidableEq m] {τ : AdjointGroup c →* Matrix m m ℝ} (T : Transport K.rep τ)
    (g : AdjointGroup c) : τ g ∈ genAlg T K.L := by
  induction g using expG_induction hc with
  | hexp x =>
    refine mem_genAlg_of_generated T (subset_closure (Submonoid.subset_closure ?_))
    exact ⟨_, ⟨_, K.adK_mem x, rfl⟩, (T.map_exp _ (K.adK x) (map_mexp K.cj _)).symm⟩
  | hmul g h hg hh => rw [map_mul]; exact mul_mem hg hh

variable {A : Amb} {P : Arith A}

theorem multFree (P : Arith A) : OrbitGeom.MultFree P.pr :=
  (OrbitGeom.nonempty_compl P.simple P.proj).some.free

theorem dim_le_n (P : Arith A) : P.D ≤ A.n := OrbitGeom.dim_le (multFree P) A.adm.1

theorem nonempty_pl (P : Arith A) : Nonempty (OrbitGeom.Pl P.pr) := by
  have h := OrbitGeom.card_mul_eq (multFree P)
  have hn := A.adm.1
  obtain ⟨σ, hσ⟩ : (OrbitGeom.plSet P.pr).Nonempty :=
    card_pos.1 (Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h; omega)
  exact ⟨⟨σ, OrbitGeom.mem_plSet.1 hσ⟩⟩

theorem irredAct_rat (r : Rat P) : IrredAct (coords A).rep (coords A).L P.Γ.subtype := by
  intro g hg I hI hmov
  have ha : r.σ g ≠ 1 := fun h => hg (Subtype.ext (OrbitGeom.mat_injective (by
    rw [← r.real_eq, h, map_one]; rfl)))
  have := P.pr.eq_top_of_isIdeal ((coords A).isIdeal_comap A.adm.2.1 hI) ha fun v => by
    rw [mem_comap, map_sub, r.real_eq, ← Coords.conjLin_adK]
    exact hmov _ ((coords A).adK_mem v)
  rintro _ ⟨x, rfl⟩
  exact (eq_top_iff.1 this (mem_top (x := x)) : x ∈ I.comap (coords A).adK)

/-- Forms over `k` are read off the real matrices through an embedding occurring in `ℝ^n`. -/
theorem exists_form_real (σ : OrbitGeom.Pl P.pr) (ℓ : Mat P.D P.k →ₗ[P.k] P.k) :
    ∃ L : Mat A.n ℝ →ₗ[ℝ] ℂ, ∀ a, L ((coords A).cj (P.pr.real a)) = (σ : P.k →+* ℂ) (ℓ a) := by
  obtain ⟨m, hm⟩ := LieArith.exists_eq_trace_mul ℓ
  let C := OrbitGeom.cplx A.n (coords A).P *
    (OrbitGeom.idem (OrbitGeom.realC P.pr) σ * OrbitGeom.realC P.pr m) * OrbitGeom.cplx A.n (coords A).P⁻¹
  refine ⟨ctrace C, fun a => ?_⟩
  change (C * OrbitGeom.cplx A.n ((coords A).cj (P.pr.real a))).trace = _
  have e : C * OrbitGeom.cplx A.n ((coords A).cj (P.pr.real a)) = OrbitGeom.cplx A.n (coords A).P *
      (OrbitGeom.idem (OrbitGeom.realC P.pr) σ * OrbitGeom.realC P.pr (m * a)) *
        OrbitGeom.cplx A.n (coords A).P⁻¹ := by
    have h1 : OrbitGeom.cplx A.n (coords A).P⁻¹ * OrbitGeom.cplx A.n ((coords A).cj (P.pr.real a)) =
        OrbitGeom.realC P.pr a * OrbitGeom.cplx A.n (coords A).P⁻¹ := by
      change _ = OrbitGeom.cplx A.n (P.pr.real a) * _
      rw [← map_mul, ← map_mul, Coords.cj_apply, ← mul_assoc, ← mul_assoc, Coords.inv_mul,
        one_mul]
    simp only [C, map_mul, mul_assoc, h1]
  rw [e, trace_mul_comm, ← mul_assoc, ← map_mul, Coords.inv_mul, map_one, one_mul,
    OrbitGeom.trace_idem_mul _ (OrbitGeom.idx0 P.pr), (multFree P).eq_one σ, hm]
  simp

theorem exists_form_slot (r : Rat P) (σ : OrbitGeom.Pl P.pr)
    (ℓ : Slot P.k (Mat P.D P.k) →ₗ[P.k] P.k) :
    ∃ L : Matrix (SlotI (Fin A.n)) (SlotI (Fin A.n)) ℝ →ₗ[ℝ] ℂ,
      ∀ g : P.Γ, L (slotR (coords A).rep g) = (σ : P.k →+* ℂ) (ℓ (slotRep P.k r.σ g)) := by
  let e : P.k →+* ℂ := σ
  obtain ⟨L₁, h₁⟩ := exists_form_real σ (ℓ ∘ₗ LinearMap.inr P.k _ _ ∘ₗ LinearMap.inl P.k _ _)
  obtain ⟨L₂, h₂⟩ := exists_form_real σ (ℓ ∘ₗ LinearMap.inr P.k _ _ ∘ₗ LinearMap.inr P.k _ _ ∘ₗ
    (MulOpposite.opLinearEquiv P.k (M := Mat P.D P.k)).toLinearMap)
  refine ⟨e (ℓ (1, 0, 0)) • slotRConst + L₁ ∘ₗ slotRPos + L₂ ∘ₗ slotRNeg, fun g => ?_⟩
  have hdec : slotRep P.k r.σ g = (1, 0, 0) + (0, r.σ g, 0) + (0, 0, MulOpposite.op (r.σ g⁻¹)) := by
    simp [slotRep]
  rw [hdec, map_add, map_add, map_add, map_add]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, slotRConst_apply,
    slotRPos_apply, slotRNeg_apply, smul_eq_mul, mul_one, Coords.rep_apply]
  rw [← r.real_eq, ← Subgroup.coe_inv, ← r.real_eq, h₁, h₂]
  rfl

theorem measurable_wordR (A : Amb) (q : ℕ) (i j : Fin q → SlotI (Fin A.n)) :
    Measurable fun x => wordR (coords A).rep q x i j :=
  measurable_tpowHom (measurable_slotR (coords A).measurable_rep) i j

/-- The envelope bridge for the real representation `wordR`. -/
noncomputable def wordBridge (r : Rat P) (q : ℕ) :
    EnvBridge (cartanFam A) (Transport.word (coords A).rep q) P.Γ.subtype
      ((wordR (coords A).rep q).comp P.Γ.subtype) ℝ where
  φ := RingHom.id _
  compat _ := rfl
  brk_mem := by rw [lieSpan_cartanFam]; exact (coords A).brk_mem A.adm.2.1
  conj_mem := by rw [lieSpan_cartanFam]; exact (coords A).conj_mem
  irred := by rw [lieSpan_cartanFam]; exact irredAct_rat r
  gen g := by rw [lieSpan_cartanFam]; exact (coords A).mem_genAlg A.adm.2.1 _ _
  descend := descend_of_reflect (fun _ => rfl) fun S g h => by
    have : rspan (RingHom.id _) (env ℝ ((wordR (coords A).rep q).comp P.Γ.subtype) S) ≤
        env ℝ ((wordR (coords A).rep q).comp P.Γ.subtype) S := rspan_le fun _ h => h
    exact this h

/-- Fullness of the real envelope implies fullness of the envelope over `k`. -/
theorem env_tens_eq_top (r : Rat P) {q : ℕ} {S : Set P.Γ}
    (h : env ℝ ((wordR (coords A).rep q).comp P.Γ.subtype) S =
      envTop ℝ ((wordR (coords A).rep q).comp P.Γ.subtype)) :
    env P.k (r.tens q) S = envTop P.k (r.tens q) := by
  obtain ⟨σ⟩ := nonempty_pl P
  refine le_antisymm env_le_envTop (span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  have hg := mem_envTop (F := ℝ) (ρ := (wordR (coords A).rep q).comp P.Γ.subtype) g
  rw [← h] at hg
  exact mem_span_of_tpow (σ : P.k →+* ℂ) (slotRep P.k r.σ) (fun g : P.Γ => slotR (coords A).rep g)
    (exists_form_slot r σ) hg

end GapTheory
