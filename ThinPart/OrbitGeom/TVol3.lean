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

public import ThinPart.OrbitGeom.TVol2
public import ThinPart.OrbitGeom.TTate

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

section
variable {A B : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] [AddCommGroup B]
  [Module.Free ℤ B] [Module.Finite ℤ B]
  {ι κ : Type} [Fintype ι] [Fintype κ] {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W]

/-- `S` is the internal direct sum of `S₁` and `S₂`. -/
structure ISum (S S₁ S₂ : AddSubgroup A) : Prop where
  eq : S₁ ⊔ S₂ = S
  disj : ∀ x ∈ S₁, x ∈ S₂ → x = 0

namespace ISum
variable {S S₁ S₂ : AddSubgroup A} (H : ISum S S₁ S₂)
include H

theorem le₁ : S₁ ≤ S := H.eq ▸ le_sup_left
theorem le₂ : S₂ ≤ S := H.eq ▸ le_sup_right

theorem mem {x : A} : x ∈ S ↔ ∃ y ∈ S₁, ∃ z ∈ S₂, y + z = x := by rw [← H.eq, mem_sup]

/-- The decomposition. -/
def equiv : S₁ × S₂ ≃+ S :=
  AddEquiv.ofBijective ((inclusion H.le₁).coprod (inclusion H.le₂))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      have e : (x.1 : A) + x.2 = 0 := congrArg Subtype.val hx
      have e1 := H.disj _ x.1.2 (by rw [eq_neg_of_add_eq_zero_left e]; exact neg_mem x.2.2)
      rw [e1, zero_add] at e
      exact Prod.ext (Subtype.ext e1) (Subtype.ext e),
    fun x => by
      obtain ⟨y, hy, z, hz, e⟩ := H.mem.1 x.2
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), Subtype.ext e⟩⟩

theorem equiv_app (x : S₁ × S₂) : (H.equiv x : A) = x.1 + x.2 := rfl

theorem idx {T T₁ T₂ : AddSubgroup A} (H' : ISum T T₁ T₂) (h₁ : T₁ ≤ S₁) (h₂ : T₂ ≤ S₂) :
    T.relIndex S = T₁.relIndex S₁ * T₂.relIndex S₂ := by
  let q : S →+ (S₁ ⧸ T₁.addSubgroupOf S₁) × (S₂ ⧸ T₂.addSubgroupOf S₂) :=
    ((QuotientAddGroup.mk' _).prodMap (QuotientAddGroup.mk' _)).comp H.equiv.symm.toAddMonoidHom
  have hq : ∀ x, q (H.equiv x) = (QuotientAddGroup.mk x.1, QuotientAddGroup.mk x.2) := fun x => by
    simp [q]; rfl
  have k : ∀ x : S, q x = 0 ↔ (x : A) ∈ T := by
    intro x
    obtain ⟨x, rfl⟩ := H.equiv.surjective x
    rw [hq, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff, H'.mem,
      equiv_app]
    refine ⟨fun h => ⟨_, h.1, _, h.2, rfl⟩, ?_⟩
    rintro ⟨y, hy, z, hz, e⟩
    obtain rfl : (⟨y, h₁ hy⟩, ⟨z, h₂ hz⟩) = x := H.equiv.injective (Subtype.ext e)
    exact ⟨hy, hz⟩
  have s : Function.Surjective q := by
    rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact ⟨_, hq (a, b)⟩
  rw [relIndex_eq_card S T q k, AddMonoidHom.range_eq_top.2 s, card_top, Nat.card_prod]; rfl

/-- The joint basis. -/
def basis (b₁ : Basis ι ℤ S₁) (b₂ : Basis κ ℤ S₂) : Basis (ι ⊕ κ) ℤ S :=
  (b₁.prod b₂).map H.equiv.toIntLinearEquiv

theorem basis_inl (b₁ : Basis ι ℤ S₁) (b₂ : Basis κ ℤ S₂) (i : ι) :
    (H.basis b₁ b₂ (.inl i) : A) = b₁ i := by simp [basis, equiv_app]

theorem basis_inr (b₁ : Basis ι ℤ S₁) (b₂ : Basis κ ℤ S₂) (i : κ) :
    (H.basis b₁ b₂ (.inr i) : A) = b₂ i := by simp [basis, equiv_app]

theorem rank : finrank ℤ S = finrank ℤ S₁ + finrank ℤ S₂ := by
  rw [finrank_eq_card_basis (H.basis (bas S₁) (bas S₂))]; simp

end ISum

/-- The joint chart. -/
def jch (p : V →ₗ[ℝ] (ι → ℝ)) (q : V →ₗ[ℝ] (κ → ℝ)) : V →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
  LinearMap.pi (Sum.elim (fun i => LinearMap.proj i ∘ₗ p) fun i => LinearMap.proj i ∘ₗ q)

theorem vol_isum {S S₁ S₂ : AddSubgroup A} (H : ISum S S₁ S₂) (e : A →+ V)
    (p : V →ₗ[ℝ] (ι → ℝ)) (q : V →ₗ[ℝ] (κ → ℝ)) (h₁ : Fintype.card ι = finrank ℤ S₁)
    (h₂ : Fintype.card κ = finrank ℤ S₂) (z₁ : ∀ x ∈ S₁, q (e x) = 0) (z₂ : ∀ x ∈ S₂, p (e x) = 0) :
    vol ((jch p q).toAddMonoidHom.comp e) S =
      vol (p.toAddMonoidHom.comp e) S₁ * vol (q.toAddMonoidHom.comp e) S₂ := by
  rw [vol_eq _ (H.basis (basK S₁ h₁) (basK S₂ h₂)), vol_eq _ (basK S₁ h₁), vol_eq _ (basK S₂ h₂),
    adet, adet, adet, ← abs_mul, ← Matrix.det_fromBlocks_zero₂₁ _ 0]
  congr 2; ext (i | i) (j | j)
  · change p (e (H.basis _ _ (.inl i))) j = p (e (basK S₁ h₁ i)) j
    rw [H.basis_inl]
  · simp only [fam, H.basis_inl, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact congrFun (z₁ _ (Subtype.prop _)) j
  · simp only [fam, H.basis_inr, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact congrFun (z₂ _ (Subtype.prop _)) j
  · change q (e (H.basis _ _ (.inr i))) j = q (e (basK S₂ h₂ i)) j
    rw [H.basis_inr]

theorem spn_sup (e : A →+ V) (S T : AddSubgroup A) : spn e (S ⊔ T) = spn e S ⊔ spn e T := by
  refine le_antisymm (spn_le fun x hx => ?_) (sup_le (spn_le fun x hx => mem_spn e (mem_sup_left hx))
    (spn_le fun x hx => mem_spn e (mem_sup_right hx)))
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hx
  rw [map_add]; exact Submodule.add_mem_sup (mem_spn e hy) (mem_spn e hz)

/-- A chart for `S₁` vanishing on `S₂`. -/
theorem ISum.chart {S S₁ S₂ : AddSubgroup A} (H : ISum S S₁ S₂) {e : A →+ V} (hd : Dsc e S) :
    ∃ p : V →ₗ[ℝ] (Fin (finrank ℤ S₁) → ℝ), (∀ x : S₁, ∀ i, p (e x) i = (bas S₁).repr x i) ∧
      ∀ x ∈ S₂, p (e x) = 0 := by
  choose L hL using fun i => hd ((co (bas S₁) i).comp ((AddMonoidHom.fst _ _).comp
    H.equiv.symm.toAddMonoidHom))
  refine ⟨LinearMap.pi L, fun x i => (hL i ⟨x, H.le₁ x.2⟩).trans ?_, fun x hx => funext fun i =>
    (hL i ⟨x, H.le₂ hx⟩).trans ?_⟩
  · rw [show (⟨x, H.le₁ x.2⟩ : S) = H.equiv (x, 0) from Subtype.ext (add_zero _).symm]
    simp [co]
  · rw [show (⟨x, H.le₂ hx⟩ : S) = H.equiv (0, ⟨x, hx⟩) from Subtype.ext (zero_add _).symm]
    simp

theorem ISum.symm {S S₁ S₂ : AddSubgroup A} (H : ISum S S₁ S₂) : ISum S S₂ S₁ :=
  ⟨(sup_comm _ _).trans H.eq, fun x h h' => H.disj x h' h⟩

/-- **Multiplicativity of relative covolumes.** -/
theorem rv_isum {e : A →+ V} {S S₁ S₂ : AddSubgroup A} {e' : B →+ V} {T T₁ T₂ : AddSubgroup B}
    (HS : ISum S S₁ S₂) (HT : ISum T T₁ T₂) (H : Cmp e S e' T) (H₁ : Cmp e S₁ e' T₁)
    (H₂ : Cmp e S₂ e' T₂) : rv e S e' T = rv e S₁ e' T₁ * rv e S₂ e' T₂ := by
  obtain ⟨p, hp, p0⟩ := HS.chart H.d
  obtain ⟨q, hq, q0⟩ := HS.symm.chart H.d
  have van : ∀ {κ : Type} (r : V →ₗ[ℝ] (κ → ℝ)) {U : AddSubgroup A} {U' : AddSubgroup B},
      (∀ x ∈ U, r (e x) = 0) → spn e' U' = spn e U → ∀ x ∈ U', r (e' x) = 0 := fun r U U' h hs x hx =>
    (spn_le (U := LinearMap.ker r) h) (hs ▸ mem_spn e' hx)
  have c₁ := Fintype.card_fin (finrank ℤ S₁)
  have c₂ := Fintype.card_fin (finrank ℤ S₂)
  have := H.vol_eq' (jch p q)
  rwa [vol_isum HT e' p q (c₁.trans H₁.rank.symm) (c₂.trans H₂.rank.symm) (van q q0 H₁.eq)
    (van p p0 H₂.eq), vol_isum HS e p q c₁ c₂ q0 p0, H₁.vol_eq', H₂.vol_eq', vol_eq _ (bas S₁),
    vol_eq _ (bas S₂), fam_chart hp, fam_chart hq, adet_one, adet_one, mul_one, mul_one, mul_one,
    mul_one, eq_comm] at this

end

end

end OrbitGeom.Tor
