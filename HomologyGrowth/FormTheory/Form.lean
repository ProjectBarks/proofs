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

public import Mathlib

@[expose] public section

/-!
# Hermitian and skew-hermitian forms over a division ring with involution

`V` is a left vector space over the division ring `D`, and `h (c • x) y = c * h x y`.
A right vector space over a division ring `D₀` is the case `D = D₀ᵐᵒᵖ`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace FormTheory

open Module Submodule

/-- An `ε`-hermitian form on the left `D`-vector space `V` for the involution `σ` of `D`:
`h y x = ε * σ (h x y)`, where `ε = 1` (hermitian) or `ε = -1` (skew-hermitian). -/
structure Form (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] where
  σ : D → D
  ε : D
  h : V → V → D
  σ_mul : ∀ a b, σ (a * b) = σ b * σ a
  σ_add : ∀ a b, σ (a + b) = σ a + σ b
  σ_σ : ∀ a, σ (σ a) = a
  ε_cases : ε = 1 ∨ ε = -1
  add_left : ∀ x x' y, h (x + x') y = h x y + h x' y
  smul_left : ∀ (c : D) x y, h (c • x) y = c * h x y
  symm : ∀ x y, h y x = ε * σ (h x y)

namespace Form

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] (F : Form D V)

@[simp] theorem σ_zero : F.σ 0 = 0 := by
  have := F.σ_add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

@[simp] theorem σ_one : F.σ 1 = 1 := by
  have := F.σ_mul 1 (F.σ 1)
  rw [one_mul, F.σ_σ, one_mul] at this; exact this.symm

theorem σ_neg (a : D) : F.σ (-a) = -F.σ a := by
  have := F.σ_add a (-a)
  rw [add_neg_cancel, F.σ_zero] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem σ_eq_zero {a : D} : F.σ a = 0 ↔ a = 0 :=
  ⟨fun ha ↦ by rw [← F.σ_σ a, ha, F.σ_zero], fun ha ↦ by rw [ha, F.σ_zero]⟩

theorem σ_inv (a : D) : F.σ a⁻¹ = (F.σ a)⁻¹ := by
  by_cases ha : a = 0
  · simp [ha]
  · apply eq_inv_of_mul_eq_one_left
    rw [← F.σ_mul, mul_inv_cancel₀ ha, F.σ_one]

theorem ε_comm (a : D) : F.ε * a = a * F.ε := by
  rcases F.ε_cases with e | e <;> simp [e]

theorem ε_mul_ε : F.ε * F.ε = 1 := by
  rcases F.ε_cases with e | e <;> simp [e]

theorem ε_ne_zero : F.ε ≠ 0 := by
  rcases F.ε_cases with e | e <;> simp [e]

theorem σ_ε : F.σ F.ε = F.ε := by
  rcases F.ε_cases with e | e <;> simp [e, F.σ_neg]

@[simp] theorem zero_left (y : V) : F.h 0 y = 0 := by
  simpa using F.smul_left 0 0 y

@[simp] theorem zero_right (x : V) : F.h x 0 = 0 := by
  rw [F.symm, F.zero_left, F.σ_zero, mul_zero]

theorem add_right (x y y' : V) : F.h x (y + y') = F.h x y + F.h x y' := by
  rw [F.symm, F.add_left, F.σ_add, mul_add, ← F.symm, ← F.symm]

theorem smul_right (c : D) (x y : V) : F.h x (c • y) = F.h x y * F.σ c := by
  rw [F.symm, F.smul_left, F.σ_mul, ← mul_assoc, ← F.symm]

theorem neg_left (x y : V) : F.h (-x) y = -F.h x y := by
  rw [← neg_one_smul D x, F.smul_left, neg_one_mul]

theorem neg_right (x y : V) : F.h x (-y) = -F.h x y := by
  rw [← neg_one_smul D y, F.smul_right, F.σ_neg, F.σ_one, mul_neg_one]

theorem sub_left (x x' y : V) : F.h (x - x') y = F.h x y - F.h x' y := by
  rw [sub_eq_add_neg, F.add_left, F.neg_left, sub_eq_add_neg]

theorem sub_right (x y y' : V) : F.h x (y - y') = F.h x y - F.h x y' := by
  rw [sub_eq_add_neg, F.add_right, F.neg_right, sub_eq_add_neg]

theorem sum_left {ι : Type*} (s : Finset ι) (f : ι → V) (y : V) :
    F.h (∑ i ∈ s, f i) y = ∑ i ∈ s, F.h (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, F.add_left, ih]

theorem sum_right {ι : Type*} (s : Finset ι) (f : ι → V) (x : V) :
    F.h x (∑ i ∈ s, f i) = ∑ i ∈ s, F.h x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, F.add_right, ih]

theorem comm_zero {x y : V} : F.h x y = 0 ↔ F.h y x = 0 := by
  rw [F.symm x y, mul_eq_zero, F.σ_eq_zero]
  simp [F.ε_ne_zero]

/-- `x ↦ h x y` as a linear form. -/
def lin (y : V) : V →ₗ[D] D where
  toFun x := F.h x y
  map_add' x x' := F.add_left x x' y
  map_smul' c x := F.smul_left c x y

@[simp] theorem lin_apply (x y : V) : F.lin y x = F.h x y := rfl

/-! ### Orthogonal complements -/

/-- The orthogonal complement `Wᗮ`. -/
def perp (W : Submodule D V) : Submodule D V where
  carrier := {x | ∀ w ∈ W, F.h x w = 0}
  add_mem' hx hy w hw := by rw [F.add_left, hx w hw, hy w hw, add_zero]
  zero_mem' w _ := F.zero_left w
  smul_mem' c x hx w hw := by rw [F.smul_left, hx w hw, mul_zero]

@[simp] theorem mem_perp {W : Submodule D V} {x : V} : x ∈ F.perp W ↔ ∀ w ∈ W, F.h x w = 0 :=
  Iff.rfl

theorem perp_anti {A B : Submodule D V} (h : A ≤ B) : F.perp B ≤ F.perp A :=
  fun _ hx w hw ↦ hx w (h hw)

theorem le_perp_comm {A B : Submodule D V} : A ≤ F.perp B ↔ B ≤ F.perp A :=
  ⟨fun h _ hb _ ha ↦ F.comm_zero.mp (h ha _ hb), fun h _ ha _ hb ↦ F.comm_zero.mp (h hb _ ha)⟩

theorem le_perp_perp (W : Submodule D V) : W ≤ F.perp (F.perp W) := F.le_perp_comm.mp le_rfl

@[simp] theorem perp_bot : F.perp ⊥ = ⊤ := by
  ext x; simp

@[simp] theorem perp_sup (A B : Submodule D V) : F.perp (A ⊔ B) = F.perp A ⊓ F.perp B :=
  le_antisymm (le_inf (F.perp_anti le_sup_left) (F.perp_anti le_sup_right))
    (F.le_perp_comm.mp (sup_le (F.le_perp_comm.mp inf_le_left) (F.le_perp_comm.mp inf_le_right)))

@[simp] theorem perp_iSup {ι : Sort*} (A : ι → Submodule D V) :
    F.perp (⨆ i, A i) = ⨅ i, F.perp (A i) :=
  le_antisymm (le_iInf fun i ↦ F.perp_anti (le_iSup A i))
    (F.le_perp_comm.mp (iSup_le fun i ↦ F.le_perp_comm.mp (iInf_le _ i)))

theorem perp_span (s : Set V) (x : V) : x ∈ F.perp (span D s) ↔ ∀ w ∈ s, F.h x w = 0 := by
  refine ⟨fun hx w hw ↦ hx w (subset_span hw), fun hx ↦ ?_⟩
  have : span D s ≤ LinearMap.ker (F.lin x) := span_le.mpr fun w hw ↦ F.comm_zero.mp (hx w hw)
  exact fun w hw ↦ F.comm_zero.mp (this hw)

theorem mem_perp_span_singleton {x y : V} : x ∈ F.perp (D ∙ y) ↔ F.h x y = 0 := by
  rw [F.perp_span]; simp

/-- `W` is nondegenerate: its radical is zero. -/
def Nondeg (W : Submodule D V) : Prop := Disjoint W (F.perp W)

theorem nondeg_iff {W : Submodule D V} :
    F.Nondeg W ↔ ∀ x ∈ W, (∀ w ∈ W, F.h x w = 0) → x = 0 := by
  simp [Nondeg, Submodule.disjoint_def]

/-- The form is anisotropic. -/
def Aniso : Prop := ∀ x, F.h x x = 0 → x = 0

variable {F} in
theorem Aniso.nondeg (hF : F.Aniso) (W : Submodule D V) : F.Nondeg W :=
  F.nondeg_iff.mpr fun x hx h ↦ hF x (h x hx)

theorem nondeg_bot : F.Nondeg ⊥ := disjoint_bot_left

theorem nondeg_span_singleton {x : V} (hx : F.h x x ≠ 0) : F.Nondeg (D ∙ x) := by
  rw [nondeg_iff]
  intro y hy h
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  have := h x (mem_span_singleton_self x)
  rw [F.smul_left, mul_eq_zero] at this
  rw [this.resolve_right hx, zero_smul]

/-- Restriction of the form to a subspace. -/
def restrict (W : Submodule D V) : Form D W where
  σ := F.σ
  ε := F.ε
  h x y := F.h x y
  σ_mul := F.σ_mul
  σ_add := F.σ_add
  σ_σ := F.σ_σ
  ε_cases := F.ε_cases
  add_left x x' y := F.add_left x x' y
  smul_left c x y := F.smul_left c x y
  symm x y := F.symm x y

@[simp] theorem restrict_h (W : Submodule D V) (x y : W) : (F.restrict W).h x y = F.h x y := rfl

/-! ### Dimensions -/

/-- Cutting `U` by the hyperplane orthogonal to one vector lowers the dimension by at most one. -/
theorem finrank_le_inf_perp_singleton [Module.Finite D V] (U : Submodule D V) (y : V) :
    finrank D U ≤ finrank D ↥(U ⊓ F.perp (D ∙ y)) + 1 := by
  let f : U →ₗ[D] D := (F.lin y).comp U.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : finrank D (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have h3 : (LinearMap.ker f).map U.subtype = U ⊓ F.perp (D ∙ y) := by
    ext x
    simp only [mem_map, LinearMap.mem_ker, subtype_apply, mem_inf, mem_perp_span_singleton]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
    · rintro ⟨hx, hz⟩; exact ⟨⟨x, hx⟩, hz, rfl⟩
  rw [← h3, Submodule.finrank_map_subtype_eq]
  omega

theorem finrank_le_inf_perp_span [Module.Finite D V] (U : Submodule D V) (s : Finset V) :
    finrank D U ≤ finrank D ↥(U ⊓ F.perp (span D (s : Set V))) + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, span_empty, perp_bot, inf_top_eq]; exact Nat.le_add_right _ _
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.coe_insert, span_insert, F.perp_sup,
      inf_comm (F.perp (D ∙ a)), ← inf_assoc]
    have := F.finrank_le_inf_perp_singleton (U ⊓ F.perp (span D (s : Set V))) a
    omega

/-- `dim (U ∩ Wᗮ) + dim W ≥ dim U`. -/
theorem finrank_le_inf_perp [Module.Finite D V] (U W : Submodule D V) :
    finrank D U ≤ finrank D ↥(U ⊓ F.perp W) + finrank D W := by
  classical
  let b := Module.finBasis D W
  let s : Finset V := Finset.univ.image fun i ↦ (b i : V)
  have hs : span D (s : Set V) = W := by
    have : (s : Set V) = W.subtype '' Set.range b := by
      simp [s, ← Set.range_comp, Function.comp_def]
    rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  have := F.finrank_le_inf_perp_span U s
  rw [hs] at this
  have hc : s.card ≤ finrank D W :=
    (Finset.card_image_le (s := Finset.univ) (f := fun i ↦ (b i : V))).trans (by simp)
  omega

variable {F}

/-- A nondegenerate subspace `W` of `U` splits `U` orthogonally. -/
theorem Nondeg.sup_inf_perp [Module.Finite D V] {U W : Submodule D V} (hW : F.Nondeg W)
    (hle : W ≤ U) : W ⊔ (U ⊓ F.perp W) = U := by
  have hd : Disjoint W (U ⊓ F.perp W) := Disjoint.mono_right inf_le_right hW
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (U ⊓ F.perp W)
  rw [hd.eq_bot, finrank_bot, add_zero] at h1
  have h2 := F.finrank_le_inf_perp U W
  exact Submodule.eq_of_le_of_finrank_le (sup_le hle inf_le_left) (by omega)

theorem Nondeg.finrank_add [Module.Finite D V] {U W : Submodule D V} (hW : F.Nondeg W)
    (hle : W ≤ U) : finrank D W + finrank D ↥(U ⊓ F.perp W) = finrank D U := by
  have hd : Disjoint W (U ⊓ F.perp W) := Disjoint.mono_right inf_le_right hW
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (U ⊓ F.perp W)
  rw [hd.eq_bot, finrank_bot, add_zero, hW.sup_inf_perp hle] at h1
  exact h1.symm

theorem Nondeg.isCompl [Module.Finite D V] {W : Submodule D V} (hW : F.Nondeg W) :
    IsCompl W (F.perp W) :=
  ⟨hW, codisjoint_iff.mpr (by simpa using hW.sup_inf_perp (le_top : W ≤ ⊤))⟩

theorem Nondeg.finrank_add_perp [Module.Finite D V] {W : Submodule D V} (hW : F.Nondeg W) :
    finrank D W + finrank D (F.perp W) = finrank D V :=
  Submodule.finrank_add_eq_of_isCompl hW.isCompl

variable (F)

theorem nondeg_sup {A B : Submodule D V} (hA : F.Nondeg A) (hB : F.Nondeg B)
    (hAB : B ≤ F.perp A) : F.Nondeg (A ⊔ B) := by
  rw [nondeg_iff] at *
  intro x hx h
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hx
  have ha0 : a = 0 := hA a ha fun w hw ↦ by
    have := h w (mem_sup_left hw)
    rwa [F.add_left, hAB hb w hw, add_zero] at this
  subst ha0
  rw [zero_add] at h ⊢
  exact hB b hb fun w hw ↦ h w (mem_sup_right hw)

variable {F}

theorem Nondeg.inf_perp [Module.Finite D V] {U W : Submodule D V} (hW : F.Nondeg W)
    (hU : F.Nondeg U) (hle : W ≤ U) : F.Nondeg (U ⊓ F.perp W) := by
  rw [nondeg_iff]
  intro x hx h
  have h1 : U ⊓ F.perp W ≤ F.perp (D ∙ x) := fun w hw ↦
    F.mem_perp_span_singleton.mpr (F.comm_zero.mp (h w hw))
  have h2 : W ≤ F.perp (D ∙ x) := fun w hw ↦
    F.mem_perp_span_singleton.mpr (F.comm_zero.mp (hx.2 w hw))
  have h3 : U ≤ F.perp (D ∙ x) := (hW.sup_inf_perp hle).symm ▸ sup_le h2 h1
  exact (F.nondeg_iff.mp hU) x hx.1 fun w hw ↦ F.comm_zero.mp (F.mem_perp_span_singleton.mp (h3 hw))

theorem Nondeg.perp [Module.Finite D V] {W : Submodule D V} (hW : F.Nondeg W)
    (hV : F.Nondeg ⊤) : F.Nondeg (F.perp W) := by
  simpa using hW.inf_perp hV le_top

theorem Nondeg.perp_perp [Module.Finite D V] {W : Submodule D V} (hW : F.Nondeg W)
    (hV : F.Nondeg ⊤) : F.perp (F.perp W) = W := by
  have h1 := hW.finrank_add_perp
  have h2 := (hW.perp hV).finrank_add_perp
  exact (Submodule.eq_of_le_of_finrank_le (F.le_perp_perp W) (by omega)).symm

/-- The orthogonal complement of `U ∩ Wᗮ` inside `U` is `W`. -/
theorem Nondeg.inf_perp_inf_perp [Module.Finite D V] {U W : Submodule D V} (hW : F.Nondeg W)
    (hU : F.Nondeg U) (hle : W ≤ U) : U ⊓ F.perp (U ⊓ F.perp W) = W := by
  have h1 := hW.finrank_add hle
  have h2 := (hW.inf_perp hU hle).finrank_add (inf_le_left : U ⊓ F.perp W ≤ U)
  exact (Submodule.eq_of_le_of_finrank_le
    (le_inf hle (F.le_perp_comm.mp inf_le_right)) (by omega)).symm

/-! ### Orthogonal bases -/

/-- An anisotropic nonzero subspace contains an anisotropic vector. -/
theorem Aniso.exists_mem {W : Submodule D V} (hF : F.Aniso) (hW : W ≠ ⊥) :
    ∃ x ∈ W, F.h x x ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp hW
  exact ⟨x, hx, fun h ↦ hx0 (hF x h)⟩

/-- Every subspace of an anisotropic space has an orthogonal basis. -/
theorem Aniso.exists_orth_basis [Module.Finite D V] (hF : F.Aniso) (W : Submodule D V) :
    ∃ v : Fin (finrank D W) → V, (∀ i, v i ∈ W) ∧ (∀ i, F.h (v i) (v i) ≠ 0) ∧
      (∀ i j, i ≠ j → F.h (v i) (v j) = 0) ∧ span D (Set.range v) = W := by
  induction hn : finrank D W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  subst hn
  by_cases hW : W = ⊥
  · subst hW
    rw [finrank_bot]
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  obtain ⟨x, hx, hxx⟩ := hF.exists_mem hW
  have hle : D ∙ x ≤ W := (span_singleton_le_iff_mem x W).mpr hx
  have hnd := F.nondeg_span_singleton hxx
  have hx0 : x ≠ 0 := fun h ↦ hxx (by simp [h])
  have hdim := hnd.finrank_add hle
  rw [finrank_span_singleton hx0] at hdim
  obtain ⟨v, hv, hv0, hvo, hvs⟩ := ih _ (by omega) (W ⊓ F.perp (D ∙ x)) rfl
  have key : ∀ m (hm : finrank D ↥(W ⊓ F.perp (D ∙ x)) + 1 = m),
      ∃ v : Fin m → V, (∀ i, v i ∈ W) ∧ (∀ i, F.h (v i) (v i) ≠ 0) ∧
      (∀ i j, i ≠ j → F.h (v i) (v j) = 0) ∧ span D (Set.range v) = W := by
    rintro m rfl
    refine ⟨Fin.cons x v, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa using hx
      · simpa using (hv i).1
    · intro i; refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa using hxx
      · simpa using hv0 i
    · intro i j
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
      · simp
      · intro _; simpa using F.comm_zero.mp (F.mem_perp_span_singleton.mp (hv j).2)
      · intro _; simpa using F.mem_perp_span_singleton.mp (hv i).2
      · intro hij; simpa using hvo i j fun h ↦ hij (by rw [h])
    · rw [Fin.range_cons, span_insert, hvs, hnd.sup_inf_perp hle]
  exact key _ (by omega)

end Form

end FormTheory
