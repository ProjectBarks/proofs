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

public import SuperApproximation.Shared.Coord
public import SuperApproximation.Algebraic.Morph

/-!
# Non-concentration for affine forms

An affine form on a lattice is a linear form on the lattice with one constant coordinate
added. We build the corresponding representation and apply `NonConcC` and `SelectionC`.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset SuperApproximation Module
open Expansion (sint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Adding a constant coordinate -/

section Aug

variable {n : ℕ}

/-- The vector `(1, x)`. -/
def aug (x : QVec n) : QVec (n + 1) := Fin.cons 1 x

/-- The linear map `x ↦ (0, x)`. -/
def aug0 : QVec n →ₗ[ℚ] QVec (n + 1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp

/-- The tail. -/
def unaug : QVec (n + 1) →ₗ[ℚ] QVec n where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem unaug_aug0 (x : QVec n) : unaug (aug0 x) = x := rfl
theorem unaug_aug (x : QVec n) : unaug (aug x) = x := rfl
@[simp] theorem unaug_apply (x : QVec (n + 1)) (i : Fin n) : unaug x i = x i.succ := rfl

theorem aug_eq (x : QVec n) : aug x = aug 0 + aug0 x := by
  ext i; cases i using Fin.cases <;> simp [aug, aug0]

/-- The block matrix `diag(0, T)`. -/
def augL : (QVec n →ₗ[ℚ] QVec n) →ₗ[ℚ] QMat (n + 1) where
  toFun T := LinearMap.toMatrix' (aug0 ∘ₗ T ∘ₗ unaug)
  map_add' S T := by rw [← map_add]; congr 1; ext x; simp
  map_smul' c T := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext x; simp

/-- The block matrix `diag(1, 0)`. -/
def aug1 : QMat (n + 1) := Matrix.single 0 0 1

theorem augL_mulVec (T : QVec n →ₗ[ℚ] QVec n) (x : QVec (n + 1)) :
    (augL T).mulVec x = aug0 (T (unaug x)) := LinearMap.toMatrix'_mulVec (aug0 ∘ₗ T ∘ₗ unaug) _

theorem aug1_mulVec (x : QVec (n + 1)) : (aug1 : QMat (n + 1)).mulVec x = Pi.single 0 (x 0) := by
  ext i; cases i using Fin.cases <;> simp [aug1, Matrix.mulVec, dotProduct, Matrix.single_apply,
    (Fin.succ_ne_zero _).symm]

theorem mat_ext_mulVec {m : ℕ} {A B : QMat m} (h : ∀ x, A.mulVec x = B.mulVec x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

theorem augM_mulVec (T : QVec n →ₗ[ℚ] QVec n) (x : QVec (n + 1)) :
    (augL T + aug1).mulVec x = Fin.cons (x 0) (T (unaug x)) := by
  rw [Matrix.add_mulVec, augL_mulVec, aug1_mulVec]
  ext i; cases i using Fin.cases <;> simp [aug0]

theorem augM_aug (T : QVec n →ₗ[ℚ] QVec n) (x : QVec n) :
    (augL T + aug1).mulVec (aug x) = aug (T x) := augM_mulVec T _

/-- The monoid homomorphism `T ↦ diag(1, T)`. -/
def augHom : (QVec n →ₗ[ℚ] QVec n) →* QMat (n + 1) where
  toFun T := augL T + aug1
  map_one' := mat_ext_mulVec fun x => by
    rw [augM_mulVec, Matrix.one_mulVec]; exact Fin.cons_self_tail x
  map_mul' S T := mat_ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, augM_mulVec, augM_mulVec, augM_mulVec]; rfl

theorem augM_sint {q₀ : ℕ} {T : QVec n →ₗ[ℚ] QVec n}
    (h : ∀ j i, T (Pi.single j 1) i ∈ sint q₀) (i j : Fin (n + 1)) :
    ((augL T + aug1 : QMat (n + 1))) i j ∈ sint q₀ := by
  have e : ((augL T + aug1 : QMat (n + 1))) i j = (augL T + aug1).mulVec (Pi.single j 1) i := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [e, augM_mulVec]
  have hs : ∀ k : Fin (n + 1), (Pi.single j 1 : QVec (n + 1)) k ∈ sint q₀ := fun k => by
    rw [Pi.single_apply]; split_ifs
    exacts [(sint q₀).one_mem, (sint q₀).zero_mem]
  cases i using Fin.cases with
  | zero => exact hs 0
  | succ i =>
    rw [Fin.cons_succ]
    cases j using Fin.cases with
    | zero =>
      have : unaug (Pi.single 0 1 : QVec (n + 1)) = 0 := by ext k; simp
      rw [this, map_zero]; exact (sint q₀).zero_mem
    | succ j =>
      have : unaug (Pi.single j.succ 1 : QVec (n + 1)) = Pi.single j 1 := by
        ext k; simp [Pi.single_apply]
      rw [this]; exact h j i

theorem aug_sint {q₀ : ℕ} {x : QVec n} (h : ∀ i, x i ∈ sint q₀) (i : Fin (n + 1)) :
    aug x i ∈ sint q₀ := by
  cases i using Fin.cases with
  | zero => exact (sint q₀).one_mem
  | succ i => exact h i

/-- The form `(c, l)`. -/
def augF (c : ℤ) (l : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons c l

theorem augF_dot (c : ℤ) (l : Fin n → ℤ) (x : QVec n) :
    (fun i => (augF c l i : ℚ)) ⬝ᵥ aug x = c + (fun i => (l i : ℚ)) ⬝ᵥ x := by
  simp [dotProduct, Fin.sum_univ_succ, augF, aug]

theorem augF_prim {m : ℕ} (c : ℤ) {l : Fin n → ℤ} (h : Primitive m l) :
    Primitive m (augF c l) := fun p hp hd => let ⟨i, hi⟩ := h p hp hd; ⟨i.succ, hi⟩

/-- An orbit whose differences span fills the augmented space. -/
theorem span_aug {Γ : Type*} [One Γ] (f : Γ → QVec n)
    (h : Submodule.span ℚ (Set.range fun g => f g - f 1) = ⊤) :
    Submodule.span ℚ (Set.range fun g => aug (f g)) = ⊤ := by
  set S := Submodule.span ℚ (Set.range fun g => aug (f g))
  have h0 : ∀ x, aug0 x ∈ S := fun x => by
    have : (⊤ : Submodule ℚ (QVec n)) ≤ S.comap aug0 := by
      rw [← h, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      have e : aug0 (f g - f 1) = aug (f g) - aug (f 1) := by
        rw [aug_eq, aug_eq (f 1), map_sub]; abel
      change aug0 _ ∈ S
      rw [e]
      exact S.sub_mem (Submodule.subset_span ⟨g, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
    exact this trivial
  rw [eq_top_iff]
  intro y _
  have e : y = y 0 • (aug (f 1) - aug0 (f 1)) + aug0 (unaug y) := by
    rw [aug_eq, add_sub_cancel_right]
    ext i; cases i using Fin.cases <;> simp [aug, aug0]
  rw [e]
  exact S.add_mem (S.smul_mem _ (S.sub_mem (Submodule.subset_span ⟨1, rfl⟩) (h0 _))) (h0 _)

end Aug

/-! ### The augmented representation attached to an action on a lattice -/

namespace Coord

variable {ι : Type*} [Fintype ι] {V : Submodule ℚ (ι → ℚ)} (C : Coord V)

/-- An operator on the ambient space, read in coordinates. -/
def op : ((ι → ℚ) →ₗ[ℚ] (ι → ℚ)) →ₗ[ℚ] (QVec C.n →ₗ[ℚ] QVec C.n) where
  toFun T := C.co ∘ₗ T ∘ₗ C.emb
  map_add' S T := by ext; simp
  map_smul' c T := by ext; simp

theorem op_apply (T : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) (x : QVec C.n) : C.op T x = C.co (T (C.emb x)) :=
  rfl

theorem op_co {T : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)} {y : ι → ℚ} (hy : y ∈ V) :
    C.op T (C.co y) = C.co (T y) := by rw [op_apply, C.emb_co y hy]

variable {q₀ a d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- An action of `⟨Ω⟩` on the lattice of `V`, depending linearly on a representation `ρ`. -/
structure Act (q₀ : ℕ) (ρ : gen Ω →* GL (Fin a) ℚ) where
  T : QMat a →ₗ[ℚ] ((ι → ℚ) →ₗ[ℚ] (ι → ℚ))
  mem : ∀ g, ∀ y ∈ V, T (ρ g) y ∈ V
  one : ∀ y ∈ V, T (ρ 1) y = y
  mul : ∀ g h, ∀ y ∈ V, T (ρ (g * h)) y = T (ρ g) (T (ρ h) y)
  int : ∀ g, ∀ y ∈ V, (∀ i, y i ∈ sint q₀) → ∀ i, T (ρ g) y i ∈ sint q₀

variable {ρ : gen Ω →* GL (Fin a) ℚ}

/-- The augmented representation. -/
def Act.rep (C : Coord V) (R : Act (V := V) q₀ ρ) : gen Ω →* GL (Fin (C.n + 1)) ℚ :=
  MonoidHom.toHomUnits
    { toFun := fun g => augHom (C.op (R.T (ρ g)))
      map_one' := by
        rw [← map_one augHom]; congr 1; refine LinearMap.ext fun x => ?_
        rw [op_apply, R.one _ (C.emb_mem x), C.co_emb]; rfl
      map_mul' := fun g h => by
        rw [← map_mul]; congr 1; refine LinearMap.ext fun x => ?_
        rw [mul_apply_eq_comp, op_apply, op_apply, op_apply, C.emb_co _ (R.mem h _ (C.emb_mem x)),
          R.mul g h _ (C.emb_mem x)] }

variable {C}

theorem Act.act_rep (R : Act (V := V) q₀ ρ) (g : gen Ω) {y : ι → ℚ} (hy : y ∈ V) :
    act ((R.rep C) g) (aug (C.co y)) = aug (C.co (R.T (ρ g) y)) := by
  change (augL _ + aug1).mulVec _ = _
  rw [augM_aug, C.op_co hy]

theorem Act.inGL (R : Act (V := V) q₀ ρ) (hq : 1 ≤ q₀) (g : gen Ω) : InGL q₀ ((R.rep C) g) := by
  have : ∀ g, ∀ i j, (((R.rep C) g : GL (Fin (C.n + 1)) ℚ) : QMat (C.n + 1)) i j ∈ sint q₀ := fun g =>
    augM_sint fun j => C.co_sint hq (R.mem g _ (C.emb_mem _))
      (R.int g _ (C.emb_mem _) fun i => sint_of_den (C.int_single j i))
  exact fun i j => ⟨this g i j, by rw [← map_inv]; exact this g⁻¹ i j⟩

theorem Act.orbit (R : Act (V := V) q₀ ρ) (hv : Valid q₀ Ω) (hc : ConnPerfect ρ.range) {y : ι → ℚ}
    (hy : y ∈ V) (hs : ∀ i, y i ∈ sint q₀)
    (hspan : V ≤ Submodule.span ℚ (Set.range fun g => R.T (ρ g) y - y)) :
    SpanningOrbit q₀ (R.rep C) (aug (C.co y)) := by
  refine ⟨hv, hc.of_aff (augL ∘ₗ C.op ∘ₗ R.T) aug1 fun g => rfl, R.inGL hv.1,
    aug_sint (C.co_sint hv.1 hy hs), ?_⟩
  simp only [R.act_rep _ hy]
  refine span_aug (fun g => C.co (R.T (ρ g) y)) ?_
  simp only [R.one y hy, ← map_sub]
  rw [eq_top_iff]
  intro x _
  have := Submodule.mem_map_of_mem (f := C.co) (hspan (C.emb_mem x))
  rwa [C.co_emb, Submodule.map_span, ← Set.range_comp] at this

/-- The integral form on the augmented space attached to `z ↦ l z - c`. -/
def aform (C : Coord V) (l : (ι → ℚ) →ₗ[ℚ] ℚ) (c : ℤ) : Fin (C.n + 1) → ℤ := augF (-c) (C.form l)

theorem Act.formAt_eq (R : Act (V := V) q₀ ρ) {y : ι → ℚ} (hy : y ∈ V) {l : (ι → ℚ) →ₗ[ℚ] ℚ}
    (hl : ∀ y ∈ V, (∀ i, (y i).den = 1) → (l y).den = 1) (c : ℤ) (g : gen Ω) :
    formAt (R.rep C) (aug (C.co y)) (C.aform l c) g = l (R.T (ρ g) y) - c := by
  rw [formAt, R.act_rep g hy, aform, augF_dot, C.form_spec hl (R.mem g y hy)]
  push_cast; ring

end Coord

end

end Shared
