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

public import ThinPart.GapTheory.MatExp

@[expose] public section

set_option linter.all false

/-!
# Families of symmetric matrices generating a perfect Lie algebra

Let `A : ι → Matrix n n ℝ` be symmetric matrices, each a combination of triple brackets
`[[A a, A b], A c]`.  This holds for a basis of the symmetric part of a semisimple Lie algebra
of matrices, stable under transposition, without compact ideals.  Then the space splits into
the common kernel `fixA A` and the sum of the ranges `movA A`, and finitely many exponentials
`exp (t A i)` have no common eigenline in `movA A`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix NormedSpace Submodule Set

/-- The commutator of two elements of a ring. -/
def brk {R : Type*} [Ring R] (X Y : R) : R := X * Y - Y * X

section Spans

variable {R ι : Type*} [Ring R] [Algebra ℝ R]

/-- The span of the brackets of members of the family. -/
def brkSpan (A : ι → R) : Submodule ℝ R := span ℝ (range fun p : ι × ι => brk (A p.1) (A p.2))

/-- The span of the triple brackets of members of the family. -/
def brk3Span (A : ι → R) : Submodule ℝ R :=
  span ℝ (range fun p : ι × ι × ι => brk (brk (A p.1) (A p.2.1)) (A p.2.2))

/-- The span of the family and its brackets. -/
def lieSpan (A : ι → R) : Submodule ℝ R := span ℝ (range A) ⊔ brkSpan A

/-- Every member is a combination of triple brackets. -/
def Generated3 (A : ι → R) : Prop := ∀ i, A i ∈ brk3Span A

theorem mem_lieSpan (A : ι → R) (i : ι) : A i ∈ lieSpan A :=
  mem_sup_left (subset_span ⟨i, rfl⟩)

theorem brk_mem_lieSpan (A : ι → R) (i j : ι) : brk (A i) (A j) ∈ lieSpan A :=
  mem_sup_right (subset_span ⟨(i, j), rfl⟩)

theorem lieSpan_induction {A : ι → R} {p : R → Prop} {X : R} (hX : X ∈ lieSpan A)
    (h1 : ∀ i, p (A i)) (h2 : ∀ i j, p (brk (A i) (A j))) (h0 : p 0)
    (hadd : ∀ X Y, p X → p Y → p (X + Y)) (hsmul : ∀ (c : ℝ) X, p X → p (c • X)) : p X := by
  rw [lieSpan, brkSpan, ← span_union] at hX
  induction hX using span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    exacts [h1 i, h2 i j]
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem brk_mem_brkSpan {A : ι → R} {X Y : R} (hX : X ∈ span ℝ (range A))
    (hY : Y ∈ span ℝ (range A)) : brk X Y ∈ brkSpan A := by
  induction hX using span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hY using span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact subset_span ⟨(i, j), rfl⟩
    | zero => simp [brk]
    | add y z _ _ h1 h2 =>
      convert add_mem h1 h2 using 1; simp only [brk]; noncomm_ring
    | smul c y _ h1 =>
      convert smul_mem _ c h1 using 1; simp [brk, smul_sub]
  | zero => simp [brk]
  | add x z _ _ h1 h2 =>
    convert add_mem h1 h2 using 1; simp only [brk]; noncomm_ring
  | smul c x _ h1 =>
    convert smul_mem _ c h1 using 1; simp [brk, smul_sub]

theorem brk_mem_lieSpan' {A : ι → R} {X Y : R} (hX : X ∈ span ℝ (range A))
    (hY : Y ∈ span ℝ (range A)) : brk X Y ∈ lieSpan A :=
  mem_sup_right (brk_mem_brkSpan hX hY)

theorem brk_mem_brk3Span {A : ι → R} {X Y : R} (hX : X ∈ brkSpan A)
    (hY : Y ∈ span ℝ (range A)) : brk X Y ∈ brk3Span A := by
  induction hX using span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    induction hY using span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact subset_span ⟨(i, j, k), rfl⟩
    | zero => simp [brk]
    | add y z _ _ h1 h2 =>
      convert add_mem h1 h2 using 1; simp only [brk]; noncomm_ring
    | smul c y _ h1 =>
      convert smul_mem _ c h1 using 1; simp [brk, smul_sub]
  | zero => simp [brk]
  | add x z _ _ h1 h2 =>
    convert add_mem h1 h2 using 1; simp only [brk]; noncomm_ring
  | smul c x _ h1 =>
    convert smul_mem _ c h1 using 1; simp [brk, smul_sub]

/-- A linear map intertwining brackets maps `lieSpan` into `lieSpan` once it does so on the
family. -/
theorem map_mem_lieSpan_of {R' ι' : Type*} [Ring R'] [Algebra ℝ R'] (D : R →ₗ[ℝ] R')
    {A : ι → R} {B : ι' → R'} (hD : ∀ X Y, D (brk X Y) = brk (D X) (D Y))
    (h : ∀ i, D (A i) ∈ span ℝ (range B)) {X : R} (hX : X ∈ lieSpan A) : D X ∈ lieSpan B :=
  lieSpan_induction hX (p := fun X => D X ∈ lieSpan B)
    (fun i => mem_sup_left (h i))
    (fun i j => by rw [hD]; exact brk_mem_lieSpan' (h i) (h j))
    (by rw [map_zero]; exact zero_mem _) (fun X Y hX hY => by rw [map_add]; exact add_mem hX hY)
    (fun c X hX => by rw [map_smul]; exact smul_mem _ c hX)

variable {R' : Type*} [Ring R'] [Algebra ℝ R'] (D : R →ₗ[ℝ] R')
  (hD : ∀ X Y, D (brk X Y) = brk (D X) (D Y))
include hD

theorem map_mem_lieSpan {A : ι → R} {X : R} (hX : X ∈ lieSpan A) :
    D X ∈ lieSpan fun i => D (A i) :=
  lieSpan_induction hX (p := fun X => D X ∈ lieSpan fun i => D (A i))
    (fun i => mem_lieSpan (fun i => D (A i)) i)
    (fun i j => by rw [hD]; exact brk_mem_lieSpan (fun i => D (A i)) i j)
    (by rw [map_zero]; exact zero_mem _) (fun X Y hX hY => by rw [map_add]; exact add_mem hX hY)
    (fun c X hX => by rw [map_smul]; exact smul_mem _ c hX)

theorem Generated3.map {A : ι → R} (h : Generated3 A) : Generated3 fun i => D (A i) := by
  intro i
  have : brk3Span A ≤ (brk3Span fun i => D (A i)).comap D := by
    rw [brk3Span, span_le]
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    change D (brk (brk (A a) (A b)) (A c)) ∈ brk3Span fun i => D (A i)
    rw [hD, hD]; exact subset_span ⟨(a, b, c), rfl⟩
  exact this (h i)

end Spans

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- The common kernel. -/
def fixA (A : ι → Matrix n n ℝ) : Submodule ℝ (n → ℝ) := ⨅ i, LinearMap.ker (A i).mulVecLin

/-- The sum of the ranges. -/
def movA (A : ι → Matrix n n ℝ) : Submodule ℝ (n → ℝ) := ⨆ i, LinearMap.range (A i).mulVecLin

variable {A : ι → Matrix n n ℝ}

theorem mem_fixA {u : n → ℝ} : u ∈ fixA A ↔ ∀ i, A i *ᵥ u = 0 := by
  simp [fixA, mem_iInf]

theorem mulVec_mem_movA (i : ι) (u : n → ℝ) : A i *ᵥ u ∈ movA A :=
  mem_iSup_of_mem i ⟨u, rfl⟩

theorem lieSpan_fix {X : Matrix n n ℝ} (hX : X ∈ lieSpan A) {u : n → ℝ} (hu : u ∈ fixA A) :
    X *ᵥ u = 0 := by
  rw [mem_fixA] at hu
  refine lieSpan_induction hX (p := fun X => X *ᵥ u = 0) hu (fun i j => ?_) (by simp)
    (fun X Y hX hY => by simp [add_mulVec, hX, hY]) (fun c X hX => by simp [smul_mulVec, hX])
  simp [brk, sub_mulVec, ← mulVec_mulVec, hu]

theorem lieSpan_mov {X : Matrix n n ℝ} (hX : X ∈ lieSpan A) (u : n → ℝ) : X *ᵥ u ∈ movA A := by
  refine lieSpan_induction hX (p := fun X => X *ᵥ u ∈ movA A) (fun i => mulVec_mem_movA i u)
    (fun i j => ?_) (by simp) (fun X Y hX hY => by rw [add_mulVec]; exact add_mem hX hY)
    (fun c X hX => by rw [smul_mulVec]; exact smul_mem _ c hX)
  rw [brk, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (mulVec_mem_movA i _) (mulVec_mem_movA j _)

theorem dot_mulVec_symm {M : Matrix n n ℝ} (hM : Mᵀ = M) (u v : n → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]

theorem dot_mov_fix (hA : ∀ i, (A i)ᵀ = A i) {w f : n → ℝ} (hw : w ∈ movA A)
    (hf : f ∈ fixA A) : w ⬝ᵥ f = 0 := by
  refine iSup_induction _ (motive := fun w => w ⬝ᵥ f = 0) hw ?_ (by simp)
    (fun x y hx hy => by simp [add_dotProduct, hx, hy])
  rintro i _ ⟨v, rfl⟩
  rw [mulVecLin_apply, dot_mulVec_symm (hA i), mem_fixA.1 hf i, dotProduct_zero]

theorem eq_zero_of_mov_fix (hA : ∀ i, (A i)ᵀ = A i) {w : n → ℝ} (hw : w ∈ movA A)
    (hf : w ∈ fixA A) : w = 0 := nsq_eq_zero.1 (dot_mov_fix hA hw hf)

theorem isCompl_mov_fix (hA : ∀ i, (A i)ᵀ = A i) : IsCompl (movA A) (fixA A) := by
  let L : (n → ℝ) →ₗ[ℝ] (n → ℝ) := ∑ i, (A i * A i).mulVecLin
  have hL : ∀ u, L u = ∑ i, A i *ᵥ (A i *ᵥ u) := fun u => by
    simp [L, LinearMap.sum_apply, mulVec_mulVec]
  have hker : LinearMap.ker L ≤ fixA A := fun u hu => by
    rw [LinearMap.mem_ker] at hu
    have h : ∑ i, nsq (A i *ᵥ u) = 0 := by
      have : u ⬝ᵥ L u = 0 := by rw [hu, dotProduct_zero]
      rw [hL, dotProduct_sum] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => (dot_mulVec_symm (hA i) _ _).symm ▸ rfl
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => nsq_nonneg _] at h
    exact mem_fixA.2 fun i => nsq_eq_zero.1 (h i (Finset.mem_univ i))
  have hran : LinearMap.range L ≤ movA A := by
    rintro _ ⟨u, rfl⟩
    rw [hL]; exact sum_mem fun i _ => mulVec_mem_movA i _
  have hdisj : Disjoint (movA A) (fixA A) :=
    disjoint_def.2 fun w hw hf => eq_zero_of_mov_fix hA hw hf
  refine ⟨hdisj, codisjoint_iff.2 (eq_top_of_finrank_eq ?_)⟩
  have h1 := finrank_sup_add_finrank_inf_eq (movA A) (fixA A)
  rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 := finrank_mono hker
  have h4 := finrank_mono hran
  have h5 := finrank_le (movA A ⊔ fixA A)
  omega

/-- `X` preserves the subspace `W`. -/
def Pres (X : Matrix n n ℝ) (W : Submodule ℝ (n → ℝ)) : Prop := ∀ v ∈ W, X *ᵥ v ∈ W

/-- The matrices preserving `W`. -/
def presSub (W : Submodule ℝ (n → ℝ)) : Submodule ℝ (Matrix n n ℝ) where
  carrier := {X | Pres X W}
  add_mem' ha hb v hv := by rw [add_mulVec]; exact add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := by simp
  smul_mem' c X h v hv := by rw [smul_mulVec]; exact smul_mem _ c (h v hv)

theorem Pres.mul {X Y : Matrix n n ℝ} {W : Submodule ℝ (n → ℝ)} (hX : Pres X W)
    (hY : Pres Y W) : Pres (X * Y) W := fun v hv => by
  rw [← mulVec_mulVec]; exact hX _ (hY v hv)

theorem Pres.brk {X Y : Matrix n n ℝ} {W : Submodule ℝ (n → ℝ)} (hX : Pres X W)
    (hY : Pres Y W) : Pres (brk X Y) W :=
  (presSub W).sub_mem (hX.mul hY) (hY.mul hX)

theorem pres_of_mem_lieSpan {W : Submodule ℝ (n → ℝ)} (h : ∀ i, Pres (A i) W)
    {X : Matrix n n ℝ} (hX : X ∈ lieSpan A) : Pres X W :=
  lieSpan_induction hX (p := fun X => Pres X W) h (fun i j => (h i).brk (h j))
    (presSub W).zero_mem (fun _ _ => (presSub W).add_mem) (fun c _ => (presSub W).smul_mem c)

theorem lieSpan_pres_mov : ∀ {X : Matrix n n ℝ}, X ∈ lieSpan A → Pres X (movA A) :=
  fun hX u _ => lieSpan_mov hX u

theorem lieSpan_pres_fix : ∀ {X : Matrix n n ℝ}, X ∈ lieSpan A → Pres X (fixA A) :=
  fun hX u hu => by rw [lieSpan_fix hX hu]; exact zero_mem _

/-- Matrices intertwining the family with `lieSpan` preserve `movA`. -/
theorem pres_mov_of_conj {M : Matrix n n ℝ}
    (h : ∀ i, ∃ X ∈ lieSpan A, M * A i = X * M) : Pres M (movA A) := by
  intro u hu
  refine iSup_induction _ (motive := fun u => M *ᵥ u ∈ movA A) hu ?_ (by simp)
    (fun x y hx hy => by rw [mulVec_add]; exact add_mem hx hy)
  rintro i _ ⟨v, rfl⟩
  obtain ⟨X, hX, e⟩ := h i
  rw [mulVecLin_apply, mulVec_mulVec, e, ← mulVec_mulVec]; exact lieSpan_mov hX _

theorem pres_fix_of_conj {M : Matrix n n ℝ}
    (h : ∀ i, ∃ X ∈ lieSpan A, A i * M = M * X) : Pres M (fixA A) := by
  intro u hu
  refine mem_fixA.2 fun i => ?_
  obtain ⟨X, hX, e⟩ := h i
  rw [mulVec_mulVec, e, ← mulVec_mulVec, lieSpan_fix hX hu, mulVec_zero]


open Classical in
/-- The component in `movA A` along `fixA A`. -/
noncomputable def movPart (A : ι → Matrix n n ℝ) (v : n → ℝ) : n → ℝ :=
  if h : IsCompl (movA A) (fixA A) then (movA A).projection (fixA A) h v else 0

variable (hA : ∀ i, (A i)ᵀ = A i)
include hA

theorem movPart_mem (v : n → ℝ) : movPart A v ∈ movA A := by
  rw [movPart, dite_eq_left (isCompl_mov_fix hA)]; exact projection_apply_mem _ v

theorem sub_movPart_mem (v : n → ℝ) : v - movPart A v ∈ fixA A := by
  rw [movPart, dite_eq_left (isCompl_mov_fix hA)]; exact sub_projection_mem _ v

theorem movPart_eq {v w : n → ℝ} (hw : w ∈ movA A) (hf : v - w ∈ fixA A) : movPart A v = w := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mov_fix hA (sub_mem (movPart_mem hA v) hw) ?_
  have := sub_mem hf (sub_movPart_mem hA v)
  rwa [sub_sub_sub_cancel_left] at this

theorem movPart_smul (c : ℝ) (v : n → ℝ) : movPart A (c • v) = c • movPart A v :=
  movPart_eq hA (smul_mem _ c (movPart_mem hA v))
    (by rw [← smul_sub]; exact smul_mem _ c (sub_movPart_mem hA v))

theorem mem_fixA_of_movPart_eq_zero {v : n → ℝ} (h : movPart A v = 0) : v ∈ fixA A := by
  simpa [h] using sub_movPart_mem hA v

/-- Matrices `M` such that `M - 1` kills `fixA A` and maps into `movA A`. -/
def Adapted (A : ι → Matrix n n ℝ) (M : Matrix n n ℝ) : Prop :=
  (∀ u ∈ fixA A, M *ᵥ u = u) ∧ ∀ u, M *ᵥ u - u ∈ movA A

omit hA in
theorem adapted_mexp {X : Matrix n n ℝ} (hX : X ∈ lieSpan A) : Adapted A (exp X) :=
  ⟨fun u hu => mexp_mulVec_of_eq_zero (lieSpan_fix hX hu), mexp_mulVec_sub_mem (lieSpan_mov hX)⟩

omit hA in
theorem Adapted.one : Adapted A 1 := ⟨fun u _ => one_mulVec u, fun u => by simp⟩

omit hA in
theorem Adapted.mul {M N : Matrix n n ℝ} (hM : Adapted A M) (hN : Adapted A N) :
    Adapted A (M * N) := by
  refine ⟨fun u hu => by rw [← mulVec_mulVec, hN.1 u hu, hM.1 u hu], fun u => ?_⟩
  rw [← mulVec_mulVec]
  simpa using add_mem (hM.2 (N *ᵥ u)) (hN.2 u)

omit hA in
theorem Adapted.mov {M : Matrix n n ℝ} (hM : Adapted A M) {u : n → ℝ} (hu : u ∈ movA A) :
    M *ᵥ u ∈ movA A := by simpa using add_mem (hM.2 u) hu

theorem Adapted.movPart {M : Matrix n n ℝ} (hM : Adapted A M) (v : n → ℝ) :
    movPart A (M *ᵥ v) = M *ᵥ movPart A v := by
  refine movPart_eq hA (hM.mov (movPart_mem hA v)) ?_
  rw [← mulVec_sub, hM.1 _ (sub_movPart_mem hA v)]; exact sub_movPart_mem hA v

theorem movPart_mulVec {M : Matrix n n ℝ} (hm : Pres M (movA A)) (hf : Pres M (fixA A))
    (v : n → ℝ) : movPart A (M *ᵥ v) = M *ᵥ movPart A v :=
  movPart_eq hA (hm _ (movPart_mem hA v)) (by rw [← mulVec_sub]; exact hf _ (sub_movPart_mem hA v))

omit hA in
/-- A common eigenvector is killed. -/
theorem mem_fixA_of_par (hgen : Generated3 A) {u : n → ℝ} (h : ∀ i, Par (A i *ᵥ u) u) :
    u ∈ fixA A := by
  choose c hc using h
  have h2 : ∀ i j, brk (A i) (A j) *ᵥ u = 0 := fun i j => by
    simp only [brk, sub_mulVec, ← mulVec_mulVec, hc, mulVec_smul, smul_smul, mul_comm (c i),
      sub_self]
  refine mem_fixA.2 fun i => ?_
  have : brk3Span A ≤ LinearMap.ker (evAt u) := by
    rw [brk3Span, span_le]
    rintro _ ⟨⟨a, b, d⟩, rfl⟩
    change brk (brk (A a) (A b)) (A d) *ᵥ u = 0
    rw [brk, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, mulVec_smul, h2]; simp
  exact this (hgen i)

theorem dot_mexp_pair (i : ι) (t : ℝ) (u : n → ℝ) :
    (exp (t • A i) *ᵥ u) ⬝ᵥ (exp (-(t • A i)) *ᵥ u) = nsq u := by
  rw [dot_mulVec_symm (by rw [← Matrix.exp_transpose, transpose_smul, hA]), mulVec_mulVec,
    mexp_add_neg, one_mulVec]; rfl

/-- Finitely many exponentials detect every nonzero vector of `movA A`. -/
theorem exists_finite_detect (hgen : Generated3 A) :
    ∃ F : Finset (ι × ℝ), ∀ u ∈ movA A, u ≠ 0 →
      ∃ p ∈ F, ¬ Par (exp (p.2 • A p.1) *ᵥ u) (exp (-(p.2 • A p.1)) *ᵥ u) := by
  let C : ι × ℝ → Set (n → ℝ) := fun p =>
    {u | nsq (exp (p.2 • A p.1) *ᵥ u) * nsq (exp (-(p.2 • A p.1)) *ᵥ u) ≤ 1}
  have hC : ∀ p, IsClosed (C p) := fun p => isClosed_le
    ((continuous_nsq.comp (continuous_const.matrix_mulVec continuous_id)).mul
      (continuous_nsq.comp (continuous_const.matrix_mulVec continuous_id))) continuous_const
  have hdot : ∀ (p : ι × ℝ), ∀ u ∈ usph (movA A),
      (exp (p.2 • A p.1) *ᵥ u) ⬝ᵥ (exp (-(p.2 • A p.1)) *ᵥ u) = 1 := fun p u hu => by
    rw [dot_mexp_pair hA, hu.2]
  have hne : ∀ u ∈ usph (movA A), u ≠ 0 := fun u hu e => by
    have := hu.2; rw [e] at this; simp [nsq] at this
  have hdisj : Disjoint (usph (movA A)) (⋂ p, C p) := by
    rw [Set.disjoint_left]
    intro u hu hall
    refine hne u hu (eq_zero_of_mov_fix hA hu.1 (mem_fixA_of_par hgen fun i => ?_))
    refine par_of_mexp fun t => ?_
    obtain ⟨c, hc⟩ := par_of_nsq_mul (hdot (i, t / 2) u hu) (mem_iInter.1 hall (i, t / 2))
    refine ⟨c, ?_⟩
    have := congrArg (exp ((t / 2) • A i) *ᵥ ·) hc
    simp only [mulVec_mulVec, mexp_add_neg, one_mulVec, mulVec_smul] at this
    rwa [← mexp_two_smul, mul_div_cancel₀ _ two_ne_zero] at this
  obtain ⟨F, hF⟩ := (isCompact_usph (movA A)).elim_finite_subfamily_closed C hC hdisj
  refine ⟨F, fun u hu hu0 => ?_⟩
  obtain ⟨c, hc0, hcu⟩ := exists_smul_mem_usph hu hu0
  have := Set.disjoint_left.1 hF hcu
  simp only [mem_iInter₂, not_forall] at this
  obtain ⟨p, hp, hpu⟩ := this
  refine ⟨p, hp, fun ⟨d, hd⟩ => hpu (nsq_mul_le_of_par (hdot p _ hcu) ⟨d, ?_⟩)⟩
  rw [mulVec_smul, mulVec_smul, hd, smul_comm]

end GapTheory
