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

public import ThinPart.LieArith.Frames
public import ThinPart.LieArith.Kummer

@[expose] public section

set_option linter.all false

/-!
# Uniform control of lifts

Let `O` be a set of integral matrices over a number field `k` whose span over the algebraic
closure `F` is completely reducible, and let `T` be a set of invertible matrices in that
span, of determinant one on every irreducible summand, conjugating `O` into integral
matrices. Then all entries of elements of `T` have bounded denominators and lie in a fixed
finitely generated extension of `k`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix Submodule

noncomputable section

variable {k : Type} [Field k] {m : ℕ}

/-- Extension of scalars for matrices. -/
abbrev up (A : Matrix (Fin m) (Fin m) k) : Matrix (Fin m) (Fin m) (AlgebraicClosure k) :=
  A.map (algebraMap k _)

theorem isAlgebraic_rat [NumberField k] : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) :=
  Algebra.IsAlgebraic.trans ℚ k _

/-- `φ` takes values of bounded denominator in a fixed finitely generated extension. -/
def Ctrl {X : Type} (T : Set X) (φ : X → AlgebraicClosure k) : Prop :=
  ∃ (C : Finset (AlgebraicClosure k)) (d : ℕ), 0 < d ∧ ∀ x ∈ T, Den d (φ x) ∧
    ∀ E : IntermediateField k (AlgebraicClosure k), (C : Set (AlgebraicClosure k)) ⊆ (E : Set (AlgebraicClosure k)) → φ x ∈ E

namespace Ctrl

variable {X : Type} {T : Set X} {φ ψ : X → AlgebraicClosure k}

theorem const (h : ∀ x ∈ T, ∃ a : k, IsIntegral ℤ a ∧ φ x = algebraMap k _ a) : Ctrl T φ :=
  ⟨∅, 1, one_pos, fun x hx => by
    obtain ⟨a, ha, e⟩ := h x hx
    rw [e]; exact ⟨den_one_iff.2 ha.algebraMap, fun E _ => E.algebraMap_mem a⟩⟩

theorem zero : Ctrl T fun _ => (0 : AlgebraicClosure k) :=
  const fun _ _ => ⟨0, isIntegral_zero, (map_zero _).symm⟩

theorem add (h : Ctrl T φ) (h' : Ctrl T ψ) : Ctrl T fun x => φ x + ψ x := by
  classical
  obtain ⟨C, d, hd, h⟩ := h
  obtain ⟨C', d', hd', h'⟩ := h'
  refine ⟨C ∪ C', d * d', by positivity, fun x hx => ⟨?_, fun E hE => ?_⟩⟩
  · exact ((h x hx).1.of_dvd (dvd_mul_right _ _)).add ((h' x hx).1.of_dvd (dvd_mul_left _ _))
  · rw [coe_union, Set.union_subset_iff] at hE
    exact add_mem ((h x hx).2 E hE.1) ((h' x hx).2 E hE.2)

theorem mul [NumberField k] (h : Ctrl T φ) (a : AlgebraicClosure k) :
    Ctrl T fun x => a * φ x := by
  classical
  have := isAlgebraic_rat (k := k)
  obtain ⟨C, d, hd, h⟩ := h
  obtain ⟨e, he, ha⟩ := exists_den {a}
  exact ⟨insert a C, e * d, by positivity, fun x hx => ⟨(ha a (by simp)).mul (h x hx).1,
    fun E hE => mul_mem (hE (by simp)) ((h x hx).2 E fun y hy => hE (mem_insert_of_mem hy))⟩⟩

theorem sum {ι : Type*} (s : Finset ι) {φ : ι → X → AlgebraicClosure k}
    (h : ∀ i, Ctrl T (φ i)) : Ctrl T fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih => simpa [sum_insert hi] using (h i).add ih

theorem congr (h : Ctrl T φ) (e : ∀ x ∈ T, φ x = ψ x) : Ctrl T ψ := by
  obtain ⟨C, d, hd, h⟩ := h
  exact ⟨C, d, hd, fun x hx => e x hx ▸ h x hx⟩

/-- Simultaneous control of a finite family. -/
theorem family {ι : Type*} [Fintype ι] {φ : ι → X → AlgebraicClosure k}
    (h : ∀ i, Ctrl T (φ i)) :
    ∃ (C : Finset (AlgebraicClosure k)) (d : ℕ), 0 < d ∧ ∀ i, ∀ x ∈ T, Den d (φ i x) ∧
      ∀ E : IntermediateField k (AlgebraicClosure k), (C : Set (AlgebraicClosure k)) ⊆ (E : Set (AlgebraicClosure k)) → φ i x ∈ E := by
  classical
  choose C d hd h using h
  refine ⟨univ.biUnion C, ∏ i, d i, prod_pos fun i _ => hd i, fun i x hx =>
    ⟨(h i x hx).1.of_dvd (dvd_prod_of_mem d (mem_univ i)), fun E hE => (h i x hx).2 E
      fun y hy => hE (mem_biUnion.2 ⟨i, mem_univ i, hy⟩)⟩⟩

end Ctrl

/-- All entries are controlled. -/
def MCtrl {X a b : Type} (T : Set X) (φ : X → Matrix a b (AlgebraicClosure k)) : Prop :=
  ∀ i j, Ctrl T fun x => φ x i j

section MCtrl

variable [NumberField k] {X a b c : Type} {T : Set X}

theorem MCtrl.mul_left [Fintype b] {φ : X → Matrix b c (AlgebraicClosure k)} (h : MCtrl T φ)
    (A : Matrix a b (AlgebraicClosure k)) : MCtrl T fun x => A * φ x := fun i j =>
  Ctrl.sum univ fun l => (h l j).mul (A i l)

theorem MCtrl.mul_right [Fintype b] {φ : X → Matrix a b (AlgebraicClosure k)} (h : MCtrl T φ)
    (A : Matrix b c (AlgebraicClosure k)) : MCtrl T fun x => φ x * A := fun i j =>
  (Ctrl.sum univ fun l => (h i l).mul (A l j)).congr fun x _ =>
    sum_congr rfl fun l _ => mul_comm _ _

end MCtrl

/-- Conjugation. -/
def cnj {F : Type} [Field F] (u : (Matrix (Fin m) (Fin m) F)ˣ) (A : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin m) (Fin m) F := u * A * (u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ)

/-- `u` conjugates `O` into integral matrices. -/
def ConjInt (O : Set (Matrix (Fin m) (Fin m) k))
    (u : (Matrix (Fin m) (Fin m) (AlgebraicClosure k))ˣ) : Prop :=
  ∀ W ∈ O, ∃ W' : Matrix (Fin m) (Fin m) k, (∀ i j, IsIntegral ℤ (W' i j)) ∧ cnj u (up W) = up W'

/-- The span of `O` over the algebraic closure. -/
abbrev envF (O : Set (Matrix (Fin m) (Fin m) k)) :
    Submodule (AlgebraicClosure k) (Matrix (Fin m) (Fin m) (AlgebraicClosure k)) :=
  span _ (up '' O)

variable [NumberField k] {O : Set (Matrix (Fin m) (Fin m) k)}
  {T : Set (Matrix (Fin m) (Fin m) (AlgebraicClosure k))ˣ}

theorem mctrl_cnj (hT : ∀ u ∈ T, ConjInt O u) {Y : Matrix (Fin m) (Fin m) (AlgebraicClosure k)}
    (hY : Y ∈ envF O) : MCtrl T fun u => cnj u Y := by
  induction hY using span_induction with
  | mem Y hY =>
    obtain ⟨W, hW, rfl⟩ := hY
    exact fun i j => Ctrl.const fun u hu =>
      let ⟨W', h1, h2⟩ := hT u hu W hW; ⟨W' i j, h1 i j, congrFun (congrFun h2 i) j⟩
  | zero => exact fun i j => Ctrl.zero.congr fun u _ => by simp [cnj]
  | add Y Z _ _ h1 h2 =>
    exact fun i j => ((h1 i j).add (h2 i j)).congr fun u _ => by
      simp [cnj, Matrix.mul_add, Matrix.add_mul]
  | smul a Y _ h => exact fun i j => ((h i j).mul a).congr fun u _ => by simp [cnj]

/-- The index set of products of entries. -/
abbrev PIdx {q : ℕ} (f : Fin q → Frame (AlgebraicClosure k) m) : Type :=
  Σ i : Fin q, (Fin (f i).r × Fin (f i).r) × (Fin (f i).r × Fin (f i).r)

theorem blk_mul_single_mul {F : Type} [Field F] {r : ℕ} (M M' : Matrix (Fin r) (Fin r) F)
    (a b c e : Fin r) : (M * single b c (1 : F) * M') a e = M a b * M' c e := by
  simp [Matrix.mul_apply, single_apply, ite_and]

abbrev MF (k : Type) [Field k] (m : ℕ) := Matrix (Fin m) (Fin m) (AlgebraicClosure k)
abbrev GLF (k : Type) [Field k] (m : ℕ) := (MF k m)ˣ

/-- **Uniform control of lifts.** -/
theorem exists_ctrl_lifts {q : ℕ} {f : Fin q → Frame (AlgebraicClosure k) m}
    (hf : ∑ i, (f i).pr = 1) (hpres : ∀ i, ∀ Y ∈ envF O, (f i).Pres Y)
    (hsurj : ∀ i M, ∃ Y ∈ envF O, (f i).blk Y = M)
    (hT : ∀ u ∈ T, ConjInt O u ∧ (u : MF k m) ∈ envF O ∧
      ((u⁻¹ : GLF k m) : MF k m) ∈ envF O ∧
      ∀ i, ((f i).blk u).det = 1) :
    ∃ (C : Set (AlgebraicClosure k)) (d : ℕ), C.Finite ∧ 0 < d ∧ ∀ u ∈ T, ∀ a b,
      (u : MF k m) a b ∈ IntermediateField.adjoin k C ∧
        Den d ((u : MF k m) a b) := by
  classical
  have := isAlgebraic_rat (k := k)
  choose Y hY hYe using fun (i : Fin q) (b c : Fin (f i).r) => hsurj i (single b c 1)
  have hblk : ∀ u ∈ T, ∀ i b c a e,
      (f i).blk (cnj u (Y i b c)) a e = (f i).blk u a b * (f i).blk (u⁻¹).1 c e := by
    intro u hu i b c a e
    obtain ⟨-, h1, h2, -⟩ := hT u hu
    rw [cnj, (hpres i _ h2).blk_mul', (hpres i _ h1).blk_mul, hYe, blk_mul_single_mul]
  obtain ⟨C, d, hd, hC⟩ := Ctrl.family (T := T) (ι := PIdx f)
    (φ := fun p u => (f p.1).blk (cnj u (Y p.1 p.2.1.2 p.2.2.1)) p.2.1.1 p.2.2.2) fun p =>
      ((mctrl_cnj (fun u hu => (hT u hu).1) (hY p.1 _ _)).mul_left (f p.1).V).mul_right
        (f p.1).U _ _
  -- entries of the frames
  let C0 : Set (AlgebraicClosure k) := C ∪ ⋃ i, (Set.range fun p : Fin m × Fin (f i).r =>
    (f i).U p.1 p.2) ∪ Set.range fun p : Fin (f i).r × Fin m => (f i).V p.1 p.2
  have hC0 : C0.Finite := C.finite_toSet.union (Set.finite_iUnion fun i =>
    (Set.finite_range _).union (Set.finite_range _))
  let E := IntermediateField.adjoin k C0
  have : Finite C0 := hC0
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    Algebra.IsIntegral.isIntegral x
  have : NumberField E := NumberField.of_module_finite k E
  have hmemE : ∀ x ∈ E, x ∈ (algebraMap E (AlgebraicClosure k)).range := fun x hx =>
    ⟨⟨x, hx⟩, rfl⟩
  have hP : ∀ u ∈ T, ∀ i, ProjInt E d ((f i).blk u) ((f i).blk (u⁻¹).1) := by
    intro u hu i
    obtain ⟨-, h1, -, h3⟩ := hT u hu
    refine ⟨by rw [← (hpres i _ h1).blk_mul, Units.mul_inv, Frame.blk_one], h3 i,
      fun a b c e => ?_⟩
    have := hC ⟨i, (a, b), (c, e)⟩ u hu
    simp only [hblk u hu] at this
    exact ⟨hmemE _ (this.2 E fun x hx => IntermediateField.subset_adjoin k C0 (.inl hx)),
      this.1⟩
  choose R hR hRx using fun i => exists_finite_roots (E := E) (F := AlgebraicClosure k)
    (f i).pos (pow_pos hd (f i).r)
  -- denominators of the frames
  obtain ⟨d1, hd1, h1⟩ := exists_den_fintype fun p : (Σ i, Fin m × Fin (f i).r) =>
    (f p.1).U p.2.1 p.2.2
  obtain ⟨d2, hd2, h2⟩ := exists_den_fintype fun p : (Σ i, Fin (f i).r × Fin m) =>
    (f p.1).V p.2.1 p.2.2
  let d3 := ∏ i, d ^ (f i).r
  have hd3 : 0 < d3 := prod_pos fun i _ => pow_pos hd _
  let E' := IntermediateField.adjoin k (C0 ∪ ⋃ i, R i)
  have hE' : ∀ x ∈ E, x ∈ E' := fun x hx =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left hx
  have hU : ∀ i a b, (f i).U a b ∈ E' := fun i a b => hE' _ (IntermediateField.subset_adjoin
    k C0 (.inr (Set.mem_iUnion.2 ⟨i, .inl ⟨(a, b), rfl⟩⟩)))
  have hV : ∀ i a b, (f i).V a b ∈ E' := fun i a b => hE' _ (IntermediateField.subset_adjoin
    k C0 (.inr (Set.mem_iUnion.2 ⟨i, .inr ⟨(a, b), rfl⟩⟩)))
  refine ⟨C0 ∪ ⋃ i, R i, d1 * d3 * d2, hC0.union (Set.finite_iUnion hR), by positivity,
    fun u hu a b => ?_⟩
  have hM : ∀ i s t, (f i).blk u s t ∈ E' ∧ Den d3 ((f i).blk u s t) := fun i s t => by
    refine ⟨?_, (Den.of_pow (f i).pos ((hP u hu i).pow s t).2).of_dvd
      (dvd_prod_of_mem (fun i => d ^ (f i).r) (mem_univ i))⟩
    obtain ⟨x, hx, hrat⟩ := (hP u hu i).exists_root (f i).pos
    obtain ⟨y, hy, β, e⟩ := hRx i x hx
    obtain ⟨γ, e'⟩ := hrat s t
    rw [← div_mul_cancel₀ ((f i).blk u s t) hx.choose_spec.2.1, ← e', e]
    exact mul_mem (hE' _ γ.2) (mul_mem (hE' _ β.2) (IntermediateField.subset_adjoin k _
      (.inr (Set.mem_iUnion.2 ⟨i, hy⟩))))
  rw [eq_sum_frames hf fun i => hpres i _ (hT u hu).2.1, Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  exact ⟨sum_mem fun i _ => sum_mem fun t _ => mul_mem (sum_mem fun s _ =>
      mul_mem (hU i a s) (hM i s t).1) (hV i t b),
    Den.sum _ fun i _ => Den.sum _ fun t _ => (Den.sum _ fun s _ =>
      (h1 ⟨i, a, s⟩).mul (hM i s t).2).mul (h2 ⟨i, t, b⟩)⟩

end

end LieArith
