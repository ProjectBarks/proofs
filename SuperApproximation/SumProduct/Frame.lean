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

public import SuperApproximation.SumProduct.Val

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix

attribute [local simp] dotProduct_sum sum_dotProduct

/-! # Frames: partial integral bases adapted to a list of vectors -/

section Gram
variable {R : Type*} [CommRing R] {k r : ℕ}

/-- The Gram matrix of forms `C` and vectors `Y`; vectors index rows. -/
def gram (C Y : Fin r → Fin k → R) : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => C j ⬝ᵥ Y i

/-- The determinant of the Gram matrix. -/
def vol (C Y : Fin r → Fin k → R) : R := (gram C Y).det

/-- Combinations of vectors. -/
def cmb (T : Matrix (Fin r) (Fin r) R) (W : Fin r → Fin k → R) : Fin r → Fin k → R :=
  fun i => ∑ j, T i j • W j

theorem vol_cmb (C W : Fin r → Fin k → R) (T : Matrix (Fin r) (Fin r) R) :
    vol C (cmb T W) = T.det * vol C W := by
  rw [vol, vol, ← det_mul]; congr 1; ext i j
  simp [gram, cmb, Matrix.mul_apply]

theorem map_vol {S : Type*} [CommRing S] (f : R →+* S) (C Y : Fin r → Fin k → R) :
    f (vol C Y) = vol (fun i l => f (C i l)) (fun i l => f (Y i l)) := by
  rw [vol, vol, RingHom.map_det]; congr 1; ext i j
  simp [gram, dotProduct]

/-- The cofactor vector for the first vector. -/
def cofV (C : Fin (r + 1) → Fin k → R) (Y : Fin r → Fin k → R) : Fin k → R :=
  fun l => vol C (Fin.cons (Pi.single l 1) Y)

/-- The cofactor vector for the form `j`. -/
def cofC (C Y : Fin (r + 1) → Fin k → R) (j : Fin (r + 1)) : Fin k → R :=
  fun l => vol (Function.update C j (Pi.single l 1)) Y

theorem vol_cons (C : Fin (r + 1) → Fin k → R) (Y : Fin r → Fin k → R) (x : Fin k → R) :
    vol C (Fin.cons x Y) = cofV C Y ⬝ᵥ x := by
  have h : ∀ x : Fin k → R, vol C (Fin.cons x Y) =
      ∑ j : Fin (r+1), (-1) ^ (j : ℕ) * (C j ⬝ᵥ x) * vol (C ∘ j.succAbove) Y := fun x => by
    rw [vol, det_succ_row_zero]; rfl
  have h2 : ∀ j, ∑ l, C j l * x l = C j ⬝ᵥ x := fun _ => rfl
  unfold cofV; simp only [h]
  rw [dotProduct]
  simp only [dotProduct_single, mul_one, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← h2, mul_sum, sum_mul]
  exact sum_congr rfl fun l _ => by ring

theorem vol_update (C Y : Fin (r + 1) → Fin k → R) (j : Fin (r + 1)) (c : Fin k → R) :
    vol (Function.update C j c) Y = cofC C Y j ⬝ᵥ c := by
  have h : ∀ c : Fin k → R, vol (Function.update C j c) Y =
      ∑ i : Fin (r+1), (-1) ^ (i + j : ℕ) * (c ⬝ᵥ Y i) * ((gram C Y).submatrix i.succAbove j.succAbove).det :=
    fun c => by
    rw [vol, det_succ_column _ j]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    · simp [gram]
    · congr 1; ext a b; simp [gram, Fin.succAbove_ne]
  unfold cofC; simp only [h]
  rw [dotProduct]
  simp only [single_dotProduct, one_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct, mul_sum, sum_mul]
  exact sum_congr rfl fun l _ => by ring

end Gram

namespace VF
variable {L : Type} [Field L] (V : VF L) {k r : ℕ}

theorem d_det {n : ℕ} (M : Matrix (Fin n) (Fin n) L) (a : Fin n → ℤ)
    (h : ∀ i j, V.D (a i) (M i j)) : V.D (∑ i, a i) M.det := by
  rw [← det_transpose, det_apply']
  exact V.sum fun σ _ => V.mul' (V.int _) (V.prod _ _ a fun i _ => h i (σ i)) (by omega)

theorem d_vol {C Y : Fin r → Fin k → L} (hC : ∀ j, V.DV 0 (C j)) (a : Fin r → ℤ)
    (hY : ∀ i, V.DV (a i) (Y i)) : V.D (∑ i, a i) (vol C Y) :=
  V.d_det _ a fun i j => V.dot (hC j) (hY i) (by omega)

/-- A frame adapted to the vectors `Y`. -/
structure Frame (Y : Fin r → Fin k → L) where
  W : Fin r → Fin k → L
  f : Fin r → Fin k → L
  T : Matrix (Fin r) (Fin r) L
  g : ℤ
  g0 : 0 ≤ g
  hW : ∀ i, V.DV 0 (W i)
  hf : ∀ i, V.DV 0 (f i)
  dual : ∀ i j, f j ⬝ᵥ W i = if i = j then 1 else 0
  hY : Y = cmb T W
  hg : V.Ex g T.det

namespace Frame
variable {V} {Y : Fin r → Fin k → L} (F : V.Frame Y)

/-- The residual. -/
def res (x : Fin k → L) : Fin k → L := x - ∑ i, (F.f i ⬝ᵥ x) • F.W i

theorem eq_add (x : Fin k → L) : x = (1 : L) • F.res x + ∑ i, (F.f i ⬝ᵥ x) • F.W i := by
  simp [res]

theorem res_add (x y : Fin k → L) : F.res (x + y) = F.res x + F.res y := by
  simp only [res, dotProduct_add, add_smul, sum_add_distrib]; abel
theorem res_sub (x y : Fin k → L) : F.res (x - y) = F.res x - F.res y := by
  simp only [res, dotProduct_sub, sub_smul, sum_sub_distrib]; abel
theorem res_smul (s : L) (x : Fin k → L) : F.res (s • x) = s • F.res x := by
  simp only [res, dotProduct_smul, smul_sub, smul_sum, smul_smul, smul_eq_mul]
theorem res_zero : F.res 0 = 0 := by simp [res]

theorem dv_res {b : ℤ} {x : Fin k → L} (h : V.DV b x) : V.DV b (F.res x) :=
  V.dv_sub h (V.dv_sum fun i _ => V.dv_smul (V.dot (F.hf i) h le_rfl) (F.hW i) (by omega))

theorem f_res (j : Fin r) (x : Fin k → L) : F.f j ⬝ᵥ F.res x = 0 := by
  simp [res, F.dual]

theorem res_res (x : Fin k → L) : F.res (F.res x) = F.res x := by
  conv_lhs => rw [res]
  simp [F.f_res]

theorem res_W (i : Fin r) : F.res (F.W i) = 0 := by simp [res, F.dual]

theorem res_Y (i : Fin r) : F.res (Y i) = 0 := by
  have : ∀ (t : Finset (Fin r)) (a : Fin r → L), F.res (∑ j ∈ t, a j • F.W j) = 0 := fun t a => by
    induction t using Finset.induction_on with
    | empty => simp [res_zero]
    | insert j t hj ih => rw [sum_insert hj, res_add, res_smul, res_W, ih]; simp
  have e : Y i = cmb F.T F.W i := congrFun F.hY i
  rw [e]; exact this _ _

/-- The empty frame. -/
def init (Y : Fin 0 → Fin k → L) : V.Frame Y where
  W := Y
  f := Y
  T := 1
  g := 0
  g0 := le_rfl
  hW i := i.elim0
  hf i := i.elim0
  dual i := i.elim0
  hY := funext fun i => i.elim0
  hg := by simpa using V.ex_one

include F in
theorem le : r ≤ k := by
  have : LinearIndependent L F.W := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have := congrArg (F.f j ⬝ᵥ ·) ha
    simpa [F.dual] using this
  simpa using this.fintype_card_le_finrank

theorem res_of_full (h : k ≤ r) (x : Fin k → L) : F.res x = 0 := by
  have hli : LinearIndependent L F.W := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have := congrArg (F.f j ⬝ᵥ ·) ha
    simpa [F.dual] using this
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simpa using le_antisymm F.le h)
  have hx : x ∈ Submodule.span L (Set.range F.W) := hsp ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact F.res_W i
  | zero => exact F.res_zero
  | add y z _ _ h1 h2 => rw [res_add, h1, h2, add_zero]
  | smul s y _ h1 => rw [res_smul, h1, smul_zero]

/-- The block matrix extending `T`. -/
def ext1 (s : L) (a : Fin r → L) (T : Matrix (Fin r) (Fin r) L) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) L :=
  Matrix.of (Fin.cons (Fin.cons s a) fun i => Fin.cons 0 (T i))

theorem det_ext1 (s : L) (a : Fin r → L) (T : Matrix (Fin r) (Fin r) L) :
    (ext1 s a T).det = s * T.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have : (ext1 s a T).submatrix (Fin.succAbove 0) Fin.succ = T := by ext i j; simp [ext1]
  rw [this]; simp [ext1]

theorem vol_ext (C : Fin (r + 1) → Fin k → L) (x : Fin k → L) :
    vol C (Fin.cons x Y) = F.T.det * vol C (Fin.cons (F.res x) F.W) := by
  have e : (Fin.cons x Y : Fin (r + 1) → Fin k → L) =
      cmb (ext1 1 (fun i => F.f i ⬝ᵥ x) F.T) (Fin.cons (F.res x) F.W) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [cmb, ext1, Fin.sum_univ_succ] using F.eq_add x
    · have : Y i = cmb F.T F.W i := congrFun F.hY i
      simp [cmb, ext1, Fin.sum_univ_succ, this]
  rw [e, vol_cmb, det_ext1, one_mul]

/-- Lower bound for the volume. -/
theorem d_vol_cons {C : Fin (r + 1) → Fin k → L} (hC : ∀ j, V.DV 0 (C j)) {b : ℤ}
    {x : Fin k → L} (hx : V.DV b (F.res x)) : V.D (F.g + b) (vol C (Fin.cons x Y)) := by
  rw [F.vol_ext]
  have := V.d_vol hC (Y := Fin.cons (F.res x) F.W) (Fin.cons b 0)
    (fun i => Fin.cases hx (fun i => F.hW i) i)
  rw [Fin.sum_univ_succ] at this
  exact V.mul' F.hg.1 this (by simp)

/-- The form reading coordinate `l` of the residual. -/
def form (l : Fin k) : Fin k → L := Pi.single l 1 - ∑ i, F.W i l • F.f i

theorem form_dot (l : Fin k) (x : Fin k → L) : F.form l ⬝ᵥ x = F.res x l := by
  simp [form, res, mul_comm]

theorem dv_form (l : Fin k) : V.DV 0 (F.form l) :=
  V.dv_sub (V.dv_single l V.one) (V.dv_sum fun i _ => V.dv_smul (F.hW i l) (F.hf i) le_rfl)

theorem vol_form (l : Fin k) (x : Fin k → L) :
    vol (Fin.cons (F.form l) F.f) (Fin.cons x Y) = F.T.det * F.res x l := by
  rw [F.vol_ext, vol, det_succ_column_zero, Fin.sum_univ_succ]
  have : (gram (Fin.cons (F.form l) F.f) (Fin.cons (F.res x) F.W)).submatrix
      (Fin.succAbove 0) Fin.succ = 1 := by
    ext i j; simp [gram, F.dual, Matrix.one_apply]
  rw [this]
  have h2 : ∀ i : Fin r, (gram (Fin.cons (F.form l) F.f) (Fin.cons (F.res x) F.W)) i.succ 0 = 0 :=
    fun i => by simp [gram, form_dot, res_W]
  simp only [h2]
  simp [gram, form_dot, res_res]

/-- Extending a frame. -/
theorem extend {z : Fin k → L} {b : ℤ} (hz : ¬ V.DV b (F.res z)) (hz0 : V.DV 0 z) :
    ∃ F' : V.Frame (Fin.cons z Y : Fin (r + 1) → Fin k → L), F'.g < F.g + b := by
  obtain ⟨v, l, hv0, hvb, hv, hl⟩ := V.exists_exv (F.dv_res hz0) hz
  have hs : V.Ex v (F.res z l) := ⟨hv l, hl⟩
  have hs0 := V.ne_zero hl
  have := F.g0
  refine ⟨⟨Fin.cons ((F.res z l)⁻¹ • F.res z) F.W, Fin.cons (F.form l) F.f,
    ext1 (F.res z l) (fun i => F.f i ⬝ᵥ z) F.T, v + F.g, by omega, ?_, ?_, ?_, ?_, ?_⟩,
    by dsimp only; omega⟩
  · exact fun i => Fin.cases (V.dv_smul (V.ex_inv hs).1 hv (by omega)) F.hW i
  · exact fun i => Fin.cases (F.dv_form l) F.hf i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [form_dot, res_res, hs0]
    · simp [F.f_res, (Fin.succ_ne_zero j).symm]
    · simp [form_dot, res_W]
    · simp [F.dual]
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · have e := F.eq_add z
      rw [one_smul] at e
      simpa [cmb, ext1, Fin.sum_univ_succ, smul_smul, hs0] using e
    · have : Y i = cmb F.T F.W i := congrFun F.hY i
      simp [cmb, ext1, Fin.sum_univ_succ, this]
  · rw [det_ext1]; exact V.ex_mul hs F.hg

end Frame
end VF

end

end SumProduct
