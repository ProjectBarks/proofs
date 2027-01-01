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

public import GapLabelling.Oper.Perturb

@[expose] public section

section
/-!
# Shifted diagonals and supports of block matrices
-/

set_option linter.unusedSectionVars false

namespace GapLabelling.Oper.Pert

open Matrix

variable {Γ R : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ] [Ring R]

/-- The matrix moving `j` to `j + δ` by `f j`. -/
def shf (δ : Γ) (f : Γ → R) : Matrix Γ Γ R := Matrix.of fun i j => if i = j + δ then f j else 0

theorem shf_apply (δ : Γ) (f : Γ → R) (i j : Γ) :
    shf δ f i j = if i = j + δ then f j else 0 := rfl

@[simp] theorem shf_same (δ : Γ) (f : Γ → R) (j : Γ) : shf δ f (j + δ) j = f j := by
  simp [shf_apply]

theorem shf_ne {δ : Γ} (f : Γ → R) {i j : Γ} (h : i ≠ j + δ) : shf δ f i j = 0 := by
  simp [shf_apply, h]

theorem shf_mul_apply (δ : Γ) (f : Γ → R) (M : Matrix Γ Γ R) (i k : Γ) :
    (shf δ f * M) i k = f (i - δ) * M (i - δ) k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i - δ)]
  · simp [shf_apply]
  · intro j _ hj
    rw [shf_ne f (fun e => hj (by rw [e, add_sub_cancel_right])), zero_mul]
  · simp

theorem mul_shf_apply (δ : Γ) (f : Γ → R) (M : Matrix Γ Γ R) (i k : Γ) :
    (M * shf δ f) i k = M i (k + δ) * f k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (k + δ)]
  · simp
  · intro j _ hj
    rw [shf_ne f hj, mul_zero]
  · simp

theorem shf_mul_shf (δ ε : Γ) (f g : Γ → R) :
    shf δ f * shf ε g = shf (ε + δ) fun j => f (j + ε) * g j := by
  ext i j
  rw [mul_shf_apply, shf_apply, shf_apply, add_assoc]
  split_ifs <;> simp

theorem shf_add (δ : Γ) (f g : Γ → R) : shf δ f + shf δ g = shf δ fun j => f j + g j := by
  ext i j; simp only [Matrix.add_apply, shf_apply]; split_ifs <;> simp

theorem shf_sub (δ : Γ) (f g : Γ → R) : shf δ f - shf δ g = shf δ fun j => f j - g j := by
  ext i j; simp only [Matrix.sub_apply, shf_apply]; split_ifs <;> simp

theorem shf_neg (δ : Γ) (f : Γ → R) : -shf δ f = shf δ fun j => -f j := by
  ext i j; simp only [Matrix.neg_apply, shf_apply]; split_ifs <;> simp

theorem shf_zero (δ : Γ) : shf δ (fun _ => (0 : R)) = 0 := by
  ext i j; simp [shf_apply]

theorem shf_congr {δ ε : Γ} {f g : Γ → R} (h : δ = ε) (h' : ∀ j, f j = g j) :
    shf δ f = shf ε g := by rw [h, funext h']

theorem dgl_mul (f g : Γ → R) : shf 0 f * shf 0 g = shf 0 fun j => f j * g j := by
  rw [shf_mul_shf]; simp

theorem dgl_mul_shf (δ : Γ) (f g : Γ → R) : shf 0 f * shf δ g = shf δ fun j => f (j + δ) * g j := by
  rw [shf_mul_shf, add_zero]

theorem shf_mul_dgl (δ : Γ) (f g : Γ → R) : shf δ f * shf 0 g = shf δ fun j => f j * g j := by
  rw [shf_mul_shf]; simp

/-! ### Supports -/

/-- `M` vanishes outside the positions allowed by `P`. -/
def Supp (P : Γ → Γ → Prop) (M : Matrix Γ Γ R) : Prop := ∀ i j, ¬P i j → M i j = 0

namespace Supp
variable {P P' P'' : Γ → Γ → Prop} {M N : Matrix Γ Γ R}

theorem mono (h : Supp P M) (hP : ∀ i j, P i j → P' i j) : Supp P' M :=
  fun i j hn => h i j fun hp => hn (hP i j hp)

theorem add (h : Supp P M) (h' : Supp P N) : Supp P (M + N) := fun i j hn => by
  rw [Matrix.add_apply, h i j hn, h' i j hn, add_zero]

theorem sub (h : Supp P M) (h' : Supp P N) : Supp P (M - N) := fun i j hn => by
  rw [Matrix.sub_apply, h i j hn, h' i j hn, sub_zero]

theorem neg (h : Supp P M) : Supp P (-M) := fun i j hn => by
  rw [Matrix.neg_apply, h i j hn, neg_zero]

theorem zero : Supp P (0 : Matrix Γ Γ R) := fun _ _ _ => rfl

theorem mul (h : Supp P M) (h' : Supp P' N) (hc : ∀ i j k, P i j → P' j k → P'' i k) :
    Supp P'' (M * N) := fun i k hn => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hp : P i j
  · rw [h' j k fun hq => hn (hc i j k hp hq), mul_zero]
  · rw [h i j hp, zero_mul]

theorem of_shf {δ : Γ} {f : Γ → R} (h : ∀ j, f j ≠ 0 → P (j + δ) j) : Supp P (shf δ f) :=
  fun i j hn => by
    rw [shf_apply]; split_ifs with e
    · subst e; by_contra hf; exact hn (h j hf)
    · rfl

end Supp

/-- Homogeneous of degree `d`. -/
def Hom (w : Γ → ℤ) (d : ℤ) (M : Matrix Γ Γ R) : Prop := Supp (fun i j => w i = w j + d) M

/-- The subring of matrices homogeneous of degree `0`. -/
def homRing (w : Γ → ℤ) : Subring (Matrix Γ Γ R) where
  carrier := {M | Hom w 0 M}
  mul_mem' ha hb := Supp.mul ha hb fun _ _ _ h1 h2 => by omega
  one_mem' i j hn := by
    rw [one_apply_ne]; rintro rfl; exact hn (by simp)
  add_mem' := Supp.add
  zero_mem' := Supp.zero
  neg_mem' := Supp.neg

theorem Hom.mul {w : Γ → ℤ} {d e d' : ℤ} {M N : Matrix Γ Γ R} (h : Hom w d M) (h' : Hom w e N)
    (hd : d + e = d') : Hom w d' (M * N) :=
  Supp.mul h h' fun _ _ _ h1 h2 => by omega

theorem Hom.fixH {w : Γ → ℤ} {Q Δ H : Matrix Γ Γ R} (hQ : Hom w 0 Q) (hΔ : Hom w 1 Δ)
    (hH : Hom w (-1) H) (n : ℕ) : Hom w (-1) (fixH Q Δ H n) := by
  have hN : Hom w 0 (Q - (Δ * H + H * Δ)) :=
    Supp.sub hQ (Supp.add (hΔ.mul hH rfl) (hH.mul hΔ rfl))
  have : geo (Q - (Δ * H + H * Δ)) n ∈ homRing (R := R) w :=
    sum_mem fun m _ => pow_mem (show _ ∈ homRing (R := R) w from hN) m
  exact hH.mul this rfl

/-- Strictly lowering matrices are nilpotent. -/
theorem pow_eq_zero_of_lower {w : Γ → ℕ} {M : Matrix Γ Γ R} {n : ℕ} (hw : ∀ i, w i < n)
    (h : Supp (fun i j => w i < w j) M) : M ^ n = 0 := by
  have key : ∀ m : ℕ, Supp (fun i j => w i + m ≤ w j) (M ^ m) := by
    intro m
    induction m with
    | zero =>
      intro i j hn
      rw [pow_zero, one_apply_ne]; rintro rfl; exact hn (by simp)
    | succ m ih =>
      rw [pow_succ]; exact ih.mul h fun _ _ _ h1 h2 => by omega
  ext i j
  exact key n i j fun hle => by have := hw j; simp only at hle; omega

theorem Mp.zero' (p q : R) : Mp p q 0 := ⟨zero_mul _, mul_zero _⟩

/-! ### One contracted direction -/

/-- An augmented double complex on the grid `Γ`, contracted along `δ`. All arrows are
indexed by their source. Cells with `cx j = 0` form the augmenting complex. -/
structure Dir (w : Γ → ℤ) (R : Type*) [Ring R] where
  δ : Γ
  ε : Γ
  cx : Γ → ℕ
  p : Γ → R
  x : Γ → R
  y : Γ → R
  h : Γ → R
  idem : ∀ j, p j * p j = p j
  mx : ∀ j, Mp (p j) (p (j + δ)) (x j)
  my : ∀ j, Mp (p j) (p (j + ε)) (y j)
  mh : ∀ j, Mp (p j) (p (j + -δ)) (h j)
  xx : ∀ j, x (j + δ) * x j = 0
  yy : ∀ j, y (j + ε) * y j = 0
  xy : ∀ j, x (j + ε) * y j + y (j + δ) * x j = 0
  con : ∀ j, x (j - δ) * h j + h (j + δ) * x j = p j
  gx : ∀ j, x j = 0 ∨ (cx (j + δ) = cx j + 1 ∧ w (j + δ) = w j + 1)
  gy : ∀ j, y j = 0 ∨ (cx (j + ε) = cx j ∧ w (j + ε) = w j + 1)
  gh : ∀ j, h j = 0 ∨ (cx j = cx (j + -δ) + 1 ∧ w j = w (j + -δ) + 1)

namespace Dir
variable {w : Γ → ℤ} (Z : Dir w R)

def pk (j : Γ) : R := if Z.cx j = 0 then Z.p j else 0
def ps (j : Γ) : R := if Z.cx j = 0 then 0 else Z.p j

def K : Matrix Γ Γ R := shf 0 Z.pk
def S : Matrix Γ Γ R := shf 0 Z.ps
def X : Matrix Γ Γ R := shf Z.δ Z.x
def Y : Matrix Γ Γ R := shf Z.ε Z.y
def H : Matrix Γ Γ R := shf (-Z.δ) Z.h
def a : Matrix Γ Γ R := Z.Y * Z.K
def D : Matrix Γ Γ R := Z.X * Z.S + Z.Y * Z.S
def r : Matrix Γ Γ R := Z.X * Z.K

theorem Q_eq : Z.K + Z.S = shf 0 Z.p := by
  rw [K, S, shf_add]; congr 1; funext j; unfold pk ps; split_ifs <;> simp

theorem mp_shf {δ : Γ} {p q f : Γ → R} (h : ∀ j, Mp (p j) (q (j + δ)) (f j)) :
    Mp (shf 0 p) (shf 0 q) (shf δ f) :=
  ⟨by rw [shf_mul_dgl]; exact shf_congr rfl fun j => (h j).1,
    by rw [dgl_mul_shf]; exact shf_congr rfl fun j => (h j).2⟩

theorem aug : Aug Z.K Z.S Z.a Z.D Z.r (Z.X + Z.Y) := by
  refine Aug.of_xy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [K, dgl_mul]; refine shf_congr rfl fun j => ?_; unfold pk; split_ifs <;> simp [Z.idem]
  · rw [S, dgl_mul]; refine shf_congr rfl fun j => ?_; unfold ps; split_ifs <;> simp [Z.idem]
  · rw [K, S, dgl_mul, ← shf_zero 0]; refine shf_congr rfl fun j => ?_
    unfold pk ps; split_ifs <;> simp
  · rw [K, S, dgl_mul, ← shf_zero 0]; refine shf_congr rfl fun j => ?_
    unfold pk ps; split_ifs <;> simp
  · rw [Q_eq]; refine mp_shf fun j => ⟨(Z.mx j).1, ?_⟩
    rcases Z.gx j with e | ⟨e, -⟩
    · rw [e, mul_zero]
    · rw [ps, ite_eq_right (by omega), (Z.mx j).2]
  · rw [Q_eq]; exact mp_shf Z.my
  · rw [K, Y, dgl_mul_shf, shf_mul_dgl]; refine shf_congr rfl fun j => ?_
    rcases Z.gy j with e | ⟨e, -⟩
    · rw [e, mul_zero, zero_mul]
    · unfold pk; rw [e]; split_ifs
      · rw [(Z.my j).1, (Z.my j).2]
      · simp
  · rw [X, shf_mul_shf, ← shf_zero (Z.δ + Z.δ)]; exact shf_congr rfl Z.xx
  · rw [Y, shf_mul_shf, ← shf_zero (Z.ε + Z.ε)]; exact shf_congr rfl Z.yy
  · rw [X, Y, shf_mul_shf, shf_mul_shf, add_comm Z.δ Z.ε, shf_add, ← shf_zero (Z.ε + Z.δ)]
    exact shf_congr rfl Z.xy

theorem contr : Z.X * Z.H + Z.H * Z.X = Z.K + Z.S := by
  rw [Q_eq, X, H, shf_mul_shf, shf_mul_shf, neg_add_cancel, add_neg_cancel, shf_add]
  exact shf_congr rfl fun j => by rw [← sub_eq_add_neg]; exact Z.con j

theorem hom_dgl (w : Γ → ℤ) (f : Γ → R) : Hom w 0 (shf 0 f) :=
  Supp.of_shf fun j _ => by simp

theorem homX : Hom w 1 Z.X := Supp.of_shf fun j hj => ((Z.gx j).resolve_left hj).2
theorem homY : Hom w 1 Z.Y := Supp.of_shf fun j hj => ((Z.gy j).resolve_left hj).2
theorem homH : Hom w (-1) Z.H := Supp.of_shf fun j hj => by
  have := ((Z.gh j).resolve_left hj).2; show w _ = _; omega

/-- The contraction of the augmented complex. -/
def Θ (n : ℕ) : Matrix Γ Γ R := fixH (Z.K + Z.S) (Z.X + Z.Y) Z.H n

theorem retr {n : ℕ} (hn : ∀ j, Z.cx j < n) :
    Retr Z.K Z.S Z.a Z.D Z.r (Z.K * Z.Θ n * Z.S) (Z.S * Z.Θ n * Z.S) (Z.K * Z.Θ n * Z.K) := by
  refine Z.aug.retr (contract_fixH Z.aug.qq Z.aug.mΔ ?_ Z.aug.dd ?_)
  · rw [Q_eq]; exact mp_shf Z.mh
  · rw [defect_xy Z.contr]
    refine pow_eq_zero_of_lower hn (Supp.neg ?_)
    have sy : Supp (fun i j => Z.cx i = Z.cx j) Z.Y :=
      Supp.of_shf fun j hj => ((Z.gy j).resolve_left hj).1
    have sh : Supp (fun i j => Z.cx i < Z.cx j) Z.H :=
      Supp.of_shf fun j hj => by have := ((Z.gh j).resolve_left hj).1; show _ < _; omega
    exact (sy.mul sh fun _ _ _ h1 h2 => by omega).add
      (sh.mul sy fun _ _ _ h1 h2 => by omega)

theorem homG (n : ℕ) : Hom w (-1) (Z.K * Z.Θ n * Z.S) :=
  ((hom_dgl w _).mul (Hom.fixH (by rw [Q_eq]; exact hom_dgl w _)
    (Supp.add Z.homX Z.homY) Z.homH n) (d' := -1) rfl).mul (hom_dgl w _) rfl

theorem homr : Hom w 1 Z.r := Z.homX.mul (hom_dgl w _) rfl

end Dir

/-! ### Reading off entries -/

theorem dgl_apply (f : Γ → R) (j : Γ) : shf 0 f j j = f j := by simp [shf_apply]

/-- Entries of a matrix between two diagonals. -/
theorem entry_of_mp {p q : Γ → R} {M : Matrix Γ Γ R} (h : Mp (shf 0 p) (shf 0 q) M) (i j : Γ) :
    Mp (p j) (q i) (M i j) := by
  constructor
  · conv_rhs => rw [← h.1, mul_shf_apply, add_zero]
  · conv_rhs => rw [← h.2, shf_mul_apply, sub_zero]

theorem mul_apply_single {M N : Matrix Γ Γ R} {i j k : Γ} (h : ∀ c, c ≠ j → M i c = 0) :
    (M * N) i k = M i j * N j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single j (fun c _ hc => by rw [h c hc, zero_mul]) (by simp)

theorem mul_apply_single' {M N : Matrix Γ Γ R} {i j k : Γ} (h : ∀ c, c ≠ j → N c k = 0) :
    (M * N) i k = M i j * N j k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single j (fun c _ hc => by rw [h c hc, mul_zero]) (by simp)

/-- A homogeneous matrix out of a diagonal is supported on at most one column per row. -/
theorem row_single {w : Γ → ℤ} {p q : Γ → R} {M : Matrix Γ Γ R} (h : Mp (shf 0 p) (shf 0 q) M)
    (hw : Hom w 0 M) {i j : Γ} (hj : ∀ c, p c ≠ 0 → w i = w c → c = j) :
    ∀ c, c ≠ j → M i c = 0 := fun c hc => by
  by_cases e : w i = w c
  · by_cases hp : p c = 0
    · rw [← (entry_of_mp h i c).1, hp, mul_zero]
    · exact absurd (hj c hp e) hc
  · exact hw i c (by simpa using e)

theorem col_single {w : Γ → ℤ} {p q : Γ → R} {M : Matrix Γ Γ R} (h : Mp (shf 0 p) (shf 0 q) M)
    (hw : Hom w 0 M) {i j : Γ} (hj : ∀ c, q c ≠ 0 → w c = w j → c = i) :
    ∀ c, c ≠ i → M c j = 0 := fun c hc => by
  by_cases e : w c = w j
  · by_cases hp : q c = 0
    · rw [← (entry_of_mp h c j).2, hp, zero_mul]
    · exact absurd (hj c hp e) hc
  · exact hw c j (by simpa using e)

theorem entry_comm {ε δ : Γ} {α β : Γ → R} {M : Matrix Γ Γ R}
    (h : shf ε α * M = M * shf δ β) (i j : Γ) :
    α i * M i j = M (i + ε) (j + δ) * β j := by
  have := congrFun (congrFun h (i + ε)) j
  rwa [shf_mul_apply, mul_shf_apply, add_sub_cancel_right] at this

theorem entry_htpy {ε : Γ} {α p : Γ → R} {u M N : Matrix Γ Γ R}
    (h : shf ε α * u + u * shf ε α + M * N = shf 0 p) (j : Γ) :
    α (j - ε) * u (j - ε) j + u j (j + ε) * α j + (M * N) j j = p j := by
  have := congrFun (congrFun h j) j
  rwa [Matrix.add_apply, Matrix.add_apply, shf_mul_apply, mul_shf_apply, dgl_apply] at this

end GapLabelling.Oper.Pert
end
