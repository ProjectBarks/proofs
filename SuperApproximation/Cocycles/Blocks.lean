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

public import SuperApproximation.Nori.Tensor
public import SuperApproximation.Cocycles.Algebra

/-!
# Block matrices for the semidirect product

`blk a s c r` is the matrix `[[a, 0, 0], [0, s, c], [0, 0, r]]`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Coc

open Finset Matrix
open Shared (QMat QVec LieModel AffModel)
open StrongApprox hiding Mat

noncomputable section

section Blk
variable {D n : ℕ}

/-- The index set of block matrices. -/
abbrev BI (D n : ℕ) := Fin D ⊕ (Fin n ⊕ Unit)

def bidx (D n : ℕ) : BI D n ≃ Fin (D + (n + 1)) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans
    finSumFinEquiv)).trans finSumFinEquiv

def ia (i : Fin D) : Fin (D + (n + 1)) := bidx D n (.inl i)
def is (i : Fin n) : Fin (D + (n + 1)) := bidx D n (.inr (.inl i))
def ic : Fin (D + (n + 1)) := bidx D n (.inr (.inr ()))

variable {R : Type} [CommRing R]

/-- The entries of a block matrix. -/
def bent (a : Mx D R) (s : Mx n R) (c : Vec n R) (r : R) : BI D n → BI D n → R
  | .inl i, .inl j => a i j
  | .inr (.inl i), .inr (.inl j) => s i j
  | .inr (.inl i), .inr (.inr _) => c i
  | .inr (.inr _), .inr (.inr _) => r
  | _, _ => 0

/-- The block matrix `[[a, 0, 0], [0, s, c], [0, 0, r]]`. -/
def blk (a : Mx D R) (s : Mx n R) (c : Vec n R) (r : R) : Mx (D + (n + 1)) R :=
  Matrix.of fun i j => bent a s c r ((bidx D n).symm i) ((bidx D n).symm j)

def bA (X : Mx (D + (n + 1)) R) : Mx D R := Matrix.of fun i j => X (ia i) (ia j)
def bS (X : Mx (D + (n + 1)) R) : Mx n R := Matrix.of fun i j => X (is i) (is j)
def bC (X : Mx (D + (n + 1)) R) : Vec n R := fun i => X (is i) ic
def bR (X : Mx (D + (n + 1)) R) : R := X ic ic

variable (a a' : Mx D R) (s s' : Mx n R) (c c' : Vec n R) (r r' : R)

@[simp] theorem bA_blk : bA (blk a s c r) = a := by ext i j; simp [bA, blk, ia, bent]
@[simp] theorem bS_blk : bS (blk a s c r) = s := by ext i j; simp [bS, blk, is, bent]
@[simp] theorem bC_blk : bC (blk a s c r) = c := by ext i; simp [bC, blk, is, ic, bent]
@[simp] theorem bR_blk : bR (blk a s c r) = r := by simp [bR, blk, ic, bent]

theorem blk_ext {a a' : Mx D R} {s s' : Mx n R} {c c' : Vec n R} {r r' : R}
    (h : blk a s c r = blk a' s' c' r') : a = a' ∧ s = s' ∧ c = c' ∧ r = r' :=
  ⟨by simpa using congrArg bA h, by simpa using congrArg bS h, by simpa using congrArg bC h,
    by simpa using congrArg bR h⟩

theorem blk_mul : blk a s c r * blk a' s' c' r' = blk (a * a') (s * s') (s *ᵥ c' + r' • c) (r * r') := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rw [Matrix.mul_apply, ← (bidx D n).sum_comp]
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [blk, bent, Fintype.sum_sum_type, Matrix.mul_apply, mulVec, dotProduct, mul_comm r']

theorem blk_add : blk a s c r + blk a' s' c' r' = blk (a + a') (s + s') (c + c') (r + r') := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk, bent]

theorem blk_sub : blk a s c r - blk a' s' c' r' = blk (a - a') (s - s') (c - c') (r - r') := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk, bent]

theorem blk_smul (t : R) : t • blk a s c r = blk (t • a) (t • s) (t • c) (t * r) := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk, bent]

theorem blk_neg : -blk a s c r = blk (-a) (-s) (-c) (-r) := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk, bent]

theorem blk_zero : blk (0 : Mx D R) (0 : Mx n R) 0 0 = 0 := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk, bent]

theorem blk_one : blk (1 : Mx D R) (1 : Mx n R) 0 1 = 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := (bidx D n).surjective i
  obtain ⟨j, rfl⟩ := (bidx D n).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk, bent, Matrix.one_apply]

theorem blk_sum {ι : Type} (I : Finset ι) (a : ι → Mx D R) (s : ι → Mx n R) (c : ι → Vec n R)
    (r : ι → R) :
    ∑ i ∈ I, blk (a i) (s i) (c i) (r i) = blk (∑ i ∈ I, a i) (∑ i ∈ I, s i) (∑ i ∈ I, c i)
      (∑ i ∈ I, r i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [blk_zero]
  | insert i I hi ih => simp only [sum_insert hi, ih, blk_add]

theorem blk_pow (k : ℕ) : ∃ w, blk a s c r ^ k = blk (a ^ k) (s ^ k) w (r ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [blk_one]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, by rw [pow_succ, hw, blk_mul, pow_succ, pow_succ, pow_succ]⟩

theorem blk_pow_zero (k : ℕ) :
    blk (0 : Mx D R) (0 : Mx n R) c 0 ^ (k + 2) = 0 := by
  rw [pow_add, pow_two, blk_mul]; simp [blk_zero]

theorem blk_nil {a : Mx D R} {s : Mx n R} (ha : IsNilpotent a) (hs : IsNilpotent s) :
    IsNilpotent (blk a s c 0) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hs
  obtain ⟨w, hw⟩ := blk_pow a s c 0 (i + j + 1)
  rw [pow_eq_zero_of_le (by omega) hi, pow_eq_zero_of_le (by omega) hj, zero_pow (by omega)] at hw
  exact ⟨(i + j + 1) * 2, by rw [pow_mul, hw]; exact blk_pow_zero w 0⟩

end Blk

/-! ### Exponentials and logarithms -/

section Exp
variable {D n E : ℕ} {K : Type} [Field K] [CharZero K]

theorem sum_ext {x : Mx D K} (hx : x ^ D = 0) (h : D ≤ E) (f : ℕ → K) :
    ∑ i ∈ range E, f i • x ^ i = ∑ i ∈ range D, f i • x ^ i := by
  refine (sum_subset (range_subset_range.2 h) fun i _ hi => ?_).symm
  rw [pow_eq_zero_of_le (by simpa using hi) hx, smul_zero]

theorem ex_blk {x : Mx D K} {y : Mx n K} (hx : x ^ D = 0) (hy : y ^ n = 0) (u : Vec n K) :
    ∃ w, ex (blk x y u 0) = blk (ex x) (ex y) w 1 := by
  choose w hw using blk_pow x y u 0
  refine ⟨∑ i ∈ range (D + (n + 1)), ((i.factorial : K)⁻¹) • w i, ?_⟩
  have h1 : ∑ i ∈ range (D + (n + 1)), ((i.factorial : K)⁻¹) * (0 : K) ^ i = 1 := by
    rw [sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]; simp
  rw [ex, ex, ex, ← sum_ext hx (E := D + (n + 1)) (by omega),
    ← sum_ext hy (E := D + (n + 1)) (by omega)]
  simp only [hw, blk_smul, blk_sum, h1]

theorem lg_blk {a : Mx D K} {s : Mx n K} (ha : (a - 1) ^ D = 0) (hs : (s - 1) ^ n = 0)
    (c : Vec n K) : ∃ u, lg (blk a s c 1) = blk (lg a) (lg s) u 0 := by
  choose w hw using blk_pow (a - 1) (s - 1) c 0
  refine ⟨∑ i ∈ range (D + (n + 1)), ((-1 : K) ^ (i + 1) / i) • w i, ?_⟩
  have h1 : ∑ i ∈ range (D + (n + 1)), ((-1 : K) ^ (i + 1) / i) * (0 : K) ^ i = 0 :=
    sum_eq_zero fun i _ => by rcases i with _ | i <;> simp
  rw [lg, lg, lg, ← sum_ext ha (E := D + (n + 1)) (by omega),
    ← sum_ext hs (E := D + (n + 1)) (by omega), ← blk_one, blk_sub]
  simp only [sub_zero, sub_self, hw, blk_smul, blk_sum, h1]

/-- A subspace stable under the powers of the conjugation by `ex x` is stable under `cm x`. -/
theorem cm_mem {x : Mx E K} (hx : x ^ E = 0) (S : Submodule K (Mx E K)) {v : Mx E K}
    (h : ∀ t : ℕ, ex x ^ t * v * ex (-x) ^ t ∈ S) : x * v - v * x ∈ S := by
  obtain ⟨k, hk⟩ := nil_cm hx
  have hk' : cm x ^ (k + 2) = 0 := pow_eq_zero_of_le (Nat.le_add_right _ _) hk
  have := coeff_mem S (k + 2) (fun i => (i.factorial : K)⁻¹ • (cm x ^ i) v) (k := 1) (fun t => by
    have := h t
    have ht := smul_pow_D hx (t : K)
    rw [← ex_nsmul hx, ← ex_nsmul (neg_pow_D hx), smul_neg, ← exp_cm ht] at this
    have e : cm ((t : K) • x) = (t : K) • cm x := LinearMap.ext fun z => by
      simp [smul_sub]
    rwa [e, exp_end (n := k + 2) (by rw [smul_pow, hk', smul_zero]), LinearMap.sum_apply,
      ← funext fun i => (show (t : K) ^ i • ((i.factorial : K)⁻¹ • (cm x ^ i) v) =
        (((i.factorial : K)⁻¹) • ((t : K) • cm x) ^ i) v by
          rw [smul_pow, smul_comm]; rfl)] at this) (by omega)
  simpa using this

end Exp

/-! ### The semidirect product -/

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

variable (M) in
/-- Block matrices for the model. -/
abbrev BM (R : Type) := Mx (M.𝔤.D + (M.n + 1)) R

variable (M) in
/-- Elements of the semidirect product Lie algebra. -/
abbrev SV (R : Type) := Vec M.𝔤.D R × Vec M.n R

section Model
variable {K : Type} [Field K] [CharZero K]

/-- The matrix of an element of the Lie algebra. -/
def emb : SV M K →ₗ[K] BM M K where
  toFun a := blk (ad M.𝔤 K a.1) (fk M K a.1) a.2 0
  map_add' a b := by simp [blk_add]
  map_smul' t a := by simp [blk_smul]

/-- Reading off an element of the Lie algebra. -/
def dec : BM M K →ₗ[K] SV M K where
  toFun X := (pr M.𝔤 K (bA X), bC X)
  map_add' X Y := Prod.ext (map_add (pr M.𝔤 K) (bA X) (bA Y)) rfl
  map_smul' t X := Prod.ext (map_smul (pr M.𝔤 K) t (bA X)) rfl

theorem emb_apply (a : SV M K) : emb a = blk (ad M.𝔤 K a.1) (fk M K a.1) a.2 0 := rfl
theorem dec_apply (X : BM M K) : dec X = (pr M.𝔤 K (bA X), bC X) := rfl
@[simp] theorem dec_emb (a : SV M K) : dec (emb a) = a := by simp [emb_apply, dec_apply]

theorem emb_inj : Function.Injective (emb (M := M) (K := K)) :=
  Function.LeftInverse.injective dec_emb

theorem emb_pow {a : SV M K} (ha : Nil a.1) : emb a ^ (M.𝔤.D + (M.n + 1)) = 0 :=
  pow_D (blk_nil _ ⟨_, ha⟩ ⟨_, fk_nil ha⟩)

theorem emb_sbr (a b : SV M K) : emb (sbr a b) = emb a * emb b - emb b * emb a := by
  simp [emb_apply, sbr, blk_mul, blk_sub, jacobi, fk_br]

/-- Group elements in block form. -/
structure Good (X : BM M K) : Prop where
  eq : X = blk (bA X) (bS X) (bC X) 1
  aut : Aut (bA X)
  mem : bS X ∈ envK M K
  hom : ∀ y, bS X * fk M K y = fk M K (bA X *ᵥ y) * bS X

theorem good_blk {g : Mx M.𝔤.D K} {s : Mx M.n K} {c : Vec M.n K} (hg : Aut g)
    (hs : s ∈ envK M K) (h : ∀ y, s * fk M K y = fk M K (g *ᵥ y) * s) :
    Good (blk g s c 1 : BM M K) := ⟨by simp, by simpa using hg, by simpa using hs, by simpa using h⟩

theorem Good.inv {X X' : BM M K} (hX : Good X) (hX' : Good X') (h : X * X' = 1) :
    bA X * bA X' = 1 ∧ bS X * bS X' = 1 ∧ bS X *ᵥ bC X' = -bC X := by
  rw [hX.eq, hX'.eq, blk_mul, ← blk_one] at h
  obtain ⟨h1, h2, h3, -⟩ := blk_ext h
  rw [one_smul] at h3
  exact ⟨h1, h2, eq_neg_of_add_eq_zero_left h3⟩

theorem Good.conj {X X' : BM M K} (hX : Good X) (hX' : Good X') (h : X * X' = 1) (a : SV M K) :
    X * emb a * X' = emb (sadj (bA X) (bS X) (bC X) a) := by
  obtain ⟨h1, h2, h3⟩ := hX.inv hX' h
  conv_lhs => rw [hX.eq, hX'.eq]
  rw [emb_apply, emb_apply, blk_mul, blk_mul, hX.aut.conj h1, hX.hom, mul_assoc, h2, mul_one,
    ← mulVec_mulVec, h3]
  simp [sadj, sub_eq_add_neg, add_comm, mulVec_neg]

theorem Good.unip {X : BM M K} (hX : Good X) (hn : (X - 1) ^ (M.𝔤.D + (M.n + 1)) = 0) :
    Nil (dec (lg X)).1 ∧ emb (dec (lg X)) = lg X := by
  rw [hX.eq, ← blk_one, blk_sub, sub_self] at hn
  obtain ⟨w, hw⟩ := blk_pow (bA X - 1) (bS X - 1) (bC X - 0) 0 (M.𝔤.D + (M.n + 1))
  rw [hw, ← blk_zero] at hn
  obtain ⟨ha, hs, -⟩ := blk_ext hn
  have ha := pow_D ⟨_, ha⟩
  have hs := pow_D ⟨_, hs⟩
  obtain ⟨g', h1, -, -⟩ := hX.aut.exists_inv
  obtain ⟨hx, hE⟩ := hX.aut.unip h1 ha
  have hl : lg (bA X) = ad M.𝔤 K (Lg (bA X)) := by
    conv_lhs => rw [← hE]
    exact lg_ex hx
  have hf : lg (bS X) = fk M K (Lg (bA X)) := by
    rw [eq_ex_fk hx hX.mem hs (by rw [hE]; exact hX.hom), lg_ex (fk_nil hx)]
  obtain ⟨u, hu⟩ := lg_blk ha hs (bC X)
  rw [← hX.eq] at hu
  rw [hu]
  simp only [dec_apply, emb_apply, bA_blk, bC_blk]
  exact ⟨hx, by rw [hl, hf]; simp [Lg]⟩

theorem ex_emb {a : SV M K} (ha : Nil a.1) :
    ∃ c, ex (emb a) = blk (E a.1) (ex (fk M K a.1)) c 1 := ex_blk ha (fk_nil ha) _

end Model

end

end ProductTheory.Coc
