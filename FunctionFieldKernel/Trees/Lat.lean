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

public import FunctionFieldKernel.Trees.Endo

/-!
# Commensurability, maximality and the normalized right ideal of a vertex

`nrep x` is a representative of `x` whose determinant has valuation `0` or `1`.
`InLat x A` says `A ∈ g M₂(𝒪)` for that representative `g`. This right ideal is
equivariant under elements of unit determinant, and its left order is `endo x`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DVal K]

/-! ### Commensurability -/

theorem mbd_conj {g : G2 K} {n : ℤ} {A : M2 K} (hA : MBd n A) :
    MBd (n + len g) (mat g⁻¹ * A * mat g) := by
  have h1 := len_eq g
  have h2 := len_eq g⁻¹
  rw [dex_inv, len_inv] at h2
  exact (((mbd_top (det_ne g⁻¹)).mul hA).mul (mbd_top (det_ne g))).mono (by omega)

/-- The filtrations at two vertices differ by at most their distance. -/
theorem Near.shift {n : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) (y : Vert K) :
    Near (n + dst x y) y A := by
  have := mbd_conj (g := (rep x)⁻¹ * rep y) h
  have e : mat ((rep x)⁻¹ * rep y)⁻¹ * (mat (rep x)⁻¹ * A * mat (rep x)) *
      mat ((rep x)⁻¹ * rep y) = mat (rep y)⁻¹ * A * mat (rep y) := by
    rw [mul_inv_rev, inv_inv, mat_mul, mat_mul]
    calc _ = mat (rep y)⁻¹ * (mat (rep x) * mat (rep x)⁻¹) * A *
          (mat (rep x) * mat (rep x)⁻¹) * mat (rep y) := by simp only [mul_assoc]
      _ = _ := by rw [mat_mul_inv, mul_one, mul_one]
  rwa [e] at this

theorem Near.of_root {n : ℤ} {A : M2 K} (h : MBd n A) (y : Vert K) :
    Near (n + dst (root K) y) y A := (near_root.2 h).shift y

theorem Near.to_root {n : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) :
    MBd (n + dst (root K) x) A := by
  rw [dst_comm]; exact near_root.1 (h.shift _)

/-- `ϖ^d` carries the order of `x` into the order of `y`, for `d = d(x, y)`. -/
theorem pres_of_pres {x y : Vert K} {A : M2 K} (h : Pres x A) {c : K}
    (hc : Bd (-(dst x y : ℤ)) c) : Pres y (c • A) :=
  ((h.shift y).smul hc).mono (by omega)

/-! ### Maximality -/

/-- The matrix unit at `(a, b)`. -/
def unitM (a b : Fin 2) : M2 K := Matrix.of fun r s => if r = a ∧ s = b then 1 else 0

theorem mbd_unitM (a b : Fin 2) : MBd 0 (unitM (K := K) a b) := fun r s => by
  simp only [unitM, Matrix.of_apply]; split_ifs
  · exact bd_one
  · exact bd_zero _

/-- The matrix with `c` in the corner and zeros elsewhere. -/
def corner (c : K) : M2 K := !![c, 0; 0, 0]

theorem unitM_mul_mul (A : M2 K) (i j : Fin 2) :
    unitM 0 i * A * unitM j 0 = corner (A i j) := by
  ext r s
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    simp [unitM, corner, mul_apply2]

theorem corner_mul (c d : K) : corner c * corner d = corner (c * d) := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [corner, mul_apply2]

/-- A bounded multiplicative set containing `M₂(𝒪)` lies in `M₂(𝒪)`. -/
theorem mbd_of_bounded {P : Set (M2 K)} {N : ℤ} (hN : ∀ A ∈ P, MBd N A)
    (hsub : ∀ B, MBd 0 B → B ∈ P) (hmul : ∀ A ∈ P, ∀ B ∈ P, A * B ∈ P)
    {A : M2 K} (hA : A ∈ P) : MBd 0 A := by
  intro i j
  by_contra hc
  obtain ⟨h0, hpos⟩ := not_bd_iff.1 hc
  have hD : corner (A i j) ∈ P := by
    rw [← unitM_mul_mul]
    exact hmul _ (hmul _ (hsub _ (mbd_unitM 0 i)) _ hA) _ (hsub _ (mbd_unitM j 0))
  have hpow : ∀ m : ℕ, corner (A i j ^ (m + 1)) ∈ P := by
    intro m
    induction m with
    | zero => rwa [zero_add, pow_one]
    | succ m ih => rw [pow_succ, ← corner_mul]; exact hmul _ ih _ hD
  have h := (bd_iff (pow_ne_zero _ h0)).1 (hN _ (hpow N.toNat) 0 0 : Bd N (A i j ^ (N.toNat + 1)))
  rw [ex_pow] at h
  have : ((N.toNat + 1 : ℕ) : ℤ) ≤ ((N.toNat + 1 : ℕ) : ℤ) * ex (A i j) :=
    le_mul_of_one_le_right (by positivity) hpos
  omega

/-- `endo x` is a maximal bounded subring of `M₂(K)`. -/
theorem pres_of_bounded {x : Vert K} {P : Set (M2 K)} {N : ℤ} (hN : ∀ A ∈ P, MBd N A)
    (hsub : ∀ B, Pres x B → B ∈ P) (hmul : ∀ A ∈ P, ∀ B ∈ P, A * B ∈ P)
    {A : M2 K} (hA : A ∈ P) : Pres x A := by
  set g := rep x
  have back : ∀ B : M2 K, mat g * (mat g⁻¹ * B * mat g) * mat g⁻¹ = B := fun B => by
    rw [← mul_assoc, ← mul_assoc, mat_mul_inv, one_mul, mul_assoc, mat_mul_inv, mul_one]
  refine mbd_of_bounded (P := {B | mat g * B * mat g⁻¹ ∈ P}) (N := N + len g)
    (fun B hB => ?_) (fun B hB => hsub _ ?_) (fun B hB C hC => ?_) (A := mat g⁻¹ * A * mat g) ?_
  · have := mbd_conj (g := g) (hN _ hB)
    rwa [← mul_assoc, ← mul_assoc, mat_inv_mul, one_mul, mul_assoc, mat_inv_mul, mul_one] at this
  · rwa [← vert_rep x, ← smul_root, Pres, near_smul_conj, near_root]
  · have e : mat g * (B * C) * mat g⁻¹ =
        mat g * B * mat g⁻¹ * (mat g * C * mat g⁻¹) := by
      calc _ = mat g * B * (mat g⁻¹ * mat g) * C * mat g⁻¹ := by
            rw [mat_inv_mul, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    change mat g * (B * C) * mat g⁻¹ ∈ P
    rw [e]; exact hmul _ hB _ hC
  · change mat g * _ * mat g⁻¹ ∈ P
    rwa [back]

/-! ### The normalized right ideal -/

/-- A representative of `x` whose determinant has valuation `0` or `1`. -/
def nrep (x : Vert K) : G2 K := scale ((dex (rep x) + 1) / 2) (rep x)

@[simp] theorem vert_nrep (x : Vert K) : vert (nrep x) = x :=
  (vert_eq.2 (len_inv_mul_scale _ _)).symm.trans (vert_rep x)

theorem dex_nrep (x : Vert K) : dex (nrep x) = 0 ∨ dex (nrep x) = -1 := by
  rw [nrep, dex_scale]; omega

/-- `A` lies in the normalized right ideal `g M₂(𝒪)` of the vertex `x`. -/
def InLat (x : Vert K) (A : M2 K) : Prop := MBd 0 (mat (nrep x)⁻¹ * A)

theorem mbd_of_len_zero {h : G2 K} (h1 : len h = 0) (h2 : dex h = 0) : MBd 0 (mat h) :=
  (mbd_iff (det_ne h)).2 (by have := len_eq h; omega)

theorem inLat_iff {g : G2 K} (hg : dex g = 0 ∨ dex g = -1) {A : M2 K} :
    InLat (vert g) A ↔ MBd 0 (mat g⁻¹ * A) := by
  have h1 : len (g⁻¹ * nrep (vert g)) = 0 := vert_eq.1 (vert_nrep _).symm
  have h2 : dex (g⁻¹ * nrep (vert g)) = 0 := by
    have := len_mod_two (g⁻¹ * nrep (vert g))
    have := dex_nrep (vert g)
    rw [dex_mul, dex_inv] at *; omega
  have h3 : MBd 0 (mat (g⁻¹ * nrep (vert g))) := mbd_of_len_zero h1 h2
  have h4 : MBd 0 (mat (g⁻¹ * nrep (vert g))⁻¹) :=
    mbd_of_len_zero (by rwa [len_inv]) (by rw [dex_inv, h2, neg_zero])
  constructor
  · intro h
    have := h3.mul h
    rwa [mat_mul, mul_assoc, ← mul_assoc (mat (nrep _)), mat_mul_inv, one_mul] at this
  · intro h
    have := h4.mul h
    rwa [mul_inv_rev, inv_inv, mat_mul, mul_assoc, ← mul_assoc (mat g), mat_mul_inv,
      one_mul] at this

theorem inLat_root {A : M2 K} : InLat (root K) A ↔ MBd 0 A := by
  rw [root, inLat_iff (Or.inl dex_one), inv_one, mat_one, one_mul]

theorem inLat_smul {g : G2 K} (hg : dex g = 0) (x : Vert K) (A : M2 K) :
    InLat (g • x) (mat g * A) ↔ InLat x A := by
  have h : g • x = vert (g * nrep x) := by rw [← smul_vert, vert_nrep]
  rw [h, inLat_iff (by rw [dex_mul, hg, zero_add]; exact dex_nrep x), mul_inv_rev, mat_mul,
    mul_assoc, ← mul_assoc (mat g⁻¹), mat_inv_mul, one_mul]
  rfl

theorem InLat.add {x : Vert K} {A B : M2 K} (hA : InLat x A) (hB : InLat x B) :
    InLat x (A + B) := by
  rw [InLat, Matrix.mul_add]; exact MBd.add hA hB

theorem InLat.neg {x : Vert K} {A : M2 K} (hA : InLat x A) : InLat x (-A) := by
  rw [InLat, Matrix.mul_neg]; exact MBd.neg hA

theorem inLat_zero (x : Vert K) : InLat x 0 := by
  rw [InLat, mul_zero]; exact mbd_zero 0

theorem InLat.mul_right {x : Vert K} {A B : M2 K} (hA : InLat x A) (hB : MBd 0 B) :
    InLat x (A * B) := by
  rw [InLat, ← mul_assoc]; exact MBd.mul hA hB

theorem InLat.smul {x : Vert K} {A : M2 K} {c : K} (hc : Bd 0 c) (hA : InLat x A) :
    InLat x (c • A) := by
  rw [InLat, Matrix.mul_smul]; exact mbd_smul_of_le hc hA

theorem InLat.mul_left {x : Vert K} {A B : M2 K} (hB : Pres x B) (hA : InLat x A) :
    InLat x (B * A) := by
  rw [← vert_nrep x, Pres, near_vert] at hB
  have := MBd.mul hB hA
  rwa [mul_assoc, ← mul_assoc (mat (nrep x)), mat_mul_inv, one_mul, mul_assoc] at this

theorem inLat_nrep (x : Vert K) : InLat x (mat (nrep x)) := by
  rw [InLat, mat_inv_mul]; exact mbd_one

/-- The left order of the ideal is the order of the vertex. -/
theorem pres_iff_inLat {x : Vert K} {B : M2 K} :
    Pres x B ↔ ∀ A, InLat x A → InLat x (B * A) := by
  refine ⟨fun hB A hA => hA.mul_left hB, fun h => ?_⟩
  have := h _ (inLat_nrep x)
  rw [← vert_nrep x, Pres, near_vert, mul_assoc]; exact this

theorem InLat.det {x : Vert K} {A : M2 K} (h : InLat x A) : Bd 0 A.det := by
  have h1 := MBd.det h
  rw [Matrix.det_mul] at h1
  have h2 := dex_nrep x
  have h3 := dex_inv (nrep x)
  rw [show (0 + 0 : ℤ) = ex (mat (nrep x)⁻¹).det + dex (nrep x) by
    change _ = dex _ + _; omega, bd_mul_left (det_ne _)] at h1
  exact h1.mono (by omega)

/-- An element of the ideal of bounded determinant is close to the vertex. -/
theorem dst_le_of_inLat {x : Vert K} {g : G2 K} (h : InLat x (mat g)) :
    (dst x (vert g) : ℤ) ≤ -dex g := by
  rw [← vert_nrep x, dst_vert, len_eq, dex_mul, dex_inv]
  have := (mbd_iff (det_ne ((nrep x)⁻¹ * g))).1 h
  have := dex_nrep x; omega

theorem len_le_of_mbd {g : G2 K} {n : ℤ} (h : MBd n (mat g)) : (len g : ℤ) ≤ 2 * n - dex g := by
  have := (mbd_iff (det_ne g)).1 h
  rw [len_eq]; omega

/-- Displacement bound for arbitrary determinant. -/
theorem dst_le_of_near {x : Vert K} {g : G2 K} {n : ℤ} (h : Near n x (mat g)) :
    (dst x (g • x) : ℤ) ≤ 2 * n - dex g := by
  have := len_le_of_mbd (g := (rep x)⁻¹ * g * rep x) h
  rw [dex_mul, dex_mul, dex_inv] at this
  rw [dst_smul_eq_len]; omega

theorem InLat.mbd {x : Vert K} {A : M2 K} (h : InLat x A) : MBd (dst (root K) x) A := by
  have h1 := len_eq (nrep x)
  have h2 := dex_nrep x
  have := (mbd_top (det_ne (nrep x))).mul h
  rw [← mul_assoc, mat_mul_inv, one_mul] at this
  refine this.mono ?_
  rw [← vert_nrep x, dst_root, vert_nrep]; omega

theorem inLat_of_mbd {x : Vert K} {A : M2 K} (h : MBd (-(dst (root K) x + 1 : ℤ)) A) :
    InLat x A := by
  have h1 := len_eq (nrep x)⁻¹
  have h2 := dex_nrep x
  rw [len_inv, dex_inv] at h1
  refine ((mbd_top (det_ne (nrep x)⁻¹)).mul h).mono ?_
  have : dst (root K) x = len (nrep x) := by rw [← dst_root, vert_nrep]
  omega

theorem dex_of_near_one {g : G2 K} (h : MBd (-1) (mat g - 1)) : dex g = 0 := by
  have hi : MBd 0 (mat g) := by simpa using (h.mono (by omega : (-1 : ℤ) ≤ 0)).add mbd_one
  have hd : Bd (-1) ((mat g).det - 1) := by
    have e : (mat g).det - 1 = (mat g - 1) 0 0 * mat g 1 1 + (mat g - 1) 1 1 -
        (mat g - 1) 0 1 * mat g 1 0 := by
      simp [Matrix.det_fin_two]; ring
    rw [e]
    exact (((h 0 0).mul (hi 1 1)).add (h 1 1)).sub ((h 0 1).mul (hi 1 0))
  have := (ex_one_add hd).2
  rwa [add_sub_cancel] at this

/-- Matrices close to `g` are invertible, represent the same vertex and have the same
determinant valuation. -/
theorem exists_nbhd' (g : G2 K) : ∃ n : ℤ, ∀ A : M2 K, MBd n (A - mat g) →
    ∃ h : G2 K, mat h = A ∧ vert h = vert g ∧ dex h = dex g := by
  obtain ⟨n, hn⟩ := exists_nbhd g
  refine ⟨min n (-1 - top (mat g⁻¹)), fun A hA => ?_⟩
  obtain ⟨h, rfl, hv⟩ := hn A (hA.mono (min_le_left _ _))
  have hE : MBd (-1) (mat (g⁻¹ * h) - 1) := by
    rw [mat_mul, ← mat_inv_mul g, ← Matrix.mul_sub]
    exact ((mbd_top (det_ne g⁻¹)).mul (hA.mono (min_le_right _ _))).mono (by omega)
  have := dex_of_near_one hE
  rw [dex_mul, dex_inv] at this
  exact ⟨h, rfl, hv, by omega⟩

end

end KernelCore.Trees
