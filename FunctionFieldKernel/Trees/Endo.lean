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

public import FunctionFieldKernel.Trees.Tree

/-!
# Endomorphism rings of vertices and displacement

`Near n x A` says that `A` maps a lattice `L` of the class `x` into `ϖ^(-n) L`.
`Pres x A = Near 0 x A` is membership in the maximal order attached to `x`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DVal K]

/-! ### Auxiliary facts -/

theorem mbd_zero (n : ℤ) : MBd n (0 : M2 K) := fun _ _ => bd_zero n

theorem MBd.neg {n : ℤ} {A : M2 K} (h : MBd n A) : MBd n (-A) := fun i j => (h i j).neg

theorem mbd_smul_of_le {c : K} {n m : ℤ} {A : M2 K} (hc : Bd m c) (h : MBd n A) :
    MBd (m + n) (c • A) := fun i j => hc.mul (h i j)

theorem exists_mbd (A : M2 K) : ∃ n, MBd n A :=
  ⟨max (max (ex (A 0 0)) (ex (A 0 1))) (max (ex (A 1 0)) (ex (A 1 1))),
    forall_fin2.2 ⟨(bd_ex _).mono (by omega), (bd_ex _).mono (by omega),
      (bd_ex _).mono (by omega), (bd_ex _).mono (by omega)⟩⟩

theorem mat_mul_inv (g : G2 K) : mat g * mat g⁻¹ = 1 := by
  rw [← mat_mul, mul_inv_cancel, mat_one]

theorem mat_inv_mul (g : G2 K) : mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul, inv_mul_cancel, mat_one]

theorem mbd_conj_of_len_zero {h : G2 K} (hh : len h = 0) {n : ℤ} {A : M2 K} (hA : MBd n A) :
    MBd n (mat h⁻¹ * A * mat h) := by
  have h1 := len_eq h
  have h2 := len_eq h⁻¹
  rw [dex_inv, len_inv] at h2
  have := ((mbd_top (det_ne h⁻¹)).mul hA).mul (mbd_top (det_ne h))
  exact this.mono (by omega)

theorem mbd_conj_mul_right {h : G2 K} (hh : len h = 0) (g : G2 K) (n : ℤ) (A : M2 K) :
    MBd n (mat (g * h)⁻¹ * A * mat (g * h)) ↔ MBd n (mat g⁻¹ * A * mat g) := by
  have e : mat (g * h)⁻¹ * A * mat (g * h) = mat h⁻¹ * (mat g⁻¹ * A * mat g) * mat h := by
    rw [mul_inv_rev, mat_mul, mat_mul]; simp only [mul_assoc]
  rw [e]
  refine ⟨fun H => ?_, mbd_conj_of_len_zero hh⟩
  have := mbd_conj_of_len_zero (h := h⁻¹) (by rwa [len_inv]) H
  rwa [inv_inv, ← mul_assoc, ← mul_assoc, mat_mul_inv, one_mul, mul_assoc, mat_mul_inv,
    mul_one] at this

/-! ### The filtration at a vertex -/

/-- `A` maps a lattice `L` of the class `x` into `ϖ^(-n) L`. -/
def Near (n : ℤ) (x : Vert K) (A : M2 K) : Prop := MBd n (mat (rep x)⁻¹ * A * mat (rep x))

theorem near_vert {n : ℤ} {g : G2 K} {A : M2 K} :
    Near n (vert g) A ↔ MBd n (mat g⁻¹ * A * mat g) := by
  have h : len (g⁻¹ * rep (vert g)) = 0 := vert_eq.1 (vert_rep (vert g)).symm
  rw [Near, ← mbd_conj_mul_right h g, mul_inv_cancel_left]

theorem near_root {n : ℤ} {A : M2 K} : Near n (root K) A ↔ MBd n A := by
  rw [root, near_vert, inv_one, mat_one, one_mul, mul_one]

theorem near_smul {n : ℤ} (g : G2 K) (x : Vert K) (A : M2 K) :
    Near n (g • x) A ↔ Near n x (mat g⁻¹ * A * mat g) := by
  induction x using Vert.ind with | h a =>
  rw [smul_vert, near_vert, near_vert, mul_inv_rev, mat_mul, mat_mul]
  simp only [mul_assoc]

theorem near_smul_conj {n : ℤ} (g : G2 K) (x : Vert K) (A : M2 K) :
    Near n (g • x) (mat g * A * mat g⁻¹) ↔ Near n x A := by
  rw [near_smul, ← mul_assoc, ← mul_assoc, mat_inv_mul, one_mul, mul_assoc, mat_inv_mul,
    mul_one]

theorem Near.mono {n m : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) (hnm : n ≤ m) :
    Near m x A := MBd.mono h hnm

theorem Near.add {n : ℤ} {x : Vert K} {A B : M2 K} (hA : Near n x A) (hB : Near n x B) :
    Near n x (A + B) := by
  rw [Near, Matrix.mul_add, Matrix.add_mul]; exact MBd.add hA hB

theorem Near.sub {n : ℤ} {x : Vert K} {A B : M2 K} (hA : Near n x A) (hB : Near n x B) :
    Near n x (A - B) := by
  rw [Near, Matrix.mul_sub, Matrix.sub_mul]; exact MBd.sub hA hB

theorem Near.neg {n : ℤ} {x : Vert K} {A : M2 K} (hA : Near n x A) : Near n x (-A) := by
  rw [Near, Matrix.mul_neg, Matrix.neg_mul]; exact MBd.neg hA

theorem Near.mul {n m : ℤ} {x : Vert K} {A B : M2 K} (hA : Near n x A) (hB : Near m x B) :
    Near (n + m) x (A * B) := by
  have := MBd.mul hA hB
  have e : mat (rep x)⁻¹ * (A * B) * mat (rep x) =
      mat (rep x)⁻¹ * A * (mat (rep x) * mat (rep x)⁻¹) * B * mat (rep x) := by
    rw [mat_mul_inv]; simp only [mul_one, mul_assoc]
  rw [Near, e]
  simpa only [mul_assoc] using this

theorem near_zero (n : ℤ) (x : Vert K) : Near n x 0 := by
  rw [Near, mul_zero, zero_mul]; exact mbd_zero n

theorem near_one (x : Vert K) : Near 0 x 1 := by
  rw [Near, mul_one, mat_inv_mul]; exact mbd_one

theorem near_smul_left {c : K} (hc : c ≠ 0) {n : ℤ} {x : Vert K} {A : M2 K} :
    Near (ex c + n) x (c • A) ↔ Near n x A := by
  rw [Near, Matrix.mul_smul, Matrix.smul_mul, mbd_smul hc]; rfl

theorem Near.smul {c : K} {n m : ℤ} {x : Vert K} {A : M2 K} (hc : Bd m c) (h : Near n x A) :
    Near (m + n) x (c • A) := by
  rw [Near, Matrix.mul_smul, Matrix.smul_mul]; exact mbd_smul_of_le hc h

theorem exists_near (x : Vert K) (A : M2 K) : ∃ n, Near n x A := exists_mbd _

/-- `A` preserves the lattices of the class `x`. -/
abbrev Pres (x : Vert K) (A : M2 K) : Prop := Near 0 x A

/-- The maximal order of `M₂(K)` attached to `x`. -/
def endo (x : Vert K) : Subring (M2 K) where
  carrier := {A | Pres x A}
  mul_mem' ha hb := Near.mul ha hb
  one_mem' := near_one x
  add_mem' ha hb := Near.add ha hb
  zero_mem' := near_zero 0 x
  neg_mem' ha := Near.neg ha

theorem mem_endo {x : Vert K} {A : M2 K} : A ∈ endo x ↔ Pres x A := Iff.rfl

/-! ### Trace, determinant, adjugate -/

/-- The trace. -/
def tr {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R := A 0 0 + A 1 1

theorem add_adj {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A + adj A = tr A • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj, tr, add_comm]

theorem adj_eq {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    adj A = tr A • (1 : Matrix (Fin 2) (Fin 2) R) - A := by
  rw [← add_adj, add_sub_cancel_left]

theorem tr_mul_comm {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    tr (A * B) = tr (B * A) := by
  simp only [tr, mul_apply2]; ring

theorem tr_conj (g : G2 K) (A : M2 K) : tr (mat g⁻¹ * A * mat g) = tr A := by
  rw [tr_mul_comm, ← mul_assoc, mat_mul_inv, one_mul]

theorem det_conj (g : G2 K) (A : M2 K) : (mat g⁻¹ * A * mat g).det = A.det := by
  rw [Matrix.det_mul_comm, ← mul_assoc, mat_mul_inv, one_mul]

theorem MBd.tr {n : ℤ} {A : M2 K} (h : MBd n A) : Bd n (tr A) := (h 0 0).add (h 1 1)

theorem Near.tr {n : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) : Bd n (tr A) := by
  rw [← tr_conj (rep x)]; exact MBd.tr h

theorem Near.det {n : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) : Bd (n + n) A.det := by
  rw [← det_conj (rep x)]; exact MBd.det h

theorem Near.adj {n : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) : Near n x (adj A) := by
  rw [adj_eq]
  have := h.tr
  refine Near.sub ?_ h
  simpa using (near_one x).smul this

theorem bd_natCast (m : ℕ) : Bd 0 (m : K) := bd_zero_iff.2 (natCast_mem (Ints K) m)

theorem bd_ofNat (m : ℕ) [m.AtLeastTwo] : Bd 0 (OfNat.ofNat m : K) := bd_natCast m

/-- The discriminant of the characteristic polynomial. -/
def disc {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : R := tr A * tr A - 4 * A.det

theorem Near.disc {n : ℤ} {x : Vert K} {A : M2 K} (h : Near n x A) : Bd (n + n) (disc A) := by
  refine (h.tr.mul h.tr).sub ?_
  simpa using (bd_ofNat (K := K) 4).mul h.det

/-! ### Displacement -/

theorem dex_of_det_one {g : G2 K} (hg : (mat g).det = 1) : dex g = 0 := by
  rw [dex, hg, ex_one]

theorem dst_smul_eq_len (g : G2 K) (x : Vert K) :
    dst x (g • x) = len ((rep x)⁻¹ * g * rep x) := by
  conv_lhs => rw [← vert_rep x]
  rw [smul_vert, dst_vert, mul_assoc]

/-- For `g` of unit determinant, `d(x, g x) ≤ 2a` exactly when `ϖ^a g` preserves `x`. -/
theorem dst_le_iff_near {g : G2 K} (hg : dex g = 0) (x : Vert K) (a : ℕ) :
    dst x (g • x) ≤ 2 * a ↔ Near a x (mat g) := by
  rw [dst_smul_eq_len, len_le_iff (by rw [dex_mul, dex_mul, dex_inv, hg]; ring)]; rfl

/-- The same with an arbitrary scalar `c` of valuation `a`. -/
theorem dst_le_iff_pres {g : G2 K} (hg : dex g = 0) (x : Vert K) {c : K} (hc : c ≠ 0)
    {a : ℕ} (ha : ex c = -a) : dst x (g • x) ≤ 2 * a ↔ Pres x (c • mat g) := by
  rw [dst_le_iff_near hg, Pres, show (0 : ℤ) = ex c + a by omega, near_smul_left hc]

theorem smul_eq_iff_pres {g : G2 K} (hg : dex g = 0) (x : Vert K) :
    g • x = x ↔ Pres x (mat g) := by
  have := dst_le_iff_near hg x 0
  rwa [mul_zero, Nat.le_zero, dst_eq_zero, eq_comm] at this

/-- The trace bounds the displacement from below at every vertex. -/
theorem le_dst_of_tr {g : G2 K} (hg : dex g = 0) (x : Vert K) {a : ℕ}
    (ht : (mat g |> tr) ≠ 0) (ha : (a : ℤ) ≤ ex (tr (mat g))) : 2 * a ≤ dst x (g • x) := by
  rcases a with _ | a
  · exact Nat.zero_le _
  · by_contra hlt
    have hev : Even (dst x (g • x)) := by
      rw [← dist_eq_dst, even_dist_smul_iff, hg]; exact ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := hev
    have h := ((dst_le_iff_near hg x a).1 (by omega)).tr
    rw [bd_iff ht] at h; omega

/-- The discriminant bounds the displacement from below at every vertex. -/
theorem le_dst_of_disc {g : G2 K} (hg : dex g = 0) (x : Vert K) {a : ℕ}
    (ht : disc (mat g) ≠ 0) (ha : 2 * (a : ℤ) ≤ ex (disc (mat g))) :
    2 * a ≤ dst x (g • x) := by
  rcases a with _ | a
  · exact Nat.zero_le _
  · by_contra hlt
    have hev : Even (dst x (g • x)) := by
      rw [← dist_eq_dst, even_dist_smul_iff, hg]; exact ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := hev
    have h := ((dst_le_iff_near hg x a).1 (by omega)).disc
    rw [bd_iff ht] at h; omega

/-- Exact displacement: `ϖ^a g` preserves `x` and `ord (tr g) = -a`. -/
theorem dst_eq_of_tr {g : G2 K} (hg : dex g = 0) {x : Vert K} {a : ℕ}
    (h : Near a x (mat g)) (ht : tr (mat g) ≠ 0) (ha : ex (tr (mat g)) = a) :
    dst x (g • x) = 2 * a :=
  le_antisymm ((dst_le_iff_near hg x a).2 h) (le_dst_of_tr hg x ht ha.ge)

/-! ### A vertex is determined by its order -/

theorem eq_root_of_pres {y : Vert K} (H : ∀ A : M2 K, MBd 0 A → Pres y A) : y = root K := by
  obtain ⟨g, hg, rfl⟩ := exists_prim y
  by_contra hne
  have hpos : 0 < len g := by
    rw [← dst_root]; exact Nat.pos_of_ne_zero fun h => hne (dst_eq_zero.1 h).symm
  have hdex := hg.len_eq
  obtain ⟨i, j, hij⟩ := topEntry_mem (mat g)
  have htop : ¬ Bd (-1) (mat g i j) := by
    rw [hij, bd_iff (topEntry_ne_zero (det_ne g))]
    change ¬ top (mat g) ≤ -1
    rw [hg]; omega
  -- `adj g` has a unit entry
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ Bd (-1) (adj (mat g) a b) := by
    by_contra hc
    push Not at hc
    exact htop (mbd_adj.1 hc i j)
  let E : M2 K := Matrix.of fun r s => if r = b ∧ s = i then 1 else 0
  have hE : MBd 0 E := fun r s => by
    simp only [E, Matrix.of_apply]; split_ifs
    · exact bd_one
    · exact bd_zero _
  have h := (near_vert.1 (H E hE)) a j
  have hval : (adj (mat g) * E * mat g) a j = adj (mat g) a b * mat g i j := by
    fin_cases b <;> fin_cases i <;> simp [E, mul_apply2]
  rw [mat_inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hval] at h
  have hd := det_ne g
  rw [show (0 : ℤ) = ex (mat g).det⁻¹ + dex g by rw [ex_inv, dex]; ring,
    bd_mul_left (inv_ne_zero hd)] at h
  obtain ⟨h1, h2⟩ := not_bd_iff.1 hab
  obtain ⟨h3, h4⟩ := not_bd_iff.1 htop
  have h5 := (bd_iff h1).1 (mbd_adj.2 hg.mbd a b)
  have h6 := (bd_iff h3).1 (hg.mbd i j)
  rw [bd_iff (mul_ne_zero h1 h3), ex_mul h1 h3] at h
  omega

/-- Distinct vertices have distinct, indeed incomparable, orders. -/
theorem eq_of_pres_le {x y : Vert K} (H : ∀ A : M2 K, Pres x A → Pres y A) : x = y := by
  induction x using Vert.ind with | h g =>
  have : g⁻¹ • y = root K := eq_root_of_pres fun A hA => by
    rw [Pres, near_smul, inv_inv]
    exact H _ (by rw [← smul_root, Pres, near_smul_conj]; exact near_root.2 hA)
  rw [← smul_root, ← this, smul_inv_smul]

/-! ### Scalars and approximation -/

theorem vert_eq_of_smul {g h : G2 K} {c : K} (hc : c ≠ 0) (e : mat h = c • mat g) :
    vert h = vert g := by
  symm
  rw [vert_eq]
  have hm : mat (g⁻¹ * h) = c • (1 : M2 K) := by
    rw [mat_mul, e, Matrix.mul_smul, mat_inv_mul]
  have h1 : top (1 : M2 K) = 0 := by
    have := dex_le (1 : G2 K)
    have := (mbd_iff (det_ne (1 : G2 K))).1 mbd_one
    rw [dex_one] at *; simp only [mat_one] at *; omega
  have h2 := len_eq (g⁻¹ * h)
  rw [dex, hm, top_smul hc (by simp), h1, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, ex_pow] at h2
  push_cast at h2; omega

theorem ex_one_add {e : K} (he : Bd (-1) e) : 1 + e ≠ 0 ∧ ex (1 + e) = 0 := by
  have hv : val (1 + e) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact bd_neg_one_iff.1 he),
      map_one]
  refine ⟨fun h => ?_, by rw [ex, hv, WithZero.log_one]⟩
  rw [h, map_zero] at hv; exact zero_ne_one hv

/-- A matrix close to `1` fixes the base vertex. -/
theorem len_eq_zero_of_near_one {g : G2 K} (h : MBd (-1) (mat g - 1)) : len g = 0 := by
  have hi : MBd 0 (mat g) := by simpa using (h.mono (by omega : (-1 : ℤ) ≤ 0)).add mbd_one
  refine len_eq_zero_of hi ?_
  have hd : Bd (-1) ((mat g).det - 1) := by
    have e : (mat g).det - 1 = (mat g - 1) 0 0 * mat g 1 1 + (mat g - 1) 1 1 -
        (mat g - 1) 0 1 * mat g 1 0 := by
      simp [Matrix.det_fin_two]; ring
    rw [e]
    exact (((h 0 0).mul (hi 1 1)).add (h 1 1)).sub ((h 0 1).mul (hi 1 0))
  have := (ex_one_add hd).2
  rwa [add_sub_cancel] at this

/-- Matrices close to `g` are invertible and represent the same vertex. -/
theorem exists_nbhd (g : G2 K) : ∃ n : ℤ, ∀ A : M2 K, MBd n (A - mat g) →
    ∃ h : G2 K, mat h = A ∧ vert h = vert g := by
  refine ⟨-1 - top (mat g⁻¹), fun A hA => ?_⟩
  have hE : MBd (-1) (mat g⁻¹ * A - 1) := by
    rw [← mat_inv_mul g, ← Matrix.mul_sub]
    exact ((mbd_top (det_ne g⁻¹)).mul hA).mono (by omega)
  have hEi : MBd 0 (mat g⁻¹ * A) := by
    simpa using (hE.mono (by omega : (-1 : ℤ) ≤ 0)).add mbd_one
  have hd : Bd (-1) ((mat g⁻¹ * A).det - 1) := by
    set B := mat g⁻¹ * A
    have e : B.det - 1 = (B - 1) 0 0 * B 1 1 + (B - 1) 1 1 - (B - 1) 0 1 * B 1 0 := by
      simp [Matrix.det_fin_two]; ring
    rw [e]
    exact (((hE 0 0).mul (hEi 1 1)).add (hE 1 1)).sub ((hE 0 1).mul (hEi 1 0))
  have hB : (mat g⁻¹ * A).det ≠ 0 := by simpa using (ex_one_add hd).1
  have hA0 : A.det ≠ 0 := by rw [Matrix.det_mul] at hB; exact right_ne_zero_of_mul hB
  refine ⟨gl A hA0, rfl, (vert_eq.2 (len_eq_zero_of_near_one ?_)).symm⟩
  exact hE

/-! ### Transitivity of `SL₂` on parity classes -/

/-- The diagonal matrix `diag(c, 1)`. -/
def dg (c : K) (hc : c ≠ 0) : G2 K := gl !![c, 0; 0, 1] (by simpa [Matrix.det_fin_two] using hc)

theorem det_dg (c : K) (hc : c ≠ 0) : (mat (dg c hc)).det = c := by
  simp [dg, Matrix.det_fin_two]

theorem len_dg {c : K} (hc : c ≠ 0) (h : ex c = 0) : len (dg c hc) = 0 := by
  refine len_eq_zero_of (forall_fin2.2 ⟨(bd_iff hc).2 h.le, bd_zero _, bd_zero _, bd_one⟩) ?_
  rw [dex, det_dg, h]

/-- Every vertex at even distance from the root is reached by an element of `SL₂`. -/
theorem exists_det_one {g : G2 K} (hg : Even (dex g)) :
    ∃ h : G2 K, (mat h).det = 1 ∧ vert h = vert g := by
  obtain ⟨m, hm⟩ := hg
  set s := scale m g with hs
  have hds : dex s = 0 := by rw [hs, dex_scale]; omega
  have hc : (mat s).det⁻¹ ≠ 0 := inv_ne_zero (det_ne s)
  have hl : len (dg _ hc) = 0 := len_dg hc (by rw [ex_inv]; unfold dex at hds; omega)
  refine ⟨s * dg _ hc, ?_, ?_⟩
  · rw [mat_mul, Matrix.det_mul, det_dg, mul_inv_cancel₀ (det_ne s)]
  · have h1 : vert s = vert (s * dg _ hc) := vert_eq.2 (by rwa [inv_mul_cancel_left])
    rw [← h1, hs]
    exact (vert_eq.2 (len_inv_mul_scale m g)).symm

/-- `SL₂(K)` is transitive on each parity class. -/
theorem exists_det_one_smul {x y : Vert K} (h : Even (dst x y)) :
    ∃ g : G2 K, (mat g).det = 1 ∧ g • x = y := by
  induction x using Vert.ind with | h a =>
  induction y using Vert.ind with | h b =>
  rw [dst_vert] at h
  have he : Even (dex (b * a⁻¹)) := by
    rw [← even_dist_root_iff, dist_root_vert, Nat.even_iff]
    have h1 := len_mod_two (a⁻¹ * b)
    have h2 := len_mod_two (b * a⁻¹)
    rw [dex_mul, dex_inv] at h1 h2
    rw [Nat.even_iff] at h; omega
  obtain ⟨g, hg, hgv⟩ := exists_det_one (g := a⁻¹ * b) (by
    rw [dex_mul, dex_inv] at he ⊢; rwa [add_comm])
  refine ⟨a * g * a⁻¹, ?_, ?_⟩
  · rw [mat_mul, mat_mul, Matrix.det_mul, Matrix.det_mul, hg, mul_one, ← Matrix.det_mul,
      mat_mul_inv, Matrix.det_one]
  · rw [smul_vert, inv_mul_cancel_right, ← smul_vert a g, hgv, smul_vert, mul_inv_cancel_left]

end

end KernelCore.Trees
