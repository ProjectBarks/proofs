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

public import Fried.Growth.Cells

/-! Developed cylinders, shears and core curves. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

/-- The axis of the curve `v`. -/
def ax (v : A ⊕ B) : Bool := v.isRight

lemma lab_eq_iff (v : A ⊕ B) (q : Q) : lab G (ax v) q = v ↔ G.label v q := by
  cases v <;> simp [ax, lab, HalfGluing.label]

lemma exists_lab (v : A ⊕ B) : ∃ x : Fr Q, lab G (ax v) x.1 = v := by
  cases v with
  | inl a => obtain ⟨q, rfl⟩ := G.row_surj a; exact ⟨(q, false), rfl⟩
  | inr b => obtain ⟨q, rfl⟩ := G.col_surj b; exact ⟨(q, false), rfl⟩

/-- A chosen cell on the curve `v`. -/
def base (G : HalfGluing A B Q) (v : A ⊕ B) : Fr Q := (exists_lab (G := G) v).choose
lemma lab_base (v : A ⊕ B) : lab G (ax v) (base G v).1 = v := (exists_lab (G := G) v).choose_spec

lemma len_eq {v : A ⊕ B} {x : Fr Q} (h : lab G (ax v) x.1 = v) : G.len v = per' G (ax v) x := by
  rw [← len_lab, h]

lemma lab_ax (d : Bool) (q : Q) : ax (lab G d q) = d := by cases d <;> rfl

variable (R : HalfRealization G S)

/-- The developed cylinder through `x` along `d`. -/
def dev (d : Bool) (x : Fr Q) (z : Plane) : S :=
  cat (fun k u => Pc R d ((fwd G d ^ k) x) (u, z.2)) z.1

lemma dev_join (d : Bool) (x : Fr Q) (y : ℝ) (k : ℤ) :
    Pc R d ((fwd G d ^ k) x) (1, y) = Pc R d ((fwd G d ^ (k + 1)) x) (0, y) := by
  rw [Pc, Pc, clp, clp, cl_eq mem11, cl_eq mem01, zpow_succ_apply]
  exact P_fwd R d _ (cl_mem y)

lemma dev_apply (d : Bool) (x : Fr Q) (k : ℤ) {u y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : dev R d x (k + u, y) = P R d ((fwd G d ^ k) x) (u, y) := by
  rw [dev, cat_apply (dev_join R d x y) k hu, Pc_eq R _ _ ⟨hu, hy⟩]

lemma dev_nat (d : Bool) (x : Fr Q) (k : ℕ) {u y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : dev R d x (k + u, y) = P R d ((fwd G d)^[k] x) (u, y) := by
  rw [← zpow_nat_apply, ← dev_apply R d x k hu hy]; rfl

lemma dev_self (d : Bool) (x : Fr Q) {u y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : dev R d x (u, y) = P R d x (u, y) := by
  simpa using dev_apply R d x 0 hu hy

@[fun_prop] lemma continuous_dev (d : Bool) (x : Fr Q) : Continuous (dev R d x) := by
  have h := continuous_cat (P := ℝ) (seg := fun k y u => Pc R d ((fwd G d ^ k) x) (u, y))
    (fun k => (continuous_Pc R d _).comp (f := fun z : ℝ × ℝ => (cl z.2, z.1)) (by fun_prop))
    fun k y => dev_join R d x y k
  have h' := h.comp (continuous_swap (X := ℝ) (Y := ℝ))
  unfold dev
  exact h' 

lemma dev_add_int (d : Bool) (x : Fr Q) (k : ℤ) (s y : ℝ) :
    dev R d x (s + k, y) = dev R d ((fwd G d ^ k) x) (s, y) := by
  simp only [dev, cat, Int.floor_add_intCast, zpow_add_apply]
  congr 2; push_cast; ring

lemma dev_per (d : Bool) (x : Fr Q) (m : ℤ) (s y : ℝ) :
    dev R d x (s + per' G d x * m, y) = dev R d x (s, y) := by
  have := dev_add_int R d x (per' G d x * m) s y
  rw [zpow_mul_per'] at this
  exact_mod_cast this

lemma dev_add_per (d : Bool) (x : Fr Q) (s y : ℝ) :
    dev R d x (s + per' G d x, y) = dev R d x (s, y) := by
  simpa using dev_per R d x 1 s y

lemma dev_turn (d : Bool) (x : Fr Q) {s y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    dev R d (halfTurn x) (s, y) = dev R d x (1 - s, 1 - y) := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add s
  rw [dev_apply R d _ k hu hy, show (1 : ℝ) - (k + u) = ((-k : ℤ) : ℝ) + (1 - u) by push_cast; ring,
    dev_apply R d _ _ (one_sub_mem hu) (one_sub_mem hy), zpow_turn, P_turn']
  rfl

lemma rowPt_eq (x : Fr Q) {s y : ℝ} (hs : 0 ≤ s) (hy : y ∈ Icc (0 : ℝ) 1) :
    R.rowPt x s y = dev R false x (s, y) := by
  have := dev_nat R false x ⌊s⌋₊ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hy
  rw [natCast_floor_eq_intCast_floor hs, Int.floor_add_fract] at this
  exact this.symm

lemma colPt_eq (x : Fr Q) {s y : ℝ} (hs : 0 ≤ s) (hy : y ∈ Icc (0 : ℝ) 1) :
    R.colPt x y s = dev R true x (s, y) := by
  have := dev_nat R true x ⌊s⌋₊ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hy
  rw [natCast_floor_eq_intCast_floor hs, Int.floor_add_fract] at this
  exact this.symm

/-! ### Shears -/

open Classical in
/-- The shear by `m` turns of the cylinder of `v`, on cells. -/
def shc (v : A ⊕ B) (m : ℤ) (x : Fr Q) (p : Plane) : S :=
  if lab G (ax v) x.1 = v then dev R (ax v) x (p.1 + per' G (ax v) x * m * p.2, p.2)
  else Pc R (ax v) x p

lemma continuous_shc (v : A ⊕ B) (m : ℤ) (x : Fr Q) : Continuous (shc R v m x) := by
  unfold shc; split_ifs <;> fun_prop

lemma shc_of {v : A ⊕ B} {x : Fr Q} (h : lab G (ax v) x.1 = v) (m : ℤ) (p : Plane) :
    shc R v m x p = dev R (ax v) x (p.1 + per' G (ax v) x * m * p.2, p.2) := by simp [shc, h]
lemma shc_of_not {v : A ⊕ B} {x : Fr Q} (h : ¬ lab G (ax v) x.1 = v) (m : ℤ) (p : Plane) :
    shc R v m x p = Pc R (ax v) x p := by simp [shc, h]

lemma shc_side (v : A ⊕ B) (m : ℤ) (x : Fr Q) {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : y = 0 ∨ y = 1) : shc R v m x (s, y) = P R (ax v) x (s, y) := by
  by_cases h : lab G (ax v) x.1 = v
  · rw [shc_of R h]
    rcases hy with rfl | rfl
    · simpa using dev_self R _ x hs mem01
    · simp only [mul_one]; rw [dev_per, dev_self R _ x hs mem11]
  · rw [shc_of_not R h, Pc_eq R _ _ ⟨hs, by rcases hy with rfl | rfl; exacts [mem01, mem11]⟩]

lemma inv_shc (v : A ⊕ B) (m : ℤ) : Inv G fun x p => shc R v m x (sw (ax v) p) := by
  refine Inv.of (ax v) (fun x p hp => ?_) (fun x y hy => ?_) (fun x s hs => ?_)
  · by_cases h : lab G (ax v) x.1 = v
    · rw [shc_of R h, shc_of R (x := halfTurn x) h, per'_turn]
      simp only [turnPt]
      rw [dev_turn R _ x (one_sub_mem hp.2)]
      conv_rhs => rw [← dev_per R _ x (-m)]
      congr 1; ext <;> simp <;> ring
    · rw [shc_of_not R h, shc_of_not R (x := halfTurn x) h, Pc_eq R _ _ hp,
        Pc_eq R _ _ (turnPt_mem hp), P_turn]
  · by_cases h : lab G (ax v) x.1 = v
    · have h' : lab G (ax v) (fwd G (ax v) x).1 = v := by rwa [lab_fwd]
      rw [shc_of R h, shc_of R h', per'_eq_of_lab (lab_fwd _ x)]
      have := dev_add_int R (ax v) x 1 (0 + per' G (ax v) x * m * y) y
      rw [zpow_one] at this
      simp only
      rw [← this]; congr 2; push_cast; ring
    · have h' : ¬ lab G (ax v) (fwd G (ax v) x).1 = v := by rwa [lab_fwd]
      rw [shc_of_not R h, shc_of_not R h', Pc_eq R _ _ ⟨mem11, hy⟩, Pc_eq R _ _ ⟨mem01, hy⟩,
        P_fwd R _ x hy]
  · rw [shc_side R v m x hs (.inr rfl), shc_side R v m _ hs (.inl rfl), P_up R _ x hs]

/-- The shear as a map of `S`. -/
def sh (v : A ⊕ B) (m : ℤ) : S → S := desc R fun x p => shc R v m x (sw (ax v) p)

lemma sh_P (v : A ⊕ B) (m : ℤ) (x : Fr Q) {p : Plane} (hp : p ∈ unitSq) :
    sh R v m (P R (ax v) x p) = shc R v m x p := desc_P _ (inv_shc R v m) x hp

lemma continuous_sh (v : A ⊕ B) (m : ℤ) : Continuous (sh R v m) :=
  continuous_of_cells R fun q => ((continuous_shc R v m (q, false)).comp
    ((continuous_sw (ax v)).comp continuous_clp)).congr fun p =>
      (desc_pt (R := R) (inv_shc R v m) (q, false) (clp_mem p)).symm

lemma sh_dev {v : A ⊕ B} {x : Fr Q} (h : lab G (ax v) x.1 = v) (m : ℤ) (s : ℝ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    sh R v m (dev R (ax v) x (s, y)) = dev R (ax v) x (s + per' G (ax v) x * m * y, y) := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add s
  have h' : lab G (ax v) ((fwd G (ax v) ^ k) x).1 = v := by rwa [lab_zpow]
  rw [dev_apply R _ x k hu hy, sh_P R v m _ ⟨hu, hy⟩, shc_of R h',
    per'_eq_of_lab (lab_zpow _ k x), ← dev_add_int]
  congr 2; ring

lemma sh_sh (v : A ⊕ B) (m : ℤ) (s : S) : sh R v (-m) (sh R v m s) = s := by
  obtain ⟨x, p, hp, rfl⟩ := exists_P R (ax v) s
  rw [sh_P R v m x hp]
  by_cases h : lab G (ax v) x.1 = v
  · rw [shc_of R h, sh_dev R h _ _ hp.2]
    convert dev_self R (ax v) x hp.1 hp.2 using 3
    push_cast; ring
  · rw [shc_of_not R h, Pc_eq R _ _ hp, sh_P R v _ x hp, shc_of_not R h, Pc_eq R _ _ hp]

/-- The shear about `v`. -/
def shear (v : A ⊕ B) : S ≃ₜ S where
  toFun := sh R v 1
  invFun := sh R v (-1)
  left_inv := sh_sh R v 1
  right_inv s := by simpa using sh_sh R v (-1) s
  continuous_toFun := continuous_sh R v 1
  continuous_invFun := continuous_sh R v (-1)

lemma shear_dev {v : A ⊕ B} {x : Fr Q} (h : lab G (ax v) x.1 = v) (s : ℝ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    shear R v (dev R (ax v) x (s, y)) = dev R (ax v) x (s + per' G (ax v) x * y, y) := by
  simpa [shear] using sh_dev R h 1 s hy

lemma shear_of_not {v : A ⊕ B} {x : Fr Q} (h : ¬ lab G (ax v) x.1 = v) {p : Plane}
    (hp : p ∈ unitSq) : shear R v (P R (ax v) x p) = P R (ax v) x p := by
  change sh R v 1 _ = _
  rw [sh_P R v 1 x hp, shc_of_not R h, Pc_eq R _ _ hp]

lemma shear_side (v : A ⊕ B) (x : Fr Q) {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : y = 0 ∨ y = 1) : shear R v (P R (ax v) x (s, y)) = P R (ax v) x (s, y) := by
  change sh R v 1 _ = _
  rw [sh_P R v 1 x ⟨hs, by rcases hy with rfl | rfl; exacts [mem01, mem11]⟩,
    shc_side R v 1 x hs hy]

lemma isShear (v : A ⊕ B) : R.IsShear v (shear R v) := by
  have key : ∀ x : Fr Q, G.label v x.1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      shear R v (dev R (ax v) x (s, t)) = dev R (ax v) x (s + G.len v * t, t) := by
    intro x hx s _ t ht
    have h := (lab_eq_iff v x.1).2 hx
    rw [shear_dev R h s ht, len_eq h]
  refine ⟨fun x hx s hs t ht => ?_, fun q hq p hp => ?_⟩
  · have h0 : 0 ≤ s + G.len v * t := add_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg _) ht.1)
    cases v with
    | inl a =>
      simp only
      rw [rowPt_eq R x hs.1 ht, rowPt_eq R x h0 ht]; exact key x hx s hs t ht
    | inr b =>
      simp only
      rw [colPt_eq R x hs.1 ht, colPt_eq R x h0 ht]; exact key x hx s hs t ht
  · have := shear_of_not R (x := (q, false)) (fun h => hq ((lab_eq_iff v q).1 h))
      (sw_mem (d := ax v) |>.2 hp)
    rwa [P, sw_sw] at this

/-! ### Core curves -/

lemma coreSet_eq (v : A ⊕ B) : R.coreSet v =
    {s | ∃ x : Fr Q, lab G (ax v) x.1 = v ∧ ∃ u ∈ Icc (0 : ℝ) 1, P R (ax v) x (u, 1 / 2) = s} := by
  ext s
  constructor
  · intro h
    cases v with
    | inl a =>
      simp only [HalfRealization.coreSet, mem_iUnion, mem_image] at h
      obtain ⟨q, hq, ⟨u, y⟩, ⟨hu, hy⟩, rfl⟩ := h
      simp only [mem_singleton_iff] at hy; subst hy
      exact ⟨(q, false), (lab_eq_iff _ q).2 hq, u, hu, rfl⟩
    | inr b =>
      simp only [HalfRealization.coreSet, mem_iUnion, mem_image] at h
      obtain ⟨q, hq, ⟨y, u⟩, ⟨hy, hu⟩, rfl⟩ := h
      simp only [mem_singleton_iff] at hy; subst hy
      exact ⟨(q, false), (lab_eq_iff _ q).2 hq, u, hu, rfl⟩
  · rintro ⟨x, hx, u, hu, rfl⟩
    have hx := (lab_eq_iff v x.1).1 hx
    obtain ⟨w, hw, e⟩ : ∃ w ∈ Icc (0 : ℝ) 1, P R (ax v) x (u, 1 / 2) = P R (ax v) (x.1, false) (w, 1 / 2) := by
      obtain ⟨q, _ | _⟩ := x
      · exact ⟨u, hu, rfl⟩
      · exact ⟨1 - u, one_sub_mem hu, (P_turn' R _ (q, false) _).trans (by norm_num [turnPt])⟩
    rw [e]
    cases v <;> simp only [HalfRealization.coreSet, mem_iUnion, mem_image]
    · exact ⟨x.1, hx, (w, 1 / 2), ⟨hw, rfl⟩, rfl⟩
    · exact ⟨x.1, hx, (1 / 2, w), ⟨rfl, hw⟩, rfl⟩

lemma nf_snd (d : Bool) (x : Fr Q) (p : Plane) : (nf G d x p).2.2 = p.2 := by
  unfold nf; split_ifs <;> rfl
lemma nf_lab (d : Bool) (x : Fr Q) (p : Plane) : lab G d (nf G d x p).1.1 = lab G d x.1 := by
  unfold nf; split_ifs <;> simp

lemma nf_sameCycle (d : Bool) (x : Fr Q) (p : Plane) : (fwd G d).SameCycle (nf G d x p).1 x := by
  unfold nf; split_ifs
  exacts [Equiv.Perm.sameCycle_apply_left.2 .rfl, .rfl]

variable {R} in
lemma lab_eq_of_P_eq (d : Bool) {x y : Fr Q} {p r : Plane} (hp : p ∈ unitSq) (hr : r ∈ unitSq)
    (h2 : p.2 ∈ Ioo (0 : ℝ) 1) (h : P R d x p = P R d y r) : lab G d y.1 = lab G d x.1 := by
  rw [← nf_lab d y r]
  rcases (nf_eq_of_P_eq d hp hr h2 h).2 with e | e <;> rw [e, nf_lab] <;> rfl

variable {R} in
/-- A point on the core of `v`. -/
lemma mem_coreSet {v : A ⊕ B} {x : Fr Q} {p : Plane} (hp : p ∈ unitSq) :
    P R (ax v) x p ∈ R.coreSet v ↔ p.2 = 1 / 2 ∧ lab G (ax v) x.1 = v := by
  rw [coreSet_eq]
  refine ⟨?_, fun ⟨h, h'⟩ => ⟨x, h', p.1, hp.1, by rw [← h]⟩⟩
  rintro ⟨y, hy, u, hu, e⟩
  have hp' : ((u, 1 / 2) : Plane) ∈ unitSq := ⟨hu, half_mem⟩
  refine ⟨?_, (lab_eq_of_P_eq _ hp' hp half_mem' e).trans hy⟩
  rw [← nf_snd (G := G) (ax v) x p]
  rcases (nf_eq_of_P_eq _ hp' hp half_mem' e).2 with e | e <;> rw [e, nf_snd]
  norm_num [turnPt]

/-- Position along the developed cylinder, in `[0, n)`. -/
lemma dev_decomp (d : Bool) (x : Fr Q) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (per' G d x)) :
    ∃ i < per' G d x, ∃ u ∈ Ico (0 : ℝ) 1, s = i + u := by
  refine ⟨⌊s⌋₊, (Nat.floor_lt hs.1).2 hs.2, s - ⌊s⌋₊, ⟨sub_nonneg.2 (Nat.floor_le hs.1), ?_⟩, by ring⟩
  linarith [Nat.lt_floor_add_one s]

lemma sameCycle_iterate (d : Bool) (x : Fr Q) (i : ℕ) : (fwd G d).SameCycle x ((fwd G d)^[i] x) :=
  ⟨i, zpow_nat_apply _ _ _⟩

variable {R} in
lemma dev_inj (d : Bool) (x : Fr Q) {s t y : ℝ} (hs : s ∈ Ico (0 : ℝ) (per' G d x))
    (ht : t ∈ Ico (0 : ℝ) (per' G d x)) (hy : y ∈ Ioo (0 : ℝ) 1)
    (h : dev R d x (s, y) = dev R d x (t, y)) : s = t := by
  obtain ⟨i, hi, u, hu, rfl⟩ := dev_decomp d x hs
  obtain ⟨j, hj, w, hw, rfl⟩ := dev_decomp d x ht
  have hy' := Ioo_subset_Icc_self hy
  rw [dev_nat R d x i (Ico_subset_Icc_self hu) hy', dev_nat R d x j (Ico_subset_Icc_self hw) hy'] at h
  obtain ⟨-, e | e⟩ := nf_eq_of_P_eq d ⟨Ico_subset_Icc_self hu, hy'⟩ ⟨Ico_subset_Icc_self hw, hy'⟩ hy h
  · rw [nf_of_ne (G := G) d _ (p := (u, y)) hu.2.ne, nf_of_ne (G := G) d _ (p := (w, y)) hw.2.ne] at e
    simp only [Prod.mk.injEq] at e
    rw [iterate_inj d x hj hi (congrArg Prod.fst e.1), e.2.1]
  · rw [nf_of_ne (G := G) d _ (p := (w, y)) hw.2.ne] at e
    have c := (sameCycle_iterate (G := G) d x i).symm.trans (sameCycle_iterate d x j)
    rw [(Prod.mk.inj e).1] at c
    exact (not_sameCycle_turn d _ (c.trans (nf_sameCycle d _ _))).elim

/-- The core curve of `v`. -/
def core (v : A ⊕ B) : Loop S :=
  mkLoop (fun t => dev R (ax v) (base G v) (per' G (ax v) (base G v) * t, 1 / 2)) (by fun_prop)
    fun t => by simp only [mul_add, mul_one, dev_add_per]

lemma core_apply (v : A ⊕ B) (t : ℝ) :
    core R v t = dev R (ax v) (base G v) (per' G (ax v) (base G v) * t, 1 / 2) :=
  mkLoop_apply _ _ _ _

lemma fract_mul_mem {n : ℕ} (hn : 0 < n) (t : ℝ) : (n : ℝ) * Int.fract t ∈ Ico (0 : ℝ) n :=
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  ⟨mul_nonneg hn.le (Int.fract_nonneg t), mul_lt_of_lt_one_right hn (Int.fract_lt_one t)⟩

lemma injective_core (v : A ⊕ B) : Injective (core R v) := by
  intro a b h
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
  change core R v s = core R v t at h
  change (s : UnitAddCircle) = t
  rw [← coe_fract s, ← coe_fract t] at h ⊢
  rw [core_apply, core_apply] at h
  have hn := per'_pos (G := G) (ax v) (base G v)
  rw [mul_left_cancel₀ (by positivity) (dev_inj _ _ (fract_mul_mem hn s) (fract_mul_mem hn t)
    half_mem' h)]

lemma range_core (v : A ⊕ B) : range (core R v) = R.coreSet v := by
  rw [coreSet_eq]
  set x := base G v
  set n := per' G (ax v) x
  have hx : lab G (ax v) x.1 = v := lab_base v
  have hn : (0 : ℝ) < n := by exact_mod_cast per'_pos (G := G) (ax v) x
  ext s
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    change ∃ y : Fr Q, _ ∧ ∃ u ∈ _, _ = core R v t
    rw [core_apply]
    obtain ⟨k, u, hu, e⟩ := exists_int_add (n * t)
    exact ⟨(fwd G (ax v) ^ k) x, by rwa [lab_zpow], u, hu, by rw [e, dev_apply R _ _ k hu half_mem]⟩
  · rintro ⟨y, hy, u, hu, rfl⟩
    obtain ⟨i, -, e⟩ := exists_iterate (G := G) (x := x) (hy.trans hx.symm)
    have key : ∃ w ∈ Icc (0 : ℝ) 1, P R (ax v) ((fwd G (ax v))^[i] x) (w, 1 / 2) =
        P R (ax v) y (u, 1 / 2) := by
      generalize (fwd G (ax v))^[i] x = z at e
      obtain ⟨q, b⟩ := y; obtain ⟨q', c⟩ := z
      simp only at e; subst e
      by_cases hb : b = c
      · subst hb; exact ⟨u, hu, rfl⟩
      · refine ⟨1 - u, one_sub_mem hu, ?_⟩
        have : (q', c) = halfTurn (q', b) := by cases b <;> cases c <;> simp_all [halfTurn]
        rw [this, P_turn']; norm_num [turnPt]
    obtain ⟨w, hw, e'⟩ := key
    refine ⟨((i + w) / n : ℝ), ?_⟩
    rw [core_apply, mul_div_cancel₀ _ hn.ne', dev_nat R _ _ i hw half_mem, e']

lemma carries_core : R.Carries (core R) := fun v => ⟨injective_core R v, range_core R v⟩

end
end Fried.Growth
