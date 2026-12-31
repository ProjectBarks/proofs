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

public import Fried.Geometry

/-! Plane geometry of a periodic band `L(s) + t e`, where the sides of the chain `L` lie in the
quadrant `(+, +)` and the crossing side `e` in the quadrant `(+, -)`. Replacing `e` by
`e - k V`, `V` the period of `L`, sweeps out the same band. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Anosov

open Set Filter Topology
open Finset (range sum_congr sum_eq_zero mem_range sum_add_distrib mul_sum sum_pos sum_lt_sum)

noncomputable section

/-! ### Gluing over unit intervals -/

/-- A function continuous on every unit interval is continuous. -/
lemma cont_of_Icc {Y : Type} [TopologicalSpace Y] {g : ℝ → Y}
    (h : ∀ i : ℤ, ContinuousOn g (Icc (i : ℝ) (i + 1))) : Continuous g := by
  refine continuous_of_cover_nhds (s := fun i : ℤ => Icc (i : ℝ) (i + 1) ∪ Icc ((i + 1 : ℤ) : ℝ) ((i + 1 : ℤ) + 1))
    (fun x => ⟨⌊x⌋ - 1, ?_⟩) fun i => (h i).union_of_isClosed (h (i + 1)) isClosed_Icc isClosed_Icc
  refine mem_of_superset (Icc_mem_nhds (a := (⌊x⌋ : ℝ) - 1) (b := ⌊x⌋ + 1)
    (by linarith [Int.floor_le x]) (Int.lt_floor_add_one x)) fun y hy => ?_
  push_cast
  rcases le_total y ⌊x⌋ with h | h
  · exact Or.inl ⟨hy.1, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith [hy.2]⟩

/-- The same for a function on the strip. -/
lemma contOn_of_Icc {Y : Type} [TopologicalSpace Y] {g : Plane → Y}
    (h : ∀ i : ℤ, ContinuousOn g (Icc (i : ℝ) (i + 1) ×ˢ Icc 0 1)) : ContinuousOn g strip := by
  intro z hz
  set i := ⌊z.1⌋ - 1
  have hc := (h i).union_of_isClosed (h (i + 1)) (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc)
  refine (hc z ?_).mono_of_mem_nhdsWithin ?_
  · right; simp only [i]; push_cast; exact ⟨⟨by linarith [Int.floor_le z.1], by linarith [Int.lt_floor_add_one z.1]⟩, hz⟩
  · have h1 : Icc ((⌊z.1⌋ : ℝ) - 1) (⌊z.1⌋ + 1) ∈ 𝓝 z.1 :=
      Icc_mem_nhds (by linarith [Int.floor_le z.1]) (Int.lt_floor_add_one z.1)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.preimage_mem_nhds h1)] with y hy hy'
    simp only [i]; push_cast
    rcases le_total y.1 ⌊z.1⌋ with h | h
    · exact Or.inl ⟨⟨hy'.1, by linarith⟩, hy⟩
    · exact Or.inr ⟨⟨by linarith, by linarith [hy'.2]⟩, hy⟩

/-! ### Quasi-periodic increasing functions -/

/-- `g (s + c) = g s + P`. -/
def QuasiPer (g : ℝ → ℝ) (c P : ℝ) : Prop := ∀ s, g (s + c) = g s + P

lemma QuasiPer.int {g : ℝ → ℝ} {c P : ℝ} (h : QuasiPer g c P) (m : ℤ) (s : ℝ) :
    g (s + m * c) = g s + m * P := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [Int.cast_add, Int.cast_one, add_mul, add_mul, one_mul, one_mul, ← add_assoc, h, ih]; ring
  | pred m ih =>
    have := h (s + ((-(m : ℤ) - 1 : ℤ) : ℝ) * c)
    rw [show s + ((-(m : ℤ) - 1 : ℤ) : ℝ) * c + c = s + ((-(m : ℤ) : ℤ) : ℝ) * c by push_cast; ring, ih] at this
    push_cast at this ⊢; linarith

lemma QuasiPer.symm {g : ℝ ≃o ℝ} {c P : ℝ} (h : QuasiPer g c P) : QuasiPer g.symm P c := fun u => by
  apply g.injective; rw [h]; simp

lemma exists_decomp {c : ℝ} (hc : 0 < c) (s : ℝ) : ∃ m : ℤ, s - m * c ∈ Ico 0 c :=
  ⟨⌊s / c⌋, by
    have h1 := Int.floor_le (s / c); have h2 := Int.lt_floor_add_one (s / c)
    rw [le_div_iff₀ hc] at h1; rw [div_lt_iff₀ hc] at h2
    constructor <;> linarith⟩

/-- An increasing quasi-periodic function as an order isomorphism. -/
def quasiIso (g : ℝ → ℝ) {c P : ℝ} (hc : 0 < c) (hP : 0 < P) (hq : QuasiPer g c P)
    (hg : Continuous g) (hm : StrictMonoOn g (Icc 0 c)) : ℝ ≃o ℝ :=
  have hmono : StrictMono g := by
    intro s t hst
    obtain ⟨m, h1⟩ := exists_decomp hc s
    obtain ⟨m', h2⟩ := exists_decomp hc t
    have e1 := hq.int m (s - m * c); have e2 := hq.int m' (t - m' * c)
    rw [sub_add_cancel] at e1 e2
    rw [e1, e2]
    rcases lt_trichotomy m m' with h | rfl | h
    · have a1 := hm.monotoneOn (Ico_subset_Icc_self h1) ⟨hc.le, le_rfl⟩ h1.2.le
      have a2 := hm.monotoneOn ⟨le_rfl, hc.le⟩ (Ico_subset_Icc_self h2) h2.1
      have a3 := hm (Ico_subset_Icc_self h1) ⟨hc.le, le_rfl⟩ h1.2
      have a4 := hq 0; rw [zero_add] at a4
      have a5 : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
      nlinarith
    · have := hm (Ico_subset_Icc_self h1) (Ico_subset_Icc_self h2) (by linarith); linarith
    · have a5 : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
      nlinarith [h1.1, h2.2]
  hmono.orderIsoOfSurjective g fun u => by
    obtain ⟨m, h1⟩ := exists_decomp hP (u - g 0)
    refine mem_range_of_exists_le_of_exists_ge hg ⟨0 + m * c, ?_⟩ ⟨0 + ((m + 1 : ℤ) : ℝ) * c, ?_⟩
    · rw [hq.int]; linarith [h1.1]
    · rw [hq.int]; push_cast; linarith [h1.2]

lemma quasiIso_apply (g : ℝ → ℝ) {c P : ℝ} (hc : 0 < c) (hP : 0 < P) (hq : QuasiPer g c P)
    (hg : Continuous g) (hm : StrictMonoOn g (Icc 0 c)) (s : ℝ) : quasiIso g hc hP hq hg hm s = g s := rfl

/-! ### Piecewise linear functions -/

/-- Clamp to `[0, 1]`. -/
def ramp (x : ℝ) : ℝ := max 0 (min 1 x)

lemma ramp_of_nonpos {x : ℝ} (h : x ≤ 0) : ramp x = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by simp [ramp, h]
lemma ramp_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : ramp x = x := by
  rw [ramp, min_eq_right h.2, max_eq_right h.1]

lemma cont_ramp : Continuous ramp := by unfold ramp; fun_prop

/-- Piecewise linear function on `[0, n]` with slopes `a i`. -/
def plBase (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ := ∑ i ∈ range n, a i * ramp (s - i)

/-- Its total increment. -/
def plPer (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a i

lemma plBase_zero (a : ℕ → ℝ) (n : ℕ) : plBase a n 0 = 0 :=
  sum_eq_zero fun i _ => by rw [ramp_of_nonpos (by simp), mul_zero]

lemma plBase_top (a : ℕ → ℝ) (n : ℕ) : plBase a n n = plPer a n :=
  sum_congr rfl fun i hi => by
    have : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hi
    rw [ramp_of_one_le (by linarith), mul_one]

lemma plBase_seg (a : ℕ → ℝ) {n i : ℕ} (hi : i < n) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    plBase a n (i + r) = plBase a n i + r * a i := by
  have : r * a i = ∑ j ∈ range n, if j = i then r * a i else 0 := by simp [hi]
  rw [plBase, plBase, this, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [ramp_of_one_le (by linarith [hr.1]), ramp_of_one_le (by linarith)]; simp [h.ne]
  · rw [add_sub_cancel_left, ramp_of_mem hr, sub_self, ramp_of_nonpos le_rfl]; simp; ring
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [ramp_of_nonpos (by linarith [hr.2]), ramp_of_nonpos (by linarith)]; simp [h.ne']

lemma plBase_lin (a b : ℕ → ℝ) (u v : ℝ) (n : ℕ) (s : ℝ) :
    plBase (fun i => u * a i + v * b i) n s = u * plBase a n s + v * plBase b n s := by
  simp only [plBase, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma plPer_lin (a b : ℕ → ℝ) (u v : ℝ) (n : ℕ) :
    plPer (fun i => u * a i + v * b i) n = u * plPer a n + v * plPer b n := by
  simp only [plPer, mul_sum, ← sum_add_distrib]

lemma plPer_pos {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (ha : ∀ i < n, 0 < a i) : 0 < plPer a n :=
  sum_pos (fun i hi => ha i (mem_range.1 hi)) ⟨0, mem_range.2 hn⟩

lemma plBase_mono {a : ℕ → ℝ} {n : ℕ} (ha : ∀ i < n, 0 < a i) : StrictMonoOn (plBase a n) (Icc 0 n) := by
  intro s hs t ht hst
  have hn : 0 < n := by exact_mod_cast hs.1.trans_lt (hst.trans_le ht.2)
  refine sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (ha i (mem_range.1 hi)).le) ?_
  refine ⟨⌊s⌋₊, mem_range.2 ((Nat.floor_lt hs.1).2 (hst.trans_le ht.2)),
    mul_lt_mul_of_pos_left ?_ (ha _ ((Nat.floor_lt hs.1).2 (hst.trans_le ht.2)))⟩
  have h1 := Nat.floor_le hs.1; have h2 := Nat.lt_floor_add_one s
  rw [ramp_of_mem (x := s - _) ⟨by linarith, by linarith⟩]
  exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))

/-- Quasi-periodic extension. -/
def pl (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ := ⌊s / n⌋ * plPer a n + plBase a n (s - ⌊s / n⌋ * n)

variable {n : ℕ}

lemma pl_eq (a : ℕ → ℝ) (hn : 0 < n) (m : ℤ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) n) :
    pl a n (r + m * n) = m * plPer a n + plBase a n r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hr.2.lt_or_eq with h | h
  · have : ⌊(r + m * n) / n⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ hn', div_lt_iff₀ hn']; constructor <;> linarith [hr.1]
    rw [pl, this, add_sub_cancel_right]
  · have : ⌊(r + m * n) / n⌋ = m + 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hn', div_lt_iff₀ hn']; push_cast; constructor <;> linarith
    rw [pl, this, show r + m * n - ((m + 1 : ℤ) : ℝ) * n = 0 by push_cast; linarith, plBase_zero, h,
      plBase_top]; push_cast; ring

lemma pl_decomp (hn : 0 < n) (s : ℝ) : ∃ m : ℤ, ∃ r ∈ Icc (0 : ℝ) n, s = r + m * n := by
  obtain ⟨m, h⟩ := exists_decomp (c := n) (by exact_mod_cast hn) s
  exact ⟨m, _, Ico_subset_Icc_self h, by ring⟩

lemma pl_quasi (a : ℕ → ℝ) (hn : 0 < n) : QuasiPer (pl a n) n (plPer a n) := fun s => by
  obtain ⟨m, r, hr, rfl⟩ := pl_decomp hn s
  rw [show r + m * n + n = r + ((m + 1 : ℤ) : ℝ) * n by push_cast; ring, pl_eq a hn _ hr, pl_eq a hn _ hr]
  push_cast; ring

lemma pl_lin (a b : ℕ → ℝ) (u v : ℝ) (n : ℕ) (s : ℝ) :
    pl (fun i => u * a i + v * b i) n s = u * pl a n s + v * pl b n s := by
  rw [pl, pl, pl, plBase_lin, plPer_lin]; ring

lemma exists_seg (hn : 0 < n) (j : ℤ) : ∃ m : ℤ, ∃ i < n, j = i + m * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨j / n, (j % n).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos j hn'; omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg j hn'.ne'), mul_comm]; exact (Int.emod_add_mul_ediv j n).symm

lemma pl_seg (a : ℕ → ℝ) (hn : 0 < n) {j m : ℤ} {i : ℕ} (hi : i < n) (hj : j = i + m * n) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : pl a n (j + r) = pl a n j + r * a i := by
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have e : (j : ℝ) = i + m * n := by exact_mod_cast hj
  rw [e, pl_eq a hn m ⟨by positivity, by linarith⟩, add_right_comm,
    pl_eq a hn m ⟨by linarith [hr.1, (Nat.cast_nonneg i : (0:ℝ) ≤ i)], by linarith [hr.2]⟩,
    plBase_seg a hi hr]; ring

lemma cont_pl (a : ℕ → ℝ) (hn : 0 < n) : Continuous (pl a n) := by
  refine cont_of_Icc fun j => ?_
  obtain ⟨m, i, hi, hj⟩ := exists_seg hn j
  refine ContinuousOn.congr (f := fun s => pl a n j + (s - j) * a i) (by fun_prop) fun s hs => ?_
  have := pl_seg a hn hi hj (r := s - j) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rwa [add_sub_cancel] at this

/-- The quasi-periodic piecewise linear function as an order isomorphism. -/
def plIso (a : ℕ → ℝ) (hn : 0 < n) (ha : ∀ i < n, 0 < a i) : ℝ ≃o ℝ :=
  quasiIso (pl a n) (by exact_mod_cast hn) (plPer_pos hn ha) (pl_quasi a hn) (cont_pl a hn)
    fun s hs t ht hst => by
      have e1 := pl_eq a hn 0 hs; have e2 := pl_eq a hn 0 ht
      simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at e1 e2
      rw [e1, e2]; exact plBase_mono ha hs ht hst

/-! ### Bands -/

/-- A periodic chain of `n` sides in the quadrant `(+, +)`. -/
structure Chain where
  n : ℕ
  n_pos : 0 < n
  d : ℕ → Plane
  d_pos : ∀ i < n, 0 < (d i).1 ∧ 0 < (d i).2

/-- Crossing sides lie in the quadrant `(+, -)`. -/
def Cross (e : Plane) : Prop := 0 < e.1 ∧ e.2 < 0

/-- `det(e, z)`. -/
def det (e z : Plane) : ℝ := e.1 * z.2 + (-e.2) * z.1

lemma det_pos {e d : Plane} (he : Cross e) (hd : 0 < d.1 ∧ 0 < d.2) : 0 < det e d := by
  unfold det; have := he.1; have := he.2; have := hd.1; have := hd.2
  nlinarith [mul_pos he.1 hd.2, mul_pos (neg_pos.2 he.2) hd.1]

namespace Chain
variable (C : Chain)

/-- The period. -/
def V : Plane := (plPer (fun i => (C.d i).1) C.n, plPer (fun i => (C.d i).2) C.n)

/-- The chain. -/
def L (s : ℝ) : Plane := (pl (fun i => (C.d i).1) C.n s, pl (fun i => (C.d i).2) C.n s)

lemma V_pos : 0 < C.V.1 ∧ 0 < C.V.2 :=
  ⟨plPer_pos C.n_pos fun i h => (C.d_pos i h).1, plPer_pos C.n_pos fun i h => (C.d_pos i h).2⟩

lemma L_add (m : ℤ) (s : ℝ) : C.L (s + m * C.n) = C.L s + (m : ℝ) • C.V := by
  simp only [L, V, (pl_quasi _ C.n_pos).int m s]; ext <;> simp

lemma L_seg (j : ℤ) : ∃ i < C.n, j % C.n = i ∧ ∀ r ∈ Icc (0 : ℝ) 1, C.L (j + r) = C.L j + r • C.d i := by
  obtain ⟨m, i, hi, hj⟩ := exists_seg C.n_pos j
  refine ⟨i, hi, ?_, fun r hr => ?_⟩
  · rw [hj, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · simp only [L, pl_seg _ C.n_pos hi hj hr]; ext <;> simp

lemma cont_L : Continuous C.L := (cont_pl _ C.n_pos).prodMk (cont_pl _ C.n_pos)

/-- First coordinate of the chain. -/
def A : ℝ ≃o ℝ := plIso (fun i => (C.d i).1) C.n_pos fun i h => (C.d_pos i h).1

lemma A_apply (s : ℝ) : C.A s = (C.L s).1 := rfl

lemma A_quasi : QuasiPer C.A C.n C.V.1 := pl_quasi _ C.n_pos

variable {e : Plane} (he : Cross e)

/-- `det(e, L s)`. -/
def U : ℝ ≃o ℝ := plIso (fun i => det e (C.d i)) C.n_pos fun i h => det_pos he (C.d_pos i h)

lemma U_apply (s : ℝ) : C.U he s = det e (C.L s) := pl_lin _ _ _ _ _ _

lemma U_quasi : QuasiPer (C.U he) C.n (det e C.V) := by
  have := pl_quasi (fun i => det e (C.d i)) C.n_pos
  unfold det at this ⊢; rw [plPer_lin] at this; exact this

/-- The parametrization of the band. -/
def Φ (e : Plane) (z : Plane) : Plane := C.L z.1 + z.2 • e

/-- Its inverse. -/
def Ψ (w : Plane) : Plane :=
  ((C.U he).symm (det e w), (w.1 - (C.L ((C.U he).symm (det e w))).1) / e.1)

lemma cont_Φ (e : Plane) : Continuous (C.Φ e) :=
  (C.cont_L.comp continuous_fst).add (continuous_snd.smul continuous_const)

lemma cont_Ψ : Continuous (C.Ψ he) := by
  have h1 : Continuous fun w => (C.U he).symm (det e w) :=
    (C.U he).symm.continuous.comp (by unfold det; fun_prop)
  exact h1.prodMk ((continuous_fst.sub (C.cont_L.comp h1).fst).div_const _)

include he in
lemma det_Φ (z : Plane) : det e (C.Φ e z) = C.U he z.1 := by
  rw [U_apply]; simp only [Φ, det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma Ψ_Φ (z : Plane) : C.Ψ he (C.Φ e z) = z := by
  simp only [Ψ, C.det_Φ he, OrderIso.symm_apply_apply]
  ext
  · rfl
  · simp only [Φ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [he.1.ne']; ring

lemma Φ_Ψ (w : Plane) : C.Φ e (C.Ψ he w) = w := by
  have h := (C.U he).apply_symm_apply (det e w)
  rw [U_apply] at h
  have h0 := he.1.ne'
  simp only [Φ, Ψ]
  generalize C.L ((C.U he).symm (det e w)) = l at h ⊢
  ext
  · simp; field_simp; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    unfold det at h
    apply mul_left_cancel₀ h0
    field_simp
    linear_combination h

lemma Φ_add (e : Plane) (m : ℤ) (z : Plane) : C.Φ e (z.1 + m * C.n, z.2) = C.Φ e z + (m : ℝ) • C.V := by
  simp only [Φ, L_add]; abel

lemma Ψ_add (m : ℤ) (w : Plane) : C.Ψ he (w + (m : ℝ) • C.V) = ((C.Ψ he w).1 + m * C.n, (C.Ψ he w).2) := by
  conv_lhs => rw [← C.Φ_Ψ he w, ← Φ_add]
  exact C.Ψ_Φ he _

/-- The graph of the chain. -/
def Γ (x : ℝ) : ℝ := (C.L (C.A.symm x)).2

lemma Γ_add (m : ℤ) (x : ℝ) : C.Γ (x + m * C.V.1) = C.Γ x + m * C.V.2 := by
  rw [Γ, Γ, C.A_quasi.symm.int, L_add]; simp

lemma sign_aux (w : Plane) :
    (0 ≤ (C.Ψ he w).2 ↔ w.2 ≤ C.Γ w.1) ∧ ((C.Ψ he w).2 ≤ 0 ↔ C.Γ w.1 ≤ w.2) := by
  obtain ⟨⟨s, t⟩, rfl⟩ : ∃ z, C.Φ e z = w := ⟨_, C.Φ_Ψ he w⟩
  rw [Ψ_Φ]
  set s1 := C.A.symm (C.Φ e (s, t)).1
  have h1 : (C.L s1).1 = (C.L s).1 + t * e.1 := C.A.apply_symm_apply _
  have h2 : C.U he s1 - C.U he s = e.1 * (C.Γ (C.Φ e (s, t)).1 - (C.Φ e (s, t)).2) := by
    rw [← C.det_Φ he (s, t), U_apply]
    change det e (C.L s1) - _ = e.1 * ((C.L s1).2 - _)
    unfold det; rw [h1]; simp only [Φ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  have k1 : s ≤ s1 ↔ 0 ≤ t := by
    rw [← C.A.le_iff_le, A_apply, A_apply, h1, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_right he.1]
  have k2 : s1 ≤ s ↔ t ≤ 0 := by
    rw [← C.A.le_iff_le, A_apply, A_apply, h1]
    constructor <;> intro h <;> nlinarith [he.1]
  rw [← k1, ← k2, ← (C.U he).le_iff_le, ← (C.U he).le_iff_le (x := s1), ← sub_nonneg (a := C.U he s1),
    ← sub_nonpos (a := C.U he s1), h2]
  constructor <;> constructor <;> intro h <;> nlinarith [he.1]

lemma Ψ_sub (w : Plane) : (C.Ψ he (w - e)).2 = (C.Ψ he w).2 - 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, C.Φ e z = w := ⟨_, C.Φ_Ψ he w⟩
  rw [show C.Φ e z - e = C.Φ e (z.1, z.2 - 1) by simp only [Φ, sub_smul, one_smul]; abel, Ψ_Φ, Ψ_Φ]

/-- The band described intrinsically. -/
lemma mem_iff (w : Plane) :
    C.Ψ he w ∈ strip ↔ w.2 ≤ C.Γ w.1 ∧ C.Γ (w.1 - e.1) + e.2 ≤ w.2 := by
  have h := (C.sign_aux he (w - e)).2
  rw [Ψ_sub, sub_nonpos] at h
  change (0 ≤ _ ∧ _ ≤ 1) ↔ _
  rw [(C.sign_aux he w).1, h]; simp only [Prod.fst_sub, Prod.snd_sub, le_sub_iff_add_le]

/-! ### Re-cutting -/

/-- The re-cutting map in band coordinates. -/
def cut (e : Plane) {e' : Plane} (he' : Cross e') (z : Plane) : Plane := C.Ψ he' (C.Φ e z)

lemma cont_cut (e : Plane) {e' : Plane} (he' : Cross e') : Continuous (C.cut e he') :=
  (C.cont_Ψ he').comp (C.cont_Φ e)

lemma cut_add (e : Plane) {e' : Plane} (he' : Cross e') (m : ℤ) (z : Plane) :
    C.cut e he' (z.1 + m * C.n, z.2) = ((C.cut e he' z).1 + m * C.n, (C.cut e he' z).2) := by
  rw [cut, Φ_add, Ψ_add]; rfl

lemma cut_cut {e' : Plane} (he' : Cross e') (z : Plane) : C.cut e' he (C.cut e he' z) = z := by
  rw [cut, cut, Φ_Ψ, Ψ_Φ]

lemma cut_self (z : Plane) : C.cut e he z = z := C.Ψ_Φ he z

lemma cut_bot (e : Plane) {e' : Plane} (he' : Cross e') (s : ℝ) : C.cut e he' (s, 0) = (s, 0) := by
  rw [cut, show C.Φ e (s, 0) = C.Φ e' (s, 0) by simp [Φ], Ψ_Φ]

variable {e' : Plane} (he' : Cross e') {k : ℤ} (hk : e' = e - (k : ℝ) • C.V)
include hk

lemma cut_top (s : ℝ) : C.cut e he' (s, 1) = (s + k * C.n, 1) := by
  rw [cut, show C.Φ e (s, 1) = C.Φ e' (s + k * C.n, 1) by
    simp only [Φ, L_add, one_smul, hk]; abel, Ψ_Φ]

include he in
lemma cut_mem {z : Plane} (hz : z ∈ strip) : C.cut e he' z ∈ strip := by
  rw [cut, mem_iff]
  rw [← C.Ψ_Φ he z, mem_iff] at hz
  refine ⟨hz.1, ?_⟩
  have := hz.2
  rw [hk]; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (C.Φ e z).1 - (e.1 - k * C.V.1) = (C.Φ e z).1 - e.1 + k * C.V.1 by ring, Γ_add]
  linarith

include he in
/-- Interior points go to interior points. -/
lemma cut_mem_open {z : Plane} (hz : z ∈ openStrip) : C.cut e he' z ∈ openStrip := by
  have hm := C.cut_mem he he' hk (z := z) ⟨hz.1.le, hz.2.le⟩
  have hk' : e = e' - ((-k : ℤ) : ℝ) • C.V := by rw [hk]; push_cast; simp
  have hb := C.cut_cut he he' z
  generalize C.cut e he' z = w at hm hb
  obtain ⟨s, t⟩ := w
  refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
  · rintro (rfl : 0 = t); rw [cut_bot] at hb; subst hb; exact lt_irrefl _ hz.1
  · rintro (rfl : t = 1); rw [C.cut_top he hk'] at hb; subst hb; exact lt_irrefl _ hz.2

end Chain

end

end Fried.Anosov
