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

public import Fried.Surface.Realize
public import Fried.Anosov.Lane
public import Fried.Growth.Graph
public import Fried.Final.Basic

/-! Core curves of the lanes of a realized gluing, and their dual circle-valued maps. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Surface

open Set Filter Topology
open Fried.Anosov (Lane rows cols pl plPer plBase)
open Fried.Growth (W IsLift mkLoop mkLoop_apply)

noncomputable section

variable {A B Q I : Type} {G : Fried.Gluing A B Q}

lemma half_inner : Space.Inner (1 / 2) := ⟨by norm_num, by norm_num⟩

/-- A lane with the description of identifications in its interior. -/
structure Side (G : Fried.Gluing A B Q) (I : Type) where
  L : Lane G I
  cases : ∀ {q r : Q} {s t : ℝ} {z : Plane}, s ∈ Icc (0 : ℝ) 1 → Space.Inner t → z ∈ unitSq →
    Space.pt G q (L.sw (s, t)) = Space.pt G r z →
    (L.sw z).2 = t ∧ ((q = r ∧ (L.sw z).1 = s) ∨ (s = 1 ∧ (L.sw z).1 = 0 ∧ r = L.next q) ∨
      (s = 0 ∧ (L.sw z).1 = 1 ∧ q = L.next r))
  /-- The oriented coordinate across the annulus. -/
  acr : ℝ → ℝ
  acr_acr : ∀ t, acr (acr t) = t
  acr_mem : ∀ t, acr t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1
  acr_inner : ∀ t, Space.Inner (acr t) ↔ Space.Inner t
  acr_half : acr (1 / 2) = 1 / 2
  cont_acr : Continuous acr
  /-- The linear part of `(θ, t) ↦ sw (n θ, acr t)`. -/
  M : ℝ → Mat2
  c : Plane
  M_det : ∀ n : ℝ, 0 < n → 0 < (M n).det
  M_act : ∀ n z, act (M n) z + c = L.sw (n * z.1, acr z.2)
  /-- The shear profile in annulus coordinates. -/
  τ : ℝ → ℝ
  cont_τ : Continuous τ
  τ0 : τ 0 = 0
  τ1 : τ 1 = if (L.vec (L.lab G.nonempty.some)).isLeft then 1 else -1
  τ_eq : ∀ t, ∃ m : ℤ, acr t = τ t + m

def hside (G : Fried.Gluing A B Q) : Side G A where
  L := rows G
  cases {q r s t z} hs ht hz h := by
    obtain ⟨x, y⟩ := z
    show y = t ∧ _
    rcases Space.pt_eq_cases (x := s) (y := t) ⟨hs, ht.1.le, ht.2.le⟩ hz (Or.inr ht) h with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    · exact absurd ht.2 (lt_irrefl _)
    · exact absurd ht.1 (lt_irrefl _)
  acr t := t
  acr_acr _ := rfl
  acr_mem _ := Iff.rfl
  acr_inner _ := Iff.rfl
  acr_half := rfl
  cont_acr := continuous_id
  M n := !![n, 0; 0, 1]
  c := 0
  M_det n hn := by simpa [det_mat2] using hn
  M_act n z := by simp [act, rows]
  τ t := t
  cont_τ := continuous_id
  τ0 := rfl
  τ1 := rfl
  τ_eq t := ⟨0, by simp⟩

def vside (G : Fried.Gluing A B Q) : Side G B where
  L := cols G
  cases {q r s t z} hs ht hz h := by
    obtain ⟨x, y⟩ := z
    show x = t ∧ ((q = r ∧ y = s) ∨ (s = 1 ∧ y = 0 ∧ r = G.up q) ∨ (s = 0 ∧ y = 1 ∧ q = G.up r))
    rcases Space.pt_eq_cases (x := t) (y := s) ⟨⟨ht.1.le, ht.2.le⟩, hs⟩ hz (Or.inl ht) h with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd ht.2 (lt_irrefl _)
    · exact absurd ht.1 (lt_irrefl _)
    · exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  acr t := 1 - t
  acr_acr _ := by ring
  acr_mem t := by simp only [mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  acr_inner t := by unfold Space.Inner; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  acr_half := by norm_num
  cont_acr := by fun_prop
  M n := !![0, -1; n, 0]
  c := (1, 0)
  M_det n hn := by simpa [det_mat2] using hn
  M_act n z := by ext <;> simp [act, cols]; ring
  τ t := -t
  cont_τ := by fun_prop
  τ0 := by simp
  τ1 := rfl
  τ_eq t := ⟨1, by simp; ring⟩

namespace Side
variable (D : Side G I)

/-- The developed lane. -/
def dev (i : I) (s t : ℝ) : Space G := D.L.dev (realization G) i (s, t)

lemma n_pos (i : I) : (0 : ℝ) < D.L.n i := by exact_mod_cast D.L.n_pos i

lemma dev_eq (i : I) (j : ℤ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    D.dev i (j + r) t = Space.pt G (D.L.idx i j) (D.L.sw (r, t)) := D.L.dev_eq _ i j hr ht

lemma dev_def (i : I) (s t : ℝ) :
    D.dev i s t = Space.pt G (D.L.idx i ⌊s⌋) (D.L.sw (Int.fract s, t)) := rfl

lemma dev_add (i : I) (m : ℤ) (s t : ℝ) : D.dev i (s + m * D.L.n i) t = D.dev i s t :=
  D.L.dev_add _ i m (s, t)

lemma fract_Ico (s : ℝ) : Int.fract s ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩

lemma mem_sw {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : D.L.sw (s, t) ∈ unitSq :=
  (D.L.sw_mem _).2 ⟨hs, ht⟩

/-- Representations of an interior point of a lane. -/
lemma dev_cases {i : I} {s t : ℝ} (ht : Space.Inner t) {r : Q} {z : Plane} (hz : z ∈ unitSq)
    (h : D.dev i s t = Space.pt G r z) :
    (D.L.sw z).2 = t ∧ ∃ j : ℤ, D.L.idx i j = r ∧ s = j + (D.L.sw z).1 := by
  have hf := Int.floor_add_fract s
  rw [dev_def] at h
  obtain ⟨e, ⟨rfl, e'⟩ | ⟨e1, -⟩ | ⟨e1, e2, e3⟩⟩ :=
    D.cases (Lane.fract_mem s) ht hz h
  · exact ⟨e, ⌊s⌋, rfl, by rw [e', hf]⟩
  · exact absurd e1 (Int.fract_lt_one s).ne
  · refine ⟨e, ⌊s⌋ - 1, ?_, by rw [e2]; push_cast; linarith⟩
    apply D.L.next.injective
    rw [← D.L.idx_succ, sub_add_cancel, e3]

lemma lab_of_dev {i : I} {s t : ℝ} (ht : Space.Inner t) {r : Q} {z : Plane} (hz : z ∈ unitSq)
    (h : D.dev i s t = Space.pt G r z) : D.L.lab r = i ∧ (D.L.sw z).2 = t := by
  obtain ⟨e, j, rfl, -⟩ := D.dev_cases ht hz h
  exact ⟨D.L.lab_idx i j, e⟩

lemma dev_inj {i : I} {s t s' t' : ℝ} (ht : Space.Inner t) (ht' : Space.Inner t')
    (h : D.dev i s t = D.dev i s' t') : t = t' ∧ ∃ m : ℤ, s' = s + m * D.L.n i := by
  rw [D.dev_def i s'] at h
  obtain ⟨e, j, hj, hs⟩ := D.dev_cases ht (D.mem_sw (Lane.fract_mem s') ⟨ht'.1.le, ht'.2.le⟩) h
  rw [D.L.sw_sw] at e hs
  obtain ⟨m, hm⟩ := (D.L.idx_eq_iff i).1 hj
  refine ⟨e.symm, m, ?_⟩
  have : (⌊s'⌋ : ℝ) = j + m * D.L.n i := by exact_mod_cast hm
  simp only at hs
  linarith [Int.floor_add_fract s']

lemma dev_off (q : Q) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    D.dev (D.L.lab q) ((D.L.off q : ℕ) + s) t = Space.pt G q (D.L.sw (s, t)) := by
  have := D.dev_eq (D.L.lab q) (D.L.off q) hs ht
  rwa [D.L.idx_off, Int.cast_natCast] at this

/-! ### Core curves -/

lemma cont_line (i : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Continuous fun θ : ℝ => D.dev i (D.L.n i * θ) t :=
  (D.L.cont_dev (realization G) i).comp_continuous (f := fun θ : ℝ => ((D.L.n i : ℝ) * θ, t))
    (by fun_prop) fun _ => ht

lemma per_line (i : I) (t : ℝ) : Function.Periodic (fun θ : ℝ => D.dev i (D.L.n i * θ) t) 1 :=
  fun θ => by
    simp only
    rw [show (D.L.n i : ℝ) * (θ + 1) = D.L.n i * θ + ((1 : ℤ) : ℝ) * D.L.n i by push_cast; ring,
      dev_add]

/-- The core curve of lane `i`. -/
def core (i : I) : Loop (Space G) := mkLoop _ (D.cont_line i half_mem01) (D.per_line i _)

lemma core_apply (i : I) (θ : ℝ) : D.core i θ = D.dev i (D.L.n i * θ) (1 / 2) :=
  mkLoop_apply _ _ _ _

lemma core_inj (i : I) : Function.Injective (D.core i) := by
  intro x y h
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨θ', rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [core_apply, core_apply] at h
  obtain ⟨-, m, hm⟩ := D.dev_inj half_inner half_inner h
  refine Growth.coe_eq_coe.2 ⟨-m, ?_⟩
  apply mul_left_cancel₀ (D.n_pos i).ne'
  push_cast; linarith

lemma mem_range_core (i : I) (x : Space G) : x ∈ range (D.core i) ↔
    ∃ q, D.L.lab q = i ∧ ∃ s ∈ Icc (0 : ℝ) 1, Space.pt G q (D.L.sw (s, 1 / 2)) = x := by
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [core_apply]
    exact ⟨_, D.L.lab_idx i _, _, Lane.fract_mem _, rfl⟩
  · rintro ⟨q, rfl, s, hs, rfl⟩
    refine ⟨(((D.L.off q : ℕ) + s) / D.L.n (D.L.lab q) : ℝ), ?_⟩
    rw [core_apply, mul_div_cancel₀ _ (D.n_pos _).ne', dev_off _ _ hs half_mem01]

lemma disjoint_core {i i' : I} (h : i ≠ i') : Disjoint (range (D.core i)) (range (D.core i')) := by
  refine disjoint_left.2 fun x hx hx' => h ?_
  obtain ⟨q, rfl, s, hs, rfl⟩ := (D.mem_range_core i x).1 hx
  obtain ⟨θ, e⟩ := hx'
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [core_apply] at e
  exact (D.lab_of_dev half_inner (D.mem_sw hs half_mem01) e).1

/-! ### Dual maps -/

open Classical in
/-- The transverse coordinate across lane `i`. -/
def tr (i : I) (q : Q) (p : Plane) : UnitAddCircle := if D.L.lab q = i then ((D.L.sw p).2 : ℝ) else 0

lemma lab_next (q : Q) : D.L.lab (D.L.next q) = D.L.lab q := ((D.L.cyc q _).1 ⟨1, by simp⟩).symm

lemma compat_tr (i : I) : Space.Compat G (D.tr i) := by
  have := D.L.compat (D.tr i) (fun q t _ => by unfold tr; rw [lab_next, D.L.sw_sw, D.L.sw_sw])
    fun q s _ => by simp [tr, D.L.sw_sw, coe_one_circle]
  exact ⟨this.right, this.up⟩

lemma cont_tr (i : I) (q : Q) : Continuous (D.tr i q) := by
  have := D.L.cont_sw
  unfold tr; split_ifs <;> fun_prop

/-- The circle-valued map dual to the core of lane `i`. -/
def dual (i : I) : C(Space G, UnitAddCircle) :=
  ⟨Space.lift (D.tr i) (D.compat_tr i),
    Space.continuous_lift _ fun q => (D.cont_tr i q).continuousOn⟩

lemma dual_pt (i : I) (q : Q) {p : Plane} (hp : p ∈ unitSq) : D.dual i (Space.pt G q p) = D.tr i q p :=
  Space.lift_pt (D.compat_tr i) q hp

lemma mem_of_dual (i : I) (x : Space G) (h : D.dual i x = ((1 / 2 : ℝ) : UnitAddCircle)) :
    x ∈ range (D.core i) := by
  induction x using Space.ind with | h q p hp => ?_
  rw [dual_pt _ _ _ hp] at h
  have hp' := D.L.sw_mem' hp
  unfold tr at h
  split_ifs at h with e
  · have h2 : ((1 / 2 : ℝ)) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rw [← coe_wrap] at h
    have := coe_inj (wrap_mem hp'.2) h2 h
    refine (D.mem_range_core i _).2 ⟨q, e, _, hp'.1, ?_⟩
    rw [← this, wrap_of_ne (by rintro e'; rw [e', wrap_one] at this; norm_num at this), D.L.sw_sw]
  · have := coe_inj (x := 0) ⟨le_rfl, one_pos⟩ ⟨by norm_num, by norm_num⟩ h
    norm_num at this

lemma W_dual_self (i : I) : W (D.dual i) (D.core i) = 0 := by
  refine IsLift.wind_eq (ℓ := fun _ => 1 / 2) ⟨continuous_const, fun θ => ?_, fun _ => by simp⟩
  change _ = D.dual i (D.core i θ)
  rw [core_apply, dev_def, dual_pt _ _ _ (D.mem_sw (Lane.fract_mem _) half_mem01)]
  simp [tr, D.L.lab_idx, D.L.sw_sw]

/-- Winding of a core curve under a map that advances by `δ q` across each cell `q`. -/
lemma W_core (i : I) (φ : C(Space G, UnitAddCircle)) (δ : Q → ℕ)
    (hδ : ∀ q, D.L.lab q = i → ∀ s ∈ Icc (0 : ℝ) 1,
      φ (Space.pt G q (D.L.sw (s, 1 / 2))) = ((δ q * s : ℝ) : UnitAddCircle)) :
    W φ (D.core i) = ∑ a ∈ Finset.range (D.L.n i), (δ (D.L.idx i a) : ℤ) := by
  set n := D.L.n i
  have hn := D.L.n_pos i
  let a : ℕ → ℝ := fun k => δ (D.L.idx i k)
  have hP : plPer a n = ((∑ k ∈ Finset.range n, (δ (D.L.idx i k) : ℤ) : ℤ) : ℝ) := by
    unfold plPer; push_cast; rfl
  have hq := Anosov.pl_quasi a hn
  refine IsLift.wind_eq (ℓ := fun θ => pl a n (n * θ)) ⟨(Anosov.cont_pl a hn).comp (by fun_prop),
    fun θ => ?_, fun θ => by rw [mul_add, mul_one, hq, hP]⟩
  change _ = φ (D.core i θ)
  rw [core_apply, dev_def, hδ _ (D.L.lab_idx i _) _ (Lane.fract_mem _)]
  obtain ⟨m, k, hk, hj⟩ := Anosov.exists_seg hn ⌊(n : ℝ) * θ⌋
  have e := Anosov.pl_seg a hn hk hj (Lane.fract_mem ((n : ℝ) * θ))
  rw [Int.floor_add_fract] at e
  rw [e, hj, D.L.idx_add]
  have e0 : pl a n ((k + m * n : ℤ) : ℝ) = m * plPer a n + plBase a n k := by
    rw [← Anosov.pl_eq a hn m ⟨Nat.cast_nonneg _, by exact_mod_cast hk.le⟩]; push_cast; rfl
  rw [e0, hP]
  have hb : plBase a n k = ((∑ l ∈ Finset.range k, (δ (D.L.idx i l) : ℤ) : ℤ) : ℝ) := by
    rw [show plBase a n k = plBase a n k from rfl]
    unfold plBase
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hk.le)]
    · push_cast
      refine Finset.sum_congr rfl fun l hl => ?_
      have : (l : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hl
      rw [Anosov.ramp_of_one_le (by linarith), mul_one]
    · intro l _ hl
      have : (k : ℝ) ≤ l := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hl)
      rw [Anosov.ramp_of_nonpos (by linarith), mul_zero]
  rw [hb]
  refine Growth.coe_eq_coe.2 ⟨m * ∑ k ∈ Finset.range n, (δ (D.L.idx i k) : ℤ) +
    ∑ l ∈ Finset.range k, (δ (D.L.idx i l) : ℤ), ?_⟩
  simp only [a]; push_cast; ring

lemma sum_enum (i : I) [Fintype {q // D.L.lab q = i}] (δ : Q → ℕ) :
    ∑ a ∈ Finset.range (D.L.n i), (δ (D.L.idx i a) : ℤ) = ∑ q : {q // D.L.lab q = i}, (δ q : ℤ) := by
  rw [← (D.L.enum i).sum_comp, Finset.sum_range]
  rfl

end Side
end
end Fried.Surface
