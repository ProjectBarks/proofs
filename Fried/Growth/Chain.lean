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

public import Fried.Growth.Winding

/-! Concatenation of paths indexed by the integers, loops built from cyclic lists of paths,
and substitution of a list of paths for each path of a cyclic list. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Growth

open Set Filter Topology

noncomputable section

/-- Clamp to `[0, 1]`. -/
def cl (t : ℝ) : ℝ := max 0 (min 1 t)

@[fun_prop] lemma continuous_cl : Continuous cl := by unfold cl; fun_prop
lemma cl_mem (t : ℝ) : cl t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cl_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : cl t = t := by
  rw [cl, min_eq_right h.2, max_eq_right h.1]
lemma cl_of_nonpos {t : ℝ} (h : t ≤ 0) : cl t = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma cl_of_one_le {t : ℝ} (h : 1 ≤ t) : cl t = 1 := by rw [cl, min_eq_left h]; norm_num

/-- Linear interpolation. -/
def lerp (r a b : ℝ) : ℝ := a + r * (b - a)

@[fun_prop] lemma continuous_lerp {X : Type} [TopologicalSpace X] {r a b : X → ℝ}
    (hr : Continuous r) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => lerp (r x) (a x) (b x) := by unfold lerp; fun_prop
@[simp] lemma lerp_zero (a b : ℝ) : lerp 0 a b = a := by simp [lerp]
@[simp] lemma lerp_one (a b : ℝ) : lerp 1 a b = b := by simp [lerp]
@[simp] lemma lerp_self (r a : ℝ) : lerp r a a = a := by simp [lerp]
lemma lerp_mem {r a b lo hi : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) : lerp r a b ∈ Icc lo hi := by
  unfold lerp; constructor <;> nlinarith [hr.1, hr.2, ha.1, ha.2, hb.1, hb.2]

/-! ### Concatenation -/

/-- Run `seg k` on `[k, k + 1]`. -/
def cat {X : Type} (seg : ℤ → ℝ → X) (t : ℝ) : X := seg ⌊t⌋ (t - ⌊t⌋)

lemma cat_apply {X : Type} {seg : ℤ → ℝ → X} (h : ∀ k, seg k 1 = seg (k + 1) 0) (k : ℤ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : cat seg (k + u) = seg k u := by
  rcases hu.2.lt_or_eq with h1 | rfl
  · have : ⌊(k : ℝ) + u⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hu.1], by linarith⟩
    rw [cat, this, add_sub_cancel_left]
  · rw [cat, show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast,
      sub_self, h]

lemma exists_int_add (t : ℝ) : ∃ k : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, t = k + u :=
  ⟨⌊t⌋, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, (Int.self_sub_floor t ▸ by ring)⟩

lemma continuous_cat {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {seg : ℤ → P → ℝ → X} (hc : ∀ k, Continuous fun z : P × ℝ => seg k z.1 (cl z.2))
    (h : ∀ k r, seg k r 1 = seg (k + 1) r 0) :
    Continuous fun z : P × ℝ => cat (fun k => seg k z.1) z.2 := by
  let F : ℤ → Set (P × ℝ) := fun k => {z | z.2 ∈ Icc (k : ℝ) (k + 1)}
  have hlf : LocallyFinite F := fun z => ⟨{w | w.2 ∈ Ioo (z.2 - 1) (z.2 + 1)},
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨by simp, by simp⟩,
    (Set.finite_Icc (⌊z.2⌋ - 2) (⌊z.2⌋ + 2)).subset fun k ⟨w, hw, hw'⟩ => by
      have a1 := Int.floor_le z.2
      have a2 := Int.lt_floor_add_one z.2
      have b1 : ((⌊z.2⌋ - 3 : ℤ) : ℝ) < k := by push_cast; linarith [hw.2, hw'.1]
      have b2 : (k : ℝ) < ((⌊z.2⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith [hw.1, hw'.2]
      have := Int.cast_lt.1 b1; have := Int.cast_lt.1 b2
      constructor <;> omega⟩
  refine hlf.continuous (iUnion_eq_univ_iff.2 fun z => ⟨⌊z.2⌋, Int.floor_le _,
    (Int.lt_floor_add_one _).le⟩) (fun k => isClosed_Icc.preimage continuous_snd) fun k => ?_
  refine ((hc k).comp (show Continuous fun z : P × ℝ => (z.1, z.2 - k) by fun_prop)).continuousOn.congr
    fun z hz => ?_
  have hu : z.2 - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have := cat_apply (seg := fun k => seg k z.1) (fun k => h k z.1) k hu
  rw [add_sub_cancel] at this
  simp only [Function.comp, cl_eq hu, this]

lemma continuous_cat' {X : Type} [TopologicalSpace X] {seg : ℤ → ℝ → X}
    (hc : ∀ k, Continuous fun t => seg k (cl t)) (h : ∀ k, seg k 1 = seg (k + 1) 0) :
    Continuous (cat seg) :=
  (continuous_cat (P := Unit) (seg := fun k _ => seg k)
    (fun k => (hc k).comp continuous_snd) fun k _ => h k).comp
    (continuous_const.prodMk continuous_id : Continuous fun t : ℝ => ((), t))

/-! ### Cyclic lists -/

/-- Index `k` modulo the length. -/
def cyc {E : Type} (l : List E) (hl : l ≠ []) (k : ℤ) : E :=
  l.get ⟨(k % l.length).toNat, by
    have h0 : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
    have := Int.emod_lt_of_pos k h0
    have := Int.emod_nonneg k h0.ne'
    omega⟩

lemma cyc_add {E : Type} (l : List E) (hl : l ≠ []) (k : ℤ) : cyc l hl (k + l.length) = cyc l hl k := by
  simp [cyc]

lemma cyc_nat {E : Type} (l : List E) (hl : l ≠ []) {i : ℕ} (hi : i < l.length) :
    cyc l hl i = l[i] := by
  simp [cyc, Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.2 hi)]

lemma cyc_emod {E : Type} (l : List E) (hl : l ≠ []) (k : ℤ) :
    ∃ i, ∃ hi : i < l.length, cyc l hl k = l[i] ∧
      cyc l hl (k + 1) = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  have h0 : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have a := Int.emod_lt_of_pos k h0
  have b := Int.emod_nonneg k h0.ne'
  refine ⟨(k % l.length).toNat, by omega, rfl, ?_⟩
  have : (k + 1) % l.length = (((k % l.length).toNat + 1) % l.length : ℕ) := by
    push_cast
    rw [Int.toNat_of_nonneg b, Int.emod_add_emod]
  simp only [cyc]
  congr 2
  rw [this, Int.toNat_natCast]

/-- A system of directed edges realized by paths. -/
structure Graph (E X : Type) [TopologicalSpace X] where
  path : E → ℝ → X
  cont : ∀ e, Continuous (path e)

namespace Graph
variable {E X : Type} [TopologicalSpace X] (Γ : Graph E X)

def src (e : E) : X := Γ.path e 0
def tgt (e : E) : X := Γ.path e 1

/-- Consecutive edges fit. -/
def Fits (l : List E) : Prop := l.IsChain fun e e' => Γ.tgt e = Γ.src e'

/-- A nonempty closed walk. -/
def Closed (l : List E) : Prop := ∃ h : l ≠ [], Γ.Fits l ∧ Γ.tgt (l.getLast h) = Γ.src (l.head h)

variable {Γ}

lemma Closed.ne {l : List E} (h : Γ.Closed l) : l ≠ [] := h.1

lemma Closed.join {l : List E} (h : Γ.Closed l) (k : ℤ) :
    Γ.tgt (cyc l h.ne k) = Γ.src (cyc l h.ne (k + 1)) := by
  obtain ⟨i, hi, e1, e2⟩ := cyc_emod l h.ne k
  rw [e1, e2]
  by_cases hi' : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt hi']
    exact List.isChain_iff_getElem.1 h.2.1 i hi'
  · obtain rfl : i = l.length - 1 := by omega
    have := h.2.2
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at this
    simpa [Nat.sub_add_cancel (show 1 ≤ l.length by omega)] using this

variable (Γ)

/-- The path along a closed walk, one edge per unit. -/
def run (l : List E) (hl : l ≠ []) : ℝ → X := cat fun k => Γ.path (cyc l hl k)

lemma run_apply {l : List E} (h : Γ.Closed l) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.run l h.ne (k + u) = Γ.path (cyc l h.ne k) u := cat_apply h.join k hu

lemma continuous_run {l : List E} (h : Γ.Closed l) : Continuous (Γ.run l h.ne) :=
  continuous_cat' (fun _ => (Γ.cont _).comp continuous_cl) h.join

lemma run_add {l : List E} (hl : l ≠ []) (t : ℝ) : Γ.run l hl (t + l.length) = Γ.run l hl t := by
  unfold run cat
  rw [Int.floor_add_natCast]
  simp only [cyc_add]
  congr 1; push_cast; ring

/-- The loop along a closed walk. -/
def loop (l : List E) (h : Γ.Closed l) : Loop X :=
  mkLoop (fun t => Γ.run l h.ne (l.length * t)) ((Γ.continuous_run h).comp (by fun_prop))
    fun t => by simp only [mul_add, mul_one, run_add]

lemma loop_apply (l : List E) (h : Γ.Closed l) (t : ℝ) :
    Γ.loop l h t = Γ.run l h.ne (l.length * t) := mkLoop_apply _ _ _ _

/-- Every point of the loop lies on an edge, at a parameter in `[0, 1)`. -/
lemma loop_cases (l : List E) (h : Γ.Closed l) (x : UnitAddCircle) :
    ∃ i, ∃ hi : i < l.length, ∃ u ∈ Ico (0 : ℝ) 1,
      x = (((i + u) / l.length : ℝ) : UnitAddCircle) ∧ Γ.loop l h x = Γ.path l[i] u := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hN : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 h.ne
  set s := l.length * Int.fract t
  have hs0 : 0 ≤ s := mul_nonneg hN.le (Int.fract_nonneg t)
  have hs1 : s < l.length := mul_lt_of_lt_one_right hN (Int.fract_lt_one t)
  have hi : ⌊s⌋₊ < l.length := (Nat.floor_lt hs0).2 hs1
  have hu : s - ⌊s⌋₊ ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.2 (Nat.floor_le hs0), by
    linarith [Nat.lt_floor_add_one s]⟩
  have e : (((⌊s⌋₊ + (s - ⌊s⌋₊)) / l.length : ℝ) : UnitAddCircle) = t := by
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hN.ne', coe_fract]
  refine ⟨⌊s⌋₊, hi, _, hu, e.symm, ?_⟩
  change Γ.loop l h (t : ℝ) = _
  rw [← coe_fract t, loop_apply]
  have := Γ.run_apply h ⌊s⌋₊ ⟨hu.1, hu.2.le⟩
  rw [Int.cast_natCast, add_sub_cancel, cyc_nat l _ hi] at this
  exact this

end Graph

/-! ### Reparametrization and substitution -/

/-- Reparametrizing a periodic path gives a homotopic loop. -/
lemma homotopic_reparam {X : Type} [TopologicalSpace X] {F : ℝ → X} (hF : Continuous F) {M : ℝ}
    (hM : ∀ t, F (t + M) = F t) {ρ σ : ℝ → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (hρM : ∀ t, ρ (t + 1) = ρ t + M) (hσM : ∀ t, σ (t + 1) = σ t + M) {c d : Loop X}
    (hc : ∀ t : ℝ, c t = F (ρ t)) (hd : ∀ t : ℝ, d t = F (σ t)) : c.Homotopic d :=
  homotopic_of_per (fun r t => F (lerp r (ρ t) (σ t))) (by fun_prop)
    (fun r _ t => by
      simp only [hρM, hσM]
      rw [show lerp r (ρ t + M) (σ t + M) = lerp r (ρ t) (σ t) + M by unfold lerp; ring, hM])
    (fun t => by simp [hc]) (fun t => by simp [hd])

/-- Offset of slot `i` in the first period when slot `j` has length `L j`. -/
def pre (L : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, L j

lemma pre_succ (L : ℕ → ℕ) (i : ℕ) : pre L (i + 1) = pre L i + L i := Finset.sum_range_succ _ _

/-- Offset of slot `k` for lengths of period `N`. -/
def offs (N : ℕ) (L : ℕ → ℕ) (k : ℤ) : ℤ := (k / N) * pre L N + pre L (k % N).toNat

lemma emod_cases {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ∃ i < N, k = (k / N) * N + i ∧ (k % N).toNat = i := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have a := Int.emod_lt_of_pos k h0
  have b := Int.emod_nonneg k h0.ne'
  exact ⟨(k % N).toNat, by omega, by rw [Int.toNat_of_nonneg b, Int.ediv_mul_add_emod], rfl⟩

lemma offs_mk {N : ℕ} (hN : 0 < N) (L : ℕ → ℕ) (m : ℤ) {i : ℕ} (hi : i ≤ N) :
    offs N L (m * N + i) = m * pre L N + pre L i := by
  have h0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  rcases hi.lt_or_eq with hi | rfl
  · have e1 : (m * N + i) / N = m := by
      rw [add_comm, Int.add_mul_ediv_right _ _ h0, Int.ediv_eq_zero_of_lt (by omega) (by omega),
        zero_add]
    have e2 : (m * N + i) % N = i := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [offs, e1, e2, Int.toNat_natCast]
  · rw [show m * i + i = (m + 1) * i by ring, offs, Int.mul_ediv_cancel _ h0, Int.mul_emod_left]
    simp [pre]; ring

lemma offs_succ {N : ℕ} (hN : 0 < N) (L : ℕ → ℕ) (k : ℤ) :
    offs N L (k + 1) = offs N L k + L (k % N).toNat := by
  obtain ⟨i, hi, e, ei⟩ := emod_cases hN k
  rw [ei]
  conv_lhs => rw [e, add_assoc, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl]
  conv_rhs => rw [e]
  rw [offs_mk hN L _ hi, offs_mk hN L _ hi.le, pre_succ]; push_cast; ring

/-- The reparametrization spreading slot `k` over `L k` units. -/
def spread (N : ℕ) (L : ℕ → ℕ) : ℝ → ℝ := cat fun k u => offs N L k + L (k % N).toNat * u

lemma spread_join {N : ℕ} (hN : 0 < N) (L : ℕ → ℕ) (k : ℤ) :
    (offs N L k + L (k % N).toNat * 1 : ℝ) = offs N L (k + 1) + L ((k + 1) % N).toNat * 0 := by
  simp [offs_succ hN]

lemma spread_apply {N : ℕ} (hN : 0 < N) (L : ℕ → ℕ) (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    spread N L (k + u) = offs N L k + L (k % N).toNat * u := cat_apply (spread_join hN L) k hu

lemma continuous_spread {N : ℕ} (hN : 0 < N) (L : ℕ → ℕ) : Continuous (spread N L) :=
  continuous_cat' (fun k => by fun_prop) (spread_join hN L)

lemma spread_add {N : ℕ} (hN : 0 < N) (L : ℕ → ℕ) (t : ℝ) :
    spread N L (t + N) = spread N L t + pre L N := by
  unfold spread cat
  simp only [Int.floor_add_natCast, Int.add_emod_right]
  have : offs N L (⌊t⌋ + N) = offs N L ⌊t⌋ + pre L N := by
    unfold offs
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by omega)]; ring
  rw [this]; push_cast; ring

/-- Concatenation of the lists `m 0, …, m (N-1)`. -/
def flat {E : Type} (N : ℕ) (m : ℕ → List E) : List E := (List.range N).flatMap m

lemma flat_succ {E : Type} (N : ℕ) (m : ℕ → List E) : flat (N + 1) m = flat N m ++ m N := by
  simp [flat, List.range_succ]

lemma length_flat {E : Type} (N : ℕ) (m : ℕ → List E) :
    (flat N m).length = pre (fun i => (m i).length) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [flat_succ, List.length_append, ih, pre_succ]

lemma getElem_flat {E : Type} {N : ℕ} {m : ℕ → List E} {i j : ℕ} (hi : i < N)
    (hj : j < (m i).length) :
    (flat N m)[pre (fun i => (m i).length) i + j]? = some (m i)[j] := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [flat_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have : pre (fun i => (m i).length) i + j < (flat N m).length := by
        rw [length_flat]
        have : pre (fun i => (m i).length) (i + 1) ≤ pre (fun i => (m i).length) N :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hi)
        rw [pre_succ] at this; omega
      rw [List.getElem?_append_left this, ih hi]
    · rw [List.getElem?_append_right (by rw [length_flat]; omega)]
      simp [length_flat, hj]

lemma sum_flat {E M : Type} [AddCommMonoid M] (N : ℕ) (m : ℕ → List E) (f : E → M) :
    ((flat N m).map f).sum = ∑ i ∈ Finset.range N, ((m i).map f).sum := by
  induction N with
  | zero => rfl
  | succ N ih => rw [flat_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]

lemma mem_flat {E : Type} {N : ℕ} {m : ℕ → List E} {e : E} :
    e ∈ flat N m ↔ ∃ i < N, e ∈ m i := by simp [flat]

lemma flat_range_map {E F : Type} (l : List E) (d : E) (f : E → List F) :
    flat l.length (fun i => f (l.getD i d)) = l.flatMap f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [List.length_append, List.length_singleton, flat_succ, List.flatMap_append]
    congr 1
    · rw [← ih]; unfold flat
      exact List.flatMap_congr fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (List.mem_range.1 hi)]
    · simp

namespace Graph
variable {E X : Type} [TopologicalSpace X] (Γ : Graph E X)

/-- `l` is a nonempty walk from `x` to `y`. -/
def Joins (l : List E) (x y : X) : Prop :=
  ∃ h : l ≠ [], Γ.Fits l ∧ Γ.src (l.head h) = x ∧ Γ.tgt (l.getLast h) = y

variable {Γ}

lemma joins_single (e : E) : Γ.Joins [e] (Γ.src e) (Γ.tgt e) := ⟨by simp, .singleton _, rfl, rfl⟩

lemma Joins.append {l l' : List E} {x y z : X} (h : Γ.Joins l x y) (h' : Γ.Joins l' y z) :
    Γ.Joins (l ++ l') x z := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  obtain ⟨a', b', c', rfl⟩ := h'
  refine ⟨by simp [a], b.append b' fun e he e' he' => ?_, by simp [List.head_append_of_ne_nil a],
    by simp [List.getLast_append_of_ne_nil _ a']⟩
  rw [List.getLast?_eq_some_getLast a] at he
  rw [List.head?_eq_some_head a'] at he'
  cases he; cases he'; exact c'.symm

lemma Joins.closed {l : List E} {x : X} (h : Γ.Joins l x x) : Γ.Closed l :=
  ⟨h.1, h.2.1, h.2.2.2.trans h.2.2.1.symm⟩

lemma joins_range {f : ℕ → E} {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, Γ.src (f i) = x i ∧
    Γ.tgt (f i) = x (i + 1)) : Γ.Joins ((List.range (n + 1)).map f) (x 0) (x (n + 1)) := by
  induction n with
  | zero => simpa [(h 0 le_rfl).1, (h 0 le_rfl).2] using joins_single (Γ := Γ) (f 0)
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    refine (ih fun i hi => h i (by omega)).append ?_
    simpa [(h (n + 1) le_rfl).1, (h (n + 1) le_rfl).2] using joins_single (Γ := Γ) (f (n + 1))

lemma joins_flat {m : ℕ → List E} {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, Γ.Joins (m i) (x i) (x (i + 1))) :
    Γ.Joins (flat (n + 1) m) (x 0) (x (n + 1)) := by
  induction n with
  | zero => simpa [flat] using h 0 le_rfl
  | succ n ih => rw [flat_succ]; exact (ih fun i hi => h i (by omega)).append (h _ le_rfl)

lemma Joins.reverse {rev : E → E} (hs : ∀ e, Γ.src (rev e) = Γ.tgt e)
    (ht : ∀ e, Γ.tgt (rev e) = Γ.src e) {l : List E} {x y : X} (h : Γ.Joins l x y) :
    Γ.Joins (l.reverse.map rev) y x := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨by simpa using a, ?_, by simp [hs], by simp [ht]⟩
  unfold Fits at *
  rw [List.isChain_map, List.isChain_reverse]
  exact b.imp fun e e' h => by rw [ht, hs, h]

variable (Γ)

/-- The path along the list `m i`, read off the flattened walk. -/
lemma run_flat {N : ℕ} {m : ℕ → List E} (h : Γ.Closed (flat N m)) {i j : ℕ} (hi : i < N)
    (hj : j < (m i).length) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.run (flat N m) h.ne ((pre (fun i => (m i).length) i : ℝ) + j + u) = Γ.path (m i)[j] u := by
  have hg := getElem_flat hi hj
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hg
  have := Γ.run_apply h ((pre (fun i => (m i).length) i + j : ℕ) : ℤ) hu
  rw [cyc_nat _ _ hlt, he] at this
  rw [← this]; push_cast; rfl

/-- The path along a nonempty list, parametrized by `[0, 1]`. -/
def along (l : List E) (hl : l ≠ []) (u : ℝ) : X :=
  Γ.path (l.getD (min ⌊l.length * cl u⌋₊ (l.length - 1)) (l.head hl))
    (l.length * cl u - (min ⌊l.length * cl u⌋₊ (l.length - 1) : ℕ))

lemma along_apply (l : List E) (hl : l ≠ []) {j : ℕ} (hj : j < l.length) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : Γ.along l hl ((j + u) / l.length) = Γ.path l[j] u := by
  have hN : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have hjr : (j : ℝ) + 1 ≤ l.length := by exact_mod_cast hj
  have hm : ((j : ℝ) + u) / l.length ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.1]) hN.le, (div_le_one hN).2 (by linarith [hu.2])⟩
  have hf : ⌊(j : ℝ) + u⌋₊ = j := (Nat.floor_eq_iff (by linarith [hu.1])).2
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [along, cl_eq hm, mul_div_cancel₀ _ hN.ne', hf]
  simp [Nat.min_eq_left (show j ≤ l.length - 1 by omega), hj]

lemma along_one (l : List E) (hl : l ≠ []) : Γ.along l hl 1 = Γ.tgt (l.getLast hl) := by
  have hp := List.length_pos_iff.2 hl
  rw [along, cl_eq (right_mem_Icc.2 zero_le_one), mul_one, Nat.floor_natCast,
    Nat.min_eq_right (Nat.sub_le l.length 1), Nat.cast_sub hp]
  simp [tgt, List.getLast_eq_getElem, show l.length - 1 < l.length by omega]

/-- Two functions on `[0, 1]` agreeing on each of `n` equal slots and at `1` agree. -/
lemma eq_of_slots {Y : Type} {n : ℕ} (hn : 0 < n) {f g : ℝ → Y}
    (h : ∀ j < n, ∀ u ∈ Ico (0 : ℝ) 1, f ((j + u) / n) = g ((j + u) / n)) (h1 : f 1 = g 1)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : f u = g u := by
  rcases hu.2.lt_or_eq with hlt | rfl
  · have hN : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : 0 ≤ n * u := mul_nonneg hN.le hu.1
    have hj : ⌊n * u⌋₊ < n := (Nat.floor_lt hs0).2 (mul_lt_of_lt_one_right hN hlt)
    have := h _ hj (n * u - ⌊n * u⌋₊) ⟨sub_nonneg.2 (Nat.floor_le hs0), by
      linarith [Nat.lt_floor_add_one (n * u)]⟩
    rwa [add_sub_cancel, mul_div_cancel_left₀ _ hN.ne'] at this
  · exact h1

lemma run_flat_eq_along {N : ℕ} {m : ℕ → List E} (h : Γ.Closed (flat N m)) {i : ℕ} (hi : i < N)
    (hm : m i ≠ []) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.run (flat N m) h.ne (pre (fun i => (m i).length) i + (m i).length * u) =
      Γ.along (m i) hm u := by
  have hp := List.length_pos_iff.2 hm
  have hN : (0 : ℝ) < (m i).length := by exact_mod_cast hp
  refine eq_of_slots hp (f := fun u => Γ.run (flat N m) h.ne
    (pre (fun i => (m i).length) i + (m i).length * u)) (fun j hj v hv => ?_) ?_ hu
  · rw [mul_div_cancel₀ _ hN.ne', ← add_assoc, Γ.run_flat h hi hj ⟨hv.1, hv.2.le⟩,
      Γ.along_apply _ hm hj hv]
  · rw [along_one, List.getLast_eq_getElem, tgt,
      ← Γ.run_flat h hi (show (m i).length - 1 < (m i).length by omega) (right_mem_Icc.2 zero_le_one)]
    congr 1
    rw [Nat.cast_sub hp]; push_cast; ring

/-- A loop that is homotopic, slot by slot, to the pieces `m i` is homotopic to the flattened
walk. -/
theorem homotopic_flat {N : ℕ} (hN : 0 < N) {m : ℕ → List E} (h : Γ.Closed (flat N m))
    {c : Loop X} (H : ℕ → ℝ → ℝ → X)
    (hH : ∀ i < N, Continuous fun z : ℝ × ℝ => H i (cl z.1) (cl z.2))
    (h0 : ∀ i < N, ∀ u ∈ Icc (0 : ℝ) 1, H i 0 u = c (((i + u) / N : ℝ) : UnitAddCircle))
    (hm : ∀ i < N, m i ≠ [])
    (h1 : ∀ i (hi : i < N), ∀ u ∈ Icc (0 : ℝ) 1, H i 1 u = Γ.along (m i) (hm i hi) u)
    (hj : ∀ i < N, ∀ r ∈ Icc (0 : ℝ) 1, H i r 1 = H ((i + 1) % N) r 0) :
    c.Homotopic (Γ.loop (flat N m) h) := by
  set L : ℕ → ℕ := fun i => (m i).length with hL
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hidx : ∀ k : ℤ, (k % N).toNat < N := fun k => by
    obtain ⟨i, hi, -, e⟩ := emod_cases hN k; rwa [e]
  have hnext : ∀ k : ℤ, ((k + 1) % N).toNat = ((k % N).toNat + 1) % N := fun k => by
    obtain ⟨i, hi, -, e⟩ := emod_cases hN k
    have : (k + 1) % N = ((i + 1) % N : ℕ) := by
      rw [← e]; push_cast
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_add_emod]
    rw [this, e, Int.toNat_natCast]
  let seg : ℤ → ℝ → ℝ → X := fun k r u => H (k % N).toNat (cl r) u
  have hjoin : ∀ k r, seg k r 1 = seg (k + 1) r 0 := fun k r => by
    simp only [seg, hnext]; exact hj _ (hidx k) _ (cl_mem r)
  have hcont := continuous_cat (seg := seg) (fun k => hH _ (hidx k)) hjoin
  have hper : ∀ r t, cat (fun k => seg k r) (N * (t + 1)) = cat (fun k => seg k r) (N * t) :=
    fun r t => by
      rw [mul_add, mul_one]; unfold cat
      simp only [seg, Int.floor_add_natCast, Int.add_emod_right]
      congr 1; push_cast; ring
  let ρ : ℝ → ℝ := fun t => spread N L (N * t)
  have hρ : Continuous ρ := (continuous_spread hN L).comp (by fun_prop)
  have hM : ((flat N m).length : ℝ) = pre L N := by rw [length_flat]
  have hρM : ∀ t, ρ (t + 1) = ρ t + (flat N m).length := fun t => by
    simp only [ρ]; rw [mul_add, mul_one, spread_add hN, hM]
  have hrun : ∀ t, Γ.run _ h.ne (t + (flat N m).length) = Γ.run _ h.ne t := Γ.run_add h.ne
  let d : Loop X := mkLoop (fun t => Γ.run _ h.ne (ρ t)) ((Γ.continuous_run h).comp hρ)
    fun t => by simp only [hρM, hrun]
  refine ContinuousMap.Homotopic.trans (g := d) ?_ ?_
  · refine homotopic_of_per (fun r t => cat (fun k => seg k r) (N * t))
      (hcont.comp (show Continuous fun z : unitInterval × ℝ => ((z.1 : ℝ), N * z.2) by fun_prop))
      (fun r _ => hper r) (fun t => ?_) (fun t => ?_)
    · obtain ⟨k, u, hu, e⟩ := exists_int_add (N * t)
      rw [e, cat_apply (fun k => hjoin k 0) k hu]
      simp only [seg, cl_eq (left_mem_Icc.2 zero_le_one)]
      rw [h0 _ (hidx k) u hu]
      obtain ⟨i, hi, ek, ei⟩ := emod_cases hN k
      rw [ei]
      have : t = (i + u) / N + (k / N : ℤ) := by
        have ek' : (k : ℝ) = (k / N : ℤ) * N + i := by exact_mod_cast ek
        field_simp
        linarith
      conv_rhs => rw [this]
      congr 1
      exact coe_eq_coe.2 ⟨-(k / N), by push_cast; ring⟩
    · have hd : d t = Γ.run _ h.ne (spread N L (N * t)) := mkLoop_apply _ _ _ _
      obtain ⟨k, u, hu, e⟩ := exists_int_add (N * t)
      rw [hd, e, cat_apply (fun k => hjoin k 1) k hu, spread_apply hN]
      · simp only [seg, cl_eq (right_mem_Icc.2 zero_le_one)]
        rw [h1 _ (hidx k) u hu, ← Γ.run_flat_eq_along h (hidx k) _ hu]
        set i' := (k % N).toNat
        have := (show Function.Periodic (Γ.run _ h.ne) _ from hrun).int_mul (k / N)
          (pre L i' + L i' * u)
        refine this.symm.trans ?_
        congr 1
        rw [hM]; unfold offs; simp only [i', L]; push_cast; ring
      · exact hu
  · exact homotopic_reparam (Γ.continuous_run h) hrun hρ (σ := fun t => (flat N m).length * t)
      (by fun_prop) hρM (fun t => by ring) (mkLoop_apply _ _ _) (Γ.loop_apply _ h)

end Graph

end
end Fried.Growth
