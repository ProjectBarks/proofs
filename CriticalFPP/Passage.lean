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

public import CriticalFPP.Arms

/-!
# From finite boxes to the lattice

The generating function bounds pass from growing finite boxes to the whole lattice.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section BoxG
variable {d : ℕ}

def ends (e : Edge d) : Site d × Site d := (e.2.choose, e.2.choose_spec.choose)

lemma ends_spec (e : Edge d) : ∃ a : Adj (ends e).1 (ends e).2, edg a = e :=
  ⟨e.2.choose_spec.choose_spec.2, Subtype.ext e.2.choose_spec.choose_spec.1.symm⟩

/-- The graph induced on `B(M)`. -/
def bG (d M : ℕ) : Multigraph (Site d) (edgesIn (bx (0 : Site d) M)) :=
  ⟨fun e => (ends e.1).1, fun e => (ends e.1).2, false⟩

/-- Restricted steps. -/
def rst (M : ℕ) (ω : Config d) (x y : Site d) (c : ℕ) : Prop :=
  lst ω x y c ∧ supNorm x ≤ M ∧ supNorm y ≤ M

lemma gstep_iff (M : ℕ) (ω : Config d) (x y : Site d) (c : ℕ) :
    gstep (bG d M) (bw ((edgesIn (bx (0 : Site d) M)).restrict ω)) x y c ↔ rst M ω x y c := by
  constructor
  · rintro ⟨⟨e, he⟩, hs, rfl⟩
    obtain ⟨a, ha⟩ := ends_spec e
    have hc : bw ((edgesIn (bx (0 : Site d) M)).restrict ω) ⟨e, he⟩ = if ω e then 0 else 1 := rfl
    rw [hc]
    change ((ends e).1 = x ∧ (ends e).2 = y) ∨ (_ ∧ (ends e).1 = y ∧ (ends e).2 = x) at hs
    generalize (ends e).1 = u at *
    generalize (ends e).2 = v at *
    subst ha
    rw [mem_edgesIn, mem_bx0, mem_bx0] at he
    rcases hs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨⟨a, rfl⟩, he⟩
    · exact ⟨⟨adj_symm a, by rw [edg_symm a]⟩, he.symm⟩
  · rintro ⟨⟨a, rfl⟩, hx, hy⟩
    have he : edg a ∈ edgesIn (bx (0 : Site d) M) := (mem_edgesIn a).2 ⟨mem_bx0.2 hx, mem_bx0.2 hy⟩
    refine ⟨⟨_, he⟩, ?_, rfl⟩
    obtain ⟨b, hb⟩ := ends_spec (edg a)
    change Multigraph.Step _ _ _ _
    unfold Multigraph.Step bG
    dsimp only
    rcases (edg_eq b a).1 hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨rfl, h1, h2⟩

def bT (M : ℕ) (A : Set (Site d)) (ω : Config d) : ℕ := dist (rst M ω) {0} A

lemma bT_eq (M : ℕ) (A : Set (Site d)) (ω : Config d) :
    T (bG d M) A ((edgesIn (bx (0 : Site d) M)).restrict ω) {0} = bT M A ω := by
  unfold T bT
  rw [show gstep (bG d M) (bw ((edgesIn (bx (0 : Site d) M)).restrict ω)) = rst M ω from
    funext fun x => funext fun y => funext fun c => propext (gstep_iff M ω x y c)]

lemma restrict_ext' {ι : Type*} (s : Finset ι) (v : s → Bool) : s.restrict (ext' s v) = v := by
  funext e; simp [ext']

/-! ### Connectivity of boxes -/

def l1 (x y : Site d) : ℕ := ∑ i, (x i - y i).natAbs

lemma box_conn {M : ℕ} (ω : Config d) {x y : Site d} (hx : supNorm x ≤ M) (hy : supNorm y ≤ M) :
    ∃ c, Path (rst M ω) x y c := by
  induction h : l1 x y using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  subst h
  by_cases hxy : x = y
  · subst hxy; exact ⟨0, Path.nil _⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  let a : Dir d := (i, decide (x i < y i))
  have ha : (mv x a i - y i).natAbs + 1 = (x i - y i).natAbs ∧
      (mv x a i).natAbs ≤ max (x i).natAbs (y i).natAbs := by
    simp only [a, mv, sg, ite_true, decide_eq_true_eq]; split_ifs <;> omega
  have hz : supNorm (mv x a) ≤ M := supNorm_le.2 fun j => by
    by_cases hj : j = i
    · subst hj; have := le_supNorm x j; have := le_supNorm y j; omega
    · rw [mv_ne _ _ hj]; exact (le_supNorm x j).trans hx
  have hl : l1 (mv x a) y < l1 x y := by
    unfold l1
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => (x j - y j).natAbs)
      (mem_univ i), sum_congr rfl (g := fun j => (x j - y j).natAbs) fun j hj => by
        rw [mv_ne x a (ne_of_mem_erase hj)]]
    omega
  obtain ⟨c, hc⟩ := ih _ hl hz rfl
  exact ⟨_, Path.cons ⟨⟨adj_mv x a, rfl⟩, hx, hz⟩ hc⟩

lemma path_in_box {ω : Config d} {x y : Site d} {c : ℕ} (h : Path (lst ω) x y c) :
    ∃ M, ∀ M', M ≤ M' → Path (rst M' ω) x y c := by
  induction h with
  | nil x => exact ⟨0, fun _ _ => Path.nil x⟩
  | @cons x y z w c hs _ ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨max M (max (supNorm x) (supNorm y)), fun M' h' =>
      Path.cons ⟨hs, by omega, by omega⟩ (hM M' (by omega))⟩

lemma rst_within {M : ℕ} {A : Set (Site d)} (hA : ∃ y ∈ A, supNorm y ≤ M) (ω : Config d) :
    ∃ k, Within (rst M ω) {0} A k := by
  obtain ⟨y, hy, hyM⟩ := hA
  obtain ⟨c, hc⟩ := box_conn ω (x := 0) (by simp) hyM
  exact ⟨c, 0, rfl, y, hy, c, le_rfl, hc⟩

lemma lst_within {A : Set (Site d)} (hA : A.Nonempty) (ω : Config d) :
    ∃ k, Within (lst ω) {0} A k := by
  obtain ⟨y, hy⟩ := hA
  obtain ⟨k, x, hx, z, hz, c, hc, hp⟩ := rst_within ⟨y, hy, le_rfl⟩ ω
  exact ⟨k, x, hx, z, hz, c, hc, hp.mono fun _ _ _ h => h.1⟩

lemma lt_le_bT {M : ℕ} {A : Set (Site d)} (hA : ∃ y ∈ A, supNorm y ≤ M) (ω : Config d) :
    latticeTime ω A ≤ bT M A ω := by
  obtain ⟨x, hx, y, hy, hp⟩ := dist_spec (rst_within hA ω)
  rw [latticeTime_eq]; exact dist_le hx hy (hp.mono fun _ _ _ h => h.1)

lemma bT_anti {M M' : ℕ} {A : Set (Site d)} (hA : ∃ y ∈ A, supNorm y ≤ M) (h : M ≤ M')
    (ω : Config d) : bT M' A ω ≤ bT M A ω := by
  obtain ⟨x, hx, y, hy, hp⟩ := dist_spec (rst_within hA ω)
  exact dist_le hx hy (hp.mono fun _ _ _ h' => ⟨h'.1, h'.2.1.trans h, h'.2.2.trans h⟩)

lemma bT_ev {A : Set (Site d)} (hA : A.Nonempty) (ω : Config d) :
    ∀ᶠ M in atTop, bT M A ω ≤ latticeTime ω A := by
  rw [latticeTime_eq]
  obtain ⟨x, hx, y, hy, hp⟩ := dist_spec (lst_within hA ω)
  obtain ⟨M, hM⟩ := path_in_box hp
  exact eventually_atTop.2 ⟨M, fun M' h => dist_le hx hy (hM M' h)⟩

lemma lt_le_iff {A : Set (Site d)} (hA : A.Nonempty) (ω : Config d) (k : ℕ) :
    latticeTime ω A ≤ k ↔ ∃ y ∈ A, ∃ c ≤ k, Path (lst ω) 0 y c := by
  rw [latticeTime_eq, dist_le_iff (lst_within hA ω)]
  simp [Within]

lemma meas_lt {A : Set (Site d)} (hA : A.Nonempty) :
    Measurable fun ω : Config d => latticeTime ω A := by
  refine measurable_to_countable' fun k => ?_
  have hle : ∀ k, MeasurableSet {ω : Config d | latticeTime ω A ≤ k} := fun k => by
    simp only [lt_le_iff hA]
    have : {ω : Config d | ∃ y ∈ A, ∃ c ≤ k, Path (lst ω) 0 y c} =
        ⋃ y ∈ A, {ω | ∃ c ≤ k, Path (lst ω) 0 y c} := by ext; simp
    rw [this]; exact MeasurableSet.biUnion (Set.to_countable A) fun y _ => meas_within 0 y k
  rcases k with _ | k
  · convert hle 0 using 1; ext; simp
  · convert (hle (k + 1)).diff (hle k) using 1
    ext ω; simp; omega

end BoxG
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Pass
variable {d : ℕ} {p : ℝ} {A : Set (Site d)}

lemma bT_int (hp : 0 ≤ p ∧ p ≤ 1) (M : ℕ) (A : Set (Site d)) (f : ℕ → ℝ) :
    Integrable (fun ω => f (bT M A ω)) (pm (Edge d) p) ∧
      ∫ ω, f (bT M A ω) ∂pm (Edge d) p = ex (fun _ => p) fun v => f (T (bG d M) A v {0}) := by
  have : (fun ω => f (bT M A ω)) =
      fun ω => f (T (bG d M) A ((edgesIn (bx (0 : Site d) M)).restrict ω) {0}) := by
    simp only [bT_eq]
  rw [this]
  have := int_dep (f := fun ω => f (T (bG d M) A ((edgesIn (bx (0 : Site d) M)).restrict ω) {0}))
    (s := edgesIn (bx (0 : Site d) M)) hp.1 hp.2 fun ω ω' H => by
      simp only [show (edgesIn (bx (0 : Site d) M)).restrict ω =
        (edgesIn (bx (0 : Site d) M)).restrict ω' from funext fun e => H e e.2]
  simpa only [restrict_ext'] using this

lemma meas_bT (M : ℕ) (A : Set (Site d)) : Measurable (bT M A) :=
  measurable_to_nat fun ω => by
    have : (fun ω => (bT M A ω : ℝ)) ⁻¹' {(bT M A ω : ℝ)} = bT M A ⁻¹' {bT M A ω} := by
      ext; simp
    rw [← this]
    refine meas_dep (s := edgesIn (bx (0 : Site d) M)) (fun ω ω' H => ?_)
      (measurableSet_singleton _)
    simp only [← bT_eq, show (edgesIn (bx (0 : Site d) M)).restrict ω =
        (edgesIn (bx (0 : Site d) M)).restrict ω' from funext fun e => H e e.2]

lemma rst_zero {M : ℕ} {ω : Config d} {x y : Site d} {c : ℕ} (h : Path (rst M ω) x y c)
    (hc : c = 0) : Cn (bx 0 M) x y ω := by
  induction h with
  | nil => exact ReflTransGen.refl
  | cons hs _ ih =>
    obtain ⟨⟨a, rfl⟩, h1, h2⟩ := hs
    cases ho : ω (edg a)
    · simp [ho] at hc
    · exact ReflTransGen.head ⟨a, ⟨mem_coe.2 (mem_bx0.2 h1), mem_coe.2 (mem_bx0.2 h2)⟩, ho⟩
        (ih (by simpa [ho] using hc))

lemma cn_rst {M : ℕ} {ω : Config d} {x y : Site d} (h : Cn (bx 0 M) x y ω) :
    Path (rst M ω) x y 0 := by
  induction h with
  | refl => exact Path.nil _
  | tail _ hs ih =>
    obtain ⟨a, h1, h2⟩ := hs
    exact ih.tail (w := 0) ⟨⟨a, by simp [h2]⟩, mem_bx0.1 h1.1, mem_bx0.1 h1.2⟩

lemma rst_open {M : ℕ} {ω : Config d} (h : ∀ e ∈ edgesIn (bx (0 : Site d) M), ω e = true)
    {x y : Site d} {c : ℕ} (hp : Path (rst M ω) x y c) : Path (rst M ω) x y 0 := by
  induction hp with
  | nil => exact Path.nil _
  | cons hs _ ih =>
    obtain ⟨⟨a, _⟩, h1, h2⟩ := hs
    have := h _ ((mem_edgesIn a).2 ⟨mem_bx0.2 h1, mem_bx0.2 h2⟩)
    exact Path.cons (w := 0) ⟨⟨a, by simp [this]⟩, h1, h2⟩ ih

lemma bT_zero {M : ℕ} (hA : ∃ y ∈ A, supNorm y ≤ M) (ω : Config d) :
    bT M A ω = 0 ↔ ∃ y ∈ A, Cn (bx 0 M) 0 y ω := by
  rw [← Nat.le_zero, bT, dist_le_iff (rst_within hA ω)]
  constructor
  · rintro ⟨x, rfl, y, hy, c, hc, hp⟩
    exact ⟨y, hy, rst_zero hp (Nat.le_zero.1 hc)⟩
  · rintro ⟨y, hy, hr⟩
    exact ⟨0, rfl, y, hy, 0, le_rfl, cn_rst hr⟩

lemma bT_conn {M : ℕ} (hA : ∃ y ∈ A, supNorm y ≤ M) : Conn (bG d M) A {0} := by
  obtain ⟨k, x, hx, y, hy, c, _, hp⟩ := rst_within hA fun _ => true
  exact conn_of_path hx hy (hp.mono fun x y c h => (gstep_iff M _ x y c).2 h)

lemma bT_pos (hp : 0 < p ∧ p ≤ 1) {M : ℕ} (hA : ∃ y ∈ A, supNorm y ≤ M) :
    0 < Pb p fun ω => bT M A ω = 0 := by
  have hp' := And.intro hp.1.le hp.2
  refine lt_of_lt_of_le (b := Pb p fun ω => ∀ e ∈ edgesIn (bx (0 : Site d) M), ω e = true) ?_
    (Pb_mono p fun ω h => ?_)
  · rw [Pb_all hp']; simpa using pow_pos hp.1 _
  · obtain ⟨k, x, hx, y, hy, c, _, hpth⟩ := rst_within hA ω
    exact Nat.le_zero.1 (dist_le hx hy (rst_open h hpth))

lemma bT_gen (hp : 0 < p ∧ p ≤ 1) {M : ℕ} (hA : ∃ y ∈ A, supNorm y ≤ M) :
    GenB (pm (Edge d) p) (bT M A) (Pb p fun ω => bT M A ω = 0) := by
  have hp' := And.intro hp.1.le hp.2
  have hg := bT_pos hp hA
  rw [Pb, ← (int_ind _ (meas_bT M A) fun n => n = 0).2, (bT_int hp' M A fun n => ind (n = 0)).2]
    at hg ⊢
  refine ⟨fun z hz hz1 => ⟨(bT_int hp' M A (z ^ ·)).1, ?_⟩,
    fun z hz1 => ⟨(bT_int hp' M A (z ^ ·)).1, ?_⟩⟩
  · rw [(bT_int hp' M A (z ^ ·)).2]
    have := bern_bound (fun _ => hp) (bT_conn hA) hg hz hz1.ne
    rw [sgn_lt hz1] at this; linarith
  · rw [(bT_int hp' M A (z ^ ·)).2]
    have := bern_bound (fun _ => hp) (bT_conn hA) hg (by linarith) hz1.ne'
    rwa [sgn_gt hz1, one_mul, one_mul] at this

lemma lt_gen (hp : 0 < p ∧ p ≤ 1) {M0 : ℕ} (hA : ∃ y ∈ A, supNorm y ≤ M0) :
    0 < Pb p (fun ω => latticeTime ω A = 0) ∧
      GenB (pm (Edge d) p) (fun ω => latticeTime ω A) (Pb p fun ω => latticeTime ω A = 0) := by
  have hne : A.Nonempty := let ⟨y, hy, _⟩ := hA; ⟨y, hy⟩
  have hM : ∀ M, ∃ y ∈ A, supNorm y ≤ M0 + M := fun M =>
    let ⟨y, hy, h⟩ := hA; ⟨y, hy, by omega⟩
  have hle : ∀ M, (Pb p fun ω => bT (M0 + M) A ω = 0) ≤ Pb p fun ω => latticeTime ω A = 0 :=
    fun M => Pb_mono p fun ω h => Nat.le_zero.1 (h ▸ lt_le_bT (hM M) ω)
  set g := Pb p fun ω => latticeTime ω A = 0
  have hg : 0 < g := (bT_pos hp (hM 0)).trans_le (hle 0)
  have hm := meas_lt hne
  have hU : {ω : Config d | latticeTime ω A = 0} = ⋃ M, {ω | bT (M0 + M) A ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨M, h⟩ => Nat.le_zero.1 (h ▸ lt_le_bT (hM M) ω)⟩
    obtain ⟨M, hM'⟩ := eventually_atTop.1 (bT_ev hne ω)
    exact ⟨M, Nat.le_zero.1 (h ▸ hM' _ (Nat.le_add_left _ _))⟩
  have ht := tendsto_measure_iUnion_atTop (μ := pm (Edge d) p)
    (s := fun M => {ω | bT (M0 + M) A ω = 0}) fun M M' h ω (hω : bT _ A ω = 0) =>
      Nat.le_zero.1 (hω ▸ bT_anti (hM M) (Nat.add_le_add_left h _) ω)
  rw [← hU] at ht
  have ht' : Tendsto (fun M => Pb p fun ω => bT (M0 + M) A ω = 0) atTop (𝓝 g) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  refine ⟨hg, fun z hz hz1 => ?_, fun z hz1 => ?_⟩
  · have hi : Integrable (fun ω => z ^ latticeTime ω A) (pm (Edge d) p) :=
      Integrable.of_bound (measurable_comp hm (z ^ ·)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_one₀ hz.le hz1.le)
    refine ⟨hi, le_of_tendsto' (ht'.rpow_const (p := 1 - z) (Or.inl hg.ne')) fun M => ?_⟩
    obtain ⟨h1, h2⟩ := (bT_gen hp (hM M)).1 z hz hz1
    exact h2.trans (integral_mono h1 hi fun ω =>
      pow_le_pow_of_le_one hz.le hz1.le (lt_le_bT (hM M) ω))
  · have hz : 0 < z := by linarith
    have hdom : ∀ M, ∫ ω, z ^ latticeTime ω A ∂pm (Edge d) p ≤
        (Pb p fun ω => bT (M0 + M) A ω = 0) ^ (1 - z) ∧
        Integrable (fun ω => z ^ latticeTime ω A) (pm (Edge d) p) := by
      intro M
      obtain ⟨h1, h2⟩ := (bT_gen hp (hM M)).2 z hz1
      have h3 : ∀ ω, z ^ latticeTime ω A ≤ z ^ bT (M0 + M) A ω := fun ω =>
        pow_le_pow_right₀ hz1.le (lt_le_bT (hM M) ω)
      have hi : Integrable (fun ω => z ^ latticeTime ω A) (pm (Edge d) p) :=
        h1.mono' (measurable_comp hm (z ^ ·)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact h3 ω)
      exact ⟨(integral_mono hi h1 h3).trans h2, hi⟩
    exact ⟨(hdom 0).2, ge_of_tendsto' (ht'.rpow_const (Or.inl hg.ne')) fun M => (hdom M).1⟩

end Pass
end
end CriticalFPP.Proof

