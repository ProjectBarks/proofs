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

/-! Holonomy of paths in a translation structure. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Fields

open Set Filter Topology

lemma ab1 {E : Type*} [AddCommGroup E] {a b c d e : E} (h : a - (b + (e - d)) = c - e) : a - b = c - d := by
  rw [← sub_eq_zero, ← sub_eq_zero.2 h]; abel
lemma ab2 {E : Type*} [AddCommGroup E] (a b d : E) : a - b = (a - d) - (b - d) := by abel
lemma ab3 {E : Type*} [AddCommGroup E] (a b : E) : b + (a - b) = a := by abel
lemma ab4 {E : Type*} [AddCommGroup E] {a b c d : E} (h : a - b = c - d) : a - c = b - d := by
  rw [← sub_eq_zero, ← sub_eq_zero.2 h]; abel

lemma act_one' (p : Plane) : act 1 p = p := by simp [act]

/-- A function that is locally constant on a preconnected set is constant there. -/
lemma const_of_locConst {X Y : Type} [TopologicalSpace X] {K : Set X} (hK : IsPreconnected K)
    {d : X → Y} (h : ∀ t ∈ K, ∀ᶠ s in 𝓝[K] t, d s = d t) {s t : X} (hs : s ∈ K) (ht : t ∈ K) :
    d s = d t := by
  have := isPreconnected_iff_preconnectedSpace.1 hK
  have hl : IsLocallyConstant fun x : K => d x :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (eventually_nhds_subtype_iff K x fun s => d s = d x).2 (h x x.2)
  exact hl.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩

variable {S : Surface} {F : FlatStructure S}

/-- Two charts of a translation structure differ locally by a translation. -/
lemma trans_near (hF : F.IsTranslation) {c c' : Chart S} (hc : c ∈ F.atlas) (hc' : c' ∈ F.atlas)
    {x : S} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    ∀ᶠ y in 𝓝 x, c' y = c y + (c' x - c x) := by
  obtain ⟨d, hd⟩ := hF c hc c' hc' x ⟨hx, hx'⟩
  have h : ∀ᶠ y in 𝓝 x, c' y = c y + d := by
    filter_upwards [(c.continuousAt hx).eventually hd, c.open_source.mem_nhds hx] with y hy hy'
    simpa [c.left_inv hy', act_one'] using hy
  rw [h.self_of_nhds, add_sub_cancel_left]
  exact h

section Dev
variable {X : Type} [TopologicalSpace X]

/-- `Γ` develops `γ` near `t` within `K`. -/
def DevAt (F : FlatStructure S) (K : Set X) (γ : X → S) (Γ : X → Plane) (t : X) : Prop :=
  ∃ c ∈ F.atlas, γ t ∈ c.source ∧
    ∀ᶠ s in 𝓝[K] t, γ s ∈ c.source ∧ Γ s - c (γ s) = Γ t - c (γ t)

/-- `Γ` is a development of the map `γ` on `K` in the translation structure `F`: locally it
agrees with the charts up to translation. -/
def Develops (F : FlatStructure S) (K : Set X) (γ : X → S) (Γ : X → Plane) : Prop :=
  ContinuousOn γ K ∧ ∀ t ∈ K, DevAt F K γ Γ t

variable {K K' : Set X} {γ γ' : X → S} {Γ Γ' : X → Plane} {t : X}

lemma DevAt.mono (h : DevAt F K γ Γ t) (hK : K' ⊆ K) : DevAt F K' γ Γ t := by
  obtain ⟨c, hc, ht, h⟩ := h
  exact ⟨c, hc, ht, h.filter_mono (nhdsWithin_mono _ hK)⟩

lemma DevAt.add (h : DevAt F K γ Γ t) (e : Plane) : DevAt F K γ (fun s => Γ s + e) t := by
  obtain ⟨c, hc, ht, h⟩ := h
  exact ⟨c, hc, ht, h.mono fun s hs => ⟨hs.1, by
    simp only [add_sub_right_comm _ e, hs.2]⟩⟩

lemma DevAt.congr (h : DevAt F K γ Γ t) (ht : t ∈ K) (h1 : EqOn γ' γ K) (h2 : EqOn Γ' Γ K) :
    DevAt F K γ' Γ' t := by
  obtain ⟨c, hc, hx, h⟩ := h
  refine ⟨c, hc, by rwa [h1 ht], ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with s hs hsK
  rw [h1 hsK, h2 hsK, h1 ht, h2 ht]; exact hs

lemma DevAt.of_chart {c : Chart S} (hc : c ∈ F.atlas) (ht : γ t ∈ c.source) (k : Plane)
    (h : ∀ᶠ s in 𝓝[K] t, γ s ∈ c.source ∧ Γ s = c (γ s) + k) (htK : t ∈ K) : DevAt F K γ Γ t :=
  ⟨c, hc, ht, h.mono fun s hs => ⟨hs.1, by rw [hs.2, (h.self_of_nhdsWithin htK).2]; abel⟩⟩

/-- A development agrees locally with every chart. -/
lemma DevAt.in_chart (hF : F.IsTranslation) (h : DevAt F K γ Γ t) (hγ : ContinuousWithinAt γ K t)
    {c : Chart S} (hc : c ∈ F.atlas) (ht : γ t ∈ c.source) :
    ∀ᶠ s in 𝓝[K] t, γ s ∈ c.source ∧ Γ s - c (γ s) = Γ t - c (γ t) := by
  obtain ⟨c', hc', ht', h⟩ := h
  filter_upwards [h, hγ.eventually (trans_near hF hc hc' ht ht'),
    hγ.eventually (c.open_source.mem_nhds ht)] with s hs h1 h2
  refine ⟨h2, ?_⟩
  have := hs.2
  rw [h1] at this
  exact ab1 this

lemma DevAt.union (hF : F.IsTranslation) (h : DevAt F K γ Γ t) (h' : DevAt F K' γ Γ t)
    (hγ : ContinuousWithinAt γ K' t) : DevAt F (K ∪ K') γ Γ t := by
  obtain ⟨c, hc, ht, h⟩ := h
  exact ⟨c, hc, ht, by rw [nhdsWithin_union, eventually_sup]; exact ⟨h, h'.in_chart hF hγ hc ht⟩⟩

lemma DevAt.contWithinAt (h : DevAt F K γ Γ t) (hγ : ContinuousWithinAt γ K t) :
    ContinuousWithinAt Γ K t := by
  obtain ⟨c, hc, ht, h⟩ := h
  have : ContinuousWithinAt (fun s => c (γ s) + (Γ t - c (γ t))) K t :=
    ((c.continuousAt ht).comp_continuousWithinAt hγ).add continuousWithinAt_const
  exact this.congr_of_eventuallyEq (h.mono fun s hs => by beta_reduce; rw [← hs.2, ab3]) (ab3 _ _).symm

lemma Develops.mono (h : Develops F K γ Γ) (hK : K' ⊆ K) : Develops F K' γ Γ :=
  ⟨h.1.mono hK, fun t ht => (h.2 t (hK ht)).mono hK⟩

lemma Develops.add (h : Develops F K γ Γ) (e : Plane) : Develops F K γ fun s => Γ s + e :=
  ⟨h.1, fun t ht => (h.2 t ht).add e⟩

lemma Develops.congr (h : Develops F K γ Γ) (h1 : EqOn γ' γ K) (h2 : EqOn Γ' Γ K) :
    Develops F K γ' Γ' := ⟨h.1.congr h1, fun t ht => (h.2 t ht).congr ht h1 h2⟩

lemma Develops.contOn (h : Develops F K γ Γ) : ContinuousOn Γ K :=
  fun t ht => (h.2 t ht).contWithinAt (h.1 t ht)

lemma Develops.comp {Y : Type} [TopologicalSpace Y] (h : Develops F K γ Γ) {L : Set Y}
    {g : Y → X} (hg : ContinuousOn g L) (hm : MapsTo g L K) :
    Develops F L (fun s => γ (g s)) fun s => Γ (g s) := by
  refine ⟨h.1.comp hg hm, fun t ht => ?_⟩
  obtain ⟨c, hc, hx, h2⟩ := h.2 _ (hm ht)
  exact ⟨c, hc, hx, ((hg t ht).tendsto_nhdsWithin hm).eventually h2⟩

lemma develops_of_chart {c : Chart S} (hc : c ∈ F.atlas) (hγ : ContinuousOn γ K)
    (hm : ∀ t ∈ K, γ t ∈ c.source) : Develops F K γ fun s => c (γ s) :=
  ⟨hγ, fun t ht => ⟨c, hc, hm t ht, by
    filter_upwards [self_mem_nhdsWithin] with s hs; exact ⟨hm s hs, by simp⟩⟩⟩

/-- Two developments on a preconnected set differ by a constant. -/
theorem Develops.sub_eq (hF : F.IsTranslation) (hK : IsPreconnected K) (h : Develops F K γ Γ)
    (h' : Develops F K γ Γ') {s : X} (hs : s ∈ K) (ht : t ∈ K) : Γ s - Γ' s = Γ t - Γ' t := by
  refine const_of_locConst hK (d := fun s => Γ s - Γ' s) (fun t ht => ?_) hs ht
  obtain ⟨c, hc, hx, h1⟩ := h.2 t ht
  filter_upwards [h1, (h'.2 t ht).in_chart hF (h.1 t ht) hc hx] with s a b
  rw [ab2 _ _ (c (γ s)), a.2, b.2, ← ab2]

lemma Develops.sub_sub (hF : F.IsTranslation) (hK : IsPreconnected K) (h : Develops F K γ Γ)
    (h' : Develops F K γ Γ') {s : X} (hs : s ∈ K) (ht : t ∈ K) : Γ s - Γ t = Γ' s - Γ' t :=
  ab4 (h.sub_eq hF hK h' hs ht)

end Dev

/-! ### Paths -/

lemma Develops.join (hF : F.IsTranslation) {γ : ℝ → S} {Γ Γ' : ℝ → Plane} {a b d : ℝ}
    (hab : a ≤ b) (hbd : b ≤ d) (h : Develops F (Icc a b) γ Γ) (h' : Develops F (Icc b d) γ Γ')
    (e : Γ b = Γ' b) :
    Develops F (Icc a d) γ fun s => if s ≤ b then Γ s else Γ' s := by
  have h1 : Develops F (Icc a b) γ fun s => if s ≤ b then Γ s else Γ' s :=
    h.congr (fun _ _ => rfl) fun s hs => ite_eq_left hs.2
  have h2 : Develops F (Icc b d) γ fun s => if s ≤ b then Γ s else Γ' s :=
    h'.congr (fun _ _ => rfl) fun s hs => by
      rcases hs.1.eq_or_lt with rfl | hl
      · simp [e]
      · exact ite_eq_right (not_le.2 hl)
  rw [← Icc_union_Icc_eq_Icc hab hbd]
  refine ⟨h1.1.union_of_isClosed h2.1 isClosed_Icc isClosed_Icc, fun t ht => ?_⟩
  by_cases m1 : t ∈ Icc a b <;> by_cases m2 : t ∈ Icc b d
  · exact (h1.2 t m1).union hF (h2.2 t m2) (h2.1 t m2)
  · obtain ⟨c, hc, hx, h3⟩ := h1.2 t m1
    refine ⟨c, hc, hx, ?_⟩
    rwa [nhdsWithin_union, eventually_sup, and_iff_left (eventually_nhdsWithin_iff.2
      (mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds m2) fun s hs h' => absurd h' hs))]
  · obtain ⟨c, hc, hx, h3⟩ := h2.2 t m2
    refine ⟨c, hc, hx, ?_⟩
    rwa [nhdsWithin_union, eventually_sup, and_iff_right (eventually_nhdsWithin_iff.2
      (mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds m1) fun s hs h' => absurd h' hs))]
  · exact absurd ht (by simp [m1, m2])

/-- A development on an open interval extends to its endpoints. -/
lemma Develops.Icc_of_Ioo (hF : F.IsTranslation) {γ : ℝ → S} {Γ : ℝ → Plane} {a b : ℝ}
    (hab : a < b) (hγ : ContinuousOn γ (Icc a b)) (hΓ : ContinuousOn Γ (Icc a b))
    (hs : ∀ t ∈ Icc a b, γ t ∉ F.sing) (h : Develops F (Ioo a b) γ Γ) :
    Develops F (Icc a b) γ Γ := by
  refine ⟨hγ, fun t ht => ?_⟩
  obtain ⟨c, hc, hx⟩ := F.atlas_cover _ (hs t ht)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ t ht).eventually (c.open_source.mem_nhds hx))
  set l := max a (t - ε / 2)
  set r := min b (t + ε / 2)
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have htl : l ≤ t := max_le ht.1 (by linarith)
  have htr : t ≤ r := le_min ht.2 (by linarith)
  have hlr : l < r := max_lt (lt_min hab (by linarith [ht.1])) (lt_min (by linarith [ht.2]) (by linarith))
  have hsrc : ∀ s ∈ Icc l r, γ s ∈ c.source := fun s hs' => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := (le_max_right a (t - ε / 2)).trans hs'.1
    have := hs'.2.trans (min_le_right b (t + ε / 2))
    constructor <;> linarith, hsub hs'⟩
  have hI : Ioo l r ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hmid : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hopen := fun s (hs' : s ∈ Ioo l r) => (h.mono hI).sub_eq hF isPreconnected_Ioo
    (develops_of_chart hc (hγ.mono (Ioo_subset_Icc_self.trans hsub))
      fun s hs' => hsrc s (Ioo_subset_Icc_self hs')) hs' hmid
  have hcl : EqOn (fun s => Γ s - c (γ s)) (fun _ => Γ ((l + r) / 2) - c (γ ((l + r) / 2))) (Icc l r) :=
    Set.EqOn.of_subset_closure hopen
      ((hΓ.mono hsub).sub (c.continuousOn.comp (hγ.mono hsub) hsrc)) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hlr.ne])
  have hmem : Icc l r ∈ 𝓝[Icc a b] t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (a := t - ε / 2) (b := t + ε / 2) (by linarith) (by linarith))] with s h1 h2
    exact ⟨max_le h1.1 h2.1, le_min h1.2 h2.2⟩
  refine ⟨c, hc, hx, ?_⟩
  filter_upwards [hmem] with s hs'
  exact ⟨hsrc s hs', (hcl hs').trans (hcl ⟨htl, htr⟩).symm⟩

/-- Developments on consecutive unit intervals glue. -/
lemma Develops.of_segments (hF : F.IsTranslation) {γ : ℝ → S} {Γ : ℝ → Plane} {n : ℕ}
    (hn : 0 < n) (h : ∀ i < n, Develops F (Icc (i : ℝ) (i + 1)) γ Γ) :
    Develops F (Icc (0 : ℝ) n) γ Γ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simpa using h 0 hn
    · have := (ih n.succ_pos fun i hi => h i (by omega)).join hF (Nat.cast_nonneg _)
        (by linarith) (h (n + 1) (by omega)) rfl
      simpa using this

/-- Every continuous path avoiding the singularities has a development. -/
theorem exists_develops (hF : F.IsTranslation) {γ : ℝ → S} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hs : ∀ t ∈ Icc a b, γ t ∉ F.sing) :
    ∃ Γ, Develops F (Icc a b) γ Γ := by
  obtain ⟨T, h0, hT, ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun c : F.atlas => {t | γ t ∈ c.1.source})
    (fun c => c.1.open_source.preimage hγ.domRestrict)
    (fun t _ => by
      obtain ⟨c, hc, ht⟩ := F.atlas_cover _ (hs t t.2)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, ht⟩)
  have key : ∀ n, ∃ Γ, Develops F (Icc a (T n)) γ Γ := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      obtain ⟨c, hc, ht⟩ := F.atlas_cover _ (hs a ⟨le_rfl, hab⟩)
      exact ⟨_, develops_of_chart hc (hγ.mono (Icc_subset_Icc_right hab))
        fun t ht' => by rwa [le_antisymm ht'.2 ht'.1]⟩
    | succ n ih =>
      obtain ⟨Γ, hΓ⟩ := ih
      obtain ⟨c, hc⟩ := hc n
      have hle : (T n : ℝ) ≤ T (n + 1) := hT (Nat.le_succ n)
      have hsub : Icc (T n : ℝ) (T (n + 1)) ⊆ Icc a b := Icc_subset_Icc (T n).2.1 (T (n + 1)).2.2
      have h2 := (develops_of_chart c.2 (hγ.mono hsub) fun t ht =>
        hc (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (T n) (T (n + 1)) from ht)).add
        (Γ (T n) - c.1 (γ (T n)))
      exact ⟨_, hΓ.join hF (T n).2.1 hle h2 (by simp)⟩
  have := key m
  rwa [hm m le_rfl] at this

/-- The path `γ` on `[0, 1]` has holonomy `h` in the translation structure `F`. -/
def HasHolonomy (F : FlatStructure S) (γ : ℝ → S) (h : Plane) : Prop :=
  ∃ Γ, Develops F (Icc 0 1) γ Γ ∧ Γ 1 - Γ 0 = h

/-- The loop `γ` has holonomy `h` in `F`. -/
def LoopHolonomy (F : FlatStructure S) (γ : Loop S) (h : Plane) : Prop :=
  HasHolonomy F (fun t => γ t) h

theorem HasHolonomy.unique (hF : F.IsTranslation) {γ : ℝ → S} {h h' : Plane}
    (H : HasHolonomy F γ h) (H' : HasHolonomy F γ h') : h = h' := by
  obtain ⟨Γ, hΓ, rfl⟩ := H
  obtain ⟨Γ', hΓ', rfl⟩ := H'
  exact hΓ.sub_sub hF isPreconnected_Icc hΓ' ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

theorem exists_hasHolonomy (hF : F.IsTranslation) {γ : ℝ → S} (hγ : ContinuousOn γ (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ F.sing) : ∃ h, HasHolonomy F γ h := by
  obtain ⟨Γ, hΓ⟩ := exists_develops hF zero_le_one hγ hs
  exact ⟨_, Γ, hΓ, rfl⟩

open Classical in
/-- Holonomy of a path, `0` if undefined. -/
noncomputable def holonomy (F : FlatStructure S) (γ : ℝ → S) : Plane :=
  if h : ∃ h, HasHolonomy F γ h then h.choose else 0

lemma HasHolonomy.eq (hF : F.IsTranslation) {γ : ℝ → S} {h : Plane} (H : HasHolonomy F γ h) :
    holonomy F γ = h := by
  have : ∃ h, HasHolonomy F γ h := ⟨h, H⟩
  rw [holonomy, dite_eq_left this]
  exact this.choose_spec.unique hF H

end Fried.Fields
