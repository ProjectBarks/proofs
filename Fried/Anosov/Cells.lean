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

public import Fried.GeoContracts

/-! Descent of maps from the cells of a realization, and a composable form of cellwise
translation. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Anosov

open Set Filter Topology

noncomputable section

lemma sq_of_open {p : Plane} : p ∈ openSq → p ∈ unitSq := fun h =>
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
lemma isOpen_openSq : IsOpen openSq := isOpen_Ioo.prod isOpen_Ioo
lemma isCompact_unitSq : IsCompact unitSq := isCompact_Icc.prod isCompact_Icc
lemma zero_mem' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma one_mem' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

variable {A B Q : Type} {G : Gluing A B Q} {S : Surface}

/-- Compatibility with the gluings. -/
structure Compat (G : Gluing A B Q) {Y : Type} (g : Q → Plane → Y) : Prop where
  right : ∀ q, ∀ y ∈ Icc (0 : ℝ) 1, g q (1, y) = g (G.right q) (0, y)
  up : ∀ q, ∀ x ∈ Icc (0 : ℝ) 1, g q (x, 1) = g (G.up q) (x, 0)

lemma Compat.eqv {Y : Type} {g : Q → Plane → Y} (hg : Compat G g) {a b : Q × Plane}
    (h : Relation.EqvGen G.Glue a b) : g a.1 a.2 = g b.1 b.2 := by
  induction h with
  | rel _ _ h => cases h with
    | right q y hy => exact hg.right q y hy
    | up q x hx => exact hg.up q x hx
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable (R : Realization G S)

lemma cell_right (q : Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : R.cell q (1, y) = R.cell (G.right q) (0, y) :=
  (R.eq_iff _ _ _ ⟨one_mem', hy⟩ _ ⟨zero_mem', hy⟩).2 (.rel _ _ (.right q y hy))
lemma cell_up (q : Q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : R.cell q (x, 1) = R.cell (G.up q) (x, 0) :=
  (R.eq_iff _ _ _ ⟨hx, one_mem'⟩ _ ⟨hx, zero_mem'⟩).2 (.rel _ _ (.up q x hx))

/-- A chosen representative. -/
def rep (x : S) : Q × Plane := ((R.surj x).choose, (R.surj x).choose_spec.choose)

lemma rep_mem (x : S) : (rep R x).2 ∈ unitSq := (R.surj x).choose_spec.choose_spec.1
lemma cell_rep (x : S) : R.cell (rep R x).1 (rep R x).2 = x := (R.surj x).choose_spec.choose_spec.2

/-- Descent of a family of maps. -/
def desc {Y : Type} (g : Q → Plane → Y) (x : S) : Y := g (rep R x).1 (rep R x).2

lemma desc_cell {Y : Type} {g : Q → Plane → Y} (hg : Compat G g) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    desc R g (R.cell q p) = g q p :=
  hg.eqv (a := rep R _) (b := (q, p)) ((R.eq_iff _ _ _ (rep_mem R _) _ hp).1 (cell_rep R _))

/-- Continuity is checked on cells, also with a compact parameter. -/
lemma cont_param {T Y : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TopologicalSpace Y]
    {f : T × S → Y} (hf : ∀ q, ContinuousOn (fun z : T × Plane => f (z.1, R.cell q z.2)) (univ ×ˢ unitSq)) :
    Continuous f := by
  have := G.finite
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : CompactSpace unitSq := isCompact_iff_compactSpace.1 isCompact_unitSq
  let m : T × Q × unitSq → T × S := fun z => (z.1, R.cell z.2.1 z.2.2)
  have c0 : Continuous fun z : Q × unitSq => R.cell z.1 z.2 :=
    continuous_prod_of_discrete_left.2 fun q => (R.continuousOn q).domRestrict
  have hm : IsQuotientMap m := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨t, x⟩; obtain ⟨q, p, hp, rfl⟩ := R.surj x; exact ⟨(t, q, ⟨p, hp⟩), rfl⟩)
    (continuous_fst.prodMk (c0.comp continuous_snd))
  rw [hm.continuous_iff]
  have : Continuous fun z : Q × T × unitSq => f (z.2.1, R.cell z.1 z.2.2) :=
    continuous_prod_of_discrete_left.2 fun q =>
      (hf q).comp_continuous (f := fun z : T × unitSq => (z.1, (z.2 : Plane))) (by fun_prop)
        fun z => ⟨trivial, z.2.2⟩
  exact this.comp (f := fun z : T × Q × unitSq => (z.2.1, z.1, z.2.2)) (by fun_prop)

lemma cont_desc {Y : Type} [TopologicalSpace Y] {g : Q → Plane → Y} (hg : Compat G g)
    (hc : ∀ q, ContinuousOn (g q) unitSq) : Continuous (desc R g) := by
  have : Continuous fun z : Unit × S => desc R g z.2 := cont_param R fun q =>
    ((hc q).comp (s := univ ×ˢ unitSq) continuousOn_snd fun z hz => hz.2).congr
      fun z hz => desc_cell R hg q hz.2
  exact this.comp (f := fun x => ((), x)) (by fun_prop)

/-! ### Interior points -/

open Classical in
/-- Interior points are their own invariant. -/
def inner (q : Q) (p : Plane) : Option (Q × Plane) := if p ∈ openSq then some (q, p) else none

lemma compat_inner : Compat G inner := by
  constructor <;> intros <;> simp [inner, openSq]

lemma eq_of_cell_eq {q q' : Q} {p p' : Plane} (hp : p ∈ openSq) (hp' : p' ∈ unitSq)
    (h : R.cell q p = R.cell q' p') : q = q' ∧ p = p' := by
  have := compat_inner.eqv ((R.eq_iff _ _ _ (sq_of_open hp) _ hp').1 h)
  simp only [inner, hp, ite_true] at this
  split_ifs at this
  simpa using this

lemma isOpen_cell_image (q : Q) {V : Set Plane} (hV : IsOpen V) (hs : V ⊆ openSq) :
    IsOpen (R.cell q '' V) := by
  classical
  have := G.finite
  rw [← isClosed_compl_iff]
  let K : Q → Set Plane := fun q' => unitSq \ if q' = q then V else ∅
  have : (R.cell q '' V)ᶜ = ⋃ q', R.cell q' '' K q' := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨q', p, hp, rfl⟩ := R.surj x
      refine ⟨q', p, ⟨hp, ?_⟩, rfl⟩
      split_ifs with e
      · subst e; exact fun h => hx ⟨p, h, rfl⟩
      · exact id
    · rintro ⟨q', p', ⟨hp', hn⟩, rfl⟩ ⟨p, hp, e⟩
      obtain ⟨rfl, rfl⟩ := eq_of_cell_eq R (hs hp) hp' e
      exact hn (by simpa using hp)
  rw [this]
  refine isClosed_iUnion_of_finite fun q' => ?_
  have : IsOpen (if q' = q then V else ∅) := by split_ifs; exacts [hV, isOpen_empty]
  exact ((isCompact_unitSq.diff this).image_of_continuousOn
    ((R.continuousOn q').mono sdiff_subset)).isClosed

/-- Local coordinates in the open cell `q`. -/
def loc (q : Q) (x : S) : Plane := Function.invFunOn (R.cell q) openSq x

lemma loc_cell (q : Q) {p : Plane} (hp : p ∈ openSq) : loc R q (R.cell q p) = p :=
  (eq_of_cell_eq R (Function.invFunOn_mem ⟨p, hp, rfl⟩) (sq_of_open hp) (Function.invFunOn_eq ⟨p, hp, rfl⟩)).2

lemma contAt_loc (q : Q) {p : Plane} (hp : p ∈ openSq) : ContinuousAt (loc R q) (R.cell q p) := by
  rw [ContinuousAt, loc_cell R q hp]
  intro V hV
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 hV
  refine mem_map.2 (mem_of_superset ((isOpen_cell_image R q (hWo.inter isOpen_openSq)
    inter_subset_right).mem_nhds ⟨p, ⟨hpW, hp⟩, rfl⟩) ?_)
  rintro _ ⟨r, hr, rfl⟩
  rw [mem_preimage, loc_cell R q hr.2]; exact hW hr.1

/-! ### Cellwise translations -/

variable (G) in
/-- Inverse of `G.coord`. -/
def uncoord (σ : Gluing.Shape A B) (q : Q) (w : Plane) : Plane :=
  let a := σ.ex (G.col q); let b := σ.ey (G.row q); let d := a.1 * b.2 - a.2 * b.1
  ((w.1 * b.2 - w.2 * b.1) / d, (a.1 * w.2 - a.2 * w.1) / d)

lemma uncoord_coord {σ : Gluing.Shape A B} (hσ : σ.Valid G) (q : Q) (p : Plane) :
    uncoord G σ q (G.coord σ q p) = p := by
  have := (hσ q).ne'
  simp only [uncoord, Gluing.coord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ext <;> simp only <;> rw [div_eq_iff this] <;> ring

lemma cont_coord (σ : Gluing.Shape A B) (q : Q) : Continuous (G.coord σ q) := by
  unfold Gluing.coord; fun_prop
lemma cont_uncoord (σ : Gluing.Shape A B) (q : Q) : Continuous (uncoord G σ q) := by
  unfold uncoord; fun_prop

/-- Near each point of each cell, `h` is a translation in flat coordinates by one of finitely
many offsets. -/
def FinAff (σ σ' : Gluing.Shape A B) (h : S → S) : Prop :=
  ∀ q, ∀ p ∈ unitSq, ∃ C : Set Plane, C.Finite ∧ ∀ᶠ p' in 𝓝[unitSq] p,
    ∃ q', ∃ r' ∈ unitSq, h (R.cell q p') = R.cell q' r' ∧ G.coord σ' q' r' - G.coord σ q p' ∈ C

variable {R}

lemma FinAff.comp {σ σ₁ σ₂ : Gluing.Shape A B} {h₁ h₂ : S → S} (hσ : σ₁.Valid G)
    (H₁ : FinAff R σ σ₁ h₁) (H₂ : FinAff R σ₁ σ₂ h₂) : FinAff R σ σ₂ (h₂ ∘ h₁) := by
  have := G.finite
  intro q p hp
  obtain ⟨C, hC, h1⟩ := H₁ q p hp
  have key : ∀ (q₁ : Q) (c : Plane), ∃ D : Set Plane, D.Finite ∧ ∀ᶠ p' in 𝓝 p,
      ∀ r₁ ∈ unitSq, G.coord σ₁ q₁ r₁ - G.coord σ q p' = c →
        ∃ q₂, ∃ r₂ ∈ unitSq, h₂ (R.cell q₁ r₁) = R.cell q₂ r₂ ∧
          G.coord σ₂ q₂ r₂ - G.coord σ₁ q₁ r₁ ∈ D := by
    intro q₁ c
    let ρ := fun p' => uncoord G σ₁ q₁ (c + G.coord σ q p')
    have hρ : Continuous ρ := (cont_uncoord σ₁ q₁).comp (continuous_const.add (cont_coord σ q))
    have e : ∀ p' r₁, G.coord σ₁ q₁ r₁ - G.coord σ q p' = c → ρ p' = r₁ := fun p' r₁ h => by
      simp only [ρ, ← h, sub_add_cancel, uncoord_coord hσ]
    by_cases hm : ρ p ∈ unitSq
    · obtain ⟨D, hD, h2⟩ := H₂ q₁ _ hm
      refine ⟨D, hD, ?_⟩
      filter_upwards [hρ.continuousAt.eventually (eventually_nhdsWithin_iff.1 h2)] with p' hp' r₁ hr hc
      rw [e p' r₁ hc] at hp'; exact hp' hr
    · refine ⟨∅, finite_empty, ?_⟩
      filter_upwards [hρ.continuousAt.eventually
        (isCompact_unitSq.isClosed.isOpen_compl.mem_nhds hm)] with p' hp' r₁ hr hc
      rw [e p' r₁ hc] at hp'; exact absurd hr hp'
  choose D hD h2 using key
  refine ⟨⋃ c ∈ C, ⋃ q₁, (c + ·) '' D q₁ c,
    hC.biUnion fun c _ => finite_iUnion fun q₁ => (hD q₁ c).image _, ?_⟩
  have h3 : ∀ᶠ p' in 𝓝 p, ∀ c ∈ C, ∀ q₁, _ := (eventually_all_finite hC).2 fun c _ =>
    eventually_all.2 fun q₁ => h2 q₁ c
  filter_upwards [h1, mem_nhdsWithin_of_mem_nhds h3] with p' ⟨q₁, r₁, hr₁, e1, hc⟩ h3
  obtain ⟨q₂, r₂, hr₂, e2, hd⟩ := h3 _ hc q₁ r₁ hr₁ rfl
  refine ⟨q₂, r₂, hr₂, by simp [e1, e2], mem_iUnion₂.2 ⟨_, hc, mem_iUnion.2 ⟨q₁, _, hd, ?_⟩⟩⟩
  simp only; abel

/-- Between interior points, a continuous cellwise translation is locally a translation. -/
lemma FinAff.near {σ σ' : Gluing.Shape A B} {h : S → S} (H : FinAff R σ σ' h) (hc : Continuous h)
    {q q' : Q} {p r : Plane} (hp : p ∈ openSq) (hr : r ∈ openSq) (e : h (R.cell q p) = R.cell q' r) :
    ∃ t : Plane, ∀ᶠ p' in 𝓝 p, ∃ r' ∈ openSq, h (R.cell q p') = R.cell q' r' ∧
      G.coord σ' q' r' = G.coord σ q p' + t := by
  obtain ⟨C, hC, h1⟩ := H q p (sq_of_open hp)
  rw [nhdsWithin_eq_nhds.2 (mem_of_superset (isOpen_openSq.mem_nhds hp) fun _ => sq_of_open)] at h1
  have c1 : ContinuousAt (fun p' => h (R.cell q p')) p :=
    hc.continuousAt.comp ((R.continuousOn q).continuousAt
      (mem_of_superset (isOpen_openSq.mem_nhds hp) fun _ => sq_of_open))
  let g := fun p' => loc R q' (h (R.cell q p'))
  have c2 : ContinuousAt g p := ContinuousAt.comp (f := fun p' => h (R.cell q p'))
    (by rw [e]; exact contAt_loc R q' hr) c1
  have h2 : ∀ᶠ p' in 𝓝 p, h (R.cell q p') ∈ R.cell q' '' openSq :=
    c1.eventually_mem ((isOpen_cell_image R q' isOpen_openSq subset_rfl).mem_nhds ⟨r, hr, e.symm⟩)
  let D := fun p' => G.coord σ' q' (g p') - G.coord σ q p'
  have h3 : ∀ᶠ p' in 𝓝 p, (g p' ∈ openSq ∧ h (R.cell q p') = R.cell q' (g p')) ∧ D p' ∈ C := by
    filter_upwards [h1, h2] with p' ⟨q₁, r₁, hr₁, e1, hc1⟩ ⟨r₂, hr₂, e2⟩
    obtain ⟨rfl, rfl⟩ := eq_of_cell_eq R hr₂ hr₁ (e2.trans e1)
    have : g p' = r₂ := by simp only [g, ← e2, loc_cell R _ hr₂]
    simp only [D, this]; exact ⟨⟨hr₂, e2.symm⟩, hc1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (isOpen_openSq.mem_nhds hp))
  have cD : ContinuousOn D (Metric.ball p ε) := fun p' hp' => by
    obtain ⟨⟨⟨hr', e'⟩, -⟩, hp''⟩ := hball p' hp'
    have c1' : ContinuousAt (fun p' => h (R.cell q p')) p' :=
      hc.continuousAt.comp ((R.continuousOn q).continuousAt
        (mem_of_superset (isOpen_openSq.mem_nhds hp'') fun _ => sq_of_open))
    have c2' : ContinuousAt g p' := ContinuousAt.comp (f := fun p' => h (R.cell q p'))
      (by rw [e']; exact contAt_loc R q' hr') c1'
    exact (((cont_coord σ' q').continuousAt.comp c2').sub (cont_coord σ q).continuousAt).continuousWithinAt
  refine ⟨D p, ?_⟩
  filter_upwards [Metric.ball_mem_nhds p hε] with p' hp'
  refine ⟨g p', (hball p' hp').1.1.1, (hball p' hp').1.1.2, ?_⟩
  rw [← (convex_ball p ε).isPreconnected.constant_of_mapsTo hC.isDiscrete cD
    (fun z hz => (hball z hz).1.2) hp' (Metric.mem_ball_self hε)]
  simp [D]

end

end Fried.Anosov
