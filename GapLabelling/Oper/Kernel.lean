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

public import GapLabelling.Oper.Algebra
public import GapLabelling.Oper.Tensor

@[expose] public section

section
/-!
# Equivariant kernels with finite propagation over the cut plane

A site is a pair `(t, l)` of a type and a lattice vector. In the fibre over `p`, the site
`(t, l)` reads its data at `p - proj l`. `Ker o τ H` is an equivariant family of matrices
`k p a b : H →L[ℂ] H` (from site `b` to site `a`) with finite propagation whose entries are
cut functions. `K.act p` is its action on arbitrary families `τ × Lam → H`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Locality and boundedness -/

/-- `f` is constant on the cells cut out by finitely many lines. -/
def Lcl (o : Off) {A : Type*} (f : Pl → A) : Prop :=
  ∃ L : Finset Line, ∀ p q, (∀ l ∈ L, bit o l p = bit o l q) → f p = f q

/-- `P` holds only in a bounded region. -/
def Bnd (P : Pl → Prop) : Prop := ∃ R : ℝ, ∀ p, P p → |p.1| ≤ R ∧ |p.2| ≤ R

namespace Lcl

variable {o : Off} {A B C : Type*} {f : Pl → A} {g : Pl → B}

theorem const (a : A) : Lcl o fun _ => a := ⟨∅, fun _ _ _ => rfl⟩

theorem map (hf : Lcl o f) (F : A → B) : Lcl o fun p => F (f p) :=
  let ⟨L, hL⟩ := hf; ⟨L, fun p q h => congrArg F (hL p q h)⟩

theorem map₂ (hf : Lcl o f) (hg : Lcl o g) (F : A → B → C) : Lcl o fun p => F (f p) (g p) := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨L ∪ M, fun p q h => by
    simp only [hL p q fun l hl => h l (Finset.mem_union_left _ hl),
      hM p q fun l hl => h l (Finset.mem_union_right _ hl)]⟩

theorem congr (hf : Lcl o f) {f' : Pl → A} (h : ∀ p, f p = f' p) : Lcl o f' :=
  (funext h) ▸ hf

theorem finset {ι : Type*} (s : Finset ι) {F : ι → Pl → A} (h : ∀ i ∈ s, Lcl o (F i)) :
    Lcl o fun p (i : s) => F i p := by
  classical
  choose! L hL using h
  exact ⟨s.biUnion L, fun p q hpq => funext fun i =>
    hL i i.2 p q fun l hl => hpq l (Finset.mem_biUnion.2 ⟨i, i.2, hl⟩)⟩

theorem pi {ι : Type*} [Finite ι] {δ : ι → Type*} {F : ∀ i, Pl → δ i}
    (h : ∀ i, Lcl o (F i)) : Lcl o fun p i => F i p := by
  classical
  have := Fintype.ofFinite ι
  choose L hL using h
  exact ⟨Finset.univ.biUnion L, fun p q hpq => funext fun i =>
    hL i p q fun l hl => hpq l (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hl⟩)⟩

theorem finite_range (hf : Lcl o f) : (Set.range f).Finite := by
  obtain ⟨L, hL⟩ := hf
  have : Nonempty A := ⟨f 0⟩
  obtain ⟨G, hG⟩ := factors_pat hL
  exact (Set.finite_range G).subset (by rintro _ ⟨p, rfl⟩; exact ⟨_, (hG p).symm⟩)

theorem bind (hf : Lcl o f) {F : A → Pl → B} (hF : ∀ a ∈ Set.range f, Lcl o (F a)) :
    Lcl o fun p => F (f p) p := by
  have : Finite (Set.range f) := hf.finite_range.to_subtype
  have h2 : Lcl o fun p (a : Set.range f) => F a p := pi fun a => hF a a.2
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := h2
  refine ⟨L ∪ M, fun p q h => ?_⟩
  have e1 := hL p q fun l hl => h l (Finset.mem_union_left _ hl)
  have e2 := congrFun (hM p q fun l hl => h l (Finset.mem_union_right _ hl)) ⟨f q, q, rfl⟩
  simp only [e1]
  exact e2

theorem sum {ι : Type*} [AddCommMonoid B] (s : Finset ι) {F : ι → Pl → B}
    (h : ∀ i ∈ s, Lcl o (F i)) : Lcl o fun p => ∑ i ∈ s, F i p :=
  ((finset s h).map fun v => ∑ i : s, v i).congr fun p =>
    Finset.sum_coe_sort s fun i => F i p

theorem forall_mem {ι : Type*} (s : Finset ι) {F : ι → Pl → Prop}
    (h : ∀ i ∈ s, Lcl o (F i)) : Lcl o fun p => ∀ i ∈ s, F i p :=
  ((finset s h).map fun v => ∀ i, v i).congr fun _ => propext Subtype.forall

theorem exists_mem {ι : Type*} (s : Finset ι) {F : ι → Pl → Prop}
    (h : ∀ i ∈ s, Lcl o (F i)) : Lcl o fun p => ∃ i ∈ s, F i p :=
  ((finset s h).map fun v => ∃ i, v i).congr fun _ => propext ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

theorem shift (hf : Lcl o f) (h : Lam) : Lcl o fun p => f (p - proj h) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L.image (pull (-h)), fun p q e => hL _ _ fun l hl => ?_⟩
  have := e _ (Finset.mem_image_of_mem (pull (-h)) hl)
  simpa [sub_eq_add_neg] using this

theorem shift' (hf : Lcl o f) (h : Lam) : Lcl o fun p => f (p + proj h) := by
  obtain ⟨L, hL⟩ := hf
  refine ⟨L.image (pull h), fun p q e => hL _ _ fun l hl => ?_⟩
  have := e _ (Finset.mem_image_of_mem (pull h) hl)
  simpa using this

theorem of_cut {A : Type} [Zero A] {f : Pl → A} (hf : IsCut o f) : Lcl o f := isCut_lines hf

theorem measurable [MeasurableSpace A] (hf : Lcl o f) : Measurable f := by
  obtain ⟨L, hL⟩ := hf
  have : Nonempty A := ⟨f 0⟩
  obtain ⟨G, hG⟩ := factors_pat hL
  rw [show f = G ∘ pat o L from funext hG]
  exact (measurable_of_finite G).comp (measurable_pat L)

theorem exists_bound {E : Type*} [Norm E] {f : Pl → E} (hf : Lcl o f) :
    ∃ C, ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.finite_range.image norm).bddAbove
  exact ⟨C, fun p => hC ⟨_, ⟨p, rfl⟩, rfl⟩⟩

end Lcl

namespace Bnd

variable {P Q : Pl → Prop}

theorem mono (h : Bnd Q) (hPQ : ∀ p, P p → Q p) : Bnd P :=
  let ⟨R, hR⟩ := h; ⟨R, fun p hp => hR p (hPQ p hp)⟩

theorem or (h : Bnd P) (h' : Bnd Q) : Bnd fun p => P p ∨ Q p := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨S, hS⟩ := h'
  refine ⟨max R S, fun p hp => ?_⟩
  rcases hp with hp | hp
  · exact ⟨(hR p hp).1.trans (le_max_left _ _), (hR p hp).2.trans (le_max_left _ _)⟩
  · exact ⟨(hS p hp).1.trans (le_max_right _ _), (hS p hp).2.trans (le_max_right _ _)⟩

theorem false : Bnd fun _ => False := ⟨0, fun _ h => h.elim⟩

theorem exists_mem {ι : Type*} (s : Finset ι) {F : ι → Pl → Prop}
    (h : ∀ i ∈ s, Bnd (F i)) : Bnd fun p => ∃ i ∈ s, F i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Bnd.false.mono fun p hp => by simp at hp
  | insert i s _ ih =>
    exact ((h i (Finset.mem_insert_self _ _)).or
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono fun p hp => by
        simpa using hp

theorem shift (h : Bnd P) (v : Pl) : Bnd fun p => P (p - v) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R + |v.1| + |v.2|, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hR _ hp
  have e1 := abs_add_le (p.1 - v.1) v.1
  have e2 := abs_add_le (p.2 - v.2) v.2
  simp only [sub_add_cancel, Prod.fst_sub, Prod.snd_sub] at *
  constructor <;> linarith [abs_nonneg v.1, abs_nonneg v.2]

theorem of_cut {o : Off} {A : Type} [Zero A] {f : Pl → A} (hf : IsCut o f) :
    Bnd fun p => f p ≠ 0 := hf.1

end Bnd

theorem isCut_mk {o : Off} {A : Type} [Zero A] {f : Pl → A} (hl : Lcl o f)
    (hb : Bnd fun p => f p ≠ 0) : IsCut o f := by
  obtain ⟨L, hL⟩ := hl
  exact ⟨hb, L, fun p q h => hL p q fun l hl => bit_iff.2 (h l hl)⟩

/-! ### Kernels -/

/-- Translate a site. -/
def sh {τ : Type} (h : Lam) (a : τ × Lam) : τ × Lam := (a.1, a.2 + h)

@[simp] theorem sh_fst {τ : Type} (h : Lam) (a : τ × Lam) : (sh h a).1 = a.1 := rfl
@[simp] theorem sh_snd {τ : Type} (h : Lam) (a : τ × Lam) : (sh h a).2 = a.2 + h := rfl
@[simp] theorem sh_zero {τ : Type} (a : τ × Lam) : sh 0 a = a := by simp [sh]
theorem sh_sh {τ : Type} (h h' : Lam) (a : τ × Lam) : sh h (sh h' a) = sh (h' + h) a := by
  simp [sh, add_assoc]

/-- The sites whose offset from `a` lies in `S`. -/
def nbr (τ : Type) [Fintype τ] (S : Finset Lam) (a : τ × Lam) : Finset (τ × Lam) :=
  Finset.univ ×ˢ S.image (a.2 + ·)

theorem mem_nbr {τ : Type} [Fintype τ] {S : Finset Lam} {a b : τ × Lam} :
    b ∈ nbr τ S a ↔ b.2 - a.2 ∈ S := by
  simp only [nbr, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨fun ⟨h, hh, e⟩ => by rwa [← e, add_sub_cancel_left],
    fun h => ⟨_, h, add_sub_cancel _ _⟩⟩

/-- An equivariant family of matrices with finite propagation and cut entries. -/
structure Ker (o : Off) (τ H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The block from site `b` to site `a` in the fibre over `p`. -/
  k : Pl → τ × Lam → τ × Lam → H →L[ℂ] H
  equi : ∀ p a b h, k (p + proj h) (sh h a) (sh h b) = k p a b
  prop : ∃ S : Finset Lam, ∀ p a b, k p a b ≠ 0 → b.2 - a.2 ∈ S
  lcl : ∀ a b, Lcl o fun p => k p a b
  bnd : ∀ t : τ, Bnd fun p => ∃ b, k p (t, 0) b ≠ 0

namespace Ker

variable {o : Off} {τ H : Type} [Fintype τ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

@[ext] theorem ext {K L : Ker o τ H} (h : ∀ p a b, K.k p a b = L.k p a b) : K = L := by
  obtain ⟨k, _, _, _, _⟩ := K
  obtain ⟨k', _, _, _, _⟩ := L
  obtain rfl : k = k' := funext fun p => funext fun a => funext fun b => h p a b
  rfl

/-- The offsets occurring in `K`. -/
def offs (K : Ker o τ H) : Finset Lam := K.prop.choose

theorem mem_offs (K : Ker o τ H) {p : Pl} {a b : τ × Lam} (h : K.k p a b ≠ 0) :
    b.2 - a.2 ∈ K.offs := K.prop.choose_spec p a b h

/-- The possible sources of `a`. -/
def nb (K : Ker o τ H) (a : τ × Lam) : Finset (τ × Lam) := nbr τ K.offs a

theorem mem_nb (K : Ker o τ H) {p : Pl} {a b : τ × Lam} (h : K.k p a b ≠ 0) :
    b ∈ K.nb a := mem_nbr.2 (K.mem_offs h)

theorem eq_zero_of_notMem (K : Ker o τ H) {p : Pl} {a b : τ × Lam} (h : b ∉ K.nb a) :
    K.k p a b = 0 := by_contra fun h' => h (K.mem_nb h')

/-- The possible targets of `b`. -/
def nb' (K : Ker o τ H) (b : τ × Lam) : Finset (τ × Lam) := nbr τ (K.offs.image (- ·)) b

theorem mem_nb' (K : Ker o τ H) {p : Pl} {a b : τ × Lam} (h : K.k p a b ≠ 0) :
    a ∈ K.nb' b := mem_nbr.2 (Finset.mem_image.2 ⟨_, K.mem_offs h, neg_sub _ _⟩)

theorem k_rel (K : Ker o τ H) (p : Pl) (a b : τ × Lam) :
    K.k p a b = K.k (p - proj a.2) (a.1, 0) (b.1, b.2 - a.2) := by
  rw [← K.equi (p - proj a.2) (a.1, 0) (b.1, b.2 - a.2) a.2]
  simp [sh]

/-- The action on families. -/
def act (K : Ker o τ H) (p : Pl) (x : τ × Lam → H) (a : τ × Lam) : H :=
  ∑ b ∈ K.nb a, K.k p a b (x b)

theorem act_eq_sum (K : Ker o τ H) (p : Pl) (x : τ × Lam → H) (a : τ × Lam)
    (s : Finset (τ × Lam)) (hs : ∀ b, K.k p a b ≠ 0 → b ∈ s) :
    K.act p x a = ∑ b ∈ s, K.k p a b (x b) := by
  classical
  have h1 : ∑ b ∈ K.nb a, K.k p a b (x b) = ∑ b ∈ K.nb a ∪ s, K.k p a b (x b) :=
    Finset.sum_subset Finset.subset_union_left fun b _ hb => by
      rw [K.eq_zero_of_notMem hb]; rfl
  rw [act, h1]
  exact (Finset.sum_subset Finset.subset_union_right fun b _ hb => by
    rw [not_not.1 fun h => hb (hs b h)]; rfl).symm

theorem act_add (K : Ker o τ H) (p : Pl) (x y : τ × Lam → H) :
    K.act p (x + y) = K.act p x + K.act p y := by
  funext a; simp [act, Finset.sum_add_distrib]

theorem act_smul (K : Ker o τ H) (p : Pl) (c : ℂ) (x : τ × Lam → H) :
    K.act p (c • x) = c • K.act p x := by
  funext a; simp [act, Finset.smul_sum]

theorem act_zero (K : Ker o τ H) (p : Pl) : K.act p 0 = 0 := by
  funext a; simp [act]

theorem act_sub (K : Ker o τ H) (p : Pl) (x y : τ × Lam → H) :
    K.act p (x - y) = K.act p x - K.act p y := by
  funext a; simp [act, Finset.sum_sub_distrib]

theorem act_single [DecidableEq τ] (K : Ker o τ H) (p : Pl) (a b : τ × Lam) (v : H) :
    K.act p (Pi.single b v) a = K.k p a b v := by
  rw [K.act_eq_sum p _ a (insert b (K.nb a)) fun c hc =>
    Finset.mem_insert_of_mem (K.mem_nb hc),
    Finset.sum_eq_single_of_mem b (Finset.mem_insert_self _ _) fun c _ hc => by
      rw [Pi.single_eq_of_ne hc, map_zero], Pi.single_eq_same]

theorem ext_act {K L : Ker o τ H} (h : ∀ p x, K.act p x = L.act p x) : K = L := by
  classical
  ext1 p a b
  ext1 v
  rw [← act_single, ← act_single, h]

/-! #### Constructors -/

/-- The kernel with relative entries `β t t' h q`, the block from `(t', l + h)` to `(t, l)`
in the fibre over `q + proj l`. -/
def ofRel (β : τ → τ → Lam → Pl → H →L[ℂ] H) (S : Finset Lam)
    (hS : ∀ t t' h q, β t t' h q ≠ 0 → h ∈ S) (hl : ∀ t t' h, Lcl o (β t t' h))
    (hb : ∀ t, Bnd fun q => ∃ t' h, β t t' h q ≠ 0) : Ker o τ H where
  k p a b := β a.1 b.1 (b.2 - a.2) (p - proj a.2)
  equi p a b h := by simp [sh]
  prop := ⟨S, fun p a b => hS _ _ _ _⟩
  lcl a b := (hl _ _ _).shift a.2
  bnd t := (hb t).mono fun p ⟨b, hb⟩ => ⟨b.1, b.2, by simpa using hb⟩

theorem ofRel_k (β : τ → τ → Lam → Pl → H →L[ℂ] H) S hS hl hb (p : Pl) (a b : τ × Lam) :
    (ofRel (o := o) β S hS hl hb).k p a b = β a.1 b.1 (b.2 - a.2) (p - proj a.2) := rfl

open Classical in
/-- A diagonal kernel. -/
def diag (D : Pl → τ × Lam → H →L[ℂ] H) (equi : ∀ p a h, D (p + proj h) (sh h a) = D p a)
    (lcl : ∀ a, Lcl o fun p => D p a) (bnd : ∀ t, Bnd fun p => D p (t, 0) ≠ 0) :
    Ker o τ H where
  k p a b := if a = b then D p a else 0
  equi p a b h := by
    have : sh h a = sh h b ↔ a = b := by simp [sh, Prod.ext_iff]
    simp only [this, equi]
  prop := ⟨{0}, fun p a b h => by
    by_cases e : a = b
    · simp [e]
    · exact absurd (ite_eq_right e) h⟩
  lcl a b := if e : a = b then ((lcl a).congr fun p => (ite_eq_left e).symm)
    else (Lcl.const 0).congr fun p => (ite_eq_right e).symm
  bnd t := (bnd t).mono fun p ⟨b, hb⟩ => by
    by_cases e : (t, (0 : Lam)) = b
    · rwa [ite_eq_left e] at hb
    · exact absurd (ite_eq_right e) hb

theorem diag_k [DecidableEq τ] (D : Pl → τ × Lam → H →L[ℂ] H) equi lcl bnd (p : Pl)
    (a b : τ × Lam) : (diag (o := o) D equi lcl bnd).k p a b = if a = b then D p a else 0 := by
  simp only [diag]; congr

@[simp] theorem act_diag (D : Pl → τ × Lam → H →L[ℂ] H) equi lcl bnd (p : Pl)
    (x : τ × Lam → H) (a : τ × Lam) : (diag (o := o) D equi lcl bnd).act p x a = D p a (x a) := by
  classical
  rw [act_eq_sum _ p x a {a} fun b hb => by
    rw [diag_k] at hb
    by_contra h
    exact hb (ite_eq_right fun e => h (by simp [e])), Finset.sum_singleton, diag_k,
    ite_eq_left rfl]

open Classical in
/-- The sum of the entries of a list at the site `b`. -/
def lent (L : List ((τ × Lam) × (H →L[ℂ] H))) (b : τ × Lam) : H →L[ℂ] H :=
  (L.map fun e => if e.1 = b then e.2 else 0).sum

theorem exists_of_lent {L : List ((τ × Lam) × (H →L[ℂ] H))} {b : τ × Lam}
    (h : lent L b ≠ 0) : ∃ e ∈ L, e.1 = b := by
  classical
  by_contra hn
  refine h (List.sum_eq_zero fun z hz => ?_)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  exact ite_eq_right fun e' => hn ⟨e, he, e'⟩

theorem sum_lent (L : List ((τ × Lam) × (H →L[ℂ] H))) (s : Finset (τ × Lam))
    (hs : ∀ e ∈ L, e.1 ∈ s) (x : τ × Lam → H) :
    ∑ b ∈ s, lent L b (x b) = (L.map fun e => e.2 (x e.1)).sum := by
  classical
  induction L with
  | nil => simp [lent]
  | cons e L ih =>
    have : ∀ b, lent (e :: L) b = (if e.1 = b then e.2 else 0) + lent L b := fun b => rfl
    simp only [this, List.map_cons, List.sum_cons, add_apply, Finset.sum_add_distrib]
    rw [ih fun e' he' => hs e' (List.mem_cons_of_mem _ he'),
      Finset.sum_eq_single_of_mem e.1 (hs e List.mem_cons_self)
        fun b _ hb => by rw [ite_eq_right (Ne.symm hb)]; rfl, ite_eq_left rfl]

theorem lent_sh (L : List ((τ × Lam) × (H →L[ℂ] H))) (h : Lam) (b : τ × Lam) :
    lent (L.map fun e => (sh h e.1, e.2)) (sh h b) = lent L b := by
  have : ∀ c, sh h c = sh h b ↔ c = b := fun c => by simp [sh, Prod.ext_iff]
  unfold lent
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply]
  by_cases hc : e.1 = b
  · rw [ite_eq_left hc, ite_eq_left ((this _).2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt (this _).1 hc)]

/-- The kernel whose row `a` has the entries `E p a`. -/
def ofList (E : Pl → τ × Lam → List ((τ × Lam) × (H →L[ℂ] H)))
    (equi : ∀ p a h, E (p + proj h) (sh h a) = (E p a).map fun e => (sh h e.1, e.2))
    (S : Finset Lam) (hS : ∀ p a e, e ∈ E p a → e.1.2 - a.2 ∈ S)
    (lcl : ∀ a, Lcl o fun p => E p a) (bnd : ∀ t, Bnd fun p => E p (t, 0) ≠ []) :
    Ker o τ H where
  k p a b := lent (E p a) b
  equi p a b h := by rw [equi, lent_sh]
  prop := ⟨S, fun p a b h => by
    obtain ⟨e, he, rfl⟩ := exists_of_lent h
    exact hS p a e he⟩
  lcl a b := (lcl a).map fun L => lent L b
  bnd t := (bnd t).mono fun p ⟨b, hb⟩ e => hb (by simp [e, lent])

theorem act_ofList (E : Pl → τ × Lam → List ((τ × Lam) × (H →L[ℂ] H))) equi S hS lcl bnd
    (p : Pl) (x : τ × Lam → H) (a : τ × Lam) :
    (ofList (o := o) E equi S hS lcl bnd).act p x a = ((E p a).map fun e => e.2 (x e.1)).sum := by
  rw [act_eq_sum _ p x a (nbr τ S a) fun b hb => mem_nbr.2 (by
    obtain ⟨e, he, rfl⟩ := exists_of_lent hb
    exact hS p a e he)]
  exact sum_lent _ _ (fun e he => mem_nbr.2 (hS p a e he)) x

/-! #### Algebra -/

instance : Zero (Ker o τ H) := ⟨⟨fun _ _ _ => 0, fun _ _ _ _ => rfl,
  ⟨∅, fun _ _ _ h => absurd rfl h⟩, fun _ _ => Lcl.const _,
  fun _ => Bnd.false.mono fun _ ⟨_, h⟩ => h rfl⟩⟩

@[simp] theorem zero_k (p : Pl) (a b : τ × Lam) : (0 : Ker o τ H).k p a b = 0 := rfl

@[simp] theorem act_zero' (p : Pl) (x : τ × Lam → H) : (0 : Ker o τ H).act p x = 0 := by
  funext a; simp [act]

instance : Add (Ker o τ H) := ⟨fun K L => ⟨fun p a b => K.k p a b + L.k p a b,
  fun p a b h => by simp only [K.equi, L.equi],
  ⟨K.offs ∪ L.offs, fun p a b h => by
    rw [Finset.mem_union]
    by_contra hn
    rw [not_or] at hn
    exact h (by rw [not_not.1 (mt K.mem_offs hn.1), not_not.1 (mt L.mem_offs hn.2),
      add_zero])⟩,
  fun a b => (K.lcl a b).map₂ (L.lcl a b) (· + ·),
  fun t => ((K.bnd t).or (L.bnd t)).mono fun p ⟨b, hb⟩ => by
    by_contra hn
    rw [not_or, not_exists, not_exists] at hn
    exact hb (by rw [not_not.1 (hn.1 b), not_not.1 (hn.2 b), add_zero])⟩⟩

@[simp] theorem add_k (K L : Ker o τ H) (p : Pl) (a b : τ × Lam) :
    (K + L).k p a b = K.k p a b + L.k p a b := rfl

@[simp] theorem act_add' (K L : Ker o τ H) (p : Pl) (x : τ × Lam → H) :
    (K + L).act p x = K.act p x + L.act p x := by
  classical
  funext a
  let s := K.nb a ∪ L.nb a
  have h1 : ∀ b, K.k p a b ≠ 0 → b ∈ s := fun b h => Finset.mem_union_left _ (K.mem_nb h)
  have h2 : ∀ b, L.k p a b ≠ 0 → b ∈ s := fun b h => Finset.mem_union_right _ (L.mem_nb h)
  rw [Pi.add_apply, K.act_eq_sum p x a s h1, L.act_eq_sum p x a s h2,
    act_eq_sum _ p x a s fun b h => by
      by_contra hn
      exact h (by rw [add_k, not_not.1 (mt (h1 b) hn), not_not.1 (mt (h2 b) hn), add_zero])]
  simp [Finset.sum_add_distrib]

/-- Apply a map preserving `0` to every entry. -/
def mapE (F : (H →L[ℂ] H) → H →L[ℂ] H) (hF : F 0 = 0) (K : Ker o τ H) : Ker o τ H where
  k p a b := F (K.k p a b)
  equi p a b h := by rw [K.equi]
  prop := ⟨K.offs, fun p a b h => K.mem_offs (p := p) fun e => h (by rw [e, hF])⟩
  lcl a b := (K.lcl a b).map F
  bnd t := (K.bnd t).mono fun p ⟨b, hb⟩ => ⟨b, fun e => hb (by rw [e, hF])⟩

theorem act_mapE (F : (H →L[ℂ] H) → H →L[ℂ] H) (hF : F 0 = 0) (K : Ker o τ H) (p : Pl)
    (x : τ × Lam → H) (a : τ × Lam) :
    (K.mapE F hF).act p x a = ∑ b ∈ K.nb a, F (K.k p a b) (x b) :=
  act_eq_sum _ p x a _ fun b h => K.mem_nb (p := p) fun e => h (by
    change F _ = 0; rw [e, hF])

instance : Neg (Ker o τ H) := ⟨mapE (- ·) neg_zero⟩

@[simp] theorem neg_k (K : Ker o τ H) (p : Pl) (a b : τ × Lam) : (-K).k p a b = -K.k p a b :=
  rfl

@[simp] theorem act_neg (K : Ker o τ H) (p : Pl) (x : τ × Lam → H) :
    (-K).act p x = -K.act p x := by
  funext a
  change (K.mapE _ _).act p x a = _
  rw [act_mapE]; simp [act]

instance : Sub (Ker o τ H) := ⟨fun K L => K + -L⟩

@[simp] theorem sub_k (K L : Ker o τ H) (p : Pl) (a b : τ × Lam) :
    (K - L).k p a b = K.k p a b - L.k p a b := (sub_eq_add_neg _ _).symm

@[simp] theorem act_sub' (K L : Ker o τ H) (p : Pl) (x : τ × Lam → H) :
    (K - L).act p x = K.act p x - L.act p x := by
  change (K + -L).act p x = _
  rw [act_add', act_neg, sub_eq_add_neg]

instance : SMul ℂ (Ker o τ H) := ⟨fun c => mapE (c • ·) (smul_zero c)⟩

@[simp] theorem smul_k (c : ℂ) (K : Ker o τ H) (p : Pl) (a b : τ × Lam) :
    (c • K).k p a b = c • K.k p a b := rfl

@[simp] theorem act_smul' (c : ℂ) (K : Ker o τ H) (p : Pl) (x : τ × Lam → H) :
    (c • K).act p x = c • K.act p x := by
  funext a
  change (K.mapE _ _).act p x a = _
  rw [act_mapE]; simp [act, Finset.smul_sum]

/-- Translation of sites as an equivalence. -/
def shE (h : Lam) : τ × Lam ≃ τ × Lam where
  toFun := sh h
  invFun := sh (-h)
  left_inv a := by simp [sh]
  right_inv a := by simp [sh]

theorem nb_sh (K : Ker o τ H) (h : Lam) (a : τ × Lam) :
    K.nb (sh h a) = (K.nb a).map (shE h).toEmbedding := by
  ext b
  rw [Finset.mem_map_equiv, nb, nb, mem_nbr, mem_nbr]
  change _ ↔ b.2 + -h - a.2 ∈ _
  rw [sh_snd]; congr! 1; abel

instance : Mul (Ker o τ H) := ⟨fun K L => ⟨fun p a c => ∑ b ∈ K.nb a, K.k p a b * L.k p b c,
  fun p a c h => by
    rw [nb_sh, Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => by
      change K.k _ _ (sh h b) * L.k _ (sh h b) _ = _
      rw [K.equi, L.equi],
  ⟨(K.offs ×ˢ L.offs).image fun z => z.1 + z.2, fun p a c h => by
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Finset.mem_image.2 ⟨(b.2 - a.2, c.2 - b.2), Finset.mem_product.2
      ⟨K.mem_offs (left_ne_zero_of_mul hb), L.mem_offs (right_ne_zero_of_mul hb)⟩,
      by simp only; abel⟩⟩,
  fun a c => Lcl.sum _ fun b _ => (K.lcl a b).map₂ (L.lcl b c) (· * ·),
  fun t => (K.bnd t).mono fun p ⟨c, hc⟩ => by
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact ⟨b, left_ne_zero_of_mul hb⟩⟩⟩

theorem mul_k (K L : Ker o τ H) (p : Pl) (a c : τ × Lam) :
    (K * L).k p a c = ∑ b ∈ K.nb a, K.k p a b * L.k p b c := rfl

@[simp] theorem act_mul (K L : Ker o τ H) (p : Pl) (x : τ × Lam → H) :
    (K * L).act p x = K.act p (L.act p x) := by
  classical
  funext a
  let s := (K.nb a).biUnion L.nb
  have hs : ∀ b ∈ K.nb a, ∀ c, L.k p b c ≠ 0 → c ∈ s := fun b hb c hc =>
    Finset.mem_biUnion.2 ⟨b, hb, L.mem_nb hc⟩
  rw [act_eq_sum _ p x a s fun c hc => by
    obtain ⟨b, hb, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact hs b hb c (right_ne_zero_of_mul h)]
  simp only [mul_k, sum_apply, mul_ap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [L.act_eq_sum p x b s (hs b hb), map_sum]

instance : Star (Ker o τ H) := ⟨fun K => ⟨fun p a b => star (K.k p b a),
  fun p a b h => by simp only [K.equi],
  ⟨K.offs.image (- ·), fun p a b h => Finset.mem_image.2
    ⟨_, K.mem_offs (p := p) (a := b) (b := a) fun e => h (by rw [e, star_zero]),
      neg_sub _ _⟩⟩,
  fun a b => (K.lcl b a).map star,
  fun t => (Bnd.exists_mem (K.nb' (t, 0)) (F := fun b p => ∃ c, K.k (p - proj b.2) (b.1, 0) c ≠ 0)
    fun b _ => (K.bnd b.1).shift _).mono fun p ⟨b, hb⟩ => by
      have hb' : K.k p b (t, 0) ≠ 0 := fun e => hb (by rw [e, star_zero])
      exact ⟨b, K.mem_nb' hb', _, by rwa [K.k_rel] at hb'⟩⟩⟩

@[simp] theorem star_k (K : Ker o τ H) (p : Pl) (a b : τ × Lam) :
    (star K).k p a b = star (K.k p b a) := rfl

@[simp] theorem star_star' (K : Ker o τ H) : star (star K) = K := ext fun _ _ _ => star_star _

theorem star_mul' (K L : Ker o τ H) : star (K * L) = star L * star K := by
  classical
  ext1 p a c
  rw [star_k, mul_k, mul_k, star_sum]
  simp only [star_mul, star_k]
  let s := K.nb c ∪ (star L).nb a
  have h1 : ∑ b ∈ K.nb c, star (L.k p b a) * star (K.k p c b) =
      ∑ b ∈ s, star (L.k p b a) * star (K.k p c b) :=
    Finset.sum_subset Finset.subset_union_left fun b _ hb => by
      rw [K.eq_zero_of_notMem hb, star_zero, mul_zero]
  rw [h1]
  refine (Finset.sum_subset Finset.subset_union_right fun b _ hb => ?_).symm
  have : star (L.k p b a) = 0 := (star L).eq_zero_of_notMem hb
  rw [this, zero_mul]

theorem star_add' (K L : Ker o τ H) : star (K + L) = star K + star L :=
  ext fun _ _ _ => star_add _ _

theorem act_star (K : Ker o τ H) (p : Pl) (x : τ × Lam → H) (a : τ × Lam) :
    (star K).act p x a = ∑ b ∈ K.nb' a, star (K.k p b a) (x b) :=
  act_eq_sum _ p x a _ fun b h => K.mem_nb' (p := p) fun e => h (by rw [star_k, e, star_zero])

/-- Finite sums of kernels. -/
def sum {ι : Type*} (s : Finset ι) (K : ι → Ker o τ H) : Ker o τ H where
  k p a b := ∑ i ∈ s, (K i).k p a b
  equi p a b h := Finset.sum_congr rfl fun i _ => (K i).equi p a b h
  prop := ⟨s.biUnion fun i => (K i).offs, fun p a b h => by
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Finset.mem_biUnion.2 ⟨i, hi, (K i).mem_offs h⟩⟩
  lcl a b := Lcl.sum s fun i _ => (K i).lcl a b
  bnd t := (Bnd.exists_mem s fun i _ => (K i).bnd t).mono fun p ⟨b, hb⟩ => by
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact ⟨i, hi, b, h⟩

theorem sum_k {ι : Type*} (s : Finset ι) (K : ι → Ker o τ H) (p : Pl) (a b : τ × Lam) :
    (sum s K).k p a b = ∑ i ∈ s, (K i).k p a b := rfl

@[simp] theorem act_sum {ι : Type*} (s : Finset ι) (K : ι → Ker o τ H) (p : Pl)
    (x : τ × Lam → H) : (sum s K).act p x = ∑ i ∈ s, (K i).act p x := by
  classical
  funext a
  let u := s.biUnion fun i => (K i).nb a
  have hu : ∀ i ∈ s, ∀ b, (K i).k p a b ≠ 0 → b ∈ u := fun i hi b h =>
    Finset.mem_biUnion.2 ⟨i, hi, (K i).mem_nb h⟩
  rw [act_eq_sum _ p x a u fun b hb => by
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact hu i hi b h, Finset.sum_apply,
    Finset.sum_congr rfl fun i hi => (K i).act_eq_sum p x a u (hu i hi), Finset.sum_comm]
  simp [sum_k]

end Ker

end

end GapLabelling.Oper
end
