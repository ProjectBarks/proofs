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

public import GapLabelling.Shared.Cob

@[expose] public section

section
/-!
# Locally constant functions on the cut plane and slabs between parallel lines
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Locality -/

/-- `p` and `q` lie on the same side of every line in `L`. -/
def Agree (L : Finset Line) (p q : Pl) : Prop :=
  ∀ l ∈ L, (0 ≤ side off l p ↔ 0 ≤ side off l q)

lemma Agree.mono {L L' : Finset Line} {p q : Pl} (h : Agree L' p q) (hL : L ⊆ L') :
    Agree L p q := fun l hl => h l (hL hl)

/-- `f` is constant on the cells cut out by finitely many lines. -/
def Loc {α : Type*} (f : Pl → α) : Prop :=
  ∃ L : Finset Line, ∀ p q, Agree L p q → f p = f q

namespace Loc

variable {α β γ : Type*} {f : Pl → α} {g : Pl → β}

lemma const (a : α) : Loc fun _ => a := ⟨∅, fun _ _ _ => rfl⟩

lemma map (hf : Loc f) (F : α → β) : Loc fun p => F (f p) :=
  let ⟨L, hL⟩ := hf; ⟨L, fun p q h => congrArg F (hL p q h)⟩

lemma map₂ (hf : Loc f) (hg : Loc g) (F : α → β → γ) : Loc fun p => F (f p) (g p) := by
  classical
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨L ∪ M, fun p q h => by
    simp only [hL p q (h.mono Finset.subset_union_left), hM p q (h.mono Finset.subset_union_right)]⟩

lemma congr (hf : Loc f) {f' : Pl → α} (h : ∀ p, f p = f' p) : Loc f' :=
  (funext h) ▸ hf

lemma side_le (l : Line) : Loc fun p => 0 ≤ side off l p :=
  ⟨{l}, fun p q h => propext (h l (Finset.mem_singleton_self l))⟩

/-- Finitely many locally constant functions are jointly locally constant. -/
lemma pi {ι : Type*} [Finite ι] {δ : ι → Type*} {F : ∀ i, Pl → δ i} (h : ∀ i, Loc (F i)) :
    Loc fun p i => F i p := by
  classical
  have := Fintype.ofFinite ι
  choose L hL using h
  exact ⟨Finset.univ.biUnion L, fun p q hpq => funext fun i =>
    hL i p q (hpq.mono (Finset.subset_biUnion_of_mem L (Finset.mem_univ i)))⟩

lemma finset {ι : Type*} (s : Finset ι) {F : ι → Pl → α} (h : ∀ i ∈ s, Loc (F i)) :
    Loc fun p (i : s) => F i p :=
  pi fun i => h i i.2

lemma finite_range (hf : Loc f) : (range f).Finite := by
  classical
  obtain ⟨L, hL⟩ := hf
  let pat : Pl → (L → Bool) := fun p l => decide (0 ≤ side off l p)
  let G : (L → Bool) → α := fun b => f (Classical.epsilon fun p => pat p = b)
  refine (Set.finite_range G).subset ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨pat p, ?_⟩
  have hs : pat (Classical.epsilon fun q => pat q = pat p) = pat p :=
    Classical.epsilon_spec (p := fun q => pat q = pat p) ⟨p, rfl⟩
  refine hL _ _ fun l hl => ?_
  have := congrFun hs ⟨l, hl⟩
  simpa [pat] using this

/-- Dependent composition. -/
lemma bind (hf : Loc f) {F : α → Pl → β} (hF : ∀ a ∈ range f, Loc (F a)) :
    Loc fun p => F (f p) p := by
  have : Finite (range f) := hf.finite_range.to_subtype
  have h2 : Loc fun p (a : range f) => F a p := pi fun a => hF a a.2
  obtain ⟨L, hL⟩ := hf
  obtain ⟨M, hM⟩ := h2
  classical
  refine ⟨L ∪ M, fun p q h => ?_⟩
  have e1 := hL p q (h.mono Finset.subset_union_left)
  have e2 := congrFun (hM p q (h.mono Finset.subset_union_right)) ⟨f q, q, rfl⟩
  simp only [e1]
  exact e2

/-- A function that vanishes outside a region and is locally constant inside it. -/
lemma of_imp {P : Pl → Prop} (hP : Loc P)
    (h : ∃ L : Finset Line, ∀ p q, P p → P q → Agree L p q → f p = f q)
    (h0 : ∀ p q, ¬ P p → ¬ P q → f p = f q) : Loc f := by
  classical
  obtain ⟨L, hL⟩ := hP
  obtain ⟨M, hM⟩ := h
  refine ⟨L ∪ M, fun p q hpq => ?_⟩
  have e : P p = P q := hL p q (hpq.mono Finset.subset_union_left)
  by_cases hp : P p
  · exact hM p q hp (e ▸ hp) (hpq.mono Finset.subset_union_right)
  · exact h0 p q hp (e ▸ hp)

lemma translate (hf : Loc f) (h : Lam) : Loc fun p => f (p - proj h) := by
  classical
  obtain ⟨L, hL⟩ := hf
  refine ⟨L.image fun l => (l.1, l.2 + ell l.1 h), fun p q hpq => hL _ _ fun l hl => ?_⟩
  have := hpq _ (Finset.mem_image_of_mem _ hl)
  have e : ∀ r : Pl, side off (l.1, l.2 + ell l.1 h) r = side off l (r - proj h) := fun r => by
    rw [← side_add_proj off l h, sub_add_cancel]
  rwa [e, e] at this

lemma measurable (hf : Loc f) [MeasurableSpace α] : Measurable f := by
  classical
  obtain ⟨L, hL⟩ := hf
  let pat : Pl → (L → Bool) := fun p l => decide (0 ≤ side off l p)
  have hpat : Measurable pat := by
    refine measurable_pi_iff.2 fun l => ?_
    have hs : MeasurableSet {p : Pl | 0 ≤ side off l p} :=
      measurableSet_le measurable_const ((continuous_ellR _).sub continuous_const).measurable
    refine measurable_to_bool ?_
    convert hs using 1
    ext p; simp [pat]
  let G : (L → Bool) → α := fun b => f (Classical.epsilon fun p => pat p = b)
  have : f = G ∘ pat := by
    funext p
    have hs : pat (Classical.epsilon fun q => pat q = pat p) = pat p :=
      Classical.epsilon_spec (p := fun q => pat q = pat p) ⟨p, rfl⟩
    refine hL _ _ fun l hl => ?_
    have := congrFun hs ⟨l, hl⟩
    simpa [pat, eq_comm] using this
  rw [this]
  exact (measurable_of_finite G).comp hpat

lemma measurableSet {P : Pl → Prop} (hP : Loc P) : MeasurableSet {p | P p} := by
  classical
  have := (hP.map fun a => decide a).measurable (measurableSet_singleton true)
  convert this using 1
  ext p; simp

end Loc

/-! ### Boundedness -/

/-- `P` holds only in a bounded region. -/
def Bdd (P : Pl → Prop) : Prop := ∃ R : ℝ, ∀ p, P p → |p.1| ≤ R ∧ |p.2| ≤ R

lemma Bdd.mono {P Q : Pl → Prop} (h : Bdd Q) (hPQ : ∀ p, P p → Q p) : Bdd P :=
  let ⟨R, hR⟩ := h; ⟨R, fun p hp => hR p (hPQ p hp)⟩

lemma Bdd.or {P Q : Pl → Prop} (h : Bdd P) (h' : Bdd Q) : Bdd fun p => P p ∨ Q p := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  refine ⟨max R R', fun p hp => ?_⟩
  rcases hp with hp | hp
  · exact ⟨(hR p hp).1.trans (le_max_left _ _), (hR p hp).2.trans (le_max_left _ _)⟩
  · exact ⟨(hR' p hp).1.trans (le_max_right _ _), (hR' p hp).2.trans (le_max_right _ _)⟩

lemma Bdd.translate {P : Pl → Prop} (h : Bdd P) (v : Pl) : Bdd fun p => P (p - v) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R + |v.1| + |v.2|, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hR _ hp
  simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
  constructor
  · have := abs_add_le (p.1 - v.1) v.1
    rw [sub_add_cancel] at this
    linarith [abs_nonneg v.2]
  · have := abs_add_le (p.2 - v.2) v.2
    rw [sub_add_cancel] at this
    linarith [abs_nonneg v.1]

lemma integrable_of_loc {f : Pl → ℝ} (hf : Loc f) (hb : Bdd fun p => f p ≠ 0) :
    Integrable f := by
  obtain ⟨R, hR⟩ := hb
  obtain ⟨C, hC⟩ := (hf.finite_range.image fun z : ℝ => |z|).bddAbove
  have hon : IntegrableOn f (Icc (-R) R ×ˢ Icc (-R) R) := by
    refine Measure.integrableOn_of_bounded (M := C) ?_ hf.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp [ENNReal.mul_eq_top]
    · rw [Real.norm_eq_abs]; exact hC ⟨_, ⟨_, rfl⟩, rfl⟩
  refine hon.integrable_of_forall_notMem_eq_zero fun q hq => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := hR q h
  exact hq ⟨abs_le.1 h1, abs_le.1 h2⟩

/-! ### Heights in a family -/

/-- Height of `p` in family `i`. -/
def ht (i : Fin 9) (p : Pl) : ℝ := ellR i p - off i

/-- Height of `g` in family `i`. -/
def eta (i : Fin 9) (g : Lam) : ℝ := emb (ell i g)

@[simp] lemma ht_add (i : Fin 9) (p : Pl) (h : Lam) : ht i (p + proj h) = ht i p + eta i h := by
  simp [ht, eta, ellR_add]; ring

@[simp] lemma ht_sub (i : Fin 9) (p : Pl) (h : Lam) : ht i (p - proj h) = ht i p - eta i h := by
  simp [ht, eta, ellR_sub]; ring

@[simp] lemma eta_add (i : Fin 9) (g h : Lam) : eta i (g + h) = eta i g + eta i h := by
  simp [eta, ell_add]
@[simp] lemma eta_sub (i : Fin 9) (g h : Lam) : eta i (g - h) = eta i g - eta i h := by
  simp [eta, ell_sub]
@[simp] lemma eta_neg (i : Fin 9) (g : Lam) : eta i (-g) = -eta i g := by
  have := eta_sub i 0 g
  have h0 : eta i 0 = 0 := by simpa using eta_sub i 0 0
  rwa [zero_sub, h0, zero_sub] at this
@[simp] lemma eta_zero (i : Fin 9) : eta i 0 = 0 := by simpa using eta_sub i 0 0

/-- `η_i` as a homomorphism. -/
def etaHom (i : Fin 9) : Lam →+ ℝ where
  toFun := eta i
  map_zero' := eta_zero i
  map_add' := eta_add i

/-- Integer multiple of a lattice vector, kept opaque to `simp`. -/
def zs (n : ℤ) (g : Lam) : Lam := n • g

lemma zs_def (n : ℤ) (g : Lam) : zs n g = n • g := rfl
@[simp] lemma zs_zero (g : Lam) : zs 0 g = 0 := zero_smul _ _
@[simp] lemma zs_one (g : Lam) : zs 1 g = g := one_smul _ _
@[simp] lemma zs_zero_right (n : ℤ) : zs n 0 = 0 := smul_zero _
lemma zs_add (m n : ℤ) (g : Lam) : zs (m + n) g = zs m g + zs n g := add_smul _ _ _
lemma zs_sub (m n : ℤ) (g : Lam) : zs (m - n) g = zs m g - zs n g := sub_smul _ _ _
@[simp] lemma zs_neg (n : ℤ) (g : Lam) : zs (-n) g = -zs n g := neg_smul _ _
@[simp] lemma zs_neg_right (n : ℤ) (g : Lam) : zs n (-g) = -zs n g := smul_neg _ _
lemma zs_add_right (n : ℤ) (g h : Lam) : zs n (g + h) = zs n g + zs n h := smul_add _ _ _
lemma zs_sub_right (n : ℤ) (g h : Lam) : zs n (g - h) = zs n g - zs n h := smul_sub _ _ _
lemma zs_mul (m n : ℤ) (g : Lam) : zs (m * n) g = zs m (zs n g) := mul_smul _ _ _
lemma zs_two (g : Lam) : zs 2 g = g + g := two_smul _ _

@[simp] lemma eta_zs (i : Fin 9) (n : ℤ) (g : Lam) : eta i (zs n g) = n * eta i g := by
  simpa [etaHom, zs] using map_zsmul (etaHom i) n g

lemma eta_eq_zero {i : Fin 9} {g : Lam} : eta i g = 0 ↔ ell i g = 0 := emb_eq_zero_iff

lemma eta_of_eq_zero {i : Fin 9} {g : Lam} (h : ell i g = 0) : eta i g = 0 := eta_eq_zero.2 h

/-- The basic comparison. -/
lemma loc_le (i : Fin 9) (g : Lam) : Loc fun p => eta i g ≤ ht i p :=
  (Loc.side_le (i, ell i g)).congr fun p => by
    apply propext
    simp only [side, ht, eta]
    constructor <;> intro h <;> linarith

/-! ### Slabs -/

/-- `p` lies in the slab of width `|η_i w|` above `g`. -/
def InSlab (i : Fin 9) (w : Lam) (p : Pl) (g : Lam) : Prop :=
  0 ≤ ht i p - eta i g ∧ ht i p - eta i g < |eta i w|

lemma inSlab_add (i : Fin 9) (w h : Lam) (p : Pl) (g : Lam) :
    InSlab i w (p + proj h) (g + h) ↔ InSlab i w p g := by
  simp [InSlab]

@[simp] lemma inSlab_neg (i : Fin 9) (w : Lam) : InSlab i (-w) = InSlab i w := by
  funext p g; simp [InSlab]

lemma loc_inSlab (i : Fin 9) (w g : Lam) : Loc fun p => InSlab i w p g := by
  rcases le_total 0 (eta i w) with hw | hw
  · refine ((loc_le i g).map₂ (loc_le i (g + w)) fun a b => a ∧ ¬ b).congr fun p => ?_
    simp only [InSlab, abs_of_nonneg hw, eta_add, sub_nonneg, not_le]
    apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  · refine ((loc_le i g).map₂ (loc_le i (g - w)) fun a b => a ∧ ¬ b).congr fun p => ?_
    simp only [InSlab, abs_of_nonpos hw, eta_sub, sub_nonneg, not_le]
    apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The number of steps `w` from `g` to the point whose slab contains `p`. -/
def slabIdx (i : Fin 9) (w : Lam) (p : Pl) (g : Lam) : ℤ :=
  if 0 < eta i w then ⌊(ht i p - eta i g) / eta i w⌋
  else -⌊(ht i p - eta i g) / -eta i w⌋

variable {i : Fin 9} {w : Lam}

lemma inSlab_slabIdx (hw : eta i w ≠ 0) (p : Pl) (g : Lam) :
    InSlab i w p (g + zs (slabIdx i w p g) w) := by
  unfold InSlab slabIdx
  rw [eta_add, eta_zs]
  set t := ht i p - eta i g with ht'
  have e : ∀ a : ℝ, ht i p - (eta i g + a) = t - a := fun a => by rw [ht']; ring
  rw [e]
  rcases hw.lt_or_gt with hneg | hpos
  · rw [ite_eq_right (not_lt.2 hneg.le), abs_of_neg hneg]
    have hL : 0 < -eta i w := neg_pos.2 hneg
    have h1 := Int.floor_le (t / -eta i w)
    have h2 := Int.lt_floor_add_one (t / -eta i w)
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    push_cast
    constructor <;> linarith
  · rw [ite_eq_left hpos, abs_of_pos hpos]
    have h1 := Int.floor_le (t / eta i w)
    have h2 := Int.lt_floor_add_one (t / eta i w)
    rw [le_div_iff₀ hpos] at h1
    rw [div_lt_iff₀ hpos] at h2
    constructor <;> linarith

lemma slab_unique (hw : eta i w ≠ 0) {p : Pl} {g : Lam} {n : ℤ} (h0 : InSlab i w p g)
    (hn : InSlab i w p (g + zs n w)) : n = 0 := by
  unfold InSlab at h0 hn
  rw [eta_add, eta_zs] at hn
  have key : |(n : ℝ) * eta i w| < |eta i w| := by
    rw [abs_lt]; constructor <;> linarith [h0.1, h0.2, hn.1, hn.2]
  rw [abs_mul] at key
  have hpos : 0 < |eta i w| := abs_pos.2 hw
  have : |(n : ℝ)| < 1 := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have : |n| < 1 := by exact_mod_cast this
  exact Int.abs_lt_one_iff.1 this

lemma slabIdx_eq (hw : eta i w ≠ 0) {p : Pl} {g : Lam} {n : ℤ}
    (h : InSlab i w p (g + zs n w)) : slabIdx i w p g = n := by
  have h2 := inSlab_slabIdx hw p g
  have : g + zs (slabIdx i w p g) w = g + zs n w + (zs (slabIdx i w p g - n) w) := by
    rw [zs_sub]; abel
  rw [this] at h2
  exact sub_eq_zero.1 (slab_unique hw h h2)

lemma slabIdx_add (hw : eta i w ≠ 0) (h : Lam) (p : Pl) (g : Lam) :
    slabIdx i w (p + proj h) (g + h) = slabIdx i w p g :=
  slabIdx_eq hw (by rw [add_right_comm, inSlab_add]; exact inSlab_slabIdx hw p g)

/-- The representative of `g + ℤ w` in the slab. -/
def slabRep (i : Fin 9) (w : Lam) (p : Pl) (g : Lam) : Lam := g + zs (slabIdx i w p g) w

lemma inSlab_slabRep (hw : eta i w ≠ 0) (p : Pl) (g : Lam) : InSlab i w p (slabRep i w p g) :=
  inSlab_slabIdx hw p g

lemma slabRep_eq (hw : eta i w ≠ 0) {p : Pl} {g : Lam} {n : ℤ}
    (h : InSlab i w p (g + zs n w)) : slabRep i w p g = g + zs n w := by
  rw [slabRep, slabIdx_eq hw h]

lemma slabRep_self (hw : eta i w ≠ 0) {p : Pl} {g : Lam} (h : InSlab i w p g) :
    slabRep i w p g = g := by
  simpa using slabRep_eq hw (n := 0) (g := g) (by simpa using h)

lemma slabRep_shift (hw : eta i w ≠ 0) (p : Pl) (g : Lam) (n : ℤ) :
    slabRep i w p (g + zs n w) = slabRep i w p g := by
  have h := inSlab_slabIdx hw p g
  have e : g + zs n w + (zs (slabIdx i w p g - n) w) = slabRep i w p g := by
    rw [slabRep, zs_sub]; abel
  rw [slabRep_eq hw (n := slabIdx i w p g - n) (by rw [e]; exact h), e]

lemma slabRep_add (hw : eta i w ≠ 0) (h : Lam) (p : Pl) (g : Lam) :
    slabRep i w (p + proj h) (g + h) = slabRep i w p g + h := by
  rw [slabRep, slabRep, slabIdx_add hw, add_right_comm]

/-- A choice among finitely many candidates, each cut out locally, is locally constant. -/
lemma Loc.of_choice {α : Type*} {P : Pl → Prop} (hP : Loc P) {f : Pl → α} (s : Finset α)
    {Q : α → Pl → Prop} (hQ : ∀ a ∈ s, Loc (Q a))
    (hs : ∀ p, P p → f p ∈ s ∧ Q (f p) p) (hu : ∀ p, ∀ a ∈ s, P p → Q a p → f p = a)
    (h0 : ∀ p q, ¬ P p → ¬ P q → f p = f q) : Loc f := by
  obtain ⟨L, hL⟩ := Loc.finset s hQ
  refine Loc.of_imp hP ⟨L, fun p q hp hq hag => ?_⟩ h0
  obtain ⟨h1, h2⟩ := hs p hp
  have e : Q (f p) p = Q (f p) q := congrFun (hL p q hag) ⟨f p, h1⟩
  exact (hu q _ h1 hq (e ▸ h2)).symm

/-- Inside a bounded window of heights, the slab index is locally constant. -/
lemma loc_slabIdx (hw : eta i w ≠ 0) {P : Pl → Prop} (hP : Loc P) (g : Lam) (R : ℝ)
    (hR : ∀ p, P p → |ht i p - eta i g| ≤ R) :
    Loc fun p => open Classical in if P p then slabIdx i w p g else 0 := by
  classical
  have hpos : 0 < |eta i w| := abs_pos.2 hw
  obtain ⟨N, hN⟩ := exists_nat_gt (R / |eta i w| + 1)
  refine Loc.of_choice hP (Finset.Icc (-(N : ℤ)) N) (Q := fun n p => InSlab i w p (g + zs n w))
    (fun n _ => loc_inSlab i w _) (fun p hp => ?_) (fun p n _ hp h => ?_) (fun p q hp hq => ?_)
  · simp only [ite_eq_left hp]
    have hin := inSlab_slabIdx hw p g
    refine ⟨?_, hin⟩
    have hb := abs_le.1 (hR p hp)
    unfold InSlab at hin
    rw [eta_add, eta_zs] at hin
    have key : |(slabIdx i w p g : ℝ)| * |eta i w| ≤ R + |eta i w| := by
      rw [← abs_mul, abs_le]; constructor <;> linarith [hin.1, hin.2]
    have : |(slabIdx i w p g : ℝ)| ≤ N := by
      have : |(slabIdx i w p g : ℝ)| ≤ R / |eta i w| + 1 := by
        rw [div_add_one hpos.ne', le_div_iff₀ hpos]; exact key
      linarith
    have : |slabIdx i w p g| ≤ (N : ℤ) := by exact_mod_cast this
    exact Finset.mem_Icc.2 (abs_le.1 this)
  · simp only [ite_eq_left hp]; exact slabIdx_eq hw h
  · simp [hp, hq]

lemma loc_slabRep (hw : eta i w ≠ 0) {P : Pl → Prop} (hP : Loc P) (g : Lam) (R : ℝ)
    (hR : ∀ p, P p → |ht i p - eta i g| ≤ R) :
    Loc fun p => open Classical in if P p then slabRep i w p g else 0 := by
  classical
  refine ((loc_slabIdx hw hP g R hR).map₂ hP fun n a => if a then g + zs n w else 0).congr
    fun p => ?_
  by_cases hp : P p <;> simp [hp, slabRep]

end GapLabelling.Shared
end
end
