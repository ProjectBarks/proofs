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
public import Fried.Surface.Comb

/-! The topological space glued from the cells of a `Fried.Gluing`. -/

@[expose] public section


namespace Fried.Surface

open Set Filter Topology Equiv

noncomputable section

variable {A B Q : Type}

lemma mem_unitSq {p : Plane} : p ∈ unitSq ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := Iff.rfl
lemma mem_openSq {p : Plane} : p ∈ openSq ↔ (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1) := Iff.rfl

lemma zero_mem01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma one_mem01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
lemma half_mem01 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- Clamp into `[0, 1]`. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)
lemma clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clamp_eq {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : clamp x = x := by
  rw [clamp, min_eq_right h.2, max_eq_right h.1]
@[fun_prop] lemma continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- The combinatorial gluing underlying `G`. -/
def comb (G : Fried.Gluing A B Q) : Gluing Q := ⟨G.right, G.up⟩

@[simp] lemma comb_right (G : Fried.Gluing A B Q) : (comb G).right = G.right := rfl
@[simp] lemma comb_up (G : Fried.Gluing A B Q) : (comb G).up = G.up := rfl

section comb
variable (G : Fried.Gluing A B Q)

lemma row_right (q : Q) : G.row (G.right q) = G.row q := ((G.sameCycle_right q _).1 ⟨1, by simp⟩).symm
lemma col_up (q : Q) : G.col (G.up q) = G.col q := ((G.sameCycle_up q _).1 ⟨1, by simp⟩).symm
lemma row_left (q : Q) : G.row (G.right.symm q) = G.row q := by rw [← row_right G, apply_symm_apply]
lemma col_down (q : Q) : G.col (G.up.symm q) = G.col q := by rw [← col_up G, apply_symm_apply]


/-! ### Normal forms -/

/-- Move to the right neighbor when `x = 1`. -/
def nfX (q : Q) (x : ℝ) : Q × ℝ := if x = 1 then (G.right q, 0) else (q, x)
def nfY (q : Q) (y : ℝ) : Q × ℝ := if y = 1 then (G.up q, 0) else (q, y)

/-- Normal form of a point. -/
def nf (q : Q) (p : Plane) : Q × Plane :=
  let a := nfX G q p.1
  let b := nfY G a.1 p.2
  (if a.2 = 0 ∧ b.2 = 0 then (comb G).rep ((comb G).vert b.1) else b.1, (a.2, b.2))

lemma nfX_one (q : Q) : nfX G q 1 = (G.right q, 0) := ite_eq_left rfl
lemma nfY_one (q : Q) : nfY G q 1 = (G.up q, 0) := ite_eq_left rfl
lemma nfX_of_ne (q : Q) {x : ℝ} (h : x ≠ 1) : nfX G q x = (q, x) := ite_eq_right h
lemma nfY_of_ne (q : Q) {y : ℝ} (h : y ≠ 1) : nfY G q y = (q, y) := ite_eq_right h

lemma nf_right (q : Q) (y : ℝ) : nf G q (1, y) = nf G (G.right q) (0, y) := by
  simp [nf, nfX]

lemma nf_up (q : Q) (x : ℝ) : nf G q (x, 1) = nf G (G.up q) (x, 0) := by
  by_cases hx : x = 1
  · subst hx
    have := (comb G).vert_up_right q
    simp only [comb_up, comb_right] at this
    simp [nf, nfX, nfY, this]
  · simp [nf, nfX, nfY, hx]

lemma nf_of_glue {a b : Q × Plane} (h : G.Glue a b) : nf G a.1 a.2 = nf G b.1 b.2 := by
  cases h
  · exact nf_right G _ _
  · exact nf_up G _ _

lemma glue_rot (q : Q) : Relation.EqvGen G.Glue (q, (0, 0)) ((comb G).rot q, (0, 0)) := by
  have h1 := Fried.Gluing.Glue.up (G := G) (G.up.symm q) 0 zero_mem01
  rw [apply_symm_apply] at h1
  have h2 := Fried.Gluing.Glue.right (G := G) (G.right.symm (G.up.symm q)) 1 one_mem01
  rw [apply_symm_apply] at h2
  exact .trans _ _ _ (.symm _ _ (.rel _ _ h1)) (.trans _ _ _ (.symm _ _ (.rel _ _ h2))
    (.trans _ _ _ (.rel _ _ (.up _ 1 one_mem01)) (.rel _ _ (.right _ 0 zero_mem01))))

lemma glue_vert {q r : Q} (h : (comb G).vert q = (comb G).vert r) :
    Relation.EqvGen G.Glue (q, (0, 0)) (r, (0, 0)) := by
  have := G.finite
  obtain ⟨n, rfl⟩ := ((comb G).vert_eq.1 h).exists_nat_pow_eq
  rw [Perm.coe_pow]
  clear h
  induction n with
  | zero => exact .refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact .trans _ _ _ ih (glue_rot G _)

lemma glue_nf (q : Q) {p : Plane} (hp : p ∈ unitSq) : Relation.EqvGen G.Glue (q, p) (nf G q p) := by
  obtain ⟨x, y⟩ := p
  have h1 : Relation.EqvGen G.Glue (q, (x, y)) ((nfX G q x).1, ((nfX G q x).2, y)) ∧
      (nfX G q x).2 ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x = 1
    · subst hx; rw [nfX_one]; exact ⟨.rel _ _ (.right _ _ hp.2), zero_mem01⟩
    · rw [nfX_of_ne G q hx]; exact ⟨.refl _, hp.1⟩
  unfold nf
  dsimp only
  generalize nfX G q x = a at h1
  obtain ⟨q1, x1⟩ := a
  obtain ⟨h1, hx1⟩ := h1
  dsimp only at h1 hx1 ⊢
  have h2 : Relation.EqvGen G.Glue (q1, (x1, y)) ((nfY G q1 y).1, (x1, (nfY G q1 y).2)) := by
    by_cases hy : y = 1
    · subst hy; rw [nfY_one]; exact .rel _ _ (.up _ _ hx1)
    · rw [nfY_of_ne G q1 hy]; exact .refl _
  refine .trans _ _ _ h1 (.trans _ _ _ h2 ?_)
  split_ifs with h
  · obtain ⟨rfl, h⟩ := h
    rw [h]; exact glue_vert G (by simp)
  · exact .refl _

lemma nfX_snd (q : Q) (x : ℝ) : (nfX G q x).2 = if x = 1 then 0 else x := by unfold nfX; split_ifs <;> rfl
lemma nfY_snd (q : Q) (y : ℝ) : (nfY G q y).2 = if y = 1 then 0 else y := by unfold nfY; split_ifs <;> rfl

/-- The coordinate in normal form. -/
def wrap (x : ℝ) : ℝ := if x = 1 then 0 else x

lemma nf_snd (q : Q) (p : Plane) : (nf G q p).2 = (wrap p.1, wrap p.2) := by
  simp [nf, nfX_snd, nfY_snd, wrap]

lemma wrap_of_ne {x : ℝ} (h : x ≠ 1) : wrap x = x := ite_eq_right h
@[simp] lemma wrap_one : wrap 1 = 0 := ite_eq_left rfl
@[simp] lemma wrap_zero : wrap 0 = 0 := ite_eq_right zero_ne_one

lemma wrap_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : wrap x ∈ Ico (0 : ℝ) 1 := by
  unfold wrap; split_ifs with e
  · exact ⟨le_rfl, zero_lt_one⟩
  · exact ⟨h.1, lt_of_le_of_ne h.2 e⟩

lemma nf_of_lt (q : Q) {p : Plane} (hx : p.1 ≠ 1) (hy : p.2 ≠ 1) (h : ¬ (p.1 = 0 ∧ p.2 = 0)) :
    nf G q p = (q, p) := by
  simp [nf, nfX, nfY, hx, hy, h]

lemma nf_open (q : Q) {p : Plane} (hp : p ∈ openSq) : nf G q p = (q, p) :=
  nf_of_lt G q hp.1.2.ne hp.2.2.ne fun h => hp.1.1.ne' h.1

lemma nf_zero (q : Q) : nf G q (0, 0) = ((comb G).rep ((comb G).vert q), (0, 0)) := by
  simp [nf, nfX, nfY]

end comb

/-! ### The space -/

/-- Disjoint union of the closed cells. -/
abbrev Raw (Q : Type) := Σ _ : Q, unitSq

/-- The glued space. -/
def Space (G : Fried.Gluing A B Q) : Type :=
  Quot fun a b : Raw Q => G.Glue (a.1, a.2.1) (b.1, b.2.1)

namespace Space
variable {G : Fried.Gluing A B Q}

instance : TopologicalSpace (Space G) := inferInstanceAs (TopologicalSpace (Quot _))

def mk (a : Raw Q) : Space G := Quot.mk _ a

/-- The point of cell `q` with (clamped) coordinates `p`. -/
def pt (G : Fried.Gluing A B Q) (q : Q) (p : Plane) : Space G :=
  mk ⟨q, ⟨(clamp p.1, clamp p.2), clamp_mem _, clamp_mem _⟩⟩

lemma mk_eq_pt (a : Raw Q) : (mk a : Space G) = pt G a.1 a.2 := by
  unfold pt; congr 2; ext <;> simp [clamp_eq a.2.2.1, clamp_eq a.2.2.2]

lemma isQuotientMap_mk : IsQuotientMap (mk (G := G)) := ⟨⟨rfl⟩, Quot.exists_rep⟩

@[fun_prop] lemma continuous_pt (q : Q) : Continuous (pt G q) :=
  continuous_quot_mk.comp (continuous_sigmaMk.comp (Continuous.subtype_mk (by fun_prop) _))

lemma continuous_iff {Y : Type} [TopologicalSpace Y] {f : Space G → Y} :
    Continuous f ↔ ∀ q, ContinuousOn (fun p => f (pt G q p)) unitSq := by
  refine ⟨fun h q => (h.comp (continuous_pt q)).continuousOn, fun h => ?_⟩
  refine isQuotientMap_mk.continuous_iff.2 (continuous_sigma_iff.2 ?_)
  intro q
  exact (continuousOn_iff_continuous_domRestrict.1 (h q)).congr fun p => congrArg f (mk_eq_pt ⟨q, p⟩).symm

lemma isOpen_iff {U : Set (Space G)} :
    IsOpen U ↔ ∀ q, ∃ V : Set Plane, IsOpen V ∧ ∀ p ∈ unitSq, (pt G q p ∈ U ↔ p ∈ V) := by
  change IsOpen (mk ⁻¹' U) ↔ _
  rw [isOpen_sigma_iff]
  refine forall_congr' fun q => ?_
  rw [isOpen_induced_iff]
  refine exists_congr fun V => and_congr_right fun _ => ⟨fun h p hp => ?_, fun h => ?_⟩
  · have := Set.ext_iff.1 h ⟨p, hp⟩
    rw [← mk_eq_pt ⟨q, ⟨p, hp⟩⟩]; exact this.symm
  · ext p
    have := h p p.2
    rw [← mk_eq_pt ⟨q, p⟩] at this; exact this.symm

lemma ind {P : Space G → Prop} (h : ∀ q, ∀ p ∈ unitSq, P (pt G q p)) (x : Space G) : P x := by
  induction x using Quot.ind with | mk a => rw [show Quot.mk _ a = mk a from rfl, mk_eq_pt]; exact h _ _ a.2.2

lemma pt_right (q : Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : pt G q (1, y) = pt G (G.right q) (0, y) := by
  apply Quot.sound
  simp only [clamp_eq hy, clamp_eq one_mem01, clamp_eq zero_mem01]
  exact .right _ _ hy

lemma pt_up (q : Q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : pt G q (x, 1) = pt G (G.up q) (x, 0) := by
  apply Quot.sound
  simp only [clamp_eq hx, clamp_eq one_mem01, clamp_eq zero_mem01]
  exact .up _ _ hx

/-- Compatibility of a family of maps on cells with the gluings. -/
structure Compat (G : Fried.Gluing A B Q) {Y : Type} (f : Q → Plane → Y) : Prop where
  right : ∀ q, ∀ y ∈ Icc (0 : ℝ) 1, f q (1, y) = f (G.right q) (0, y)
  up : ∀ q, ∀ x ∈ Icc (0 : ℝ) 1, f q (x, 1) = f (G.up q) (x, 0)

lemma Compat.glue {Y : Type} {f : Q → Plane → Y} (hf : Compat G f) {a b : Q × Plane}
    (h : G.Glue a b) : f a.1 a.2 = f b.1 b.2 := by
  cases h with
  | right q y hy => exact hf.right q y hy
  | up q x hx => exact hf.up q x hx

lemma Compat.eqvGen {Y : Type} {f : Q → Plane → Y} (hf : Compat G f) {a b : Q × Plane}
    (h : Relation.EqvGen G.Glue a b) : f a.1 a.2 = f b.1 b.2 := by
  induction h with
  | rel _ _ h => exact hf.glue h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

lemma compat_pt : Compat G (pt G) := ⟨fun q _ => pt_right q, fun q _ => pt_up q⟩

/-- Descend a compatible family. -/
def lift {Y : Type} (f : Q → Plane → Y) (hf : Compat G f) : Space G → Y :=
  Quot.lift (fun a : Raw Q => f a.1 a.2) fun _ _ h => hf.glue h

lemma lift_pt {Y : Type} {f : Q → Plane → Y} (hf : Compat G f) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    lift f hf (pt G q p) = f q p := by
  show f q (clamp p.1, clamp p.2) = _
  rw [clamp_eq hp.1, clamp_eq hp.2]

lemma continuous_lift {Y : Type} [TopologicalSpace Y] {f : Q → Plane → Y} (hf : Compat G f)
    (hc : ∀ q, ContinuousOn (f q) unitSq) : Continuous (lift f hf) :=
  continuous_iff.2 fun q => (hc q).congr fun _ hp => lift_pt hf q hp

/-- Normal form of a point of the space. -/
def norm : Space G → Q × Plane := lift (nf G) ⟨fun q y _ => nf_right G q y, fun q x _ => nf_up G q x⟩

lemma norm_pt (q : Q) {p : Plane} (hp : p ∈ unitSq) : norm (pt G q p) = nf G q p := lift_pt _ q hp

lemma pt_eq_iff {q q' : Q} {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq) :
    pt G q p = pt G q' p' ↔ nf G q p = nf G q' p' := by
  refine ⟨fun h => by rw [← norm_pt q hp, ← norm_pt q' hp', h], fun h => ?_⟩
  exact compat_pt.eqvGen (.trans _ _ _ (glue_nf G q hp) (h ▸ Relation.EqvGen.symm _ _ (glue_nf G q' hp')))

lemma pt_eq_iff_glue {q q' : Q} {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq) :
    pt G q p = pt G q' p' ↔ Relation.EqvGen G.Glue (q, p) (q', p') := by
  refine ⟨fun h => ?_, compat_pt.eqvGen⟩
  rw [pt_eq_iff hp hp'] at h
  exact .trans _ _ _ (glue_nf G q hp) (h ▸ Relation.EqvGen.symm _ _ (glue_nf G q' hp'))

lemma norm_mem (x : Space G) : (norm x).2 ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
  induction x using ind with | h q p hp => rw [norm_pt q hp, nf_snd]; exact ⟨wrap_mem hp.1, wrap_mem hp.2⟩

lemma norm_mem' (x : Space G) : (norm x).2 ∈ unitSq :=
  ⟨Ico_subset_Icc_self (norm_mem x).1, Ico_subset_Icc_self (norm_mem x).2⟩

@[simp] lemma pt_norm (x : Space G) : pt G (norm x).1 (norm x).2 = x := by
  induction x using ind with | h q p hp => rw [norm_pt q hp]; exact (compat_pt.eqvGen (glue_nf G q hp)).symm

lemma wrap_eq_of_pt_eq {q q' : Q} {p p' : Plane} (hp : p ∈ unitSq) (hp' : p' ∈ unitSq)
    (h : pt G q p = pt G q' p') : wrap p.1 = wrap p'.1 ∧ wrap p.2 = wrap p'.2 := by
  rw [pt_eq_iff hp hp'] at h
  simpa [nf_snd] using congrArg Prod.snd h

/-- Interior points have a unique representation. -/
lemma eq_of_pt_eq_open {q q' : Q} {p p' : Plane} (hp : p ∈ openSq) (hp' : p' ∈ unitSq)
    (h : pt G q p = pt G q' p') : q = q' ∧ p = p' := by
  obtain ⟨h1, h2⟩ := wrap_eq_of_pt_eq ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩ hp' h
  rw [wrap_of_ne hp.1.2.ne] at h1
  rw [wrap_of_ne hp.2.2.ne] at h2
  have e1 : p'.1 ≠ 1 := fun e => by rw [e, wrap_one] at h1; exact hp.1.1.ne' h1
  have e2 : p'.2 ≠ 1 := fun e => by rw [e, wrap_one] at h2; exact hp.2.1.ne' h2
  rw [wrap_of_ne e1] at h1; rw [wrap_of_ne e2] at h2
  obtain rfl : p = p' := Prod.ext h1 h2
  rw [pt_eq_iff hp' hp', nf_open G q hp, nf_open G q' hp] at h
  exact ⟨congrArg Prod.fst h, rfl⟩

instance : CompactSpace (Space G) := by
  have := G.finite
  have : CompactSpace unitSq := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  exact inferInstanceAs (CompactSpace (Quot _))

instance : Nonempty (Space G) := ⟨pt G G.nonempty.some 0⟩

instance : ConnectedSpace (Space G) := by
  have hc : ∀ q, IsPreconnected (pt G q '' unitSq) := fun q =>
    ((isPreconnected_Icc).prod isPreconnected_Icc).image _ (continuous_pt q).continuousOn
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSq := ⟨zero_mem01, zero_mem01⟩
  obtain ⟨q0⟩ := G.nonempty
  refine { toNonempty := inferInstance, isPreconnected_univ := ?_ }
  have : (univ : Set (Space G)) = ⋃ q, pt G q '' unitSq := by
    ext x; simp only [mem_univ, mem_iUnion, mem_image, true_iff]
    exact ⟨_, _, norm_mem' x, pt_norm x⟩
  rw [this]
  refine IsPreconnected.iUnion_of_reflTransGen hc fun q r => ?_
  refine Relation.ReflTransGen.mono ?_ _ _ (G.connected q r)
  rintro a b (rfl | rfl)
  · exact ⟨_, ⟨(1, 0), ⟨one_mem01, zero_mem01⟩, rfl⟩, ⟨(0, 0), h0, (pt_right a zero_mem01).symm⟩⟩
  · exact ⟨_, ⟨(0, 1), ⟨zero_mem01, one_mem01⟩, rfl⟩, ⟨(0, 0), h0, (pt_up a zero_mem01).symm⟩⟩

end Space
end
end Fried.Surface
