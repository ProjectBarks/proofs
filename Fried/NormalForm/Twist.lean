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

public import Fried.Growth.Chain
public import Fried.Final.Basic

/-! Dehn twists inside one annulus: independence of the profile up to homotopy, and
concentration of a twist in a thin band. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology Fried.Growth

noncomputable section

variable {S : Surface}

/-- The total turn of a twist of the given sign. -/
def sgn (pos : Bool) : ℝ := if pos then 1 else -1

lemma sgn_eq (pos : Bool) : (if pos then (1 : ℝ) else -1) = sgn pos := rfl

lemma coe_sgn (pos : Bool) : (sgn pos : UnitAddCircle) = 0 := by
  cases pos
  · simp [sgn]
  · simp [sgn]

/-- A twist profile of total turn `k`. -/
structure Profile (k : ℝ) (τ : ℝ → ℝ) : Prop where
  cont : Continuous τ
  zero : τ 0 = 0
  one : τ 1 = k

/-- The linear profile. -/
def linProf (k : ℝ) (t : ℝ) : ℝ := k * t

lemma profile_lin (k : ℝ) : Profile k (linProf k) :=
  ⟨by unfold linProf; fun_prop, by simp [linProf], by simp [linProf]⟩

/-- The profile concentrated in the band `[a, b]`. -/
def bandProf (k a b t : ℝ) : ℝ := k * cl ((t - a) / (b - a))

lemma bandProf_le {k a b t : ℝ} (hab : a < b) (h : t ≤ a) : bandProf k a b t = 0 := by
  rw [bandProf, cl_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma bandProf_ge {k a b t : ℝ} (hab : a < b) (h : b ≤ t) : bandProf k a b t = k := by
  rw [bandProf, cl_of_one_le ((one_le_div (by linarith)).2 (by linarith)), mul_one]

lemma profile_band (k : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Profile k (bandProf k a b) :=
  ⟨by unfold bandProf; fun_prop, bandProf_le hab ha, bandProf_ge hab hb⟩

lemma Profile.lerp {k : ℝ} {τ σ : ℝ → ℝ} (h : Profile k τ) (h' : Profile k σ) (r : ℝ) :
    Profile k fun t => lerp r (τ t) (σ t) :=
  ⟨by have := h.cont; have := h'.cont; fun_prop, by simp [h.zero, h'.zero],
    by simp [h.one, h'.one]⟩

namespace Ann

variable (N : Annulus S)

/-- The parametrization, clamped in height. -/
def P (θ t : ℝ) : S := N.param (θ, cl t)

lemma P_eq (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : P N θ t = N.param (θ, t) := by
  rw [P, cl_eq ht]

@[fun_prop] lemma continuous_P {X : Type} [TopologicalSpace X] {θ t : X → ℝ}
    (h1 : Continuous θ) (h2 : Continuous t) : Continuous fun x => P N (θ x) (t x) :=
  N.continuousOn.comp_continuous (h1.prodMk (continuous_cl.comp h2)) fun _ => cl_mem _

lemma P_add_one (θ t : ℝ) : P N (θ + 1) t = P N θ t := N.periodic (θ, cl t) (cl_mem t)

lemma P_add_int (θ t : ℝ) (n : ℤ) : P N (θ + n) t = P N θ t :=
  (show Function.Periodic (fun θ => P N θ t) 1 from fun θ => P_add_one N θ t).int_mul n θ
    |> fun h => by simpa using h

lemma P_congr {θ θ' : ℝ} (t : ℝ) (h : (θ : UnitAddCircle) = θ') : P N θ t = P N θ' t := by
  obtain ⟨n, rfl⟩ := coe_eq_coe.1 h
  exact P_add_int N _ _ _

/-- The interior of the annulus. -/
def inner : Set S := N.param '' openStrip

/-- The closed image of the annulus. -/
def outer : Set S := N.param '' strip

lemma isOpen_inner : IsOpen (inner N) :=
  N.isOpen_image _ subset_rfl (isOpen_Ioo.preimage continuous_snd)

lemma P_mem_inner (θ : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : P N θ t ∈ inner N :=
  ⟨(θ, t), ht, (P_eq N θ (Ioo_subset_Icc_self ht)).symm⟩

lemma P_mem_outer (θ t : ℝ) : P N θ t ∈ outer N := ⟨_, cl_mem t, rfl⟩

lemma mem_inner {x : S} : x ∈ inner N ↔ ∃ θ, ∃ t ∈ Ioo (0 : ℝ) 1, P N θ t = x := by
  constructor
  · rintro ⟨⟨θ, t⟩, ht, rfl⟩; exact ⟨θ, t, ht, P_eq N θ (Ioo_subset_Icc_self ht)⟩
  · rintro ⟨θ, t, ht, rfl⟩; exact P_mem_inner N θ ht

lemma mem_outer {x : S} : x ∈ outer N ↔ ∃ θ, ∃ t ∈ Icc (0 : ℝ) 1, P N θ t = x := by
  constructor
  · rintro ⟨⟨θ, t⟩, ht, rfl⟩; exact ⟨θ, t, ht, P_eq N θ ht⟩
  · rintro ⟨θ, t, -, rfl⟩; exact P_mem_outer N θ t

lemma outer_eq : outer N = (fun p : Plane => P N p.1 p.2) '' (Icc 0 1 ×ˢ Icc 0 1) := by
  ext x
  rw [mem_outer]
  constructor
  · rintro ⟨θ, t, ht, rfl⟩
    exact ⟨(Int.fract θ, t), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ht⟩,
      P_congr N t (coe_fract θ)⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, _, hp.2, rfl⟩

lemma isClosed_outer : IsClosed (outer N) := by
  rw [outer_eq]
  exact ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).isClosed

lemma inner_sub : inner N ⊆ outer N := image_mono fun _ h => Ioo_subset_Icc_self h

lemma P_inj {θ θ' t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : P N θ t = P N θ' t') : t = t' ∧ (θ : UnitAddCircle) = θ' := by
  rw [P_eq N θ (Ioo_subset_Icc_self ht), P_eq N θ' (Ioo_subset_Icc_self ht')] at h
  obtain ⟨h1, n, h2⟩ := N.injOn _ ht _ ht' h
  exact ⟨h1, (coe_eq_coe.2 ⟨n, h2⟩).symm⟩

/-- Boundary points of the annulus are not interior points. -/
lemma P_notMem_inner (θ : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) : P N θ t ∉ inner N := by
  intro h
  obtain ⟨θ', s, hs, e⟩ := (mem_inner N).1 h
  set δ := min s (1 - s) / 2
  have hδ : 0 < δ := by have := lt_min hs.1 (sub_pos.2 hs.2); positivity
  have hδ1 : δ < s := by have := min_le_left s (1 - s); simp only [δ]; linarith [hs.1]
  have hδ2 : δ < 1 - s := by have := min_le_right s (1 - s); simp only [δ]; linarith [hs.2]
  let U : Set Plane := {p | p.2 ∈ Ioo (s - δ) (s + δ)}
  have hU : U ⊆ openStrip := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have ho := N.isOpen_image U hU (isOpen_Ioo.preimage continuous_snd)
  have hmem : P N θ t ∈ N.param '' U :=
    ⟨(θ', s), ⟨by linarith, by linarith⟩, by rw [← e, P_eq N _ (Ioo_subset_Icc_self hs)]⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have hc : Continuous fun u => P N θ u := by fun_prop
  have hev : ∀ᶠ u in 𝓝 t, P N θ u ∈ N.param '' U := hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hmem)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min (ε / 2) (min (s - δ) (1 - (s + δ)) / 2)
  have hη : 0 < η := by
    have : 0 < min (s - δ) (1 - (s + δ)) := lt_min (by linarith) (by linarith); positivity
  have hη1 : η < ε := (min_le_left _ _).trans_lt (by linarith)
  have hη2 : η < s - δ := (min_le_right _ _).trans_lt (by
    have := min_le_left (s - δ) (1 - (s + δ)); linarith)
  have hη3 : η < 1 - (s + δ) := (min_le_right _ _).trans_lt (by
    have := min_le_right (s - δ) (1 - (s + δ)); linarith)
  have key : ∀ u ∈ Ioo (0 : ℝ) 1, dist u t < ε → u ∉ Ioo (s - δ) (s + δ) → False := by
    intro u hu hd hn
    obtain ⟨⟨θ'', v⟩, hv, ev⟩ := hb hd
    rw [← P_eq N θ'' (Ioo_subset_Icc_self (hU hv))] at ev
    exact hn ((P_inj N (hU hv) hu ev).1 ▸ hv)
  rcases ht with rfl | rfl
  · exact key η ⟨hη, by linarith [hs.2]⟩ (by simpa [abs_of_pos hη]) fun h => by linarith [h.1]
  · exact key (1 - η) ⟨by linarith [hs.1], by linarith⟩ (by simpa [abs_of_pos hη])
      fun h => by linarith [h.2]

lemma mem_Ioo_of_inner {θ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : P N θ t ∈ inner N) :
    t ∈ Ioo (0 : ℝ) 1 :=
  ⟨ht.1.lt_of_ne fun e => P_notMem_inner N θ (Or.inl e.symm) h,
    ht.2.lt_of_ne fun e => P_notMem_inner N θ (Or.inr e) h⟩

/-- Coordinates of an interior point. -/
def coord (x : S) : Plane :=
  open Classical in if h : x ∈ inner N then h.choose else 0

lemma coord_mem {x : S} (h : x ∈ inner N) : coord N x ∈ openStrip := by
  rw [coord, dite_eq_left h]; exact h.choose_spec.1

lemma P_coord {x : S} (h : x ∈ inner N) : P N (coord N x).1 (coord N x).2 = x := by
  rw [P_eq N _ (Ioo_subset_Icc_self (coord_mem N h)), coord, dite_eq_left h]
  exact h.choose_spec.2

/-- Shift every interior point by `τ` of its height. -/
def shift (τ : ℝ → ℝ) (x : S) : S :=
  open Classical in
  if x ∈ inner N then P N ((coord N x).1 + τ (coord N x).2) (coord N x).2 else x

lemma shift_out (τ : ℝ → ℝ) {x : S} (h : x ∉ inner N) : shift N τ x = x := by
  rw [shift, ite_eq_right h]

lemma shift_P {k : ℝ} {τ : ℝ → ℝ} (hτ : Profile k τ) (hk : (k : UnitAddCircle) = 0) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : shift N τ (P N θ t) = P N (θ + τ t) t := by
  by_cases h : P N θ t ∈ inner N
  · have ht' := mem_Ioo_of_inner N ht h
    obtain ⟨e1, e2⟩ := P_inj N (coord_mem N h) ht' (P_coord N h)
    rw [shift, ite_eq_left h, e1]
    exact P_congr N t (by rw [AddCircle.coe_add, AddCircle.coe_add, e2])
  · rw [shift_out N τ h]
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hτ.zero, add_zero]
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [hτ.one]; exact (P_congr N _ (by rw [AddCircle.coe_add, hk, add_zero])).symm
    exact absurd (P_mem_inner N θ ⟨h0, h1⟩) h

lemma continuous_shift {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ : ℝ → ℝ → ℝ}
    (hc : Continuous fun z : ℝ × ℝ => τ z.1 z.2) (hτ : ∀ r, Profile k (τ r)) :
    Continuous fun z : unitInterval × S => shift N (τ z.1) z.2 := by
  let A : Set (unitInterval × S) := {z | z.2 ∈ outer N}
  let B : Set (unitInterval × S) := {z | z.2 ∉ inner N}
  have hA : ContinuousOn (fun z : unitInterval × S => shift N (τ z.1) z.2) A := by
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let m : unitInterval × Q → A := fun z =>
      ⟨(z.1, P N z.2.1.1 z.2.1.2), P_mem_outer N _ _⟩
    have hm : IsQuotientMap m := by
      refine IsClosedMap.isQuotientMap ?_ (by fun_prop) ?_
      · exact (show Continuous m by fun_prop).isClosedMap
      · rintro ⟨⟨r, x⟩, hx⟩
        replace hx : x ∈ outer N := hx
        rw [outer_eq] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        exact ⟨(r, ⟨p, hp⟩), rfl⟩
    rw [continuousOn_iff_continuous_domRestrict, hm.continuous_iff]
    have : Continuous fun z : unitInterval × Q =>
        P N (z.2.1.1 + τ z.1 z.2.1.2) z.2.1.2 := by
      have := hc.comp (show Continuous fun z : unitInterval × Q => ((z.1 : ℝ), z.2.1.2) by fun_prop)
      fun_prop
    exact this.congr fun z => (shift_P N (hτ _) hk _ z.2.2.2).symm
  have hB : ContinuousOn (fun z : unitInterval × S => shift N (τ z.1) z.2) B :=
    continuous_snd.continuousOn.congr fun z hz => shift_out N _ hz
  rw [← continuousOn_univ]
  have : (univ : Set (unitInterval × S)) = A ∪ B := by
    ext z; simp only [mem_univ, mem_union, true_iff]
    exact or_iff_not_imp_right.2 fun h => inner_sub N (not_not.1 h)
  rw [this]
  exact hA.union_of_isClosed hB ((isClosed_outer N).preimage continuous_snd)
    ((isOpen_inner N).isClosed_compl.preimage continuous_snd)

/-- The shift as a continuous map. -/
def shiftC {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ : ℝ → ℝ} (hτ : Profile k τ) : C(S, S) :=
  ⟨shift N τ, (continuous_shift N hk (τ := fun _ => τ) (hτ.cont.comp continuous_snd)
    fun _ => hτ).comp (continuous_const.prodMk continuous_id :
      Continuous fun x : S => ((0 : unitInterval), x))⟩

lemma homotopic_shiftC {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ σ : ℝ → ℝ}
    (hτ : Profile k τ) (hσ : Profile k σ) : (shiftC N hk hτ).Homotopic (shiftC N hk hσ) := by
  refine ⟨⟨⟨_, continuous_shift N hk (τ := fun r t => lerp r (τ t) (σ t))
    (by have := hτ.cont; have := hσ.cont; fun_prop) fun r => hτ.lerp hσ r⟩, fun x => ?_,
    fun x => ?_⟩⟩
  · simp [shiftC]
  · simp [shiftC]

lemma shift_neg (τ : ℝ → ℝ) (x : S) : shift N (fun t => -τ t) (shift N τ x) = x := by
  by_cases h : x ∈ inner N
  · obtain ⟨θ, t, ht, rfl⟩ := (mem_inner N).1 h
    have key : ∀ (τ : ℝ → ℝ) θ, shift N τ (P N θ t) = P N (θ + τ t) t := fun τ θ => by
      have h := P_mem_inner N θ ht
      obtain ⟨e1, e2⟩ := P_inj N (coord_mem N h) ht (P_coord N h)
      rw [shift, ite_eq_left h, e1]
      exact P_congr N t (by rw [AddCircle.coe_add, AddCircle.coe_add, e2])
    rw [key, key]; congr 1; ring
  · rw [shift_out N τ h, shift_out N _ h]

/-- The shift as a homeomorphism. -/
def shiftH {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ : ℝ → ℝ} (hτ : Profile k τ) : S ≃ₜ S where
  toFun := shift N τ
  invFun := shift N fun t => -τ t
  left_inv := shift_neg N τ
  right_inv x := by simpa using shift_neg N (fun t => -τ t) x
  continuous_toFun := (shiftC N hk hτ).continuous
  continuous_invFun := (shiftC N (k := -k) (by rw [AddCircle.coe_neg, hk, neg_zero])
    ⟨hτ.cont.neg, by simp [hτ.zero], by simp [hτ.one]⟩).continuous

/-- `f` is the twist in `N` with profile `τ`. -/
def IsTwistIn (τ : ℝ → ℝ) (f : S → S) : Prop :=
  (∀ θ, ∀ t ∈ Icc (0 : ℝ) 1, f (P N θ t) = P N (θ + τ t) t) ∧ ∀ x ∉ inner N, f x = x

variable {N}

lemma IsTwistIn.eq_shift {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ : ℝ → ℝ}
    (hτ : Profile k τ) {f : S → S} (hf : IsTwistIn N τ f) (x : S) : f x = shift N τ x := by
  by_cases h : x ∈ inner N
  · obtain ⟨θ, t, ht, rfl⟩ := (mem_inner N).1 h
    rw [hf.1 θ t (Ioo_subset_Icc_self ht), shift_P N hτ hk θ (Ioo_subset_Icc_self ht)]
  · rw [hf.2 x h, shift_out N τ h]

/-- Two twists in one annulus with the same total turn are homotopic. -/
theorem homotopic_of_isTwistIn {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ σ : ℝ → ℝ}
    (hτ : Profile k τ) (hσ : Profile k σ) {f g : C(S, S)} (hf : IsTwistIn N τ f)
    (hg : IsTwistIn N σ g) : f.Homotopic g := by
  have e1 : f = shiftC N hk hτ := ContinuousMap.ext (hf.eq_shift hk hτ)
  have e2 : g = shiftC N hk hσ := ContinuousMap.ext (hg.eq_shift hk hσ)
  rw [e1, e2]; exact homotopic_shiftC N hk hτ hσ

lemma isTwistIn_shiftH {k : ℝ} (hk : (k : UnitAddCircle) = 0) {τ : ℝ → ℝ}
    (hτ : Profile k τ) : IsTwistIn N τ (shiftH N hk hτ) :=
  ⟨fun θ _ ht => shift_P N hτ hk θ ht, fun _ h => shift_out N τ h⟩

/-- The circle at height `t`. -/
def circle (N : Annulus S) (t : ℝ) : Loop S := mkLoop (fun θ => P N θ t) (by fun_prop)
  fun θ => P_add_one N θ t

@[simp] lemma circle_apply (N : Annulus S) (t θ : ℝ) : circle N t θ = P N θ t :=
  mkLoop_apply _ _ _ _

lemma homotopic_circle (N : Annulus S) (s t : ℝ) : (circle N s).Homotopic (circle N t) :=
  homotopic_of_per (fun r θ => P N θ (lerp r s t)) (by fun_prop)
    (fun _ _ θ => P_add_one N θ _) (fun _ => by simp) (fun _ => by simp)

lemma core_eq_circle (N : Annulus S) : N.core = circle N (1 / 2) :=
  loop_ext fun θ => by rw [N.core_eq, circle_apply, P_eq N θ (by norm_num)]

lemma circle_injective (N : Annulus S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (circle N t) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact (P_inj N ht ht (by simpa using h)).2

end Ann

/-- Unpack a Dehn twist. -/
lemma exists_isTwistIn {c : Loop S} {pos : Bool} {f : S ≃ₜ S} (h : IsDehnTwist c pos f) :
    ∃ (N : Annulus S) (τ : ℝ → ℝ), SameClass c N.core ∧ range c ⊆ Ann.outer N ∧
      Profile (sgn pos) τ ∧ Ann.IsTwistIn N τ f := by
  obtain ⟨N, τ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨N, fun t => τ (cl t), h1, h2, ⟨h3.comp_continuous continuous_cl cl_mem, ?_, ?_⟩,
    fun θ t ht => ?_, h7⟩
  · simp only [cl_eq (left_mem_Icc.2 zero_le_one), h4]
  · simp only [cl_eq (right_mem_Icc.2 zero_le_one), h5, sgn]
  · simp only [cl_eq ht, Ann.P_eq N _ ht]
    exact h6 (θ, t) ht

lemma isDehnTwist_of {c : Loop S} {pos : Bool} {f : S ≃ₜ S} (N : Annulus S) {τ : ℝ → ℝ}
    (h1 : SameClass c N.core) (h2 : range c ⊆ Ann.outer N) (hτ : Profile (sgn pos) τ)
    (hf : Ann.IsTwistIn N τ f) : IsDehnTwist c pos f :=
  ⟨N, τ, h1, h2, hτ.cont.continuousOn, hτ.zero, hτ.one, fun p hp => by
    have := hf.1 p.1 p.2 hp
    rwa [Ann.P_eq N _ hp, Ann.P_eq N _ hp] at this, hf.2⟩

/-- Every Dehn twist is homotopic to the twist with any other profile in the same annulus. -/
theorem exists_homotopic_twist {c : Loop S} {pos : Bool} {f : S ≃ₜ S} (h : IsDehnTwist c pos f)
    {σ : ℝ → ℝ} (hσ : Profile (sgn pos) σ) :
    ∃ N : Annulus S, SameClass c N.core ∧ range c ⊆ Ann.outer N ∧
      Homotopic f (Ann.shiftH N (coe_sgn pos) hσ) := by
  obtain ⟨N, τ, h1, h2, hτ, hf⟩ := exists_isTwistIn h
  exact ⟨N, h1, h2, Ann.homotopic_of_isTwistIn (coe_sgn pos) hτ hσ hf (Ann.isTwistIn_shiftH _ hσ)⟩

end
end Fried.NormalForm
