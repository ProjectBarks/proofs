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

public import Fried.Invariance.Half

/-! A plane with an attached boundary circle is a closed disc. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Surface (polar continuous_polar norm_polar exists_polar)
open Fried.Thurston (cplx continuous_cplx continuous_ofC tau)
open TauCeti (IsCollar filledHull IsJordanCurve)

noncomputable section

/-- The filter of the open unit disc at the boundary point `θ`. -/
def inAt (θ : Circ) : Filter ℂ := 𝓝[ball 0 1] (θ : ℂ)

/-- The direction of a point. -/
def dirC (z : ℂ) : Circ :=
  if h : z = 0 then circ 0 else ⟨z / ‖z‖, by simp [norm_div, h]⟩

lemma smul_dirC (z : ℂ) : (‖z‖ : ℂ) * dirC z = z := by
  unfold dirC; split_ifs with h
  · simp [h]
  · exact mul_div_cancel₀ _ (by simpa using h)

lemma norm_smul_circ {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : Circ) : ‖(ρ : ℂ) * θ‖ = ρ := by
  rw [norm_mul, norm_eq_of_mem_sphere θ, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

lemma dirC_smul {ρ : ℝ} (hρ : 0 < ρ) (θ : Circ) : dirC ((ρ : ℂ) * θ) = θ := by
  have := smul_dirC ((ρ : ℂ) * θ)
  rw [norm_smul_circ hρ.le] at this
  exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hρ.ne') this)

lemma continuousAt_dirC {z : ℂ} (hz : z ≠ 0) : ContinuousAt dirC z := by
  rw [ContinuousAt, tendsto_subtype_rng]
  have : ContinuousAt (fun w : ℂ => w / ‖w‖) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by simpa using hz)
  refine this.congr ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  simp [dirC, hw]

lemma dirC_coe (θ : Circ) : dirC θ = θ := by simpa using dirC_smul one_pos θ

/-- Depth in a collar, clamped. -/
def dep (s : ℝ) : Ico (0 : ℝ) 1 := ⟨max 0 (min s (3 / 4)), le_max_left _ _,
  max_lt one_pos ((min_le_right _ _).trans_lt (by norm_num))⟩

lemma dep_val {s : ℝ} (h : s ∈ Icc (0 : ℝ) (3 / 4)) : (dep s : ℝ) = s := by
  simp [dep, min_eq_left h.2, max_eq_right h.1]

@[fun_prop] lemma continuous_dep : Continuous dep :=
  Continuous.subtype_mk (by fun_prop) _

/-- The map winding the upper half plane onto the disc. -/
def kap (z : ℂ) : ℂ := Complex.exp (tau * z)

lemma kap_eq (z : ℂ) : kap z = (Real.exp (-(2 * Real.pi) * z.im) : ℂ) * circ z.re := by
  rw [kap, coe_circ, ← polar_smul, polar, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [tau] <;> ring

lemma continuous_kap : Continuous kap := by unfold kap; fun_prop

lemma kap_real (t : ℝ) : kap t = circ t := by rw [kap_eq]; simp

lemma norm_kap (z : ℂ) : ‖kap z‖ = Real.exp (-(2 * Real.pi) * z.im) := by
  rw [kap_eq, norm_smul_circ (Real.exp_pos _).le]

lemma norm_kap_lt {z : ℂ} : ‖kap z‖ < 1 ↔ 0 < z.im := by
  rw [norm_kap, Real.exp_lt_one_iff]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma cemb_kap {a b c d : ℝ} (h : b - a ≤ 1) : CEmb kap (rect a b c d) := by
  refine ⟨isOpen_rect _ _ _ _, continuous_kap.continuousOn, fun z hz w hw e => ?_⟩
  have hn := congrArg norm e
  rw [norm_kap, norm_kap] at hn
  have him : z.im = w.im := mul_left_cancel₀ (by simp [Real.pi_ne_zero]) (Real.exp_injective hn)
  rw [kap_eq, kap_eq] at e
  have := congrArg dirC e
  rw [dirC_smul (Real.exp_pos _), dirC_smul (Real.exp_pos _)] at this
  exact Complex.ext (circ_inj (abs_lt.2 ⟨by linarith [hz.1, hw.2.1], by linarith [hz.2.1, hw.1]⟩)
    this) him

lemma map_kap (t : ℝ) : map kap (upAt t) = inAt (circ t) := by
  refine le_antisymm (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) fun W hW => ?_
  · rw [← kap_real]; exact continuous_kap.continuousAt.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mem_ball_zero_iff.2 (norm_kap_lt.2 hz)
  obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hW
  have E : CEmb kap (rect (t - 1 / 4) (t + 1 / 4) (-1) 1) := cemb_kap (by linarith)
  have ht : (t : ℂ) ∈ rect (t - 1 / 4) (t + 1 / 4) (-1) 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  have := E.image_mem ht hN
  rw [kap_real] at this
  refine mem_of_superset (inter_mem (nhdsWithin_le_nhds this) self_mem_nhdsWithin) ?_
  rintro _ ⟨⟨z, hz, rfl⟩, hb⟩
  exact hNs ⟨hz, norm_kap_lt.1 (mem_ball_zero_iff.1 hb)⟩

/-! ### The collar read in the plane -/

section Collar
open Cap
variable {side : Circ → Filter ℂ} {c : Circ × Ico (0 : ℝ) 1 → Cap side}
  (C : IsCollar (rim : Circ → Cap side) c)

/-- The collar point at depth `s`. -/
def col (c : Circ × Ico (0 : ℝ) 1 → Cap side) (q : Circ × ℝ) : ℂ := (c (q.1, dep q.2)).val

include C in
lemma inn_col {θ : Circ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (3 / 4)) :
    (inn (col c (θ, s)) : Cap side) = c (θ, dep s) := by
  unfold col
  rcases Cap.cases (c (θ, dep s)) with ⟨z, e⟩ | ⟨η, e⟩
  · rw [e]; rfl
  · rw [← C.apply_zero η] at e
    have := congrArg (fun q : Circ × Ico (0 : ℝ) 1 => (q.2 : ℝ)) (C.isOpenEmbedding.injective e)
    simp only [dep_val (Ioc_subset_Icc_self hs)] at this
    exact absurd this hs.1.ne'

lemma col_zero (C : IsCollar (rim : Circ → Cap side) c) (θ : Circ) :
    c (θ, dep 0) = rim θ := by
  rw [← C.apply_zero θ]; congr 2; exact Subtype.ext (dep_val ⟨le_rfl, by norm_num⟩)

lemma continuousOn_val : ContinuousOn (val : Cap side → ℂ) (range inn) := by
  rw [← image_univ, isOpenEmbedding_inn.isInducing.continuousOn_image_iff]
  exact continuousOn_id

include C

lemma continuousOn_col : ContinuousOn (col c) (univ ×ˢ Ioc 0 (3 / 4)) :=
  continuousOn_val.comp (C.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk (continuous_dep.comp continuous_snd))).continuousOn
    fun q hq => ⟨_, inn_col C hq.2⟩

lemma injOn_col : InjOn (col c) (univ ×ˢ Ioc 0 (3 / 4)) := by
  rintro ⟨θ, s⟩ hs ⟨η, r⟩ hr e
  have := C.isOpenEmbedding.injective
    ((inn_col C hs.2).symm.trans ((congrArg inn e).trans (inn_col C hr.2)))
  obtain ⟨h1, h2⟩ := Prod.mk.inj this
  have h3 := congrArg Subtype.val h2
  simp only [dep_val (Ioc_subset_Icc_self hs.2), dep_val (Ioc_subset_Icc_self hr.2)] at h3
  exact Prod.ext h1 h3

/-- The band of the collar between depths `a` and `b`. -/
def band (c : Circ × Ico (0 : ℝ) 1 → Cap side) (I : Set ℝ) : Set ℂ := col c '' (univ ×ˢ I)

lemma isOpen_band {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 3 / 4) : IsOpen (band c (Ioo a b)) := by
  have : band c (Ioo a b) = inn ⁻¹' (c '' {q | (q.2 : ℝ) ∈ Ioo a b}) := by
    ext z
    constructor
    · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
      have hs' : s ∈ Ioc (0 : ℝ) (3 / 4) := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
      refine ⟨_, ?_, (inn_col C hs').symm⟩
      change ((dep s : ℝ)) ∈ Ioo a b
      rwa [dep_val (Ioc_subset_Icc_self hs')]
    · rintro ⟨⟨θ, s⟩, hs, e⟩
      have hs' : (s : ℝ) ∈ Ioc (0 : ℝ) (3 / 4) := ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩
      refine ⟨(θ, s), ⟨trivial, hs⟩, ?_⟩
      rw [col, show dep s = s from Subtype.ext (dep_val (Ioc_subset_Icc_self hs'))]
      simp only [e, val_inn]
  rw [this]
  exact (C.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage
    (continuous_subtype_val.comp continuous_snd))).preimage continuous_inn

omit C in
lemma isPreconnected_band' (hc : ContinuousOn (col c) (univ ×ˢ Ioc 0 (3 / 4))) {I : Set ℝ}
    (hI : IsPreconnected I) (hs : I ⊆ Ioc 0 (3 / 4)) : IsPreconnected (band c I) := by
  have : IsPreconnected (univ : Set Circ) := by
    rw [← range_eq_univ.2 circ_surj]; exact isPreconnected_range continuous_circ
  exact (this.prod hI).image _ (hc.mono (prod_mono subset_rfl hs))

end Collar

lemma half_mem' : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩

section Glue
open Cap
variable {side : Circ → Filter ℂ} {c : Circ × Ico (0 : ℝ) 1 → Cap side} {g : ℂ → ℂ}

/-- The middle circle of the collar. -/
def midc (c : Circ × Ico (0 : ℝ) 1 → Cap side) (t : ℝ) : ℂ := col c (circ t, 1 / 2)

lemma range_midc : range (midc c) = band c {1 / 2} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨(_, _), ⟨trivial, rfl⟩, rfl⟩
  · rintro ⟨⟨θ, s⟩, ⟨-, rfl : s = 1 / 2⟩, rfl⟩
    obtain ⟨t, rfl⟩ := circ_surj θ; exact ⟨t, rfl⟩

variable (C : IsCollar (rim : Circ → Cap side) c)
include C

lemma continuous_midc : Continuous (midc c) :=
  (continuousOn_col C).comp_continuous (continuous_circ.prodMk continuous_const)
    fun _ => ⟨trivial, half_mem'⟩

lemma midc_inj (s t : ℝ) (e : midc c s = midc c t) : circ s = circ t :=
  (Prod.mk.inj (injOn_col C ⟨trivial, half_mem'⟩ ⟨trivial, half_mem'⟩ e)).1

lemma band_disj {I : Set ℝ} (hs : I ⊆ Ioc 0 (3 / 4)) (h : (1 / 2 : ℝ) ∉ I) :
    Disjoint (band c I) (range (midc c)) := by
  rw [range_midc]
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  have h' : q'.2 = 1 / 2 := hq'.2
  obtain rfl := injOn_col C ⟨trivial, h' ▸ half_mem'⟩ ⟨trivial, hs hq.2⟩ e
  exact h (h' ▸ hq.2)

/-- The outer half of the collar lies outside the middle circle, the rest inside. -/
lemma collar_sides (R : Rimmed side) :
    Disjoint (band c (Ioo 0 (1 / 2))) (filledHull (range (midc c))) ∧
      filledHull (range (midc c)) ∪ band c (Ioo 0 (1 / 2)) = univ := by
  set K := range (midc c)
  set H := filledHull K
  set O := band c (Ioo 0 (1 / 2))
  set I := band c (Ioo (1 / 2) (3 / 4))
  have J : IsJordanCurve K := isJordanCurve_range (continuous_midc C)
    (fun t => by simp [midc, circ_add_one]) (midc_inj C)
  have sO : Ioo (0 : ℝ) (1 / 2) ⊆ Ioc 0 (3 / 4) := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have sI : Ioo (1 / 2 : ℝ) (3 / 4) ⊆ Ioc 0 (3 / 4) := fun s hs => ⟨by linarith [hs.1], hs.2.le⟩
  have cO : IsPreconnected O := isPreconnected_band' (continuousOn_col C) isPreconnected_Ioo sO
  have cI : IsPreconnected I := isPreconnected_band' (continuousOn_col C) isPreconnected_Ioo sI
  have dO : Disjoint O K := band_disj C sO fun h => lt_irrefl _ h.2
  have dI : Disjoint I K := band_disj C sI fun h => lt_irrefl _ h.1
  have hKc : IsCompact K := by
    rw [show K = band c {1 / 2} from range_midc]
    exact (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      ((continuousOn_col C).mono (prod_mono subset_rfl (singleton_subset_iff.2 half_mem')))
  have hHb : Bornology.IsBounded H := TauCeti.isBounded_filledHull.2 hKc.isBounded
  have hHc : IsClosed H := hKc.isClosed.isClosed_filledHull
  have hOo : IsOpen O := isOpen_band C le_rfl (by norm_num)
  -- `O` is a neighborhood of the rim
  have hOs : ∀ θ, O ∈ side θ := fun θ => by
    have ho : IsOpen (c '' {q | (q.2 : ℝ) < 1 / 2}) := C.isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    have hm : rim θ ∈ c '' {q | (q.2 : ℝ) < 1 / 2} :=
      ⟨_, by change (0 : ℝ) < 1 / 2; norm_num, C.apply_zero θ⟩
    refine mem_of_superset (ho.2.2 θ hm) ?_
    rintro z ⟨⟨η, s⟩, hs, e⟩
    have hs0 : 0 < (s : ℝ) := s.2.1.lt_of_ne fun h => by
      have : s = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      rw [this, C.apply_zero] at e; exact rim_ne_inn e
    have hs' : (s : ℝ) ∈ Ioc (0 : ℝ) (3 / 4) := ⟨hs0, by
      change (s : ℝ) < 1 / 2 at hs; linarith⟩
    refine ⟨(η, s), ⟨trivial, hs0, hs⟩, ?_⟩
    rw [col, show dep s = s from Subtype.ext (dep_val (Ioc_subset_Icc_self hs'))]
    simp only [e, val_inn]
  have nO : Disjoint O H := by
    refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => ?_)
    have := R.neBot (circ 0)
    obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem
      (inter_mem (hOs (circ 0)) (R.esc _ hHb.isCompact_closure.compl_mem_cocompact))
    exact hz' (subset_closure (cO.subset_filledHull dO h hz))
  -- the open band around the middle circle
  have hBo : IsOpen (band c (Ioo 0 (3 / 4))) := isOpen_band C le_rfl le_rfl
  have hB : ∀ z ∈ band c (Ioo 0 (3 / 4)), z ∈ O ∨ z ∈ K ∨ z ∈ I := by
    rintro _ ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
    rcases lt_trichotomy s (1 / 2) with h | rfl | h
    · exact .inl ⟨_, ⟨trivial, hs.1, h⟩, rfl⟩
    · exact .inr (.inl (by rw [show K = _ from range_midc]; exact ⟨(θ, 1 / 2), ⟨trivial, rfl⟩, rfl⟩))
    · exact .inr (.inr ⟨_, ⟨trivial, h, hs.2⟩, rfl⟩)
  have kB : K ⊆ band c (Ioo 0 (3 / 4)) := by
    rintro _ ⟨t, rfl⟩; exact ⟨(_, _), ⟨trivial, by norm_num, by norm_num⟩, rfl⟩
  have iH : I ⊆ H := by
    have hcl : midc c 0 ∈ closure (H \ K) := by
      rw [J.closure_filledHull_sdiff]; exact TauCeti.subset_filledHull ⟨0, rfl⟩
    obtain ⟨z, hz, hzH⟩ := mem_closure_iff.1 hcl _ hBo (kB ⟨0, rfl⟩)
    rcases hB z hz with h | h | h
    · exact absurd hzH.1 (disjoint_left.1 nO h)
    · exact absurd h hzH.2
    · exact cI.subset_filledHull dI ⟨z, h, hzH.1⟩
  refine ⟨nO, ?_⟩
  have hopen : IsOpen (H ∪ O) := isOpen_iff_mem_nhds.2 fun z hz => by
    by_cases hK : z ∈ K
    · refine mem_of_superset (hBo.mem_nhds (kB hK)) fun w hw => ?_
      rcases hB w hw with h | h | h
      exacts [.inr h, .inl (TauCeti.subset_filledHull h), .inl (iH h)]
    rcases hz with h | h
    · exact mem_of_superset ((hKc.isClosed.isOpen_filledHull_sdiff).mem_nhds ⟨h, hK⟩)
        fun w hw => .inl hw.1
    · exact mem_of_superset (hOo.mem_nhds h) subset_union_right
  have hclosed : IsClosed (H ∪ O) := by
    have : H ∪ O = H ∪ inn ⁻¹' (c '' {q | (q.2 : ℝ) ≤ 1 / 2}) := by
      ext z
      refine ⟨Or.imp_right ?_, ?_⟩
      · rintro ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
        refine ⟨_, ?_, (inn_col C (sO hs)).symm⟩
        change (dep s : ℝ) ≤ 1 / 2
        rw [dep_val (Ioc_subset_Icc_self (sO hs))]; exact hs.2.le
      · rintro (h | ⟨⟨θ, s⟩, hs, e⟩)
        · exact .inl h
        change (s : ℝ) ≤ 1 / 2 at hs
        have hs0 : 0 < (s : ℝ) := s.2.1.lt_of_ne fun h => by
          have : s = ⟨0, by norm_num⟩ := Subtype.ext h.symm
          rw [this, C.apply_zero] at e; exact rim_ne_inn e
        have hs' : (s : ℝ) ∈ Ioc (0 : ℝ) (3 / 4) := ⟨hs0, by linarith⟩
        have ez : col c (θ, s) = z := by
          rw [col, show dep s = s from Subtype.ext (dep_val (Ioc_subset_Icc_self hs'))]
          simp only [e, val_inn]
        rcases hs.eq_or_lt with h | h
        · exact .inl (TauCeti.subset_filledHull (by
            rw [show K = _ from range_midc]; exact ⟨(θ, s), ⟨trivial, h⟩, ez⟩))
        · exact .inr ⟨_, ⟨trivial, hs0, h⟩, ez⟩
    rw [this]
    have hcp : IsCompact {q : Circ × Ico (0 : ℝ) 1 | (q.2 : ℝ) ≤ 1 / 2} := by
      have : {q : Circ × Ico (0 : ℝ) 1 | (q.2 : ℝ) ≤ 1 / 2} =
          (fun q : Circ × ℝ => (q.1, dep q.2)) '' (univ ×ˢ Icc 0 (1 / 2)) := by
        ext ⟨θ, s⟩
        constructor
        · intro h
          change (s : ℝ) ≤ 1 / 2 at h
          exact ⟨(θ, s), ⟨trivial, s.2.1, h⟩, Prod.ext rfl (Subtype.ext
            (dep_val ⟨s.2.1, by linarith⟩))⟩
        · rintro ⟨⟨η, r⟩, ⟨-, hr⟩, e⟩
          obtain ⟨-, rfl⟩ := Prod.mk.inj e
          change (dep r : ℝ) ≤ 1 / 2
          rw [dep_val ⟨hr.1, by linarith [hr.2]⟩]; exact hr.2
      rw [this]
      exact (isCompact_univ.prod isCompact_Icc).image (by fun_prop)
    have := R.t2
    exact hHc.union ((hcp.image C.isOpenEmbedding.continuous).isClosed.preimage continuous_inn)
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, .inl (TauCeti.subset_filledHull ⟨0, rfl⟩)⟩

omit C

/-- The closed disc mapped onto the completed plane. -/
def glueD (c : Circ × Ico (0 : ℝ) 1 → Cap side) (g : ℂ → ℂ) (z : ℂ) : Cap side :=
  if ‖z‖ ≤ 1 / 2 then inn (g (2 * z)) else c (dirC z, dep (1 - ‖z‖))

lemma norm_two_mul (z : ℂ) : ‖2 * z‖ = 2 * ‖z‖ := by simp

variable (F : DiscFill (midc c) (filledHull (range (midc c))) g)
include C F

lemma glueD_out {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : glueD c g z = c (dirC z, dep (1 - ‖z‖)) := by
  unfold glueD; split_ifs with h
  · have e : ‖z‖ = 1 / 2 := le_antisymm h hz
    obtain ⟨t, ht⟩ := circ_surj (dirC z)
    have : 2 * z = polar 1 (1, t) := by
      conv_lhs => rw [← smul_dirC z, e, ← ht]
      rw [coe_circ, ← mul_assoc]; norm_num
    rw [this, F.bdry, ← ht, e, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact inn_col C half_mem'
  · rfl

lemma continuousOn_glueD : ContinuousOn (glueD c g) (closedBall 0 1) := by
  have : closedBall (0 : ℂ) 1 = {z | ‖z‖ ≤ 1 / 2} ∪ {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    ext z; simp only [mem_closedBall_zero_iff, mem_union, mem_setOf_eq]
    constructor
    · intro h; rcases le_total ‖z‖ (1 / 2) with h' | h' <;> tauto
    · rintro (h | h) <;> linarith
  rw [this]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_norm continuous_const)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  · refine (continuous_inn.comp_continuousOn (F.cont.comp (f := fun z => 2 * z) (by fun_prop)
      fun z hz => ?_)).congr fun z hz => if_pos hz
    rw [mem_closedBall_zero_iff, norm_two_mul]; change ‖z‖ ≤ 1 / 2 at hz; linarith
  · refine ContinuousOn.congr (f := fun z => c (dirC z, dep (1 - ‖z‖))) ?_
      fun z hz => glueD_out C F hz.1
    refine C.isOpenEmbedding.continuous.comp_continuousOn (ContinuousOn.prodMk
      (fun z hz => (continuousAt_dirC (norm_pos_iff.1 (by linarith [hz.1]))).continuousWithinAt)
      (by fun_prop))

omit C in
lemma glueD_in {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : glueD c g z = inn (g (2 * z)) ∧
    g (2 * z) ∈ filledHull (range (midc c)) :=
  ⟨if_pos hz, F.bij.mapsTo (by rw [mem_closedBall_zero_iff, norm_two_mul]; linarith)⟩

lemma glueD_mid {z : ℂ} (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ < 1) :
    glueD c g z = inn (col c (dirC z, 1 - ‖z‖)) ∧
      col c (dirC z, 1 - ‖z‖) ∈ band c (Ioo 0 (1 / 2)) :=
  ⟨(glueD_out C F h1.le).trans (inn_col C ⟨by linarith, by linarith⟩).symm,
    _, ⟨trivial, by linarith, by linarith⟩, rfl⟩

lemma glueD_rim (θ : Circ) : glueD c g θ = rim θ := by
  rw [glueD_out C F (by rw [norm_eq_of_mem_sphere θ]; norm_num), dirC_coe,
    norm_eq_of_mem_sphere θ, sub_self, col_zero C]

lemma bijOn_glueD (R : Rimmed side) : BijOn (glueD c g) (closedBall 0 1) univ := by
  obtain ⟨nO, hU⟩ := collar_sides C R
  have cls : ∀ z : ℂ, ‖z‖ ≤ 1 → (‖z‖ ≤ 1 / 2 ∧ ∃ w ∈ filledHull (range (midc c)),
      glueD c g z = inn w ∧ w = g (2 * z)) ∨ (1 / 2 < ‖z‖ ∧ ‖z‖ < 1) ∨
      ∃ θ : Circ, (θ : ℂ) = z := fun z hz => by
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · exact .inl ⟨h, _, (glueD_in F h).2, (glueD_in F h).1, rfl⟩
    rcases hz.eq_or_lt with h' | h'
    · exact .inr (.inr ⟨⟨z, mem_sphere_zero_iff_norm.2 h'⟩, rfl⟩)
    · exact .inr (.inl ⟨h, h'⟩)
  refine ⟨mapsTo_univ _ _, fun z hz w hw e => ?_, fun x _ => ?_⟩
  · rw [mem_closedBall_zero_iff] at hz hw
    rcases cls z hz with ⟨a1, u, a2, a3, rfl⟩ | ⟨a1, a2⟩ | ⟨θ, rfl⟩ <;>
      rcases cls w hw with ⟨b1, v, b2, b3, rfl⟩ | ⟨b1, b2⟩ | ⟨η, rfl⟩
    · rw [a3, b3] at e
      exact mul_left_cancel₀ two_ne_zero (F.bij.injOn
        (by rw [mem_closedBall_zero_iff, norm_two_mul]; linarith)
        (by rw [mem_closedBall_zero_iff, norm_two_mul]; linarith) (inn_inj.1 e))
    · rw [a3, (glueD_mid C F b1 b2).1] at e
      exact absurd (inn_inj.1 e ▸ a2) (disjoint_left.1 nO (glueD_mid C F b1 b2).2)
    · rw [a3, glueD_rim C F] at e; exact absurd e inn_ne_rim
    · rw [b3, (glueD_mid C F a1 a2).1] at e
      exact absurd (inn_inj.1 e ▸ b2) (disjoint_left.1 nO (glueD_mid C F a1 a2).2)
    · rw [(glueD_mid C F a1 a2).1, (glueD_mid C F b1 b2).1] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (injOn_col C ⟨trivial, by linarith, by linarith⟩
        ⟨trivial, by linarith, by linarith⟩ (inn_inj.1 e))
      rw [← smul_dirC z, ← smul_dirC w, e1, sub_right_injective e2]
    · rw [(glueD_mid C F a1 a2).1, glueD_rim C F] at e; exact absurd e inn_ne_rim
    · rw [b3, glueD_rim C F] at e; exact absurd e rim_ne_inn
    · rw [(glueD_mid C F b1 b2).1, glueD_rim C F] at e; exact absurd e rim_ne_inn
    · rw [glueD_rim C F, glueD_rim C F] at e; rw [rim_inj.1 e]
  · rcases Cap.cases x with ⟨u, rfl⟩ | ⟨θ, rfl⟩
    · rcases (hU ▸ trivial : u ∈ filledHull (range (midc c)) ∪ band c (Ioo 0 (1 / 2))) with
        h | ⟨⟨θ, s⟩, ⟨-, hs⟩, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := F.bij.surjOn h
        rw [mem_closedBall_zero_iff] at hz
        have : ‖z / 2‖ ≤ 1 / 2 := by rw [norm_div]; simp; linarith
        refine ⟨z / 2, mem_closedBall_zero_iff.2 (by linarith), ?_⟩
        rw [(glueD_in F this).1, mul_div_cancel₀ _ two_ne_zero]
      · have hn := norm_smul_circ (ρ := 1 - s) (by linarith [hs.2]) θ
        refine ⟨((1 - s : ℝ) : ℂ) * θ, mem_closedBall_zero_iff.2 (by linarith [hs.1]), ?_⟩
        rw [(glueD_mid C F (by linarith [hs.2]) (by linarith [hs.1])).1,
          dirC_smul (by linarith [hs.2]), hn, sub_sub_cancel]
    · exact ⟨θ, sphere_subset_closedBall θ.2, glueD_rim C F θ⟩

end Glue

/-- A parametrization of a rimmed plane by the open unit disc. -/
structure RimFill (side : Circ → Filter ℂ) (g : ℂ → ℂ) : Prop where
  emb : CEmb g (ball 0 1)
  surj : g '' ball 0 1 = univ
  side : ∀ θ, map g (inAt θ) = side θ

/-- Every rimmed plane is parametrized by the open disc. -/
theorem Rimmed.exists_fill {side : Circ → Filter ℂ} (R : Rimmed side) :
    ∃ g, RimFill side g := by
  obtain ⟨c, C⟩ := R.exists_collar
  obtain ⟨g, F⟩ := exists_discFill (continuous_midc C) (fun t => by simp [midc, circ_add_one])
    (midc_inj C)
  have B := bijOn_glueD C F R
  have hc := continuousOn_glueD C F
  have := R.t2
  have hin : ∀ z ∈ ball (0 : ℂ) 1, Cap.inn (glueD c g z).val = glueD c g z := fun z hz => by
    rcases Cap.cases (glueD c g z) with ⟨w, e⟩ | ⟨θ, e⟩
    · rw [e]; rfl
    · rw [← glueD_rim C F θ] at e
      rw [B.injOn (ball_subset_closedBall hz) (sphere_subset_closedBall θ.2) e,
        mem_ball_zero_iff, norm_eq_of_mem_sphere θ] at hz
      exact absurd hz (lt_irrefl _)
  have hsurj : (fun z => (glueD c g z).val) '' ball 0 1 = univ := eq_univ_of_forall fun w => by
    obtain ⟨z, hz, e⟩ := B.surjOn (mem_univ (Cap.inn w))
    refine ⟨z, ?_, by simp [e]⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · have := glueD_rim C F ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      exact absurd (e.symm.trans this) Cap.inn_ne_rim
  refine ⟨fun z => (glueD c g z).val, ⟨isOpen_ball, continuousOn_val.comp
    (hc.mono ball_subset_closedBall) fun z hz => ⟨_, hin z hz⟩, fun z hz w hw e =>
      B.injOn (ball_subset_closedBall hz) (ball_subset_closedBall hw)
        (by rw [← hin z hz, ← hin w hw]; exact congrArg _ e)⟩, hsurj, fun θ => ?_⟩
  let E : closedBall (0 : ℂ) 1 ≃ Cap side :=
    (B.equiv _).trans (Equiv.Set.univ _)
  let Hm : closedBall (0 : ℂ) 1 ≃ₜ Cap side :=
    Continuous.homeoOfEquivCompactToT2 (f := E) hc.restrict
  rw [← R.comap_inn]
  ext W
  rw [mem_map, mem_comap]
  constructor
  · intro hW
    obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hW
    obtain ⟨O, hON, hO, hθ⟩ := _root_.mem_nhds_iff.1 hN
    refine ⟨Hm '' (Subtype.val ⁻¹' O), (Hm.isOpenMap _ (hO.preimage continuous_subtype_val)).mem_nhds
      ⟨⟨θ, sphere_subset_closedBall θ.2⟩, hθ, glueD_rim C F θ⟩, ?_⟩
    rintro w ⟨z, hz, e⟩
    change glueD c g z = Cap.inn w at e
    obtain ⟨w', hw', rfl⟩ := hsurj.ge (mem_univ w)
    obtain rfl := B.injOn (ball_subset_closedBall hw') z.2 ((hin w' hw').symm.trans e.symm)
    exact hNs ⟨hON hz, hw'⟩
  · rintro ⟨U, hU, hUW⟩
    rw [← glueD_rim C F θ] at hU
    have := (hc θ (sphere_subset_closedBall θ.2)).mono ball_subset_closedBall hU
    filter_upwards [this, self_mem_nhdsWithin] with z hz hb
    exact hUW (by rw [mem_preimage, hin z hb]; exact hz)

lemma RimFill.deg {side : Circ → Filter ℂ} {g f : ℂ → ℂ} {a b t : ℝ} (G : RimFill side g)
    (P : Patch side a b f) (ht : t ∈ Ioo a b) :
    ∃ z ∈ rect a b 0 1, CDeg (fun w => cinv g (ball 0 1) (f w)) (rect a b 0 1) z 1 := by
  set ε := min (min (t - a) (b - t)) (1 / 4)
  have hε : 0 < ε := lt_min (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by norm_num)
  have e1 : ε ≤ t - a := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ b - t := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ 1 / 4 := min_le_right _ _
  have hs : rect (t - ε) (t + ε) 0 ε ⊆ rect a b 0 1 := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], hz.2.2.1, by linarith [hz.2.2.2]⟩
  have K := cemb_kap (a := t - ε) (b := t + ε) (c := 0) (d := ε) (by linarith)
  have hm : MapsTo kap (rect (t - ε) (t + ε) 0 ε) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_kap_lt.2 hz.2.2.1)
  have KG := K.comp G.emb hm
  obtain ⟨z, hz, hin, hd⟩ := exists_trans_deg KG P.emb hε subset_rfl hs fun x hx => by
    rw [← P.side x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ← G.side, ← map_kap, Filter.map_map]
    rfl
  have hu := CEmb.cinv_mem hin
  let V := rect a b 0 1 ∩ f ⁻¹' ((fun w => g (kap w)) '' rect (t - ε) (t + ε) 0 ε)
  have hV : IsOpen V := P.emb.cont.isOpen_inter_preimage P.emb.isOpen KG.isOpen_image
  have A : CEmb (fun w => cinv (fun w => g (kap w)) (rect (t - ε) (t + ε) 0 ε) (f w)) V :=
    (P.emb.mono hV inter_subset_left).comp KG.inv fun w hw => hw.2
  have hzV : z ∈ V := ⟨hz, hin⟩
  have := A.deg_comp K hd (K.deg_exp_mul hu Thurston.tau_ne fun _ => rfl) hzV
    (k := fun w => cinv g (ball 0 1) (f w)) (mem_of_superset (hV.mem_nhds hzV) fun w hw => by
      have := G.emb.cinv_apply (hm (CEmb.cinv_mem hw.2))
      rwa [show g (kap _) = f w from CEmb.apply_cinv hw.2] at this) (P.emb.isOpen.mem_nhds hz)
  exact ⟨z, hz, by simpa using this⟩

end
end Fried.Invariance
