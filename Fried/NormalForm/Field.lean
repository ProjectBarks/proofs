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

public import Fried.NormalForm.Count
public import Fried.NormalForm.Index

/-! The field attached to a lifted strip and the transverse line of an axis. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique
  finite_smul_inter)

noncomputable section
open Classical

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

open Fried.Thurston (Wind cplx continuous_cplx)

/-! ### Bilinear interpolation of vertex values -/

/-- Bilinear interpolation on `T`. -/
def bil (c : Cov S → ℝ) (T : Tile R) (p : Plane) : ℝ :=
  lerp p.2 (lerp p.1 (c (T.f (0, 0))) (c (T.f (1, 0)))) (lerp p.1 (c (T.f (0, 1))) (c (T.f (1, 1))))

lemma continuous_bil (c : Cov S → ℝ) (T : Tile R) : Continuous (bil c T) := by
  unfold bil; fun_prop

lemma linv_bil (c : Cov S → ℝ) : LInv R (bil c) where
  turn T p _ := by
    simp only [bil, turn_f, turnPt_00, turnPt_10, turnPt_01, turnPt_11, turnPt, lerp]; ring
  right T y _ := by simp only [bil, lerp_one, lerp_zero, T.f_right mem01, T.f_right mem11]
  up T s _ := by simp only [bil, lerp_one, lerp_zero, T.f_up mem01, T.f_up mem11]

variable (R) in
/-- The interpolation of `c` on the cover. -/
def itp (c : Cov S → ℝ) : Cov S → ℝ := ldesc (bil (R := R) c)

lemma itp_f (c : Cov S → ℝ) (T : Tile R) {p : Plane} (hp : p ∈ unitSq) :
    itp R c (T.f p) = bil c T p := (linv_bil c).ldesc_eq T hp

lemma itp_c00 (c : Cov S → ℝ) (T : Tile R) : itp R c (c00 T) = c (c00 T) := by
  rw [c00, itp_f c T mem00]; simp [bil]

lemma continuous_itp (c : Cov S → ℝ) : Continuous (itp R c) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rw [ContinuousAt, tendsto_def]
  intro W hW
  filter_upwards [eventually_near (R := R) u (fun T _ r => bil c T r ∈ W) fun T p hp e => by
    rw [← e, itp_f c T hp] at hW
    exact mem_nhdsWithin_of_mem_nhds ((continuous_bil c T).continuousAt hW)]
    with v ⟨T, _, _, r, hr, _, e, hv⟩
  change itp R c v ∈ W
  rwa [← e, itp_f c T hr]

/-- The four corners of `T`. -/
def crn (T : Tile R) : Finset (Cov S) := {T.f (0, 0), T.f (1, 0), T.f (0, 1), T.f (1, 1)}

lemma crn_sub {T : Tile R} {v : Cov S} (hv : v ∈ crn T) : v ∈ tsq T := by
  simp only [crn, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> exact mem_tsq T _

lemma c00_crn (T : Tile R) : c00 T ∈ crn T := by simp [crn, c00]
lemma c10_crn (e : Bool) (T : Tile R) : c10 e T ∈ crn T := by cases e <;> simp [crn, c10, fp]

lemma crn_isV {T : Tile R} {v : Cov S} (hv : v ∈ crn T) : ∃ U : Tile R, c00 U = v := by
  simp only [crn, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨T, rfl⟩
  · exact ⟨_, (c10_eq false T).symm⟩
  · exact ⟨_, (c10_eq true T).symm⟩
  · exact ⟨_, ((c11_eq false T).trans (c01_eq false _)).symm⟩

lemma itp_const {c : Cov S → ℝ} {T : Tile R} {a : ℝ} (h : ∀ v ∈ crn T, c v = a) {u : Cov S}
    (hu : u ∈ tsq T) : itp R c u = a := by
  obtain ⟨p, hp, rfl⟩ := hu
  simp only [crn, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  rw [itp_f c T hp, bil, h.1, h.2.1, h.2.2.1, h.2.2.2]; simp

/-! ### Oriented lifted strips -/

/-- A lifted strip with its cut, in oriented coordinates. -/
structure OSt (S : Surface) where
  f : ℝ → ℝ → Cov S
  γ : Deck S
  h : Cov S → ℝ
  cont : Continuous fun z : Plane => f z.1 z.2
  hcont : Continuous h
  inf : ∀ n : ℕ, 0 < n → γ ^ n ≠ 1
  add_int : ∀ (n : ℤ) θ t, f (θ + n) t = γ ^ n • f θ t
  on : ∀ θ t, h (f θ t) = ramp t
  off : ∀ u, (h u = 0 ∨ h u = 1) ∨ ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), f θ t = u
  inj : ∀ θ t θ' t', t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → f θ t = f θ' t' → θ = θ' ∧ t = t'
  isOpen : ∀ U : Set Plane, IsOpen U → (∀ z ∈ U, z.2 ∈ Ioo (0 : ℝ) 1) →
    IsOpen ((fun z : Plane => f z.1 z.2) '' U)


/-- The weight of the strip coordinate. -/
def wt (x : ℝ) : ℝ := cl (min (4 * x) (4 - 4 * x))

@[fun_prop] lemma continuous_wt : Continuous wt := by unfold wt; fun_prop
lemma wt_mem (x : ℝ) : wt x ∈ Icc (0 : ℝ) 1 := cl_mem _
lemma wt_zero : wt 0 = 0 := cl_of_nonpos (min_le_of_left_le (by norm_num))
lemma wt_one : wt 1 = 0 := cl_of_nonpos (min_le_of_right_le (by norm_num))
lemma wt_mid {x : ℝ} (h : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) : wt x = 1 :=
  cl_of_one_le (le_min (by linarith [h.1]) (by linarith [h.2]))

lemma mid_sub {t : ℝ} (h : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : t ∈ Ioo (0 : ℝ) 1 :=
  band_sub (Ioo_subset_Icc_self h)

namespace OSt
variable (O : OSt S)

/-- The open middle band. -/
def mid : Set (Cov S) := {u | ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), O.f θ t = u}

/-- Coordinates in the open middle band. -/
def crd (u : Cov S) : Plane :=
  if h : u ∈ O.mid then (h.choose, h.choose_spec.choose) else 0

variable {O}

lemma crd_f {θ t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : O.crd (O.f θ t) = (θ, t) := by
  have h : O.f θ t ∈ O.mid := ⟨θ, t, ht, rfl⟩
  rw [crd, dite_eq_left h]
  obtain ⟨e1, e2⟩ := O.inj _ _ _ _ (mid_sub h.choose_spec.choose_spec.1) (mid_sub ht)
    h.choose_spec.choose_spec.2
  exact Prod.ext e1 e2

lemma h_out {u : Cov S} (hu : u ∉ O.mid) : O.h u = 0 ∨ O.h u = 1 := (O.off u).resolve_right hu

lemma wt_out {u : Cov S} (hu : u ∉ O.mid) : wt (O.h u) = 0 := by
  rcases h_out hu with h | h <;> rw [h]; exacts [wt_zero, wt_one]

lemma mid_of_wt {u : Cov S} (hu : wt (O.h u) ≠ 0) : u ∈ O.mid := by_contra fun h => hu (wt_out h)

variable (O)

/-- The image of a piece of the closed band. -/
def pc (a b : ℝ) : Set (Cov S) := (fun z : Plane => O.f z.1 z.2) '' (Icc a b ×ˢ Icc (1 / 4) (3 / 4))

lemma isCompact_pc (a b : ℝ) : IsCompact (O.pc a b) :=
  (isCompact_Icc.prod isCompact_Icc).image O.cont

lemma mem_pc {a b θ t : ℝ} (hθ : θ ∈ Icc a b) (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    O.f θ t ∈ O.pc a b := ⟨(θ, t), ⟨hθ, Ioo_subset_Icc_self ht⟩, rfl⟩

lemma f_floor (θ t : ℝ) : O.f θ t = O.γ ^ ⌊θ⌋ • O.f (Int.fract θ) t ∧
    Int.fract θ ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [← O.add_int, Int.fract_add_floor], Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Only boundedly many periods of the band meet a compact set. -/
lemma bdd_meet {K : Set (Cov S)} (hK : IsCompact K) :
    ∃ M : ℕ, ∀ θ, ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), O.f θ t ∈ K → |θ| ≤ M := by
  have hfin : {n : ℤ | ∃ u ∈ O.pc 0 1, O.γ ^ n • u ∈ K}.Finite :=
    (finite_smul_inter (O.isCompact_pc 0 1) hK).preimage fun a _ b _ e => by
      have := zpow_ne_one O.inf (n := a - b) (by rw [zpow_sub, e, mul_inv_cancel]); omega
  obtain ⟨M, hM⟩ := (hfin.image Int.natAbs).bddAbove
  refine ⟨M + 1, fun θ t ht hK => ?_⟩
  obtain ⟨e, hf⟩ := O.f_floor θ t
  have := hM ⟨⌊θ⌋, ⟨_, O.mem_pc hf ht, e ▸ hK⟩, rfl⟩
  have h1 : |((⌊θ⌋ : ℤ) : ℝ)| ≤ M := by
    rw [← Int.cast_abs]; exact_mod_cast (show |⌊θ⌋| ≤ (M : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have := Int.floor_le θ; have := Int.lt_floor_add_one θ
  push_cast; rw [abs_le]; constructor <;> linarith

variable {O}

lemma continuousAt_crd {u : Cov S} (hu : u ∈ O.mid) : ContinuousAt O.crd u := by
  obtain ⟨θ, t, ht, rfl⟩ := hu
  rw [ContinuousAt, crd_f ht, tendsto_def]
  intro W hW
  obtain ⟨V, hV, hVo, hθV⟩ := _root_.mem_nhds_iff.1 hW
  let V' : Set Plane := V ∩ {z | z.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4)}
  have ho := O.isOpen V' (hVo.inter (isOpen_Ioo.preimage continuous_snd)) fun z hz => mid_sub hz.2
  refine mem_of_superset (ho.mem_nhds ⟨(θ, t), ⟨hθV, ht⟩, rfl⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  change O.crd (O.f z.1 z.2) ∈ W
  rw [crd_f hz.2]; exact hV hz.1

/-- The real part of the field. -/
def xr (O : OSt S) (X : Cov S → ℝ) (θ₀ : ℝ) (u : Cov S) : ℝ :=
  lerp (wt (O.h u)) (X u) ((O.crd u).1 - θ₀)

lemma xr_out {X : Cov S → ℝ} {θ₀ : ℝ} {u : Cov S} (hu : u ∉ O.mid) : O.xr X θ₀ u = X u := by
  rw [xr, wt_out hu, lerp_zero]

lemma continuous_xr {X : Cov S → ℝ} (hX : Continuous X) (θ₀ : ℝ) : Continuous (O.xr X θ₀) := by
  have hh := O.hcont
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : u ∈ O.mid
  · have := continuousAt_crd hu
    unfold xr; fun_prop
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds u
  obtain ⟨M, hM⟩ := O.bdd_meet hK
  let g : Cov S → ℝ := fun v => max (-(M : ℝ)) (min M (O.crd v).1)
  have hg : ContinuousAt (fun v => lerp (wt (O.h v)) (X v) (g v - θ₀)) u := by
    have h0 : Tendsto (fun v => wt (O.h v) * ((g v - θ₀) - X v)) (𝓝 u) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun v => wt (O.h v) * (M + |θ₀| + |X v|)) (fun v => ?_) ?_
      · have hb : |g v| ≤ M := abs_le.2 ⟨le_max_left _ _, max_le (by simp) (min_le_left _ _)⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_mem _).1]
        refine mul_le_mul_of_nonneg_left ?_ (wt_mem _).1
        have := abs_sub (g v - θ₀) (X v); have := abs_sub (g v) θ₀; linarith
      · have : Continuous fun v => wt (O.h v) * (M + |θ₀| + |X v|) := by fun_prop
        simpa [wt_out hu] using this.tendsto u
    simp only [ContinuousAt, lerp, wt_out hu, zero_mul, add_zero]
    simpa using (hX.tendsto u).add h0
  refine hg.congr ?_
  filter_upwards [hKn] with v hv
  by_cases hm : v ∈ O.mid
  · obtain ⟨θ, t, ht, rfl⟩ := hm
    obtain ⟨a, b⟩ := abs_le.1 (hM θ t ht hv)
    simp only [xr, g, crd_f ht, min_eq_right b, max_eq_right a]
  · rw [xr_out hm, wt_out hm, lerp_zero]

end OSt


namespace OSt
variable (O : OSt S) (d : Bool) (T₀ : Tile R) (θ₀ t₁ : ℝ)

/-- The interpolated side of the transverse line. -/
def X (v : Cov S) : ℝ := itp R (fun w => sgn1 (xside d T₀ w)) v

/-- The imaginary part of the field. -/
def yr (u : Cov S) : ℝ := (O.h u - ramp t₁) / 2

/-- The field. -/
def fld (u : Cov S) : ℂ := ⟨O.xr (X d T₀) θ₀ u, O.yr t₁ u⟩

/-- The side of the cut through height `t₁`. -/
def sv (u : Cov S) : ℤ := ind (0 < O.yr t₁ u)

lemma continuous_fld : Continuous (O.fld d T₀ θ₀ t₁) := by
  have h1 := continuous_xr (O := O) (continuous_itp (R := R) fun w => sgn1 (xside d T₀ w)) θ₀
  have h2 : Continuous (O.yr t₁) := (O.hcont.sub continuous_const).div_const _
  exact continuous_cplx.comp (h1.prodMk h2)

variable {O d T₀ θ₀ t₁}

/-- Heights allowed for the zero. -/
def Ok (t₁ : ℝ) : Prop := t₁ ∈ Ioo (7 / 16 : ℝ) (9 / 16)

lemma Ok.mid {t : ℝ} (h : Ok t) : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [h.1], by linarith [h.2]⟩

lemma Ok.ramp {t : ℝ} (h : Ok t) : ramp t ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [ramp_mid (Ioo_subset_Icc_self h.mid)]; constructor <;> linarith [h.1, h.2]

lemma yr_f (h1 : Ok t₁) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    O.yr t₁ (O.f θ t) = t - t₁ := by
  rw [yr, O.on, ramp_mid ht, ramp_mid (Ioo_subset_Icc_self h1.mid)]; ring

lemma fld_f (h1 : Ok t₁) (θ : ℝ) {t : ℝ} (ht : Ok t) :
    O.fld d T₀ θ₀ t₁ (O.f θ t) = cplx (θ - θ₀, t - t₁) := by
  rw [fld, xr, O.on, wt_mid ht.ramp, lerp_one, crd_f ht.mid, yr_f h1 θ (Ioo_subset_Icc_self ht.mid)]
  rfl

lemma out_cases (h1 : Ok t₁) {u : Cov S} (hu : u ∉ O.mid) :
    (O.h u = 0 ∧ O.yr t₁ u < 0) ∨ (O.h u = 1 ∧ 0 < O.yr t₁ u) := by
  obtain ⟨a, b⟩ := h1.ramp
  rw [yr]; rcases h_out hu with h | h <;> rw [h]
  · left; exact ⟨rfl, by linarith⟩
  · right; exact ⟨rfl, by linarith⟩

lemma eq_of_fld (h1 : Ok t₁) {u : Cov S} (hu : O.fld d T₀ θ₀ t₁ u = 0) : u = O.f θ₀ t₁ := by
  have hx : O.xr (X d T₀) θ₀ u = 0 := congrArg Complex.re hu
  have hy : O.yr t₁ u = 0 := congrArg Complex.im hu
  by_cases hm : u ∈ O.mid
  · obtain ⟨θ, t, ht, rfl⟩ := hm
    rw [yr_f h1 θ (Ioo_subset_Icc_self ht), sub_eq_zero] at hy
    subst hy
    rw [xr, O.on, wt_mid h1.ramp, lerp_one, crd_f ht, sub_eq_zero] at hx
    rw [show θ = θ₀ from hx]
  · rcases out_cases h1 hm with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith

/-! ### Good tiles -/

lemma sgn1_sq (c : ℤ) : 0 < sgn1 c * sgn1 c := by unfold sgn1; split_ifs <;> norm_num

lemma sv_cases (u : Cov S) : O.sv t₁ u = 0 ∨ O.sv t₁ u = 1 := by unfold sv ind; split_ifs <;> simp

lemma sv_pos {u : Cov S} (hu : O.yr t₁ u ≠ 0) : 0 < sgn1 (O.sv t₁ u) * O.yr t₁ u := by
  unfold sv sgn1
  rcases hu.lt_or_gt with h | h
  · rw [ind_neg h.not_gt]; simpa using h
  · rw [ind_pos h]; simpa using h

lemma X_c (e : Bool) (T : Tile R) : X d T₀ (c00 T) = sgn1 (xside d T₀ (c00 T)) ∧
    X d T₀ (c10 e T) = sgn1 (xside d T₀ (c10 e T)) := by
  rw [c10_eq]; exact ⟨itp_c00 _ _, itp_c00 _ _⟩

/-- A tile missing the band. -/
lemma out_tile (h1 : Ok t₁) {T : Tile R} (hT : ∀ u ∈ tsq T, u ∉ O.mid) :
    ∀ u ∈ tsq T, O.h u = O.h (c00 T) ∧ O.yr t₁ u ≠ 0 := by
  have hc : ∀ u ∈ tsq T, O.h u = O.h (c00 T) := fun u hu => by
    have hne : ∀ v ∈ tsq T, O.h v ≠ 1 / 2 := fun v hv => by
      rcases h_out (hT v hv) with h | h <;> rw [h] <;> norm_num
    have := up1_tsq O.hcont hne hu (c00_mem T)
    rcases h_out (hT u hu) with a | a <;> rcases h_out (hT _ (c00_mem T)) with b | b <;>
      rw [a, b] at this ⊢ <;> norm_num [up1] at this
  refine fun u hu => ⟨hc u hu, ?_⟩
  rcases out_cases h1 (hT u hu) with ⟨-, h⟩ | ⟨-, h⟩; exacts [h.ne, h.ne']

lemma good_out (h1 : Ok t₁) {T : Tile R} (hT : ∀ u ∈ tsq T, u ∉ O.mid) (e : Bool) :
    GoodE d T₀ (O.sv t₁) (O.fld d T₀ θ₀ t₁) e T := by
  have H := out_tile h1 hT
  have hy : ∀ u ∈ tsq T, O.yr t₁ u = O.yr t₁ (c00 T) := fun u hu => by rw [yr, yr, (H u hu).1]
  refine ⟨?_, ?_, .inr ⟨by rw [sv, sv, hy _ (c10_mem e T)], fun t _ => ?_⟩⟩
  · change 0 < _ * O.xr _ _ _
    rw [xr_out (hT _ (c00_mem T)), (X_c e T).1]; exact sgn1_sq _
  · change 0 < _ * O.xr _ _ _
    rw [xr_out (hT _ (c10_mem e T)), (X_c e T).2]; exact sgn1_sq _
  · change 0 < _ * O.yr t₁ (ept e T t)
    rw [hy _ (show ept e T t ∈ tsq T from mem_tsq T _)]; exact sv_pos (H _ (c00_mem T)).2

/-- A tile on one side of both the transverse line and the zero. -/
lemma good_side {T : Tile R} {c : ℤ} (hc : ∀ v ∈ crn T, xside d T₀ v = c)
    (hθ : ∀ θ, ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), O.f θ t ∈ tsq T → 0 < sgn1 c * (θ - θ₀)) (e : Bool) :
    GoodE d T₀ (O.sv t₁) (O.fld d T₀ θ₀ t₁) e T := by
  have H : ∀ u ∈ tsq T, 0 < sgn1 c * (O.fld d T₀ θ₀ t₁ u).re := fun u hu => by
    change 0 < _ * O.xr _ _ _
    have hX : X d T₀ u = sgn1 c := itp_const (fun v hv => by rw [hc v hv]) hu
    by_cases hm : u ∈ O.mid
    · obtain ⟨θ, t, ht, rfl⟩ := hm
      have := hθ θ t ht hu
      rw [xr, hX, crd_f ht]
      obtain ⟨w0, w1⟩ := wt_mem (O.h (O.f θ t))
      have := sgn1_sq c
      rw [show sgn1 c * lerp (wt (O.h (O.f θ t))) (sgn1 c) (θ - θ₀) =
        (1 - wt (O.h (O.f θ t))) * (sgn1 c * sgn1 c) + wt (O.h (O.f θ t)) * (sgn1 c * (θ - θ₀)) by
          unfold lerp; ring]
      rcases w1.eq_or_lt with h | h
      · rw [h]; simpa using ‹0 < sgn1 c * (θ - θ₀)›
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (sgn1_sq c))
          (mul_nonneg w0 ‹0 < sgn1 c * (θ - θ₀)›.le)
    · rw [xr_out hm, hX]; exact sgn1_sq c
  rw [GoodE, hc _ (c00_crn T), hc _ (c10_crn e T)]
  refine ⟨H _ (c00_mem T), H _ (c10_mem e T), .inl ⟨?_, fun t _ => H _ (mem_tsq T _)⟩⟩
  rw [← cob_xside, cob, hc _ (c00_crn T), hc _ (c10_crn e T), sub_self]

end OSt


lemma crn_smul (δ : Deck S) {T : Tile R} {v : Cov S} (hv : v ∈ crn (T.smul δ)) :
    ∃ w ∈ crn T, δ • w = v := by
  simp only [crn, Finset.mem_insert, Finset.mem_singleton, smul_f] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩

namespace OSt
variable {O : OSt S} {d : Bool} {T₀ : Tile R} {θ₀ t₁ : ℝ}

lemma meet_pc {T : Tile R} {θ t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) (h : O.f θ t ∈ tsq T) :
    ∃ U ∈ tilesIn R (O.isCompact_pc 0 1), U.smul (O.γ ^ ⌊θ⌋) = T := by
  obtain ⟨e, hf⟩ := O.f_floor θ t
  refine ⟨T.smul (O.γ ^ (-⌊θ⌋)), (mem_tilesIn _).2 ⟨_, ?_, O.mem_pc hf ht⟩, ?_⟩
  · rw [tsq_smul]; exact ⟨_, h, by simp only; rw [e, ← mul_smul, ← zpow_add]; simp⟩
  · rw [smul_smul', ← zpow_add]; simp [smul_one']

/-- The spread of the strip coordinate over one tile is bounded. -/
lemma spread : ∃ K : ℕ, ∀ (T : Tile R) θ t θ' t', t ∈ Ioo (1 / 4 : ℝ) (3 / 4) →
    t' ∈ Ioo (1 / 4 : ℝ) (3 / 4) → O.f θ t ∈ tsq T → O.f θ' t' ∈ tsq T → |θ' - θ| ≤ K := by
  obtain ⟨M, hM⟩ := O.bdd_meet (isCompact_tsqs (tilesIn R (O.isCompact_pc 0 1)))
  refine ⟨M + 1, fun T θ t θ' t' ht ht' h h' => ?_⟩
  obtain ⟨U, hU, rfl⟩ := meet_pc ht h
  rw [tsq_smul] at h'
  obtain ⟨w, hw, e⟩ := h'
  have : O.f (θ' + (-⌊θ⌋ : ℤ)) t' = w := by
    rw [O.add_int, ← e, ← mul_smul, ← zpow_add]; simp
  obtain ⟨a, b⟩ := abs_le.1 (hM _ t' ht' (this ▸ mem_biUnion hU hw))
  push_cast at a b ⊢
  have := Int.floor_le θ; have := Int.lt_floor_add_one θ
  rw [abs_le]; constructor <;> linarith

/-- Off finitely many tiles all edges are good. -/
lemma exists_bad (hγ : O.γ = adv d T₀) (h1 : Ok t₁) :
    ∃ F : Finset (Tile R), ∀ e, ∀ T ∉ F, GoodE d T₀ (O.sv t₁) (O.fld d T₀ θ₀ t₁) e T := by
  obtain ⟨K, hK⟩ := spread (R := R) (O := O)
  let F₀ := tilesIn R (O.isCompact_pc 0 1)
  have hlim : ∀ᶠ N : ℕ in atTop, ∀ U ∈ F₀, ∀ w ∈ crn U,
      xside d T₀ (adv d T₀ ^ (N : ℤ) • w) = 1 ∧ xside d T₀ (adv d T₀ ^ (-(N : ℤ)) • w) = 0 :=
    ev_all F₀ fun U _ => ev_all _ fun w hw => by
      obtain ⟨V, rfl⟩ := crn_isV hw
      exact (xside_lim V).1.and (xside_lim V).2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlim
  obtain ⟨N, hN⟩ := exists_nat_ge (max (N₀ : ℝ) (|θ₀| + K + 1))
  have hN1 : N₀ ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hN2 : |θ₀| + K + 1 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨b1, b2⟩ := abs_le.1 (le_refl |θ₀|)
  refine ⟨tilesIn R (O.isCompact_pc (-N) N), fun e T hT => ?_⟩
  by_cases hm : ∃ u ∈ tsq T, u ∈ O.mid
  swap
  · push Not at hm; exact good_out h1 hm e
  obtain ⟨_, hu, θ, t, ht, rfl⟩ := hm
  have hout : θ < -N ∨ N < θ := by
    by_contra hc; push Not at hc
    exact hT ((mem_tilesIn _).2 ⟨_, hu, O.mem_pc hc ht⟩)
  obtain ⟨U, hU, rfl⟩ := meet_pc ht hu
  have f1 := Int.floor_le θ; have f2 := Int.lt_floor_add_one θ
  rcases hout with hout | hout
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -⌊θ⌋ by
      have : (⌊θ⌋ : ℝ) < -N := by linarith
      have : ⌊θ⌋ < -(N : ℤ) := by exact_mod_cast this
      omega)
    have hn' : N ≤ n := by
      have : (⌊θ⌋ : ℝ) < -N := by linarith
      have : ⌊θ⌋ < -(N : ℤ) := by exact_mod_cast this
      omega
    refine good_side (c := 0) (fun v hv => ?_) (fun θ' t' ht' h' => ?_) e
    · obtain ⟨w, hw, rfl⟩ := crn_smul _ hv
      rw [hγ, show ⌊θ⌋ = -(n : ℤ) by omega]; exact (hN₀ n (hN1.trans hn') U hU w hw).2
    · have := (abs_le.1 (hK _ θ t θ' t' ht ht' hu h')).2
      simp only [sgn1]; norm_num; linarith
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊θ⌋ from Int.floor_nonneg.2 (by
      linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    have hn' : N ≤ n := by
      have : (N : ℤ) ≤ ⌊θ⌋ := Int.le_floor.2 (by exact_mod_cast hout.le)
      omega
    refine good_side (c := 1) (fun v hv => ?_) (fun θ' t' ht' h' => ?_) e
    · obtain ⟨w, hw, rfl⟩ := crn_smul _ hv
      rw [hγ, hn]; exact (hN₀ n (hN1.trans hn') U hU w hw).1
    · have := (abs_le.1 (hK _ θ t θ' t' ht ht' hu h')).1
      simp only [sgn1]; norm_num; linarith

end OSt


/-! ### Interior points of tiles -/

lemma same_of_open {T U : Tile R} {p q : Plane} (hp : p ∈ openSq) (hq : q ∈ unitSq)
    (h : T.f p = U.f q) : (U = T ∧ q = p) ∨ (U = T.turn ∧ q = turnPt p) := by
  rcases eq_of_P_eq_open (R := R) false hp hq
    (show R.pt T.x p = R.pt U.x q by rw [← T.proj' (sq_sub hp), ← U.proj' hq, h]) with
    ⟨e1, e2⟩ | ⟨e1, e2⟩
  · subst e2; exact .inl ⟨Tile.ext' e1 h.symm, rfl⟩
  · subst e2; exact .inr ⟨Tile.ext' e1 (by rw [← h]; simp), rfl⟩

lemma not_open_ept (e : Bool) (u : ℝ) : sw e (u, 0) ∉ openSq := fun h =>
  lt_irrefl (0 : ℝ) (sw_mem'.1 h).2.1

/-- Every nonempty open set contains an interior point of a tile. -/
lemma exists_open_mem {W : Set (Cov S)} (hW : IsOpen W) {u : Cov S} (hu : u ∈ W) :
    ∃ T : Tile R, T.x.2 = false ∧ ∃ p ∈ openSq, T.f p ∈ W := by
  obtain ⟨T, hT, p, hp, rfl⟩ := exists_base_mem (R := R) u
  have hc : Continuous fun r => T.f (mix r p (1 / 2, 1 / 2)) := by fun_prop
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), T.f (mix r p (1 / 2, 1 / 2)) ∈ W :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (by simpa [mix_zero] using hW.mem_nhds hu))
  obtain ⟨r, hr, hr0, hr1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have key : ∀ a ∈ Icc (0 : ℝ) 1, lerp r a (1 / 2) ∈ Ioo (0 : ℝ) 1 := fun a ha => by
    unfold lerp; constructor <;> nlinarith [ha.1, ha.2]
  exact ⟨T, hT, _, ⟨key _ hp.1, key _ hp.2⟩, hr⟩

namespace OSt
variable {O : OSt S} {d : Bool} {T₀ : Tile R} {θ₀ t₁ : ℝ}

lemma exists_zero : ∃ (θ₀ t₁ : ℝ) (T : Tile R) (p : Plane), Ok t₁ ∧ T.x.2 = false ∧ p ∈ openSq ∧
    T.f p = O.f θ₀ t₁ := by
  have ho := O.isOpen {z | Ok z.2} (isOpen_Ioo.preimage continuous_snd) fun z hz => mid_sub (Ok.mid hz)
  obtain ⟨T, hT, p, hp, z, hz, e⟩ := exists_open_mem (R := R) ho
    ⟨(0, 1 / 2), (show Ok (1 / 2) by constructor <;> norm_num), rfl⟩
  exact ⟨z.1, z.2, T, p, hz, hT, hp, e.symm⟩

/-- **The change of the cut** of an oriented strip, given that the field winds once around the
tile containing its zero. -/
theorem chg_one (hγ : O.γ = adv d T₀) (h1 : Ok t₁) {T : Tile R} {p : Plane} (hp : p ∈ openSq)
    (hTp : T.f p = O.f θ₀ t₁) (hw : Wind (fun s => O.fld d T₀ θ₀ t₁ (T.f (bl s))) 1) :
    Chg d T₀ (smp O.h) (eps d) := by
  have hc := O.continuous_fld d T₀ θ₀ t₁
  have hZ : EdNZ R (O.fld d T₀ θ₀ t₁) := fun e U s hs h0 => by
    have := (eq_of_fld h1 h0).trans hTp.symm
    rcases same_of_open hp (sw_mem.2 ⟨hs, mem01⟩) this.symm with ⟨-, e2⟩ | ⟨-, e2⟩
    · exact not_open_ept e s (e2 ▸ hp)
    · exact not_open_ept e s (e2 ▸ ⟨one_sub_mem' hp.1, one_sub_mem' hp.2⟩)
  have hbd : ∀ U, bd (xw d T₀ (O.fld d T₀ θ₀ t₁)) U = ind (Same U T) := fun U => by
    by_cases hU : Same U T
    · rw [ind_pos hU]
      have : bd (xw d T₀ (O.fld d T₀ θ₀ t₁)) T = 1 := (wind_wc hZ hc _ T).unique hw
      rcases hU with rfl | rfl
      exacts [this, (bd_turn _ _).trans this]
    · rw [ind_neg hU]
      refine (wind_wc hZ hc _ U).unique (wind_bl_zero (f := fun q => O.fld d T₀ θ₀ t₁ (U.f q))
        (hc.comp U.cont) fun q hq h0 => hU ?_)
      rcases same_of_open hp hq ((eq_of_fld h1 h0).trans hTp.symm).symm with ⟨e, -⟩ | ⟨e, -⟩
      exacts [.inl e, .inr e]
  obtain ⟨F, hF⟩ := exists_bad (θ₀ := θ₀) hγ h1
  obtain ⟨M, hM⟩ := finite_go_orb (d := d) (T₀ := T₀) (tilesIn R (O.isCompact_pc 0 1))
  have hsv : ∀ k : ℤ, (M ≤ k ∨ k < -M) → ∀ u ∈ tsq (go (!d) k T₀),
      O.sv t₁ u = smp O.h (go (!d) k T₀) := fun k hk u hu => by
    have hout : ∀ u ∈ tsq (go (!d) k T₀), u ∉ O.mid := by
      rintro _ hu ⟨θ, t, ht, rfl⟩
      obtain ⟨U, hU, e⟩ := meet_pc ht hu
      exact hM k hk U hU _ (.inl (hγ ▸ e))
    have H := out_tile h1 hout
    rw [smp, (H _ (ctr_mem _)).1, ← (H u hu).1]
    rcases out_cases h1 (hout u hu) with ⟨a, b⟩ | ⟨a, b⟩
    · rw [sv, ind_neg b.not_gt, a]; norm_num [up1]
    · rw [sv, ind_pos b, a]; norm_num [up1]
  have far : ∀ k : ℤ, (M ≤ k ∨ k < -M) →
      rung d T₀ (O.sv t₁) k = smp O.h (go (!d) k T₀) := fun k hk => by
    rw [rung, hsv k hk _ (c00_mem _), hsv k hk _ (c10_mem _ _)]
    unfold smp; rcases up1_cases (O.h (ctr (go (!d) k T₀))) with a | a <;> rw [a] <;> rfl
  have hM' : ∀ k : ℤ, ((M + 1 : ℕ) ≤ k ∨ k < -(M + 1 : ℕ)) →
      rung d T₀ (O.sv t₁) (k + 1) = rung d T₀ (O.sv t₁) k := fun k hk => by
    push_cast at hk
    rw [far k (by omega), far (k + 1) (by omega), ← hsv (k + 1) (by omega) _ (c00_mem _)]
    refine hsv k (by omega) _ ?_
    rw [go_succ, ← c01_eq, ← c10_not]; exact c10_mem _ _
  filter_upwards [chg_of_wind hc hZ sv_cases F hF hbd (M + 1) hM', eventually_ge_atTop (M + 1)]
    with N e hN
  rw [← far N (.inl (by omega)), ← far (-N) (.inr (by omega))]
  exact e

end OSt

end
end Fried.NormalForm
