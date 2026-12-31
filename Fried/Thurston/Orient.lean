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

public import Fried.Thurston.Degree

/-! Calculus of orientation preservation for continuous injective maps of plane domains. -/

@[expose] public section

namespace Fried.Thurston

open Set Filter Topology Complex Metric

def cplx (p : Plane) : ℂ := ⟨p.1, p.2⟩

@[simp] theorem ofC_cplx (p : Plane) : ofC (cplx p) = p := rfl
@[simp] theorem cplx_ofC (z : ℂ) : cplx (ofC z) = z := rfl
@[simp] theorem ofC_add (z w : ℂ) : ofC (z + w) = ofC z + ofC w := rfl
@[simp] theorem ofC_sub (z w : ℂ) : ofC (z - w) = ofC z - ofC w := rfl
@[simp] theorem cplx_add (z w : Plane) : cplx (z + w) = cplx z + cplx w := rfl
@[simp] theorem cplx_sub (z w : Plane) : cplx (z - w) = cplx z - cplx w := rfl
@[simp] theorem cplx_zero : cplx 0 = 0 := rfl
@[simp] theorem ofC_zero : ofC 0 = 0 := rfl
theorem cplx_eq_zero {p : Plane} : cplx p = 0 ↔ p = 0 :=
  ⟨fun h => congrArg ofC h, fun h => h ▸ rfl⟩
theorem ofC_eq_zero {z : ℂ} : ofC z = 0 ↔ z = 0 :=
  ⟨fun h => congrArg cplx h, fun h => h ▸ rfl⟩

theorem continuous_cplx : Continuous cplx := equivRealProdCLM.symm.continuous
theorem continuous_ofC : Continuous ofC := equivRealProdCLM.continuous

/-- A plane map read in `ℂ`. -/
def cx (g : Plane → Plane) (z : ℂ) : ℂ := cplx (g (ofC z))

theorem norm_sq_eq (p : Plane) : ‖cplx p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]; simp [cplx]; ring

theorem circ_eq (r t : ℝ) (hr : 0 < r) : circ (Real.log r) 1 t = cplx (r • unitLoop t) := by
  apply Complex.ext
  · simp [circ, tau, cplx, unitLoop, exp_re, Real.exp_log hr]; left; ring_nf
  · simp [circ, tau, cplx, unitLoop, exp_im, Real.exp_log hr]; left; ring_nf

theorem wind_of_windsOnce {γ : ℝ → Plane} (h : WindsOnce γ) : Wind (fun t => cplx (γ t)) 1 := by
  obtain ⟨H, c1, c2, c3, c4, c5⟩ := h
  have hom : LoopHom (circ 0 1) (fun t => cplx (γ t)) :=
    ⟨fun st => cplx (H st), continuous_cplx.comp_continuousOn c1,
      fun s hs t ht => cplx_eq_zero.not.2 (c2 s hs t ht), fun s hs => by simp only [c3 s hs],
      fun t ht => by
        simp only [c4 t ht]
        have := circ_eq 1 t one_pos
        simpa using this.symm,
      fun t ht => by simp only [c5 t ht]⟩
  exact hom.wind (wind_circ 0 1)

theorem windsOnce_of_wind {γ : ℝ → Plane} (h : Wind (fun t => cplx (γ t)) 1) : WindsOnce γ := by
  obtain ⟨H, c1, c2, c3, c4, c5⟩ := loopHom_of_wind (wind_circ 0 1) h
  refine ⟨fun st => ofC (H st), continuous_ofC.comp_continuousOn c1,
    fun s hs t ht => ofC_eq_zero.not.2 (c2 s hs t ht), fun s hs => by simp only [c3 s hs],
    fun t ht => ?_, fun t ht => by simp only [c5 t ht, ofC_cplx]⟩
  simp only [c4 t ht]
  have := circ_eq 1 t one_pos
  rw [Real.log_one, one_smul] at this
  rw [this, ofC_cplx]

/-- `g` is continuous and injective on `U`. -/
structure LocEmb (g : Plane → Plane) (U : Set Plane) : Prop where
  cont : ContinuousOn g U
  inj : InjOn g U

/-- `g` has local degree `d` at `p` inside `U`. -/
def LocDeg (g : Plane → Plane) (U : Set Plane) (p : Plane) (d : ℤ) : Prop :=
  ∃ a : ℝ, (∀ z ∈ closedBall (cplx p) (Real.exp a), ofC z ∈ U) ∧ Deg (cx g) (cplx p) a d

variable {g h : Plane → Plane} {U V : Set Plane} {p : Plane} {d d' : ℤ}

theorem LocEmb.emb (E : LocEmb g U) {c : ℂ} {a : ℝ}
    (hU : ∀ z ∈ closedBall c (Real.exp a), ofC z ∈ U) : Emb (cx g) c a :=
  ⟨continuous_cplx.comp_continuousOn (E.cont.comp continuous_ofC.continuousOn hU),
    fun _ hx _ hy e => congrArg cplx (E.inj (hU _ hx) (hU _ hy) (congrArg ofC e))⟩

theorem exists_log_disc {c : ℂ} {W : Set ℂ} (hW : W ∈ 𝓝 c) :
    ∃ a : ℝ, closedBall c (Real.exp a) ⊆ W := by
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.1 hW
  exact ⟨Real.log ε, by rwa [Real.exp_log hε]⟩

theorem pre_ofC_nhds (hU : U ∈ 𝓝 p) : ofC ⁻¹' U ∈ 𝓝 (cplx p) :=
  continuous_ofC.continuousAt.preimage_mem_nhds hU

theorem LocEmb.exists_deg (E : LocEmb g U) (hU : U ∈ 𝓝 p) : ∃ d, LocDeg g U p d := by
  obtain ⟨a, ha⟩ := exists_log_disc (pre_ofC_nhds hU)
  obtain ⟨d, hd⟩ := (E.emb ha).exists_deg
  exact ⟨d, a, ha, hd⟩

theorem disc_iff {r : ℝ} (hr : 0 < r) {c z : ℂ} :
    z ∈ closedBall c (Real.exp (Real.log r)) ↔ (ofC (z - c)).1 ^ 2 + (ofC (z - c)).2 ^ 2 ≤ r ^ 2 := by
  rw [Real.exp_log hr, mem_closedBall, dist_eq_norm, ← norm_sq_eq, cplx_ofC,
    sq_le_sq₀ (norm_nonneg _) hr.le]

theorem locDeg_of_orient (h : OrientationPreservingAt g U p) : LocDeg g U p 1 := by
  obtain ⟨r, hr, hd, hw⟩ := h
  refine ⟨Real.log r, fun z hz => by simpa using hd _ ((disc_iff hr).1 hz), ?_⟩
  exact (wind_of_windsOnce hw).congr fun t _ => by simp [cx, circ_eq r t hr]

theorem LocDeg.orient (h : LocDeg g U p 1) : OrientationPreservingAt g U p := by
  obtain ⟨a, ha, hd⟩ := h
  have hr := Real.exp_pos a
  refine ⟨Real.exp a, hr, fun v hv => ?_, windsOnce_of_wind (Wind.congr hd fun t _ => ?_)⟩
  · have := ha (cplx p + cplx v) (by
      have := (disc_iff hr (c := cplx p) (z := cplx p + cplx v)).2 (by simpa using hv)
      rwa [Real.log_exp] at this)
    simpa using this
  · have := circ_eq _ t hr
    rw [Real.log_exp] at this
    simp [cx, this]

theorem LocDeg.unique (E : LocEmb g U) (h : LocDeg g U p d) (h' : LocDeg g U p d') : d = d' := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨b, hb, hd'⟩ := h'
  exact Wind.unique ((E.emb ha).deg_mono hd (min_le_left a b))
    ((E.emb hb).deg_mono hd' (min_le_right a b))

/-- Shrink the disc of a local degree into any neighborhood. -/
theorem LocDeg.shrink (E : LocEmb g U) (h : LocDeg g U p d) {W : Set Plane} (hW : W ∈ 𝓝 p) :
    ∃ a : ℝ, (∀ z ∈ closedBall (cplx p) (Real.exp a), ofC z ∈ U ∧ ofC z ∈ W) ∧
      Deg (cx g) (cplx p) a d := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨b, hb⟩ := exists_log_disc (pre_ofC_nhds hW)
  have s1 := closedBall_subset_closedBall (x := cplx p) (Real.exp_le_exp.2 (min_le_left a b))
  have s2 := closedBall_subset_closedBall (x := cplx p) (Real.exp_le_exp.2 (min_le_right a b))
  exact ⟨min a b, fun z hz => ⟨ha z (s1 hz), hb (s2 hz)⟩,
    (E.emb ha).deg_mono hd (min_le_left a b)⟩

theorem LocDeg.restrict (E : LocEmb g U) (h : LocDeg g U p d) (hV : V ∈ 𝓝 p) : LocDeg g V p d := by
  obtain ⟨a, ha, hd⟩ := h.shrink E hV
  exact ⟨a, fun z hz => (ha z hz).2, hd⟩

theorem LocDeg.mono (h : LocDeg g U p d) (hUV : U ⊆ V) : LocDeg g V p d := by
  obtain ⟨a, ha, hd⟩ := h
  exact ⟨a, fun z hz => hUV (ha z hz), hd⟩

theorem LocDeg.congr (E : LocEmb g U) (hd : LocDeg g U p d) (e : h =ᶠ[𝓝 p] g) : LocDeg h U p d := by
  obtain ⟨a, ha, hd⟩ := hd.shrink E e
  exact ⟨a, fun z hz => (ha z hz).1, hd.congr fun z hz => congrArg cplx (ha z hz).2⟩

theorem LocDeg.comp (E : LocEmb g U) (F : LocEmb h V) (hd : LocDeg g U p d)
    (hd' : LocDeg h V (g p) d') (hU : U ∈ 𝓝 p) : LocDeg (fun q => h (g q)) U p (d * d') := by
  obtain ⟨b, hb, hd'⟩ := hd'
  have hW : g ⁻¹' (cplx ⁻¹' closedBall (cplx (g p)) (Real.exp b)) ∈ 𝓝 p :=
    (E.cont.continuousAt hU).preimage_mem_nhds (continuous_cplx.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds _ (Real.exp_pos b)))
  obtain ⟨a, ha, hd⟩ := hd.shrink E hW
  have hc : Deg (fun z => cx h (cx g z)) (cplx p) a (d * d') :=
    Deg.comp (g := cx g) (h := cx h) (p := cplx p) (a := a) (F.emb hb) (fun z hz => (ha z hz).2) hd hd'
  exact ⟨a, fun z hz => (ha z hz).1, hc⟩

theorem locDeg_id (hU : U ∈ 𝓝 p) : LocDeg id U p 1 := by
  obtain ⟨a, ha⟩ := exists_log_disc (pre_ofC_nhds hU)
  exact ⟨a, ha, deg_id _ _⟩

/-- The inverse of a map of degree one has degree one. -/
theorem LocDeg.inv (E : LocEmb g U) (F : LocEmb h V) (hd : LocDeg g U p 1) (hU : U ∈ 𝓝 p)
    (hV : V ∈ 𝓝 (g p)) (hinv : (fun q => h (g q)) =ᶠ[𝓝 p] id) : LocDeg h V (g p) 1 := by
  obtain ⟨d', hd'⟩ := F.exists_deg hV
  obtain ⟨b, hb, hdb⟩ := hd'
  have hW : {q | g q ∈ cplx ⁻¹' closedBall (cplx (g p)) (Real.exp b) ∧ h (g q) = q} ∈ 𝓝 p :=
    inter_mem ((E.cont.continuousAt hU).preimage_mem_nhds
      (continuous_cplx.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ (Real.exp_pos b)))) hinv
  obtain ⟨a, ha, hda⟩ := hd.shrink E hW
  have hc := Deg.comp (F.emb hb) (fun z hz => (ha z hz).2.1) hda hdb
  have := Wind.unique (hc.congr (g' := id) fun z hz => (congrArg cplx (ha z hz).2.2).symm)
    (deg_id _ _)
  rw [one_mul] at this
  exact ⟨b, hb, this ▸ hdb⟩

/-- The local degree is locally constant. -/
theorem LocDeg.eventually (E : LocEmb g U) (hd : LocDeg g U p d) :
    ∀ᶠ q in 𝓝 p, LocDeg g U q d := by
  obtain ⟨a, ha, hd⟩ := hd
  have hb : Real.exp (a - 1) < Real.exp a := Real.exp_lt_exp.2 (by linarith)
  have hpos : 0 < Real.exp a - Real.exp (a - 1) := sub_pos.2 hb
  filter_upwards [continuous_cplx.continuousAt.preimage_mem_nhds (ball_mem_nhds (cplx p) hpos)]
    with q hq
  have hq' : ‖cplx q - cplx p‖ + Real.exp (a - 1) ≤ Real.exp a := by
    have : dist (cplx q) (cplx p) < Real.exp a - Real.exp (a - 1) := hq
    rw [dist_eq_norm] at this; linarith
  exact ⟨a - 1, fun z hz => ha z (closedBall_subset_closedBall'
    (by rw [dist_eq_norm]; linarith) hz), ((E.emb ha).deg_shift hd hq').2⟩

/-- Propagation of the local degree along a preconnected set. -/
theorem LocDeg.propagate (E : LocEmb g U) (hU : IsOpen U) {W : Set Plane}
    (hW : IsPreconnected W) (hWU : W ⊆ U) (hp : p ∈ W) (hd : LocDeg g U p d) :
    ∀ q ∈ W, LocDeg g U q d := by
  have h1 : IsOpen {q | LocDeg g U q d} := isOpen_iff_mem_nhds.2 fun q hq => LocDeg.eventually E hq
  have h2 : IsOpen {q | ∃ d', d' ≠ d ∧ LocDeg g U q d'} := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨d', hne, hq⟩ := hq
    exact (hq.eventually E).mono fun _ h => ⟨d', hne, h⟩
  refine hW.subset_left_of_subset_union h1 h2 ?_ ?_ ⟨p, hp, hd⟩
  · exact disjoint_left.2 fun q hq ⟨d', hne, hq'⟩ => hne (LocDeg.unique E hq' hq)
  · intro q hq
    obtain ⟨d', hd'⟩ := E.exists_deg (hU.mem_nhds (hWU hq))
    by_cases e : d' = d
    · exact Or.inl (e ▸ hd')
    · exact Or.inr ⟨d', e, hd'⟩

/-! ### Linear maps -/

/-- If no point of a loop is sent to a negative multiple of itself, the winding is kept. -/
theorem wind_of_pos {γ γ' : ℝ → ℂ} {n : ℤ} (hw : Wind γ n) (h : IsLoop γ) (h' : IsLoop γ')
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t * (starRingEnd ℂ) (γ' t)).re) : Wind γ' n := by
  refine LoopHom.wind ⟨fun st => ((1 - st.1 : ℝ) : ℂ) * γ st.2 + (st.1 : ℂ) * γ' st.2,
    ?_, ?_, fun s _ => by simp only [h.closed, h'.closed], fun t _ => by simp,
    fun t _ => by simp⟩ hw
  · exact ((by fun_prop : Continuous fun st : ℝ × ℝ => ((1 - st.1 : ℝ) : ℂ)).continuousOn.mul
      (h.cont.comp continuousOn_snd fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hst.2)).add
      ((continuous_ofReal.comp continuous_fst).continuousOn.mul
      (h'.cont.comp continuousOn_snd fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hst.2))
  · rintro s ⟨hs0, hs1⟩ t ht e
    have hp := hpos t ht
    have hn : 0 < normSq (γ' t) := normSq_pos.2 (h'.ne t ht)
    have := congrArg (fun z => (z * (starRingEnd ℂ) (γ' t)).re) e
    simp only [add_mul, mul_assoc, mul_conj, add_re, re_ofReal_mul, ofReal_re, zero_mul,
      zero_re] at this
    rcases hs1.eq_or_lt with rfl | hlt
    · exact h'.ne t ht (by simpa using e)
    · nlinarith [mul_pos (sub_pos.2 hlt) hp, mul_nonneg hs0 hn.le]

theorem act_inj {M : Mat2} (hM : M.det ≠ 0) : Function.Injective (act M) := by
  intro x y e
  have : ∀ z, act M⁻¹ (act M z) = z := fun z => by
    rw [← act_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hM), act_one]
  rw [← this x, e, this]

theorem locEmb_act {M : Mat2} (hM : M.det ≠ 0) (U : Set Plane) : LocEmb (act M) U :=
  ⟨(continuous_act M).continuousOn, (act_inj hM).injOn⟩

theorem locDeg_act_of_wind {M : Mat2} (hw : Wind (fun t => cx (act M) (circ 0 1 t)) 1)
    (hU : U ∈ 𝓝 p) : LocDeg (act M) U p 1 := by
  obtain ⟨a, ha⟩ := exists_log_disc (pre_ofC_nhds hU)
  refine ⟨a, ha, ?_⟩
  -- scale invariance
  obtain ⟨ℓ, h1, h2, h3⟩ := hw
  refine ⟨fun t => (a : ℂ) + ℓ t, continuous_const.add h1, fun t ht => ?_, by
    simp only [h3]; ring⟩
  have : circ a 1 t = (Real.exp a : ℂ) * circ 0 1 t := by simp [circ, Complex.exp_add]
  have sm : ∀ (r : ℝ) (z : ℂ), cx (act M) ((r : ℂ) * z) = r * cx (act M) z := fun r z => by
    apply Complex.ext <;> simp [cx, act, ofC, cplx] <;> ring
  have ad : ∀ z w, cx (act M) (z + w) - cx (act M) z = cx (act M) w := fun z w => by
    simp [cx, ← cplx_sub, ← act_sub]
  show cexp _ = cx (act M) _ - cx (act M) _
  rw [Complex.exp_add, h2 t ht, this, ad, sm, ← ofReal_exp]

theorem wind_act_pos {M : Mat2} (hM : ∀ z : ℂ, z ≠ 0 → 0 < (z * (starRingEnd ℂ) (cx (act M) z)).re) :
    Wind (fun t => cx (act M) (circ 0 1 t)) 1 := by
  refine wind_of_pos (wind_circ 0 1) (isLoop_circ 0 1) ⟨?_, fun t _ e => ?_, by
    simp only [circ_closed]⟩ fun t _ => hM _ (circ_ne 0 1 t)
  · exact (continuous_cplx.comp ((continuous_act M).comp (continuous_ofC.comp
      (continuous_circ 0 1)))).continuousOn
  · have := hM _ (circ_ne 0 1 t); simp [e] at this

theorem wind_act_mul {M N : Mat2} (hM : M.det ≠ 0) (hN : N.det ≠ 0)
    (wM : Wind (fun t => cx (act M) (circ 0 1 t)) 1)
    (wN : Wind (fun t => cx (act N) (circ 0 1 t)) 1) :
    Wind (fun t => cx (act (M * N)) (circ 0 1 t)) 1 := by
  have EN : Emb (cx (act N)) 0 0 := (locEmb_act hN univ).emb fun _ _ => trivial
  have EM : Emb (cx (act M)) 0 0 := (locEmb_act hM univ).emb fun _ _ => trivial
  have z0 : ∀ K, cx (act K) 0 = 0 := fun K => by simp [cx, act_zero]
  have dN : Deg (cx (act N)) 0 0 1 := wN.congr fun t _ => by simp [z0]
  have dM : Deg (cx (act M)) 0 0 1 := wM.congr fun t _ => by simp [z0]
  -- rescale `N` into the unit disc
  set K : ℝ := |N 0 0| + |N 0 1| + |N 1 0| + |N 1 1| + 1
  have hK : 0 < K := by positivity
  let γ : ℝ → ℂ := fun t => ((1 / K : ℝ) : ℂ) * cx (act N) (circ 0 1 t)
  have wγ : Wind γ 1 := by
    obtain ⟨ℓ, h1, h2, h3⟩ := wN
    refine ⟨fun t => (Real.log (1 / K) : ℂ) + ℓ t, continuous_const.add h1, fun t ht => ?_, by
      simp only [h3]; ring⟩
    simp only [γ]
    rw [Complex.exp_add, h2 t ht, ← ofReal_exp, Real.exp_log (by positivity)]
  have bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ Real.exp 0 := by
    intro t _
    have hz : ‖circ 0 1 t‖ = 1 := by simp [norm_circ]
    have r1 : |(circ 0 1 t).re| ≤ 1 := hz ▸ abs_re_le_norm _
    have r2 : |(circ 0 1 t).im| ≤ 1 := hz ▸ abs_im_le_norm _
    have lin : ∀ a b : ℝ, |a * (circ 0 1 t).re + b * (circ 0 1 t).im| ≤ |a| + |b| := fun a b =>
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr <;> simp [mul_le_of_le_one_right, *])
    have : ‖cx (act N) (circ 0 1 t)‖ ≤ K := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      have := lin (N 0 0) (N 0 1); have := lin (N 1 0) (N 1 1)
      simp only [cx, act, ofC, cplx, K]; linarith
    simp only [γ, norm_mul, norm_real, Real.exp_zero]
    rw [Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hK, mul_one]
    exact this
  have := EM.wind_map dM wγ bd
  obtain ⟨ℓ, h1, h2, h3⟩ := this
  refine ⟨fun t => (Real.log K : ℂ) + ℓ t, continuous_const.add h1, fun t ht => ?_, by
    simp only [h3, one_mul]; ring⟩
  rw [Complex.exp_add, h2 t ht, ← ofReal_exp, Real.exp_log hK]
  simp only [γ, z0, zero_add, sub_zero]
  apply Complex.ext <;> simp [cx, act_mul] <;> simp [act, ofC, cplx] <;> field_simp

/-- A rotation preserves winding. -/
theorem wind_rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    Wind (fun t => cx (act !![c, -s; s, c]) (circ 0 1 t)) 1 := by
  set w : ℂ := ⟨c, s⟩
  have hw : w ≠ 0 := fun e => by
    have h1 : c = 0 := congrArg re e
    have h2 : s = 0 := congrArg im e
    rw [h1, h2] at h; norm_num at h
  refine ⟨fun t => log w + (t : ℂ) * tau,
    continuous_const.add (continuous_ofReal.mul continuous_const), fun t _ => ?_, by simp⟩
  rw [Complex.exp_add, exp_log hw]
  have : cexp ((t : ℂ) * tau) = circ 0 1 t := by simp [circ]
  rw [this]
  apply Complex.ext <;> simp [w, cx, act, ofC, cplx] <;> ring

theorem wind_act {M : Mat2} (hM : 0 < M.det) : Wind (fun t => cx (act M) (circ 0 1 t)) 1 := by
  rw [Matrix.det_fin_two] at hM
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  set n := √(a ^ 2 + c ^ 2) with hn
  have hac : 0 < a ^ 2 + c ^ 2 := by
    by_contra hle
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    rw [ha, hc] at hM; simp at hM
  have hnp : 0 < n := Real.sqrt_pos.2 hac
  have hsq : n ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt hac.le
  have hn0 := hnp.ne'
  have hcs : (a / n) ^ 2 + (c / n) ^ 2 = 1 := by field_simp; linarith
  -- `M = Rot * T`, `T = [[n, β], [0, δ]] = [[n, 0], [0, δ]] * [[1, β/n], [0, 1]]`
  set β := (a * b + c * d) / n
  set δ := (a * d - b * c) / n
  have hδ : 0 < δ := div_pos hM hnp
  have wD : Wind (fun t => cx (act !![n, 0; 0, δ]) (circ 0 1 t)) 1 := wind_act_pos fun z hz => by
    have : 0 < normSq z := normSq_pos.2 hz
    rw [normSq_apply] at this
    simp [cx, act, ofC, cplx]
    rcases eq_or_ne z.re 0 with e | e
    · rw [e] at this ⊢; nlinarith
    · nlinarith [mul_pos hnp (mul_self_pos.2 e), mul_nonneg hδ.le (mul_self_nonneg z.im)]
  -- a shear `[[1, k], [0, 1]]` is handled through the product with the diagonal? use rotation trick
  have wS : ∀ k : ℝ, Wind (fun t => cx (act !![1, k; 0, 1]) (circ 0 1 t)) 1 := by
    intro k
    -- precompose? Write shear as conjugate: use `[[1,k],[0,1]] = D₁ * small * D₂`
    set m : ℝ := |k| + 1
    have hm : 0 < m := by positivity
    have w1 : ∀ u v : ℝ, 0 < u → 0 < v → Wind (fun t => cx (act !![u, 0; 0, v]) (circ 0 1 t)) 1 :=
      fun u v hu hv => wind_act_pos fun z hz => by
        have : 0 < normSq z := normSq_pos.2 hz
        rw [normSq_apply] at this
        simp [cx, act, ofC, cplx]
        rcases eq_or_ne z.re 0 with e | e
        · rw [e] at this ⊢; nlinarith
        · nlinarith [mul_pos hu (mul_self_pos.2 e), mul_nonneg hv.le (mul_self_nonneg z.im)]
    have w2 : Wind (fun t => cx (act !![1, k / m; 0, 1]) (circ 0 1 t)) 1 := wind_act_pos fun z hz => by
      have : 0 < normSq z := normSq_pos.2 hz
      rw [normSq_apply] at this
      have hk : |k / m| ≤ 1 := by
        rw [abs_div, abs_of_pos hm, div_le_one hm]; simp [m]
      obtain ⟨k1, k2⟩ := abs_le.1 hk
      simp [cx, act, ofC, cplx]
      nlinarith [sq_nonneg (z.re - z.im), sq_nonneg (z.re + z.im),
        mul_nonneg (sub_nonneg.2 k2) (sq_nonneg (z.re - z.im)),
        mul_nonneg (neg_le_iff_add_nonneg.1 k1) (sq_nonneg (z.re + z.im))]
    have := wind_act_mul (by simp [Matrix.det_fin_two_of]) (by simp [Matrix.det_fin_two_of, hm.ne'])
      w2 (w1 1 m one_pos hm)
    have := wind_act_mul (M := !![1, 0; 0, 1 / m]) (by simp [Matrix.det_fin_two_of, hm.ne'])
      (by simp [Matrix.det_fin_two, hm.ne']) (w1 1 (1 / m) one_pos (by positivity)) this
    convert this using 6
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  have dD : (!![n, 0; 0, δ] : Mat2).det ≠ 0 := by simp [Matrix.det_fin_two_of, hn0, hδ.ne']
  have dS : (!![1, β / n; 0, 1] : Mat2).det ≠ 0 := by simp [Matrix.det_fin_two_of]
  have dR : (!![a / n, -(c / n); c / n, a / n] : Mat2).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; intro e; nlinarith
  have := wind_act_mul dR (by rw [Matrix.det_mul]; exact mul_ne_zero dD dS) (wind_rot _ _ hcs)
    (wind_act_mul dD dS wD (wS (β / n)))
  convert this using 6
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, β, δ] <;> field_simp
  · rfl
  · linear_combination b * hsq
  · rfl
  · linear_combination d * hsq

theorem locDeg_act {M : Mat2} (hM : 0 < M.det) (hU : U ∈ 𝓝 p) : LocDeg (act M) U p 1 :=
  locDeg_act_of_wind (wind_act hM) hU

/-- A map affine near `p` with positive determinant has degree one. -/
theorem locDeg_affine {M : Mat2} (hM : 0 < M.det) (hg : AffineNear g M p) (hU : U ∈ 𝓝 p) :
    LocDeg g U p 1 := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨a, ha, hd⟩ := (locDeg_act hM hU).shrink (locEmb_act hM.ne' U) hc
  refine ⟨a, fun z hz => (ha z hz).1, Wind.congr hd fun t _ => ?_⟩
  have e1 : g (ofC (cplx p + circ a 1 t)) = _ := (ha _ (circ_mem _ a 1 t)).2
  have e0 : g p = _ := hc.self_of_nhds
  simp only [cx, e1, ofC_cplx, e0, ← cplx_sub, add_sub_add_right_eq_sub]

end Fried.Thurston
