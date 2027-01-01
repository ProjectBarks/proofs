/- Copyright (c) 2026 Repository contributors.
Adapted from `ExteriorMap.lean` and `Faber.lean`
of https://github.com/1337isnot1337/solved-conjectures, folder
`lean/Conjectures/DiscriminantsAndCapacity/` (the commit is given in README.md).
Changes: imports replaced, namespace moved to `WidomContinuum.Proof.Core.Fekete`, module header added;
`private` modifiers removed, a few proof steps rewritten, only the first lemmas of
`Faber.lean` kept, and one comment adjusted.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import WidomContinuum.Defs

@[expose] public section

/-!
# The exterior map of a connected lemniscate

Let `p` be a monic polynomial of degree `m ≥ 1` whose zeros lie in a connected set `E` with
`|p| < 1` on `E`. Then `p` has an analytic `m`-th root `φ` with `φ(z) / z → 1` at infinity on the
set `|p| > 1`, and `φ` maps this set bijectively onto the exterior of the unit disc. The inverse
map `f` is the conformal map that replaces the Riemann map in the proof of the main theorem.
-/

open Finset Filter Topology Bornology

namespace WidomContinuum.Proof.Core.Fekete

noncomputable section

/-- The exterior `|ζ| > 1` of the closed unit disc. -/
def exterior : Set ℂ := {ζ | 1 < ‖ζ‖}

lemma isOpen_exterior : IsOpen exterior := isOpen_lt continuous_const continuous_norm

lemma ne_zero_of_mem_exterior {ζ : ℂ} (h : ζ ∈ exterior) : ζ ≠ 0 := by
  rintro rfl
  simp [exterior] at h
  linarith

lemma isPreconnected_exterior : IsPreconnected exterior := by
  have h : exterior = Complex.exp '' {w : ℂ | 0 < w.re} := by
    ext ζ
    constructor
    · intro hζ
      refine ⟨Complex.log ζ, ?_, Complex.exp_log (ne_zero_of_mem_exterior hζ)⟩
      show 0 < (Complex.log ζ).re
      rw [Complex.log_re]; exact Real.log_pos hζ
    · rintro ⟨w, hw, rfl⟩
      simpa [exterior, Complex.norm_exp] using hw
  rw [h]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- The set where `|p| > 1`. -/
def outside (p : Polynomial ℂ) : Set ℂ := {z | 1 < ‖p.eval z‖}

lemma isOpen_outside (p : Polynomial ℂ) : IsOpen (outside p) :=
  isOpen_lt continuous_const p.continuous.norm

/-- `(z - b') / (z - b)` has an analytic logarithm on `U` that tends to `0` at infinity. -/
def HasLog (U : Set ℂ) (b b' : ℂ) : Prop :=
  ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ (∀ z ∈ U, Complex.exp (L z) * (z - b) = z - b') ∧
    Tendsto L (cobounded ℂ) (𝓝 0)

lemma tendsto_div_sub (b c : ℂ) : Tendsto (fun z => c / (z - b)) (cobounded ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => z - b) (cobounded ℂ) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun z => norm_sub_norm_le z b) ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
  have := (tendsto_inv₀_cobounded.comp h1).const_mul c
  simpa [div_eq_mul_inv] using this

lemma hasLog_of_near {U : Set ℂ} {b b' : ℂ} {δ : ℝ} (hδ : ∀ z ∈ U, δ ≤ ‖z - b‖)
    (hb : ‖b - b'‖ < δ) : HasLog U b b' := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hb
  have hne : ∀ z ∈ U, z - b ≠ 0 := fun z hz => norm_pos_iff.1 (hδ0.trans_le (hδ z hz))
  have hslit : ∀ z ∈ U, 1 + (b - b') / (z - b) ∈ Complex.slitPlane := by
    intro z hz
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (hδ0.trans_le (hδ z hz))]
    exact hb.trans_le (hδ z hz)
  refine ⟨fun z => Complex.log (1 + (b - b') / (z - b)), ?_, ?_, ?_⟩
  · refine DifferentiableOn.clog ?_ hslit
    intro z hz
    have := hne z hz
    fun_prop (disch := assumption)
  · intro z hz
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz))]
    have := hne z hz
    field_simp
    ring
  · have h := (tendsto_div_sub b (b - b')).const_add 1
    rw [add_zero] at h
    have h2 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h
    rwa [Complex.log_one] at h2

lemma HasLog.symm {U : Set ℂ} {b b' : ℂ} (h : HasLog U b b') : HasLog U b' b := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨fun z => -L z, h1.neg, fun z hz => ?_, by simpa using h3.neg⟩
  rw [← h2 z hz, ← mul_assoc, ← Complex.exp_add]
  simp

lemma HasLog.trans {U : Set ℂ} {a b c : ℂ} (h : HasLog U a b) (h' : HasLog U b c) :
    HasLog U a c := by
  obtain ⟨L, h1, h2, h3⟩ := h
  obtain ⟨L', h1', h2', h3'⟩ := h'
  refine ⟨fun z => L' z + L z, h1'.add h1, fun z hz => ?_, by simpa using h3'.add h3⟩
  rw [Complex.exp_add, mul_assoc, h2 z hz, h2' z hz]

/-- On `U` with positive distance from the connected set `E`, the quotients `(z - b') / (z - b)`
with `b, b' ∈ E` have analytic logarithms. -/
lemma hasLog_of_connected {E U : Set ℂ} (hE : IsPreconnected E) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ b ∈ E, ∀ z ∈ U, δ ≤ ‖z - b‖) {b b' : ℂ} (hb : b ∈ E) (hb' : b' ∈ E) :
    HasLog U b b' := by
  refine hE.induction₂ (HasLog U) (fun x hx => ?_) (fun _ _ _ _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => h.symm) hb hb'
  refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds x hδ0) ?_)
  intro y hy
  refine hasLog_of_near (hδ x hx) ?_
  rwa [← dist_eq_norm, dist_comm]

/-- The polynomial with the zeros `x i`. -/
def rootPoly {m : ℕ} (x : Fin m → ℂ) : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (x i))

lemma rootPoly_monic {m : ℕ} (x : Fin m → ℂ) : (rootPoly x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma rootPoly_natDegree {m : ℕ} (x : Fin m → ℂ) : (rootPoly x).natDegree = m := by
  rw [rootPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

lemma rootPoly_eval {m : ℕ} (x : Fin m → ℂ) (z : ℂ) : (rootPoly x).eval z = ∏ i, (z - x i) := by
  simp [rootPoly, Polynomial.eval_prod]

/-- The analytic root `φ = p ^ (1/m)` on the set `|p| > 1`. -/
lemma exists_root {E : Set ℂ} (hE : IsCompact E) (hEc : IsPreconnected E) {m : ℕ}
    (hm : 1 ≤ m) (x : Fin m → ℂ) (hx : ∀ i, x i ∈ E)
    (hp : ∀ z ∈ E, ‖(rootPoly x).eval z‖ < 1) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (outside (rootPoly x)) ∧
      (∀ z ∈ outside (rootPoly x), φ z ^ m = (rootPoly x).eval z) ∧
      Tendsto (fun z => φ z / z) (cobounded ℂ) (𝓝 1) := by
  set p := rootPoly x with hpdef
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ b ∈ E, ∀ z ∈ outside p, δ ≤ ‖z - b‖ := by
    obtain ⟨δ, hδ0, hδ⟩ := hE.exists_thickening_subset_open
      (isOpen_lt p.continuous.norm continuous_const : IsOpen {z | ‖p.eval z‖ < 1}) hp
    refine ⟨δ, hδ0, fun b hb z hz => ?_⟩
    by_contra h
    push Not at h
    have : z ∈ Metric.thickening δ E := Metric.mem_thickening_iff.2 ⟨b, hb, by rwa [dist_eq_norm]⟩
    exact lt_asymm (show ‖p.eval z‖ < 1 from hδ this) hz
  have i₀ : Fin m := ⟨0, hm⟩
  choose L hL1 hL2 hL3 using fun i => hasLog_of_connected hEc hδ0 hδ (hx i₀) (hx i)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨fun z => (z - x i₀) * Complex.exp ((∑ i, L i z) / m), ?_, ?_, ?_⟩
  · refine (differentiableOn_id.sub (differentiableOn_const _)).mul (DifferentiableOn.cexp ?_)
    exact (DifferentiableOn.fun_sum fun i _ => hL1 i).div_const _
  · intro z hz
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_sum, hpdef,
      rootPoly_eval]
    rw [Finset.prod_congr rfl fun i _ => (hL2 i z hz).symm, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  · have h1 : Tendsto (fun z : ℂ => 1 - x i₀ / (z - 0)) (cobounded ℂ) (𝓝 (1 - 0)) :=
      (tendsto_div_sub 0 (x i₀)).const_sub 1
    have h2 : Tendsto (fun z => Complex.exp ((∑ i, L i z) / m)) (cobounded ℂ) (𝓝 1) := by
      have h := (tendsto_finsetSum univ fun i _ => hL3 i).div_const (m : ℂ)
      simp only [Finset.sum_const_zero, zero_div] at h
      have := (Complex.continuous_exp.tendsto 0).comp h
      rwa [Complex.exp_zero] at this
    have h3 := h1.mul h2
    simp only [sub_zero, mul_one] at h3
    refine h3.congr' ?_
    have hne : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 := by
      simpa using (eventually_ne_cobounded (0 : ℂ))
    filter_upwards [hne] with z hz
    field_simp

/-- **The exterior map of a connected lemniscate.** Let `p` be the monic polynomial with the zeros
`x i`, all in the connected compact set `E`, and suppose `|p| < 1` on `E`. There is an analytic
injective map `f` of `|ζ| > 1` onto the set `|p| > 1` with `p (f ζ) = ζ ^ m` and `f ζ / ζ → 1` at
infinity. -/
theorem exists_exterior_map {E : Set ℂ} (hE : IsCompact E) (hEc : IsPreconnected E) {m : ℕ}
    (hm : 1 ≤ m) (x : Fin m → ℂ) (hx : ∀ i, x i ∈ E)
    (hp : ∀ z ∈ E, ‖(rootPoly x).eval z‖ < 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f exterior ∧ Set.InjOn f exterior ∧
      f '' exterior = outside (rootPoly x) ∧
      (∀ ζ ∈ exterior, (rootPoly x).eval (f ζ) = ζ ^ m) ∧
      Tendsto (fun ζ => f ζ / ζ) (cobounded ℂ) (𝓝 1) := by
  obtain ⟨φ, hφd, hφm, hφlim⟩ := exists_root hE hEc hm x hx hp
  set p := rootPoly x with hpdef
  have hpmonic : p.Monic := rootPoly_monic x
  have hpdeg : p.natDegree = m := rootPoly_natDegree x
  have hpdeg' : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
  have hopen := isOpen_outside p
  have hlarge : Tendsto (fun z => ‖p.eval z‖) (cobounded ℂ) atTop :=
    p.tendsto_norm_atTop hpdeg' tendsto_norm_cobounded_atTop
  have hmaps : ∀ z ∈ outside p, φ z ∈ exterior := by
    intro z hz
    have h1 : 1 < ‖φ z‖ ^ m := by rw [← norm_pow, hφm z hz]; exact hz
    by_contra h
    exact absurd (pow_le_one₀ (norm_nonneg _) (not_lt.1 h)) (not_le.2 h1)
  -- `φ` is onto
  have himopen : IsOpen (φ '' outside p) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have han : AnalyticAt ℂ φ z := hφd.analyticAt (hopen.mem_nhds hz)
    rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have hinf : {w | p.eval w = (Polynomial.C (φ z ^ m)).eval w}.Infinite := by
        refine Set.Infinite.mono (s := {w | w ∈ outside p ∧ φ w = φ z}) ?_ ?_
        · rintro w ⟨hw, hw'⟩
          simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
          rw [← hφm w hw, hw']
        · exact infinite_of_mem_nhds z (Filter.inter_mem (hopen.mem_nhds hz) h)
      have := Polynomial.eq_of_infinite_eval_eq _ _ hinf
      rw [this, Polynomial.natDegree_C] at hpdeg
      omega
    · exact h (Filter.image_mem_map (hopen.mem_nhds hz))
  have hsurj : exterior ⊆ φ '' outside p := by
    refine isPreconnected_exterior.subset_of_closure_inter_subset himopen ?_ ?_
    · obtain ⟨z, hz⟩ := (hlarge.eventually_gt_atTop 1).exists
      exact ⟨φ z, hmaps z hz, z, hz, rfl⟩
    · rintro ζ ⟨hcl, hζ⟩
      set c := (1 + ‖ζ‖) / 2 with hc
      have hζ1 : 1 < ‖ζ‖ := hζ
      have hc1 : 1 < c := by rw [hc]; linarith
      have hcζ : c < ‖ζ‖ := by rw [hc]; linarith
      set K := {z | c ^ m ≤ ‖p.eval z‖ ∧ ‖p.eval z‖ ≤ (‖ζ‖ + 1) ^ m} with hK
      have hKc : IsCompact K := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · exact (isClosed_le continuous_const p.continuous.norm).inter
            (isClosed_le p.continuous.norm continuous_const)
        · rw [← isCobounded_compl_iff]
          filter_upwards [hlarge.eventually_gt_atTop ((‖ζ‖ + 1) ^ m)] with z hz hz'
          exact absurd hz'.2 (not_le.2 hz)
      have hKs : K ⊆ outside p := fun z hz => (one_lt_pow₀ hc1 (by omega)).trans_le hz.1
      have himK : IsClosed (φ '' K) :=
        (hKc.image_of_continuousOn (hφd.continuousOn.mono hKs)).isClosed
      have : ζ ∈ closure (φ '' K) := by
        rw [mem_closure_iff_nhds] at hcl ⊢
        intro t ht
        have hV : {w : ℂ | c < ‖w‖ ∧ ‖w‖ < ‖ζ‖ + 1} ∈ 𝓝 ζ :=
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hcζ, lt_add_one ‖ζ‖⟩
        obtain ⟨w, ⟨hwt, hwV⟩, z, hz, rfl⟩ := hcl _ (Filter.inter_mem ht hV)
        refine ⟨φ z, hwt, z, ⟨?_, ?_⟩, rfl⟩
        · rw [← hφm z hz, norm_pow]
          exact pow_le_pow_left₀ (by linarith) hwV.1.le _
        · rw [← hφm z hz, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hwV.2.le _
      obtain ⟨z, hz, rfl⟩ := himK.closure_eq ▸ this
      exact ⟨z, hKs hz, rfl⟩
  choose! f hfΩ hφf using fun ζ (hζ : ζ ∈ exterior) => hsurj hζ
  -- counting the roots of `p - ζ ^ m`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, IsPrimitiveRoot μ m := ⟨_, Complex.isPrimitiveRoot_exp m (by omega)⟩
  have hμ1 : ‖μ‖ = 1 := hμ.norm'_eq_one (by omega)
  have hcount : ∀ ζ ∈ exterior, ∀ z ∈ outside p, φ z = ζ →
      z = f ζ ∧ p.derivative.eval z ≠ 0 := by
    intro ζ hζ z hz hzζ
    have hζ0 := ne_zero_of_mem_exterior hζ
    have hrot : ∀ i : ℕ, μ ^ i * ζ ∈ exterior := by
      intro i
      simpa [exterior, hμ1] using hζ
    set q := p - Polynomial.C (ζ ^ m) with hq
    have hqdeg : q.natDegree = m := by rw [hq, Polynomial.natDegree_sub_C, hpdeg]
    have hq0 : q ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at hqdeg; omega
    have hroot : ∀ w, q.IsRoot w ↔ p.eval w = ζ ^ m := by
      intro w
      rw [Polynomial.IsRoot.def, hq, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    set T := (range m).image fun i => f (μ ^ i * ζ) with hT
    have hTcard : T.card = m := by
      rw [hT, Finset.card_image_of_injOn, card_range]
      intro i hi j hj hij
      have h1 : μ ^ i * ζ = μ ^ j * ζ := by
        have := congrArg φ hij
        simpa only [hφf _ (hrot i), hφf _ (hrot j)] using this
      exact hμ.pow_inj (by simpa using hi) (by simpa using hj) (mul_right_cancel₀ hζ0 h1)
    have hTsub : T ⊆ q.roots.toFinset := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, hroot, ← hφm _ (hfΩ _ (hrot i)),
        hφf _ (hrot i), mul_pow, ← pow_mul, mul_comm i m, pow_mul, hμ.pow_eq_one, one_pow, one_mul]
    have hrc : q.roots.card ≤ m := hqdeg ▸ q.card_roots'
    have hfc : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
    have hTeq : T = q.roots.toFinset := Finset.eq_of_subset_of_card_le hTsub (by omega)
    have hnodup : q.roots.Nodup := by
      rw [← Multiset.toFinset_card_eq_card_iff_nodup]
      have := Finset.card_le_card hTsub
      omega
    have hzroot : q.IsRoot z := (hroot z).2 (by rw [← hφm z hz, hzζ])
    have hzmem : z ∈ q.roots := (Polynomial.mem_roots hq0).2 hzroot
    refine ⟨?_, fun hd => ?_⟩
    · obtain ⟨i, hi, hiz⟩ := Finset.mem_image.1 (hTeq ▸ Multiset.mem_toFinset.2 hzmem)
      have h1 : μ ^ i * ζ = μ ^ 0 * ζ := by
        rw [pow_zero, one_mul, ← hφf _ (hrot i), hiz, hzζ]
      have : i = 0 := hμ.pow_inj (by simpa using hi) (by omega) (mul_right_cancel₀ hζ0 h1)
      rw [← hiz, this, pow_zero, one_mul]
    · have h1 : 1 < q.rootMultiplicity z := by
        rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hq0]
        refine ⟨hzroot, ?_⟩
        rw [Polynomial.IsRoot.def, hq, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
        exact hd
      rw [← Polynomial.count_roots, Multiset.count_eq_one_of_mem hnodup hzmem] at h1
      omega
  have hpf : ∀ ζ ∈ exterior, p.eval (f ζ) = ζ ^ m := fun ζ hζ => by
    rw [← hφm _ (hfΩ ζ hζ), hφf ζ hζ]
  refine ⟨f, ?_, ?_, ?_, hpf, ?_⟩
  · -- `f` is analytic by the inverse function theorem
    intro ζ hζ
    have hz := hfΩ ζ hζ
    have hda : DifferentiableAt ℂ φ (f ζ) := hφd.differentiableAt (hopen.mem_nhds hz)
    have hder : deriv φ (f ζ) ≠ 0 := by
      intro h0
      have h1 : HasDerivAt (fun z => φ z ^ m) (m * φ (f ζ) ^ (m - 1) * deriv φ (f ζ)) (f ζ) :=
        hda.hasDerivAt.pow m
      have h2 : HasDerivAt (fun z => φ z ^ m) (p.derivative.eval (f ζ)) (f ζ) :=
        (p.hasDerivAt (f ζ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds hz) fun z hz => hφm z hz)
      have := h1.unique h2
      rw [h0, mul_zero] at this
      exact (hcount ζ hζ _ hz (hφf ζ hζ)).2 this.symm
    have hs : HasStrictDerivAt φ (deriv φ (f ζ)) (f ζ) :=
      (hφd.analyticAt (hopen.mem_nhds hz)).hasStrictDerivAt
    have hloc := hs.to_localInverse hder
    have hright := hs.eventually_right_inverse hder
    have hval : hs.localInverse φ _ _ hder (φ (f ζ)) = f ζ :=
      (hs.eventually_left_inverse hder).self_of_nhds
    have hin : ∀ᶠ w in 𝓝 (φ (f ζ)), hs.localInverse φ _ _ hder w ∈ outside p := by
      refine hloc.hasDerivAt.continuousAt.eventually_mem ?_
      rw [hval]
      exact hopen.mem_nhds hz
    rw [hφf ζ hζ] at hloc hright hin
    refine (hloc.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt.differentiableWithinAt
    filter_upwards [hright, hin, isOpen_exterior.mem_nhds hζ] with w hw1 hw2 hw3
    exact (hcount w hw3 _ hw2 hw1).1.symm
  · intro a ha b hb hab
    rw [← hφf a ha, ← hφf b hb, hab]
  · ext z
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact hfΩ ζ hζ
    · intro hz
      exact ⟨φ z, hmaps z hz, ((hcount _ (hmaps z hz) z hz rfl).1).symm⟩
  · have hfinf : Tendsto f (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded, tendsto_atTop]
      intro B
      have hcomp : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fun z => p.eval z)
        p.continuous.continuousOn
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (max 1 M)] with ζ hζ
      have hζ1 : 1 < ‖ζ‖ := (le_max_left _ _).trans_lt hζ
      by_contra h
      push Not at h
      have h1 := hM (f ζ) (by simpa using h.le)
      rw [hpf ζ hζ1, norm_pow] at h1
      have h2 : ‖ζ‖ ≤ ‖ζ‖ ^ m := le_self_pow₀ hζ1.le (by omega)
      linarith [(le_max_right (1 : ℝ) M).trans_lt hζ]
    have h1 := (hφlim.comp hfinf).inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 1] with ζ hζ
    simp only [Function.comp_apply]
    rw [hφf ζ hζ, inv_div]

-- The remaining lemmas are from `Faber.lean` of the same repository.
lemma inv_mem_ball {ζ : ℂ} (h : ζ ∈ exterior) : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ h

lemma inv_mem_exterior {u : ℂ} (hu : u ≠ 0) (h : u ∈ Metric.ball (0 : ℂ) 1) : u⁻¹ ∈ exterior := by
  rw [mem_ball_zero_iff] at h
  change 1 < ‖u⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 hu)).2 h

/-- `f ζ / ζ = h (ζ⁻¹)` with `h` analytic in the unit disc and `h 0 = 1`. -/
lemma exists_inverted {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f exterior)
    (hlim : Tendsto (fun ζ => f ζ / ζ) (cobounded ℂ) (𝓝 1)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧ h 0 = 1 ∧
      ∀ ζ ∈ exterior, f ζ = ζ * h ζ⁻¹ := by
  classical
  set g : ℂ → ℂ := fun u => f u⁻¹ / u⁻¹ with hg
  refine ⟨Function.update g 0 1, ?_, by simp, fun ζ hζ => ?_⟩
  · have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds _ one_pos
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hnhds]
    constructor
    · have h1 : DifferentiableOn ℂ g (Metric.ball 0 1 \ {0}) := by
        intro u hu
        have hu0 : u ≠ 0 := hu.2
        have hinv : DifferentiableAt ℂ (fun u : ℂ => u⁻¹) u := differentiableAt_inv hu0
        have hfu : DifferentiableAt ℂ f u⁻¹ :=
          hf.differentiableAt (isOpen_exterior.mem_nhds (inv_mem_exterior hu0 hu.1))
        have : DifferentiableAt ℂ (fun u : ℂ => f u⁻¹ * u) u :=
          (hfu.comp u hinv).mul differentiableAt_id
        refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)).differentiableWithinAt
        simp [hg, div_eq_mul_inv]
      exact h1.congr fun u hu => Function.update_of_ne hu.2 _ _
    · rw [continuousAt_update_same]
      exact hlim.comp tendsto_inv₀_nhdsNE_zero
  · have h0 := ne_zero_of_mem_exterior hζ
    rw [Function.update_of_ne (inv_ne_zero h0), hg]
    simp only [inv_inv]
    field_simp

/-- Taylor's formula with an analytic remainder. -/
lemma exists_taylor {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (N : ℕ) :
    ∃ (c : ℕ → ℂ) (B : ℂ → ℂ), DifferentiableOn ℂ B (Metric.ball 0 1) ∧
      ∀ u, h u = ∑ j ∈ range N, c j * u ^ j + u ^ N * B u := by
  induction N with
  | zero => exact ⟨fun _ => 0, h, hh, fun u => by simp⟩
  | succ N ih =>
    obtain ⟨c, B, hB, hc⟩ := ih
    refine ⟨Function.update c N (B 0), dslope B 0,
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).2 hB, fun u => ?_⟩
    have h1 : B u = B 0 + u * dslope B 0 u := by
      have := sub_smul_dslope B 0 u
      simp only [sub_zero, smul_eq_mul] at this
      rw [this]; ring
    rw [hc u, Finset.sum_range_succ, Function.update_self, h1]
    have h2 : ∑ j ∈ range N, Function.update c N (B 0) j * u ^ j = ∑ j ∈ range N, c j * u ^ j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
    rw [h2]
    ring

end

end WidomContinuum.Proof.Core.Fekete
