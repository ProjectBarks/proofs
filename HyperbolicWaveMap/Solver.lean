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

public import HyperbolicWaveMap.Transport

/-!
# The global solver for the covariant system

Smoothness of mild solutions, energy bounds, and the global smooth solver for the covariant
characteristic system.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Spatial differentiability of mild solutions -/

open Set Filter Topology Metric
open scoped ContDiff

namespace WaveMapProof.Fwd


noncomputable section

/-- Shift in space. -/
def sh (h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + h)

theorem continuous_sh (h : ℝ) : Continuous (sh h) := by unfold sh; fun_prop

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Direction of a spatial shift `h` and a state increment `w`. -/
def dir (h : ℝ) (w : ι → F) : (ℝ × ℝ) × (ι → F) := ((0, h), w)

theorem dir_sub (h : ℝ) (p : ℝ × ℝ) (a b : ι → F) : ((sh h p, b) : (ℝ × ℝ) × (ι → F)) - (p, a) =
    dir h (b - a) := by ext <;> simp [sh, dir]

theorem dir_sub_dir (h : ℝ) (a b : ι → F) : dir h a - dir h b = dir 0 (a - b) := by ext <;> simp [dir]

theorem smul_dir (h : ℝ) (a : ι → F) : h • dir 1 a = dir h (h • a) := by simp [dir]

theorem norm_dir_le (h : ℝ) (a : ι → F) : ‖dir h a‖ ≤ |h| + ‖a‖ := by
  simp only [dir, Prod.norm_def, norm_zero, Real.norm_eq_abs]
  have := abs_nonneg h; have := norm_nonneg a
  exact max_le (max_le (by positivity) (by linarith)) (by linarith)

theorem norm_dir_zero (a : ι → F) : ‖dir 0 a‖ = ‖a‖ := by simp [dir, Prod.norm_def]

theorem continuous_dir {α : Type} [TopologicalSpace α] (h : ℝ) {a : α → ι → F}
    (ha : Continuous a) : Continuous fun x => dir h (a x) := continuous_const.prodMk ha

/-- The linearized field along `u`. -/
def lin (N : (ℝ × ℝ) × (ι → F) → ι → F) (u : ℝ × ℝ → ι → F) (z : (ℝ × ℝ) × (ι → F)) : ι → F :=
  fderiv ℝ N (z.1, u z.1) (dir 1 z.2)

theorem continuous_lin {N : (ℝ × ℝ) × (ι → F) → ι → F} {u : ℝ × ℝ → ι → F}
    (hN : ContDiff ℝ ∞ N) (hu : Continuous u) : Continuous (lin N u) :=
  ((smooth_fderiv hN).continuous.comp (continuous_fst.prodMk (hu.comp continuous_fst))).clm_apply
    (continuous_dir 1 continuous_snd)

theorem fderiv_zero_of {N : (ℝ × ℝ) × (ι → F) → ι → F} {A : ℝ}
    (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0) {p : ℝ × ℝ} (hp : A < ‖p‖) (w : ι → F) :
    fderiv ℝ N (p, w) = 0 := by
  have : N =ᶠ[𝓝 (p, w)] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.norm)).mem_nhds hp] with z hz
    exact hs z.1 z.2 hz
  rw [this.fderiv_eq]; simp

theorem lt_norm_of_fst {A : ℝ} {p : ℝ × ℝ} (h : A < |p.1|) : A < ‖p‖ :=
  h.trans_le (norm_fst_le p)

/-- A compactly supported smooth field is a Lipschitz field. -/
theorem lipField_of_cs {N : (ℝ × ℝ) × (ι → F) → ι → F} {A C : ℝ} (hA : 0 ≤ A)
    (hN : Continuous N) (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0) (T : TaylorB N C) :
    LipField A C N :=
  ⟨hA, T.nonneg, hN, fun p w h => hs p w (lt_norm_of_fst h), fun p a b => by
    have := T.lip (p, b) (p, a)
    rwa [show ((p, a) : (ℝ × ℝ) × (ι → F)) - (p, b) = dir 0 (a - b) by ext <;> simp [dir],
      norm_dir_zero] at this, ⟨C, fun p => T.bd _⟩⟩

/-- Stability on the whole plane. -/
theorem stabU (v : ι → ℝ) {A L ε η M : ℝ} {d g : ℝ × ℝ → ι → F} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hg : Continuous g) (h0 : ∀ q : ℝ × ℝ, A < |q.1| → g q = 0)
    (hM : ∀ p, ‖d p‖ ≤ M) (hd : ∀ p, ‖d p - chs v g p‖ ≤ ε)
    (hb : ∀ p, ‖g p‖ ≤ L * ‖d p‖ + η) (p : ℝ × ℝ) : ‖d p‖ ≤ gain L A * (ε + η) :=
  stab v (dep_univ v) hA hL hε hη hg h0 (fun p _ => hM p) (fun p _ => hd p) (fun p _ => hb p)
    p (mem_univ _)

theorem free_sh (v : ι → ℝ) (u0 : ℝ → ι → F) (h : ℝ) (p : ℝ × ℝ) :
    free v u0 (sh h p) = free v (fun x => u0 (x + h)) p := by
  funext i; simp only [free, sh]; congr 2; ring

/-- `d - chs g` is a free transport when `d` and `g` are the same combination of solutions. -/
theorem comb_eq (v : ι → ℝ) {a0 b0 : ℝ → ι → F} {ga gb a b : ℝ × ℝ → ι → F}
    (hga : Continuous ga) (hgb : Continuous gb)
    (ha : ∀ p, a p = free v a0 p + chs v ga p) (hb : ∀ p, b p = free v b0 p + chs v gb p)
    (p : ℝ × ℝ) : a p - b p - chs v (fun q => ga q - gb q) p = free v (fun x => a0 x - b0 x) p := by
  rw [chs_sub v hga hgb, ha, hb]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, free]
  abel

theorem smul_eq (v : ι → ℝ) {a0 : ℝ → ι → F} {ga a : ℝ × ℝ → ι → F}
    (ha : ∀ p, a p = free v a0 p + chs v ga p) (r : ℝ) (p : ℝ × ℝ) :
    r • a p = free v (fun x => r • a0 x) p + chs v (fun q => r • ga q) p := by
  rw [chs_smul, ha, smul_add]; rfl

theorem Mild.shift {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u : ℝ × ℝ → ι → F} (H : Mild v N u0 u) (h : ℝ) (p : ℝ × ℝ) :
    u (sh h p) = free v (fun x => u0 (x + h)) p + chs v (fun q => src N u (sh h q)) p := by
  rw [H.eq (sh h p), duh, free_sh, sh, ← chs_shift v h]; rfl

section main
variable {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F} {u : ℝ × ℝ → ι → F}
  {A C C0 : ℝ}

theorem Mild.lip_x (hA : 0 ≤ A) (hN : Continuous N) (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0)
    (T : TaylorB N C) (T0 : TaylorB u0 C0) (H : Mild v N u0 u) (h : ℝ) (p : ℝ × ℝ) :
    ‖u (sh h p) - u p‖ ≤ gain C A * (C0 + C) * |h| := by
  obtain ⟨R, hR⟩ := H.bdd
  have hC := T.nonneg; have hC0 := T0.nonneg
  have cg := continuous_src hN H.cont
  have := stabU v (d := fun q => u (sh h q) - u q)
    (g := fun q => src N u (sh h q) - src N u q) (ε := C0 * |h|) (η := C * |h|) (M := R + R)
    hA hC (by positivity) (by positivity) ((cg.comp (continuous_sh h)).sub cg)
    (fun q hq => by simp [src, sh, hs q _ (lt_norm_of_fst hq),
      hs (q.1, q.2 + h) _ (lt_norm_of_fst hq)])
    (fun q => norm_sub_le_of_le (hR _) (hR _))
    (fun q => by
      rw [comb_eq v (ga := fun q => src N u (sh h q)) (a := fun q => u (sh h q))
        (cg.comp (continuous_sh h)) cg (H.shift h) H.eq]
      exact norm_free_le v (by positivity) (fun x => by simpa using T0.lip x (x + h)) q)
    (fun q => by
      have := T.lip (q, u q) (sh h q, u (sh h q))
      rw [dir_sub] at this
      have h2 := mul_le_mul_of_nonneg_left (norm_dir_le h (u (sh h q) - u q)) hC
      simp only [src]; linarith) p
  linarith

theorem lipField_lin (hA : 0 ≤ A) (hN : ContDiff ℝ ∞ N) (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0)
    (T : TaylorB N C) (hu : Continuous u) : LipField A C (lin N u) :=
  ⟨hA, T.nonneg, continuous_lin hN hu,
    fun p w h => by simp [lin, fderiv_zero_of hs (lt_norm_of_fst h)],
    fun p a b => by
      rw [lin, lin, ← map_sub, dir_sub_dir, ← norm_dir_zero (a - b)]; exact T.dbd _ _,
    ⟨C * (|1| + ‖(0 : ι → F)‖), fun p => (T.dbd _ _).trans
      (mul_le_mul_of_nonneg_left (norm_dir_le _ _) T.nonneg)⟩⟩

/-- **Spatial differentiability.** -/
theorem Mild.exists_xderiv (hA : 0 ≤ A) (hN : ContDiff ℝ ∞ N)
    (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0) (T : TaylorB N C) (h0 : ContDiff ℝ ∞ u0)
    (c0 : HasCompactSupport u0) (H : Mild v N u0 u) :
    ∃ w, Mild v (lin N u) (deriv u0) w ∧
      ∀ t x, HasDerivAt (fun x => u (t, x)) (w (t, x)) x := by
  obtain ⟨C0, T0⟩ := exists_taylorB h0 c0
  obtain ⟨B, hB, hb⟩ := exists_bound_cs (h0.continuous_deriv (by simp)) c0.deriv
  have L := lipField_lin hA hN hs T H.cont
  obtain ⟨w, W⟩ := L.exists_mild v (h0.continuous_deriv (by simp)) hB hb
  obtain ⟨R, hR⟩ := H.bdd
  obtain ⟨R', hR'⟩ := W.bdd
  have hC := T.nonneg; have hC0 := T0.nonneg
  have hg0 := (gain_pos C A).le
  set K := gain C A * (C0 + C) with hK
  have hK0 : 0 ≤ K := by positivity
  have cg := continuous_src hN.continuous H.cont
  have cw := continuous_src L.cont W.cont
  refine ⟨w, W, fun t x => hasDerivAt_of_sq (K := gain C A * (C0 + C * (1 + K) * (1 + K)))
    fun h => ?_⟩
  have hh : 0 ≤ h * h := mul_self_nonneg h
  have hah : |h| * |h| = h * h := abs_mul_abs_self h
  have := stabU v (d := fun q => u (sh h q) - u q - h • w q)
    (g := fun q => src N u (sh h q) - src N u q - h • src (lin N u) w q)
    (ε := C0 * (h * h)) (η := C * (1 + K) * (1 + K) * (h * h)) (M := R + R + |h| * R')
    hA hC (by positivity) (by positivity)
    (((cg.comp (continuous_sh h)).sub cg).sub (cw.const_smul h))
    (fun q hq => by simp [src, sh, hs q _ (lt_norm_of_fst hq),
      hs (q.1, q.2 + h) _ (lt_norm_of_fst hq), L.supp q _ hq])
    (fun q => norm_sub_le_of_le (norm_sub_le_of_le (hR _) (hR _)) (by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hR' _) (norm_nonneg _)))
    (fun q => by
      rw [comb_eq v (ga := fun q => src N u (sh h q) - src N u q)
        (gb := fun q => h • src (lin N u) w q) (a := fun q => u (sh h q) - u q)
        (b := fun q => h • w q) (a0 := fun x => u0 (x + h) - u0 x)
        ((cg.comp (continuous_sh h)).sub cg) (cw.const_smul h)
        (fun q => by
          rw [chs_sub v (g := fun q => src N u (sh h q)) (cg.comp (continuous_sh h)) cg,
            H.shift h, H.eq q]
          funext i; simp only [duh, Pi.sub_apply, Pi.add_apply, free]; abel)
        (smul_eq v W.eq h)]
      refine norm_free_le v (by positivity) (fun x => ?_) q
      have := T0.rem x (x + h)
      rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, hah, fderiv_eq_smul_deriv] at this
      exact this)
    (fun q => by
      have r1 := T.rem (q, u q) (sh h q, u (sh h q))
      rw [dir_sub] at r1
      have n1 : ‖dir h (u (sh h q) - u q)‖ ≤ (1 + K) * |h| := by
        have := norm_dir_le h (u (sh h q) - u q)
        have := H.lip_x hA hN.continuous hs T T0 h q
        rw [← hK] at this; linarith
      have r2 : C * ‖dir h (u (sh h q) - u q)‖ * ‖dir h (u (sh h q) - u q)‖ ≤
          C * (1 + K) * (1 + K) * (h * h) := by
        rw [← hah]
        calc _ ≤ C * ((1 + K) * |h|) * ((1 + K) * |h|) := by gcongr
          _ = _ := by ring
      have r3 := T.dbd (q, u q) (dir 0 (u (sh h q) - u q - h • w q))
      rw [norm_dir_zero] at r3
      have e : src N u (sh h q) - src N u q - h • src (lin N u) w q =
          (N (sh h q, u (sh h q)) - N (q, u q) - fderiv ℝ N (q, u q) (dir h (u (sh h q) - u q))) +
          fderiv ℝ N (q, u q) (dir 0 (u (sh h q) - u q - h • w q)) := by
        rw [← dir_sub_dir h, map_sub, ← smul_dir, map_smul]
        simp only [src, lin]; abel
      simp only [e]
      linarith [norm_add_le_of_le (r1.trans r2) r3]) (t, x)
  refine this.trans (le_of_eq ?_)
  ring

end main

end

end

end WaveMapProof.Fwd
end

section
/-! ## Smoothness of mild solutions -/

open Set Filter Topology Metric
open scoped ContDiff

namespace WaveMapProof.Fwd


noncomputable section

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Derivative of a mild solution along characteristics. -/
theorem Mild.hasDerivAt_line {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u : ℝ × ℝ → ι → F} (H : Mild v N u0 u) (hN : Continuous N) (i : ι) (y t : ℝ) :
    HasDerivAt (fun t => u (t, y + v i * t) i) (src N u (t, y + v i * t) i) t := by
  have e : (fun t => u (t, y + v i * t) i) =
      fun t => u0 y i + ch (v i) (fun q => src N u q i) (t, y + v i * t) := by
    funext t; rw [H.eq]; simp [duh, free, chs]
  rw [e]
  exact (hasDerivAt_ch_line (v i) (g := fun q => src N u q i)
    ((continuous_apply i).comp (continuous_src hN H.cont)) y t).const_add _

theorem Mild.hasFDerivAt {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u w : ℝ × ℝ → ι → F} (H : Mild v N u0 u) (hN : Continuous N) (hw : Continuous w)
    (hx : ∀ t x, HasDerivAt (fun x => u (t, x)) (w (t, x)) x) (p : ℝ × ℝ) :
    HasFDerivAt u (jac (fun i => src N u p i - v i • w p i) (w p)) p := by
  refine hasFDerivAt_pi'' fun i => ?_
  have := hasFDerivAt_of_char (v i) (f := fun q => u q i) (g := fun q => src N u q i)
    (w := fun q => w q i) ((continuous_apply i).comp (continuous_src hN H.cont))
    ((continuous_apply i).comp hw) (H.hasDerivAt_line hN i)
    (fun t x => hasDerivAt_pi.1 (hx t x) i) p
  convert this using 1
  ext <;> simp

/-- Replace the field by a compactly supported one that agrees along `u`. -/
theorem Mild.cutoff [FiniteDimensional ℝ F] {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F}
    {u0 : ℝ → ι → F} {u : ℝ × ℝ → ι → F} {A : ℝ} (H : Mild v N u0 u) (hN : ContDiff ℝ ∞ N)
    (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0) :
    ∃ G C, ContDiff ℝ ∞ G ∧ (∀ p w, A < ‖p‖ → G (p, w) = 0) ∧ TaylorB G C ∧ Mild v G u0 u ∧
      src G u = src N u := by
  obtain ⟨R, hR⟩ := H.bdd
  obtain ⟨G, hG, cG, z, e⟩ := exists_cutoff hN
    ((isCompact_closedBall (0 : ℝ × ℝ) A).prod (isCompact_closedBall (0 : ι → F) R))
  obtain ⟨C, T⟩ := exists_taylorB hG cG
  have hs' : ∀ p w, A < ‖p‖ → G (p, w) = 0 := fun p w h => z _ (hs p w h)
  have es : src G u = src N u := by
    funext p
    rcases le_or_gt ‖p‖ A with h | h
    · exact (e (p, u p) ⟨mem_closedBall_zero_iff.2 h, mem_closedBall_zero_iff.2 (hR p)⟩).eq_of_nhds
    · rw [src, src, hs p _ h, hs' p _ h]
  exact ⟨G, C, hG, hs', T, ⟨H.cont, H.bdd, fun p => by rw [duh, es]; exact H.eq p⟩, es⟩

/-! ### Pairing -/

def pair (a b : ι → F) : ι → F × F := fun i => (a i, b i)
def fst' (a : ι → F × F) : ι → F := fun i => (a i).1
def snd' (a : ι → F × F) : ι → F := fun i => (a i).2

theorem ch_pair (c : ℝ) {f g : ℝ × ℝ → F} (hf : Continuous f) (hg : Continuous g) (p : ℝ × ℝ) :
    ch c (fun q => (f q, g q)) p = (ch c f p, ch c g p) := by
  have hi : IntervalIntegrable (fun s => (f (cpt c p s), g (cpt c p s))) MeasureTheory.volume
      0 p.1 := ((hf.prodMk hg).comp (continuous_cpt c p)).intervalIntegrable _ _
  ext
  · exact ((ContinuousLinearMap.fst ℝ F F).intervalIntegral_comp_comm hi).symm
  · exact ((ContinuousLinearMap.snd ℝ F F).intervalIntegral_comp_comm hi).symm

theorem norm_pair_le (a b : ι → F) : ‖pair a b‖ ≤ ‖a‖ + ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => max_le
    ((norm_le_pi_norm a i).trans (le_add_of_nonneg_right (norm_nonneg _)))
    ((norm_le_pi_norm b i).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem contDiff_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {a b : E → ι → F} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n fun x => pair (a x) (b x) :=
  contDiff_pi.2 fun i => (contDiff_pi.1 ha i).prodMk (contDiff_pi.1 hb i)

theorem contDiff_fst' {n : ℕ∞ω} : ContDiff ℝ n (fst' : (ι → F × F) → ι → F) :=
  contDiff_pi.2 fun i => (contDiff_pi.1 contDiff_id i).fst

theorem contDiff_snd' {n : ℕ∞ω} : ContDiff ℝ n (snd' : (ι → F × F) → ι → F) :=
  contDiff_pi.2 fun i => (contDiff_pi.1 contDiff_id i).snd

@[simp] theorem pair_zero : pair (0 : ι → F) 0 = 0 := rfl

theorem cs_pair {u0 : ℝ → ι → F} (c0 : HasCompactSupport u0) :
    HasCompactSupport fun x => pair (u0 x) (deriv u0 x) := by
  refine IsCompact.of_isClosed_subset c0 (isClosed_tsupport _)
    (closure_minimal (fun x hx => ?_) (isClosed_tsupport _))
  by_contra hn
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hn, deriv_of_notMem_tsupport hn])

/-- The field of the augmented system. -/
def aug (N : (ℝ × ℝ) × (ι → F) → ι → F) (z : (ℝ × ℝ) × (ι → F × F)) : ι → F × F :=
  pair (N (z.1, fst' z.2)) (fderiv ℝ N (z.1, fst' z.2) (dir 1 (snd' z.2)))

theorem contDiff_aug {N : (ℝ × ℝ) × (ι → F) → ι → F} (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (aug N) := by
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ι → F × F) => (z.1, fst' z.2) :=
    contDiff_fst.prodMk (contDiff_fst'.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ι → F × F) => dir 1 (snd' z.2) :=
    contDiff_const.prodMk (contDiff_snd'.comp contDiff_snd)
  exact contDiff_pair (hN.comp h1) (((smooth_fderiv hN).comp h1).clm_apply h2)

theorem Mild.augment {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 w0 : ℝ → ι → F}
    {u w : ℝ × ℝ → ι → F} (H : Mild v N u0 u) (W : Mild v (lin N u) w0 w)
    (hN : ContDiff ℝ ∞ N) :
    Mild v (aug N) (fun x => pair (u0 x) (w0 x)) (fun p => pair (u p) (w p)) := by
  obtain ⟨R, hR⟩ := H.bdd
  obtain ⟨R', hR'⟩ := W.bdd
  have cg := continuous_src hN.continuous H.cont
  have cw := continuous_src (continuous_lin hN H.cont) W.cont
  refine ⟨continuous_pi fun i => ((continuous_apply i).comp H.cont).prodMk
    ((continuous_apply i).comp W.cont),
    ⟨R + R', fun p => (norm_pair_le _ _).trans (add_le_add (hR p) (hR' p))⟩, fun p => ?_⟩
  funext i
  have e := ch_pair (v i) (f := fun q => src N u q i) (g := fun q => src (lin N u) w q i)
    ((continuous_apply i).comp cg) ((continuous_apply i).comp cw) p
  change (u p i, w p i) = (u0 _ i, w0 _ i) +
    ch (v i) (fun q => (src N u q i, src (lin N u) w q i)) p
  rw [e]
  exact Prod.ext (congrFun (H.eq p) i) (congrFun (W.eq p) i)

end

theorem contDiff_of_mild {ι : Type} [Fintype ι] (v : ι → ℝ) {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F} {u : ℝ × ℝ → ι → F},
      ContDiff ℝ ∞ N → (∀ p w, A < ‖p‖ → N (p, w) = 0) → ContDiff ℝ ∞ u0 →
      HasCompactSupport u0 → Mild v N u0 u → ContDiff ℝ n u := by
  induction n with
  | zero =>
    intro F _ _ _ N u0 u _ _ _ _ H
    exact contDiff_zero.2 H.cont
  | succ n ih =>
    intro F _ _ _ N u0 u hN hs h0 c0 H
    obtain ⟨G, C, hG, hs', T, H', -⟩ := H.cutoff hN hs
    obtain ⟨w, W, hx⟩ := H'.exists_xderiv hA hG hs' T h0 c0
    have hd : ContDiff ℝ ∞ (deriv u0) := (contDiff_infty_iff_deriv.1 h0).2
    have hU := ih (contDiff_aug hG)
      (fun p w h => by
        funext i; simp [aug, pair, hs' p _ h, fderiv_zero_of hs' h])
      (contDiff_pair h0 hd) (cs_pair c0) (H'.augment W hG)
    have hu : ContDiff ℝ n u := contDiff_fst'.comp hU
    have hw : ContDiff ℝ n w := contDiff_snd'.comp hU
    have hg : ContDiff ℝ n (src G u) :=
      (hG.of_le (mod_cast le_top)).comp (contDiff_id.prodMk hu)
    refine contDiff_succ_iff_fderiv_apply.2
      ⟨fun p => (H'.hasFDerivAt hG.continuous W.cont hx p).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n),
        fun y => ?_⟩
    simp only [(H'.hasFDerivAt hG.continuous W.cont hx _).fderiv, jac_apply]
    exact contDiff_pi.2 fun i =>
      (((contDiff_pi.1 hg i).sub ((contDiff_pi.1 hw i).const_smul (v i))).const_smul y.1).add
        ((contDiff_pi.1 hw i).const_smul y.2)

/-- **Mild solutions of smooth systems are smooth.** -/
theorem Mild.smooth {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {v : ι → ℝ} {A : ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F}
    {u0 : ℝ → ι → F} {u : ℝ × ℝ → ι → F} (hA : 0 ≤ A) (hN : ContDiff ℝ ∞ N)
    (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0) (h0 : ContDiff ℝ ∞ u0) (c0 : HasCompactSupport u0)
    (H : Mild v N u0 u) : ContDiff ℝ ∞ u :=
  contDiff_infty.2 fun n => contDiff_of_mild v hA n hN hs h0 c0 H

end

end WaveMapProof.Fwd
end

section
/-! ## From mild to classical solutions, and energy bounds -/

open Set Filter Topology Metric
open scoped ContDiff

namespace WaveMapProof.Fwd


noncomputable section

theorem cs_of_norm {X Y : Type} [NormedAddCommGroup X] [ProperSpace X] [Zero Y] {f : X → Y}
    {A : ℝ} (h : ∀ x, A < ‖x‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : X) A) fun x hx =>
    h x (by simpa using hx)

theorem hasDerivAt_cpt (c : ℝ) (p : ℝ × ℝ) (s : ℝ) : HasDerivAt (cpt c p) (1, c) s := by
  have h1 : HasDerivAt (fun s : ℝ => p.2 - c * (p.1 - s)) c s := by
    simpa using (((hasDerivAt_id s).const_sub p.1).const_mul c).const_sub p.2
  exact (hasDerivAt_id s).prodMk h1

theorem hasDerivAt_along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ)
    {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s => f (cpt c p s)) (fderiv ℝ f (cpt c p s) (1, c)) s :=
  (hf _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_cpt c p s)

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Characteristic derivatives of a field. -/
def chD (v : ι → ℝ) (u : ℝ × ℝ → ι → F) (p : ℝ × ℝ) : ι → F :=
  fun i => fderiv ℝ u p (1, v i) i

theorem Mild.chD_eq {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u : ℝ × ℝ → ι → F} (H : Mild v N u0 u) (hN : Continuous N) (hu : Differentiable ℝ u)
    (p : ℝ × ℝ) : chD v u p = src N u p := by
  funext i
  have h1 := hasDerivAt_along (v i) (differentiable_pi.1 hu i) p p.1
  rw [fderiv_apply (hu _), cpt_self] at h1
  have h2 := H.hasDerivAt_line hN i (p.2 - v i * p.1) p.1
  have e : ∀ s, p.2 - v i * p.1 + v i * s = p.2 - v i * (p.1 - s) := fun s => by ring
  simp only [e] at h2
  have h3 := h1.unique h2
  rw [show ((p.1, p.2 - v i * (p.1 - p.1)) : ℝ × ℝ) = p from cpt_self (v i) p] at h3
  exact h3

theorem Mild.init {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u : ℝ × ℝ → ι → F} (H : Mild v N u0 u) (x : ℝ) : u (0, x) = u0 x := by
  rw [H.eq]; funext i; simp [duh, free, chs]

/-- A classical solution on a dependence domain is a mild solution there. -/
theorem duh_of_chD {v : ι → ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F} {u0 : ℝ → ι → F}
    {u : ℝ × ℝ → ι → F} {D : Set (ℝ × ℝ)} (hD : Dep v D) (hN : Continuous N)
    (hu : Differentiable ℝ u) (h0 : ∀ p ∈ D, ∀ i, u (cpt (v i) p 0) i = free v u0 p i)
    (hd : ∀ p ∈ D, chD v u p = src N u p) {p : ℝ × ℝ} (hp : p ∈ D) :
    u p = duh v N u0 u p := by
  funext i
  have := ch_eq_sub (v i) (f := fun q => u q i) (g := fun q => src N u q i)
    ((continuous_apply i).comp (continuous_src hN hu.continuous)) p fun s hs => by
      have h1 := hasDerivAt_along (v i) (differentiable_pi.1 hu i) p s
      rw [fderiv_apply (hu _)] at h1
      have h2 : fderiv ℝ u (cpt (v i) p s) (1, v i) i = src N u (cpt (v i) p s) i :=
        congrFun (hd _ (hD p hp i s hs)) i
      simpa [h2] using h1
  change u p i = free v u0 p i + ch (v i) (fun q => src N u q i) p
  rw [this, h0 p hp i]; abel

end

/-! ### Energy -/

/-- Real inner product on `ℂ`. -/
def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

theorem continuous_dot {α : Type} [TopologicalSpace α] {f g : α → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => dot (f x) (g x) :=
  ((Complex.continuous_re.comp hf).mul (Complex.continuous_re.comp hg)).add
    ((Complex.continuous_im.comp hf).mul (Complex.continuous_im.comp hg))

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

theorem abs_dot_le (z w : ℂ) : |dot z w| ≤ ‖z‖ * ‖w‖ := by
  have : dot z w = ((starRingEnd ℂ) z * w).re := by simp [dot]
  rw [this]
  simpa using Complex.abs_re_le_norm ((starRingEnd ℂ) z * w)

theorem hasDerivAt_nsq {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * dot (f x) f') x := by
  have h1 : HasDerivAt (fun s => (f s).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have h2 : HasDerivAt (fun s => (f s).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  simp only [norm_sq_eq]
  convert (h1.mul h1).add (h2.mul h2) using 1
  unfold dot; ring

/-- The constant in the energy bound. -/
def egain (L A B η : ℝ) : ℝ := gain (2 * L + 1) A * (B ^ 2 + η ^ 2) + 1

section
variable {ι : Type} [Fintype ι]

/-- Masked squared norms. -/
def en (k : ι → ℝ) (u : ι → ℂ) : ι → ℝ := fun i => k i * ‖u i‖ ^ 2

/-- **Energy bound.** `k` is a mask with values in `{0, 1}`. If the effective growth `w` of
each selected component is linearly bounded by the selected components, these are bounded. -/
theorem energy_bound {v k : ι → ℝ} {N : (ℝ × ℝ) × (ι → ℂ) → ι → ℂ} {u0 : ℝ → ι → ℂ}
    {u : ℝ × ℝ → ι → ℂ} {A L B η : ℝ} (H : Mild v N u0 u) (hN : Continuous N)
    (hk : ∀ i, k i = 0 ∨ k i = 1) (hA : 0 ≤ A) (hL : 0 ≤ L) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hs : ∀ p w, A < |p.1| → N (p, w) = 0) (hb : ∀ x i, ‖u0 x i‖ ≤ B)
    (hw : ∀ p i, k i = 1 → ∃ w m : ℂ, dot (u p i) (src N u p i) = dot (u p i) w ∧
      ‖w‖ ≤ L * ‖m‖ + η ∧ ‖m‖ ^ 2 ≤ ‖en k (u p)‖) (p : ℝ × ℝ) (i : ι) (hi : k i = 1) :
    ‖u p i‖ ≤ egain L A B η := by
  obtain ⟨R, hR⟩ := H.bdd
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have cg := continuous_src hN H.cont
  let g : ℝ × ℝ → ι → ℝ := fun q j => k j * (2 * dot (u q j) (src N u q j))
  have cg' : Continuous g := continuous_pi fun j => continuous_const.mul (continuous_const.mul
    (continuous_dot ((continuous_apply j).comp H.cont) ((continuous_apply j).comp cg)))
  have hle : ∀ q j, k j = 1 → ‖u q j‖ ^ 2 ≤ ‖en k (u q)‖ := fun q j hj => by
    have := norm_le_pi_norm (en k (u q)) j
    rwa [en, hj, one_mul, Real.norm_of_nonneg (by positivity)] at this
  have key := stabU v (d := fun q => en k (u q)) (g := g) (L := 2 * L + 1) (ε := B ^ 2)
    (η := η ^ 2) (M := R ^ 2) hA (by positivity) (by positivity) (by positivity) cg'
    (fun q hq => by funext j; simp [g, src, hs q _ hq, dot])
    (fun q => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rcases hk j with h | h
      · simp [en, h]; positivity
      · rw [en, h, one_mul, Real.norm_of_nonneg (by positivity)]
        gcongr; exact (norm_le_pi_norm _ j).trans (hR q))
    (fun q => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      have e := ch_eq_sub (v j) (f := fun q => en k (u q) j) (g := fun q => g q j)
        ((continuous_apply j).comp cg') q fun s _ => by
          have h2 := (hasDerivAt_nsq (H.hasDerivAt_line hN j (q.2 - v j * q.1) s)).const_mul (k j)
          have e : ∀ s, q.2 - v j * q.1 + v j * s = q.2 - v j * (q.1 - s) := fun s => by ring
          simp only [e] at h2
          exact h2
      change ‖en k (u q) j - ch (v j) (fun q => g q j) q‖ ≤ _
      rw [e, sub_sub_cancel]
      have : u (cpt (v j) q 0) j = u0 (q.2 - v j * (q.1 - 0)) j := by
        simp only [cpt]; rw [H.init]
      rw [en, this]
      rcases hk j with h | h
      · simp [h]; positivity
      · rw [h, one_mul, Real.norm_of_nonneg (by positivity)]
        gcongr; exact hb _ _)
    (fun q => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
      rcases hk j with h | h
      · simp only [g, h, zero_mul, norm_zero]; positivity
      · obtain ⟨w, m, e1, e2, e3⟩ := hw q j h
        have e4 := hle q j h
        have e5 := abs_dot_le (u q j) w
        rw [← e1] at e5
        have e6 := mul_le_mul_of_nonneg_left e2 (norm_nonneg (u q j))
        simp only [g, h, one_mul, Real.norm_eq_abs, abs_mul, abs_two]
        have e7 : ‖u q j‖ * ‖m‖ ≤ ‖en k (u q)‖ := by nlinarith [sq_nonneg (‖u q j‖ - ‖m‖)]
        have e8 := mul_le_mul_of_nonneg_left e7 hL
        nlinarith [sq_nonneg (‖u q j‖ - η)]) p
  have := (hle p i hi).trans key
  unfold egain
  nlinarith [sq_nonneg (‖u p i‖ - 1), norm_nonneg (u p i)]

end

end

end WaveMapProof.Fwd
end

section
/-! ## The global solver for the covariant characteristic system -/

open Set Filter Topology Metric WaveMapProof.Frame
open scoped ContDiff

namespace WaveMapProof.Fwd


noncomputable section

abbrev CovV := Fin 3 → ℂ

def toV (u : St) : CovV := ![u.1, u.2.1, u.2.2]
def ofV (u : CovV) : St := (u 0, u 1, u 2)
def spd : Fin 3 → ℝ := ![-1, 1, 1]

@[simp] theorem ofV_toV (u : St) : ofV (toV u) = u := rfl
@[simp] theorem toV_ofV (u : CovV) : toV (ofV u) = u := by funext i; fin_cases i <;> rfl
@[simp] theorem toV_zero : toV 0 = 0 := by funext i; fin_cases i <;> rfl

theorem spd_abs (i : Fin 3) : |spd i| = 1 := by fin_cases i <;> simp [spd]

section conv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}

theorem contDiff_toV {f : E → St} (h : ContDiff ℝ n f) : ContDiff ℝ n fun x => toV (f x) :=
  contDiff_pi.2 fun i => by
    fin_cases i
    exacts [h.fst, h.snd.fst, h.snd.snd]

theorem contDiff_ofV {f : E → CovV} (h : ContDiff ℝ n f) : ContDiff ℝ n fun x => ofV (f x) :=
  (contDiff_pi.1 h 0).prodMk ((contDiff_pi.1 h 1).prodMk (contDiff_pi.1 h 2))

theorem cd_ofReal {f : E → ℝ} (h : ContDiff ℝ n f) : ContDiff ℝ n fun x => (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp h

theorem cd_re {f : E → ℂ} (h : ContDiff ℝ n f) : ContDiff ℝ n fun x => (f x).re :=
  Complex.reCLM.contDiff.comp h

theorem cd_im {f : E → ℂ} (h : ContDiff ℝ n f) : ContDiff ℝ n fun x => (f x).im :=
  Complex.imCLM.contDiff.comp h

end conv

theorem continuous_toV {E : Type} [TopologicalSpace E] {f : E → St} (h : Continuous f) :
    Continuous fun x => toV (f x) :=
  continuous_pi fun i => by
    fin_cases i
    exacts [h.fst, h.snd.fst, h.snd.snd]

/-- The covariant field in coordinates. -/
def fld (c : ℝ × ℝ → ℝ) (y0 : ℝ) (S : ℝ × ℝ → St) (z : (ℝ × ℝ) × CovV) : CovV :=
  toV (covN (c z.1) y0 (ofV z.2) + S z.1)

theorem fld0 (c : ℝ × ℝ → ℝ) (y0 : ℝ) (S : ℝ × ℝ → St) (p : ℝ × ℝ) (u : CovV) :
    fld c y0 S (p, u) 0 = (c p : ℂ) * (-u 1 - Complex.I * ((u 1).re : ℂ) * u 0) + (S p).1 := rfl
theorem fld1 (c : ℝ × ℝ → ℝ) (y0 : ℝ) (S : ℝ × ℝ → St) (p : ℝ × ℝ) (u : CovV) :
    fld c y0 S (p, u) 1 = (c p : ℂ) * (u 0 - Complex.I * ((u 0).re : ℂ) * u 1) + (S p).2.1 := rfl
theorem fld2 (c : ℝ × ℝ → ℝ) (y0 : ℝ) (S : ℝ × ℝ → St) (p : ℝ × ℝ) (u : CovV) :
    fld c y0 S (p, u) 2 = ((c p * ((u 2).im + y0) : ℝ) : ℂ) * u 0 + (S p).2.2 := rfl

theorem contDiff_fld {c : ℝ × ℝ → ℝ} (y0 : ℝ) {S : ℝ × ℝ → St} (hc : ContDiff ℝ ∞ c)
    (hS : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (fld c y0 S) := by
  have c' : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × CovV => c z.1 := hc.comp contDiff_fst
  have S' : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × CovV => S z.1 := hS.comp contDiff_fst
  have a : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × CovV => z.2 0 := contDiff_pi.1 contDiff_snd 0
  have b : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × CovV => z.2 1 := contDiff_pi.1 contDiff_snd 1
  have Z : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × CovV => z.2 2 := contDiff_pi.1 contDiff_snd 2
  have hI : ContDiff ℝ ∞ fun _ : (ℝ × ℝ) × CovV => Complex.I := contDiff_const
  exact contDiff_toV (f := fun z : (ℝ × ℝ) × CovV => covN (c z.1) y0 (ofV z.2) + S z.1)
    ((((cd_ofReal c').mul (b.neg.sub ((hI.mul (cd_ofReal (cd_re b))).mul a))).prodMk
      (((cd_ofReal c').mul (a.sub ((hI.mul (cd_ofReal (cd_re a))).mul b))).prodMk
        ((cd_ofReal (c'.mul ((cd_im Z).add contDiff_const))).mul a))).add S')

/-- Hypotheses of the solver. -/
structure CovHyp (A : ℝ) (c : ℝ × ℝ → ℝ) (S : ℝ × ℝ → St) (X0 : ℝ → St) : Prop where
  hA : 0 < A
  hc : ContDiff ℝ ∞ c
  hS : ContDiff ℝ ∞ S
  hX : ContDiff ℝ ∞ X0
  supp : ∀ p : ℝ × ℝ, A ≤ |p.1| ∨ A ≤ |p.2| → c p = 0 ∧ S p = 0
  supp0 : ∀ x : ℝ, A ≤ |x| → X0 x = 0

/-- Local uniqueness for smooth fields. -/
theorem Mild.unique_on {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {v : ι → ℝ} {A : ℝ} {N : (ℝ × ℝ) × (ι → F) → ι → F}
    {u0 : ℝ → ι → F} {u w : ℝ × ℝ → ι → F} {D : Set (ℝ × ℝ)} (U : Mild v N u0 u) (hA : 0 ≤ A)
    (hN : ContDiff ℝ ∞ N) (hs : ∀ p w, A < ‖p‖ → N (p, w) = 0) (hD : Dep v D)
    (cD : IsCompact D) (cw : Continuous w) (ew : ∀ p ∈ D, w p = duh v N u0 w p) :
    ∀ p ∈ D, u p = w p := by
  obtain ⟨R, hR⟩ := U.bdd
  obtain ⟨R', hR'⟩ := cD.exists_bound_of_continuousOn cw.continuousOn
  obtain ⟨G, hG, cG, -, eG⟩ := exists_cutoff hN
    (cD.prod (isCompact_closedBall (0 : ι → F) (max R R')))
  obtain ⟨C, T⟩ := exists_taylorB hG cG
  have g1 : ∀ p ∈ D, ∀ z : ι → F, ‖z‖ ≤ max R R' → G (p, z) = N (p, z) := fun p hp z hz =>
    (eG (p, z) ⟨hp, mem_closedBall_zero_iff.2 hz⟩).eq_of_nhds
  have hl : ∀ p ∈ D, ‖N (p, u p) - N (p, w p)‖ ≤ C * ‖u p - w p‖ := fun p hp => by
    have := T.lip (p, w p) (p, u p)
    rwa [g1 p hp _ ((hR p).trans (le_max_left _ _)), g1 p hp _ ((hR' p hp).trans (le_max_right _ _)),
      show ((p, u p) : (ℝ × ℝ) × (ι → F)) - (p, w p) = dir 0 (u p - w p) by
        ext <;> simp [dir], norm_dir_zero] at this
  exact mild_unique v hD (M := R + R') hA T.nonneg hN.continuous
    (fun p w h => hs p w (lt_norm_of_fst h)) U.cont cw
    (fun p hp => norm_sub_le_of_le (hR p) (hR' p hp)) (fun p _ => U.eq p) ew hl

section
variable {A y0 : ℝ} {c : ℝ × ℝ → ℝ} {S : ℝ × ℝ → St} {X0 : ℝ → St}

theorem CovHyp.zero (H : CovHyp A c S X0) {p : ℝ × ℝ} (h : A < ‖p‖) : c p = 0 ∧ S p = 0 := by
  refine H.supp p ?_
  rw [Prod.norm_def, lt_max_iff] at h
  exact h.imp le_of_lt le_of_lt

theorem CovHyp.fld_zero (H : CovHyp A c S X0) (y0 : ℝ) (p : ℝ × ℝ) (w : CovV) (h : A < ‖p‖) :
    fld c y0 S (p, w) = 0 := by
  obtain ⟨h1, h2⟩ := H.zero h
  funext i; fin_cases i <;> simp [fld, toV, h1, h2, covN]

theorem CovHyp.cs0 (H : CovHyp A c S X0) : HasCompactSupport fun x => toV (X0 x) :=
  cs_of_norm (A := A) fun x hx => by simp [H.supp0 x hx.le]

/-! ### A priori bound -/

theorem dot_rot (r k s : ℝ) (z b e : ℂ) :
    dot z (r • ((k : ℂ) * (b - Complex.I * (s : ℂ) * z) + e)) = dot z (r • ((k : ℂ) * b + e)) := by
  simp [dot]; ring

theorem norm_eff_le {r k C B : ℝ} {b e : ℂ} (hr : |r| ≤ 1) (hk : |k| ≤ C) (he : ‖e‖ ≤ B) :
    ‖r • ((k : ℂ) * b + e)‖ ≤ C * ‖b‖ + B := by
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) hr).trans (norm_add_le_of_le ?_ he)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr

theorem sq_le_en {k : Fin 3 → ℝ} (u : CovV) {i : Fin 3} (h : k i = 1) :
    ‖u i‖ ^ 2 ≤ ‖en k u‖ := by
  have := norm_le_pi_norm (en k u) i
  rwa [en, h, one_mul, Real.norm_of_nonneg (by positivity)] at this

/-- A priori bound, uniform over cutoffs `ψ` with values in `[-1, 1]`. -/
theorem CovHyp.apriori (H : CovHyp A c S X0) (y0 : ℝ) : ∃ R, ∀ ψ : CovV → ℝ,
    (∀ u, |ψ u| ≤ 1) → Continuous ψ → ∀ u,
    Mild spd (fun z => ψ z.2 • fld c y0 S z) (fun x => toV (X0 x)) u → ∀ p, ‖u p‖ ≤ R := by
  obtain ⟨C, hC, bc⟩ := exists_bound_cs H.hc.continuous (cs_of_norm fun p h => (H.zero h).1)
  obtain ⟨B1, hB1, bS⟩ := exists_bound_cs (continuous_toV H.hS.continuous)
    (cs_of_norm (A := A) fun p h => by simp [(H.zero h).2])
  obtain ⟨B, hB, b0⟩ := exists_bound_cs (continuous_toV H.hX.continuous) H.cs0
  have bc' : ∀ p, |c p| ≤ C := bc
  have bS' : ∀ p i, ‖toV (S p) i‖ ≤ B1 := fun p i => (norm_le_pi_norm _ i).trans (bS p)
  have b0' : ∀ x i, ‖toV (X0 x) i‖ ≤ B := fun x i => (norm_le_pi_norm _ i).trans (b0 x)
  have hs : ∀ p w, A < |p.1| → fld c y0 S (p, w) = 0 := fun p w h =>
    H.fld_zero y0 p w (lt_norm_of_fst h)
  have hA := H.hA.le
  set M := egain C A B B1 with hM
  have hM0 : 0 ≤ M := by rw [hM, egain]; have := gain_pos (2 * C + 1) A; positivity
  set M2 := egain (C * M) A B (C * |y0| * M + B1) with hM2
  have hM20 : 0 ≤ M2 := by rw [hM2, egain]; have := gain_pos (2 * (C * M) + 1) A; positivity
  refine ⟨M + M2, fun ψ hψ cψ u U p => ?_⟩
  have cN : Continuous fun z : (ℝ × ℝ) × CovV => ψ z.2 • fld c y0 S z :=
    (cψ.comp continuous_snd).smul (contDiff_fld y0 H.hc H.hS).continuous
  have hs' : ∀ p w, A < |p.1| → ψ w • fld c y0 S (p, w) = 0 := fun p w h => by simp [hs p w h]
  let k : Fin 3 → ℝ := ![1, 1, 0]
  have k0 : k 0 = 1 := rfl
  have k1 : k 1 = 1 := rfl
  have e1 := energy_bound (k := k) U cN (fun i => by fin_cases i <;> simp [k]) hA hC hB hB1 hs'
    b0' fun q i hi => by
      fin_cases i
      · refine ⟨ψ (u q) • ((c q : ℂ) * (-u q 1) + (S q).1), u q 1, dot_rot _ _ _ _ _ _, ?_,
          sq_le_en _ k1⟩
        rw [← norm_neg (u q 1)]; exact norm_eff_le (hψ (u q)) (bc' q) (bS' q 0)
      · exact ⟨_, u q 0, dot_rot _ _ _ _ _ _, norm_eff_le (hψ (u q)) (bc' q) (bS' q 1),
          sq_le_en _ k0⟩
      · exact absurd hi (by simp [k])
  let k' : Fin 3 → ℝ := ![0, 0, 1]
  have k2 : k' 2 = 1 := rfl
  have e2 := energy_bound (k := k') (L := C * M) (η := C * |y0| * M + B1) U cN
    (fun i => by fin_cases i <;> simp [k']) hA (by positivity) hB (by positivity) hs'
    b0' fun q i hi => by
      have : i = 2 := by fin_cases i <;> simp [k'] at hi ⊢
      subst this
      refine ⟨_, u q 2, rfl, ?_, sq_le_en _ k2⟩
      change ‖ψ (u q) • fld c y0 S (q, u q) 2‖ ≤ _
      rw [fld2, norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hψ _)).trans
        ((norm_add_le_of_le le_rfl (bS' q 2)).trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have a1 : ‖u q 0‖ ≤ M := e1 q 0 k0
      have a2 : |(u q 2).im + y0| ≤ ‖u q 2‖ + |y0| :=
        (abs_add_le _ _).trans (by gcongr; exact Complex.abs_im_le_norm _)
      calc _ ≤ C * (‖u q 2‖ + |y0|) * M + B1 := by gcongr; exact bc' q
        _ = _ := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  fin_cases i
  · exact (e1 p 0 k0).trans (by linarith)
  · exact (e1 p 1 k1).trans (by linarith)
  · exact (e2 p 2 k2).trans (by linarith)

theorem CovHyp.exists_mild (H : CovHyp A c S X0) (y0 : ℝ) :
    ∃ u, Mild spd (fld c y0 S) (fun x => toV (X0 x)) u := by
  obtain ⟨R, hR⟩ := H.apriori y0
  obtain ⟨ψ, hψ, hr, h1, cψ, -⟩ :=
    (isCompact_closedBall (0 : CovV) R).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hψ1 : ∀ u, |ψ u| ≤ 1 := fun u => by
    have := hr (mem_range_self u); rw [abs_of_nonneg this.1]; exact this.2
  let N : (ℝ × ℝ) × CovV → CovV := fun z => ψ z.2 • fld c y0 S z
  have hN : ContDiff ℝ ∞ N := (hψ.comp contDiff_snd).smul (contDiff_fld y0 H.hc H.hS)
  have hs : ∀ p w, A < ‖p‖ → N (p, w) = 0 := fun p w h => by simp [N, H.fld_zero y0 p w h]
  have cN : HasCompactSupport N :=
    HasCompactSupport.intro ((isCompact_closedBall (0 : ℝ × ℝ) A).prod cψ) fun z hz => by
      by_cases h : A < ‖z.1‖
      · exact hs z.1 z.2 h
      · have : ψ z.2 = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
          hz ⟨mem_closedBall_zero_iff.2 (not_lt.1 h), h'⟩
        simp [N, this]
  obtain ⟨C, T⟩ := exists_taylorB hN cN
  obtain ⟨B, hB, b0⟩ := exists_bound_cs (continuous_toV H.hX.continuous) H.cs0
  obtain ⟨u, U⟩ := (lipField_of_cs H.hA.le hN.continuous hs T).exists_mild spd
    (continuous_toV H.hX.continuous) hB b0
  have e : src N u = src (fld c y0 S) u := by
    funext p
    have : ψ (u p) = 1 := interior_subset (h1 (mem_closedBall_zero_iff.2 (hR ψ hψ1 hψ.continuous u U p)))
    simp [src, N, this]
  exact ⟨u, U.cont, U.bdd, fun p => by rw [duh, ← e]; exact U.eq p⟩

/-! ### Translation and uniqueness -/

theorem chD_toV {X : ℝ × ℝ → St} (hX : Differentiable ℝ X) (p : ℝ × ℝ) :
    chD spd (fun q => toV (X q)) p = toV (covD X p) := by
  have key : ∀ (i : Fin 3) (L : St →L[ℝ] ℂ), (∀ z, toV z i = L z) →
      chD spd (fun q => toV (X q)) p i = L (fderiv ℝ X p (1, spd i)) := fun i L hL => by
    have h := (L.hasFDerivAt.comp p (hX p).hasFDerivAt).fderiv
    have d : DifferentiableAt ℝ (fun q => toV (X q)) p :=
      (contDiff_toV (n := 1) contDiff_id).differentiable one_ne_zero _ |>.comp p (hX p)
    have h' := fderiv_apply d i
    simp only [hL] at h'
    exact congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M (1, spd i)) (h'.symm.trans h)
  funext i
  fin_cases i
  · exact key 0 (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)) fun _ => rfl
  · exact key 1 ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))
      fun _ => rfl
  · exact key 2 ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)))
      fun _ => rfl

theorem covD_ofV {u : ℝ × ℝ → CovV} (hu : Differentiable ℝ u) (p : ℝ × ℝ) :
    covD (fun q => ofV (u q)) p = ofV (chD spd u p) := by
  have d : Differentiable ℝ fun q => ofV (u q) :=
    ((contDiff_ofV (n := 1) contDiff_id).differentiable one_ne_zero).comp hu
  have := chD_toV d p
  simp only [toV_ofV] at this
  rw [this, ofV_toV]

theorem dep_tri (t x : ℝ) : Dep spd (tri t x) := by
  rintro p ⟨h0, h1, h2⟩ i s hs
  rw [uIcc_of_le h0] at hs
  refine ⟨hs.1, hs.2.trans h1, ?_⟩
  change |p.2 - spd i * (p.1 - s) - x| ≤ t - s
  have := abs_sub (p.2 - x) (spd i * (p.1 - s))
  rw [abs_mul, spd_abs, one_mul, abs_of_nonneg (sub_nonneg.2 hs.2),
    show p.2 - x - spd i * (p.1 - s) = p.2 - spd i * (p.1 - s) - x by ring] at this
  linarith

theorem isCompact_tri (t x : ℝ) : IsCompact (tri t x) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall (x := ((0 : ℝ), x))
    (r := t)).subset fun p hp => ?_)
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le (f := fun p : ℝ × ℝ => |p.2 - x|) (g := fun p => t - p.1)
          (by fun_prop) (by fun_prop)))
  · obtain ⟨h0, h1, h2⟩ := hp
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_of_nonneg h0]
    exact max_le h1 (by linarith)

theorem CovHyp.eq_of_covAt (H : CovHyp A c S X0) {u : ℝ × ℝ → CovV}
    (U : Mild spd (fld c y0 S) (fun x => toV (X0 x)) u) {Y : ℝ × ℝ → St} {t x : ℝ}
    (ht : 0 ≤ t) (hY : ContDiff ℝ ∞ Y) (h0 : ∀ y, |y - x| ≤ t → Y (0, y) = X0 y)
    (hd : ∀ p ∈ tri t x, CovAt c y0 S Y p) : ofV (u (t, x)) = Y (t, x) := by
  let w : ℝ × ℝ → CovV := fun q => toV (Y q)
  have dw : Differentiable ℝ w := diff_of_smooth (contDiff_toV hY)
  have cN := (contDiff_fld y0 H.hc H.hS).continuous
  have ew : ∀ p ∈ tri t x, w p = duh spd (fld c y0 S) (fun x => toV (X0 x)) w p := fun p hp =>
    duh_of_chD (dep_tri t x) cN dw (fun q hq i => by
      have := (dep_tri t x q hq i 0 left_mem_uIcc).2.2
      simp only [cpt, sub_zero] at this ⊢
      simp only [w, free, h0 _ this])
      (fun q hq => (chD_toV (diff_of_smooth hY) q).trans (congrArg toV (hd q hq))) hp
  have := U.unique_on H.hA.le (contDiff_fld y0 H.hc H.hS) (H.fld_zero y0) (dep_tri t x)
    (isCompact_tri t x) dw.continuous ew (t, x) ⟨ht, le_rfl, by simp⟩
  rw [this]; rfl

end

/-- **The global solver.** -/
theorem covSolver : WaveMapProof.Frame.CovSolver := by
  intro A y0 c S X0 hA hc hS hX hs hs0
  have H : CovHyp A c S X0 := ⟨hA, hc, hS, hX, hs, hs0⟩
  obtain ⟨u, U⟩ := H.exists_mild y0
  have hN := contDiff_fld y0 hc hS
  have hu := U.smooth hA.le hN (H.fld_zero y0) (contDiff_toV hX) H.cs0
  refine ⟨fun p => ofV (u p), contDiff_ofV hu, fun x => by simp [U.init], fun p => ?_,
    fun Y t x ht hY h0 hd => H.eq_of_covAt U ht hY h0 hd⟩
  rw [CovAt, covD_ofV (diff_of_smooth hu), U.chD_eq hN.continuous (diff_of_smooth hu)]
  rfl

end

end WaveMapProof.Fwd
end

end
