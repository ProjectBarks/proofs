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

public import HyperbolicWaveMap.Continuation

/-!
# Solutions regular at the light cone

Perturbed families of Briot–Bouquet solutions and the family regular at the light cone.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section

/-! ## Perturbed families of Briot–Bouquet solutions

`G p ρ z u = δ p • f z + z • E z u + ρ • N p z u`, with `E` linear. -/

open Set Filter Topology Metric

namespace WaveMapProof.Bwd

noncomputable section

/-- Data for a perturbed family. -/
structure Fam (r0 : ℝ) (f : ℂ → V3 ℂ) (E : ℂ → V3 ℂ → V3 ℂ) (N : V3 ℂ → ℂ → V3 ℂ → V3 ℂ) :
    Prop where
  r0_pos : 0 < r0
  sf : Smooth2 r0 fun z (_ : V3 ℂ) => f z
  sE : Smooth2 r0 E
  sN : Smooth2 r0 fun z (q : V3 ℂ × V3 ℂ) => N q.1 z q.2
  lin : ∀ (c z : ℂ) u, E z (c • u) = c • E z u
  rf : ∀ t : ℝ, f t ∈ Re3
  rE : Real2 E
  rN : ∀ p : V3 ℝ, Real2 (N (cx p))

def gF (f : ℂ → V3 ℂ) (E : ℂ → V3 ℂ → V3 ℂ) (N : V3 ℂ → ℂ → V3 ℂ → V3 ℂ) (d ρ : ℂ) (p : V3 ℂ)
    (z : ℂ) (u : V3 ℂ) : V3 ℂ := d • f z + z • E z u + ρ • N p z u

lemma re3_add {a b : V3 ℂ} (ha : a ∈ Re3) (hb : b ∈ Re3) : a + b ∈ Re3 := by
  change imL _ = 0; rw [map_add, show imL a = 0 from ha, show imL b = 0 from hb, add_zero]

lemma re3_smul (c : ℝ) {a : V3 ℂ} (ha : a ∈ Re3) : (c : ℂ) • a ∈ Re3 := by
  change imL _ = 0; rw [Complex.coe_smul, map_smul, show imL a = 0 from ha, smul_zero]

variable {r0 : ℝ} {f : ℂ → V3 ℂ} {E : ℂ → V3 ℂ → V3 ℂ} {N : V3 ℂ → ℂ → V3 ℂ → V3 ℂ}

lemma Fam.smooth (F : Fam r0 f E N) (d ρ : ℂ) (p : V3 ℂ) : Smooth2 r0 (gF f E N d ρ p) := by
  intro z hz u
  have h1 := F.sf z hz u
  have h2 := F.sE z hz u
  have h3 : ContDiffAt ℂ 1 (fun q : ℂ × V3 ℂ => N p q.1 q.2) (z, u) :=
    ContDiffAt.comp (g := fun q : ℂ × V3 ℂ × V3 ℂ => N q.2.1 q.1 q.2.2)
      (f := fun q : ℂ × V3 ℂ => (q.1, p, q.2)) (z, u) (F.sN z hz (p, u)) (by fun_prop)
  exact ((h1.const_smul d).add (contDiffAt_fst.smul h2)).add (h3.const_smul ρ)

lemma Fam.real (F : Fam r0 f E N) (d ρ : ℝ) (p : V3 ℝ) : Real2 (gF f E N d ρ (cx p)) :=
  fun t u => re3_add (re3_add (re3_smul d (F.rf t)) (re3_smul t (F.rE t u)))
    (re3_smul ρ (F.rN p t u))

lemma norm_rsmul_le {ρ C : ℝ} {a : V3 ℂ} (hρ : 0 ≤ ρ) (h : ‖a‖ ≤ C) : ‖(ρ : ℂ) • a‖ ≤ ρ * C := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ]
  exact mul_le_mul_of_nonneg_left h hρ

lemma norm_rsmul_sub_le {ρ C d : ℝ} {a b : V3 ℂ} (hρ : 0 ≤ ρ) (h : ‖a - b‖ ≤ C * d) :
    ‖(ρ : ℂ) • a - (ρ : ℂ) • b‖ ≤ ρ * C * d := by
  rw [← smul_sub, mul_assoc]; exact norm_rsmul_le hρ h

/-- The `BB` hypotheses for one member of the family. -/
lemma Fam.bb {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M r R A0 A1 A3 : ℝ}
    (F : Fam r0 f E N) (hK : RKernel K A M) (hr : 0 < r) (hrl : r < r0) (hR0 : 0 ≤ R)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA3 : 0 ≤ A3)
    (hf : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ A0)
    (he : ∀ z ∈ closedBall (0:ℂ) r, ∀ u, ‖u‖ ≤ R → ‖E z u‖ ≤ A1)
    (hel : ∀ z ∈ closedBall (0:ℂ) r, ∀ u u', ‖u‖ ≤ R → ‖u'‖ ≤ R → ‖E z u - E z u'‖ ≤ A1 * ‖u - u'‖)
    (hn : ∀ z ∈ closedBall (0:ℂ) r, ∀ q u : V3 ℂ, ‖q‖ ≤ 1 → ‖u‖ ≤ R → ‖N q z u‖ ≤ A3)
    (hnl : ∀ z ∈ closedBall (0:ℂ) r, ∀ q q' u u' : V3 ℂ, ‖q‖ ≤ 1 → ‖q'‖ ≤ 1 → ‖u‖ ≤ R →
      ‖u'‖ ≤ R → ‖N q z u - N q' z u'‖ ≤ A3 * max ‖q - q'‖ ‖u - u'‖)
    {d ρ : ℝ} {p : V3 ℝ} (hd : |d| ≤ 1) (hρ : 0 ≤ ρ) (hp : ‖p‖ ≤ 1)
    (hc : M * (r * A1 + ρ * A3) ≤ 1/2) (hi : M * (A0 + r * A1 + ρ * A3) ≤ R) :
    BB K A M r R (r * A1 + ρ * A3) (A0 + r * A1 + ρ * A3) (gF f E N d ρ (cx p)) Re3 := by
  have hq : ‖cx p‖ ≤ 1 := by rwa [norm_cx]
  refine hK.bb (F.smooth _ _ _) (F.real d ρ p) hr hrl hR0 (by positivity) hc hi ?_ ?_
  · intro z hz u hu
    refine norm_add_le_of_le (norm_add_le_of_le ?_ (norm_smul_le' hz (he z hz u hu)))
      (norm_rsmul_le hρ (hn z hz _ u hq hu))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (hf z hz)
  · intro z hz u u' hu hu'
    have h2 := hnl z hz _ _ u u' hq hq hu hu'
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)] at h2
    rw [gF, gF, add_sub_add_comm, add_sub_add_left_eq_sub, add_mul]
    exact norm_add_le_of_le (norm_smul_sub_le hz (hel z hz u u' hu hu')) (norm_rsmul_sub_le hρ h2)



/-- Constants for the family. -/
structure FamC (r0 M r R A0 A1 A3 ρ0 : ℝ) (f : ℂ → V3 ℂ) (E : ℂ → V3 ℂ → V3 ℂ)
    (N : V3 ℂ → ℂ → V3 ℂ → V3 ℂ) : Prop where
  hr : 0 < r
  hrl : r < r0
  hR0 : 0 ≤ R
  hA0 : 0 ≤ A0
  hA1 : 0 ≤ A1
  hA3 : 0 ≤ A3
  hρ0 : 0 < ρ0
  hf : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ A0
  he : ∀ z ∈ closedBall (0:ℂ) r, ∀ u, ‖u‖ ≤ R → ‖E z u‖ ≤ A1
  hel : ∀ z ∈ closedBall (0:ℂ) r, ∀ u u', ‖u‖ ≤ R → ‖u'‖ ≤ R → ‖E z u - E z u'‖ ≤ A1 * ‖u - u'‖
  hn : ∀ z ∈ closedBall (0:ℂ) r, ∀ q u : V3 ℂ, ‖q‖ ≤ 1 → ‖u‖ ≤ R → ‖N q z u‖ ≤ A3
  hnl : ∀ z ∈ closedBall (0:ℂ) r, ∀ q q' u u' : V3 ℂ, ‖q‖ ≤ 1 → ‖q'‖ ≤ 1 → ‖u‖ ≤ R →
      ‖u'‖ ≤ R → ‖N q z u - N q' z u'‖ ≤ A3 * max ‖q - q'‖ ‖u - u'‖
  hc : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ0 → M * (r * A1 + ρ * A3) ≤ 1/2
  hi : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ0 → M * (A0 + r * A1 + ρ * A3) ≤ R

lemma small_aux {M r A : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h : r * ((M + 1) * A) ≤ 1/4) : r * A ≤ 1/4 ∧ M * (r * A) ≤ 1/4 := by
  have := mul_nonneg hr hA
  have := mul_nonneg hM this
  constructor <;> nlinarith

lemma Fam.consts (F : Fam r0 f E N) {M : ℝ} (hM : 0 ≤ M) :
    ∃ r R A0 A1 A3 ρ0, FamC r0 M r R A0 A1 A3 ρ0 f E N := by
  have hr0 := F.r0_pos
  obtain ⟨r1, hr1, hr1l⟩ : ∃ r1, 0 < r1 ∧ r1 < r0 := ⟨r0 / 2, by linarith, by linarith⟩
  obtain ⟨A0, hA0, hf0, -⟩ := F.sf.bounds hr1l 0
  obtain ⟨R, hR⟩ : ∃ R, R = M * (A0 + 1) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨A1, hA1, he, hel⟩ := F.sE.bounds hr1l R
  obtain ⟨A3, hA3, hn, hnl⟩ := F.sN.bounds hr1l (R + 1)
  obtain ⟨r, hr, hrr, hs1⟩ := exists_small (C := (M + 1) * A1) (ε := 1/4) hr1
    (by positivity) (by norm_num)
  obtain ⟨ρ0, hρ0, -, hs2⟩ := exists_small (r1 := 1) (C := (M + 1) * A3) (ε := 1/4)
    one_pos (by positivity) (by norm_num)
  obtain ⟨a1, a2⟩ := small_aux hM hr.le hA1 hs1
  have hs3 : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ0 → ρ * A3 ≤ 1/4 ∧ M * (ρ * A3) ≤ 1/4 := fun ρ h0 h1 =>
    small_aux hM h0 hA3 ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans hs2)
  have hsub : closedBall (0:ℂ) r ⊆ closedBall 0 r1 := closedBall_subset_closedBall hrr
  have hq : ∀ q u : V3 ℂ, ‖q‖ ≤ 1 → ‖u‖ ≤ R → ‖(q, u)‖ ≤ R + 1 := fun q u h1 h2 => by
    rw [Prod.norm_mk]; exact max_le (by linarith) (by linarith)
  refine ⟨r, R, A0, A1, A3, ρ0, hr, hrr.trans_lt hr1l, hR0, hA0, hA1, hA3, hρ0,
    fun z hz => hf0 z (hsub hz) 0 (by simp), fun z hz => he z (hsub hz),
    fun z hz => hel z (hsub hz), fun z hz q u h1 h2 => hn z (hsub hz) _ (hq q u h1 h2),
    fun z hz q q' u u' h1 h2 h3 h4 => ?_, fun ρ h0 h1 => ?_, fun ρ h0 h1 => ?_⟩
  · have := hnl z (hsub hz) _ _ (hq q u h1 h3) (hq q' u' h2 h4)
    rwa [Prod.norm_def] at this
  · have := (hs3 ρ h0 h1).2; linarith
  · have := (hs3 ρ h0 h1).1
    rw [hR]; exact mul_le_mul_of_nonneg_left (by linarith) hM

variable {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M r R A0 A1 A3 ρ0 : ℝ}

lemma FamC.bb (F : Fam r0 f E N) (hK : RKernel K A M) (C : FamC r0 M r R A0 A1 A3 ρ0 f E N)
    {d ρ : ℝ} {p : V3 ℝ} (hd : |d| ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ0) (hp : ‖p‖ ≤ 1) :
    BB K A M r R (r * A1 + ρ * A3) (A0 + r * A1 + ρ * A3) (gF f E N d ρ (cx p)) Re3 :=
  F.bb hK C.hr C.hrl C.hR0 C.hA0 C.hA1 C.hA3 C.hf C.he C.hel C.hn C.hnl hd hρ hp
    (C.hc ρ hρ hρ') (C.hi ρ hρ hρ')

lemma FamC.approx (F : Fam r0 f E N) (hK : RKernel K A M)
    (C : FamC r0 M r R A0 A1 A3 ρ0 f E N) {u0 u : ℂ → V3 ℂ}
    (hu0 : IsBBSol K A r R (gF f E N (1:ℝ) (0:ℝ) (cx 0)) Re3 u0)
    {d ρ : ℝ} {p : V3 ℝ} (hd : |d| ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ0) (hp : ‖p‖ ≤ 1)
    (hu : IsBBSol K A r R (gF f E N d ρ (cx p)) Re3 u) :
    ∀ z ∈ closedBall (0:ℂ) r, ‖u z - (d : ℂ) • u0 z‖ ≤ 2 * (M * (ρ * A3)) := by
  have hg0 := (F.smooth (1:ℝ) (0:ℝ) (cx 0)).disc C.hrl hu0.disc
  have hvd : Disc r fun z => (d : ℂ) • u0 z :=
    ⟨hu0.disc.cont.fun_const_smul _, hu0.disc.diff.fun_const_smul _⟩
  have hvb : ∀ z ∈ closedBall (0:ℂ) r, ‖(d : ℂ) • u0 z‖ ≤ R := fun z hz => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (hu0.adm.1 z hz)
  refine (C.bb F hK hd hρ hρ' hp).stab hu hvd hvb
    (g := fun z => (d : ℂ) • gF f E N (1:ℝ) (0:ℝ) (cx 0) z (u0 z))
    (hg0.cont.fun_const_smul _) (fun z hz => ?_) (fun z hz => ?_)
  · rw [avg_smul]; exact congrArg _ (hu0.fix z hz)
  · have e : gF f E N d ρ (cx p) z ((d : ℂ) • u0 z) -
        (d : ℂ) • gF f E N (1:ℝ) (0:ℝ) (cx 0) z (u0 z) = (ρ : ℂ) • N (cx p) z ((d : ℂ) • u0 z) := by
      simp only [gF, F.lin, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul,
        add_zero, smul_add, smul_comm (d : ℂ) z]
      abel
    rw [e]
    exact norm_rsmul_le hρ (C.hn z hz _ _ (by rwa [norm_cx]) (hvb z hz))

lemma FamC.cont (F : Fam r0 f E N) (hK : RKernel K A M)
    (C : FamC r0 M r R A0 A1 A3 ρ0 f E N) {δ : V3 ℝ → ℝ}
    (hδ : ∀ p, |δ p| ≤ ‖p‖) (hδ' : ∀ p p', |δ p - δ p'| ≤ ‖p - p'‖)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ0) {u : V3 ℝ → ℂ → V3 ℂ}
    (hu : ∀ p, ‖p‖ ≤ 1 → IsBBSol K A r R (gF f E N (δ p) ρ (cx p)) Re3 (u p))
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) : ContinuousOn (fun p => u p z) (closedBall 0 1) := by
  have hM := hK.ker.M_nonneg
  have := C.hA0
  have := C.hA3
  have lip : ∀ p ∈ closedBall (0 : V3 ℝ) 1, ∀ p' ∈ closedBall (0 : V3 ℝ) 1,
      ‖u p z - u p' z‖ ≤ 2 * (M * (A0 + ρ * A3)) * ‖p - p'‖ := by
    intro p hp p' hp'
    rw [mem_closedBall_zero_iff] at hp hp'
    have h2 := hu p' hp'
    have := (C.bb F hK ((hδ p).trans hp) hρ hρ' hp).stab (hu p hp) h2.disc h2.adm.1
      ((F.smooth _ _ _).disc C.hrl h2.disc).cont h2.fix (η := (A0 + ρ * A3) * ‖p - p'‖)
      (fun w hw => by
        have hv := h2.adm.1 w hw
        rw [gF, gF, add_sub_add_comm, add_sub_add_right_eq_sub, add_mul, ← sub_smul]
        refine norm_add_le_of_le ?_ (norm_rsmul_sub_le hρ ?_)
        · rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul (C.hf w hw) (hδ' p p') (abs_nonneg _) C.hA0
        · have := C.hnl w hw (cx p) (cx p') _ _ (by rwa [norm_cx]) (by rwa [norm_cx]) hv hv
          rwa [sub_self, norm_zero, max_eq_left (norm_nonneg _),
            show cx p - cx p' = cx (p - p') by ext <;> simp, norm_cx] at this) z hz
    exact this.trans_eq (by ring)
  refine (LipschitzOnWith.of_dist_le_mul
    (K := Real.toNNReal (2 * (M * (A0 + ρ * A3)))) fun p hp p' hp' => ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact lip p hp p' hp'

/-- The unperturbed solution and the perturbed families. -/
theorem Fam.exists {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {A : V3 ℂ →L[ℂ] V3 ℂ} {M : ℝ}
    (F : Fam r0 f E N) (hK : RKernel K A M) {δ : V3 ℝ → ℝ}
    (hδ : ∀ p, |δ p| ≤ ‖p‖) (hδ' : ∀ p p', |δ p - δ p'| ≤ ‖p - p'‖) :
    ∃ (r R C ρ0 : ℝ) (u0 : ℂ → V3 ℂ), 0 < r ∧ r < r0 ∧ 0 ≤ R ∧ 0 ≤ C ∧ 0 < ρ0 ∧
    IsBBSol K A r R (gF f E N (1:ℝ) (0:ℝ) (cx 0)) Re3 u0 ∧
    ∀ ρ, 0 ≤ ρ → ρ ≤ ρ0 → ∃ u : V3 ℝ → ℂ → V3 ℂ,
      (∀ p : V3 ℝ, ‖p‖ ≤ 1 → IsBBSol K A r R (gF f E N (δ p) ρ (cx p)) Re3 (u p) ∧
        ∀ z ∈ closedBall (0:ℂ) r, ‖u p z - (δ p : ℂ) • u0 z‖ ≤ C * ρ) ∧
      ∀ z ∈ closedBall (0:ℂ) r, ContinuousOn (fun p => u p z) (closedBall 0 1) := by
  have hM := hK.ker.M_nonneg
  obtain ⟨r, R, A0, A1, A3, ρ0, C⟩ := F.consts hM
  obtain ⟨u0, hu0⟩ := (C.bb F hK (d := 1) (p := 0) (by simp) le_rfl C.hρ0.le (by simp)).exists_sol
  have := C.hA3
  refine ⟨r, R, 2 * (M * A3), ρ0, u0, C.hr, C.hrl, C.hR0, by positivity, C.hρ0, hu0,
    fun ρ hρ hρ' => ?_⟩
  have hex : ∀ p : V3 ℝ, ∃ u, ‖p‖ ≤ 1 → IsBBSol K A r R (gF f E N (δ p) ρ (cx p)) Re3 u := by
    intro p
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨u, hu⟩ := (C.bb F hK ((hδ p).trans hp) hρ hρ' hp).exists_sol
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose u hu using hex
  exact ⟨u, fun p hp => ⟨hu p hp, fun z hz => (C.approx F hK hu0 ((hδ p).trans hp) hρ hρ' hp
    (hu p hp) z hz).trans_eq (by ring)⟩, fun z hz => C.cont F hK hδ hδ' hρ hρ' hu hz⟩

end
end WaveMapProof.Bwd
end

section

/-! ## Solutions regular at the light cone (Section 4)

In `l = 1 - z` the system reads `l V_l = -rhsV / ((1-l)(2-l))`. We solve for `u = (V - V₁)/l`
with the kernel of `J₀`. The nonlinear family is solved in variables scaled by `ρ`. -/

open Set Filter Topology Metric Real

namespace WaveMapProof.Bwd

noncomputable section

section alg
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]

def j0 (v : V3 𝕜) : V3 𝕜 := (v.2.1, -v.1, -v.2.1)

def den (l : 𝕜) : 𝕜 := (1 - l) * (2 - l)

/-- Numerator of the linear right side. -/
def pLin (d l : 𝕜) (u : V3 𝕜) : V3 𝕜 :=
  (d * ((2 - l) / 2)) • ((1, -1, 0) : V3 𝕜) +
    l • ((u.2.1, (2 - l) * u.2.1 - (3 - l) * u.1, (l - 1) * u.2.1) : V3 𝕜)

/-- Equilibrium for parameters `p = (ξ₁, d, c₁)`. -/
def eqV (p : V3 𝕜) : V3 𝕜 := (p.1, p.2.1 / 2, p.2.2)

/-- Numerator of the nonlinear correction. -/
def pNl (p : V3 𝕜) (l : 𝕜) (u : V3 𝕜) : V3 𝕜 :=
  ((2 - l) / 2) • ((p.2.1 * p.1, 0, -(p.2.2 * p.2.1)) : V3 𝕜) -
    qb (1 - l) (eqV p) p.2.1 u 0 - qb (1 - l) u 0 (eqV p) p.2.1 - l • qb (1 - l) u 0 u 0

/-- Correction to `J₀`. -/
def e1 (l : 𝕜) (u : V3 𝕜) : V3 𝕜 :=
  (den l)⁻¹ • ((u.2.1, (2 - l) * u.2.1 - (3 - l) * u.1, (l - 1) * u.2.1) : V3 𝕜)

def f0 (l : 𝕜) : V3 𝕜 := (den l)⁻¹ • pLin 1 l 0

/-- `G` for the linear problem with forcing `d`. -/
def gLin (d l : 𝕜) (u : V3 𝕜) : V3 𝕜 := (den l)⁻¹ • pLin d l u

/-- Nonlinear correction. -/
def nC (p : V3 𝕜) (l : 𝕜) (u : V3 𝕜) : V3 𝕜 := (den l)⁻¹ • pNl p l u

def gNl (ρ : 𝕜) (p : V3 𝕜) (l : 𝕜) (u : V3 𝕜) : V3 𝕜 := gLin p.2.1 l u + ρ • nC p l u

lemma gLin_split (d l : 𝕜) (u : V3 𝕜) : gLin d l u = d • f0 l + l • e1 l u := by
  ext <;> simp [gLin, pLin, e1, f0] <;> ring

lemma den_cancel {l : 𝕜} (hl : den l ≠ 0) (a b : V3 𝕜) :
    den l • (l • (a + (den l)⁻¹ • b)) = (den l * l) • a + l • b := by
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 2; field_simp

lemma gLin_eq (l : 𝕜) (hl : den l ≠ 0) (u : V3 𝕜) :
    den l • (l • (j0 u + gLin 1 l u)) = -rhsV 0 1 (1 - l) ((1/2, 1/2, 0) + l • u) := by
  rw [gLin, den_cancel hl]
  ext <;> simp [pLin, j0, rhsV, linV, frcV, qb, den] <;> ring

lemma gNl_eq (ρ l : 𝕜) (hl : den l ≠ 0) (p u : V3 𝕜)
    (hp : p.2.1 = ρ * p.1 ^ 2 + 2 * p.1 - ρ * p.2.2 ^ 2) :
    den l • (l • (j0 u + gNl ρ p l u)) = -rhsV ρ p.2.1 (1 - l) (eqV p + l • u) := by
  rw [gNl, gLin, nC, smul_comm ρ, ← smul_add, den_cancel hl]
  ext
  · simp [pNl, pLin, j0, rhsV, linV, frcV, qb, eqV, den]; ring
  · simp [pNl, pLin, j0, rhsV, linV, frcV, qb, eqV, den]
    rw [hp]; ring
  · simp [pNl, pLin, j0, rhsV, linV, frcV, qb, eqV, den]; ring

end alg

def J0 : V3 ℂ →L[ℂ] V3 ℂ :=
  mkL j0 (fun a b => by ext <;> simp [j0] <;> ring) (fun c a => by ext <;> simp [j0])

@[simp] lemma J0_apply (v : V3 ℂ) : J0 v = j0 v := rfl

lemma cx_j0 (v : V3 ℝ) : cx (j0 v) = j0 (cx v) := by ext <;> simp [j0]

lemma exists_K0 : ∃ M, RKernel (rotK J0 1) J0 M := by
  refine exists_rotK one_pos (fun v => ?_) (fun v hv => ?_)
  · ext <;> simp [j0]
  · rw [← cx_re hv, J0_apply, ← cx_j0]; exact cx_mem _

lemma den_ne {l : ℂ} (hl : ‖l‖ < 1/2) : den l ≠ 0 := by
  unfold den
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · rw [← sub_eq_zero.1 h] at hl; norm_num at hl
  · rw [← sub_eq_zero.1 h] at hl; norm_num at hl

lemma den_ne' {l : ℂ} (hl : l ∈ ball (0:ℂ) (1/2)) : (1 - l) * (2 - l) ≠ 0 :=
  den_ne (mem_ball_zero_iff.1 hl)

lemma smooth_e1 : Smooth2 (1/2) (e1 : ℂ → V3 ℂ → V3 ℂ) := fun l hl u => by
  have := den_ne' hl
  unfold e1 den; fun_prop (disch := assumption)

lemma smooth_nC : Smooth2 (1/2) (fun l (q : V3 ℂ × V3 ℂ) => nC q.1 l q.2) := fun l hl u => by
  have := den_ne' hl
  unfold nC pNl qb eqV den; fun_prop (disch := assumption)

/-! ### From `l` to `t` -/

/-- The cone solution in the variable `t = log z`. -/
def coneT (V0 : V3 ℝ) (u : ℂ → V3 ℂ) (t : ℝ) : V3 ℝ := realSol V0 u (1 - exp t)

lemma vsol_coneT {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {r R k d : ℝ} {G : ℂ → V3 ℂ → V3 ℂ}
    {u : ℂ → V3 ℂ} {V0 : V3 ℝ} (hr : r < 1/2) (hu : IsBBSol K J0 r R G Re3 u)
    (heq : ∀ l : ℂ, den l ≠ 0 → ∀ u, den l • (l • (j0 u + G l u)) =
      -rhsV (k : ℂ) d (1 - l) (cx V0 + l • u))
    {t : ℝ} (ht : t < 0) (hl : 1 - exp t < r) : VSol k d (coneT V0 u) t := by
  have hL := lam_pos ht
  have hl0 : 0 < 1 - exp t := by linarith [exp_lt_one_iff.2 ht]
  have habs : |1 - exp t| < r := by rwa [abs_of_pos hl0]
  obtain ⟨D, hD, hDe⟩ := hu.real V0 habs
  have hden : den ((1 - exp t : ℝ) : ℂ) ≠ 0 :=
    den_ne (mem_ball_zero_iff.1 (ball_subset_ball hr.le (ofReal_mem_ball habs)))
  have key := heq _ hden (cx (re (u ((1 - exp t : ℝ) : ℂ))))
  rw [smul_add (M := ℂ) (A := V3 ℂ) _ (j0 _), ← J0_apply, ← map_smul, ← hDe] at key
  have key' : cx ((den (1 - exp t) * (1 - exp t)) • D) =
      cx (-rhsV k d (exp t) (coneT V0 u t)) := by
    have e : ((den (1 - exp t) : ℝ) : ℂ) = den ((1 - exp t : ℝ) : ℂ) := by simp [den]
    rw [mul_smul, cx_smul, cx_smul, e, key, show ∀ v : V3 ℝ, cx (-v) = -cx v from fun v => by
      ext <;> simp, cx_rhsV, coneT, realSol, cx_add, cx_smul]
    simp
  have key2 := congrArg re key'
  simp only [re_cx] at key2
  have hder : HasDerivAt (coneT V0 u) ((-exp t) • D) t :=
    hD.scomp t ((hasDerivAt_exp t).const_sub 1)
  refine hder.congr_deriv ?_
  have h3 : rhsV k d (exp t) (coneT V0 u t) = -((den (1 - exp t) * (1 - exp t)) • D) := by
    rw [key2, neg_neg]
  have h4 : den (1 - exp t) * (1 - exp t) = exp t * (1 - exp t ^ 2) := by unfold den; ring
  rw [h3, smul_neg, smul_smul, ← neg_smul, h4]
  congr 1
  have := hL.ne'
  field_simp

lemma norm_coneT_sub_le {K : ℝ → V3 ℂ →L[ℂ] V3 ℂ} {r R : ℝ} {G : ℂ → V3 ℂ → V3 ℂ}
    {u : ℂ → V3 ℂ} (V0 : V3 ℝ) (hu : IsBBSol K J0 r R G Re3 u)
    {t : ℝ} (ht : t < 0) (hl : 1 - exp t < r) : ‖coneT V0 u t - V0‖ ≤ R * (1 - exp t) := by
  have hl0 : 0 < 1 - exp t := by linarith [exp_lt_one_iff.2 ht]
  have hm : ((1 - exp t : ℝ) : ℂ) ∈ closedBall (0:ℂ) r :=
    ofReal_mem_closedBall.2 (by rw [abs_of_pos hl0]; exact hl.le)
  rw [coneT, realSol, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl0.le, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_re_le _).trans (hu.adm.1 _ hm)) hl0.le

/-! ### The family -/

lemma fam_cone : Fam (1/2) f0 e1 nC where
  r0_pos := by norm_num
  sf l hl _ := by
    have := den_ne' hl
    unfold f0 pLin den; fun_prop (disch := assumption)
  sE := smooth_e1
  sN := smooth_nC
  lin c z u := by ext <;> simp [e1] <;> ring
  rf t := by
    rw [show f0 (t : ℂ) = cx (f0 t) by ext <;> simp [f0, pLin, den]]; exact cx_mem _
  rE t u := by
    rw [show e1 (t : ℂ) (cx u) = cx (e1 t u) by ext <;> simp [e1, den]]; exact cx_mem _
  rN p t u := by
    rw [show nC (cx p) (t : ℂ) (cx u) = cx (nC p t u) by ext <;> simp [nC, pNl, qb, eqV, den]]
    exact cx_mem _

lemma gF_eq (ρ : ℂ) (p : V3 ℂ) : gF f0 e1 nC p.2.1 ρ p = gNl ρ p := by
  funext l u; rw [gF, gNl, gLin_split]

/-- Scaled equilibrium parameter for `(d, c₁)` at scale `ρ`. -/
def par (ρ d c : ℝ) : V3 ℝ :=
  ((d + ρ * c ^ 2) / (1 + Real.sqrt (1 + ρ * d + (ρ * c) ^ 2)), d, c)

lemma sqrt_arg_pos {ρ d c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hd : |d| ≤ 1) :
    0 < 1 + ρ * d + (ρ * c) ^ 2 := by
  have := (abs_le.1 hd).1
  nlinarith [sq_nonneg (ρ * c)]

lemma par_eq {ρ d c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hd : |d| ≤ 1) :
    (par ρ d c).2.1 = ρ * (par ρ d c).1 ^ 2 + 2 * (par ρ d c).1 - ρ * (par ρ d c).2.2 ^ 2 := by
  have hs := Real.sq_sqrt (sqrt_arg_pos (c := c) hρ hρ1 hd).le
  have h0 := Real.sqrt_nonneg (1 + ρ * d + (ρ * c) ^ 2)
  simp only [par]
  generalize Real.sqrt (1 + ρ * d + (ρ * c) ^ 2) = s at hs h0
  have : 1 + s ≠ 0 := by positivity
  have e : ρ * ((d + ρ * c ^ 2) / (1 + s)) ^ 2 + 2 * ((d + ρ * c ^ 2) / (1 + s)) - ρ * c ^ 2 - d =
      (d + ρ * c ^ 2) / (1 + s) ^ 2 * (1 + ρ * d + (ρ * c) ^ 2 - s ^ 2) := by
    field_simp; ring
  rw [hs, sub_self, mul_zero] at e
  linarith

lemma par_norm {ρ d c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hd : |d| ≤ 1/2) (hc : |c| ≤ 1/2) :
    ‖par ρ d c‖ ≤ 1 := by
  have h0 := Real.sqrt_nonneg (1 + ρ * d + (ρ * c) ^ 2)
  have hc2 : c ^ 2 ≤ 1/4 := by nlinarith [abs_le.1 hc]
  refine norm3_le ?_ (by simp only [par, Real.norm_eq_abs]; linarith)
    (by simp only [par, Real.norm_eq_abs]; linarith)
  simp only [par, Real.norm_eq_abs]
  rw [abs_div, abs_of_pos (show 0 < 1 + Real.sqrt (1 + ρ * d + (ρ * c) ^ 2) by positivity),
    div_le_one (by positivity)]
  have : 0 ≤ ρ * c ^ 2 := by positivity
  have : ρ * c ^ 2 ≤ 1/4 := by nlinarith
  rw [abs_le]; constructor <;> linarith [abs_le.1 hd]

lemma continuous_par (ρ : ℝ) : Continuous fun q : ℝ × ℝ => par ρ q.1 q.2 := by
  unfold par
  refine Continuous.prodMk (Continuous.div (f := fun q : ℝ × ℝ => q.1 + ρ * q.2 ^ 2)
    (g := fun q : ℝ × ℝ => 1 + Real.sqrt (1 + ρ * q.1 + (ρ * q.2) ^ 2)) (by fun_prop)
    (by fun_prop) fun q => by positivity) (by fun_prop)

/-- The linear approximation `d U + c e₃`. -/
def vLin (U : ℝ → V3 ℝ) (d c t : ℝ) : V3 ℝ := d • U t + (0, 0, c)

lemma coneT_sub_vLin (p : V3 ℝ) (u u0 : ℂ → V3 ℂ) (t : ℝ) :
    coneT (eqV p) u t - vLin (coneT (1/2, 1/2, 0) u0) p.2.1 p.2.2 t =
      ((p.1 - p.2.1 / 2, 0, 0) : V3 ℝ) +
        (1 - exp t) • re (u ((1 - exp t : ℝ)) - (p.2.1 : ℂ) • u0 ((1 - exp t : ℝ))) := by
  ext <;> simp [coneT, realSol, vLin, eqV] <;> ring

lemma par_close {ρ d c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hd : |d| ≤ 1/2) (hc : |c| ≤ 1/2) :
    |(par ρ d c).1 - d / 2| ≤ ρ := by
  have hpe := par_eq (c := c) hρ hρ1 (hd.trans (by norm_num))
  have hx : |(par ρ d c).1| ≤ 1 := (abs_le_norm3 _).1.trans (par_norm hρ hρ1 hd hc)
  change d = ρ * (par ρ d c).1 ^ 2 + 2 * (par ρ d c).1 - ρ * c ^ 2 at hpe
  generalize (par ρ d c).1 = x at *
  have e2 : x - d / 2 = ρ * ((c ^ 2 - x ^ 2) / 2) := by linear_combination (-1/2 : ℝ) * hpe
  rw [e2, abs_mul, abs_of_pos hρ]
  refine mul_le_of_le_one_right hρ.le ?_
  have h1 : x ^ 2 ≤ 1 := by nlinarith [abs_le.1 hx]
  have h2 : c ^ 2 ≤ 1 := by nlinarith [abs_le.1 hc]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg c]

lemma cone_close {ρ d c C R t : ℝ} {u u0 : ℂ → V3 ℂ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2)
    (hd : |d| ≤ 1/2) (hc : |c| ≤ 1/2) (hR : 0 ≤ R) (ht : t < 0)
    (h : ‖u ((1 - exp t : ℝ)) - (d : ℂ) • u0 ((1 - exp t : ℝ))‖ ≤ C * ρ) :
    ‖coneT (eqV (par ρ d c)) u t - vLin (coneT (1/2, 1/2, 0) u0) d c t‖ ≤ (R + C + 1) * ρ := by
  have hl0 : 0 < 1 - exp t := by linarith [exp_lt_one_iff.2 ht]
  have hl1 : 1 - exp t ≤ 1 := by linarith [exp_pos t]
  have e := coneT_sub_vLin (par ρ d c) u u0 t
  simp only [show (par ρ d c).2.1 = d from rfl, show (par ρ d c).2.2 = c from rfl] at e
  rw [e]
  have h4 : ‖(((par ρ d c).1 - d / 2, 0, 0) : V3 ℝ)‖ ≤ ρ :=
    norm3_le (par_close hρ hρ1 hd hc) (by simpa using hρ.le) (by simpa using hρ.le)
  have h5 : ‖(1 - exp t) • re (u ((1 - exp t : ℝ)) - (d : ℂ) • u0 ((1 - exp t : ℝ)))‖ ≤ C * ρ := by
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hl1).trans ((norm_re_le _).trans h)
  refine (norm_add_le_of_le h4 h5).trans ?_
  nlinarith

lemma vsol_cone_nl {r R ρ d c t : ℝ} {u : ℂ → V3 ℂ} (hrl : r < 1/2) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1/2) (hd : |d| ≤ 1/2)
    (hs : IsBBSol (rotK J0 1) J0 r R (gF f0 e1 nC (d : ℝ) ρ (cx (par ρ d c))) Re3 u)
    (ht : t < 0) (hlt : 1 - exp t < r) : VSol ρ d (coneT (eqV (par ρ d c)) u) t := by
  have hpe := par_eq (c := c) hρ hρ1 (hd.trans (by norm_num))
  refine vsol_coneT hrl hs (fun l hl v => ?_) ht hlt
  have := gNl_eq (ρ : ℂ) l hl (cx (par ρ d c)) v (by
    simp only [cx_fst, cx_snd, cx_thd]; exact_mod_cast hpe)
  rw [← gF_eq] at this
  rw [show cx (eqV (par ρ d c)) = eqV (cx (par ρ d c)) by ext <;> simp [eqV]]
  exact this

lemma vsol_cone_lin {r R t : ℝ} {u : ℂ → V3 ℂ} (hrl : r < 1/2)
    (hs : IsBBSol (rotK J0 1) J0 r R (gF f0 e1 nC (1:ℝ) (0:ℝ) (cx 0)) Re3 u)
    (ht : t < 0) (hlt : 1 - exp t < r) : VSol 0 1 (coneT (1/2, 1/2, 0) u) t := by
  refine vsol_coneT hrl hs (fun l hl u => ?_) ht hlt
  have : gF f0 e1 nC (1:ℝ) (0:ℝ) (cx 0) l u = gLin 1 l u := by simp [gF, gLin_split]
  rw [this, gLin_eq l hl]
  congr 3; simp [cx]

lemma cont_coneT {ρ t : ℝ} {S : Set (ℝ × ℝ)} {u : V3 ℝ → ℂ → V3 ℂ}
    (h : ContinuousOn (fun q : ℝ × ℝ => u (par ρ q.1 q.2) ((1 - exp t : ℝ))) S) :
    ContinuousOn (fun q : ℝ × ℝ => coneT (eqV (par ρ q.1 q.2)) (u (par ρ q.1 q.2)) t) S := by
  have h2 : Continuous fun q : ℝ × ℝ => eqV (par ρ q.1 q.2) := by
    have := continuous_par ρ
    unfold eqV; fun_prop
  have h3 : ContinuousOn (fun q : ℝ × ℝ => (1 - exp t) • re (u (par ρ q.1 q.2)
      ((1 - exp t : ℝ)))) S := (reL.continuous.comp_continuousOn h).fun_const_smul _
  exact h2.continuousOn.fun_add h3

/-- **Lemmas 4.2 and 4.3.** The linear solution `U` regular at the cone, and for small scales
`ρ` the family of nonlinear solutions in scaled variables, close to `d U + c e₃`. -/
theorem exists_cone : ∃ (tc C ρ0 : ℝ) (U : ℝ → V3 ℝ), tc < 0 ∧ 0 ≤ C ∧ 0 < ρ0 ∧ ρ0 ≤ 1/2 ∧
    (∀ t, tc ≤ t → t < 0 → VSol 0 1 U t ∧ ‖U t - (1/2, 1/2, 0)‖ ≤ C * (1 - exp t)) ∧
    ∀ ρ, 0 < ρ → ρ ≤ ρ0 → ∃ V : ℝ × ℝ → ℝ → V3 ℝ,
      (∀ q : ℝ × ℝ, |q.1| ≤ 1/2 → |q.2| ≤ 1/2 → ∀ t, tc ≤ t → t < 0 →
        VSol ρ q.1 (V q) t ∧ ‖V q t - eqV (par ρ q.1 q.2)‖ ≤ C * (1 - exp t) ∧
        ‖V q t - vLin U q.1 q.2 t‖ ≤ C * ρ) ∧
      ContinuousOn (fun q => V q tc) {q | |q.1| ≤ 1/2 ∧ |q.2| ≤ 1/2} := by
  obtain ⟨M, hK⟩ := exists_K0
  obtain ⟨r, R, C, ρ0, u0, hr, hrl, hR, hC, hρ0, hu0, hfam⟩ := fam_cone.exists hK
    (δ := fun p => p.2.1) (fun p => (abs_le_norm3 p).2.1) (fun p p' => (abs_le_norm3 (p - p')).2.1)
  have hpos : 0 < 1 - r / 2 := by linarith
  have htc : log (1 - r / 2) < 0 := log_neg hpos (by linarith)
  have hl : ∀ t, log (1 - r / 2) ≤ t → 1 - exp t < r := fun t ht => by
    have := (log_le_iff_le_exp hpos).1 ht; linarith
  generalize log (1 - r / 2) = tc at htc hl
  have hmem : ∀ t, tc ≤ t → t < 0 → ((1 - exp t : ℝ) : ℂ) ∈ closedBall (0:ℂ) r :=
    fun t h1 h2 => ofReal_mem_closedBall.2 (by
      rw [abs_of_pos (by linarith [exp_lt_one_iff.2 h2])]; exact (hl t h1).le)
  have hRC : R ≤ R + C + 1 := by linarith
  refine ⟨tc, R + C + 1, min ρ0 (1/2), coneT (1/2, 1/2, 0) u0, htc, by positivity,
    lt_min hρ0 (by norm_num), min_le_right _ _, fun t h1 h2 =>
      ⟨vsol_cone_lin hrl hu0 h2 (hl t h1), (norm_coneT_sub_le _ hu0 h2 (hl t h1)).trans
      (mul_le_mul_of_nonneg_right hRC (by linarith [exp_lt_one_iff.2 h2]))⟩,
    fun ρ hρ hρle => ?_⟩
  have hρ1 : ρ ≤ 1/2 := hρle.trans (min_le_right _ _)
  obtain ⟨u, hu, hcont⟩ := hfam ρ hρ.le (hρle.trans (min_le_left _ _))
  refine ⟨fun q => coneT (eqV (par ρ q.1 q.2)) (u (par ρ q.1 q.2)), fun q hd hc t h1 h2 => ?_, ?_⟩
  · obtain ⟨hs, happ⟩ := hu _ (par_norm hρ hρ1 hd hc)
    exact ⟨vsol_cone_nl hrl hρ hρ1 hd hs h2 (hl t h1),
      (norm_coneT_sub_le _ hs h2 (hl t h1)).trans
        (mul_le_mul_of_nonneg_right hRC (by linarith [exp_lt_one_iff.2 h2])),
      cone_close hρ hρ1 hd hc hR h2 (happ _ (hmem t h1 h2))⟩
  · exact cont_coneT ((hcont _ (hmem _ le_rfl htc)).comp (continuous_par ρ).continuousOn
      fun q hq => mem_closedBall_zero_iff.2 (par_norm hρ hρ1 hq.1 hq.2))

end
end WaveMapProof.Bwd
end

end
