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

public import HyperbolicWaveMap.Center
public import HyperbolicWaveMap.Matching

/-!
# Forward shooting

The forward family, from the center to the matching point.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Forward shooting (Sections 3 and 7) -/

open Set Filter Topology Real
open WaveMapProof.Frame (Forward IsSol RegCenter fwdBox ContAt sc)

namespace WaveMapProof.Fwd


noncomputable section

/-! ### Translation between inner and outer variables -/

theorem solAt_glue {e w m t : ℝ} {X q P X' q' P' : ℝ → ℝ} (e1 : X m = X' m) (e2 : q m = q' m)
    (e3 : P m = P' m) (h1 : t ≤ m → SolAt e w X q P t) (h2 : m ≤ t → SolAt e w X' q' P' t) :
    SolAt e w (glue m X X') (glue m q q') (glue m P P') t := by
  have L : t ≤ m → glue m X X' t = X t ∧ glue m q q' t = q t ∧ glue m P P' t = P t :=
    fun h => ⟨glue_left h, glue_left h, glue_left h⟩
  have R : m ≤ t → glue m X X' t = X' t ∧ glue m q q' t = q' t ∧ glue m P P' t = P' t :=
    fun h => ⟨glue_right e1 h, glue_right e2 h, glue_right e3 h⟩
  refine ⟨glue_hasDerivAt e1 ?_ ?_, glue_hasDerivAt e2 ?_ ?_, glue_hasDerivAt e3 ?_ ?_⟩
  · intro h; rw [(L h).1, (L h).2.1, (L h).2.2]; exact (h1 h).1
  · intro h; rw [(R h).1, (R h).2.1, (R h).2.2]; exact (h2 h).1
  · intro h; rw [(L h).1, (L h).2.1, (L h).2.2]; exact (h1 h).2.1
  · intro h; rw [(R h).1, (R h).2.1, (R h).2.2]; exact (h2 h).2.1
  · intro h; rw [(L h).1, (L h).2.1, (L h).2.2]; exact (h1 h).2.2
  · intro h; rw [(R h).1, (R h).2.1, (R h).2.2]; exact (h2 h).2.2


theorem regCenter_of_centerLim {X q P : ℝ → ℝ} (τ : ℝ) (h : CenterLim X q P) :
    RegCenter (toG τ X P) (toQ τ q) (toP τ P) := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := h
  have sh : Tendsto (fun t : ℝ => t + τ) atBot atBot :=
    tendsto_atBot_add_const_right _ τ tendsto_id
  have hτ := (exp_pos τ).ne'
  have hinv : exp (-τ) = (exp τ)⁻¹ := exp_neg τ
  refine ⟨exp τ * a + exp (-τ) * (0 ^ 2 * c), exp τ ^ 2 * b, exp τ * c, ?_, ?_, ?_⟩
  · have hz : Tendsto (fun t : ℝ => exp (t + τ)) atBot (𝓝 0) := tendsto_exp_atBot.comp sh
    refine (((ha.comp sh).const_mul (exp τ)).add
      (((hz.pow 2).mul (hc.comp sh)).const_mul (exp (-τ)))).congr fun t => ?_
    have := (exp_pos t).ne'
    simp only [toG, Function.comp_apply, exp_add]
    field_simp
  · refine ((hb.comp sh).const_mul (exp τ ^ 2)).congr fun t => ?_
    have := (exp_pos t).ne'
    simp only [toQ, Function.comp_apply, exp_add]
    field_simp
  · refine ((hc.comp sh).const_mul (exp τ)).congr fun t => ?_
    have := (exp_pos t).ne'
    simp only [toP, Function.comp_apply, exp_add, hinv]
    field_simp

theorem norm_amp_sub (τ t : ℝ) (X q P : ℝ → ℝ) (Cin : ℂ) :
    ‖WaveMapProof.Frame.amp (toG τ X P) (toQ τ q) (toP τ P) t - Cin * Complex.exp (lam * τ)‖ =
      exp (-τ / 2) * ‖alphaIn X q (t + τ) - Cin‖ := by
  rw [← norm_exp_lam, ← norm_mul]
  congr 1
  have e1 : toG τ X P t - exp t * toP τ P t = X (t + τ) := by unfold toG toP; ring
  have e2 : Complex.exp (-lam * t) = Complex.exp (lam * τ) * unrot (t + τ) := by
    rw [unrot, ← Complex.exp_add]; congr 1; push_cast; ring
  show Complex.exp (-lam * t) * amp (toG τ X P t - exp t * toP τ P t - 1) (q (t + τ) - 1) - _ = _
  rw [e1, e2, alphaIn]; ring

theorem norm_alphaIn_sub_sq (G k X q : ℝ → ℝ) (t : ℝ) :
    ‖alphaIn X q t - alphaIn G k t‖ ^ 2 ≤ wE G k X q t := by
  have e : alphaIn X q t - alphaIn G k t = alphaIn (fun t => X t - G t + 1)
      (fun t => q t - k t + 1) t := by
    unfold alphaIn
    rw [← mul_sub]; congr 1
    apply Complex.ext <;> simp <;> ring
  rw [e, norm_alphaIn_sq]
  simp only [add_sub_cancel_right, wE]
  have := mul_nonneg (exp_pos t).le (nrm_nonneg (X t - G t) (q t - k t))
  linarith

/-! ### Numerics in the parameter box -/

/-- Parameters of the center problem. -/
def par (d : ℝ × ℝ) : ℝ × ℝ := (exp (-d.1) ^ 2, d.2)

/-- Inner time of the matching point. -/
def sig (τ0 : ℝ) (d : ℝ × ℝ) : ℝ := -τ0 / 2 + d.1

/-- A quantity tending to zero. -/
def tiny (τ0 : ℝ) : ℝ := exp (-(1 / 4) * τ0)

theorem tiny_pos (τ0 : ℝ) : 0 < tiny τ0 := exp_pos _

theorem exp_le_tiny {τ0 x c : ℝ} (h : x ≤ c + -(1 / 4) * τ0) : exp x ≤ exp c * tiny τ0 := by
  rw [tiny, ← exp_add]; exact exp_le_exp.2 h

theorem box_facts {C0 τ0 : ℝ} {d : ℝ × ℝ} (hC0 : 0 < C0) (hτ0 : 2 ≤ τ0)
    (hd : d ∈ fwdBox C0 τ0) :
    0 ≤ sig τ0 d ∧ sig τ0 d ≤ τ0 / 2 + 1 ∧ 0 ≤ (par d).1 ∧
      (par d).1 ≤ exp (-(τ0 - 1)) ^ 2 ∧
      small (par d).1 d.2 (sig τ0 d) ≤ (exp 5 + C0 * exp 1) * tiny τ0 ∧
      hu (sig τ0 d) ≤ exp 1 * tiny τ0 ∧ exp (-d.1 / 2) ≤ 2 * sc τ0 := by
  obtain ⟨⟨t1, t2⟩, hδ⟩ := hd
  have hδ' : |d.2| ≤ C0 * exp (-τ0 / 2) := abs_le.2 hδ
  have he : exp (-d.1) ^ 2 = exp (-d.1 + -d.1) := by rw [exp_add, sq]
  simp only [par, sig, he]
  refine ⟨by linarith, by linarith, (exp_pos _).le, ?_, ?_, ?_, ?_⟩
  · rw [sq, ← exp_add]; exact exp_le_exp.2 (by linarith)
  · unfold small hv
    rw [← exp_add]
    have h1 : exp (-d.1 + -d.1 + 3 * (-τ0 / 2 + d.1)) ≤ exp 5 * tiny τ0 :=
      exp_le_tiny (by linarith)
    have h2 : exp (-τ0 / 2 + 1 / 2 * (-τ0 / 2 + d.1)) ≤ exp 1 * tiny τ0 :=
      exp_le_tiny (by linarith)
    have h3 := mul_le_mul_of_nonneg_right hδ' (exp_pos (1 / 2 * (-τ0 / 2 + d.1))).le
    rw [mul_assoc, ← exp_add] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 hC0.le
    linarith
  · exact exp_le_tiny (by linarith)
  · have h2 : exp (1 / 2) ≤ 2 := by
      have : exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [← exp_nat_mul]; norm_num; linarith [exp_one_lt_d9]
      exact (abs_le_of_sq_le_sq' this (by norm_num)).2
    calc exp (-d.1 / 2) ≤ exp (1 / 2 + -τ0 / 2) := exp_le_exp.2 (by linarith)
      _ = exp (1 / 2) * sc τ0 := exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (exp_pos _).le

theorem emax_facts {τ0 : ℝ} (hτ0 : 2 ≤ τ0) :
    exp (-(τ0 - 1)) ^ 2 * exp (τ0 / 2 + 1) ^ 2 ≤ exp 4 * tiny τ0 ∧
      exp (-(τ0 - 1)) ^ 2 ≤ exp 4 * tiny τ0 := by
  rw [← mul_pow, ← exp_add, sq, sq, ← exp_add, ← exp_add]
  exact ⟨exp_le_tiny (by linarith), exp_le_tiny (by linarith)⟩

theorem eventually_mul_tiny_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ0 in atTop, c * tiny τ0 ≤ ε := by
  have : Tendsto tiny atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h2 : Tendsto (fun τ0 => c * tiny τ0) atTop (𝓝 0) := by simpa using this.const_mul c
  exact h2.eventually (ge_mem_nhds hε)

/-- Final numerical comparison. -/
theorem final_bounds {τ0 τ η K Ci C err1 err2 Pb : ℝ} (hη : 0 < η) (hK : 0 < K) (hCi : 0 ≤ Ci)
    (hsc : exp (-τ / 2) ≤ 2 * sc τ0) (h1 : err1 ≤ (η / 4) ^ 2) (h2 : err2 ≤ Ci * hu (-τ0 / 2 + τ))
    (h3 : Ci * hu (-τ0 / 2 + τ) ≤ η / 4) (h4 : |Pb| ≤ K * hv (-τ0 / 2 + τ))
    (h5 : K * hu (-τ0 / 2 + τ) ≤ η) {n1 n0 : ℝ} (hn1 : n1 ^ 2 ≤ err1) (hn0 : n0 ≤ n1 + err2) :
    exp (-τ / 2) * n0 ≤ η * sc τ0 ∧ |exp (-τ) * Pb| ≤ η * sc τ0 := by
  have hs : 0 < sc τ0 := exp_pos _
  constructor
  · have a1 : n1 ≤ η / 4 := (abs_le_of_sq_le_sq' (hn1.trans h1) (by positivity)).2
    calc exp (-τ / 2) * n0 ≤ exp (-τ / 2) * (η / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ ≤ 2 * sc τ0 * (η / 2) := mul_le_mul_of_nonneg_right hsc (by positivity)
      _ = _ := by ring
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    have e : exp (-τ) * hv (-τ0 / 2 + τ) = sc τ0 * hu (-τ0 / 2 + τ) := by
      unfold hv hu sc; rw [← exp_add, ← exp_add]; congr 1; ring
    calc _ ≤ exp (-τ) * (K * hv (-τ0 / 2 + τ)) := mul_le_mul_of_nonneg_left h4 (exp_pos _).le
      _ = K * hu (-τ0 / 2 + τ) * sc τ0 := by linear_combination K * e
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hs.le

/-! ### Assembly -/

/-- The conclusion of `exists_center`. -/
structure CenterFam (a : ℝ) (X q P : ℝ × ℝ → ℝ → ℝ) : Prop where
  sol : ∀ θ ∈ parSet, (∀ σ ≤ a, SolAt θ.1 (1 + θ.2) (X θ) (q θ) (P θ) σ) ∧
      CenterLim (X θ) (q θ) (P θ) ∧
      exp a / 2 ≤ X θ a ∧ X θ a ≤ 2 * exp a ∧ |q θ a| ≤ exp a ∧ |P θ a| ≤ exp a
  lip : ∀ θ ∈ parSet, ∀ θ' ∈ parSet, |X θ a - X θ' a| ≤ dist θ θ' ∧
      |q θ a - q θ' a| ≤ dist θ θ' ∧ |P θ a - P θ' a| ≤ dist θ θ'

/-- The conclusion of `shadow_estimate`. -/
def Shadow (G k : ℝ → ℝ) (a B K C ρ : ℝ) : Prop :=
  ∀ (e δ b : ℝ) (X q P : ℝ → ℝ), 0 ≤ b → 0 ≤ e → small e δ b ≤ ρ →
    Continuous X → Continuous q → Continuous P →
    |X a - G a| ≤ e + |δ| → |q a - k a| ≤ e + |δ| → |P a| ≤ exp a →
    (∀ t ∈ Icc a b, |X t| ≤ B → |q t| ≤ B → |P t| ≤ K * hv t → SolAt e (1 + δ) X q P t) →
    (∀ t ∈ Icc a b, SolAt e (1 + δ) X q P t) ∧
      wE G k X q b ≤ C * small e δ b ∧ |P b| ≤ K * hv b

theorem zero_mem_parSet : ((0, 0) : ℝ × ℝ) ∈ parSet := by
  unfold parSet; norm_num

theorem dist_zero_le {e δ : ℝ} (he : 0 ≤ e) : dist ((e, δ) : ℝ × ℝ) (0, 0) ≤ e + |δ| := by
  show max (dist e 0) (dist δ 0) ≤ _
  rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg he]
  exact max_le (by linarith [abs_nonneg δ]) (by linarith)

theorem continuousOn_of_lip {f : ℝ × ℝ → ℝ}
    (h : ∀ θ ∈ parSet, ∀ θ' ∈ parSet, |f θ - f θ'| ≤ dist θ θ') : ContinuousOn f parSet := by
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact h x hx y hy

/-- Initial data for the continuation. -/
def initOf (a : ℝ) (X q P : ℝ × ℝ → ℝ → ℝ) (d : ℝ × ℝ) : Init :=
  (((par d).1, 1 + d.2), (X (par d) a, q (par d) a, P (par d) a))

theorem continuousOn_initOf {a : ℝ} {X q P : ℝ × ℝ → ℝ → ℝ} (c : CenterFam a X q P)
    {D : Set (ℝ × ℝ)} (hD : MapsTo par D parSet) : ContinuousOn (initOf a X q P) D := by
  have cp : Continuous par := by unfold par; fun_prop
  have c1 := (continuousOn_of_lip (f := fun θ => X θ a) fun θ h θ' h' => (c.lip θ h θ' h').1).comp
    cp.continuousOn hD
  have c2 := (continuousOn_of_lip (f := fun θ => q θ a) fun θ h θ' h' =>
    (c.lip θ h θ' h').2.1).comp cp.continuousOn hD
  have c3 := (continuousOn_of_lip (f := fun θ => P θ a) fun θ h θ' h' =>
    (c.lip θ h θ' h').2.2).comp cp.continuousOn hD
  have c0 : ContinuousOn (fun d : ℝ × ℝ => ((par d).1, 1 + d.2)) D := by
    unfold par; fun_prop
  exact c0.prodMk (c1.prodMk (c2.prodMk c3))

theorem contAt_of {a τ0 : ℝ} {X q P : ℝ × ℝ → ℝ → ℝ} {X' q' P' : Init → ℝ → ℝ}
    (c : CenterFam a X q P) {D : Set (ℝ × ℝ)} (hD : MapsTo par D parSet)
    (hc : Continuous (fun p : Init × ℝ => (X' p.1 p.2, q' p.1 p.2, P' p.1 p.2)))
    (hi : ∀ i, X' i a = i.2.1 ∧ q' i a = i.2.2.1 ∧ P' i a = i.2.2.2)
    (ha : ∀ d ∈ D, a ≤ sig τ0 d) :
    ContAt D τ0
      (fun d => toG d.1 (glue a (X (par d)) (X' (initOf a X q P d)))
        (glue a (P (par d)) (P' (initOf a X q P d))))
      (fun d => toQ d.1 (glue a (q (par d)) (q' (initOf a X q P d))))
      (fun d => toP d.1 (glue a (P (par d)) (P' (initOf a X q P d)))) := by
  have cs : Continuous (sig τ0) := by unfold sig; fun_prop
  have cv : ContinuousOn (fun d => (X' (initOf a X q P d) (sig τ0 d),
      q' (initOf a X q P d) (sig τ0 d), P' (initOf a X q P d) (sig τ0 d))) D :=
    hc.comp_continuousOn (f := fun d => (initOf a X q P d, sig τ0 d))
      ((continuousOn_initOf c hD).prodMk cs.continuousOn)
  let F : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun v =>
    (v.1.1 + exp (-τ0 / 2) * (exp (-v.2) * v.1.2.2), v.1.2.1, exp (-v.2) * v.1.2.2)
  have cF : Continuous F := by simp only [F]; fun_prop
  refine (cF.comp_continuousOn (cv.prodMk continuous_fst.continuousOn)).congr fun d hd => ?_
  obtain ⟨i1, i2, i3⟩ := hi (initOf a X q P d)
  have h : a ≤ -τ0 / 2 + d.1 := ha d hd
  simp only [toG, toQ, toP, F, sig]
  rw [glue_right (f := X (par d)) i1.symm h, glue_right (f := q (par d)) i2.symm h,
    glue_right (f := P (par d)) i3.symm h]
  rfl

theorem continuous_slice {X' q' P' : Init → ℝ → ℝ}
    (hc : Continuous (fun p : Init × ℝ => (X' p.1 p.2, q' p.1 p.2, P' p.1 p.2))) (i : Init) :
    Continuous (X' i) ∧ Continuous (q' i) ∧ Continuous (P' i) := by
  have h : Continuous fun t : ℝ => (X' i t, q' i t, P' i t) :=
    hc.comp (f := fun t : ℝ => (i, t)) (continuous_const.prodMk continuous_id)
  exact ⟨h.fst, h.snd.fst, h.snd.snd⟩

theorem alphaIn_congr {X q X' q' : ℝ → ℝ} {t : ℝ} (h1 : X t = X' t) (h2 : q t = q' t) :
    alphaIn X q t = alphaIn X' q' t := by unfold alphaIn; rw [h1, h2]

/-- The properties required of one member of the forward family. -/
def Good (Cin : ℂ) (η τ0 : ℝ) (d : ℝ × ℝ) (G q p : ℝ → ℝ) : Prop :=
  IsSol (1 + d.2) G q p (Iic (-τ0 / 2)) ∧ RegCenter G q p ∧
    ‖WaveMapProof.Frame.amp G q p (-τ0 / 2) - Cin * Complex.exp (WaveMapProof.Frame.lam * d.1)‖ ≤ η * sc τ0 ∧
    |p (-τ0 / 2)| ≤ η * sc τ0

/-- Smallness requirements on `τ0`. -/
structure Large (C0 η K C ρ Ci τ0 : ℝ) : Prop where
  two : 2 ≤ τ0
  e1 : exp 4 * tiny τ0 ≤ 1 / 4
  s1 : (exp 5 + C0 * exp 1) * tiny τ0 ≤ ρ
  s2 : (exp 5 + C0 * exp 1) * tiny τ0 ≤ 1 / 2
  s3 : C * ((exp 5 + C0 * exp 1) * tiny τ0) ≤ (η / 4) ^ 2
  s4 : Ci * (exp 1 * tiny τ0) ≤ η / 4
  s5 : K * (exp 1 * tiny τ0) ≤ η

theorem small_ge {e δ b : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) : |δ| ≤ small e δ b := by
  have h1 : 1 ≤ hv b := one_le_exp (by linarith)
  have := le_mul_of_one_le_right (abs_nonneg δ) h1
  have : 0 ≤ e * exp (3 * b) := by positivity
  unfold small; linarith

theorem par_mem {C0 η K C ρ Ci τ0 : ℝ} (L : Large C0 η K C ρ Ci τ0) (hC0 : 0 < C0) :
    MapsTo par (fwdBox C0 τ0) parSet := by
  intro d hd
  obtain ⟨b0, -, e0, e1, s1, -, -⟩ := box_facts hC0 L.two hd
  exact ⟨⟨e0, e1.trans ((emax_facts L.two).2.trans L.e1)⟩,
    abs_le.1 ((small_ge b0 e0).trans (s1.trans L.s2))⟩

section
variable {a B K C ρ Ci C0 η τ0 : ℝ} {X q P : ℝ × ℝ → ℝ → ℝ} {G k : ℝ → ℝ} {Cin : ℂ}

theorem good_of (c : CenterFam a X q P) (ha : exp a ≤ 1) (hG : G a = X (0, 0) a)
    (hk : k a = q (0, 0) a) (S : Shadow G k a B K C ρ) (hK : 0 < K) (hC : 0 < C) (hCi : 0 ≤ Ci)
    (hα : ∀ t, a ≤ t → ‖alphaIn G k t - Cin‖ ≤ Ci * hu t) (hC0 : 0 < C0) (hη : 0 < η)
    (L : Large C0 η K C ρ Ci τ0) {d : ℝ × ℝ} (hd : d ∈ fwdBox C0 τ0) {X' q' P' : ℝ → ℝ}
    (i1 : X (par d) a = X' a) (i2 : q (par d) a = q' a) (i3 : P (par d) a = P' a)
    (cX : Continuous X') (cq : Continuous q') (cP : Continuous P')
    (hsol : ∀ t ∈ Icc a (sig τ0 d), |X' t| ≤ B → |q' t| ≤ B → |P' t| ≤ K * hv t →
      SolAt (par d).1 (1 + d.2) X' q' P' t) :
    Good Cin η τ0 d (toG d.1 (glue a (X (par d)) X') (glue a (P (par d)) P'))
      (toQ d.1 (glue a (q (par d)) q')) (toP d.1 (glue a (P (par d)) P')) := by
  obtain ⟨b0, -, e0, -, s1, s2, s3⟩ := box_facts hC0 L.two hd
  have hm := par_mem L hC0 hd
  obtain ⟨cs, ⟨l1, l2, l3, m1, m2, m3⟩, -, -, -, p0⟩ := c.sol _ hm
  obtain ⟨j1, j2, -⟩ := c.lip _ hm _ zero_mem_parSet
  have hab : a ≤ sig τ0 d := (exp_le_one_iff.1 ha).trans b0
  have dj : dist (par d) (0, 0) ≤ (par d).1 + |d.2| := dist_zero_le e0
  obtain ⟨sol, w1, w2⟩ := S (par d).1 d.2 (sig τ0 d) X' q' P' b0 e0 (s1.trans L.s1) cX cq cP
    (by rw [← i1, hG]; exact j1.trans dj) (by rw [← i2, hk]; exact j2.trans dj)
    (by rwa [← i3]) hsol
  have hab' : a ≤ -τ0 / 2 + d.1 := hab
  have two := L.two
  refine ⟨isSol_of_solAt (fun t ht => by have : t ≤ -τ0 / 2 := ht; linarith)
    (fun t ht => solAt_glue i1 i2 i3 (cs _) fun h => sol _ ⟨h, by
      have : t ≤ -τ0 / 2 := ht; unfold sig; linarith⟩),
    regCenter_of_centerLim _ ⟨l1, l2, l3, glue_tendsto (k := fun x t => x / exp t) m1,
      glue_tendsto (k := fun x t => x / exp t ^ 2) m2,
      glue_tendsto (k := fun x t => x / exp t ^ 2) m3⟩, ?_⟩
  have hn := norm_amp_sub d.1 (-τ0 / 2) (glue a (X (par d)) X') (glue a (q (par d)) q')
    (glue a (P (par d)) P') Cin
  rw [alphaIn_congr (glue_right i1 hab') (glue_right i2 hab')] at hn
  have hp : toP d.1 (glue a (P (par d)) P') (-τ0 / 2) = exp (-d.1) * P' (-τ0 / 2 + d.1) := by
    unfold toP; rw [glue_right i3 hab']
  rw [hp]
  have fin := final_bounds (C := C) hη hK hCi s3
    (w1.trans ((mul_le_mul_of_nonneg_left s1 hC.le).trans L.s3)) (hα _ hab)
    ((mul_le_mul_of_nonneg_left s2 hCi).trans L.s4) w2
    ((mul_le_mul_of_nonneg_left s2 hK.le).trans L.s5) (norm_alphaIn_sub_sq G k X' q' _)
    (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  exact ⟨hn.le.trans fin.1, fin.2⟩

theorem family_of (c : CenterFam a X q P) (ha : exp a ≤ 1) (hG : G a = X (0, 0) a)
    (hk : k a = q (0, 0) a) (S : Shadow G k a B K C ρ) (hB : 0 < B) (hK : 0 < K) (hC : 0 < C)
    (hCi : 0 ≤ Ci) (hα : ∀ t, a ≤ t → ‖alphaIn G k t - Cin‖ ≤ Ci * hu t) (hC0 : 0 < C0)
    (hη : 0 < η) (L : Large C0 η K C ρ Ci τ0) :
    ∃ G' q' p' : ℝ × ℝ → ℝ → ℝ, ContAt (fwdBox C0 τ0) τ0 G' q' p' ∧
      ∀ d ∈ fwdBox C0 τ0, Good Cin η τ0 d (G' d) (q' d) (p' d) := by
  have two := L.two
  have ha0 : a ≤ 0 := exp_le_one_iff.1 ha
  have hD := par_mem L hC0
  have hv1 := hv_pos (τ0 / 2 + 1)
  obtain ⟨X', q', P', hc, hi, hsol⟩ := exists_extension (σ0 := a) (σ1 := τ0 / 2 + 1)
    (B := B + K * hv (τ0 / 2 + 1)) (emax := exp (-(τ0 - 1)) ^ 2) (by linarith) (by positivity)
    (by positivity) (((emax_facts two).1.trans L.e1).trans (by norm_num))
  refine ⟨_, _, _, contAt_of c hD hc hi fun d hd => ha0.trans (box_facts hC0 two hd).1,
    fun d hd => ?_⟩
  obtain ⟨-, b1, e0, e1, -⟩ := box_facts hC0 two hd
  obtain ⟨i1, i2, i3⟩ := hi (initOf a X q P d)
  obtain ⟨c1, c2, c3⟩ := continuous_slice hc (initOf a X q P d)
  obtain ⟨-, δ1, δ2⟩ := hD hd
  have δ1' : -(1 / 2) ≤ d.2 := δ1
  have δ2' : d.2 ≤ 1 / 2 := δ2
  have hKv : 0 < K * hv (τ0 / 2 + 1) := by positivity
  refine good_of c ha hG hk S hK hC hCi hα hC0 hη L hd i1.symm i2.symm i3.symm c1 c2 c3
    fun t ht u1 u2 u3 => hsol _ ⟨⟨e0, e1⟩, ?_, ?_⟩ t ⟨ht.1, ht.2.trans b1⟩ (by linarith)
      (by linarith) ?_
  · show 0 ≤ 1 + d.2; linarith
  · show 1 + d.2 ≤ 2; linarith
  · have := mul_le_mul_of_nonneg_left (hv_mono (ht.2.trans b1)) hK.le
    exact u3.trans (by linarith)

end

theorem eventually_large {C0 η K C ρ Ci : ℝ} (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ τ0 in atTop, Large C0 η K C ρ Ci τ0 := by
  filter_upwards [eventually_ge_atTop 2, eventually_mul_tiny_le (exp 4) (ε := 1 / 4) (by norm_num),
    eventually_mul_tiny_le (exp 5 + C0 * exp 1) hρ,
    eventually_mul_tiny_le (exp 5 + C0 * exp 1) (ε := 1 / 2) (by norm_num),
    eventually_mul_tiny_le (C * (exp 5 + C0 * exp 1)) (ε := (η / 4) ^ 2) (by positivity),
    eventually_mul_tiny_le (Ci * exp 1) (ε := η / 4) (by positivity),
    eventually_mul_tiny_le (K * exp 1) hη] with τ0 h0 h1 h2 h3 h4 h5 h6
  exact ⟨h0, h1, h2, h3, by rwa [← mul_assoc], by rwa [← mul_assoc], by rwa [← mul_assoc]⟩

/-- **Forward shooting.** -/
theorem forward : WaveMapProof.Frame.Forward := by
  obtain ⟨a, ha4, X, q, P, cs, cl⟩ := exists_center
  have c : CenterFam a X q P := ⟨cs, cl⟩
  have ha : exp a ≤ 1 := by linarith
  obtain ⟨-, -, x1, -, x3, -⟩ := cs _ zero_mem_parSet
  have hx : 0 < X (0, 0) a := lt_of_lt_of_le (by positivity) x1
  obtain ⟨G, k, hG, hk, hin⟩ := exists_inner a _ (q (0, 0) a) hx
  have hs : ∀ t, a ≤ t → InnerAt G k t := fun t ht => (hin t ht).1
  have hp : ∀ t, a ≤ t → 0 < G t := fun t ht => (hin t ht).2
  obtain ⟨Cin, hCin, Ci, hCi, hα⟩ := inner_spiral hs hp (Or.inr (by
    rw [hk]; have := le_of_abs_le x3; intro h; linarith))
  have hα' : ∀ t, a ≤ t → ‖alphaIn G k t - Cin‖ ≤ Ci * hu t := fun t ht => by
    rw [hu, show -(1 / 2) * t = -t / 2 by ring]; exact hα t ht
  obtain ⟨B, K, C, ρ, hB, hK, hC, hρ, S⟩ := shadow_estimate ha hs hp
  refine ⟨Cin, hCin, fun C0 η hC0 hη => ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_large (C0 := C0) (K := K) (C := C) (Ci := Ci)
    hη hρ)
  exact ⟨T, fun τ0 hτ0 => family_of c ha hG hk S hB hK hC hCi hα' hC0 hη (hT τ0 hτ0)⟩

end

end WaveMapProof.Fwd
end

end
