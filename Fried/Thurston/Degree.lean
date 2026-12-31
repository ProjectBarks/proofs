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

public import Fried.Thurston.Wind

/-! Local degree of continuous injective maps of plane domains. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology Complex Metric

/-- `g` is continuous and injective on the closed disc of radius `exp a` about `p`. -/
structure Emb (g : ℂ → ℂ) (p : ℂ) (a : ℝ) : Prop where
  cont : ContinuousOn g (closedBall p (Real.exp a))
  inj : InjOn g (closedBall p (Real.exp a))

theorem mem_disc {p v : ℂ} {a : ℝ} : p + v ∈ closedBall p (Real.exp a) ↔ ‖v‖ ≤ Real.exp a := by
  simp

theorem center_mem (p : ℂ) (a : ℝ) : p ∈ closedBall p (Real.exp a) :=
  mem_closedBall_self (Real.exp_pos a).le

theorem circ_mem (p : ℂ) (a : ℝ) (n : ℤ) (t : ℝ) :
    p + circ a n t ∈ closedBall p (Real.exp a) := mem_disc.2 (norm_circ a n t).le

/-- The local degree of `g` at `p`, measured on the circle of radius `exp a`. -/
def Deg (g : ℂ → ℂ) (p : ℂ) (a : ℝ) (d : ℤ) : Prop :=
  Wind (fun t => g (p + circ a 1 t) - g p) d

theorem Emb.isLoop {g : ℂ → ℂ} {p : ℂ} {a : ℝ} (E : Emb g p a) {γ : ℝ → ℂ} (h : IsLoop γ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ Real.exp a) : IsLoop fun t => g (p + γ t) - g p where
  cont := (E.cont.comp (continuousOn_const.add h.cont) fun t ht => mem_disc.2 (hb t ht)).sub
    continuousOn_const
  ne t ht e := h.ne t ht (by simpa using E.inj (mem_disc.2 (hb t ht)) (center_mem p a) (sub_eq_zero.1 e))
  closed := by simp only [h.closed]

theorem Emb.exists_deg {g : ℂ → ℂ} {p : ℂ} {a : ℝ} (E : Emb g p a) : ∃ d, Deg g p a d :=
  (E.isLoop (isLoop_circ a 1) fun t _ => (norm_circ a 1 t).le).exists_wind

theorem re_le_of_norm {z : ℂ} {a : ℝ} (h : ‖cexp z‖ ≤ Real.exp a) : z.re ≤ a := by
  rwa [norm_exp, Real.exp_le_exp] at h

/-- `g` multiplies winding numbers of loops in the disc by its degree. -/
theorem Emb.wind_map {g : ℂ → ℂ} {p : ℂ} {a : ℝ} (E : Emb g p a) {d : ℤ} (hd : Deg g p a d)
    {γ : ℝ → ℂ} {n : ℤ} (hw : Wind γ n) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ Real.exp a) :
    Wind (fun t => g (p + γ t) - g p) (n * d) := by
  obtain ⟨ℓ, h1, h2, h3⟩ := hw
  let ℓ' : ℝ → ℂ := fun t => (a : ℂ) + (t : ℂ) * (n * tau)
  have k1 : Continuous ℓ' := continuous_const.add (continuous_ofReal.mul continuous_const)
  have k3 : ℓ' 1 = ℓ' 0 + n * tau := by simp [ℓ']
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖lerp ℓ ℓ' (s, t)‖ ≤ Real.exp a := by
    intro s hs t ht
    have := re_le_of_norm (h2 t ht ▸ hb t ht)
    rw [lerp, norm_exp, Real.exp_le_exp]
    simp [ℓ', tau]
    nlinarith [hs.1, hs.2]
  have hstd : Wind (fun t => g (p + circ a n t) - g p) (n * d) :=
    (wind_mul_param (γ := fun t => g (p + circ a 1 t) - g p)
      (fun t => by simp only [circ_per a 1 t]) hd n).congr fun t _ => by rw [circ_mul]
  refine LoopHom.wind (LoopHom.symm ⟨fun st => g (p + lerp ℓ ℓ' st) - g p, ?_, ?_, ?_, ?_, ?_⟩) hstd
  · exact (E.cont.comp (continuous_const.add (continuous_lerp h1 k1)).continuousOn
      fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => mem_disc.2 (hbd _ hst.1 _ hst.2)).sub continuousOn_const
  · intro s hs t ht e
    exact exp_ne_zero _ (add_eq_left.1 (E.inj (mem_disc.2 (hbd s hs t ht)) (center_mem p a)
      (sub_eq_zero.1 e)))
  · intro s _; simp only [lerp_closed h3 k3 s]
  · intro t ht; simp [lerp, h2 t ht]
  · intro t _; simp [lerp, circ, ℓ']

theorem Emb.mono {g : ℂ → ℂ} {p : ℂ} {a b : ℝ} (E : Emb g p a) (h : b ≤ a) : Emb g p b :=
  have s := closedBall_subset_closedBall (x := p) (Real.exp_le_exp.2 h)
  ⟨E.cont.mono s, E.inj.mono s⟩

theorem Emb.deg_mono {g : ℂ → ℂ} {p : ℂ} {a b : ℝ} (E : Emb g p a) {d : ℤ} (hd : Deg g p a d)
    (h : b ≤ a) : Deg g p b d := by
  simpa [Deg] using E.wind_map hd (wind_circ b 1) fun t _ =>
    (norm_circ b 1 t).le.trans (Real.exp_le_exp.2 h)

theorem Emb.congr {g g' : ℂ → ℂ} {p : ℂ} {a : ℝ} (E : Emb g p a)
    (e : EqOn g' g (closedBall p (Real.exp a))) : Emb g' p a := ⟨E.cont.congr e, E.inj.congr e.symm⟩

theorem Deg.congr {g g' : ℂ → ℂ} {p : ℂ} {a : ℝ} {d : ℤ} (hd : Deg g p a d)
    (e : EqOn g' g (closedBall p (Real.exp a))) : Deg g' p a d :=
  Wind.congr hd fun t _ => by rw [e (circ_mem p a 1 t), e (center_mem p a)]

theorem deg_id (p : ℂ) (a : ℝ) : Deg id p a 1 := (wind_circ a 1).congr fun t _ => by simp

/-- Composition of degrees. -/
theorem Deg.comp {g h : ℂ → ℂ} {p : ℂ} {a b : ℝ} {d d' : ℤ} (F : Emb h (g p) b)
    (hm : MapsTo g (closedBall p (Real.exp a)) (closedBall (g p) (Real.exp b)))
    (hd : Deg g p a d) (hd' : Deg h (g p) b d') : Deg (fun z => h (g z)) p a (d * d') :=
  Wind.congr (F.wind_map hd' hd fun t _ => by rw [← dist_eq_norm]; exact hm (circ_mem p a 1 t))
    fun t _ => by simp

/-- The winding number of the image of a circle does not depend on the base point inside. -/
theorem Emb.wind_base {g : ℂ → ℂ} {p q : ℂ} {a : ℝ} (E : Emb g p a) {d : ℤ} (hd : Deg g p a d)
    (hq : ‖q - p‖ < Real.exp a) : Wind (fun t => g (p + circ a 1 t) - g q) d := by
  let c : ℝ → ℂ := fun s => p + (s : ℂ) * (q - p)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, ‖c s - p‖ < Real.exp a := by
    intro s hs
    simp only [c, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hq
  have hcc : Continuous c := continuous_const.add (continuous_ofReal.mul continuous_const)
  refine LoopHom.wind ⟨fun st => g (p + circ a 1 st.2) - g (c st.1), ?_, ?_, ?_, ?_, ?_⟩ hd
  · exact (E.cont.comp (continuous_const.add ((continuous_circ a 1).comp continuous_snd)).continuousOn
      fun st _ => circ_mem p a 1 st.2).sub (E.cont.comp (hcc.comp continuous_fst).continuousOn
      fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => mem_closedBall.2 (by rw [dist_eq_norm]; exact (hc _ hst.1).le))
  · intro s hs t _ e
    have := E.inj (circ_mem p a 1 t) (mem_closedBall.2 (by rw [dist_eq_norm]; exact (hc s hs).le)) (sub_eq_zero.1 e)
    have h2 := hc s hs
    simp only at this
    rw [← this] at h2
    simp [norm_circ] at h2
  · intro s _; simp only [circ_closed]
  · intro t _; simp [c]
  · intro t _; simp [c]

/-- Moving the center inside a larger disc keeps the degree. -/
theorem Emb.deg_shift {g : ℂ → ℂ} {p q : ℂ} {a b : ℝ} (E : Emb g p a) {d : ℤ} (hd : Deg g p a d)
    (hq : ‖q - p‖ + Real.exp b ≤ Real.exp a) : Emb g q b ∧ Deg g q b d := by
  have hsub : closedBall q (Real.exp b) ⊆ closedBall p (Real.exp a) :=
    closedBall_subset_closedBall' (by rw [dist_eq_norm]; linarith)
  have F : Emb g q b := ⟨E.cont.mono hsub, E.inj.mono hsub⟩
  refine ⟨F, ?_⟩
  obtain ⟨d', hd'⟩ := F.exists_deg
  have hlt : ‖q - p‖ < Real.exp a := by linarith [Real.exp_pos b]
  -- homotope the small circle about `q` to the big circle about `p`
  let c : ℝ → ℂ := fun s => q + (s : ℂ) * (p - q)
  let r : ℝ → ℝ := fun s => (1 - s) * Real.exp b + s * Real.exp a
  let H : ℝ × ℝ → ℂ := fun st => c st.1 + (r st.1 : ℂ) * circ 0 1 st.2
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s := fun s hs => by
    simp only [r]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; simpa using Real.exp_pos b
    · have := mul_pos h (Real.exp_pos a)
      nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (Real.exp_pos b).le]
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ‖H (s, t) - c s‖ = r s := fun s hs t => by
    simp [H, norm_circ, abs_of_pos (hr s hs)]
  have hcn : ∀ s ∈ Icc (0 : ℝ) 1, ‖c s - p‖ = (1 - s) * ‖q - p‖ := fun s hs => by
    have e : c s - p = ((1 - s : ℝ) : ℂ) * (q - p) := by simp only [c]; push_cast; ring
    rw [e, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  have hcm : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ closedBall p (Real.exp a) := fun s hs => by
    rw [mem_closedBall, dist_eq_norm, hcn s hs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans hlt.le
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H (s, t) ∈ closedBall p (Real.exp a) := by
    intro s hs t
    rw [mem_closedBall, dist_eq_norm]
    calc ‖H (s, t) - p‖ ≤ ‖H (s, t) - c s‖ + ‖c s - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.exp a := by
        rw [hdist s hs, hcn s hs]; simp only [r]; nlinarith [hs.1, hs.2]
  have hcc : Continuous c := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hH : Continuous H := (hcc.comp continuous_fst).add
    ((continuous_ofReal.comp (f := fun st : ℝ × ℝ => r st.1) (by simp only [r]; fun_prop)).mul
      ((continuous_circ 0 1).comp continuous_snd))
  have scale : ∀ (x : ℝ) t, cexp (x : ℂ) * circ 0 1 t = circ x 1 t := fun x t => by
    simp [circ, Complex.exp_add]
  have hom : LoopHom (fun t => g (q + circ b 1 t) - g q) (fun t => g (p + circ a 1 t) - g p) := by
    refine ⟨fun st => g (H st) - g (c st.1), ?_, ?_, ?_, ?_, ?_⟩
    · exact (E.cont.comp hH.continuousOn fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hmem _ hst.1 _).sub
        (E.cont.comp (hcc.comp continuous_fst).continuousOn fun (st : ℝ × ℝ) (hst : st ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) => hcm _ hst.1)
    · intro s hs t _ e
      have := hdist s hs t
      rw [E.inj (hmem s hs t) (hcm s hs) (sub_eq_zero.1 e), sub_self, norm_zero] at this
      exact (hr s hs).ne this
    · intro s _; simp only [H, circ_closed]
    · intro t _; simp [H, c, r, scale]
    · intro t _; simp [H, c, r, scale]
  rwa [Wind.unique (hom.wind hd') hd] at hd'

end Fried.Thurston
