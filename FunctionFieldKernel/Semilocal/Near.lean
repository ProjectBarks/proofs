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

public import FunctionFieldKernel.Semilocal.Witness

/-!
# Approximation on a quadratic torus and on the binorm quadric
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal.Cr

open KernelCore Filter Topology
open KernelCore.Algebra (Q sc coord ofCoord qinv emb Bd)
open KernelCore.Approx (pure bil sqn Ctx nv)
open Semilocal Semilocal.Env
open KernelCore.Embed (IsNorm nrm nrms)

noncomputable section

/-! ### Approximation of tuples -/

section Pi

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- Weak approximation of tuples for conditions holding near given points. -/
theorem approx_pi {n : ℕ} (V : Finset (Place k)) (P : ∀ v, (Fin n → Kv v) → Prop)
    (h : ∀ v ∈ V, ∃ x, ∀ᶠ y in 𝓝 x, P v y) :
    ∃ y : Fin n → k, ∀ v ∈ V, P v fun i => emb v (y i) := by
  classical
  choose x hx using h
  choose e he hx using fun v hv => Metric.eventually_nhds_iff.1 (hx v hv)
  obtain ⟨ε, hε, hle⟩ := KernelCore.Approx.exists_pos_le V (fun v => if hv : v ∈ V then e v hv / 2 else 1)
    fun v hv => by rw [dite_eq_left hv]; exact half_pos (he v hv)
  choose y hy using fun i : Fin n =>
    KernelCore.Approx.weak_k V (fun v => if hv : v ∈ V then x v hv i else 0) hε
  refine ⟨y, fun v hv => hx v hv ((dist_pi_lt_iff (he v hv)).2 fun i => ?_)⟩
  have h1 := hy i v hv
  have h2 := hle v hv
  rw [dite_eq_left hv] at h1 h2
  rw [dist_eq_norm]
  linarith [he v hv]

end Pi

/-! ### The torus in coordinates -/

section Tor

variable {F : Type} [Field F] [NeZero (2 : F)] {a b : F}

/-- Coordinates of a product on the torus. -/
def tmul (d : F) (x y : F × F) : F × F := (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `x / x̄` in coordinates. -/
def tsq (d : F) (x : F × F) : F × F :=
  ((x.1 ^ 2 + d * x.2 ^ 2) / nrm d x.1 x.2, 2 * x.1 * x.2 / nrm d x.1 x.2)

theorem nrm_tmul (d : F) (x y : F × F) :
    nrm d (tmul d x y).1 (tmul d x y).2 = nrm d x.1 x.2 * nrm d y.1 y.2 :=
  KernelCore.Embed.nrm_mul _ _ _ _ _

theorem nrm_tsq (d : F) {x : F × F} (h : nrm d x.1 x.2 ≠ 0) :
    nrm d (tsq d x).1 (tsq d x).2 = 1 := by
  simp only [tsq]; generalize hn : nrm d x.1 x.2 = n at h
  unfold nrm at hn ⊢; subst hn; field_simp; ring

/-- Hilbert 90 in coordinates. -/
theorem exists_tsq {d : F} (hd : d ≠ 0) {u : F × F} (hu : nrm d u.1 u.2 = 1) :
    ∃ w : F × F, nrm d w.1 w.2 ≠ 0 ∧ tsq d w = u := by
  obtain ⟨p, q⟩ := u
  unfold nrm at hu
  simp only at hu
  by_cases hp : 1 + p = 0
  · obtain rfl : p = -1 := by linear_combination hp
    obtain rfl : q = 0 := by
      have : d * q ^ 2 = 0 := by linear_combination -hu
      simpa [hd] using this
    refine ⟨(0, 1), by simpa [nrm] using hd, ?_⟩
    ext <;> simp [tsq, nrm, hd]
  · have hn : nrm d (1 + p) q = 2 * (1 + p) := by unfold nrm; linear_combination hu
    have h2 : (2 : F) ≠ 0 := two_ne'
    refine ⟨(1 + p, q), by simp [hn, hp, h2], ?_⟩
    ext <;> simp only [tsq, hn] <;> field_simp
    · linear_combination -hu

theorem exists_tsq_mul {d : F} (hd : d ≠ 0) {x y : F × F} (hx : nrm d x.1 x.2 ≠ 0)
    (hy : nrm d y.1 y.2 = nrm d x.1 x.2) :
    ∃ w : F × F, nrm d w.1 w.2 ≠ 0 ∧ tmul d x (tsq d w) = y := by
  set n := nrm d x.1 x.2 with hn
  have hn' : x.1 ^ 2 - d * x.2 ^ 2 = n := rfl
  obtain ⟨w, hw, hu⟩ := exists_tsq hd (u := tmul d (x.1 / n, -x.2 / n) y) (by
    rw [nrm_tmul, hy]; simp only [nrm]; field_simp; linear_combination hn')
  refine ⟨w, hw, ?_⟩
  rw [hu]
  ext <;> simp only [tmul] <;> field_simp
  · linear_combination y.1 * hn'
  · linear_combination y.2 * hn'

end Tor

/-! ### The binorm quadric -/

section Quad

variable {F : Type} [Field F] [NeZero (2 : F)]

/-- The bilinear form of `N_{d₁} - c N_{d₂}`. -/
def qbf (d₁ d₂ c : F) (x y : Fin 4 → F) : F :=
  x 0 * y 0 - d₁ * x 1 * y 1 - c * (x 2 * y 2 - d₂ * x 3 * y 3)

/-- The second intersection of the line `p + t u` with the quadric. -/
def qpr (d₁ d₂ c : F) (p u : Fin 4 → F) : Fin 4 → F :=
  qbf d₁ d₂ c u u • p - (2 * qbf d₁ d₂ c p u) • u

/-- The second norm, normalized by a square. -/
def qrat (d₂ : F) (x : Fin 4 → F) : F := 1 - d₂ * (x 3 / x 2) ^ 2

variable {d₁ d₂ c : F} {p : Fin 4 → F}

theorem qbf_qpr (hp : qbf d₁ d₂ c p p = 0) (u : Fin 4 → F) :
    qbf d₁ d₂ c (qpr d₁ d₂ c p u) (qpr d₁ d₂ c p u) = 0 := by
  simp only [qpr, qbf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  linear_combination (u 0 * u 0 - d₁ * u 1 * u 1 - c * (u 2 * u 2 - d₂ * u 3 * u 3)) ^ 2 * hp

theorem qpr_sub {w : Fin 4 → F} (hp : qbf d₁ d₂ c p p = 0) (hw : qbf d₁ d₂ c w w = 0) :
    qpr d₁ d₂ c p (w - p) = (-(2 * qbf d₁ d₂ c p w)) • w := by
  have h1 : qbf d₁ d₂ c (w - p) (w - p) = -(2 * qbf d₁ d₂ c p w) := by
    simp only [qbf, Pi.sub_apply] at hp hw ⊢; linear_combination hp + hw
  have h2 : qbf d₁ d₂ c p (w - p) = qbf d₁ d₂ c p w := by
    simp only [qbf, Pi.sub_apply] at hp ⊢; linear_combination -hp
  rw [qpr, h1, h2, smul_sub]; module

/-- A point of the quadric over `t`. -/
def qtg (d₂ : F) (t : F × F) (s : F) : Fin 4 → F :=
  ![(1 - d₂ * s ^ 2) * t.1, (1 - d₂ * s ^ 2) * t.2, 1 + d₂ * s ^ 2, 2 * s]

theorem qbf_qtg {t : F × F} (ht : nrm d₁ t.1 t.2 = c) (s : F) :
    qbf d₁ d₂ c (qtg d₂ t s) (qtg d₂ t s) = 0 := by
  simp [qbf, qtg]; unfold nrm at ht
  linear_combination (1 - d₂ * s ^ 2) ^ 2 * ht

theorem exists_qtg (hd₂ : d₂ ≠ 0) (hc : c ≠ 0) (hp : nrm d₂ (p 2) (p 3) ≠ 0) (t : F × F)
    {δ : F} (hδ : δ ≠ 0) : ∃ s ∈ ({0, δ, -δ} : Set F), qbf d₁ d₂ c p (qtg d₂ t s) ≠ 0 := by
  by_contra! H
  have h0 := H 0 (by simp)
  have h1 := H δ (by simp)
  have h2 := H (-δ) (by simp)
  simp [qbf, qtg] at h0 h1 h2
  have hD : 4 * c * d₂ * δ * p 3 = 0 := by linear_combination h1 - h2
  have hC : 4 * c * d₂ * δ ^ 2 * p 2 = 0 := by linear_combination -h1 - h2 + 2 * (1 - d₂ * δ ^ 2) * h0
  have h4 : (4 : F) ≠ 0 := four_ne_zero'
  simp [hd₂, hc, hδ, h4] at hC hD
  simp [nrm, hC, hD] at hp

end Quad
/-! ### Local continuity -/

section Cont

variable {F : Type} [NormedField F] [NeZero (2 : F)]

theorem continuous_tmul_tsq (d : F) (x : F × F) {w : F × F} (hw : nrm d w.1 w.2 ≠ 0) :
    ContinuousAt (fun y : Fin 2 → F => tmul d x (tsq d (y 0, y 1))) ![w.1, w.2] := by
  have hn : Continuous fun y : Fin 2 → F => nrm d (y 0) (y 1) := by unfold nrm; fun_prop
  have hw' : nrm d (![w.1, w.2] 0) (![w.1, w.2] 1) ≠ 0 := hw
  unfold tmul tsq
  dsimp only
  have h1 : ContinuousAt (fun y : Fin 2 → F => (y 0 ^ 2 + d * y 1 ^ 2) / nrm d (y 0) (y 1))
      ![w.1, w.2] := ContinuousAt.div (by fun_prop) hn.continuousAt hw'
  have h2 : ContinuousAt (fun y : Fin 2 → F => 2 * y 0 * y 1 / nrm d (y 0) (y 1))
      ![w.1, w.2] := ContinuousAt.div (by fun_prop) hn.continuousAt hw'
  fun_prop

theorem continuous_qpr (d₁ d₂ c : F) (p : Fin 4 → F) : Continuous (qpr d₁ d₂ c p) := by
  unfold qpr qbf; fun_prop

theorem continuous_qtg (d₂ : F) (t : F × F) : Continuous (qtg d₂ t) := by
  unfold qtg
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem continuousAt_qrat (d₂ : F) {x : Fin 4 → F} (hx : x 2 ≠ 0) : ContinuousAt (qrat d₂) x := by
  unfold qrat
  exact continuousAt_const.sub (continuousAt_const.mul
    (((continuous_apply 3).continuousAt.div (continuous_apply 2).continuousAt hx).pow 2))

/-- A local parameter for the quadric. -/
theorem exists_qpr_near {d₁ d₂ c : F} {p : Fin 4 → F} (hd₂ : d₂ ≠ 0) (hc : c ≠ 0)
    (hp : qbf d₁ d₂ c p p = 0) (hp2 : nrm d₂ (p 2) (p 3) ≠ 0) {t : F × F}
    (ht : nrm d₁ t.1 t.2 = c) {π : F} (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, ∀ᶠ u' in 𝓝 u, qpr d₁ d₂ c p u' 2 ≠ 0 ∧ ‖qrat d₂ (qpr d₁ d₂ c p u') - 1‖ < ε := by
  have h0 : qtg d₂ t 0 2 ≠ 0 := by simp [qtg]
  have hr0 : qrat d₂ (qtg d₂ t 0) = 1 := by simp [qrat, qtg]
  have hev : ∀ᶠ s in 𝓝 (0 : F), qtg d₂ t s 2 ≠ 0 ∧ ‖qrat d₂ (qtg d₂ t s) - 1‖ < ε := by
    have hc1 := (continuous_qtg d₂ t).continuousAt (x := 0)
    refine (((continuous_apply 2).continuousAt.comp hc1).eventually_ne h0).and ?_
    have := (((continuousAt_qrat d₂ h0).comp hc1).sub_const 1).norm
    exact this.eventually (gt_mem_nhds (by simpa [hr0] using hε))
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : F, δ ≠ 0 ∧ ∀ s ∈ ({0, δ, -δ} : Set F),
      qtg d₂ t s 2 ≠ 0 ∧ ‖qrat d₂ (qtg d₂ t s) - 1‖ < ε := by
    have hneg : ∀ᶠ s in 𝓝 (0 : F), qtg d₂ t (-s) 2 ≠ 0 ∧ ‖qrat d₂ (qtg d₂ t (-s)) - 1‖ < ε :=
      (continuous_neg.tendsto' 0 0 neg_zero).eventually hev
    obtain ⟨n, h1, h2⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ1).eventually
      (hev.and hneg)).exists
    refine ⟨_, pow_ne_zero n hπ, ?_⟩
    rintro s (rfl | rfl | rfl)
    exacts [hev.self_of_nhds, h1, h2]
  obtain ⟨s, hs, hne⟩ := exists_qtg hd₂ hc hp2 t hδ
  obtain ⟨hs2, hs3⟩ := hδ' s hs
  have hk : -(2 * qbf d₁ d₂ c p (qtg d₂ t s)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero two_ne' hne)
  have e := qpr_sub hp (qbf_qtg (d₂ := d₂) ht s)
  refine ⟨qtg d₂ t s - p, ?_⟩
  have hc1 := (continuous_qpr d₁ d₂ c p).continuousAt (x := qtg d₂ t s - p)
  have h2 : qpr d₁ d₂ c p (qtg d₂ t s - p) 2 ≠ 0 := by rw [e]; exact mul_ne_zero hk hs2
  have h3 : qrat d₂ (qpr d₁ d₂ c p (qtg d₂ t s - p)) = qrat d₂ (qtg d₂ t s) := by
    rw [e]; simp only [qrat, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hk]
  refine (((continuous_apply 2).continuousAt.comp hc1).eventually_ne h2).and ?_
  exact (((continuousAt_qrat d₂ h2).comp hc1).sub_const 1).norm.eventually
    (gt_mem_nhds (by simpa [h3] using hs3))

end Cont

/-! ### Global statements -/

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- **Binorms with approximation.** A product of norms from two quadratic extensions splits
with second factor close to `1` on `V`. -/
theorem exists_binorm_near (V : Finset (Place k)) {d₁ d₂ : k} (hd₂ : d₂ ≠ 0) {c : kˣ}
    (h : c ∈ nrms d₂ ⊔ nrms d₁) (ε : Place k → ℝ) (hε : ∀ v ∈ V, 0 < ε v ∧ ε v ≤ 1)
    (ht : ∀ v ∈ V, IsNorm (emb v d₁) (emb v c)) :
    ∃ m : k, m ≠ 0 ∧ IsNorm d₂ m ∧ IsNorm d₁ (c * m) ∧ ∀ v ∈ V, nv v (m - 1) < ε v := by
  obtain ⟨m, hm, hcm⟩ := KernelCore.Embed.mem_sup_nrms.1 h
  obtain ⟨A, B, hAB⟩ := hcm
  obtain ⟨C, D, hCD⟩ := hm
  have hp2 : nrm d₂ C D ≠ 0 := fun h0 => m.ne_zero (hCD.trans h0)
  set p : Fin 4 → k := ![A, B, C, D]
  have hp : qbf d₁ d₂ c p p = 0 := by
    simp [qbf, p]; linear_combination -hAB + c * hCD
  obtain ⟨u, hu⟩ := approx_pi V
    (fun v u => qpr (emb v d₁) (emb v d₂) (emb v c) (fun i => emb v (p i)) u 2 ≠ 0 ∧
      ‖qrat (emb v d₂) (qpr (emb v d₁) (emb v d₂) (emb v c) (fun i => emb v (p i)) u) - 1‖ < ε v)
    fun v hv => by
      obtain ⟨x, y, hxy⟩ := ht v hv
      refine exists_qpr_near ((map_ne_zero _).2 hd₂) ((map_ne_zero _).2 c.ne_zero) ?_ ?_
        (t := (x, y)) hxy.symm (KernelCore.Algebra.pi_ne_zero v) (KernelCore.Algebra.norm_pi_lt v) (hε v hv).1
      · have := congrArg (emb v) hp; simpa [qbf] using this
      · have := (map_ne_zero (emb v)).2 hp2
        simp only [nrm, map_sub, map_mul, map_pow] at this; exact this
  rcases V.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨m, m.ne_zero, ⟨C, D, hCD⟩, ⟨A, B, hAB⟩, by simp⟩
  set x := qpr d₁ d₂ c p u
  have hx : ∀ v i, qpr (emb v d₁) (emb v d₂) (emb v c) (fun i => emb v (p i))
      (fun i => emb v (u i)) i = emb v (x i) := fun v i => by simp [x, qpr, qbf, map_ofNat]
  simp only [hx, qrat] at hu
  have h2 : x 2 ≠ 0 := fun h0 => (hu v0 hv0).1 (by rw [h0, map_zero])
  have hq := qbf_qpr hp u
  change qbf d₁ d₂ c x x = 0 at hq
  unfold qbf at hq
  have hN : x 0 ^ 2 - d₁ * x 1 ^ 2 = c * (x 2 ^ 2 - d₂ * x 3 ^ 2) := by linear_combination hq
  have hr : qrat d₂ x = (x 2 ^ 2 - d₂ * x 3 ^ 2) / x 2 ^ 2 := by unfold qrat; field_simp
  have h0 : qrat d₂ x ≠ 0 := fun h0 => by
    have := (hu v0 hv0).2
    have e : 1 - emb v0 d₂ * (emb v0 (x 3) / emb v0 (x 2)) ^ 2 = 0 := by
      simpa [qrat] using congrArg (emb v0) h0
    rw [e] at this
    simp at this
    exact absurd (this.trans_le (hε v0 hv0).2) (lt_irrefl _)
  refine ⟨qrat d₂ x, h0, ⟨1, x 3 / x 2, by simp [qrat]⟩, ⟨x 0 / x 2, x 1 / x 2, ?_⟩,
    fun v hv => by simpa [nv, qrat] using (hu v hv).2⟩
  rw [hr]; field_simp; linear_combination -hN

variable {E : Env k}

/-- `l` lies in `k(z)`. -/
def InT {F : Type} [Field F] {a b : F} (z l : Q F a b) : Prop := ∃ p q, l = lin z p q

theorem nrm_eq_nrd {F : Type} [Field F] {a b : F} (z : Q F a b) (p q : F) :
    nrm (bil z z) p q = nrd (lin z p q) := (nrd_lin z p q).symm

/-- **Approximation on a torus.** -/
theorem exists_torus_near {z : E.D} (hz : dsc z ≠ 0) {c : k} (hc : c ≠ 0)
    (hn : IsNorm (dsc z) c) (P : ∀ v, E.X.Dv v → Prop)
    (h : ∀ v ∈ E.V, ∃ t, InT (qmap (emb v) z) t ∧ nrd t = emb v c ∧ ∀ᶠ y in 𝓝 t, P v y) :
    ∃ l : E.U, InT z (l : E.D) ∧ nrd (l : E.D) = c ∧ ∀ v ∈ E.V, P v (qmap (emb v) (l : E.D)) := by
  obtain ⟨p, q, hpq⟩ := hn
  set d := bil z z
  have hx : nrm d p q = c := hpq.symm
  obtain ⟨w, hw⟩ := approx_pi (n := 2) E.V
    (fun v w => nrm (emb v d) (w 0) (w 1) ≠ 0 ∧
      P v (lin (qmap (emb v) z) (tmul (emb v d) (emb v p, emb v q) (tsq (emb v d) (w 0, w 1))).1
        (tmul (emb v d) (emb v p, emb v q) (tsq (emb v d) (w 0, w 1))).2)) fun v hv => by
    obtain ⟨_, ⟨t1, t2, rfl⟩, ht, hP⟩ := h v hv
    have hd' : emb v d ≠ 0 := (map_ne_zero _).2 hz
    have hx' : nrm (emb v d) (emb v p) (emb v q) = emb v c := by
      rw [← hx]; simp [nrm]
    have hc' : emb v c ≠ 0 := (map_ne_zero _).2 hc
    have ht' : nrm (emb v d) t1 t2 = emb v c := by rwa [nrd_lin, map_bil] at ht
    set x : Kv v × Kv v := (emb v p, emb v q)
    obtain ⟨w, hw, hwu⟩ := exists_tsq_mul (x := x) (y := (t1, t2)) hd' (by rw [hx']; exact hc')
      (ht'.trans hx'.symm)
    refine ⟨![w.1, w.2], ?_⟩
    have hcn : Continuous fun y : Fin 2 → Kv v => nrm (emb v d) (y 0) (y 1) := by
      unfold nrm; fun_prop
    refine (hcn.continuousAt.eventually_ne (show nrm (emb v d) (![w.1, w.2] 0) (![w.1, w.2] 1) ≠ 0
      from hw)).and ?_
    have hl : Continuous fun y : Kv v × Kv v => lin (qmap (emb v) z) y.1 y.2 := by fun_prop
    refine (hl.continuousAt.comp (continuous_tmul_tsq (emb v d) x hw)).eventually ?_
    change ∀ᶠ y in 𝓝 (lin (qmap (emb v) z) (tmul (emb v d) x (tsq (emb v d) w)).1
      (tmul (emb v d) x (tsq (emb v d) w)).2), P v y
    rwa [hwu]
  set y := tmul d (p, q) (tsq d (w 0, w 1))
  by_cases hw1 : nrm d (w 0) (w 1) = 0
  · have hV : nrd (lin z p q) = c := by rw [← nrm_eq_nrd, hx]
    refine ⟨toU (lin z p q), ?_⟩
    rw [val_toU (hV ▸ hc)]
    exact ⟨⟨p, q, rfl⟩, hV, fun v hv => absurd (by simpa [nrm] using congrArg (emb v) hw1)
      (hw v hv).1⟩
  have hy : nrd (lin z y.1 y.2) = c := by
    rw [← nrm_eq_nrd, nrm_tmul, nrm_tsq d hw1, mul_one, hx]
  refine ⟨toU (lin z y.1 y.2), ?_⟩
  rw [val_toU (hy ▸ hc)]
  refine ⟨⟨_, _, rfl⟩, hy, fun v hv => ?_⟩
  simpa [y, tmul, tsq, nrm, map_ofNat] using (hw v hv).2

end

end Semilocal.Cr
