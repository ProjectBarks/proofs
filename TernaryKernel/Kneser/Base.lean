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

public import TernaryKernel.Kneser.Geo

/-! # A family of generic base points near `1` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Kn

noncomputable section

open TernaryKernel CoreLib OrbitLib
open scoped Matrix

variable {Z : Setup}

/-- `√-δ`. -/
def om : Z.K := ⟨0, 1⟩

theorem cj_om : cjQ (om : Z.K) = -om := by ext <;> simp [om]
theorem om_mul_om : (om : Z.K) * om = -(Z.δ : Z.K) := by
  ext <;> simp [om, qa_re_mul]

/-- The real part, doubled. -/
def tr (t : Z.K) : Z.K := t + cjQ t

theorem cj_tr (t : Z.K) : cjQ (tr t) = tr t := by rw [tr, map_add, cjQ_cjQ, add_comm]

theorem tr_eq (t : Z.K) : tr t = sc (2 * t.re) := by ext <;> simp [tr]; ring

/-- `1 + c r²`. -/
def den (c r : Z.K) : Z.K := 1 + c * (r * r)

theorem den_ne {c : ℕ} (r : ℚ) : den (c : Z.K) (sc r) ≠ 0 := by
  rw [den, ← sc_natCast, ← sc_mul, ← sc_mul, ← sc_one, ← sc_add']
  intro h
  have : (0 : ℚ) < 1 + c * (r * r) := by rw [← sq]; positivity
  exact this.ne' (sc_inj' h)

theorem den_tr_ne (c : ℕ) (t : Z.K) : den (c : Z.K) (tr t) ≠ 0 := by
  rw [tr_eq]; exact den_ne _

/-- Cosine and sine of a rational rotation. -/
def cs (c r : Z.K) : Z.K := (1 - c * (r * r)) * (den c r)⁻¹
def sn (c r : Z.K) : Z.K := 2 * r * (den c r)⁻¹

theorem cs_sq {c r : Z.K} (h : den c r ≠ 0) : cs c r * cs c r + c * (sn c r * sn c r) = 1 := by
  have : (den c r)⁻¹ * den c r = 1 := inv_mul_cancel₀ h
  unfold cs sn
  generalize (den c r)⁻¹ = i at *
  unfold den at *
  linear_combination (i * (1 + c * (r * r)) + 1) * this

theorem cj_cs {c r : Z.K} (hc : cjQ c = c) (hr : cjQ r = r) : cjQ (cs c r) = cs c r := by
  simp [cs, den, hc, hr]
theorem cj_sn {c r : Z.K} (hc : cjQ c = c) (hr : cjQ r = r) : cjQ (sn c r) = sn c r := by
  simp [sn, den, hc, hr, map_ofNat]

/-- A rotation in `⟨e₀, e₁⟩`. -/
def kb (t : Z.K) : M3 Z.K :=
  top (cs Z.b₁ (tr t)) (-(Z.b₁ * sn Z.b₁ (tr t))) (sn Z.b₁ (tr t)) (cs Z.b₁ (tr t)) 1

/-- A rotation in `⟨e₁, e₂⟩` of determinant one. -/
def mu (t : Z.K) : Z.K := cs Z.δ (tr t) + om * sn Z.δ (tr t)

def sb (t : Z.K) : M3 Z.K := blk (mu t) 0 0 (cjQ (mu t))

theorem kb_zero : kb (0 : Z.K) = 1 := by simp [kb, tr, cs, sn, den, top_one]
theorem sb_zero : sb (0 : Z.K) = 1 := by simp [sb, mu, tr, cs, sn, den, blk_one]

theorem inSU_kb (t : Z.K) : (Fz Z).InSU (kb t) := by
  have h := cs_sq (den_tr_ne Z.b₁ t)
  have c1 := cj_cs (map_natCast cjQ Z.b₁) (cj_tr t)
  have c2 := cj_sn (map_natCast cjQ Z.b₁) (cj_tr t)
  unfold kb
  generalize cs (Z.b₁ : Z.K) (tr t) = a at *
  generalize sn (Z.b₁ : Z.K) (tr t) = b at *
  refine ⟨by rw [det_top]; linear_combination h, Form.iso_of_entry fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [top, Form.J, Form.h, c1, c2]
  · linear_combination h
  · ring
  · ring
  · linear_combination (Z.b₁ : Z.K) * h

theorem mu_mul (t : Z.K) : mu t * cjQ (mu t) = 1 := by
  have h := cs_sq (den_tr_ne Z.δ t)
  rw [mu, map_add, map_mul, cj_om, cj_cs (map_natCast cjQ Z.δ) (cj_tr t),
    cj_sn (map_natCast cjQ Z.δ) (cj_tr t)]
  linear_combination h - sn (Z.δ : Z.K) (tr t) ^ 2 * om_mul_om (Z := Z)

theorem inH_sb (t : Z.K) : (Fz Z).IsH (sb t) := by
  have h := mu_mul t
  unfold sb
  generalize mu t = a at *
  refine Form.inH_blk ⟨by rw [det_blk]; linear_combination h, Form.iso_of_entry fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [blk, Form.J, Form.h]
  · linear_combination (Z.b₁ : Z.K) * h
  · linear_combination (Z.b₂ : Z.K) * h

theorem sn_ne (c : ℕ) {t : Z.K} (ht : t.re ≠ 0) : sn (c : Z.K) (tr t) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (inv_ne_zero (den_tr_ne c t))
  rw [tr_eq]; exact fun h ↦ ht (by simpa using sc_inj' (s := 0) h)

theorem mu_ne {t : Z.K} (ht : t.re ≠ 0) : mu t ≠ 1 := fun h ↦ by
  have h' := congrArg cjQ h
  rw [mu, map_add, map_mul, cj_om, cj_cs (map_natCast cjQ Z.δ) (cj_tr t),
    cj_sn (map_natCast cjQ Z.δ) (cj_tr t), map_one] at h'
  rw [mu] at h
  have : 2 * om * sn (Z.δ : Z.K) (tr t) = 0 := by linear_combination h - h'
  have ho : (om : Z.K) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg QuadraticAlgebra.im h0)
  simp [ho, sn_ne Z.δ ht] at this

def kB (t : Z.K) : Z.G := toSU (kb t) (inSU_kb t)
def sB (t : Z.K) : Z.G := toSU (sb t) (inH_sb t).1

/-- `k⁻¹ e₀` has the same `np` as `k e₀`. -/
theorem np_inv (k : Z.G) : np (av k⁻¹ e0) = np (av k e0) := by
  have : av k⁻¹ e0 0 = cjQ (av k e0 0) := by rw [← hh_e0 (av k⁻¹ e0), hh_av_inv, hh_swap, hh_e0]
  rw [np_eq, np_eq, nv_av, nv_av, this, nq_cj]

/-- `k e₀ ⟂ e₀ - k s k⁻¹ e₀` for `s ∈ H`. -/
theorem hh_conj (k : Z.G) {s : Z.G} (hs : InH (mat s)) :
    hh (av k e0) (e0 - av (k * s * k⁻¹) e0) = 0 := by
  have h1 : hh (av k e0) e0 = hh e0 (av k⁻¹ e0) := by rw [← hh_av k⁻¹, av_inv]
  have h2 : hh e0 (av s (av k⁻¹ e0)) = hh e0 (av k⁻¹ e0) := by
    rw [hh_swap (av s _), hh_swap (av k⁻¹ e0), hh_e0, hh_e0,
      show av s (av k⁻¹ e0) 0 = av k⁻¹ e0 0 from (isH_mat hs).mulVec_zero _]
  rw [hh_sub_r, av_mul, av_mul, hh_av, h1, h2, sub_self]

/-- The properties of the base point. -/
structure Gen (k s : Z.G) : Prop where
  hH : InH (mat s)
  hnp : np (av k e0) ≠ 0
  hd : e0 - av (k * s * k⁻¹) e0 ≠ 0
  h2 : hh e2 (e0 - av (k * s * k⁻¹) e0) = 0
  h2' : hh e2 (av k e0) = 0

theorem gen_base {t : Z.K} (ht : t.re ≠ 0) : Gen (kB t) (sB t) := by
  have hH : InH (mat (sB t)) := (inH_sb t).2
  have hk2 : ∀ x : Vec Z, av (kB t) x 2 = x 2 := fun x ↦ by
    simp [av, kB, kb, top, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hs : ∀ x : Vec Z, av (sB t) x = ![x 0, mu t * x 1, cjQ (mu t) * x 2] := fun x ↦ by
    rw [av, show mat (sB t) = blk (mu t) 0 0 (cjQ (mu t)) from rfl, blk_mulVec]; simp
  have hnp : np (av (kB t) e0) ≠ 0 := (np_pos (by rw [av_e0]; exact sn_ne Z.b₁ ht)).ne'
  have hi2 : av (kB t)⁻¹ e0 2 = 0 := by rw [← hk2 (av _ _), av_inv']; rfl
  have hz2 : av (kB t) e0 2 = 0 := hk2 _
  have he2 : ∀ x : Vec Z, x 2 = 0 → hh e2 x = 0 := fun x hx ↦ by simp [hh, Form.h, e2, hx]
  refine ⟨hH, hnp, fun h ↦ ?_, he2 _ ?_, he2 _ hz2⟩
  · have h1 : av (sB t) (av (kB t)⁻¹ e0) = av (kB t)⁻¹ e0 := by
      have := congrArg (av (kB t)⁻¹) (sub_eq_zero.1 h)
      rwa [av_mul, av_mul, av_inv, eq_comm] at this
    have h3 := congrFun h1 1
    rw [hs] at h3
    have h4 : av (kB t)⁻¹ e0 1 = 0 := by
      have : (mu t - 1) * av (kB t)⁻¹ e0 1 = 0 := by
        simp at h3; linear_combination h3
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (mu_ne ht))
    apply hnp
    rw [← np_inv, np, h4, hi2]; simp [nq]
  · rw [Pi.sub_apply, av_mul, av_mul, hk2, hs]; simp [hi2, e0] at *

end

end TorusLib.Kn
