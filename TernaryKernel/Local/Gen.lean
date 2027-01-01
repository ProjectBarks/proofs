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

public import TernaryKernel.Local.Link

/-!
# A normal subgroup containing the stabilizer of `r` is everything

Commutators with the torus of `SL₂(F)` give all Eichler transformations. These act
transitively on isotropic lines, and products of them give the full torus.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LSm

open CoreLib (QA SUq cjQ)
open OrbitLib (cjQ_cjQ)
open PlaneLib (iq mul_iq nq_one sc sc_eq_zero sc_inv_mul)
open V3
open scoped Matrix

noncomputable section

variable {F : Type} [Field F] [CharZero F] {δ b₁ b₂ : ℕ}

/-- `upF` for our form. -/
def up (b₁ b₂ : ℕ) (s l : QA F δ) : V3 (QA F δ) → V3 (QA F δ) := upF cjQ (cc F δ b₁ b₂) s l

/-- `dnF` for our form. -/
def dn (b₁ b₂ : ℕ) (s l : QA F δ) : V3 (QA F δ) → V3 (QA F δ) := dnF cjQ (cc F δ b₁ b₂) s l

theorem cj_inv {x y : QA F δ} (h : x * y = 1) : cjQ x * cjQ y = 1 := by
  rw [← map_mul, h, map_one]

theorem adm_th : Adm b₁ b₂ 0 (th : QA F δ) := adm_zero cj_th

theorem adm_thi : Adm b₁ b₂ 0 (-thi : QA F δ) := adm_zero (by rw [map_neg, cj_thi])

/-- The parameter whose commutator with `diag(2, 1/2)` is `m`. -/
def pre (m : QA F δ) : QA F δ := ⟨m.re, m.im / 3⟩

theorem pre_spec (m : QA F δ) : m + 2 * pre m + cjQ (pre m) = 4 * pre m := by
  ext <;> simp [pre, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> ring

theorem adm_pre {s m : QA F δ} (h : Adm b₁ b₂ s m) : Adm b₁ b₂ s (pre m) := by
  have e : pre m + cjQ (pre m) = m + cjQ m := by rw [add_cj, add_cj]; rfl
  rw [Adm, e]; exact h

/-- Moving an isotropic vector to the axis `q`. -/
theorem adm_axis {X Y Z Yi : QA F δ} (hi : Yi * Y = 1)
    (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0) :
    Adm b₁ b₂ (-(Z * Yi)) (cjQ X * cjQ Yi) ∧
      up b₁ b₂ (-(Z * Yi)) (cjQ X * cjQ Yi) ⟨X, Y, Z⟩ = ⟨0, Y, 0⟩ := by
  have hi' := cj_inv hi
  simp only [hw] at h
  refine ⟨?_, ?_⟩
  · simp only [Adm, map_mul, map_neg, cjQ_cjQ]
    linear_combination (Yi * cjQ Yi) * h - X * Yi * hi' - cjQ X * cjQ Yi * hi
  · simp only [up, upF, map_mul, map_neg, V3.mk.injEq, true_and, and_true]
    constructor
    · linear_combination cjQ Yi * h - X * hi'
    · linear_combination -Z * hi

/-- Moving the axis `q` to an isotropic vector. -/
theorem adm_from {X Y Z Yi : QA F δ} (hi : Yi * Y = 1)
    (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0) :
    Adm b₁ b₂ (Z * Yi) (X * Yi) ∧ up b₁ b₂ (Z * Yi) (X * Yi) ⟨0, Y, 0⟩ = ⟨X, Y, Z⟩ := by
  have hi' := cj_inv hi
  simp only [hw] at h
  refine ⟨?_, ?_⟩
  · simp only [Adm, map_mul]
    linear_combination (Yi * cjQ Yi) * h - X * Yi * hi' - cjQ X * cjQ Yi * hi
  · simp only [up, upF, V3.mk.injEq, true_and, and_true]
    constructor
    · linear_combination X * hi
    · linear_combination Z * hi

theorem adm_half (t : F) : Adm b₁ b₂ 1 (⟨-(cf F b₁ b₂) / 2, t⟩ : QA F δ) :=
  adm_of (by simp; ring)

theorem up_comm {s m u : QA F δ} (h : Adm b₁ b₂ s (pre m)) (hu : u * 2 = 1) (v : V3 (QA F δ)) :
    dgF 2 u (up b₁ b₂ s (pre m) v) = up b₁ b₂ s m (up b₁ b₂ s (pre m) (dgF 2 u v)) := by
  have hp := pre_spec m
  simp only [up, upF, dgF, V3.mk.injEq]
  refine ⟨?_, trivial, by linear_combination -(s * v.y) * hu⟩
  linear_combination -(u * v.y) * hp + (u * v.y) * h + -(2 * pre m * v.y) * hu

theorem dn_comm {s m u : QA F δ} (h : Adm b₁ b₂ s (pre m)) (hu : u * 2 = 1) (v : V3 (QA F δ)) :
    dgF u 2 (dn b₁ b₂ s (pre m) v) = dn b₁ b₂ s m (dn b₁ b₂ s (pre m) (dgF u 2 v)) := by
  have hp := pre_spec m
  simp only [dn, dnF, dgF, V3.mk.injEq]
  refine ⟨trivial, ?_, by linear_combination -(s * v.x) * hu⟩
  linear_combination -(u * v.x) * hp + (u * v.x) * h + -(2 * pre m * v.x) * hu

theorem comm_mem {G : Type} [Group G] {S : Subgroup G} [S.Normal] {d e f : G} (hd : d ∈ S)
    (h : d * e = f * e * d) : f ∈ S := by
  have : f = d * (e * d⁻¹ * e⁻¹) := by
    rw [← mul_assoc, ← mul_assoc, h]; group
  rw [this]
  exact mul_mem hd (Subgroup.Normal.conj_mem (H := S) _ (inv_mem hd) e)

namespace Wf

variable (W : Wf F δ b₁ b₂)

include W in
theorem exists_inv' {x : QA F δ} (hx : x ≠ 0) : ∃ y, y * x = 1 := ⟨iq x, by
  rw [mul_comm]; exact mul_iq (W.nq_ne hx)⟩

include W in
theorem half_ne (t : F) : (⟨-(cf F b₁ b₂) / 2, t⟩ : QA F δ) ≠ 0 := fun h =>
  W.cf_ne (by simpa using congrArg QuadraticAlgebra.re h)

theorem iso_p (g : SUq F δ b₁ b₂) : hw b₁ b₂ (W.ap g vp) (W.ap g vp) = 0 := by
  rw [hw_ap, hw_vp]; rfl

theorem iso_q (g : SUq F δ b₁ b₂) : hw b₁ b₂ (W.ap g vq) (W.ap g vq) = 0 := by
  rw [hw_ap, hw_vq]; rfl

include W in
theorem z_eq_zero {X Y Z : QA F δ} (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0)
    (h0 : X = 0 ∨ Y = 0) : Z = 0 := by
  apply W.cc_cancel
  rcases h0 with rfl | rfl <;> simpa [hw] using h

/-- An element moving `q` to the line of an isotropic vector off `p`. -/
theorem exists_from {X Y Z : QA F δ} (hY : Y ≠ 0)
    (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0) :
    ∃ e, W.ap e ⟨0, Y, 0⟩ = ⟨X, Y, Z⟩ ∧ ∀ v : V3 (QA F δ), (W.ap e v).y = v.y := by
  obtain ⟨Yi, hi⟩ := W.exists_inv' hY
  obtain ⟨ha, he⟩ := adm_from hi h
  obtain ⟨e, he'⟩ := W.exists_up ha
  exact ⟨e, (he' _).trans he, fun v => by rw [he']; rfl⟩

/-- An element sending `q` to `θ p`. -/
theorem exists_swap : ∃ w, ∀ Y, W.ap w ⟨0, Y, 0⟩ = ⟨th * Y, 0, 0⟩ := by
  obtain ⟨e, he⟩ := W.exists_up (adm_th (b₁ := b₁) (b₂ := b₂))
  obtain ⟨f, hf'⟩ := W.exists_dn (adm_thi (b₁ := b₁) (b₂ := b₂))
  refine ⟨f * e, fun Y => ?_⟩
  rw [ap_mul, he, hf']
  have := th_mul_thi W.hδ
  simp only [upF, dnF, map_zero, V3.mk.injEq]
  refine ⟨by ring, by linear_combination -Y * this, by ring⟩

/-- An element sending `p` to a multiple of an isotropic vector off `p`. -/
theorem exists_to {X Y Z : QA F δ} (hY : Y ≠ 0)
    (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0) :
    ∃ (x : SUq F δ b₁ b₂) (k : QA F δ), k ≠ 0 ∧ W.ap x vp = sm k ⟨X, Y, Z⟩ := by
  obtain ⟨e, he, -⟩ := W.exists_from hY h
  obtain ⟨w, hw'⟩ := W.exists_swap
  obtain ⟨Yi, hi⟩ := W.exists_inv' hY
  have ht := th_mul_thi W.hδ
  refine ⟨e * w⁻¹, thi * Yi, fun h0 => ?_, ?_⟩
  · have : (1 : QA F δ) = 0 := by linear_combination -ht - th * thi * hi + th * Y * h0
    exact one_ne_zero this
  · have e1 : W.ap w⁻¹ vp = sm (thi * Yi) ⟨0, Y, 0⟩ := W.ap_inv_eq (by
      rw [ap_sm, hw']
      simp only [sm, vp, V3.mk.injEq]
      refine ⟨by linear_combination ht + th * thi * hi, by ring, by ring⟩)
    rw [ap_mul, e1, ap_sm, he]

variable (S : Subgroup (SUq F δ b₁ b₂)) in
/-- Some element of `S` scales `p` by `α`. -/
def Has (α : QA F δ) : Prop := ∃ g ∈ S, W.ap g vp = ⟨α, 0, 0⟩

section

variable {W} {S : Subgroup (SUq F δ b₁ b₂)}

theorem Has.mul {α β : QA F δ} (h : W.Has S α) (h' : W.Has S β) : W.Has S (α * β) := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨k, hk, e'⟩ := h'
  refine ⟨g * k, mul_mem hg hk, ?_⟩
  rw [ap_mul, e', ← sm_vp, ap_sm, e]
  simp [sm, mul_comm]

theorem Has.inv {α β : QA F δ} (h : W.Has S α) (hi : β * α = 1) : W.Has S β := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨g⁻¹, inv_mem hg, W.ap_inv_eq ?_⟩
  rw [← sm_vp, ap_sm, e]
  simp [sm, vp, hi]

end

section

variable {W} {S : Subgroup (SUq F δ b₁ b₂)} [S.Normal] (hS : ∀ g, W.ap g vr = vr → g ∈ S)
include hS

theorem exists_dg_mem {t : F} (ht : t ≠ 0) :
    ∃ g ∈ S, ∀ v, W.ap g v = dgF (sc t) (sc t⁻¹) v := by
  obtain ⟨g, hg⟩ := W.exists_dg ht
  exact ⟨g, hS g (by rw [hg]; simp [dgF, vr]), hg⟩

theorem exists_up_mem {s m : QA F δ} (h : Adm b₁ b₂ s m) :
    ∃ g ∈ S, ∀ v, W.ap g v = up b₁ b₂ s m v := by
  obtain ⟨d, hd, hd'⟩ := exists_dg_mem hS (two_ne_zero (α := F))
  obtain ⟨e, he⟩ := W.exists_up (adm_pre h)
  obtain ⟨f, hf'⟩ := W.exists_up h
  refine ⟨f, comm_mem hd (e := e) (W.ext_ap fun v => ?_), hf'⟩
  have h2 := sc_inv_mul (δ := δ) (two_ne_zero (α := F))
  rw [sc_two] at h2
  rw [ap_mul, ap_mul, ap_mul, hd', hd', he, he, hf', sc_two]
  exact up_comm (adm_pre h) h2 v

theorem exists_dn_mem {s m : QA F δ} (h : Adm b₁ b₂ s m) :
    ∃ g ∈ S, ∀ v, W.ap g v = dn b₁ b₂ s m v := by
  obtain ⟨d, hd, hd'⟩ := exists_dg_mem hS (inv_ne_zero (two_ne_zero (α := F)))
  obtain ⟨e, he⟩ := W.exists_dn (adm_pre h)
  obtain ⟨f, hf'⟩ := W.exists_dn h
  refine ⟨f, comm_mem hd (e := e) (W.ext_ap fun v => ?_), hf'⟩
  have h2 := sc_inv_mul (δ := δ) (two_ne_zero (α := F))
  rw [sc_two] at h2
  rw [ap_mul, ap_mul, ap_mul, hd', hd', he, he, hf', inv_inv, sc_two]
  exact dn_comm (adm_pre h) h2 v

theorem exists_axis_mem {X Y Z : QA F δ} (hY : Y ≠ 0)
    (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0) :
    ∃ g ∈ S, W.ap g ⟨X, Y, Z⟩ = ⟨0, Y, 0⟩ ∧ ∀ t, W.ap g ⟨t, 0, 0⟩ = ⟨t, 0, 0⟩ := by
  obtain ⟨Yi, hi⟩ := W.exists_inv' hY
  obtain ⟨ha, he⟩ := adm_axis hi h
  obtain ⟨e, hm, he'⟩ := exists_up_mem hS ha
  exact ⟨e, hm, (he' _).trans he, fun t => by rw [he']; simp [up, upF]⟩

theorem exists_swap_mem : ∃ w ∈ S, ∀ Y, W.ap w ⟨0, Y, 0⟩ = ⟨th * Y, 0, 0⟩ := by
  obtain ⟨e, hem, he⟩ := exists_up_mem hS (adm_th (b₁ := b₁) (b₂ := b₂))
  obtain ⟨f, hfm, hf'⟩ := exists_dn_mem hS (adm_thi (b₁ := b₁) (b₂ := b₂))
  refine ⟨f * e, mul_mem hfm hem, fun Y => ?_⟩
  rw [ap_mul, he, hf']
  have := th_mul_thi W.hδ
  simp only [up, dn, upF, dnF, map_zero, V3.mk.injEq]
  refine ⟨by ring, by linear_combination -Y * this, by ring⟩

/-- Every isotropic vector off `p` is moved to `θ Y p`. -/
theorem exists_back_mem {X Y Z : QA F δ} (hY : Y ≠ 0)
    (h : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0) :
    ∃ g ∈ S, W.ap g ⟨X, Y, Z⟩ = ⟨th * Y, 0, 0⟩ := by
  obtain ⟨e, hem, he, -⟩ := exists_axis_mem hS hY h
  obtain ⟨w, hwm, hw'⟩ := exists_swap_mem hS
  exact ⟨w * e, mul_mem hwm hem, by rw [ap_mul, he, hw']⟩

theorem has_sc {t : F} (ht : t ≠ 0) : W.Has S (sc t) := by
  obtain ⟨g, hg, e⟩ := exists_dg_mem hS ht
  exact ⟨g, hg, by rw [e]; simp [dgF, vp]⟩

theorem has_th_mul {s l : QA F δ} (h : Adm b₁ b₂ s l) (hl : l ≠ 0) : W.Has S (th * l) := by
  obtain ⟨f, hf1, hf'⟩ := exists_dn_mem hS h
  have e : W.ap f vp = ⟨1, l, s⟩ := by rw [hf']; simp [dn, dnF, vp]
  have hiso := W.iso_p f
  rw [e] at hiso
  obtain ⟨g, hg, e'⟩ := exists_back_mem hS hl hiso
  exact ⟨g * f, mul_mem hg hf1, by rw [ap_mul, e, e']⟩

theorem has_all {α : QA F δ} (hα : α ≠ 0) : W.Has S α := by
  have hd : -(cf F b₁ b₂) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 W.cf_ne) two_ne_zero
  have hth : W.Has S th := by
    have := (has_th_mul hS (adm_half 0) (W.half_ne 0)).mul
      (has_sc hS (inv_ne_zero hd))
    rwa [mul_assoc, show (⟨-(cf F b₁ b₂) / 2, 0⟩ : QA F δ) = sc _ from rfl, mul_comm (sc _),
      sc_inv_mul hd, mul_one] at this
  have key : ∀ {s l : QA F δ}, Adm b₁ b₂ s l → l ≠ 0 → W.Has S l := fun h hl => by
    have := (hth.inv (by rw [mul_comm]; exact th_mul_thi W.hδ)).mul (has_th_mul hS h hl)
    rwa [← mul_assoc, mul_comm thi, th_mul_thi W.hδ, one_mul] at this
  by_cases him : α.im = 0
  · have e : α = sc α.re := QuadraticAlgebra.ext rfl him
    rw [e] at hα ⊢
    exact has_sc hS fun h => hα (sc_eq_zero.2 h)
  · set d := -(cf F b₁ b₂) / 2 with hdd
    set t : F := d * (α.re - 1) / (δ * α.im) with ht
    set β : QA F δ := ⟨d, t⟩ with hβ
    have hre : (α * β).re = d := by
      have := W.hδ
      simp only [hβ, QuadraticAlgebra.re_mul, ht]
      field_simp
      ring
    have hab : Adm b₁ b₂ 1 (α * β) := adm_of (by rw [hre, nq_one, hdd]; ring)
    have hne : α * β ≠ 0 := fun h => hd (by rw [← hre, h]; rfl)
    obtain ⟨βi, hi⟩ := W.exists_inv' (W.half_ne t)
    have := (key hab hne).mul ((key (adm_half t) (W.half_ne t)).inv hi)
    rwa [mul_assoc, mul_comm _ βi, hi, mul_one] at this

/-- **Generation.** A normal subgroup containing the stabilizer of `r` is everything. -/
theorem eq_top : S = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  -- move `g p` to the axis `p`
  obtain ⟨k, hk, α, hα⟩ : ∃ k ∈ S, ∃ α, W.ap (k * g) vp = ⟨α, 0, 0⟩ := by
    have hiso := W.iso_p g
    obtain ⟨X, Y, Z, e⟩ : ∃ X Y Z, W.ap g vp = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
    rw [e] at hiso
    by_cases hY : Y = 0
    · obtain rfl := W.z_eq_zero hiso (Or.inr hY)
      subst hY
      exact ⟨1, one_mem _, X, by rw [one_mul, e]⟩
    · obtain ⟨k, hk, e'⟩ := exists_back_mem hS hY hiso
      exact ⟨k, hk, _, by rw [ap_mul, e, e']⟩
  have hpq : (W.ap (k * g) vq).y * cjQ α = 1 := by
    have := W.hw_ap (k * g) vq vp
    rw [hα, hw_vp] at this
    simpa [hw, vq] using this
  have hα0 : α ≠ 0 := fun h => by simp [h] at hpq
  obtain ⟨s, hs, es⟩ := has_all hS hα0
  set g' := s⁻¹ * (k * g) with hg'
  have hp' : W.ap g' vp = vp := by rw [hg', ap_mul, hα, ← es, ap_inv_ap]
  have hy : (W.ap g' vq).y = 1 := by
    have := W.hw_ap g' vq vp
    rwa [hp', hw_vp, hw_vp] at this
  have hiso := W.iso_q g'
  obtain ⟨X, Y, Z, e⟩ : ∃ X Y Z, W.ap g' vq = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
  rw [e] at hiso hy
  obtain rfl : Y = 1 := hy
  obtain ⟨f, hf1, ef, ef'⟩ := exists_axis_mem hS one_ne_zero hiso
  have : f * g' = 1 := W.eq_of_pq (by rw [ap_mul, hp', ap_one]; exact ef' 1)
    (by rw [ap_mul, e, ef, ap_one]; rfl)
  have h1 : g' ∈ S := by rw [eq_inv_of_mul_eq_one_right this]; exact inv_mem hf1
  have h2 : g = k⁻¹ * (s * g') := by rw [hg']; group
  rw [h2]
  exact mul_mem (inv_mem hk) (mul_mem hs h1)

end

end Wf

end

end LSm
