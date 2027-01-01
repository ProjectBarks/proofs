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

public import TernaryKernel.Local.Gen

/-!
# Normal subgroups of `SU₃` at inert places

If `g` moves `p` off `p⊥`, the commutator of `g` with a transvection along `p` is a
noncentral element of the stabilizer of a conjugate of `r`. Every noncentral `g` has a
conjugate with this property.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LSm

open CoreLib (QA SUq cjQ)
open OrbitLib (cjQ_cjQ)
open PlaneLib (mul_cj nq sc_eq_one sc_one)
open V3
open scoped Matrix

noncomputable section

variable {F : Type} [Field F] [CharZero F] {δ b₁ b₂ : ℕ}

theorem up_th (v : V3 (QA F δ)) : up b₁ b₂ 0 th v = ad v (sm (th * v.y) vp) := by
  ext <;> simp [up, upF, ad, sm, vp]

theorem up_th' (v : V3 (QA F δ)) : up b₁ b₂ 0 th (ad v (sm (-th * v.y) vp)) = v := by
  ext <;> simp [up, upF, ad, sm, vp]

theorem ad_sm_zero (v w : V3 (QA F δ)) : ad v (sm 0 w) = v := by
  ext <;> simp [ad, sm]

theorem hw_ad_left (u v w : V3 (QA F δ)) :
    hw b₁ b₂ (ad u v) w = hw b₁ b₂ u w + hw b₁ b₂ v w := by
  simp only [hw, ad]; ring

theorem iso_of_adm {s l : QA F δ} (h : Adm b₁ b₂ s l) :
    hw b₁ b₂ (⟨l, 1, s⟩ : V3 (QA F δ)) ⟨l, 1, s⟩ = 0 := by
  simp only [hw, map_one]; linear_combination h

namespace Wf

variable (W : Wf F δ b₁ b₂)

/-- The core step. -/
theorem exists_fix_of_y {N : Subgroup (SUq F δ b₁ b₂)} [hN : N.Normal] {g : SUq F δ b₁ b₂}
    (hg : g ∈ N) (hy : (W.ap g vp).y ≠ 0) :
    ∃ k ∈ N, W.ap k vr = vr ∧ k * k ≠ 1 := by
  obtain ⟨τ, hτ⟩ := W.exists_up (adm_th (b₁ := b₁) (b₂ := b₂))
  have hτ1 : ∀ v, W.ap τ v = ad v (sm (th * hw b₁ b₂ v vp) vp) := fun v => by
    rw [hτ, hw_vp]; exact up_th v
  have hτ2 : ∀ v, W.ap τ⁻¹ v = ad v (sm (-th * hw b₁ b₂ v vp) vp) := fun v =>
    W.ap_inv_eq (by rw [hτ, hw_vp]; exact up_th' v)
  -- the conjugate transvection
  have hc : ∀ v, W.ap (g * τ * g⁻¹) v = ad v (sm (th * hw b₁ b₂ v (W.ap g vp)) (W.ap g vp)) :=
    fun v => by
      rw [ap_mul, ap_mul, hτ1, ap_ad, ap_sm, ap_ap_inv, ← W.hw_ap g, ap_ap_inv]
  set c := g * τ * g⁻¹ * τ⁻¹ with hcdef
  have hcN : c ∈ N := by
    have : c = g * (τ * g⁻¹ * τ⁻¹) := by rw [hcdef]; group
    rw [this]; exact mul_mem hg (hN.conj_mem _ (inv_mem hg) τ)
  have hiso := W.iso_p g
  obtain ⟨X, Y, Z, e⟩ : ∃ X Y Z, W.ap g vp = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
  rw [e] at hiso hy hc
  obtain ⟨f, hf1, hf2⟩ := W.exists_from hy hiso
  have happ : ∀ v, W.ap c v = W.ap (g * τ * g⁻¹) (W.ap τ⁻¹ v) := fun v => by rw [hcdef, ap_mul]
  refine ⟨f⁻¹ * c * f, ?_, ?_, fun h2 => ?_⟩
  · simpa using hN.conj_mem _ hcN f⁻¹
  · have h1 : hw b₁ b₂ (W.ap f vr) vp = 0 := by rw [hw_vp, hf2]; rfl
    have h3 : hw b₁ b₂ (W.ap f vr) ⟨X, Y, Z⟩ = 0 := by rw [← hf1, hw_ap]; simp [hw, vr]
    have h4 : W.ap c (W.ap f vr) = W.ap f vr := by
      rw [happ, hτ2, h1, mul_zero, ad_sm_zero, hc, h3, mul_zero, ad_sm_zero]
    rw [ap_mul, ap_mul, h4, ap_inv_ap]
  · have hcc : c * c = 1 := by
      have : c * c = f * (f⁻¹ * c * f * (f⁻¹ * c * f)) * f⁻¹ := by group
      rw [this, h2]; group
    replace hy : Y ≠ 0 := hy
    set v : V3 (QA F δ) := ⟨X, Y, Z⟩ with hv'
    have hvv : hw b₁ b₂ v v = 0 := hiso
    have hvp : hw b₁ b₂ v vp = Y := hw_vp v
    have hpv : hw b₁ b₂ vp v = cjQ Y := by rw [hw_swap, hvp]
    have hpp : hw b₁ b₂ (vp : V3 (QA F δ)) vp = 0 := hw_vp vp
    have hform : ∀ w, hw b₁ b₂ (W.ap c w) v = hw b₁ b₂ w v - th * hw b₁ b₂ w vp * cjQ Y :=
      fun w => by
        rw [happ, hc, hw_ad_left, hw_sm_left, hvv, hτ2, hw_ad_left, hw_sm_left, hpv]; ring
    have h1 : hw b₁ b₂ (W.ap c vp) vp = th * cjQ Y * Y := by
      rw [happ, hτ2, hpp, mul_zero, ad_sm_zero, hc, hw_ad_left, hw_sm_left, hpp, hpv, hvp]; ring
    have h3 := hform (W.ap c vp)
    rw [← ap_mul, hcc, ap_one, h1, hform, hpp, hpv] at h3
    have h4 : th * th * (Y * cjQ Y) * cjQ Y = 0 := by linear_combination h3
    have hY' : cjQ Y ≠ 0 := fun h => hy (by rw [← cjQ_cjQ Y, h, map_zero])
    rcases W.eq_zero_of_mul h4 with h4 | h4
    · rcases W.eq_zero_of_mul h4 with h4 | h4
      · exact th_ne ((W.eq_zero_of_mul h4).elim id id)
      · exact (W.eq_zero_of_mul h4).elim hy hY'
    · exact hY' h4

/-- If `g` moves some isotropic line off its orthogonal, conclude. -/
theorem exists_fix_of_to {N : Subgroup (SUq F δ b₁ b₂)} [hN : N.Normal] {g : SUq F δ b₁ b₂}
    (hg : g ∈ N) {X Y Z : QA F δ} (hY : Y ≠ 0)
    (hiso : hw b₁ b₂ (⟨X, Y, Z⟩ : V3 (QA F δ)) ⟨X, Y, Z⟩ = 0)
    (hne : hw b₁ b₂ (W.ap g ⟨X, Y, Z⟩) ⟨X, Y, Z⟩ ≠ 0) :
    ∃ k ∈ N, W.ap k vr = vr ∧ k * k ≠ 1 := by
  obtain ⟨x, t, ht, hx⟩ := W.exists_to hY hiso
  refine W.exists_fix_of_y (g := x⁻¹ * g * x) (by simpa using hN.conj_mem _ hg x⁻¹) fun h0 => ?_
  rw [← hw_vp (b₁ := b₁) (b₂ := b₂), ← W.hw_ap x, ap_mul, ap_mul, ap_ap_inv, hx, ap_sm,
    hw_sm_left, hw_sm_right] at h0
  exact hne ((W.eq_zero_of_mul ((W.eq_zero_of_mul h0).resolve_left ht)).resolve_left
    fun h => ht (by rw [← cjQ_cjQ t, h, map_zero]))

theorem mem_center_of_scalar {g : SUq F δ b₁ b₂} {α : QA F δ} (hp : W.ap g vp = sm α vp)
    (hq : W.ap g vq = sm α vq) (hr : W.ap g vr = sm α vr) :
    g ∈ Subgroup.center (SUq F δ b₁ b₂) := by
  have key : ∀ v, W.ap g v = sm α v := fun v => by
    rw [ap_decomp]
    change ad (ad (sm v.x (W.ap g vp)) (sm v.y (W.ap g vq))) (sm v.z (W.ap g vr)) = _
    rw [hp, hq, hr]
    ext <;> simp [ad, sm, vp, vq, vr] <;> ring
  refine Subgroup.mem_center_iff.2 fun k => W.ext_ap fun v => ?_
  rw [ap_mul, ap_mul, key, key, ap_sm]

theorem exists_fix {N : Subgroup (SUq F δ b₁ b₂)} [N.Normal] {g : SUq F δ b₁ b₂}
    (hg : g ∈ N) (hnc : g ∉ Subgroup.center (SUq F δ b₁ b₂)) :
    ∃ k ∈ N, W.ap k vr = vr ∧ k * k ≠ 1 := by
  by_cases hy : (W.ap g vp).y = 0
  swap
  · exact W.exists_fix_of_y hg hy
  have hiso := W.iso_p g
  obtain ⟨α, Y, Z, hp⟩ : ∃ X Y Z, W.ap g vp = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
  rw [hp] at hiso hy
  obtain rfl : Y = 0 := hy
  obtain rfl := W.z_eq_zero hiso (Or.inr rfl)
  by_cases hx : (W.ap g vq).x = 0
  swap
  · exact W.exists_fix_of_to hg (X := 0) (Y := 1) (Z := 0) one_ne_zero (by simp [hw])
      (by rwa [show (⟨0, 1, 0⟩ : V3 (QA F δ)) = vq from rfl, hw_vq])
  have hiso' := W.iso_q g
  obtain ⟨X, β, Z, hq⟩ : ∃ X Y Z, W.ap g vq = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
  rw [hq] at hiso' hx
  obtain rfl : X = 0 := hx
  obtain rfl := W.z_eq_zero hiso' (Or.inl rfl)
  have hαβ : cjQ α * β = 1 := by
    have := W.hw_ap g vq vp
    rw [hp, hq, hw_vp] at this
    simpa [hw, vq, mul_comm] using this
  have hαβ' : α * cjQ β = 1 := by simpa using cj_inv hαβ
  obtain ⟨X, Y, γ, hr⟩ : ∃ X Y Z, W.ap g vr = ⟨X, Y, Z⟩ := ⟨_, _, _, rfl⟩
  have hY : Y = 0 := by
    have := W.hw_ap g vr vp
    rw [hp, hr, hw_vp] at this
    simp only [hw, vr, map_zero] at this
    linear_combination β * this - Y * hαβ
  have hX : X = 0 := by
    have := W.hw_ap g vr vq
    rw [hq, hr, hw_vq] at this
    simp only [hw, vr, map_zero] at this
    linear_combination α * this - X * hαβ'
  subst hX hY
  have happ : ∀ l s, hw b₁ b₂ (W.ap g ⟨l, 1, s⟩) ⟨l, 1, s⟩ =
      α * l + β * cjQ l + cc F δ b₁ b₂ * (γ * (s * cjQ s)) := fun l s => by
    rw [ap_decomp]
    change hw b₁ b₂ (ad (ad (sm l (W.ap g vp)) (sm 1 (W.ap g vq))) (sm s (W.ap g vr))) _ = _
    rw [hp, hq, hr]
    simp only [hw, ad, sm, map_one]; ring
  by_cases hn : nq α = 1
  · have hβ : β = α := by
      have := mul_cj α
      rw [hn, sc_one] at this
      linear_combination α * hαβ - β * this
    subst hβ
    by_cases hγ : γ = β
    · subst hγ
      exact absurd (W.mem_center_of_scalar (by rw [hp, sm_vp]) (by rw [hq, sm_vq])
        (by rw [hr, sm_vr])) hnc
    · have ha := adm_half (F := F) (δ := δ) (b₁ := b₁) (b₂ := b₂) 0
      refine W.exists_fix_of_to hg one_ne_zero (iso_of_adm ha) ?_
      rw [happ]
      intro h0
      apply hγ
      have : cc F δ b₁ b₂ * (γ - β) = 0 := by
        simp only [Adm, map_one] at h0 ha
        linear_combination h0 - β * ha
      exact sub_eq_zero.1 (W.cc_eq_zero this)
  · refine W.exists_fix_of_to hg one_ne_zero (iso_of_adm adm_th) ?_
    rw [happ]
    intro h0
    apply hn
    have : th * (α * cjQ α - 1) = 0 := by
      rw [cj_th] at h0
      linear_combination cjQ α * h0 + th * hαβ
    rw [mul_cj] at this
    have := (W.eq_zero_of_mul this).resolve_left th_ne
    exact sc_eq_one.1 (sub_eq_zero.1 this)

include W in
/-- **Normal subgroups.** -/
theorem eq_top_of_normal [Full.Local.LField F] {N : Subgroup (SUq F δ b₁ b₂)} [N.Normal]
    {g : SUq F δ b₁ b₂} (hg : g ∈ N) (hnc : g ∉ Subgroup.center (SUq F δ b₁ b₂)) : N = ⊤ := by
  obtain ⟨k, hk, hr, h2⟩ := W.exists_fix hg hnc
  obtain ⟨m, rfl⟩ := W.mem_range_hom hr
  have : (N.comap W.hom).Normal := Subgroup.normal_comap _
  rcases Full.Local.normal_eq_top_or (N.comap W.hom) with h | h
  · refine eq_top (W := W) fun x hx => ?_
    obtain ⟨m', rfl⟩ := W.mem_range_hom hx
    exact (h ▸ Subgroup.mem_top m' : m' ∈ N.comap W.hom)
  · exfalso
    apply h2
    rw [← map_mul, ← map_one W.hom]
    rcases h m hk with rfl | rfl <;> simp

include W in
/-- **Finite index subgroups.** -/
theorem eq_top_of_fi [Full.Local.LField F] (H : Subgroup (SUq F δ b₁ b₂)) [H.FiniteIndex] :
    H = ⊤ := by
  have h := Full.Local.eq_top_of_finiteIndex (H.normalCore.comap W.hom)
  have : H.normalCore = ⊤ := by
    refine eq_top (W := W) fun x hx => ?_
    obtain ⟨m', rfl⟩ := W.mem_range_hom hx
    exact (h ▸ Subgroup.mem_top m' : m' ∈ H.normalCore.comap W.hom)
  exact top_unique (this ▸ H.normalCore_le)

end Wf

end

end LSm
