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

public import Fried.NormalForm.Field

/-! Proof of SidesAgree: the cut of every lifted strip rises from right to left along the transverse line of its axis. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique
  finite_smul_inter)

noncomputable section
open Classical

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

open Fried.Thurston (Wind cplx)

/-- The coordinate along the annulus, reversed when `r`. -/
def oth (r : Bool) (θ : ℝ) : ℝ := if r then -θ else θ

@[fun_prop] lemma continuous_oth (r : Bool) : Continuous (oth r) := by
  unfold oth; cases r <;> simp <;> fun_prop

lemma oth_oth (r : Bool) (θ : ℝ) : oth r (oth r θ) = θ := by cases r <;> simp [oth]
lemma nrm_nrm (r : Bool) (x : ℝ) : nrm r (nrm r x) = x := by cases r <;> simp [nrm]
lemma oth_sub (r : Bool) (a b : ℝ) : oth r a - oth r b = oth r (a - b) := by
  cases r <;> simp [oth] <;> ring
lemma abs_oth (r : Bool) (a : ℝ) : |oth r a| = |a| := by cases r <;> simp [oth]
lemma nrm_Ioo (r : Bool) {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : nrm r x ∈ Ioo (0 : ℝ) 1 := by
  cases r; exacts [h, one_sub_mem' h]
lemma nrm_mid (r : Bool) {x : ℝ} (h : x ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    nrm r x ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  cases r
  · exact h
  · exact ⟨by change _ < 1 - x; linarith [h.2], by change 1 - x < _; linarith [h.1]⟩

lemma nrm_ramp (r : Bool) (t : ℝ) : nrm r (ramp (nrm r t)) = ramp t := by
  cases r
  · rfl
  · change 1 - cl (2 * (1 - t) - 1 / 2) = cl (2 * t - 1 / 2)
    unfold cl; simp only [max_def, min_def]; split_ifs <;> linarith

variable {N : Annulus S}

lemma LStrip.inj (L : LStrip N) (hγ : ∀ n : ℕ, 0 < n → L.γ ^ n ≠ 1) {θ t θ' t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : L.f θ t = L.f θ' t') :
    θ = θ' ∧ t = t' := by
  obtain ⟨rfl, e⟩ := Ann.P_inj N ht ht' (by rw [← L.proj, ← L.proj, h])
  obtain ⟨m, rfl⟩ := coe_eq_coe.1 e
  have := zpow_ne_one hγ (n := m) (smul_inj (u := L.f θ' t) (γ' := 1) (by rw [← L.add_int, h, one_smul]))
  exact ⟨by rw [this]; simp, rfl⟩

/-- The oriented strip of `L`. -/
def LStrip.ost (L : LStrip N) {η : Cov S → ℝ} (hη : L.IsEta η) (r : Bool)
    (hγ : ∀ n : ℕ, 0 < n → gen r L.γ ^ n ≠ 1) : OSt S where
  f θ t := L.f (oth r θ) (nrm r t)
  γ := gen r L.γ
  h u := nrm r (η u)
  cont := by have := continuous_nrm r; fun_prop
  hcont := (continuous_nrm r).comp hη.cont
  inf := hγ
  add_int n θ t := by
    cases r
    · exact L.add_int n θ t
    · change L.f (-(θ + n)) _ = L.γ⁻¹ ^ n • L.f (-θ) _
      rw [inv_zpow', ← L.add_int]; congr 1; push_cast; ring
  on θ t := by rw [hη.on, nrm_ramp]
  off u := by
    rcases hη.off u with (h | h) | ⟨θ, t, ht, rfl⟩
    · left; rw [h]; cases r <;> simp [nrm]
    · left; rw [h]; cases r <;> simp [nrm]
    · exact .inr ⟨oth r θ, nrm r t, nrm_mid r ht, by rw [oth_oth, nrm_nrm]⟩
  inj θ t θ' t' ht ht' h := by
    have hL : ∀ n : ℕ, 0 < n → L.γ ^ n ≠ 1 := fun n hn => by
      have := hγ n hn; cases r <;> simpa [gen] using this
    obtain ⟨e1, e2⟩ := L.inj hL (nrm_Ioo r ht) (nrm_Ioo r ht') h
    exact ⟨by rw [← oth_oth r θ, e1, oth_oth], by rw [← nrm_nrm r t, e2, nrm_nrm]⟩
  isOpen U hU hs := by
    let φ : Plane → Plane := fun z => (oth r z.1, nrm r z.2)
    have hφ : ∀ z, φ (φ z) = z := fun z => Prod.ext (oth_oth r _) (nrm_nrm r _)
    have hc : Continuous φ := by have := continuous_nrm r; fun_prop
    have := L.isOpen_image (hU.preimage hc) fun z hz => by
      have := nrm_Ioo r (hs _ hz); rwa [nrm_nrm] at this
    convert this using 1
    ext u; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨φ z, by rw [mem_preimage, hφ]; exact hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨φ z, hz, congrArg (fun z : Plane => L.f z.1 z.2) (hφ z)⟩

/-- Every lifted strip along an axis changes from right to left. -/
theorem chgOne : ChgOne := by
  intro a b Q G S R d T₀ N L r η hγ hη
  let O := L.ost hη r (hγ ▸ adv_inf d T₀)
  obtain ⟨θ₀, t₁, T, p, h1, hT, hp, hTp⟩ := O.exists_zero (R := R)
  refine O.chg_one hγ h1 hp hTp ?_
  have ht := mid_sub h1.mid
  let V : Set Plane := {z | |z.1 - θ₀| < 1 / 4 ∧ OSt.Ok z.2}
  have hV : IsOpen V := (isOpen_lt (f := fun z : Plane => |z.1 - θ₀|) (by fun_prop)
    continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hW := O.isOpen V hV fun z hz => mid_sub (OSt.Ok.mid hz.2)
  refine wind_index N hT hp (f := fun q => O.fld d T₀ θ₀ t₁ (T.f q))
    ((O.continuous_fld d T₀ θ₀ t₁).comp T.cont) (fun q hq hne h0 => ?_) (nrm_Ioo r ht)
    (θ := oth r θ₀) (by rw [hTp]; exact L.proj _ _) (σ := if r then -1 else 1)
    (by split_ifs <;> norm_num) (ε := 1 / 4) (by norm_num)
    (W := T.f ⁻¹' ((fun z : Plane => O.f z.1 z.2) '' V))
    (T.cont.continuousAt.preimage_mem_nhds (hW.mem_nhds ⟨(θ₀, t₁), ⟨by norm_num, h1⟩, hTp.symm⟩)) ?_
  · rcases same_of_open hp hq ((OSt.eq_of_fld h1 h0).trans hTp.symm).symm with ⟨-, e⟩ | ⟨e, -⟩
    exacts [hne e, turn_ne T e.symm]
  · rintro q - ⟨⟨θ, t⟩, ⟨hθ, hok⟩, e⟩ w hw hwr ew
    change O.f θ t = T.f q at e
    change |θ - θ₀| < 1 / 4 at hθ
    rw [← e]
    change O.fld d T₀ θ₀ t₁ (O.f θ t) = _
    rw [OSt.fld_f h1 θ hok]
    rw [← e] at ew
    obtain ⟨e1, e2⟩ := Ann.P_inj N (nrm_Ioo r (mid_sub (OSt.Ok.mid hok))) hw ((L.proj _ _).symm.trans ew)
    obtain ⟨n, hn⟩ := coe_eq_coe.1 e2
    have hdiff : |oth r θ - w.re| < 1 := by
      have : |oth r θ - oth r θ₀| < 1 / 4 := by rwa [oth_sub, abs_oth]
      obtain ⟨a1, a2⟩ := abs_lt.1 this; obtain ⟨b1, b2⟩ := abs_lt.1 hwr
      rw [abs_lt]; constructor <;> linarith
    rw [hn, add_sub_cancel_left, abs_lt] at hdiff
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast hdiff.2
      have : -1 < n := by exact_mod_cast hdiff.1
      omega
    rw [hn0] at hn
    simp only [Int.cast_zero, add_zero] at hn
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, ← hn, ← e1] <;> cases r <;> simp [cplx, oth, nrm] <;> ring

/-- **The sides of two lifted strips of the same class agree far out.** -/
theorem sidesAgree : SidesAgree := sidesAgree_of chgOne

end
end Fried.NormalForm
