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

public import Fried.NormalForm.Band

/-! The displacement of a lift of a twist concentrated in the middle band of an annulus. Off the
open bands the lift acts by a deck transformation, which jumps by a power of the generator of a
lifted strip when crossing the middle of that strip. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth (cl cl_mem cl_eq continuous_cl coe_int)
open Fried.Invariance (Cov Deck pr isCov continuous_pr pr_smul exists_smul smul_inj above
  lift_unique exists_lift Lifts push push_spec push_eq LoopLift)

noncomputable section

variable {S : Surface}

/-- The total turn of a twist of the given sign, as an integer. -/
def sg (pos : Bool) : ℤ := if pos then 1 else -1

lemma coe_sg (pos : Bool) : ((sg pos : ℤ) : ℝ) = sgn pos := by cases pos <;> simp [sg, sgn]

/-- The profile concentrated in the middle band. -/
def rprof (k : ℤ) (t : ℝ) : ℝ := k * ramp t

lemma profile_rprof (k : ℤ) : Profile k (rprof k) :=
  ⟨by unfold rprof; fun_prop, by simp [rprof, ramp_lo (show (0 : ℝ) ≤ 1 / 4 by norm_num)],
    by simp [rprof, ramp_hi (show (3 / 4 : ℝ) ≤ 1 by norm_num)]⟩

/-- The twist concentrated in the middle band. -/
def rtwist (N : Annulus S) (k : ℤ) : C(S, S) := Ann.shiftC N (coe_int k) (profile_rprof k)

lemma rtwist_P (N : Annulus S) (k : ℤ) (θ t : ℝ) :
    rtwist N k (Ann.P N θ t) = Ann.P N (θ + k * ramp t) t := by
  have := Ann.shift_P N (profile_rprof k) (coe_int k) θ (cl_mem t)
  have e : ∀ a, Ann.P N a (cl t) = Ann.P N a t := fun a => by rw [Ann.P, cl_eq (cl_mem t)]; rfl
  have r : rprof k (cl t) = k * ramp t := by
    simp only [rprof, ramp, cl, max_def, min_def]; congr 1; split_ifs <;> linarith
  rw [e, e, r] at this; exact this

variable (N : Annulus S) in
/-- The open middle bands of all lifts. -/
def Mid : Set (Cov S) := {u | ∃ (L : LStrip N) (θ : ℝ), ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), L.f θ t = u}

lemma rtwist_out {N : Annulus S} (k : ℤ) {u : Cov S} (hu : u ∉ Mid N) : rtwist N k (pr u) = pr u := by
  by_cases h : pr u ∈ Ann.inner N
  · obtain ⟨θ, t, -, e⟩ := (Ann.mem_inner N).1 h
    obtain ⟨L, rfl⟩ := LStrip.exists_of N θ t u e.symm
    have ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun ht => hu ⟨L, θ, t, ht, rfl⟩
    rw [L.proj, rtwist_P]
    rcases not_and_or.1 ht with ht | ht
    · rw [ramp_lo (not_lt.1 ht)]; simp
    · rw [ramp_hi (not_lt.1 ht), mul_one, Ann.P_add_int]
  · exact Ann.shift_out N _ h

/-- The deck transformation moving `u` to `v`, if there is one. -/
def mv (u v : Cov S) : Deck S := open Classical in if h : pr u = pr v then (exists_smul h).choose else 1

lemma mv_smul {u v : Cov S} (h : pr u = pr v) : mv u v • u = v := by
  rw [mv, dite_eq_left h]; exact (exists_smul h).choose_spec

lemma mv_eq (δ : Deck S) (u : Cov S) : mv u (δ • u) = δ := smul_inj (mv_smul rfl)

lemma ramp_gt {t : ℝ} : 1 / 2 < ramp t ↔ 1 / 2 < t := by
  constructor
  · intro h; by_contra hc; push Not at hc
    have : ramp t ≤ 1 / 2 := by
      simp only [ramp, cl, max_def, min_def]; split_ifs <;> linarith
    linarith
  · intro h; simp only [ramp, cl, max_def, min_def]; split_ifs <;> linarith

/-- The indicator of the upper side. -/
def up1 (r : ℝ) : ℤ := if 1 / 2 < r then 1 else 0

lemma half_Ioo : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

namespace LStrip
variable {N : Annulus S} (L : LStrip N)

lemma mem_mid {θ t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) : L.f θ t ∈ Mid N := ⟨L, θ, t, ht, rfl⟩

lemma not_mid {θ t : ℝ} (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : L.f θ t ∉ Mid N := by
  rintro ⟨L', θ', t', ht', e⟩
  have hin : pr (L.f θ t) ∈ Ann.inner N := by
    rw [← e, L'.proj]; exact Ann.P_mem_inner N _ (band_sub (Ioo_subset_Icc_self ht'))
  have hc : Ann.P N θ (cl t) = Ann.P N θ t := by rw [Ann.P, cl_eq (cl_mem t)]; rfl
  rw [L.proj, ← hc] at hin
  have ht0 := Ann.mem_Ioo_of_inner N (cl_mem t) hin
  have : cl t = t := by
    rcases le_or_gt t 0 with h | h
    · rw [Growth.cl_of_nonpos h] at ht0; exact absurd ht0.1 (lt_irrefl _)
    rcases le_or_gt 1 t with h' | h'
    · rw [Growth.cl_of_one_le h'] at ht0; exact absurd ht0.2 (lt_irrefl _)
    exact cl_eq ⟨h.le, h'.le⟩
  rw [this] at ht0
  exact ht ((L.eq_shift ht0 (band_sub (Ioo_subset_Icc_self ht')) e.symm).1 ▸ ht')

/-- The image of an open set of parameters in the open strip is open. -/
lemma isOpen_image {U : Set Plane} (hU : IsOpen U)
    (hs : ∀ z ∈ U, z.2 ∈ Ioo (0 : ℝ) 1) : IsOpen ((fun z : Plane => L.f z.1 z.2) '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e, he, hpe⟩ := Invariance.exists_sheet (L.f z.1 z.2)
  let W : Set Plane := {w | w ∈ U ∧ L.f w.1 w.2 ∈ e.source}
  have hW : IsOpen W := hU.inter (e.open_source.preimage L.cont)
  have h1 : IsOpen (N.param '' W) := N.isOpen_image W (fun w hw => hs w hw.1) hW
  have h2 : IsOpen (e.source ∩ pr ⁻¹' (N.param '' W)) :=
    e.open_source.inter (h1.preimage continuous_pr)
  have hP : ∀ w ∈ U, pr (L.f w.1 w.2) = N.param w := fun w hw => by
    rw [L.proj, Ann.P_eq N _ (Ioo_subset_Icc_self (hs w hw))]
  refine mem_of_superset (h2.mem_nhds ⟨he, z, ⟨hz, he⟩, (hP z hz).symm⟩) ?_
  rintro v ⟨hv, w, hw, ew⟩
  refine ⟨w, hw.1, e.injOn hw.2 hv ?_⟩
  rw [← hpe, hP w hw.1, ew]


/-- The deck transformation by which `F` moves the lower side of the strip `L`. -/
def base' (F : C(Cov S, Cov S)) : Deck S := mv (L.f 0 0) (F (L.f 0 0))

lemma lift_f {F : C(Cov S, Cov S)} {k : ℤ} (hF : Lifts F (rtwist N k)) (θ t : ℝ) :
    F (L.f θ t) = L.base' F • L.f (θ + k * ramp t) t := by
  have h0 : pr (L.f 0 0) = pr (F (L.f 0 0)) := by
    rw [hF, L.proj, rtwist_P, ramp_lo (by norm_num)]; simp
  exact congrFun (lift_unique (g₁ := fun z : Plane => F (L.f z.1 z.2))
    (g₂ := fun z => L.base' F • L.f (z.1 + k * ramp z.2) z.2) (by fun_prop) (by fun_prop)
    (fun z => by rw [pr_smul, hF, L.proj, L.proj, rtwist_P]) (0, 0)
    (by simp only [ramp_lo (show (0 : ℝ) ≤ 1 / 4 by norm_num), mul_zero, add_zero]
        exact (mv_smul h0).symm)) (θ, t)

lemma mv_f {F : C(Cov S, Cov S)} {k : ℤ} (hF : Lifts F (rtwist N k)) (θ : ℝ) {t : ℝ}
    (ht : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    mv (L.f θ t) (F (L.f θ t)) = L.base' F * L.γ ^ (k * up1 (ramp t)) := by
  rw [L.lift_f hF]
  rcases not_and_or.1 ht with ht | ht
  · rw [ramp_lo (not_lt.1 ht)]; simp [up1, mv_eq]
  · rw [ramp_hi (not_lt.1 ht), mul_one, L.add_int, ← mul_smul, mv_eq]; norm_num [up1]

end LStrip

/-- The displacement of a lift `F` of `rtwist N k`. -/
def disp (N : Annulus S) (k : ℤ) (F : C(Cov S, Cov S)) (u : Cov S) : Deck S :=
  open Classical in
  if h : ∃ w : LStrip N × Plane, w.2.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ w.1.f w.2.1 w.2.2 = u then
    h.choose.1.base' F * h.choose.1.γ ^ (k * up1 (ramp h.choose.2.2))
  else mv u (F u)

section
variable {N : Annulus S} {k : ℤ} {F : C(Cov S, Cov S)}

lemma disp_out (hF : Lifts F (rtwist N k)) {u : Cov S} (hu : u ∉ Mid N) : F u = disp N k F u • u := by
  rw [disp, dite_eq_right (fun ⟨w, hw, e⟩ => hu ⟨w.1, w.2.1, w.2.2, hw, e⟩), mv_smul (by rw [hF, rtwist_out k hu])]

lemma disp_f (hF : Lifts F (rtwist N k)) (L : LStrip N) (θ t : ℝ) :
    disp N k F (L.f θ t) = L.base' F * L.γ ^ (k * up1 (ramp t)) := by
  by_cases ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  · have h : ∃ w : LStrip N × Plane, w.2.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ w.1.f w.2.1 w.2.2 = L.f θ t :=
      ⟨(L, θ, t), ht, rfl⟩
    rw [disp, dite_eq_left h]
    obtain ⟨ht', e⟩ := h.choose_spec
    generalize h.choose = w at ht' e ⊢
    obtain ⟨L', θ', t'⟩ := w
    dsimp only at ht' e ⊢
    obtain ⟨rfl, hγ, n, hn⟩ := L.eq_shift (band_sub (Ioo_subset_Icc_self ht))
      (band_sub (Ioo_subset_Icc_self ht')) e.symm
    have hb : L'.base' F = L.base' F := by
      apply smul_inj (u := L.f 0 0)
      have := L'.lift_f hF (0 + n) 0
      rw [hn, L.lift_f hF, ramp_lo (show (0 : ℝ) ≤ 1 / 4 by norm_num)] at this
      simp only [mul_zero, add_zero, hn] at this
      exact this.symm
    rw [hb, hγ]
  · rw [disp, dite_eq_right (fun ⟨w, hw, e⟩ => L.not_mid ht ⟨w.1, w.2.1, w.2.2, hw, e⟩), L.mv_f hF θ ht]

lemma push_disp (hF : Lifts F (rtwist N k)) {u : Cov S} (hu : u ∉ Mid N) (δ : Deck S) :
    push F δ = disp N k F (δ • u) * δ * (disp N k F u)⁻¹ := by
  have hu' : δ • u ∉ Mid N := by
    rintro ⟨L, θ, t, ht, e⟩
    exact hu ⟨L.smul δ⁻¹, θ, t, ht, by rw [LStrip.smul_f, e, inv_smul_smul]⟩
  apply push_eq hF (u := u)
  rw [disp_out hF hu', disp_out hF hu, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- Off the middle lines the displacement is locally constant. -/
lemma disp_near (hF : Lifts F (rtwist N k)) {u : Cov S}
    (hu : ∀ (L : LStrip N) θ, L.f θ (1 / 2) ≠ u) : ∀ᶠ v in 𝓝 u, disp N k F v = disp N k F u := by
  by_cases hb : ∃ L : LStrip N, u ∈ L.band
  · obtain ⟨L, θ, t, ht, rfl⟩ := hb
    have ht' : t ≠ 1 / 2 := fun e => hu L θ (by rw [e])
    let I : Set ℝ := if t < 1 / 2 then Ioo 0 (1 / 2) else Ioo (1 / 2) 1
    have hI : IsOpen I := by simp only [I]; split_ifs <;> exact isOpen_Ioo
    have hsub : ∀ s ∈ I, s ∈ Ioo (0 : ℝ) 1 ∧ up1 (ramp s) = up1 (ramp t) := by
      intro s hs
      simp only [I] at hs
      split_ifs at hs with h
      · refine ⟨⟨hs.1, by linarith [hs.2]⟩, ?_⟩
        simp only [up1, ramp_gt, ite_eq_right (not_lt.2 hs.2.le), ite_eq_right (not_lt.2 h.le)]
      · have : 1 / 2 < t := (not_lt.1 h).lt_of_ne ht'.symm
        refine ⟨⟨by linarith [hs.1], hs.2⟩, ?_⟩
        simp only [up1, ramp_gt, ite_eq_left hs.1, ite_eq_left this]
    have htI : t ∈ I := by
      have := band_sub ht
      simp only [I]; split_ifs with h
      · exact ⟨this.1, h⟩
      · exact ⟨(not_lt.1 h).lt_of_ne ht'.symm, this.2⟩
    have ho := L.isOpen_image (U := {z | z.2 ∈ I}) (hI.preimage continuous_snd) fun z hz => (hsub _ hz).1
    filter_upwards [ho.mem_nhds ⟨(θ, t), htI, rfl⟩] with v hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [disp_f hF, disp_f hF, (hsub _ hz).2]
  · have hm : u ∉ Mid N := fun ⟨L, θ, t, ht, e⟩ => hb ⟨L, θ, t, Ioo_subset_Icc_self ht, e⟩
    obtain ⟨L0, -⟩ := LStrip.exists_of N 0 0 _ (Invariance.pr_above _)
    have hcl := isClosed_translates L0.isCompact_cell univ
    have hn : u ∉ ⋃ δ ∈ (univ : Set (Deck S)), (δ • ·) '' L0.cell := by
      intro h
      obtain ⟨δ, -, w, ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩ := mem_iUnion₂.1 h
      exact hb ⟨L0.smul δ, (L0.smul δ).mem_band ht⟩
    obtain ⟨M, hM, hdisj⟩ := TauCeti.UniversalCover.exists_nhds_smul_disjoint (x₀ := Invariance.base S) u
    have hc : Continuous fun v => (disp N k F u)⁻¹ • F v := by fun_prop
    have h1 : (disp N k F u)⁻¹ • F u = u := by rw [disp_out hF hm, inv_smul_smul]
    have h2 : ∀ᶠ v in 𝓝 u, (disp N k F u)⁻¹ • F v ∈ M :=
      hc.continuousAt.preimage_mem_nhds (by rw [h1]; exact hM)
    filter_upwards [hcl.isOpen_compl.mem_nhds hn, hM, h2] with v hv hv1 hv2
    have hvm : v ∉ Mid N := by
      rintro ⟨L, θ, t, ht, rfl⟩
      have := L.mem_band (θ := θ) (Ioo_subset_Icc_self ht)
      rw [L.band_eq] at this
      obtain ⟨_, ⟨n, rfl⟩, _, ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩, e⟩ := mem_iUnion₂.1 this
      obtain ⟨δ, rfl⟩ := L0.exists_smul_eq L
      refine hv (mem_iUnion₂.2 ⟨δ * L0.γ ^ n, mem_univ _, _, ⟨(a, s), ⟨ha, hs⟩, rfl⟩, ?_⟩)
      rw [← e]; simp only [LStrip.smul_f, LStrip.smul_γ, conj_zpow, ← mul_smul]
      congr 1; group
    refine (inv_mul_eq_one.1 (hdisj _ ⟨_, ⟨v, hv1, rfl⟩, ?_⟩)).symm
    rwa [disp_out hF hvm, ← mul_smul] at hv2

end
end
end Fried.NormalForm
