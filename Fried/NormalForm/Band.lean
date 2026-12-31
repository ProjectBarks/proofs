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

public import Fried.NormalForm.Twist
public import Fried.Invariance.Flat

/-! Lifts of an annulus to the universal cover. Each lifted strip separates the cover: there is
a continuous function rising from `0` to `1` across its middle band and constant off it. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth (cl cl_mem cl_eq continuous_cl cl_of_nonpos cl_of_one_le coe_eq_coe int_const
  exists_lift_of exists_int_add)
open Fried.Invariance (Cov Deck pr isCov continuous_pr pr_smul exists_smul smul_inj above
  pr_above lift_unique exists_lift finite_smul_inter LoopLift)

noncomputable section

variable {S : Surface}

/-- The ramp across the middle band `[1/4, 3/4]`. -/
def ramp (t : ℝ) : ℝ := cl (2 * t - 1 / 2)

@[fun_prop] lemma continuous_ramp : Continuous ramp := by unfold ramp; fun_prop
lemma ramp_lo {t : ℝ} (h : t ≤ 1 / 4) : ramp t = 0 := cl_of_nonpos (by linarith)
lemma ramp_hi {t : ℝ} (h : 3 / 4 ≤ t) : ramp t = 1 := cl_of_one_le (by linarith)
lemma ramp_mem (t : ℝ) : ramp t ∈ Icc (0 : ℝ) 1 := cl_mem _
lemma ramp_mid {t : ℝ} (h : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : ramp t = 2 * t - 1 / 2 :=
  cl_eq ⟨by linarith [h.1], by linarith [h.2]⟩
lemma mem_of_ramp {t : ℝ} (h : ramp t ∈ Ioo (0 : ℝ) 1) : t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  constructor
  · by_contra hc; rw [ramp_lo (not_lt.1 hc)] at h; exact lt_irrefl _ h.1
  · by_contra hc; rw [ramp_hi (not_lt.1 hc)] at h; exact lt_irrefl _ h.2
lemma band_sub {t : ℝ} (h : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : t ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A lift of the annulus `N` to the universal cover, advancing by `γ` per turn. -/
structure LStrip (N : Annulus S) where
  f : ℝ → ℝ → Cov S
  γ : Deck S
  cont : Continuous fun z : Plane => f z.1 z.2
  proj : ∀ θ t, pr (f θ t) = Ann.P N θ t
  per : ∀ θ t, f (θ + 1) t = γ • f θ t

namespace LStrip
variable {N : Annulus S} (L : LStrip N)

@[fun_prop] lemma continuous {X : Type} [TopologicalSpace X] {θ t : X → ℝ}
    (h1 : Continuous θ) (h2 : Continuous t) : Continuous fun x => L.f (θ x) (t x) :=
  L.cont.comp (h1.prodMk h2)

lemma exists_of (N : Annulus S) (θ t : ℝ) (u : Cov S) (h : pr u = Ann.P N θ t) :
    ∃ L : LStrip N, L.f θ t = u := by
  obtain ⟨F, h0, hF⟩ := exists_lift (A := Plane) ⟨fun z => Ann.P N z.1 z.2, by fun_prop⟩ (θ, t) u h
  have hF' : ∀ a b, pr (F (a, b)) = Ann.P N a b := fun a b => hF (a, b)
  obtain ⟨γ, hγ⟩ := exists_smul (u := F (0, 0)) (v := F (0 + 1, 0))
    (by rw [hF', hF', Ann.P_add_one])
  have := lift_unique (g₁ := fun z : Plane => F (z.1 + 1, z.2)) (g₂ := fun z => γ • F z)
    (by fun_prop) (by fun_prop) (fun z => by rw [pr_smul, hF, hF]; exact Ann.P_add_one N _ _)
    (0, 0) hγ.symm
  exact ⟨⟨fun a b => F (a, b), γ, F.continuous, hF', fun a b => congrFun this (a, b)⟩, h0⟩

lemma loopLift (t : ℝ) : LoopLift (Ann.circle N t) L.γ fun θ => L.f θ t :=
  ⟨by fun_prop, fun θ _ => by rw [L.proj, Ann.circle_apply], by simpa using L.per 0 t⟩

lemma loopLift_core : LoopLift N.core L.γ fun θ => L.f θ (1 / 2) := by
  rw [Ann.core_eq_circle]; exact L.loopLift _

lemma add_int (n : ℤ) (θ t : ℝ) : L.f (θ + n) t = L.γ ^ n • L.f θ t := by
  induction n using Int.induction_on generalizing θ with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, L.per, ih, ← mul_smul, ← zpow_one_add,
      add_comm]
  | pred n ih =>
    have := L.per (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ)) t
    rw [show θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, ih,
      ] at this
    apply MulAction.injective L.γ
    simp only; rw [← this, ← mul_smul, ← zpow_one_add]; congr 2; ring

/-- Translate. -/
def smul (δ : Deck S) : LStrip N where
  f θ t := δ • L.f θ t
  γ := δ * L.γ * δ⁻¹
  cont := by fun_prop
  proj θ t := L.proj θ t
  per θ t := by rw [L.per, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

@[simp] lemma smul_f (δ : Deck S) (θ t : ℝ) : (L.smul δ).f θ t = δ • L.f θ t := rfl
@[simp] lemma smul_γ (δ : Deck S) : (L.smul δ).γ = δ * L.γ * δ⁻¹ := rfl

/-- Two lifts meeting inside the annulus differ by an integer shift. -/
lemma eq_shift {L' : LStrip N} {θ t θ' t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : L.f θ t = L'.f θ' t') :
    t = t' ∧ L.γ = L'.γ ∧ ∃ n : ℤ, ∀ a b, L'.f (a + n) b = L.f a b := by
  obtain ⟨rfl, e⟩ := Ann.P_inj N ht ht' (by rw [← L.proj, ← L'.proj, h])
  obtain ⟨n, rfl⟩ := coe_eq_coe.1 e.symm
  have hs : ∀ a b, L'.f (a + n) b = L.f a b := fun a b =>
    congrFun (lift_unique (g₁ := fun z : Plane => L'.f (z.1 + n) z.2)
      (g₂ := fun z => L.f z.1 z.2) (by fun_prop) L.cont
      (fun z => by rw [L.proj, L'.proj, Ann.P_add_int]) (θ, t) h.symm) (a, b)
  refine ⟨rfl, smul_inj (u := L.f 0 0) ?_, n, hs⟩
  have := L.per 0 0
  rw [← this, ← hs, ← hs, add_right_comm, L'.per]

lemma ext_of_eq {L' : LStrip N} (h : L.f = L'.f) : L = L' := by
  have : L.γ = L'.γ := smul_inj (u := L.f 0 0) (by rw [← L.per, h, L'.per])
  obtain ⟨f, γ, _, _, _⟩ := L
  obtain ⟨f', γ', _, _, _⟩ := L'
  simp only at h this; subst h this; rfl

/-- A deck transformation preserving the strip is a power of `γ`. -/
lemma mem_zpowers {δ : Deck S} {θ t θ' t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : δ • L.f θ t = L.f θ' t') : ∃ n : ℤ, δ = L.γ ^ n := by
  obtain ⟨-, -, n, hn⟩ := (L.smul δ).eq_shift ht ht' h
  exact ⟨n, smul_inj (u := L.f 0 0) (by rw [← L.add_int, hn]; rfl)⟩

/-- Every lift is a translate of a given one. -/
lemma exists_smul_eq (L' : LStrip N) : ∃ δ : Deck S, L.smul δ = L' := by
  have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨δ, hδ⟩ := exists_smul (u := L.f 0 (1 / 2)) (v := L'.f 0 (1 / 2)) (by rw [L.proj, L'.proj])
  obtain ⟨-, -, n, hn⟩ := (L.smul δ).eq_shift hh hh hδ
  refine ⟨L'.γ ^ (-n) * δ, ext_of_eq _ (funext fun a => funext fun b => ?_)⟩
  rw [smul_f, mul_smul, ← smul_f, ← hn, add_int, ← mul_smul, ← zpow_add]; simp

/-! ### The middle band -/

/-- The closed middle band. -/
def band : Set (Cov S) := {u | ∃ θ, ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4), L.f θ t = u}

/-- One period of the closed middle band. -/
def cell : Set (Cov S) := (fun z : Plane => L.f z.1 z.2) '' (Icc 0 1 ×ˢ Icc (1 / 4) (3 / 4))

lemma isCompact_cell : IsCompact L.cell := (isCompact_Icc.prod isCompact_Icc).image L.cont

lemma mem_band {θ t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : L.f θ t ∈ L.band := ⟨θ, t, ht, rfl⟩

lemma band_eq : L.band = ⋃ δ ∈ range fun n : ℤ => L.γ ^ n, (δ • ·) '' L.cell := by
  ext u
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨θ, t, ht, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := exists_int_add θ
    exact ⟨_, ⟨n, rfl⟩, _, ⟨(a, t), ⟨ha, ht⟩, rfl⟩, by simp only; rw [← add_int, add_comm]⟩
  · rintro ⟨_, ⟨n, rfl⟩, _, ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
    exact ⟨a + n, t, ht, L.add_int n a t⟩

end LStrip

/-- A union of translates of a compact set is closed. -/
lemma isClosed_translates {C : Set (Cov S)} (hC : IsCompact C) (D : Set (Deck S)) :
    IsClosed (⋃ δ ∈ D, (δ • ·) '' C) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds u
  let F := {δ ∈ D | ∃ w ∈ C, δ • w ∈ K}
  have hF : F.Finite := (finite_smul_inter hC hK).subset fun δ h => h.2
  have hcl : IsClosed (⋃ δ ∈ F, (δ • ·) '' C) :=
    hF.isClosed_biUnion fun δ _ => (hC.image (continuous_const_smul δ)).isClosed
  have hu' : u ∉ ⋃ δ ∈ F, (δ • ·) '' C := fun h => hu (by
    obtain ⟨δ, hδ, h⟩ := mem_iUnion₂.1 h; exact mem_iUnion₂.2 ⟨δ, hδ.1, h⟩)
  filter_upwards [hKn, hcl.isOpen_compl.mem_nhds hu'] with v hv hv' h
  obtain ⟨δ, hδ, w, hw, rfl⟩ := mem_iUnion₂.1 h
  exact hv' (mem_iUnion₂.2 ⟨δ, ⟨hδ, w, hw, hv⟩, w, hw, rfl⟩)

lemma coe_ramp {t : ℝ} (h : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : (ramp t : UnitAddCircle) = 0 := by
  rcases not_and_or.1 h with h | h
  · rw [ramp_lo (not_lt.1 h)]; rfl
  · rw [ramp_hi (not_lt.1 h)]; exact Growth.coe_one'

/-- The ramp as a circle-valued function on the surface. -/
def psi (N : Annulus S) (x : S) : UnitAddCircle :=
  open Classical in if x ∈ Ann.inner N then (ramp (Ann.coord N x).2 : UnitAddCircle) else 0

lemma psi_P (N : Annulus S) (θ t : ℝ) : psi N (Ann.P N θ t) = ramp t := by
  unfold psi
  split_ifs with h
  · have hc : Ann.P N θ (cl t) = Ann.P N θ t := by rw [Ann.P, cl_eq (cl_mem t)]; rfl
    have ht := Ann.mem_Ioo_of_inner N (cl_mem t) (hc ▸ h)
    rw [(Ann.P_inj N (Ann.coord_mem N h) ht ((Ann.P_coord N h).trans hc.symm)).1]
    congr 1
    simp only [ramp, cl, max_def, min_def]; split_ifs <;> linarith
  · refine (coe_ramp fun ht => h (Ann.P_mem_inner N θ (band_sub (Ioo_subset_Icc_self ht)))).symm

lemma psi_out (N : Annulus S) {x : S} (h : x ∉ Ann.inner N) : psi N x = 0 := by
  rw [psi, ite_eq_right h]

lemma continuous_psi (N : Annulus S) : Continuous (psi N) := by
  have hA : ContinuousOn (psi N) (Ann.outer N) := by
    let Q := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
    have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let m : Q → Ann.outer N := fun z => ⟨Ann.P N z.1.1 z.1.2, Ann.P_mem_outer N _ _⟩
    have hm : IsQuotientMap m := by
      refine IsClosedMap.isQuotientMap (show Continuous m by fun_prop).isClosedMap (by fun_prop) ?_
      rintro ⟨x, hx⟩
      rw [Ann.outer_eq] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨⟨p, hp⟩, rfl⟩
    rw [continuousOn_iff_continuous_domRestrict, hm.continuous_iff]
    exact (show Continuous fun z : Q => (ramp z.1.2 : UnitAddCircle) by fun_prop).congr
      fun z => (psi_P N _ _).symm
  have hB : ContinuousOn (psi N) (Ann.inner N)ᶜ :=
    (continuousOn_const (c := (0 : UnitAddCircle))).congr fun x hx => psi_out N hx
  rw [← continuousOn_univ, show (univ : Set S) = Ann.outer N ∪ (Ann.inner N)ᶜ from
    (eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun h =>
      Ann.inner_sub N (not_not.1 h)).symm]
  exact hA.union_of_isClosed hB (Ann.isClosed_outer N) (Ann.isOpen_inner N).isClosed_compl

namespace LStrip
variable {N : Annulus S} (L : LStrip N)

lemma isClosed_band : IsClosed L.band := L.band_eq ▸ isClosed_translates L.isCompact_cell _

lemma band_smul (δ : Deck S) : (L.smul δ).band = (δ • ·) '' L.band := by
  ext u
  constructor
  · rintro ⟨θ, t, ht, rfl⟩; exact ⟨_, L.mem_band ht, rfl⟩
  · rintro ⟨_, ⟨θ, t, ht, rfl⟩, rfl⟩; exact ⟨θ, t, ht, rfl⟩

lemma band_eq_of_mem {L' : LStrip N} {u : Cov S} (h : u ∈ L.band) (h' : u ∈ L'.band) :
    L.band = L'.band ∧ L.γ = L'.γ := by
  obtain ⟨θ, t, ht, rfl⟩ := h
  obtain ⟨θ', t', ht', e⟩ := h'
  obtain ⟨-, hγ, n, hn⟩ := L.eq_shift (band_sub ht) (band_sub ht') e.symm
  refine ⟨Set.ext fun v => ⟨?_, ?_⟩, hγ⟩
  · rintro ⟨a, b, hb, rfl⟩; exact ⟨_, b, hb, hn a b⟩
  · rintro ⟨a, b, hb, rfl⟩; exact ⟨a - n, b, hb, by rw [← hn, sub_add_cancel]⟩

/-- The union of the other bands. -/
lemma isClosed_others : IsClosed {u | ∃ L' : LStrip N, u ∈ L'.band ∧ L'.band ≠ L.band} := by
  convert isClosed_translates L.isCompact_cell {δ | (L.smul δ).band ≠ L.band} using 1
  ext u
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨L', ⟨θ, t, ht, rfl⟩, hne⟩
    obtain ⟨δ, rfl⟩ := L.exists_smul_eq L'
    obtain ⟨n, a, ha, rfl⟩ := exists_int_add θ
    refine ⟨δ * L.γ ^ n, ?_, _, ⟨(a, t), ⟨ha, ht⟩, rfl⟩, ?_⟩
    · have : (L.smul (δ * L.γ ^ n)).band = (L.smul δ).band :=
        (band_eq_of_mem _ (u := (L.smul (δ * L.γ ^ n)).f 0 (1 / 2)) (mem_band _ (by norm_num))
          ⟨0 + n, 1 / 2, by norm_num, by simp only [smul_f, add_int, mul_smul]⟩).1
      change (L.smul _).band ≠ _; rwa [this]
    · simp only [smul_f, mul_smul, ← add_int, add_comm a]
  · rintro ⟨δ, hδ, _, ⟨⟨a, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
    exact ⟨L.smul δ, mem_band _ ht, hδ⟩

/-- The ramp of this strip alone. -/
def phi (u : Cov S) : UnitAddCircle := open Classical in if u ∈ L.band then psi N (pr u) else 0

lemma phi_f (θ t : ℝ) : L.phi (L.f θ t) = ramp t := by
  unfold phi
  split_ifs with h
  · rw [L.proj, psi_P]
  · exact (coe_ramp fun ht => h (L.mem_band (Ioo_subset_Icc_self ht))).symm

lemma continuous_phi : Continuous L.phi := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u ∈ L.band
  · have hn : u ∉ {u | ∃ L' : LStrip N, u ∈ L'.band ∧ L'.band ≠ L.band} :=
      fun ⟨_, h, hne⟩ => hne (L.band_eq_of_mem hu h).1.symm
    refine ((continuous_psi N).comp continuous_pr).continuousAt.congr ?_
    filter_upwards [L.isClosed_others.isOpen_compl.mem_nhds hn] with v hv
    simp only [Function.comp, phi]
    split_ifs with h
    · rfl
    · by_cases hi : pr v ∈ Ann.inner N
      · obtain ⟨θ, t, -, e⟩ := (Ann.mem_inner N).1 hi
        obtain ⟨L', rfl⟩ := exists_of N θ t v e.symm
        rw [L'.proj, psi_P]
        exact coe_ramp fun ht => hv ⟨L', L'.mem_band (Ioo_subset_Icc_self ht),
          fun e => h (e ▸ L'.mem_band (Ioo_subset_Icc_self ht))⟩
      · exact psi_out N hi
  · refine (continuousAt_const (y := (0 : UnitAddCircle))).congr ?_
    filter_upwards [L.isClosed_band.isOpen_compl.mem_nhds hu] with v hv
    rw [phi, ite_eq_right hv]

lemma exists_eta : ∃ η : Cov S → ℝ, Continuous η ∧ (∀ θ t, η (L.f θ t) = ramp t) ∧
    ∀ u, (η u = 0 ∨ η u = 1) ∨ ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), L.f θ t = u := by
  obtain ⟨ℓ, hℓ, hc⟩ := exists_lift_of ⟨L.phi, L.continuous_phi⟩ (L.f 0 0)
  have hc' : ∀ u, (ℓ u : UnitAddCircle) = L.phi u := hc
  obtain ⟨c, hcd⟩ : ∃ c, c = ℓ (L.f 0 (1 / 4)) := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η : Cov S → ℝ, η = fun u => ℓ u - c := ⟨_, rfl⟩
  have hη : Continuous η := by rw [hηd]; fun_prop
  have hη0 : η (L.f 0 (1 / 4)) = 0 := by rw [hηd, hcd]; exact sub_self _
  have hηc : ∀ u, (η u : UnitAddCircle) = L.phi u := fun u => by
    simp only [hηd, hcd, AddCircle.coe_sub, hc', phi_f, ramp_lo le_rfl]; simp
  have hin : ∀ θ t, η (L.f θ t) = ramp t := fun θ t => by
    have := int_const (f := fun z : Plane => η (L.f z.1 z.2) - ramp z.2) isPreconnected_univ
      ((hη.comp L.cont).sub (continuous_ramp.comp continuous_snd)).continuousOn
      (fun z _ => by rw [AddCircle.coe_sub, hηc, phi_f, sub_self])
      (mem_univ (θ, t)) (mem_univ (0, 1 / 4))
    simp only [ramp_lo (le_refl (1 / 4 : ℝ)), hη0] at this
    linarith
  have hout : ∀ u, (∃ n : ℤ, η u = n) ∨ ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), L.f θ t = u := by
    intro u
    by_cases h : ∃ θ, ∃ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), L.f θ t = u
    · exact .inr h
    left
    have h0 : L.phi u = 0 := by
      unfold phi; split_ifs with hb
      · obtain ⟨θ, t, -, rfl⟩ := hb
        rw [L.proj, psi_P]; exact coe_ramp fun ht => h ⟨θ, t, ht, rfl⟩
      · rfl
    obtain ⟨n, hn⟩ := coe_eq_coe.1 ((hηc u).trans h0 : (η u : UnitAddCircle) = (0 : ℝ))
    exact ⟨n, by simpa using hn⟩
  have hconn : IsPreconnected (range η) := isPreconnected_range hη
  have gap : ∀ m : ℤ, (m : ℝ) + 1 / 2 ∉ Icc (0 : ℝ) 1 → (m : ℝ) + 1 / 2 ∉ range η := by
    rintro m hr' ⟨v, hv⟩
    rcases hout v with ⟨n, hn⟩ | ⟨θ, t, -, rfl⟩
    · have e : ((2 * n : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_injective e; omega
    · rw [hin] at hv; exact hr' (hv ▸ ramp_mem t)
  have h0 : (0 : ℝ) ∈ range η := ⟨_, hη0⟩
  have h1 : (1 : ℝ) ∈ range η := ⟨_, (hin 0 1).trans (ramp_hi (by norm_num))⟩
  refine ⟨η, hη, hin, fun u => ?_⟩
  rcases hout u with ⟨n, hn⟩ | h
  · left
    have hu : (n : ℝ) ∈ range η := ⟨u, hn⟩
    rw [hn]
    rcases (show n ≤ -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with h | rfl | rfl | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast h
      refine absurd (hconn.Icc_subset hu h0 ⟨?_, ?_⟩) (gap (-1) fun h => ?_)
      · push_cast; linarith
      · norm_num
      · have := h.1; push_cast at this; linarith
    · simp
    · simp
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      refine absurd (hconn.Icc_subset h1 hu ⟨?_, ?_⟩) (gap 1 fun h => ?_)
      · norm_num
      · push_cast; linarith
      · have := h.2; push_cast at this; linarith
  · exact .inr h

end LStrip
end
end Fried.NormalForm
