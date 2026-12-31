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

public import Fried.Final.Powers
public import Fried.Growth.Graph
public import TauCeti.AlgebraicTopology.UniversalCover.Action

/-! The universal cover of a surface, lifts of maps, and loops read off from deck
transformations. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology Metric
open Fried.Growth (cl cl_mem cl_eq continuous_cl lerp cat cat_apply continuous_cat
  continuous_cat' homotopic_of_per mkLoop mkLoop_apply per)

noncomputable section

/-! ### Local topology of a surface -/

instance (S : Surface) : StronglyLocallyContractibleSpace S := by
  refine ⟨fun x => ?_⟩
  obtain ⟨e, hx⟩ := S.locallyEuclidean x
  have ht : e x ∈ e.target := e.map_source hx
  rw [hasBasis_self]
  intro t htn
  have h1 : e.target ∩ e.symm ⁻¹' t ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht) (chart_tendsto_symm e hx htn)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h1
  have hsub' : ball (e x) r ⊆ e.target := fun p hp => (hsub hp).1
  refine ⟨e.symm '' ball (e x) r, ?_, ?_, ?_⟩
  · have := e.symm.image_mem_nhds (x := e x) ht (ball_mem_nhds _ hr)
    rwa [e.left_inv hx] at this
  · exact (e.symm.homeomorphOfImageSubsetSource hsub' rfl).contractibleSpace_iff.1
      ((convex_ball _ _).contractibleSpace ⟨_, mem_ball_self hr⟩)
  · rintro _ ⟨p, hp, rfl⟩; exact (hsub hp).2

instance (S : Surface) : PathConnectedSpace S := .of_locallyPathConnectedSpace

instance (S : Surface) : LocallyCompactSpace S := by
  have : ChartedSpace Plane S :=
    ⟨range fun x => (S.locallyEuclidean x).choose, fun x => (S.locallyEuclidean x).choose,
      fun x => (S.locallyEuclidean x).choose_spec, fun x => ⟨x, rfl⟩⟩
  exact ChartedSpace.locallyCompactSpace Plane S

/-! ### The cover -/

/-- A basepoint. -/
def base (S : Surface) : S := Classical.arbitrary S

/-- The universal cover. -/
abbrev Cov (S : Surface) : Type := TauCeti.UniversalCover (base S)

/-- The deck group. -/
abbrev Deck (S : Surface) : Type := FundamentalGroup S (base S)

variable {S : Surface}

/-- The projection. -/
def pr (u : Cov S) : S := u.proj

lemma isCov : IsCoveringMap (pr : Cov S → S) := TauCeti.UniversalCover.isCoveringMap _

@[continuity, fun_prop] lemma continuous_pr : Continuous (pr : Cov S → S) :=
  isCov.continuous

@[simp] lemma pr_smul (γ : Deck S) (u : Cov S) : pr (γ • u) = pr u := rfl

lemma exists_smul {u v : Cov S} (h : pr u = pr v) : ∃ γ : Deck S, γ • u = v :=
  TauCeti.UniversalCover.proj_eq_iff_mem_orbit.1 h.symm

lemma pr_surj : Function.Surjective (pr : Cov S → S) :=
  TauCeti.UniversalCover.proj_surjective

lemma smul_inj {γ γ' : Deck S} {u : Cov S} (h : γ • u = γ' • u) : γ = γ' :=
  IsCancelSMul.right_cancel _ _ _ h

/-- A point over `x`. -/
def above (x : S) : Cov S := (pr_surj x).choose

@[simp] lemma pr_above (x : S) : pr (above x) = x := (pr_surj x).choose_spec

lemma lift_unique {A : Type} [TopologicalSpace A] [PreconnectedSpace A] {g₁ g₂ : A → Cov S}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) (he : ∀ a, pr (g₁ a) = pr (g₂ a)) (a : A)
    (ha : g₁ a = g₂ a) : g₁ = g₂ :=
  isCov.eq_of_comp_eq h₁ h₂ (funext he) a ha

lemma exists_lift {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, S)) (a₀ : A) (u₀ : Cov S) (h : pr u₀ = f a₀) :
    ∃ F : C(A, Cov S), F a₀ = u₀ ∧ ∀ a, pr (F a) = f a := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := isCov.existsUnique_continuousMap_lifts f a₀ u₀ h
  exact ⟨F, h1, congrFun h2⟩

/-- A local section of the projection through `u`. -/
lemma exists_sheet (u : Cov S) :
    ∃ e : OpenPartialHomeomorph (Cov S) S, u ∈ e.source ∧ (pr : Cov S → S) = e :=
  isCov.isLocalHomeomorph u

instance : LocallyCompactSpace (Cov S) := by
  refine ⟨fun u n hn => ?_⟩
  obtain ⟨e, hu, -⟩ := exists_sheet u
  have h1 : e.target ∩ e.symm ⁻¹' n ∈ 𝓝 (e u) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hu)) ?_
    have := e.continuousAt_symm (e.map_source hu)
    rw [ContinuousAt, e.left_inv hu] at this
    exact this hn
  obtain ⟨K, ⟨hK, hKc⟩, hKs⟩ := (compact_basis_nhds (e u)).mem_iff.1 h1
  have hKt : K ⊆ e.target := fun x hx => (hKs hx).1
  refine ⟨e.symm '' K, ?_, ?_, hKc.image_of_continuousOn (e.continuousOn_symm.mono hKt)⟩
  · have := e.symm.image_mem_nhds (x := e u) (e.map_source hu) hK
    rwa [e.left_inv hu] at this
  · rintro _ ⟨x, hx, rfl⟩; exact (hKs hx).2

/-- A compact set meeting every orbit. -/
lemma exists_fund (S : Surface) : ∃ K : Set (Cov S), IsCompact K ∧
    ∀ u : Cov S, ∃ γ : Deck S, γ • u ∈ K := by
  choose K hKc hK using fun x : S => exists_compact_mem_nhds (above x)
  have hN : ∀ x : S, pr '' interior (K x) ∈ 𝓝 x := fun x => by
    refine (isCov.isOpenMap _ isOpen_interior).mem_nhds ⟨above x, ?_, pr_above x⟩
    exact mem_interior_iff_mem_nhds.2 (hK x)
  obtain ⟨T, hT⟩ := CompactSpace.elim_nhds_subcover _ hN
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => hKc x, fun u => ?_⟩
  have : pr u ∈ ⋃ x ∈ T, pr '' interior (K x) := hT ▸ mem_univ _
  obtain ⟨x, hx, v, hv, e⟩ := mem_iUnion₂.1 this
  obtain ⟨γ, rfl⟩ := exists_smul e.symm
  exact ⟨γ, mem_iUnion₂.2 ⟨x, hx, interior_subset hv⟩⟩

/-- An invariant, locally bounded function on the cover is bounded. -/
lemma exists_bound {h : Cov S → ℝ} (hinv : ∀ (γ : Deck S) u, h (γ • u) = h u)
    (hloc : ∀ u, ∃ M, ∀ᶠ v in 𝓝 u, h v ≤ M) : ∃ M, ∀ u, h u ≤ M := by
  obtain ⟨K, hK, hcov⟩ := exists_fund S
  choose M hM using hloc
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun u => {v | h v ≤ M u}) fun u _ => hM u
  refine ⟨∑ u ∈ T, |M u|, fun u => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov u
  obtain ⟨v, hv, hle⟩ := mem_iUnion₂.1 (hT hγ)
  rw [← hinv γ u]
  exact (le_trans hle (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun u => |M u|) (fun _ _ => abs_nonneg _) hv)

/-- The same for a uniform positive lower bound. -/
lemma exists_pos_of_inv {P : Cov S → ℝ → Prop}
    (hinv : ∀ (γ : Deck S) u r, P (γ • u) r → P u r)
    (hmono : ∀ u r r', 0 < r' → r' ≤ r → P u r → P u r')
    (hloc : ∀ u, ∃ r > 0, ∀ᶠ v in 𝓝 u, P v r) : ∃ r > 0, ∀ u, P u r := by
  obtain ⟨K, hK, hcov⟩ := exists_fund S
  choose r hr hP using hloc
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun u => {v | P v (r u)}) fun u _ => hP u
  obtain ⟨ε, hε, hεT⟩ : ∃ ε > 0, ∀ u ∈ T, ε ≤ r u := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨u, -, hu⟩ := T.exists_min_image r hne
      exact ⟨r u, hr u, hu⟩
  refine ⟨ε, hε, fun u => ?_⟩
  obtain ⟨γ, hγ⟩ := hcov u
  obtain ⟨v, hv, hle⟩ := mem_iUnion₂.1 (hT hγ)
  exact hinv γ u ε (hmono _ _ _ hε (hεT v hv) hle)

/-- Only finitely many deck transformations move one compact set to meet another. -/
lemma finite_smul_inter {K L : Set (Cov S)} (hK : IsCompact K) (hL : IsCompact L) :
    {γ : Deck S | ∃ u ∈ K, γ • u ∈ L}.Finite := by
  choose N hN hdisj using fun u : Cov S =>
    TauCeti.UniversalCover.exists_nhds_smul_disjoint (x₀ := base S) u
  -- cover pairs
  let Z : Set (Cov S × Cov S) := {z | z.1 ∈ K ∧ z.2 ∈ L ∧ pr z.1 = pr z.2}
  have hZ : IsCompact Z := by
    have : Z = (K ×ˢ L) ∩ {z | pr z.1 = pr z.2} := by ext z; simp [Z, and_assoc]
    rw [this]
    exact (hK.prod hL).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
  have hloc : ∀ z ∈ Z, ∃ γ : Deck S, ∀ᶠ w in 𝓝 z, ∀ δ : Deck S, δ • w.1 = w.2 → δ = γ := by
    rintro ⟨u, v⟩ ⟨-, -, e⟩
    dsimp only at e
    obtain ⟨γ, rfl⟩ := exists_smul e
    refine ⟨γ, ?_⟩
    have h1 : ∀ᶠ w : Cov S × Cov S in 𝓝 (u, γ • u), w.1 ∈ N u :=
      continuous_fst.tendsto _ |>.eventually (hN u)
    have h2 : ∀ᶠ w : Cov S × Cov S in 𝓝 (u, γ • u), γ⁻¹ • w.2 ∈ N u := by
      have : Tendsto (fun w : Cov S × Cov S => γ⁻¹ • w.2) (𝓝 (u, γ • u)) (𝓝 u) := by
        have hc : Continuous fun w : Cov S × Cov S => γ⁻¹ • w.2 := by fun_prop
        simpa using hc.tendsto (u, γ • u)
      exact this.eventually (hN u)
    filter_upwards [h1, h2] with w hw1 hw2 δ hδ
    have : γ⁻¹ * δ = 1 := hdisj u _ ⟨γ⁻¹ • w.2, ⟨w.1, hw1, by
      simp only; rw [mul_smul, hδ]⟩, hw2⟩
    exact (inv_mul_eq_one.1 this).symm
  choose! g hg using hloc
  obtain ⟨T, -, hT⟩ := hZ.elim_nhds_subcover (fun z => {w | ∀ δ : Deck S, δ • w.1 = w.2 → δ = g z})
    hg
  refine (T.finite_toSet.image g).subset ?_
  rintro δ ⟨u, hu, hδ⟩
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 (hT (show (u, δ • u) ∈ Z from ⟨hu, hδ, rfl⟩))
  exact ⟨z, hz, (h δ rfl).symm⟩

/-! ### Lifts of self-maps -/

/-- `F` lifts `f`. -/
def Lifts (F : C(Cov S, Cov S)) (f : S → S) : Prop := ∀ u, pr (F u) = f (pr u)

lemma exists_lifts (f : C(S, S)) : ∃ F : C(Cov S, Cov S), Lifts F f := by
  let u : Cov S := above (base S)
  obtain ⟨F, -, hF⟩ := exists_lift (f.comp ⟨pr, continuous_pr⟩) u (above (f (pr u))) (pr_above _)
  exact ⟨F, hF⟩

/-- The deck transformation induced by a lift. -/
def push (F : C(Cov S, Cov S)) (γ : Deck S) : Deck S :=
  open Classical in
  if h : ∃ δ : Deck S, ∀ u, F (γ • u) = δ • F u then h.choose else 1

lemma push_spec {F : C(Cov S, Cov S)} {f : S → S} (hF : Lifts F f) (γ : Deck S) (u : Cov S) :
    F (γ • u) = push F γ • F u := by
  have h : ∃ δ : Deck S, ∀ u, F (γ • u) = δ • F u := by
    let u₀ : Cov S := above (base S)
    obtain ⟨δ, hδ⟩ := exists_smul (u := F u₀) (v := F (γ • u₀)) (by rw [hF, hF, pr_smul])
    refine ⟨δ, congrFun (lift_unique (g₁ := fun u => F (γ • u)) (g₂ := fun u => δ • F u)
      (by fun_prop) (by fun_prop) (fun u => by simp [hF u, hF (γ • u)]) u₀ hδ.symm)⟩
  rw [push, dite_eq_left h]; exact h.choose_spec u

lemma push_eq {F : C(Cov S, Cov S)} {f : S → S} (hF : Lifts F f) {γ δ : Deck S} {u : Cov S}
    (h : F (γ • u) = δ • F u) : push F γ = δ :=
  smul_inj ((push_spec hF γ u).symm.trans h)

/-- Homotopic maps have lifts inducing the same action on the deck group. -/
lemma exists_lifts_homotopic {f g : C(S, S)} (H : f.Homotopic g) :
    ∃ F G : C(Cov S, Cov S), Lifts F f ∧ Lifts G g ∧ ∀ γ, push F γ = push G γ := by
  obtain ⟨H⟩ := H
  obtain ⟨F, hF⟩ := exists_lifts f
  let H' : C(unitInterval × Cov S, S) := ⟨fun z => H (z.1, pr z.2), by fun_prop⟩
  have h0 : ∀ u, H' (0, u) = pr (F u) := fun u => by simp [H', hF u]
  let L := isCov.liftHomotopy H' F h0
  have hL : ∀ z, pr (L z) = H (z.1, pr z.2) := fun z => congrFun (isCov.liftHomotopy_lifts H' F h0) z
  have hL0 : ∀ u, L (0, u) = F u := isCov.liftHomotopy_zero H' F h0
  let G : C(Cov S, Cov S) := ⟨fun u => L (1, u), by fun_prop⟩
  have hG : Lifts G g := fun u => by simp [G, hL]
  refine ⟨F, G, hF, hG, fun γ => ?_⟩
  let u : Cov S := above (base S)
  have := lift_unique (g₁ := fun t => L (t, γ • u)) (g₂ := fun t => push F γ • L (t, u))
    (by fun_prop) (by fun_prop) (fun t => by simp [hL]) 0 (by simp [hL0, push_spec hF])
  exact (push_eq hG (congrFun this 1)).symm

/-! ### Loops -/

/-- `p` on `[0, 1]` is a lift of the loop `c` with deck transformation `γ`. -/
structure LoopLift (c : Loop S) (γ : Deck S) (p : ℝ → Cov S) : Prop where
  cont : Continuous p
  proj : ∀ t ∈ Icc (0 : ℝ) 1, pr (p t) = c t
  close : p 1 = γ • p 0

lemma exists_loopLift (c : Loop S) : ∃ γ p, LoopLift c γ p := by
  obtain ⟨F, -, hF⟩ := exists_lift (per c) 0 (above (per c 0)) (pr_above _)
  obtain ⟨γ, hγ⟩ := exists_smul (u := F 0) (v := F 1) (by rw [hF, hF]; simp)
  exact ⟨γ, F, F.continuous, fun t _ => hF t, hγ.symm⟩

lemma LoopLift.map {c : Loop S} {γ : Deck S} {p : ℝ → Cov S} (h : LoopLift c γ p)
    {f : S ≃ₜ S} {F : C(Cov S, Cov S)} (hF : Lifts F f) :
    LoopLift (Loop.map f c) (push F γ) fun t => F (p t) :=
  ⟨F.continuous.comp h.cont, fun t ht => by rw [hF, h.proj t ht]; rfl,
    by rw [h.close, push_spec hF]⟩

lemma fract_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Int.fract t = t := Int.fract_eq_self.2 ht

/-- Periodic extension of a closed path on `[0, 1]`. -/
def perz {X : Type} (q : ℝ → X) (t : ℝ) : X := cat (fun _ => q) t

lemma perz_apply {X : Type} {q : ℝ → X} (hq : q 1 = q 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    perz q t = q t := by
  simpa [perz] using cat_apply (seg := fun _ => q) (fun _ => hq) 0 ht

lemma perz_add {X : Type} (q : ℝ → X) (t : ℝ) : perz q (t + 1) = perz q t := by
  simp only [perz, cat, Int.floor_add_one]; congr 1; push_cast; ring

lemma continuous_perz {X : Type} [TopologicalSpace X] {q : ℝ → X} (hc : Continuous q)
    (hq : q 1 = q 0) : Continuous (perz q) :=
  continuous_cat' (seg := fun _ => q) (fun _ => hc.comp continuous_cl) fun _ => hq

lemma loop_eq_perz {X : Type} [TopologicalSpace X] {c : Loop X} {q : ℝ → X}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, q t = c t) (t : ℝ) : perz q t = c t := by
  have hf : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  change q (t - ⌊t⌋) = _
  rw [Int.self_sub_floor, h _ hf, Growth.coe_fract]

lemma LoopLift.close' {c : Loop S} {γ : Deck S} {p : ℝ → Cov S} (h : LoopLift c γ p) :
    pr (p 1) = pr (p 0) := by rw [h.close, pr_smul]

/-- The loop closing up a path from `a` to `γ • a`. -/
def closeLoop (γ : Deck S) (p : ℝ → Cov S) (hp : Continuous p) (h : p 1 = γ • p 0) : Loop S :=
  mkLoop (perz fun t => pr (p t))
    (continuous_perz (q := fun t => pr (p t)) (continuous_pr.comp hp) (by simp [h]))
    (show Function.Periodic _ 1 from perz_add _)

lemma loopLift_closeLoop (γ : Deck S) (p : ℝ → Cov S) (hp : Continuous p)
    (h : p 1 = γ • p 0) : LoopLift (closeLoop γ p hp h) γ p :=
  ⟨hp, fun t ht => by
    exact ((mkLoop_apply _ _ _ t).trans
      (perz_apply (q := fun t => pr (p t)) (by simp [h]) ht)).symm, h⟩

/-- A homotopy of loops from a homotopy of closed paths on `[0, 1]`. -/
lemma homotopic_of_Icc {X : Type} [TopologicalSpace X] {c d : Loop X} (F : ℝ → ℝ → X)
    (hF : Continuous fun z : ℝ × ℝ => F (cl z.1) (cl z.2))
    (hcl : ∀ r ∈ Icc (0 : ℝ) 1, F r 1 = F r 0)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, F 0 t = c t) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, F 1 t = d t) :
    c.Homotopic d :=
  homotopic_of_per (fun r => perz (F (cl r)))
    ((continuous_cat (seg := fun _ r t => F (cl r) t) (fun _ => hF) fun _ r => hcl _ (cl_mem r)).comp
      (show Continuous fun z : unitInterval × ℝ => ((z.1 : ℝ), z.2) by fun_prop))
    (fun _ _ => perz_add _)
    (fun t => by rw [cl_eq Growth.mem01]; exact loop_eq_perz h0 t)
    (fun t => by rw [cl_eq Growth.mem11]; exact loop_eq_perz h1 t)

/-- Paths in the cover as functions on `ℝ`. -/
def toPath {X : Type} [TopologicalSpace X] (p : ℝ → X) (hp : Continuous p) {a b : X}
    (ha : p 0 = a) (hb : p 1 = b) : Path a b :=
  ⟨⟨fun t => p t, by fun_prop⟩, ha, hb⟩

lemma homotopic_of_same_ends {c d : Loop S} {γ : Deck S} {p q : ℝ → Cov S}
    (hp : LoopLift c γ p) (hq : LoopLift d γ q) (h0 : p 0 = q 0) : c.Homotopic d := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (toPath p hp.cont rfl hp.close)
    (toPath q hq.cont h0.symm (by rw [hq.close, h0]))
  let I : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hI : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), (I t : ℝ) = t := fun t ht => by
    simp [I, projIcc_of_mem _ ht]
  have hI0 : I 0 = 0 := projIcc_of_le_left _ le_rfl
  have hI1 : I 1 = 1 := projIcc_of_right_le _ le_rfl
  refine homotopic_of_Icc (fun r t => pr (H (I r, I t))) (by fun_prop) (fun r _ => ?_)
    (fun t ht => ?_) (fun t ht => ?_)
  · have a : H (I r, I 1) = γ • p 0 := by
      rw [hI1]; exact (H.eq_fst (I r) (x := 1) (Or.inr rfl)).trans hp.close
    have b : H (I r, I 0) = p 0 := by rw [hI0]; exact H.eq_fst (I r) (x := 0) (Or.inl rfl)
    simp [a, b]
  · rw [← hp.proj t ht]
    rw [hI0, H.apply_zero]
    change pr (p (I t)) = _; rw [hI t ht]
  · rw [← hq.proj t ht]
    rw [hI1, H.apply_one]
    change pr (q (I t)) = _; rw [hI t ht]

/-- Two paths in the cover closing up under the same deck transformation give freely
homotopic loops. -/
theorem LoopLift.homotopic {c d : Loop S} {γ : Deck S} {p q : ℝ → Cov S}
    (hp : LoopLift c γ p) (hq : LoopLift d γ q) : c.Homotopic d := by
  let δ := PathConnectedSpace.somePath (p 0) (q 0)
  let A : ℝ → Cov S := fun s => δ.extend s
  have hA : Continuous A := δ.continuous_extend
  have hA0 : A 0 = p 0 := by simp [A]
  have hA1 : A 1 = q 0 := by simp [A]
  have hqc := hq.cont
  let seg : ℤ → ℝ → Cov S := fun k s =>
    if k < 0 then A 0 else if k = 0 then A s else if k = 1 then q s
    else if k = 2 then γ • A (1 - s) else γ • A 0
  have hseg : ∀ k, seg k 1 = seg (k + 1) 0 := fun k => by
    simp only [seg]
    split_ifs <;> first | rfl | omega | simp [hA1, hq.close]
  let W := cat seg
  have hW : Continuous W := continuous_cat' (fun k => by
    simp only [seg]; split_ifs <;> fun_prop) hseg
  have W0 : ∀ s ∈ Icc (0 : ℝ) 1, W s = A s := fun s hs => by
    simpa [W, seg] using cat_apply hseg 0 hs
  have W1 : ∀ s ∈ Icc (0 : ℝ) 1, W (1 + s) = q s := fun s hs => by
    simpa [W, seg] using cat_apply hseg 1 hs
  have W2 : ∀ s ∈ Icc (0 : ℝ) 1, W (2 + s) = γ • A (1 - s) := fun s hs => by
    simpa [W, seg] using cat_apply hseg 2 hs
  have hend : ∀ r ∈ Icc (0 : ℝ) 1, W (3 - r) = γ • W r := fun r hr => by
    rw [W0 r hr, show 3 - r = 2 + (1 - r) by ring, W2 _ ⟨by linarith [hr.2], by linarith [hr.1]⟩]
    simp
  let l : ℝ → Cov S := fun t => W (3 * t)
  have hl : Continuous l := by fun_prop
  have hl0 : l 0 = p 0 := by simp only [l, mul_zero]; rw [W0 0 Growth.mem01, hA0]
  have hl1 : l 1 = γ • l 0 := by
    have := hend 0 Growth.mem01
    simpa [l] using this
  refine (homotopic_of_same_ends hp (loopLift_closeLoop γ l hl hl1) hl0.symm).trans ?_
  refine homotopic_of_Icc (fun r t => pr (W (lerp t r (3 - r)))) (by fun_prop)
    (fun r hr => by simp [hend r hr]) (fun t ht => ?_) (fun t ht => ?_)
  · rw [← (loopLift_closeLoop γ l hl hl1).proj t ht]
    simp [l, lerp, mul_comm]
  · rw [← hq.proj t ht, ← W1 t ht]
    congr 2; simp only [lerp]; ring

end
end Fried.Invariance
