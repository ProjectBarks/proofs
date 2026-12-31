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

public import Fried.Invariance.Weight

/-! A gauge on the universal cover that a product of shears stretches by at most the spectral
radius of its Penner matrix, and the resulting reduction of `lam ≤ ρ` to the existence of one
gauge expanded by the pseudo-Anosov map. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Invariance

open Set Filter Topology
open Fried.Growth (Ed crs tw shear skel ax lab dev)

noncomputable section

/-! ### Gauges on the cover -/

section Cov
variable {S : Surface}

/-- A deck-invariant, locally bounded gauge on the cover. -/
structure GoodGauge (D : Gauge (Cov S)) : Prop where
  inv : ∀ (δ : Deck S) x y, D (δ • x) (δ • y) = D x y
  loc : ∀ u, ∃ M, ∀ᶠ v in 𝓝 u, D u v ≤ M

/-- Two continuous maps intertwining the same action of the deck group stay close. -/
lemma GoodGauge.close {D : Gauge (Cov S)} (hD : GoodGauge D) {F G : Cov S → Cov S}
    (hF : Continuous F) (hG : Continuous G) (σ : Deck S → Deck S)
    (hFσ : ∀ δ u, F (δ • u) = σ δ • F u) (hGσ : ∀ δ u, G (δ • u) = σ δ • G u) :
    ∃ M, ∀ u, D (F u) (G u) ≤ M := by
  refine exists_bound (h := fun u => D (F u) (G u)) (fun δ u => by rw [hFσ, hGσ, hD.inv])
    fun u => ?_
  obtain ⟨M, hM⟩ := hD.loc (F u)
  obtain ⟨N, hN⟩ := hD.loc (G u)
  refine ⟨M + D (F u) (G u) + N, ?_⟩
  filter_upwards [(hF.tendsto u).eventually hM, (hG.tendsto u).eventually hN] with v h1 h2
  have := D.tri4 (F v) (F u) (G u) (G v)
  rw [D.comm (F v) (F u)] at this; linarith

end Cov

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

/-! ### Comparison with the skeleton gauge -/

lemma goodGauge_sg {w : A ⊕ B → ℝ} (hw : ∀ v, 0 ≤ w v) : GoodGauge (sg R w hw) :=
  ⟨sg_smul hw, sg_loc hw⟩

/-- Each lifted edge has bounded length for a good gauge. -/
lemma exists_edge_bound {D : Gauge (Cov S)} (hD : GoodGauge D) :
    ∃ M ≥ 0, ∀ (e : Ed Q) a b, Ends ((skel R).path e) a b → D a b ≤ M := by
  have := G.finite
  have := Fintype.ofFinite Q
  have key : ∀ e : Ed Q, ∃ M, ∀ a b, Ends ((skel R).path e) a b → D a b ≤ M := fun e => by
    obtain ⟨b₀, h₀⟩ := exists_ends ((skel R).cont e) (pr_above ((skel R).path e 0))
    refine ⟨D (above ((skel R).path e 0)) b₀, fun a b h => ?_⟩
    obtain ⟨δ, rfl⟩ := exists_smul (h₀.pr0.trans h.pr0.symm)
    rw [h.unique (h₀.smul δ), hD.inv]
  choose M hM using key
  exact ⟨∑ e, |M e|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun e a b h =>
    ((hM e a b h).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun e => |M e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))⟩

lemma le_cost_of_sw {D : Gauge (Cov S)} {w : A ⊕ B → ℝ} {k : ℝ}
    (hk : ∀ (e : Ed Q) a b, Ends ((skel R).path e) a b → D a b ≤ k * w (crs G e))
    {a b : Cov S} {l : List (Ed Q)} (h : SW R a l b) : D a b ≤ k * cost G w l := by
  induction h with
  | nil => simp [D.self]
  | @cons a b c e l h _ ih =>
    rw [cost_cons]; linarith [D.tri a b c, hk _ _ _ h]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Every good gauge is coarsely dominated by the skeleton gauge with positive weights. -/
lemma sg_coarse {w : A ⊕ B → ℝ} (hw : ∀ v, 0 < w v) {D : Gauge (Cov S)} (hD : GoodGauge D) :
    ∃ C ≥ 0, ∀ x y, D x y ≤ C * sg R w (fun v => (hw v).le) x y + C := by
  obtain ⟨M, hM, hE⟩ := exists_edge_bound (R := R) hD
  obtain ⟨ε, hε, hεw⟩ := Growth.exists_pos_le hw
  have hk : 0 < M / ε + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_bound (h := fun u => D u (anch R u))
    (fun δ u => by rw [anch_smul, hD.inv]) fun u => by
      obtain ⟨N, hN⟩ := hD.loc u
      obtain ⟨N', hN'⟩ := loc_bdd_of_anch R (fun _ b => D u b) u
      refine ⟨N + N', ?_⟩
      filter_upwards [hN, hN'] with v h1 h2
      have := D.tri v u (anch R v)
      rw [D.comm v u] at this; linarith
  refine ⟨max (M / ε + 1) (2 * N), le_max_of_le_left hk.le, fun x y => ?_⟩
  have h1 : D (anch R x) (anch R y) / (M / ε + 1) ≤ sd R w (anch R x) (anch R y) :=
    le_sd (reach_all R x y) fun l hl => (div_le_iff₀' hk).2 (le_cost_of_sw (fun e a b h => by
      refine (hE e a b h).trans ?_
      have : M / ε * ε = M := div_mul_cancel₀ _ hε.ne'
      nlinarith [hεw (crs G e), hw (crs G e)]) hl)
  rw [div_le_iff₀' hk] at h1
  have h2 := D.tri4 x (anch R x) (anch R y) y
  rw [D.comm (anch R y) y] at h2
  have h3 := mul_le_mul_of_nonneg_right (le_max_left (M / ε + 1) (2 * N))
    ((sg R w fun v => (hw v).le).nonneg x y)
  rw [sg_apply] at h3 ⊢
  linarith [hN x, hN y, le_max_right (M / ε + 1) (2 * N)]

/-- The anchor of an anchor is itself. -/
lemma anch_anch {a : Cov S} (ha : ∃ T : Tile Q S, ∃ c : Bool × Bool, tpt R T (bit c.1, bit c.2) = a) :
    anch R a = a := by
  obtain ⟨T, c, rfl⟩ := ha
  obtain ⟨s, hs, h⟩ := att_anch (R := R) (tpt R T (bit c.1, bit c.2))
  rw [spokes_tpt T ⟨bit_mem _, bit_mem _⟩] at hs
  obtain ⟨d, h1, h2, rfl⟩ := hs
  obtain rfl : d = c := Prod.ext ((adm_bit _ _).1 h1) ((adm_bit _ _).1 h2)
  exact h.unique (ends_spk T _ d)

lemma isCorner_anch (u : Cov S) :
    ∃ T : Tile Q S, ∃ c : Bool × Bool, tpt R T (bit c.1, bit c.2) = anch R u := by
  obtain ⟨T, p, -, rfl⟩ := exists_tpt R u
  exact ⟨T, att_tpt T p (att_anch _)⟩

/-! ### Shears -/

lemma isShear_apply {v : A ⊕ B} {f : S ≃ₜ S} (hf : R.IsShear v f) {x : Q × Bool} {a b : ℝ}
    (hp : ((a, b) : Plane) ∈ unitSq) :
    f (Growth.P R (ax v) x (a, b)) =
      open Classical in if lab G (ax v) x.1 = v then dev R (ax v) x (a + G.len v * b, b)
        else Growth.P R (ax v) x (a, b) := by
  obtain ⟨ha, hb⟩ := hp
  have h0 : 0 ≤ a + G.len v * b := add_nonneg ha.1 (mul_nonneg (Nat.cast_nonneg _) hb.1)
  split_ifs with h
  · have := hf.1 x ((Growth.lab_eq_iff v x.1).1 h) a ha b hb
    cases v with
    | inl _ =>
      simp only at this
      rw [Growth.rowPt_eq R x ha.1 hb, Growth.rowPt_eq R x h0 hb, Growth.dev_self R _ x ha hb] at this
      exact this
    | inr _ =>
      simp only at this
      rw [Growth.colPt_eq R x ha.1 hb, Growth.colPt_eq R x h0 hb, Growth.dev_self R _ x ha hb] at this
      exact this
  · exact hf.2 x.1 (fun h' => h ((Growth.lab_eq_iff v x.1).2 h')) _
      (Growth.unturn_mem x (Growth.sw_mem.2 ⟨ha, hb⟩))

/-- The shear about a curve is unique. -/
lemma eq_shear {v : A ⊕ B} {f : S ≃ₜ S} (hf : R.IsShear v f) : f = shear R v := by
  ext s
  obtain ⟨x, ⟨a, b⟩, hp, rfl⟩ := Growth.exists_P R (ax v) s
  rw [isShear_apply hf hp, isShear_apply (Growth.isShear R v) hp]

lemma sw_tw {v : A ⊕ B} {T : C(Cov S, Cov S)} (hT : Lifts T (shear R v)) {a b : Cov S}
    {l : List (Ed Q)} (h : SW R a l b) : SW R (T a) (l.flatMap (tw G v)) (T b) :=
  h.flatMap fun e _ _ he => wk_of_along (Growth.joins_tw R v e)
    ((he.map hT).of_hom (Growth.nonempty_twHom R v e).some)

variable (R) in
/-- A lift of a product of shears acting on walks by substitution. -/
lemma exists_lift_tws (w : List (A ⊕ B)) : ∃ T : C(Cov S, Cov S),
    Lifts T (hcomp (w.map (shear R))) ∧
      ∀ a l b, SW R a l b → SW R (T a) (tws G w l) (T b) := by
  induction w with
  | nil => exact ⟨.id _, fun _ => rfl, fun _ _ _ h => h⟩
  | cons v w ih =>
    obtain ⟨T, hT⟩ := exists_lifts (Fried.toC (shear R v))
    obtain ⟨T', hT', h'⟩ := ih
    exact ⟨T'.comp T, fun u => by rw [ContinuousMap.comp_apply, hT', hT]; simp,
      fun a l b h => h' _ _ _ (sw_tw hT h)⟩

lemma isCorner_map {w : List (A ⊕ B)} {T : C(Cov S, Cov S)}
    (hT : Lifts T (hcomp (w.map (shear R)))) {a : Cov S}
    (ha : ∃ T : Tile Q S, ∃ c : Bool × Bool, tpt R T (bit c.1, bit c.2) = a) :
    ∃ T' : Tile Q S, ∃ c : Bool × Bool, tpt R T' (bit c.1, bit c.2) = T a := by
  obtain ⟨Tl, c, rfl⟩ := ha
  have hb : ∀ b, bit b = 0 ∨ bit b = 1 := fun b => by cases b <;> simp [bit]
  have h1 : ∀ v, shear R v (R.pt (Tl.1, false) (bit c.1, bit c.2)) =
      R.pt (Tl.1, false) (bit c.1, bit c.2) := fun v => by
    cases hv : ax v
    · have := Growth.shear_side R v (Tl.1, false) (bit_mem c.1) (hb c.2)
      rwa [hv] at this
    · have := Growth.shear_side R v (Tl.1, false) (bit_mem c.2) (hb c.1)
      rwa [hv] at this
  have hfix : ∀ w : List (A ⊕ B), hcomp (w.map (shear R)) (R.pt (Tl.1, false) (bit c.1, bit c.2)) =
      R.pt (Tl.1, false) (bit c.1, bit c.2) := fun w => by
    induction w with
    | nil => rfl
    | cons v w ih => rw [List.map_cons, hcomp_cons, h1, ih]
  obtain ⟨δ, hδ⟩ := exists_smul (u := tpt R Tl (bit c.1, bit c.2)) (v := T (tpt R Tl (bit c.1, bit c.2)))
    (by rw [hT, pr_tpt, Growth.Pc_eq R _ _ ⟨bit_mem _, bit_mem _⟩]; exact (hfix w).symm)
  exact ⟨(Tl.1, δ * Tl.2), c, (tpt_smul δ Tl _).trans hδ⟩

/-- A good gauge stretched by at most `ρ` under any lift of the product of shears. -/
theorem exists_shearGauge {t : A ⊕ B → S ≃ₜ S} (ht : ∀ v, R.IsShear v (t v))
    {w : List (A ⊕ B)} (hw : ∀ v, v ∈ w) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : PennerRadius G.inter w ρ) :
    ∃ D : Gauge (Cov S), GoodGauge D ∧
      (∀ E : Gauge (Cov S), GoodGauge E → ∃ C ≥ 0, ∀ x y, E x y ≤ C * D x y + C) ∧
      ∀ T : C(Cov S, Cov S), Lifts T (hcomp (w.map t)) →
        ∃ K ≥ 0, ∀ x y, D (T x) (T y) ≤ ρ * D x y + K := by
  obtain rfl : t = shear R := funext fun v => eq_shear (ht v)
  obtain ⟨q, hq, hcost⟩ := exists_tws_weight G hw hρ
  have hq0 : ∀ v, 0 ≤ q v := fun v => (hq v).le
  set D := sg R q hq0
  have hD : GoodGauge D := goodGauge_sg hq0
  refine ⟨D, hD, fun E hE => sg_coarse hq hE, fun T hT => ?_⟩
  obtain ⟨T₀, hT₀, hsw⟩ := exists_lift_tws R w
  obtain ⟨δ, hδ⟩ := exists_smul (u := T₀ (above (base S))) (v := T (above (base S)))
    (by rw [hT₀, hT])
  have hTδ : ∀ u, T u = δ • T₀ u := fun u => congrFun (lift_unique (g₁ := T)
    (g₂ := fun u => δ • T₀ u) T.continuous ((continuous_const_smul δ).comp T₀.continuous)
    (fun u => by rw [pr_smul, hT₀, hT]) _ hδ.symm) u
  have rch : ∀ u v, Reach R (anch R u) (T₀ (anch R v)) := fun u v => by
    rw [← anch_anch (isCorner_map hT₀ (isCorner_anch (R := R) v))]; exact reach_all R _ _
  obtain ⟨K, hK⟩ := exists_bound (h := fun u => sd R q (anch R (T₀ u)) (T₀ (anch R u)))
    (fun γ u => by rw [push_spec hT₀, anch_smul, anch_smul, push_spec hT₀, sd_smul]) fun u => by
      obtain ⟨K, hK⟩ := loc_bdd_of_anch R (fun _ b => sd R q b (T₀ (anch R u))) (T₀ u)
      obtain ⟨K', hK'⟩ := loc_bdd_of_anch R (fun _ b => sd R q (T₀ (anch R u)) (T₀ b)) u
      refine ⟨K + K', ?_⟩
      filter_upwards [(T₀.continuous.tendsto u).eventually hK, hK'] with v h1 h2
      obtain ⟨l, hl⟩ := reach_all R u v
      linarith [sd_tri hq0 (rch (T₀ v) u) ⟨_, hsw _ _ _ hl⟩]
  refine ⟨2 * max K 0, by positivity, fun x y => ?_⟩
  rw [hTδ, hTδ, hD.inv]
  have h1 : sd R q (T₀ (anch R x)) (T₀ (anch R y)) / ρ ≤ sd R q (anch R x) (anch R y) :=
    le_sd (reach_all R x y) fun l hl => (div_le_iff₀' hρ0).2
      ((sd_le hq0 (hsw _ _ _ hl)).trans_eq (hcost l))
  rw [div_le_iff₀' hρ0] at h1
  obtain ⟨l, hl⟩ := reach_all R x y
  have r : Reach R (T₀ (anch R x)) (T₀ (anch R y)) := ⟨_, hsw _ _ _ hl⟩
  have h2 := sd_tri hq0 ((rch (T₀ x) x).trans r) (rch (T₀ y) y).symm
  have h3 := sd_tri hq0 (rch (T₀ x) x) r
  have h4 := sd_comm_le hq0 (rch (T₀ y) y)
  change sd R q _ _ ≤ ρ * sd R q _ _ + _
  linarith [hK x, hK y, le_max_left K 0]

/-- If some good gauge on the cover, positive somewhere, is expanded by at least `lam` under
every lift of `f`, then `lam` is at most the spectral radius of any homotopic product of
shears. -/
theorem le_of_expanding {t : A ⊕ B → S ≃ₜ S} (ht : ∀ v, R.IsShear v (t v))
    {w : List (A ⊕ B)} (hw : ∀ v, v ∈ w) {f : S ≃ₜ S} (hfg : Homotopic f (hcomp (w.map t)))
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ1 : 1 < ρ) (hρ : PennerRadius G.inter w ρ)
    (h : ∀ F : C(Cov S, Cov S), Lifts F f → ∃ dx : Gauge (Cov S), GoodGauge dx ∧
      (∀ x y, lam * dx x y ≤ dx (F x) (F y)) ∧ ∃ x y, 0 < dx x y) : lam ≤ ρ := by
  obtain ⟨D, hD, hco, hK⟩ := exists_shearGauge ht hw (by linarith) hρ
  obtain ⟨F, T, hF, hT, hFT⟩ := exists_lifts_homotopic hfg
  obtain ⟨dx, hdx, hexp, x, y, hxy⟩ := h F hF
  obtain ⟨C, hC, hCd⟩ := hco dx hdx
  obtain ⟨K, hK0, hKd⟩ := hK T hT
  obtain ⟨M, hM⟩ := hD.close F.continuous T.continuous (push F) (push_spec hF)
    fun δ u => by rw [hFT, push_spec hT]
  exact le_of_gauges dx D F T (K := max K M) hlam hρ1 (le_max_of_le_left hK0) hC hexp
    (fun x y => by linarith [hKd x y, le_max_left K M])
    (fun x => (hM x).trans (le_max_right _ _)) hCd hxy

end
end Fried.Invariance
