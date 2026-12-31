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

public import Fried.Thurston.Flat

/-! A continuous map of the plane that is locally affine with a fixed derivative off finitely
many lines is locally affine everywhere. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology Metric

/-- The dot product. -/
def dot (n x : Plane) : ℝ := n.1 * x.1 + n.2 * x.2

/-- A line `{x | dot n x = c}`, given by `(n, c)`. -/
abbrev Line := Plane × ℝ

/-- `x` lies on one of the lines. -/
def OnLines (ls : List Line) (x : Plane) : Prop := ∃ l ∈ ls, dot l.1 x = l.2

theorem continuous_dot (n : Plane) : Continuous (dot n) := by unfold dot; fun_prop

theorem dot_add (n x y : Plane) : dot n (x + y) = dot n x + dot n y := by simp [dot]; ring
theorem dot_sub (n x y : Plane) : dot n (x - y) = dot n x - dot n y := by simp [dot]; ring
theorem dot_smul (n : Plane) (t : ℝ) (x : Plane) : dot n (t • x) = t * dot n x := by
  simp [dot]; ring

theorem isClosed_onLines (ls : List Line) : IsClosed {x | OnLines ls x} := by
  induction ls with
  | nil => simp [OnLines]
  | cons l ls ih =>
    have : {x | OnLines (l :: ls) x} = {x | dot l.1 x = l.2} ∪ {x | OnLines ls x} := by
      ext x; simp [OnLines]
    rw [this]
    exact (isClosed_eq (continuous_dot _) continuous_const).union ih

/-- Every nonempty open set has a point off finitely many lines. -/
theorem exists_off_lines (ls : List Line) (hls : ∀ l ∈ ls, l.1 ≠ 0) {U : Set Plane}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, ¬ OnLines ls x := by
  induction ls generalizing U with
  | nil => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by simp [OnLines]⟩
  | cons l ls ih =>
    obtain ⟨x, hx, hoff⟩ := ih (fun l hl => hls l (List.mem_cons_of_mem _ hl)) hU hne
    by_cases h : dot l.1 x = l.2
    · have hn := hls l List.mem_cons_self
      have hpos : 0 < dot l.1 l.1 := by
        by_contra hc
        apply hn
        simp only [dot, not_lt] at hc
        ext <;> simp <;> nlinarith
      have hc : Continuous fun t : ℝ => x + t • l.1 := by fun_prop
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • l.1 ∈ U ∩ {y | ¬ OnLines ls y} := by
        have := hc.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this.eventually ((hU.inter (isClosed_onLines ls).isOpen_compl).mem_nhds ⟨hx, hoff⟩)
      obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      refine ⟨_, ht1, ?_⟩
      rintro ⟨l', hl', e⟩
      rcases List.mem_cons.1 hl' with rfl | hl'
      · rw [dot_add, dot_smul, h] at e
        have := mul_pos (show 0 < t from ht) hpos
        linarith
      · exact ht2 ⟨l', hl', e⟩
    · refine ⟨x, hx, ?_⟩
      rintro ⟨l', hl', e⟩
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact h e
      · exact hoff ⟨l', hl', e⟩

/-- A function locally constant on a preconnected set is constant there. -/
theorem const_of_locConst {X E : Type} [TopologicalSpace X] {h : X → E} {s : Set X}
    (hs : IsPreconnected s) (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, h y = h x) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : h x = h y := by
  have := isPreconnected_iff_preconnectedSpace.1 hs
  have H : IsLocallyConstant fun z : s => h z := (IsLocallyConstant.iff_eventually_eq _).2
    fun z => continuous_subtype_val.continuousAt.eventually (hl z z.2)
  exact H.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- A continuous function that is locally constant off finitely many lines near `p` is
constant near `p`. -/
theorem eventually_const_of_lines (ls : List Line) (hls : ∀ l ∈ ls, l.1 ≠ 0)
    {d : Plane → Plane} {p : Plane} {U : Set Plane} (hU : U ∈ 𝓝 p) (hc : ContinuousOn d U)
    (hl : ∀ x ∈ U, ¬ OnLines ls x → ∀ᶠ y in 𝓝 x, d y = d x) : ∀ᶠ x in 𝓝 p, d x = d p := by
  have hfar : ∀ᶠ x in 𝓝 p, ∀ l ∈ ls, dot l.1 x = l.2 → dot l.1 p = l.2 := by
    refine (List.finite_toSet ls).eventually_all.2 ?_
    intro l _
    by_cases e : dot l.1 p = l.2
    · exact Eventually.of_forall fun _ _ => e
    · filter_upwards [(continuous_dot l.1).continuousAt.eventually_ne e] with x hx h
      exact absurd h hx
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hfar)
  have hBU : ball p ε ⊆ U := fun x hx => (hB hx).1
  have key : ∀ x ∈ ball p ε, ¬ OnLines ls x → d x = d p := by
    intro x hx hoff
    let γ : ℝ → Plane := fun t => p + t • (x - p)
    have hγ : Continuous γ := by fun_prop
    have hγB : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p ε := fun t ht =>
      (convex_ball p ε).add_smul_sub_mem (mem_ball_self hε) hx ht
    have hγoff : ∀ t ∈ Ioc (0 : ℝ) 1, ¬ OnLines ls (γ t) := by
      rintro t ht ⟨l, hl', e⟩
      have e0 := (hB (hγB t (Ioc_subset_Icc_self ht))).2 l hl' e
      simp only [γ, dot_add, dot_smul, dot_sub, e0, add_eq_left, mul_eq_zero] at e
      exact hoff ⟨l, hl', by rcases e with e | e; exacts [absurd e ht.1.ne', by linarith]⟩
    have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    have heq : EqOn (fun t => d (γ t)) (fun _ => d (γ 1)) (Ioc 0 1) := fun t ht =>
      const_of_locConst (h := fun t => d (γ t)) isPreconnected_Ioc (fun s hs =>
        hγ.continuousAt.eventually (hl _ (hBU (hγB s (Ioc_subset_Icc_self hs))) (hγoff s hs)))
        ht h1
    have heq' := heq.of_subset_closure (hc.comp hγ.continuousOn fun t ht => hBU (hγB t ht)) continuousOn_const
      Ioc_subset_Icc_self (by rw [closure_Ioc zero_ne_one])
    have := heq' (left_mem_Icc.2 zero_le_one)
    simpa [γ] using this.symm
  filter_upwards [ball_mem_nhds p hε] with x hx
  by_contra hne
  have hcx : ContinuousAt d x := hc.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hx) hBU)
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 (inter_mem (isOpen_ball.mem_nhds hx)
    (hcx.eventually_ne hne))
  obtain ⟨y, hy, hoff⟩ := exists_off_lines ls hls hVo ⟨x, hxV⟩
  exact (hV hy).2 (key y (hV hy).1 hoff)

/-- A continuous map that is affine with derivative `M` near every point off finitely many
lines is affine near `p`. -/
theorem affNear_of_lines (ls : List Line) (hls : ∀ l ∈ ls, l.1 ≠ 0)
    {g : Plane → Plane} {M : Mat2} {p : Plane} {U : Set Plane} (hU : U ∈ 𝓝 p)
    (hc : ContinuousOn g U) (hl : ∀ x ∈ U, ¬ OnLines ls x → AffineNear g M x) :
    AffineNear g M p := by
  refine ⟨g p - act M p, ?_⟩
  have := eventually_const_of_lines ls hls (d := fun x => g x - act M x) hU
    (hc.sub (continuous_act M).continuousOn) fun x hx hoff => by
      obtain ⟨c, hc⟩ := hl x hx hoff
      filter_upwards [hc] with y hy
      rw [hy, hc.self_of_nhds]; abel
  filter_upwards [this] with x hx
  rw [← hx]; abel

/-- The same, with a finite exceptional set. -/
theorem affNear_of_finite {E : Set Plane} (hE : E.Finite)
    {g : Plane → Plane} {M : Mat2} {p : Plane} {U : Set Plane} (hU : U ∈ 𝓝 p)
    (hc : ContinuousOn g U) (hl : ∀ x ∈ U, x ∉ E → AffineNear g M x) :
    AffineNear g M p := by
  refine affNear_of_lines (hE.toFinset.toList.map fun e => ((1, 0), e.1)) ?_ hU hc
    fun x hx hoff => hl x hx fun hxE => hoff ⟨((1, 0), x.1), ?_, by simp [dot]⟩
  · intro l hl
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hl
    simp
  · exact List.mem_map.2 ⟨x, by simpa using hxE, rfl⟩

end Fried.Thurston
