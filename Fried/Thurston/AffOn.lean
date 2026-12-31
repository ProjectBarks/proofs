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

public import Fried.Thurston.Charts

/-! Cellwise affine maps are affine in the flat charts. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology
open Fried.Surface (Space)

noncomputable section

variable {A B Q : Type} {G : Gluing A B Q} {S : Surface}

/-- `f` is affine with derivative `M` from the cells of `Γ` to those of `Δ`, wherever source
and image are interior. -/
def CellAff (R : Realization G S) (Γ Δ : Geom G) (f : S ≃ₜ S) (M : Mat2) : Prop :=
  ∀ (q q' : Q) (p r : Plane), p ∈ openSq → r ∈ openSq → f (R.cell q p) = R.cell q' r →
    ∃ t : Plane, ∀ᶠ p' in 𝓝 p, ∃ r' ∈ openSq, f (R.cell q p') = R.cell q' r' ∧
      Δ.co q' r' = act M (Γ.co q p') + t

/-- `f` is affine with derivative `M` from the charts of `Γ` to those of `Δ`. -/
def ChartAff (R : Realization G S) (Γ Δ : Geom G) (f : S ≃ₜ S) (M : Mat2) : Prop :=
  ∀ q i q' i' x, x ∈ (Γ.chart R q i).source → f x ∈ (Δ.chart R q' i').source →
    AffineNear (fun w => Δ.chart R q' i' (f ((Γ.chart R q i).symm w))) M (Γ.chart R q i x)

variable {R : Realization G S} {Γ Δ : Geom G} {f : S ≃ₜ S} {M : Mat2}

theorem exists_good (R : Realization G S) (f : S ≃ₜ S) :
    ∃ q q' p r, p ∈ openSq ∧ r ∈ openSq ∧ f (R.cell q p) = R.cell q' r := by
  obtain ⟨x, hx⟩ := ((dense_inner R).inter_of_isOpen_left
    (f.symm.surjective.denseRange.dense_image f.symm.continuous (dense_inner R))
    (isOpen_inner R)).nonempty
  obtain ⟨q, p, hp, rfl⟩ := mem_iUnion.1 hx.1
  obtain ⟨y, hy, e⟩ := hx.2
  obtain ⟨q', r, hr, rfl⟩ := mem_iUnion.1 hy
  exact ⟨q, q', p, r, hp, hr, by rw [← e]; simp⟩

theorem det_ne_of_inj {M : Mat2} {p : Plane} {U : Set Plane} (hU : U ∈ 𝓝 p)
    (h : ∀ p' ∈ U, act M p' = act M p → p' = p) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ : ∃ v : Plane, v ≠ 0 ∧ act M v = 0 := by
    rw [det_mat2] at h0
    by_cases h1 : M 0 0 = 0 ∧ M 0 1 = 0
    · by_cases h2 : M 1 0 = 0 ∧ M 1 1 = 0
      · exact ⟨(1, 0), by simp, by simp [act, h1, h2]⟩
      · refine ⟨(M 1 1, -M 1 0), fun e => h2 ?_, ?_⟩
        · simp at e; exact ⟨e.2, e.1⟩
        · ext <;> simp [act, h1]; ring
    · refine ⟨(M 0 1, -M 0 0), fun e => h1 ?_, ?_⟩
      · simp at e; exact ⟨e.2, e.1⟩
      · ext <;> simp [act]
        · ring
        · linarith
  have hc : Continuous fun t : ℝ => p + t • v := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ U := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.eventually hU
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have := h _ ht (by rw [act_add, act_smul, hMv]; simp)
  exact hv ((smul_eq_zero.1 (by simpa using this)).resolve_left (ne_of_gt ht0))

theorem CellAff.det_ne (h : CellAff R Γ Δ f M) : M.det ≠ 0 := by
  obtain ⟨q, q', p, r, hp, hr, e⟩ := exists_good R f
  obtain ⟨t, ht⟩ := h q q' p r hp hr e
  obtain ⟨r0, hr0, e0, c0⟩ := ht.self_of_nhds
  refine det_ne_of_inj (p := Γ.co q p) (U := Γ.inv q ⁻¹' {p' | p' ∈ openSq ∧ ∃ r' ∈ openSq,
    f (R.cell q p') = R.cell q' r' ∧ Δ.co q' r' = act M (Γ.co q p') + t}) ?_ ?_
  · have := (Γ.continuous_inv q).tendsto (Γ.co q p)
    rw [Γ.inv_co] at this
    exact this.eventually ((isOpen_openSq'.eventually_mem hp).and ht)
  · rintro w ⟨h1, r', h2, e', c'⟩ hw
    rw [Γ.co_inv, hw, ← c0] at c'
    obtain rfl := Δ.co_inj q' c'
    have := (cell_eq_open R h1 (openSq_sub hp) (f.injective (e'.trans e0.symm))).2
    rw [← this, Γ.co_inv]

theorem CellAff.id (R : Realization G S) (Γ : Geom G) : CellAff R Γ Γ (Homeomorph.refl S) 1 := by
  intro q q' p r hp hr e
  obtain ⟨rfl, rfl⟩ := cell_eq_open R hp (openSq_sub hr) e
  exact ⟨0, (isOpen_openSq'.eventually_mem hp).mono fun p' h => ⟨p', h, rfl, by simp⟩⟩

/-- The domain of a transition. -/
def dom (c c' : Chart S) (f : S ≃ₜ S) : Set Plane := {w | w ∈ c.target ∧ f (c.symm w) ∈ c'.source}

theorem isOpen_dom (c c' : Chart S) (f : S ≃ₜ S) : IsOpen (dom c c' f) :=
  c.isOpen_inter_preimage_symm (c'.open_source.preimage f.continuous)

theorem continuousOn_dom (c c' : Chart S) (f : S ≃ₜ S) :
    ContinuousOn (fun w => c' (f (c.symm w))) (dom c c' f) :=
  c'.continuousOn.comp (f.continuous.comp_continuousOn (c.continuousOn_symm.mono fun _ h => h.1))
    fun _ h => h.2

theorem dom_mem_nhds {c c' : Chart S} {f : S ≃ₜ S} {x : S} (hx : x ∈ c.source)
    (hfx : f x ∈ c'.source) : dom c c' f ∈ 𝓝 (c x) :=
  (isOpen_dom c c' f).mem_nhds ⟨c.map_source hx, by rwa [c.left_inv hx]⟩

/-- First step: from the interior of one cell into a chart of the target. -/
theorem CellAff.step (h : CellAff R Γ Δ f M) {q q' : Q} {i' : Fin 3} {p : Plane}
    (hp : p ∈ openSq) (hfp : f (R.cell q p) ∈ (Δ.chart R q' i').source) :
    AffineNear (fun w => Δ.chart R q' i' (f ((Γ.chart R q 0).symm w))) M (Γ.co q p) := by
  have hM := h.det_ne
  set c := Γ.chart R q 0
  set c' := Δ.chart R q' i'
  have hx : R.cell q p ∈ c.source := Γ.cell_mem_chart R q hp
  have hU := dom_mem_nhds hx hfp
  rw [Γ.chart_cell R q hp] at hU
  have hV : dom c' c f.symm ∈ 𝓝 (c' (f (R.cell q p))) :=
    dom_mem_nhds hfp (by rwa [Homeomorph.symm_apply_apply])
  -- backwards, across the edges of the target
  obtain ⟨d, hd⟩ : AffineNear (fun v => c (f.symm (c'.symm v))) M⁻¹ (c' (f (R.cell q p))) := by
    refine affNear_of_lines (Δ.lines q') (Δ.lines_ne q') hV (continuousOn_dom _ _ _) ?_
    rintro v ⟨hv, hfv⟩ hoff
    obtain ⟨r', z', hz', e'⟩ := Δ.inner_of_off R hv hoff
    obtain ⟨t', rfl, hn⟩ := Δ.chart_symm_near R hv hz' e'
    rw [e'] at hfv
    -- locate the source point
    have hsrc : ∃ z ∈ openSq, R.cell q z = f.symm (R.cell r' z') := by
      obtain ⟨w, hw, e⟩ := (Γ.mem_source R).1 hfv
      change w ∈ Space.winU 0 at hw
      rw [Space.winU_zero] at hw
      refine ⟨w, hw, ?_⟩
      change Space.dev G q w = _ at e
      rw [← bridge_pt R q (openSq_sub hw), ← Space.dev_self q (openSq_sub hw), e]
      simp
    obtain ⟨z, hz, ez⟩ := hsrc
    have ef : f (R.cell q z) = R.cell r' z' := by rw [ez]; simp
    obtain ⟨t, ht⟩ := h q r' z z' hz hz' ef
    -- transport the neighborhood to the target
    let back : Plane → Plane := fun v => Γ.inv q (act M⁻¹ (v - t' - t))
    have hback : Continuous back := (Γ.continuous_inv q).comp
      ((continuous_act _).comp (by fun_prop))
    have hb0 : back (Δ.co r' z' + t') = z := by
      obtain ⟨z0, hz0, e0, c0⟩ := ht.self_of_nhds
      obtain ⟨-, rfl⟩ := cell_eq_open R hz' (openSq_sub hz0) (ef.symm.trans e0)
      simp [back, c0, act_inv_act hM]
    have htb := hback.tendsto (Δ.co r' z' + t')
    rw [hb0] at htb
    refine ⟨act M⁻¹ (-t' - t), ?_⟩
    filter_upwards [hn, htb.eventually ht, htb.eventually (isOpen_openSq'.mem_nhds hz)]
      with v ⟨_, ev⟩ ⟨z1, _, e1, c1⟩ hv1
    have : z1 = Δ.inv r' (v - t') := by
      apply Δ.co_inj r'
      rw [c1, Δ.co_inv]
      simp only [back, Γ.co_inv, act_act_inv hM]; abel
    rw [ev, ← this, ← e1, Homeomorph.symm_apply_apply, Γ.chart_cell R q hv1]
    simp only [back, Γ.co_inv, ← act_add]
    congr 1; abel
  -- invert
  have h0 : c' (f (c.symm (Γ.co q p))) = c' (f (R.cell q p)) := by
    rw [Γ.chart_symm_zero R q hp]
  have hcont : ContinuousAt (fun w => c' (f (c.symm w))) (Γ.co q p) :=
    (continuousOn_dom c c' f).continuousAt hU
  rw [← h0] at hd
  refine ⟨-act M d, ?_⟩
  filter_upwards [hU, hcont.eventually hd] with w hw e
  rw [c'.left_inv hw.2, Homeomorph.symm_apply_apply, c.right_inv hw.1] at e
  conv_rhs => rw [e]
  rw [act_add, act_act_inv hM]; abel

theorem CellAff.chartAff (h : CellAff R Γ Δ f M) : ChartAff R Γ Δ f M := by
  intro q i q' i' x hx hfx
  refine affNear_of_lines (Γ.lines q) (Γ.lines_ne q) (dom_mem_nhds hx hfx)
    (continuousOn_dom _ _ _) ?_
  rintro w ⟨hw, hfw⟩ hoff
  obtain ⟨r, z, hz, e⟩ := Γ.inner_of_off R hw hoff
  obtain ⟨t, rfl, hn⟩ := Γ.chart_symm_near R hw hz e
  rw [e] at hfw
  obtain ⟨d, hd⟩ := h.step hz hfw
  have hc : Continuous fun w : Plane => w - t := by fun_prop
  have ht := hc.tendsto (Γ.co r z + t)
  simp only [add_sub_cancel_right] at ht
  refine ⟨d - act M t, ?_⟩
  filter_upwards [hn, ht.eventually hd] with w ⟨h1, e1⟩ h2
  have := Γ.chart_symm_zero R r h1
  rw [Γ.co_inv] at this
  rw [this] at h2
  rw [e1, h2, act_sub]; abel

theorem chartAff_compat {q q' : Q} {i i' : Fin 3} {x : S}
    (hx : x ∈ (Γ.chart R q i).source ∩ (Γ.chart R q' i').source) :
    AffineNear (fun w => Γ.chart R q' i' ((Γ.chart R q i).symm w)) 1 (Γ.chart R q i x) :=
  (CellAff.id R Γ).chartAff q i q' i' x hx.1 hx.2

theorem chartAff_refl (R : Realization G S) (Γ : Geom G) :
    ChartAff R Γ Γ (Homeomorph.refl S) 1 := (CellAff.id R Γ).chartAff

/-- Composition of maps affine in the charts. -/
theorem ChartAff.trans {Θ : Geom G} {g : S ≃ₜ S} {N : Mat2} (h : ChartAff R Γ Δ f M)
    (h' : ChartAff R Δ Θ g N) : ChartAff R Γ Θ (f.trans g) (N * M) := by
  intro q i q' i' x hx hgx
  set c := Γ.chart R q i
  refine affNear_of_finite (E := c '' ((f ⁻¹' verts R) ∩ c.source))
    (((verts_finite R).preimage f.injective.injOn).inter_of_left _ |>.image _)
    (dom_mem_nhds hx hgx) (continuousOn_dom _ _ _) ?_
  rintro w ⟨hw, hgw⟩ hoff
  have hfw : f (c.symm w) ∉ verts R := fun hv => hoff ⟨_, ⟨hv, c.map_target hw⟩, c.right_inv hw⟩
  obtain ⟨r, j, hr⟩ := Δ.exists_chart R hfw
  have a1 := h q i r j _ (c.map_target hw) hr
  rw [c.right_inv hw] at a1
  have a2 := h' r j q' i' _ hr hgw
  refine affNear_congr (affNear_comp a2 a1) ?_
  filter_upwards [(isOpen_dom c (Δ.chart R r j) f).mem_nhds ⟨hw, hr⟩] with w' hw'
  rw [(Δ.chart R r j).left_inv hw'.2]; rfl

end
end Fried.Thurston
