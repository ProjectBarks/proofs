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

public import Fried.Thurston.ConeChart

/-! The translation structure of shaped cells. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology

noncomputable section

variable {A B Q : Type} {G : Gluing A B Q} {S : Surface}

theorem half_open : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSq := by
  constructor <;> constructor <;> norm_num

namespace Geom
variable (Γ : Geom G) (R : Realization G S)

theorem oriented : S.PositiveAt (Γ.chart R G.nonempty.some 0).symm
    (Γ.chart R G.nonempty.some 0).target (Γ.co G.nonempty.some (1 / 2, 1 / 2)) := by
  set q := G.nonempty.some
  set p : Plane := (1 / 2, 1 / 2)
  obtain ⟨e, he, hpe, hor⟩ := R.oriented q
  let N := frm (Γ.ex q) (Γ.ey q)
  have hN : 0 < N.det := by rw [det_frm]; exact Γ.pos q
  have hact : act N = Γ.co q := funext (act_frm _ _)
  have hinv : act N⁻¹ = Γ.inv q := funext fun w =>
    Γ.co_inj q (by rw [← hact, act_act_inv hN.ne', hact, Γ.co_inv])
  let U : Set Plane := {z | z ∈ openSq ∧ R.cell q z ∈ e.source}
  have hU : U ∈ 𝓝 p := by
    filter_upwards [isOpen_openSq'.mem_nhds half_open, cl'_eventually R q half_open,
      (continuous_cl' R q).continuousAt.eventually (show e.source ∈ 𝓝 (cl' R q p) by
          rw [cl'_eq R q (openSq_sub half_open)]; exact e.open_source.mem_nhds hpe)]
      with z h1 h2 h3
    exact ⟨h1, h2 ▸ h3⟩
  have E : LocEmb (fun z => e (R.cell q z)) U := by
    refine ⟨e.continuousOn.comp ((R.continuousOn q).mono fun z hz => openSq_sub hz.1)
      fun z hz => hz.2, fun z hz z' hz' h => ?_⟩
    exact (cell_eq_open R hz.1 (openSq_sub hz'.1) (e.injOn hz.2 hz'.2 h)).2
  have h0 : act N⁻¹ (Γ.co q p) = p := by rw [hinv, Γ.inv_co]
  have hV : act N⁻¹ ⁻¹' U ∈ 𝓝 (Γ.co q p) :=
    (continuous_act _).continuousAt.preimage_mem_nhds (by rwa [h0])
  have hd := LocDeg.comp (locEmb_act (det_inv_pos hN).ne' _) E (locDeg_act (det_inv_pos hN) hV)
    (by rw [h0]; exact locDeg_of_orient hor) hV
  rw [one_mul] at hd
  have E' : LocEmb (fun w => e (R.cell q (act N⁻¹ w))) (act N⁻¹ ⁻¹' U) :=
    ⟨E.cont.comp (continuous_act _).continuousOn fun _ h => h,
      fun x hx y hy h => (locEmb_act (det_inv_pos hN).ne' univ).inj trivial trivial (E.inj hx hy h)⟩
  have heq : ∀ w ∈ act N⁻¹ ⁻¹' U, (Γ.chart R q 0).symm w = R.cell q (act N⁻¹ w) := fun w hw => by
    have := Γ.chart_symm_zero R q hw.1
    rwa [← hact, act_act_inv hN.ne'] at this
  have htgt : ∀ w ∈ act N⁻¹ ⁻¹' U, w ∈ (Γ.chart R q 0).target := fun w hw => by
    have := (Γ.chart R q 0).map_source (Γ.cell_mem_chart R q hw.1)
    rwa [Γ.chart_cell R q hw.1, ← hact, act_act_inv hN.ne'] at this
  refine ⟨e, he, by rw [Γ.chart_symm_zero R q half_open]; exact hpe, ?_⟩
  refine ((hd.congr E' (h := fun w => e ((Γ.chart R q 0).symm w)) ?_).mono ?_).orient
  · filter_upwards [hV] with w hw; rw [heq w hw]
  · exact fun w hw => ⟨htgt w hw, by rw [heq w hw]; exact hw.2⟩

/-- The flat structure of the shaped cells. -/
def flat : FlatStructure S where
  sing := verts R
  sing_finite := verts_finite R
  atlas := Γ.atlas R
  atlas_sub := by rintro _ ⟨q, i, rfl⟩ x hx; exact Γ.not_mem_verts R hx
  atlas_cover x hx := by
    obtain ⟨q, i, h⟩ := Γ.exists_chart R hx; exact ⟨_, ⟨q, i, rfl⟩, h⟩
  atlas_compat := by
    rintro _ ⟨q, i, rfl⟩ _ ⟨r, j, rfl⟩ x hx; exact Or.inl (chartAff_compat hx)
  cone := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨_, by have := Γ.turns_pos q; omega, Γ.isConePoint R q⟩
  oriented := by
    refine ⟨_, ⟨G.nonempty.some, 0, rfl⟩, Γ.co G.nonempty.some (1 / 2, 1 / 2), ?_, Γ.oriented R⟩
    rw [← Γ.chart_cell R _ half_open]
    exact (Γ.chart R _ 0).map_source (Γ.cell_mem_chart R _ half_open)

theorem isTranslation : (Γ.flat R).IsTranslation := by
  rintro _ ⟨q, i, rfl⟩ _ ⟨r, j, rfl⟩ x hx; exact chartAff_compat hx

end Geom

variable {R : Realization G S} {Γ Δ : Geom G} {f : S ≃ₜ S} {M : Mat2}

theorem ChartAff.isAffine (h : ChartAff R Γ Γ f M) : (Γ.flat R).IsAffine f M := by
  intro x hx hfx
  obtain ⟨q, i, h1⟩ := Γ.exists_chart R hx
  obtain ⟨r, j, h2⟩ := Γ.exists_chart R hfx
  exact ⟨_, ⟨q, i, rfl⟩, _, ⟨r, j, rfl⟩, h1, h2, Or.inl (h q i r j x h1 h2)⟩

/-- `f` is affine with derivative `M` from the cells shaped by `σ` to those shaped by `σ'`. -/
def IsAffineBetween (R : Realization G S) (σ σ' : Gluing.Shape A B) (f : S ≃ₜ S) (M : Mat2) :
    Prop :=
  ∀ (q q' : Q) (p r : Plane), p ∈ openSq → r ∈ openSq → f (R.cell q p) = R.cell q' r →
    ∃ t : Plane, ∀ᶠ p' in 𝓝 p, ∃ r' ∈ openSq, f (R.cell q p') = R.cell q' r' ∧
      G.coord σ' q' r' = act M (G.coord σ q p') + t

theorem isAffineBetween_of {σ : Gluing.Shape A B} (h : R.IsAffineOn σ f M) : IsAffineBetween R σ σ f M :=
  fun q q' p r hp hr e => let ⟨t, _, ht⟩ := h q q' p hp r hr e; ⟨t, ht⟩

theorem cellAff_of {σ σ' : Gluing.Shape A B} {hσ : Gluing.Shape.Valid G σ}
    {hσ' : Gluing.Shape.Valid G σ'} {L L' K : Mat2} {hL : 0 < L.det} {hK : 0 < K.det}
    (hLL : L' * L = 1) (h : IsAffineBetween R σ σ' f M) :
    CellAff R (Geom.of σ hσ L hL) (Geom.of σ' hσ' K hK) f (K * M * L') := by
  intro q q' p r hp hr e
  obtain ⟨t, ht⟩ := h q q' p r hp hr e
  refine ⟨act K t, ht.mono ?_⟩
  rintro p' ⟨r', hr', e', c'⟩
  refine ⟨r', hr', e', ?_⟩
  rw [Geom.co, Geom.co, Geom.of_coord, Geom.of_coord, c', act_add, ← act_mul (K * M * L'),
    mul_assoc, hLL, mul_one, act_mul]

theorem isFlatOf {σ : Gluing.Shape A B} (hσ : Gluing.Shape.Valid G σ) {L : Mat2}
    (hL : 0 < L.det) : R.IsFlatOf σ L ((Geom.of σ hσ L hL).flat R) := by
  refine ⟨(verts_eq R).le, fun q p hp => ⟨_, ⟨q, 0, rfl⟩, Geom.cell_mem_chart _ R q hp, 0, ?_⟩⟩
  filter_upwards [isOpen_openSq'.mem_nhds hp] with p' h
  rw [Geom.chart_cell _ R q h, Geom.co, Geom.of_coord, add_zero]

/-- The flat structure of a valid shape. -/
def flatOf (R : Realization G S) (σ : Gluing.Shape A B) (hσ : Gluing.Shape.Valid G σ) :
    FlatStructure S := (Geom.of σ hσ 1 (by simp)).flat R

theorem flatOf_spec (R : Realization G S) (σ : Gluing.Shape A B) (hσ : Gluing.Shape.Valid G σ) :
    (flatOf R σ hσ).IsTranslation ∧ R.IsFlatOf σ 1 (flatOf R σ hσ) :=
  ⟨Geom.isTranslation _ R, isFlatOf hσ _⟩

/-- Two-shape form: a map cellwise affine from `σ` to `σ'` is affine between their flat
structures. -/
theorem IsAffineBetween.flatOf {σ σ' : Gluing.Shape A B} (hσ : Gluing.Shape.Valid G σ)
    (hσ' : Gluing.Shape.Valid G σ') (h : IsAffineBetween R σ σ' f M) {x : S}
    (hx : x ∉ (flatOf R σ hσ).sing) (hfx : f x ∉ (Thurston.flatOf R σ' hσ').sing) :
    ∃ c ∈ (Thurston.flatOf R σ hσ).atlas, ∃ c' ∈ (Thurston.flatOf R σ' hσ').atlas,
      x ∈ c.source ∧ f x ∈ c'.source ∧ AffineNear (fun p => c' (f (c.symm p))) M (c x) := by
  have H := (cellAff_of (hσ := hσ) (hσ' := hσ') (hL := by simp) (hK := by simp)
    (L := 1) (K := 1) (one_mul 1) h).chartAff
  rw [one_mul, mul_one] at H
  obtain ⟨q, i, h1⟩ := (Geom.of σ hσ 1 (by simp)).exists_chart R hx
  obtain ⟨r, j, h2⟩ := (Geom.of σ' hσ' 1 (by simp)).exists_chart R hfx
  exact ⟨_, ⟨q, i, rfl⟩, _, ⟨r, j, rfl⟩, h1, h2, H q i r j x h1 h2⟩

/-- Shaped cells carry a translation structure in which cellwise affine maps are affine. -/
theorem cellFlat : Contract.CellFlat := by
  intro A B Q G S R σ L L' hσ hL hLL
  exact ⟨(Geom.of σ hσ L hL).flat R, Geom.isTranslation _ R, isFlatOf hσ hL,
    fun f M h => (cellAff_of (mul_eq_one_comm.1 hLL) (isAffineBetween_of h)).chartAff.isAffine⟩

end
end Fried.Thurston
