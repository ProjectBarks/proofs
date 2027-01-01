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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Lift
public import DegreeSixKernel.LatticeDecay.Ei.Nm
public import DegreeSixKernel.LatticeDecay.Ei.Unif
public import DegreeSixKernel.LatticeDecay.Ei.Ry3
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The data for Lemma 11 in the centralizer. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open Classical

variable {Z : Setup} {I : Invol Z} {v : Place}

/-- A global element close to prescribed elements on `V`. -/
theorem exists_nr_approx {K : Type} [Field K] [NumberField K] (V : Finset Place) (hV : V.Nonempty)
    (a : Place → Kˣ) (k : ℕ) : ∃ g : Kˣ, ∀ v ∈ V, a v / g ∈ nrG K (modV {v}) k := by
  obtain ⟨x, hx⟩ := BN.exists_approx (plV K V) (fun w ↦ (a (und w) : K))
    (fun w ↦ vl w ((modV {und w} : ℕ) : K) ^ (k + 1) * vl w (a (und w) : K)) fun w _ ↦
      mul_ne_zero (pow_ne_zero _ (vl_natCast_ne_zero w (modV_ne _))) (vl_ne_zero w (a _).ne_zero)
  have key : ∀ w : Pl K, und w ∈ V → vl w (x / a (und w) - 1) ≤
      vl w ((modV {und w} : ℕ) : K) ^ (k + 1) := fun w hw ↦ by
    have h0 := (a (und w)).ne_zero
    rw [div_sub_one h0, map_div₀, div_le_iff₀ (zero_lt_iff.2 (vl_ne_zero w h0))]
    exact (hx w (mem_plV.2 hw)).le
  have hnr : ∀ v ∈ V, Nr (modV {v}) (k + 1) (x / a v) := fun v hv w hw ↦ by
    obtain rfl := abv_one'.1 hw
    exact key w hv
  obtain ⟨v₀, hv₀⟩ := hV
  obtain ⟨w₀, hw₀⟩ := exists_und K v₀
  have hx0 : x ≠ 0 := left_ne_zero_of_mul (b := (a v₀ : K)⁻¹) (by
    rw [← div_eq_mul_inv]; exact nr_ne_zero (hnr v₀ hv₀) k.succ_ne_zero ⟨w₀, abv_one'.2 hw₀⟩)
  refine ⟨Units.mk0 x hx0, fun v hv ↦ ?_⟩
  change Nr _ _ ((a v / Units.mk0 x hx0 : Kˣ) : K)
  rw [Units.val_div_eq_div_val, Units.val_mk0, ← inv_div]
  exact (hnr v hv).inv k.succ_ne_zero

/-- The support of a family in the places of `K`. -/
def suppK (K : Type) [Field K] [NumberField K] (f : Place → Kˣ) : Finset (Pl K) :=
  if h : (Function.mulSupport f).Finite then plV K h.toFinset else ∅

theorem cmp_suppK {K : Type} [Field K] [NumberField K] {f : Place → Kˣ}
    (h : (Function.mulSupport f).Finite) (w : Pl K) : Ry.cmp (suppK K f) (fun w ↦ f (und w)) w =
      f (und w) := by
  unfold Ry.cmp; split_ifs with hw
  · rfl
  · rw [suppK, dif_pos h, mem_plV, Set.Finite.mem_toFinset, Function.mem_mulSupport,
      not_not] at hw
    exact hw.symm

theorem not_abv_suppK {K : Type} [Field K] [NumberField K] {V : Finset Place} {f : Place → Kˣ}
    (h : ∀ v ∈ V, f v = 1) : ∀ w ∈ suppK K f, ¬ Abv (modV V) w := fun w hw hw' ↦ by
  unfold suppK at hw; split_ifs at hw with hf
  · exact hf.mem_toFinset.1 (mem_plV.1 hw) (h _ (abv_modV'.1 hw'))
  · simp at hw

namespace Cen
variable (E : Cen I)

/-- Conjugation on `Fˣ`. -/
def σU : E.Fˣ →* E.Fˣ := Units.map E.cjF.toRingHom.toMonoidHom

@[simp] theorem val_σU (c : E.Fˣ) : (E.σU c : E.F) = E.cjF c := rfl

@[simp] theorem val_quo (c : E.Fˣ) : (CG.quo E.σU c : E.F) = c / E.cjF c := by
  rw [CG.quo_apply, Units.val_div_eq_div_val, val_σU]

/-- Good auxiliary primes. -/
def Gd (V : Finset Place) (v : Place) : Prop := ∃ w : Pl E.F, w ∈ Ry.good V ∧ und w = v

/-- The integer `t` with `π = t + √r`. -/
def tA (v : Place) : ℤ := if h : ∃ t : ℤ, ((v.prime : ℤ) ∣ t ^ 2 - I.r ∧
    ¬ (v.prime : ℤ) ^ 2 ∣ t ^ 2 - I.r ∧ Nonempty (E.Gen v (t + E.ω))) then h.choose else 0

/-- The default uniformizer. -/
def πA (v : Place) : E.Fˣ := toU (E.tA v + E.ω)

variable {E} {V : Finset Place} {k : ℕ}

theorem mem_nrG {m : ℕ} {c : E.Fˣ} : c ∈ nrG E.F m k ↔ Nr m (k + 1) (c : E.F) := Iff.rfl

namespace Base
variable (B : E.Base) (hB : B.S.V ⊆ V)
include hB

theorem tA_spec (h : E.Gd V v) : (v.prime : ℤ) ∣ E.tA v ^ 2 - I.r ∧
    ¬ (v.prime : ℤ) ^ 2 ∣ E.tA v ^ 2 - I.r ∧ Nonempty (E.Gen v (E.tA v + E.ω)) := by
  obtain ⟨w, hw, rfl⟩ := h
  have := Ry.unr_of_good hw
  obtain ⟨h7, hr⟩ := B.big _ fun h' ↦ hw.2.2 (hB h')
  have := E.exists_gen hw.1 h7 hr
  rw [tA, dif_pos this]; exact this.choose_spec

theorem genA (h : E.Gd V v) : Nonempty (E.Gen v (E.πA v)) := by
  obtain ⟨-, -, ⟨g⟩⟩ := B.tA_spec hB h
  rw [πA, val_toU g.ne]; exact ⟨g⟩

/-- The data for Lemma 11. -/
theorem exists_ext (k : ℕ) : ∃ X : (E.cg V k).Ext, X.σ = E.σU ∧ X.Good = E.Gd V ∧
    X.π₀ = E.πA := by
  obtain ⟨k₁, h₁⟩ := B.exists_deep1 hB k
  obtain ⟨k₂, h₂⟩ := B.mem_Nu_of_deep hB k
  obtain ⟨R⟩ := Ry.nonempty_ray (L := E.F) (modV_ne V) (k₂ + 1)
  obtain ⟨P, hP, hgen⟩ := R.gen' (modV_ne V) V
  have hV : V.Nonempty := B.S.ne.mono hB
  have out : ∀ (f : Place → E.Fˣ), (E.cg V k).Off f → ∀ (α : E.Fˣ) (v : Place), v ∉ V →
      (∀ w : Pl E.F, und w = v → vl w ((α : E.F) *
        (Ry.cmp (suppK E.F f) (fun w ↦ f (und w)) w : E.F)) = 1) → α * f v ∈ (E.cg V k).W v :=
    fun f hf α v hv h ↦ (mem_W_out hv).2 fun w hw ↦ by
      have := h w hw
      rwa [cmp_suppK hf.1, hw, ← Units.val_mul] at this
  have nab : ∀ (w : Pl E.F) (v : Place), und w = v → v ∉ V → ¬ Abv (modV V) w :=
    fun w v hw hv h ↦ hv (hw ▸ abv_modV'.1 h)
  refine ⟨{
    fin := fin_W
    σ := E.σU
    σσ := fun c ↦ Units.ext (E.cjF_cjF c)
    σG := fun c hc ↦ ?_
    σW := fun v hv c hc ↦ (mem_W_out hv).2 (E.un1_cjF ((mem_W_out hv).1 hc))
    cube := fun c ↦ ⟨Units.mk0 (algebraMap E.F E.A c) ((map_ne_zero _).2 c.ne_zero), Units.ext (by rw [Units.val_pow_eq_pow_val]; exact E.N_alg c)⟩
    D := nrG E.F (modV V) k₂
    DG := fun c hc ↦ (h₂ c hc).1
    σD := fun c hc ↦ E.nr_cjF hc
    DW := fun c hc ↦ (h₂ c hc).2
    D₁ := fun v ↦ nrG E.F (modV {v}) k₁
    σD₁ := fun v c hc ↦ E.nr_cjF hc
    D₁W := fun v hv c hc hG ↦ h₁ v hv c hG hc
    near := fun f hf ↦ ?_
    near3 := fun f hf hn ↦ ?_
    Good := E.Gd V
    good := fun p ⟨w, hw, e⟩ ↦ e ▸ hw.2.2
    app := fun A f hf ↦ ?_
    A₀ := P.image und
    A₀_good := fun p hp ↦ let ⟨w, hw, e⟩ := Finset.mem_image.1 hp; ⟨w, (hP w hw).1, e⟩
    gen := fun f hf ↦ ?_
    R := R.G
    r := fun f ↦ R.cl (suppK E.F f) fun w ↦ f (und w)
    rel := fun f f' hf hf' e ↦ ?_
    π₀ := E.πA
    loc := fun p hp c ↦ ?_
    loc' := fun p hp c ↦ ?_ }, rfl, rfl, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := E.mem_range_Nu.1 hc
    obtain ⟨y, hy⟩ := E.exists_N_cjF x
    have hy0 : y ≠ 0 := E.ne_of_N (hy ▸ E.cjF_ne (E.N_ne hx))
    exact E.mem_range_Nu.2 ⟨y, hy0, Units.ext (by rw [val_nu hy0, val_σU, val_nu hx, hy])⟩
  · have hx : ∀ v, ∃ x : E.A, x ≠ 0 ∧ (v ∈ V → E.nu x = f v) := fun v ↦ by
      by_cases hv : v ∈ V
      · exact (E.mem_range_Nu.1 (hf.ok v hv)).imp fun x h ↦ ⟨h.1, fun _ ↦ h.2⟩
      · exact ⟨1, one_ne_zero, fun h ↦ absurd h hv⟩
    choose x hx hxf using hx
    obtain ⟨y, hy, hyx⟩ := E.exists_approxN V x (fun v _ ↦ hx v) k₁
    refine ⟨E.nu y, nu_mem hy, fun v hv ↦ ?_⟩
    rw [mem_nrG, Units.val_div_eq_div_val, ← hxf v hv, val_nu (hx v), val_nu hy, ← inv_div]
    exact ((hyx v hv).2).inv k₁.succ_ne_zero
  · have hx : ∀ v, ∃ x : E.Fˣ, v ∈ V → CG.quo E.σU x = f v := fun v ↦ by
      by_cases hv : v ∈ V
      · obtain ⟨x, hx, e⟩ := E.exists_h90 (d := f v) (by
          rw [← val_σU, ← Units.val_mul, hn v hv, Units.val_one])
        exact ⟨Units.mk0 x hx, fun _ ↦ Units.ext (by rw [val_quo]; exact e)⟩
      · exact ⟨1, fun h ↦ absurd h hv⟩
    choose x hx using hx
    obtain ⟨g, hg⟩ := exists_nr_approx V hV x k₁
    exact ⟨g, fun v hv ↦ by
      rw [← hx v hv, ← map_div]; exact CG.quo_mem (fun c hc ↦ E.nr_cjF hc) (hg v hv)⟩
  · obtain ⟨α, hα, h⟩ := R.approx (modV_ne V) (V ∪ A) (not_abv_suppK hf.2) fun w ↦ f (und w)
    refine ⟨α, hα, fun v hv hg ↦ out f hf α v hv fun w hw ↦ h w (nab w v hw hv) fun hw' ↦ ?_⟩
    subst hw
    exact hg ⟨⟨w, ⟨hw'.1, hw'.2.1, hv⟩, rfl⟩, fun hA ↦ hw'.2.2 (Finset.mem_union_right _ hA)⟩
  · obtain ⟨α, hα, h⟩ := hgen _ (fun w ↦ f (und w)) (not_abv_suppK hf.2)
    exact ⟨α, hα, fun v hv hA ↦ out f hf α v hv fun w hw ↦ h w (nab w v hw hv) fun hwP ↦
      hA (hw ▸ Finset.mem_image_of_mem _ hwP)⟩
  · obtain ⟨α, hα, h⟩ := R.rel (modV_ne V) (not_abv_suppK hf.2) (not_abv_suppK hf'.2) e
    refine ⟨α, hα, fun v hv ↦ (mem_W_out hv).2 fun w hw ↦ ?_⟩
    have := h w (nab w v hw hv)
    rwa [cmp_suppK hf.1, cmp_suppK hf'.1, hw, ← Units.val_mul] at this
  · obtain ⟨g⟩ := B.genA hB hp
    obtain ⟨i, j, h⟩ := g.loc c.ne_zero
    refine ⟨i, j, (mem_W_out fun hv ↦ ?_).2 (by simpa using h)⟩
    obtain ⟨w, hw, rfl⟩ := hp; exact hw.2.2 hv
  · obtain ⟨g⟩ := B.genA hB hp
    obtain ⟨i, h⟩ := g.loc' c.ne_zero
    refine ⟨i, (mem_W_out fun hv ↦ ?_).2 (by simpa using h)⟩
    obtain ⟨w, hw, rfl⟩ := hp; exact hw.2.2 hv

end Base
end Cen

end

end LatticeDecay.Ei
end
