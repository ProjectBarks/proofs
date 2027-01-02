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

public import ThinPart.Shared.Split

@[expose] public section

set_option linter.all false

/-!
# Covolume lower bound from separated translates

If `y : ι → G` is a finite family such that every point `y a` has at most `m` translates
`δ • y b` with `δ ∈ Δ` at distance at most `2`, then `[Δ : Γ] |ι| ≤ C m vol(Γ\G)`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.deprecated false

namespace Shared.Tor

open MeasureTheory ThinPart Real OrbitGeom Finset
open scoped ENNReal Pointwise

noncomputable section

variable {A : Amb} {P : Arith A}

/-- Summing the measures of a finite family of sets with bounded overlap in the quotient. -/
theorem sum_measure_le {ι : Type} [Fintype ι] (Y : ι → Set A.G) (hY : ∀ i, MeasurableSet (Y i))
    {m : ℝ} (hm : ∀ (x : A.G) (F : Finset (P.Γ × ι)),
      (∀ p ∈ F, (p.1 : A.G)⁻¹ * x ∈ Y p.2) → (F.card : ℝ) ≤ m) :
    ∑ i, A.μ (Y i) ≤ ENNReal.ofReal m * P.vol := by
  classical
  have := A.haar.1
  have := GapTheory.countable_lat P.toLat
  have hmeas : ∀ p : P.Γ × ι, MeasurableSet (p.1 • Y p.2) := fun p => (hY p.2).const_smul p.1
  have hpt : ∀ x : A.G, ∑' p : P.Γ × ι, (p.1 • Y p.2).indicator (1 : A.G → ℝ≥0∞) x ≤
      ENNReal.ofReal m := fun x => by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let F' := F.filter fun p : P.Γ × ι => x ∈ p.1 • Y p.2
    have h1 : ∑ p ∈ F, (p.1 • Y p.2).indicator (1 : A.G → ℝ≥0∞) x = F'.card := by
      simp only [F', Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter]
      simp
    rw [h1, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hm x F' fun p hp =>
      Set.mem_smul_set_iff_inv_smul_mem.1 (Finset.mem_filter.1 hp).2)
  calc ∑ i, A.μ (Y i) = ∑' i, ∑' g : P.Γ, A.μ (g • Y i ∩ P.F) := by
        rw [tsum_fintype]; exact sum_congr rfl fun i _ => P.dom.measure_eq_tsum (Y i)
    _ = ∑' p : P.Γ × ι, A.μ (p.1 • Y p.2 ∩ P.F) := by
        rw [ENNReal.tsum_comm, ENNReal.tsum_prod']
    _ = ∑' p : P.Γ × ι, ∫⁻ x in P.F, (p.1 • Y p.2).indicator (1 : A.G → ℝ≥0∞) x ∂A.μ :=
        tsum_congr fun p => by
          rw [lintegral_indicator_one (hmeas p), Measure.restrict_apply (hmeas p)]
    _ = ∫⁻ x in P.F, ∑' p : P.Γ × ι, (p.1 • Y p.2).indicator (1 : A.G → ℝ≥0∞) x ∂A.μ :=
        (lintegral_tsum fun p => (measurable_one.indicator (hmeas p)).aemeasurable).symm
    _ ≤ ∫⁻ _x in P.F, ENNReal.ofReal m ∂A.μ := lintegral_mono hpt
    _ = _ := setLIntegral_const _ _

/-- A positive lower bound for the volume of the unit ball. -/
theorem exists_ball_vol (A : Amb) : ∃ v : ℝ, 0 < v ∧ ENNReal.ofReal v ≤ A.μ (unitBall 1) := by
  have hne : min (A.μ (unitBall 1)) 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨(min (A.μ (unitBall 1)) 1).toReal,
    ENNReal.toReal_pos (lt_min (measure_unitBall_pos A) one_pos).ne' hne, ?_⟩
  rw [ENNReal.ofReal_toReal hne]; exact min_le_left _ _

/-- **Lower bound for the covolume.** -/
theorem exists_le_vol (A : Amb) : ∃ v : ℝ, 0 < v ∧ ∀ (P : Arith A) (r : Rat P) (ι : Type)
    [Fintype ι] (y : ι → A.G) (m : ℝ), r.idx ≠ 0 → 0 ≤ m →
    (∀ (a : ι) (F : Finset (A.G × ι)), (∀ p ∈ F, p.1 ∈ r.over ∧ A.dst (y a) (p.1 * y p.2) ≤ 2) →
      (F.card : ℝ) ≤ m) →
    (r.idx : ℝ) * Fintype.card ι * v ≤ m * P.vol.toReal := by
  classical
  obtain ⟨v, hv, hvb⟩ := exists_ball_vol A
  refine ⟨v, hv, fun P r ι _ y m hJ hm hF => ?_⟩
  let H := P.Γ.subgroupOf r.over
  have : H.FiniteIndex := ⟨hJ⟩
  have := Fintype.ofFinite (r.over ⧸ H)
  have hcard : Fintype.card (r.over ⧸ H) = r.idx := by
    rw [← Nat.card_eq_fintype_card]; rfl
  let d : r.over ⧸ H → A.G := fun q => ((q.out : r.over) : A.G)⁻¹
  have hd : ∀ q, d q ∈ r.over := fun q => inv_mem (q.out).2
  have key := sum_measure_le (P := P) (fun p : (r.over ⧸ H) × ι => unitBall (d p.1 * y p.2))
    (fun p => measurableSet_unitBall _) (m := m) fun x F hFx => ?_
  · simp only [measure_unitBall, sum_const, card_univ, Fintype.card_prod, hcard,
      nsmul_eq_mul] at key
    have h2 : ENNReal.ofReal ((r.idx : ℝ) * Fintype.card ι * v) ≤ ENNReal.ofReal m * P.vol := by
      refine le_trans ?_ key
      rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul, ENNReal.ofReal_natCast]
      gcongr
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top P.fin) h2
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hm] at h3
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using hm
  let c : P.Γ × (r.over ⧸ H) × ι → A.G := fun p => (p.1 : A.G) * d p.2.1
  let f : P.Γ × (r.over ⧸ H) × ι → A.G × ι := fun p => ((c p₀)⁻¹ * c p, p.2.2)
  have hc : ∀ p ∈ F, A.dst (c p * y p.2.2) x ≤ 1 := fun p hp => by
    have h : A.dst (d p.2.1 * y p.2.2) ((p.1 : A.G)⁻¹ * x) ≤ 1 := hFx p hp
    rw [← dst_left (p.1 : A.G), mul_inv_cancel_left, ← mul_assoc] at h
    exact h
  have hinj : Function.Injective f := by
    rintro ⟨g, q, a⟩ ⟨g', q', a'⟩ h
    simp only [f, c, Prod.mk.injEq, mul_right_inj] at h
    obtain ⟨h, rfl⟩ := h
    have hq : q = q' := by
      rw [← q.out_eq', ← q'.out_eq']
      refine QuotientGroup.eq.2 ?_
      change ((q.out⁻¹ * q'.out : r.over) : A.G) ∈ P.Γ
      have : ((q.out⁻¹ * q'.out : r.over) : A.G) = (g : A.G)⁻¹ * g' := by
        change d q * (d q')⁻¹ = _
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h]; simp
      rw [this]; exact mul_mem (inv_mem g.2) g'.2
    subst hq
    rw [Subtype.ext (mul_right_cancel h)]
  rw [← card_image_of_injective F hinj]
  refine hF p₀.2.2 _ fun p hp => ?_
  obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
  refine ⟨mul_mem (inv_mem (mul_mem (le_normz r p₀.1.2) (hd _)))
    (mul_mem (le_normz r p.1.2) (hd _)), ?_⟩
  have h1 := hc p₀ hp₀
  have h2 := hc p hp'
  have h3 := dst_tri (c p₀ * y p₀.2.2) x (c p * y p.2.2)
  rw [dst_symm (c p * y p.2.2) x] at h3
  change A.dst _ ((c p₀)⁻¹ * c p * y p.2.2) ≤ 2
  rw [← dst_left (c p₀), mul_assoc (c p₀)⁻¹, mul_inv_cancel_left]
  linarith

end

end Shared.Tor
