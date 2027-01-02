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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Bounded packing modulo a subgroup of finite covolume

`Packing S` says that for a nonempty open `U` and a bound `r`, only boundedly many right
translates `U * a i` can meet every coset `x S` in at most `r` points altogether. It holds
when `S` has a cover of finite measure for a right-invariant measure positive on open sets,
and it is invariant under topological isomorphisms.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open MeasureTheory Set
open scoped ENNReal

/-- Bounded packing of right translates of an open set modulo `S`. -/
def Packing {H : Type*} [Group H] [TopologicalSpace H] (S : Subgroup H) : Prop :=
  ∀ U : Set H, IsOpen U → U.Nonempty → ∀ r : ℕ, ∃ M : ℕ, ∀ (N : ℕ) (a : Fin N → H),
    (∀ (x : H) (F : Finset (Fin N × S)),
      (∀ p ∈ F, x * p.2 * (a p.1)⁻¹ ∈ U) → F.card ≤ r) → N ≤ M

theorem Packing.comap {H K : Type*} [Group H] [TopologicalSpace H] [Group K]
    [TopologicalSpace K] (e : H ≃ₜ* K) {S : Subgroup K} (hS : Packing S) :
    Packing (S.comap e.toMonoidHom) := by
  intro U hU hne r
  obtain ⟨M, hM⟩ := hS (e.symm ⁻¹' U) (hU.preimage e.symm.continuous)
    (hne.image e |>.mono (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)) r
  refine ⟨M, fun N a ha => hM N (fun i => e (a i)) fun y F hF => ?_⟩
  let f : Fin N × S → Fin N × S.comap e.toMonoidHom := fun p =>
    (p.1, ⟨e.symm p.2, by change e (e.symm p.2) ∈ S; simp⟩)
  have hf : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  rw [← Finset.card_map ⟨f, hf⟩]
  refine ha (e.symm y) _ fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
  have := hF q hq
  simp only [mem_preimage, map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply] at this
  exact this

/-- A sum of indicators bounded pointwise. -/
theorem tsum_indicator_le {X ι : Type*} (V : ι → Set X) (x : X) (r : ℕ)
    (h : ∀ F : Finset ι, (∀ i ∈ F, x ∈ V i) → F.card ≤ r) :
    ∑' i, (V i).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ r := by
  classical
  refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
  have : ∑ i ∈ F, (V i).indicator (fun _ => (1 : ℝ≥0∞)) x = (F.filter (x ∈ V ·)).card := by
    simp [Set.indicator_apply]
  rw [this]
  exact_mod_cast h _ fun i hi => (Finset.mem_filter.1 hi).2

theorem packing_of_cover {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (S : Subgroup H) [Countable S] (ν : Measure H)
    [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure] (D : Set H) (hD : ν D ≠ ∞)
    (hcov : ∀ x : H, ∃ c ∈ D, ∃ γ ∈ S, x = c * γ) : Packing S := by
  intro U hU hne r
  have hU0 : ν U ≠ 0 := hU.measure_ne_zero ν hne
  have hfin : (r : ℝ≥0∞) * ν D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) hD
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (r : ℝ≥0∞) * ν D < M * ν U := by
    by_cases hUt : ν U = ∞
    · exact ⟨1, by rw [hUt]; simpa using hfin.lt_top⟩
    · obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hfin hU0)
      exact ⟨M, (ENNReal.div_lt_iff (Or.inl hU0) (Or.inl hUt)).1 hM⟩
  refine ⟨M, fun N a ha => ?_⟩
  by_contra hN
  let V : Fin N × S → Set H := fun p => (fun x => x * p.2 * (a p.1)⁻¹) ⁻¹' U
  have hV : ∀ p, MeasurableSet (V p) := fun p =>
    (hU.preimage (by fun_prop)).measurableSet
  have key : ∀ i : Fin N, ν U ≤ ∑' s : S, ν.restrict D (V (i, s)) := fun i => by
    have h1 : ν ((· * (a i)⁻¹) ⁻¹' U) = ν U := measure_preimage_mul_right ν _ _
    rw [← h1]
    let W : S → Set H := fun s => (· * (s : H)⁻¹) ⁻¹' (V (i, s) ∩ D)
    have hsub : (· * (a i)⁻¹) ⁻¹' U ⊆ ⋃ s, W s := by
      intro y hy
      obtain ⟨c, hc, γ, hγ, rfl⟩ := hcov y
      refine mem_iUnion.2 ⟨⟨γ, hγ⟩, ?_⟩
      simpa [W, V] using And.intro hy hc
    refine (measure_mono hsub).trans ((measure_iUnion_le W).trans (ENNReal.tsum_le_tsum
      fun s => ?_))
    rw [Measure.restrict_apply (hV _)]
    exact (measure_preimage_mul_right ν _ _).le
  have hsum : (N : ℝ≥0∞) * ν U ≤ r * ν D := by
    calc (N : ℝ≥0∞) * ν U = ∑' _i : Fin N, ν U := by simp
      _ ≤ ∑' i : Fin N, ∑' s : S, ν.restrict D (V (i, s)) := ENNReal.tsum_le_tsum key
      _ = ∑' p, ∫⁻ x, (V p).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν.restrict D := by
        rw [ENNReal.tsum_prod']
        exact tsum_congr fun i => tsum_congr fun s => (lintegral_indicator_one (hV _)).symm
      _ = ∫⁻ x, ∑' p, (V p).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν.restrict D :=
        (lintegral_tsum fun p => (measurable_const.indicator (hV p)).aemeasurable).symm
      _ ≤ ∫⁻ _x, (r : ℝ≥0∞) ∂ν.restrict D :=
        lintegral_mono fun x => tsum_indicator_le V x r (ha x)
      _ = r * ν D := by simp
  have : (M : ℝ≥0∞) ≤ N := by exact_mod_cast (not_le.1 hN).le
  exact absurd ((mul_le_mul_left this _).trans hsum) (not_le.2 hM)

end LieArith

namespace LieArith

open Set Topology
open scoped Pointwise

variable {A G : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem finite_of_card_le {X : Type*} (M : ℕ) (h : ∀ (N : ℕ) (a : Fin N → X), Function.Injective a → N ≤ M) :
    Finite X := by
  by_contra hX
  rw [not_finite_iff_infinite] at hX
  let e := Infinite.natEmbedding X
  have := h (M + 1) (fun i => e i) (e.injective.comp Fin.val_injective)
  omega

/-- A subgroup `H` of a discrete group `Γ` has finite index when it contains, up to finitely many
cosets, the image of a packing subgroup of an open subgroup `B` of a covering group. -/
theorem Packing.finiteIndex {S : Subgroup A} (hS : Packing S) (B : Subgroup A) (hB : IsOpen (B : Set A))
    (π : B →* G) (hπ : Continuous π) (Γ : Subgroup G) [DiscreteTopology Γ]
    (hsurj : ∀ g ∈ Γ, ∃ b : B, π b = g) (H : Subgroup Γ)
    (hinj : ∀ b : B, (b : A) ∈ S → π b = 1 → b = 1)
    (T : Finset B) (hT : ∀ b : B, (b : A) ∈ S → ∃ t ∈ T, ∃ h ∈ H, (h : G) = π (t⁻¹ * b)) :
    H.FiniteIndex := by
  classical
  -- a neighbourhood of 1 meeting `Γ` only in 1
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have hO1 : (1 : G) ∈ O := by
    have : (1 : Γ) ∈ Subtype.val ⁻¹' O := by rw [hOeq]; rfl
    exact this
  have hOΓ : ∀ g ∈ O, g ∈ Γ → g = 1 := fun g hg hgΓ => by
    have : (⟨g, hgΓ⟩ : Γ) ∈ Subtype.val ⁻¹' O := hg
    rw [hOeq] at this
    exact congrArg Subtype.val this
  have hnb : Subtype.val '' (π ⁻¹' O) ∈ 𝓝 (1 : A) :=
    (hB.isOpenMap_subtype_val _ (hO.preimage hπ)).mem_nhds ⟨1, by simpa using hO1, rfl⟩
  have hnb' : (fun p : A × A => p.1⁻¹ * p.2) ⁻¹' (Subtype.val '' (π ⁻¹' O)) ∈ 𝓝 ((1 : A), (1 : A)) :=
    (continuousAt_fst.inv.mul continuousAt_snd) (by simpa using hnb)
  obtain ⟨U1, hU1, U2, hU2, hU12⟩ := mem_nhds_prod_iff.mp hnb'
  obtain ⟨U, hUsub, hUo, hU1mem⟩ := mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hU1 hU2) (hB.mem_nhds B.one_mem))
  have hUB : ∀ u ∈ U, u ∈ B := fun u hu => (hUsub hu).2
  have hUdiff : ∀ u (hu : u ∈ U) v (hv : v ∈ U), π ((⟨u, hUB u hu⟩ : B)⁻¹ * ⟨v, hUB v hv⟩) ∈ O := by
    intro u hu v hv
    obtain ⟨b, hb, hbe⟩ := hU12 (show (u, v) ∈ U1 ×ˢ U2 from ⟨(hUsub hu).1.1, (hUsub hv).1.2⟩)
    have : b = (⟨u, hUB u hu⟩ : B)⁻¹ * ⟨v, hUB v hv⟩ := Subtype.ext hbe
    rwa [← this]
  obtain ⟨M, hM⟩ := hS U hUo ⟨1, hU1mem⟩ T.card
  refine ⟨Subgroup.index_ne_zero_of_finite (hH := finite_of_card_le M fun N q hq => ?_)⟩
  choose a ha using fun i : Fin N => hsurj ((q i).out : G) (q i).out.2
  refine hM N (fun i => (a i : A)) fun x F hF => ?_
  rcases F.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simp
  have hFB : ∀ p ∈ F, x * p.2 ∈ B := fun p hp => by
    have := B.mul_mem (hUB _ (hF p hp)) (a p.1).2
    simpa using this
  have hdB : ∀ p ∈ F, (p0.2 : A)⁻¹ * p.2 ∈ B := fun p hp => by
    have := B.mul_mem (B.inv_mem (hFB p0 hp0)) (hFB p hp)
    simpa [mul_assoc] using this
  let d : Fin N × S → B := fun p => if h : (p0.2 : A)⁻¹ * p.2 ∈ B then ⟨_, h⟩ else 1
  have hd : ∀ p ∈ F, (d p : A) = (p0.2 : A)⁻¹ * p.2 := fun p hp => by simp [d, hdB p hp]
  have hdS : ∀ p ∈ F, (d p : A) ∈ S := fun p hp => by
    rw [hd p hp]; exact S.mul_mem (S.inv_mem p0.2.2) p.2.2
  choose! t htT h hhH hh using fun p (hp : p ∈ F) => hT (d p) (hdS p hp)
  refine Finset.card_le_card_of_injOn t (fun p hp => htT p hp) fun p hp r hr hpr => ?_
  rw [Finset.mem_coe] at hp hr
  -- the difference `e` between the two points
  let e : B := (d p)⁻¹ * d r
  have he : (e : A) = (p.2 : A)⁻¹ * r.2 := by simp [e, hd p hp, hd r hr]
  have heπ : π e = ((h p)⁻¹ * h r : Γ) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hh p hp, hh r hr, ← hpr, ← map_inv, ← map_mul]
    congr 1; simp [e]
  let u : B := ⟨_, hUB _ (hF p hp)⟩
  let v : B := ⟨_, hUB _ (hF r hr)⟩
  have huv : v⁻¹ * u = a r.1 * e⁻¹ * (a p.1)⁻¹ := by
    apply Subtype.ext
    simp only [u, v, Subgroup.coe_mul, Subgroup.coe_inv, he]
    group
  have h1 : π (v⁻¹ * u) = 1 := by
    refine hOΓ _ (hUdiff _ (hF r hr) _ (hF p hp)) ?_
    rw [huv, map_mul, map_mul, map_inv, map_inv, ha, ha, heπ]
    exact Γ.mul_mem (Γ.mul_mem (q r.1).out.2 (Γ.inv_mem (Subtype.prop _))) (Γ.inv_mem (q p.1).out.2)
  rw [huv, map_mul, map_mul, map_inv, map_inv, ha, ha, heπ, mul_inv_eq_one] at h1
  have hidx : p.1 = r.1 := by
    apply hq
    rw [← QuotientGroup.out_eq' (q p.1), ← QuotientGroup.out_eq' (q r.1), QuotientGroup.eq]
    have : (q p.1).out⁻¹ * (q r.1).out = (h p)⁻¹ * h r := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← h1]; group
    rw [this]
    exact H.mul_mem (H.inv_mem (hhH p hp)) (hhH r hr)
  rw [hidx, mul_inv_eq_iff_eq_mul, left_eq_mul] at h1
  have he1 : e = 1 := hinj e (by rw [he]; exact S.mul_mem (S.inv_mem p.2.2) r.2.2) (heπ.trans h1)
  have : (e : A) = 1 := by rw [he1]; rfl
  rw [he, inv_mul_eq_one] at this
  exact Prod.ext hidx (Subtype.ext this)

end LieArith
