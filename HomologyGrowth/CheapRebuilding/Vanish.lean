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

public import HomologyGrowth.CheapRebuilding.Bridge
public import HomologyGrowth.CheapRebuilding.Comb2

@[expose] public section

/-!
# From cheapness to vanishing of homology growth
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
open Cx HomologyGrowth Filter Topology
variable {G E ι : Type} [Group G]

theorem cst_int (c : Ch E) : cst ℤ c = c :=
  mp_apply_ext (g := LinearMap.id) (fun b => by simp) c

section tors
variable [Fintype E]

/-- Coordinates of an integer chain. -/
def toPi : Ch E ≃ₗ[ℤ] (E → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ E

theorem map_relSpan (v : ι → Ch E) :
    (relSpan ℤ v).map (toPi : Ch E ≃ₗ[ℤ] (E → ℤ)).toLinearMap =
      Submodule.span ℤ (Set.range fun i => toPi (v i)) := by
  rw [relSpan, Submodule.map_span, ← Set.range_comp]
  simp only [Function.comp_def, cst_int]; rfl

theorem mem_relSpan_iff (v : ι → Ch E) (x : Ch E) :
    x ∈ relSpan ℤ v ↔ toPi x ∈ Submodule.span ℤ (Set.range fun i => toPi (v i)) := by
  rw [← map_relSpan, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

theorem sum_toPi (c : Ch E) : ∑ i, (toPi c i).natAbs = nrm c :=
  (nrm_eq_sum c (Finset.subset_univ _)).symm

/-- Torsion bound for a group embedding in a cokernel. -/
theorem tors_bound {H : Type} [AddCommGroup H] [Module ℤ H] (v : ι → Ch E) (M : ℕ) (hM : 1 ≤ M)
    (hv : ∀ i, nrm (v i) ≤ M) (ψ : H →+ (RC ℤ E ⧸ relSpan ℤ v)) (hψ : Function.Injective ψ) :
    Finite (AddCommGroup.torsion H) ∧
      Nat.card (AddCommGroup.torsion H) ≤ M ^ Fintype.card E := by
  obtain ⟨S, hS, hrep⟩ := exists_torsion_reps (fun i => toPi (v i)) M hM fun i => by
    rw [sum_toPi]; exact hv i
  let mk : (E → ℤ) → RC ℤ E ⧸ relSpan ℤ v := fun y => Submodule.Quotient.mk (toPi.symm y)
  have key : ∀ t : AddCommGroup.torsion H, ∃ y ∈ S, mk y = ψ t := by
    intro t
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (ψ t)
    obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (show IsOfFinAddOrder t.1 from t.2)
    have hsat : toPi x ∈ sat (Submodule.span ℤ (Set.range fun i => toPi (v i))) := by
      refine ⟨n, by exact_mod_cast hn.ne', ?_⟩
      rw [← map_smul, ← mem_relSpan_iff, ← Submodule.Quotient.mk_eq_zero,
        Submodule.Quotient.mk_smul, hx, natCast_zsmul, ← map_nsmul, hnt, map_zero]
    obtain ⟨y, hy, hxy⟩ := hrep _ hsat
    refine ⟨y, hy, ?_⟩
    rw [← hx]
    refine (Submodule.Quotient.eq _).2 ((mem_relSpan_iff v _).2 ?_)
    rw [map_sub, LinearEquiv.apply_symm_apply, ← neg_sub]
    exact Submodule.neg_mem _ hxy
  choose y hy hy' using key
  let F : AddCommGroup.torsion H → S := fun t => ⟨y t, hy t⟩
  have hF : Function.Injective F := fun t t' e => Subtype.ext (hψ (by
    rw [← hy', ← hy', show y t = y t' from congrArg Subtype.val e]))
  refine ⟨Finite.of_injective F hF, (Nat.card_le_card_of_injective F hF).trans ?_⟩
  simpa using hS

end tors

theorem finrank_bound {K H : Type} [Field K] [AddCommGroup H] [Module K H] [Fintype E]
    (v : ι → Ch E) (ψ : H →ₗ[K] (RC K E ⧸ relSpan K v)) (hψ : Function.Injective ψ) :
    FiniteDimensional K H ∧ Module.finrank K H ≤ Fintype.card E := by
  refine ⟨Module.Finite.of_injective ψ hψ, (LinearMap.finrank_le_finrank_of_injective hψ).trans ?_⟩
  exact (Submodule.finrank_quotient_le _).trans (Module.finrank_finsupp_self K).le

/-- Group homology of `Λ` embeds in a cokernel presented by a domination. -/
theorem exists_embed {X : Cx G} {n K : ℕ} (hX : X.Res n) (hK : K ≤ n) (Λ : Subgroup G) {j : ℕ}
    (hj : j + 1 < K) {D : DomD (dg Pos.deg) (evM (Act.of G (G ⧸ Λ)) X.dF) K E}
    (R : Type) [CommRing R] :
    ∃ ψ : Hom Λ R j →ₗ[R] (RC R E ⧸ relSpan R (D.rel (j + 1))), Function.Injective ψ := by
  obtain ⟨f, g, h, H⟩ := (coinvBar Λ).exists_hret (coinvSub hX.good hX.free Λ) (lcx_good _)
    bar_free (lcx_aug _) (hX.good.res _)
    (fun b hb k e => Subtype.ext (hX.free b hb _ e)) hX.aug (bar_ex (j + 1 + 1))
    fun r hr => hX.ex r (by omega)
  exact embed_hom j ((D.det ((fc hX.good hX.free).ev _) hj).pull H)

theorem short_card_le [Fintype E] [MulAction G E] (γ : G) (T : ℕ) :
    (Finset.univ.filter (Short (Act.of G E) γ T)).card ≤
      ∑ k ∈ Finset.Ioo 0 T, Nat.card (MulAction.fixedBy E (γ ^ k)) := by
  refine (Finset.card_le_card (t := (Finset.Ioo 0 T).biUnion fun k =>
    Finset.univ.filter fun ω : E => (γ ^ k) • ω = ω) ?_).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_))
  · intro ω hω
    obtain ⟨k, h1, h2, h3⟩ := (Finset.mem_filter.1 hω).2
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_Ioo.2 ⟨h1, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact le_rfl

theorem index_pos (Λ : Subgroup G) [Λ.FiniteIndex] : (0 : ℝ) < Λ.index := by
  exact_mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- The normalized cost along an admissible sequence. -/
theorem beta_eventually (W : Finset G) (hW : ∀ γ ∈ W, ¬ IsOfFinOrder γ) (T : ℕ) (hT : 1 ≤ T)
    {Λ : ℕ → Subgroup G} (hΛ : Admissible Λ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ [Fintype (G ⧸ Λ i)],
      beta W (Act.of G (G ⧸ Λ i)) T / (Λ i).index < 1 / T + ε := by
  let s : ℕ → ℝ := fun i => ∑ γ ∈ W, ∑ k ∈ Finset.Ioo 0 T, fixRatio (Λ i) (γ ^ k)
  have hs : Tendsto s atTop (𝓝 0) := by
    have := tendsto_finsetSum W fun γ hγ => tendsto_finsetSum (Finset.Ioo 0 T) fun k hk =>
      hΛ.2 (γ ^ k) fun h => hW γ hγ (h.of_pow (Finset.mem_Ioo.1 hk).1.ne')
    simpa using this
  filter_upwards [hs.eventually (gt_mem_nhds hε)] with i hi _
  have := hΛ.1 i
  have hpos := index_pos (Λ i)
  have hcard : (Fintype.card (G ⧸ Λ i) : ℝ) = (Λ i).index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  rw [beta, add_div, hcard, div_right_comm, div_self hpos.ne']
  refine add_lt_add_right (lt_of_le_of_lt ?_ hi) _
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun γ _ => ?_
  simp only [fixRatio, ← Finset.sum_div]
  gcongr
  exact_mod_cast short_card_le γ T

/-- If `P i` holds whenever `c T * β_W(Ω_i, T) / [G : Λ_i] < ε`, and `c T / T → 0`, then `P i`
holds eventually. -/
theorem growth_zero (W : Finset G) (hW : ∀ γ ∈ W, ¬ IsOfFinOrder γ) (c : ℕ → ℝ)
    (hc : ∀ T, 0 ≤ c T) (hlim : Tendsto (fun T : ℕ => c T / T) atTop (𝓝 0))
    {Λ : ℕ → Subgroup G} (hΛ : Admissible Λ) {ε : ℝ} (hε : 0 < ε) (P : ℕ → Prop)
    (hP : ∀ T, 1 ≤ T → ∀ i, ∀ [Fintype (G ⧸ Λ i)],
      c T * beta W (Act.of G (G ⧸ Λ i)) T / (Λ i).index < ε → P i) :
    ∀ᶠ i in atTop, P i := by
  obtain ⟨T, hT, hT1⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 1)).exists
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
  filter_upwards [beta_eventually W hW T hT1 hΛ (ε := 1 / T) (by positivity)] with i hi
  have := hΛ.1 i
  have := Fintype.ofFinite (G ⧸ Λ i)
  refine hP T hT1 i ?_
  calc _ = c T * (beta W (Act.of G (G ⧸ Λ i)) T / (Λ i).index) := mul_div_assoc _ _ _
    _ ≤ c T * (1 / T + 1 / T) := mul_le_mul_of_nonneg_left hi.le (hc T)
    _ = 2 * (c T / T) := by ring
    _ < ε := by linarith

theorem tendsto_log_poly (κ : ℝ) (e N : ℕ) :
    Tendsto (fun T : ℕ => Real.log ((T + 1) ^ e * (N + 1) + 1 : ℕ) * κ / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun T : ℕ => (T : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h3 := (h1.comp h2).mul_const (2 * (e + (N + 1) + 1) * |κ|)
  rw [zero_mul] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hle : (T + 1) ^ e * (N + 1) + 1 ≤ (T + 1) ^ (e + (N + 1) + 1) := by
    rw [pow_succ, pow_add]
    have a1 : N + 1 ≤ (T + 1) ^ (N + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
    have a2 := Nat.mul_le_mul_left ((T + 1) ^ e) a1
    have a3 : 0 < (T + 1) ^ e * (T + 1) ^ (N + 1) := by positivity
    have a4 := Nat.mul_le_mul_left ((T + 1) ^ e * (T + 1) ^ (N + 1)) (show 2 ≤ T + 1 by omega)
    omega
  set L := Real.log (((T + 1) ^ e * (N + 1) + 1 : ℕ) : ℝ)
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
  have hL : L ≤ (e + (N + 1) + 1 : ℕ) * Real.log ((T : ℝ) + 1) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have hlog : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hL0, Nat.abs_cast]
  simp only [Function.comp_apply, pow_one, one_mul, add_zero]
  push_cast at hL
  calc L * |κ| / T ≤ ((e + (N + 1) + 1) * Real.log ((T : ℝ) + 1)) * |κ| / T := by gcongr
    _ ≤ ((e + (N + 1) + 1) * Real.log ((T : ℝ) + 1)) * |κ| / (((T : ℝ) + 1) / 2) := by
        gcongr; linarith
    _ = _ := by rw [div_div_eq_mul_div]; ring


/-- **Lemma 2.7.** Cheapness implies vanishing of homology growth. -/
theorem vanishes_of_cheapAt {K n : ℕ} (H : CheapAt G K) (hn : n + 1 < K) : Vanishes G n := by
  obtain ⟨X, m, hm, hX, W, hW, κ, hκ, e, H⟩ := H
  have : Finite X.A.Orb := hX.fin
  obtain ⟨N, hN⟩ := exists_bd_evM X.dF
  intro Λ hΛ j hj
  have hjK : j + 1 < K := by omega
  have hcx : ∀ i, IsCx (dg Pos.deg) (evM (Act.of G (G ⧸ Λ i)) X.dF) := fun i =>
    (fc hX.good hX.free).ev _
  have torsb : ∀ T, 1 ≤ T → ∀ i, ∀ [Fintype (G ⧸ Λ i)], Finite (Tors (Λ i) j) ∧
      Real.log (Nat.card (Tors (Λ i) j)) ≤
        Real.log ((T + 1) ^ e * (N + 1) + 1 : ℕ) * κ * beta W (Act.of G (G ⧸ Λ i)) T := by
    intro T hT i _
    obtain ⟨E, _, D, hR, b1, b2, -, -⟩ := H T hT (G ⧸ Λ i) (Act.of G _)
    obtain ⟨ψ, hψ⟩ := exists_embed (D := D) hX hm (Λ i) hjK ℤ
    obtain ⟨fin, hcard⟩ := tors_bound (D.rel (j + 1)) ((T + 1) ^ e * (N + 1) + 1) (by omega)
      (fun x => (D.nrm_rel (hcx i) hjK b1 b2 (hN _) x).trans (by rw [mul_add]; omega)) ψ.toAddMonoidHom hψ
    refine ⟨fin, ?_⟩
    have h1 : Real.log (Nat.card (Tors (Λ i) j)) ≤
        Fintype.card E * Real.log ((T + 1) ^ e * (N + 1) + 1 : ℕ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hcard)
    rw [mul_assoc, mul_comm _ (κ * _)]
    exact h1.trans (mul_le_mul_of_nonneg_right hR (Real.log_natCast_nonneg _))
  have betb : ∀ T, 1 ≤ T → ∀ i, ∀ [Fintype (G ⧸ Λ i)], ∀ (F : Type) [Field F],
      FiniteDimensional F (Hom (Λ i) F j) ∧
        (Module.finrank F (Hom (Λ i) F j) : ℝ) ≤ κ * beta W (Act.of G (G ⧸ Λ i)) T := by
    intro T hT i _ F _
    obtain ⟨E, _, D, hR, -⟩ := H T hT (G ⧸ Λ i) (Act.of G _)
    obtain ⟨ψ, hψ⟩ := exists_embed (D := D) hX hm (Λ i) hjK F
    obtain ⟨fin, hdim⟩ := finrank_bound _ ψ hψ
    exact ⟨fin, le_trans (by exact_mod_cast hdim) hR⟩
  refine ⟨fun i => ?_, ?_, fun ε hε => ?_⟩
  · have := hΛ.1 i
    have := Fintype.ofFinite (G ⧸ Λ i)
    exact ⟨(torsb 1 le_rfl i).1, fun F _ => (betb 1 le_rfl i F).1⟩
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => lt_of_lt_of_le ha ?_,
      fun ε hε => growth_zero W hW _ (fun T => mul_nonneg (Real.log_natCast_nonneg _) hκ)
        (tendsto_log_poly κ e N) hΛ hε _ fun T hT i _ h =>
          lt_of_le_of_lt (div_le_div_of_nonneg_right (torsb T hT i).2 (Nat.cast_nonneg _)) h⟩
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · exact growth_zero W hW (fun _ => κ) (fun _ => hκ) (tendsto_const_div_atTop_nhds_zero_nat κ)
      hΛ hε _ fun T hT i _ h F _ =>
        lt_of_le_of_lt (div_le_div_of_nonneg_right (betb T hT i F).2 (Nat.cast_nonneg _)) h

end
end CheapRebuilding
