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

public import ThinPart.WeightModel.Nil
public import ThinPart.LevelTheory.LocRed
public import ThinPart.Shared.Iso

@[expose] public section

set_option linter.all false

/-!
# Regular elements with isotropic centralizer

In `L / v L` some adjoint operator has the eigenvalue `1`. Lift such an element and perturb the
lift by a multiple of `v` so that it becomes regular. One eigenvalue of its adjoint operator is
then congruent to `1`, and so are its conjugates under the decomposition group; their sum is
nonzero in large characteristic.
-/

set_option autoImplicit false
set_option linter.all false

namespace WeightModel

open Finset Matrix ThinPart NumberField IsDedekindDomain Shared Shared.Tor
open LieArith (hgram map_hgram SF sbrAt exists_rfr SBr LieOf)
open LevelTheory.Loc LevelTheory.Place

noncomputable section

/-! ### The eigenvalue `1` in large characteristic -/

open LevelTheory.Loc.UP in
/-- Over finite fields of large characteristic some `x ≠ 0` satisfies `[h, x] = x`. -/
theorem large_eig {D : ℕ} (hD : 0 < D) : Large fun F _ _ => Finite F →
    ∀ c : Bracket D F, IsSemisimple c → ∃ h x : Vec D F, x ≠ 0 ∧ br c h x = x :=
  large_of_up fun W => ev_imp.1 fun hF => ev_all fun c => ev_imp.1 fun hc => by
  let B : SBr D W.K := ⟨_, (b_semi c).2 hc⟩
  obtain ⟨x, hx0, hx⟩ := exists_nil hD (cw_up (hF.mono fun n _ => cw_of_finite D _ (W.p n))) B
  have hn : IsNilpotent (LieAlgebra.ad W.K (LieOf B) ((LieOf.vec B).symm x)) := by
    rw [LieOf.ad_eq]; exact IsNilpotent.map ⟨_, hx⟩ _
  obtain ⟨h, hh⟩ := TauCeti.exists_lie_eq_self_of_isNilpotent_ad hn
  obtain ⟨x, rfl⟩ := v_surj x
  have hh' : br (W.b c) (LieOf.vec B (-h)) (W.v x) = W.v x := by
    change ⁅-h, (LieOf.vec B).symm (W.v x)⁆ = (LieOf.vec B).symm (W.v x)
    rw [neg_lie, lie_skew, hh]
  obtain ⟨h, e⟩ := v_surj (LieOf.vec B (-h))
  rw [← e, ← b_br, v_eq] at hh'
  rw [← v_zero, Ne, v_eq, ← Ultrafilter.eventually_not] at hx0
  filter_upwards [hx0, hh'] with n a b using ⟨_, _, a, b⟩

/-! ### Regular elements near a given one -/

section Reg
variable {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k}

theorem exists_reg (hc : IsSemisimple c) (hD : 0 < D) :
    ∃ y, hgram ((sbrAt hc (algebraMap k (AlgebraicClosure k))).nr + 1) (ad c y) ≠ 0 := by
  let f := algebraMap k (AlgebraicClosure k)
  obtain ⟨S, R, -, hm⟩ := exists_rfr (sbrAt hc f)
  have h1 := (R.hgram_gen (R.r_pos hD)).1
  rw [hm] at h1
  by_contra! h
  have : genH c ((sbrAt hc f).nr + 1) = 0 :=
    MvPolynomial.funext fun x => by rw [eval_genH, map_zero, h x]
  rw [← eval_genH, ← map_genH, this, map_zero, map_zero] at h1
  exact h1 rfl

/-- Near `x₀` at `v` there is a regular element. -/
theorem exists_reg_near {m : ℕ} {y : Vec D k} (hy : hgram m (ad c y) ≠ 0) (v : Pm k)
    (x₀ : Vec D k) : ∃ x, hgram m (ad c x) ≠ 0 ∧ Dv v 1 (x - x₀) := by
  obtain ⟨i, hi⟩ := exists_dv v (y - x₀)
  let a : k := (rc v : k) ^ (1 - i).toNat
  have ha : a ≠ 0 := pow_ne_zero _ (rc_ne v)
  have had : Dv v 1 (a • (y - x₀)) :=
    Dv.smul' (((dp_iff (rc_ne v)).2 (ord_rc_pos v)).pow _) hi (by omega)
  let q : Polynomial k := hgram m ((ad c x₀).map Polynomial.C +
    (Polynomial.X : Polynomial k) • (ad c (y - x₀)).map Polynomial.C)
  have hq : ∀ t : k, q.eval t = hgram m (ad c (x₀ + t • (y - x₀))) := fun t => by
    rw [← Polynomial.coe_evalRingHom, map_hgram, LieArith.ad_add, LieArith.ad_smul]
    congr 1
    ext i j
    simp
    ring
  have hq0 : q ≠ 0 := fun e => hy (by simpa [e, eq_comm] using hq 1)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, q.eval (n * a) ≠ 0 := by
    by_contra! h
    exact hq0 (Polynomial.eq_zero_of_infinite_isRoot q (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : k) * a) (fun n m e => Nat.cast_injective (mul_right_cancel₀ ha e))
      h))
  refine ⟨_, hq _ ▸ hn, ?_⟩
  rw [add_sub_cancel_left, mul_smul, Nat.cast_smul_eq_nsmul]
  exact had.nsmul n

end Reg

/-! ### Eigenvalues congruent to `1` -/

section Lift
variable {D : ℕ} {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]

theorem exists_of_dp_prod {w : Pm E} {s : Multiset E} (h : Dp w 1 s.prod) :
    ∃ a ∈ s, Dp w 1 a := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (dp_one_iff.1 h) (by simp)
  | cons a s ih =>
    by_cases ha : Dp w 1 a
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    rw [dp_one_iff, not_lt] at ha
    rw [Multiset.prod_cons, dp_one_iff, map_mul] at h
    obtain ⟨b, hb, h⟩ := ih (dp_one_iff.2 ((le_mul_of_one_le_left' ha).trans_lt h))
    exact ⟨b, Multiset.mem_cons_of_mem hb, h⟩

theorem card_gal_le (g : Mat D k) : Fintype.card (SF g ≃ₐ[k] SF g) ≤ D.factorial := by
  classical
  let R := g.charpoly.rootSet (SF g)
  have hR : Fintype.card R ≤ D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simpa using g.charpoly.ncard_rootSet_le (SF g)
  have : Fact (g.charpoly.map (algebraMap k (SF g))).Splits :=
    ⟨Polynomial.IsSplittingField.splits _ g.charpoly⟩
  have := Fintype.card_le_of_injective _ (Polynomial.Gal.galActionHom_injective g.charpoly (SF g))
  rw [Fintype.card_perm] at this
  exact this.trans (Nat.factorial_le hR)

/-- If `1` is an eigenvalue of `g` modulo `v`, some eigenvalue of `g` has nonzero orbit sum. -/
theorem exists_orbSum_ne {v : Pm k} (hp : D.factorial < rc v) {g : Mat D k}
    (hg : Dp v 1 (g.charpoly.eval 1)) :
    ∃ (w : Pm (SF g)) (μ : SF g), w.under (𝓞 k) = v ∧
      (g.map (algebraMap k (SF g))).charpoly.IsRoot μ ∧ orbSum (k := k) w μ ≠ 0 := by
  classical
  obtain ⟨Q, hQ, e⟩ := v.asIdeal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 (SF g)) (by simp)
  obtain ⟨w, rfl⟩ : ∃ w : Pm (SF g), w.under (𝓞 k) = v :=
    ⟨⟨Q, hQ, fun h => v.ne_bot (by rw [← e, h]; simp)⟩, HeightOneSpectrum.ext e⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 k)).asIdeal := ⟨rfl⟩
  have h2 : Dp w 1 ((g.map (algebraMap k (SF g))).charpoly.eval 1) := by
    rw [charpoly_map, Polynomial.eval_one_map, dp_one_iff,
      ← HeightOneSpectrum.valuation_liesOver (SF g) (w.under (𝓞 k)) w]
    exact pow_lt_one₀ zero_le (dp_one_iff.1 hg)
      (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (w.under (𝓞 k)).ne_bot).ne'
  have hsplit : (g.map (algebraMap k (SF g))).charpoly.Splits := by
    rw [charpoly_map]; exact Polynomial.IsSplittingField.splits _ g.charpoly
  rw [hsplit.eval_eq_prod_roots_of_monic (charpoly_monic _)] at h2
  obtain ⟨_, h4, h5⟩ := exists_of_dp_prod h2
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 h4
  refine ⟨w, μ, rfl, (Polynomial.mem_roots (charpoly_monic _).ne_zero).1 hμ, fun h0 => ?_⟩
  -- the orbit sum is congruent to the size of the decomposition group
  let G := univ.filter fun σ : SF g ≃ₐ[k] SF g => mv σ w = w
  have hG : orbSum (k := k) w μ = ∑ σ ∈ G, σ μ := rfl
  have hG0 : 0 < G.card := card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, mv_one w⟩⟩
  have hG1 : G.card ≤ D.factorial := (card_le_univ G).trans (card_gal_le g)
  have h6 : Dp w 1 (∑ σ ∈ G, (1 - σ μ)) := dp_sum G fun σ hσ => by
    have := (dp_mv σ w 1 (1 - μ)).2 h5
    rwa [(mem_filter.1 hσ).2, map_sub, map_one] at this
  rw [sum_sub_distrib, ← hG, h0, sub_zero, sum_const, nsmul_one] at h6
  have h7 : (G.card : 𝓞 (SF g)) ∈ w.asIdeal := dp_one_coe.1 (by simpa using h6)
  have h8 : (G.card : 𝓞 k) ∈ (w.under (𝓞 k)).asIdeal := by
    change algebraMap (𝓞 k) (𝓞 (SF g)) _ ∈ w.asIdeal
    rwa [map_natCast]
  exact Nat.not_dvd_of_pos_of_lt hG0 (by omega) ((nat_mem_iff _).1 h8)

end Lift

/-! ### Conclusion -/

section Main
variable {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k} {v : Pm k}
  {G : Type} [Group G] {Y : LevelTheory.LatRep k D G}

theorem eval_one_charpoly {F : Type} [Field F] {M : Mat D F} {x : Vec D F} (hx : x ≠ 0)
    (h : M *ᵥ x = x) : M.charpoly.eval 1 = 0 := by
  rw [eval_charpoly]
  exact exists_mulVec_eq_zero_iff.1 ⟨x, hx, by rw [map_one, sub_mulVec, one_mulVec, h, sub_self]⟩

theorem eval_one_map' {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (M : Mat D R) :
    (M.map f).charpoly.eval 1 = f (M.charpoly.eval 1) := by
  rw [charpoly_map, Polynomial.eval_one_map]

theorem charpoly_cjm (B : (Mat D k)ˣ) (N : Mat D k) : (cjm B N).charpoly = N.charpoly := by
  change (((B⁻¹ : (Mat D k)ˣ) : Mat D k) * N * B).charpoly = _
  rw [charpoly_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

theorem exists_near {m : ℕ} (S : Site Y c v) (hm : ∃ y, hgram m (ad c y) ≠ 0)
    (h : ∃ h x : Vec D (Res (ofPrime v)), x ≠ 0 ∧ br (Site.cr Y c v) h x = x) :
    ∃ h : Vec D k, hgram m (ad c h) ≠ 0 ∧ Dp v 1 ((ad c h).charpoly.eval 1) := by
  obtain ⟨h, x, hx, e⟩ := h
  obtain ⟨y₀, hy₀⟩ := hm
  obtain ⟨x₀, hx₀, rfl⟩ := exists_rv h
  have hy₁ : hgram m (ad (Site.cb Y c v) (Site.co Y v y₀)) ≠ 0 := by
    rwa [ad_reb, hgram_cjm, LevelTheory.Ad.mulVec_inv_mulVec]
  obtain ⟨y, hy, hyx⟩ := exists_reg_near hy₁ v x₀
  have hyx' : (ofPrime v).Dv 1 (y - x₀) := fun i => (ds_ofPrime v).2 (hyx i)
  have hy0 : (ofPrime v).Dv 0 y := by
    have := (hyx'.mono zero_le_one).add hx₀
    rwa [sub_add_cancel] at this
  obtain ⟨M, hM⟩ : ∃ M, M = ad (lb S.cint) (lv hy0) := ⟨_, rfl⟩
  have hM1 : M.map (ofPrime v).O.subtype = ad (Site.cb Y c v) y := by
    rw [hM, ← LieArith.ad_map, up_lb, up_lv]
  have hM2 : M.map (rq (ofPrime v)) = ad (Site.cr Y c v) (rv (ofPrime v) x₀) := by
    rw [hM, ← LieArith.ad_map, ← rb_eq, ← rv_up, up_lv, (rv_eq_iff hy0 hx₀).2 hyx']
  have hr : (M.map (rq (ofPrime v))).charpoly.eval 1 = 0 := by
    rw [hM2]; exact eval_one_charpoly hx ((LieArith.ad_mulVec _ _ _).trans e)
  rw [eval_one_map'] at hr
  have hr' : Dp v 1 ((M.map (ofPrime v).O.subtype).charpoly.eval 1) := by
    rw [eval_one_map']; exact (ds_ofPrime v).1 (rq_zero.1 hr)
  rw [hM1, ad_reb] at hr'
  rw [ad_reb, hgram_cjm] at hy
  refine ⟨_, hy, ?_⟩
  rwa [charpoly_cjm] at hr'

end Main

theorem large_eig' (D : ℕ) : Large fun F _ _ => 0 < D → Finite F →
    ∀ c : Bracket D F, IsSemisimple c → ∃ h x : Vec D F, x ≠ 0 ∧ br c h x = x := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact ⟨0, fun _ _ _ _ _ h => absurd h (lt_irrefl _)⟩
  · exact (large_eig hD).mono fun _ _ _ _ h _ => h

/-- **Isotropy.** -/
theorem iso (A : Amb) : IsoC A := by
  obtain ⟨p₀, h₀⟩ := Large.all (ι := Fin (A.n + 1)) fun d => large_eig' d
  refine ⟨max p₀ A.n.factorial, fun P _ L v hL hbr hp _ hd _ => ?_⟩
  have hD := GapTheory.dim_le_n P
  let Y : LevelTheory.LatRep P.k P.D Unit :=
    LevelTheory.LatRep.mk' 1 L hL.1 hL.2 (fun _ _ h => by simpa using h) fun _ => det_one
  let S : Site Y P.ck v := ⟨P.simple.2.1, hL.1, hL.2, hbr, fun _ => LieArith.preserves_one, hd⟩
  obtain ⟨h, h1, h2⟩ := exists_near (m := nrA P + 1) S (exists_reg P.simple.2.1 P.simple.1)
    (h₀ _ (chr v) (by omega) ⟨P.D, Nat.lt_succ_of_le hD⟩ P.simple.1 inferInstance _ S.semi)
  exact ⟨h, h1, exists_orbSum_ne (v := v)
    ((Nat.factorial_le hD).trans_lt (lt_of_le_of_lt (le_max_right _ _) hp)) h2⟩

end

end WeightModel
