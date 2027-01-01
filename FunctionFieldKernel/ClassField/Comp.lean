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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Case

/-! Composites with constant extensions and the one-place theorem. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

open Polynomial (aeval)

variable (F) in
theorem exists_irr [Field F] [Finite F] {N : ℕ} (hN : 0 < N) :
    ∃ h : Polynomial F, Irreducible h ∧ h.Separable ∧ h.natDegree = N := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero N := ⟨hN.ne'⟩
  let pb := Field.powerBasisOfFiniteOfSeparable F (FiniteField.Extension F p N)
  refine ⟨minpoly F pb.gen, minpoly.irreducible pb.isIntegral_gen,
    Algebra.IsSeparable.isSeparable F pb.gen, ?_⟩
  rw [pb.natDegree_minpoly, ← pb.finrank, FiniteField.finrank_extension]

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L] [FF F K] [FF F L] [Finite F] [IsGalois K L]

theorem exists_root {E E' : Type} [Field E] [Field E'] [Algebra E E'] {f : Polynomial E}
    (hf : f.natDegree ≠ 0) (hs : (f.map (algebraMap E E')).Splits) : ∃ x : E', aeval x f = 0 := by
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (f := f.map (algebraMap E E')) (by
    rw [Polynomial.degree_map]; exact Polynomial.degree_ne_of_natDegree_ne hf)
  exact ⟨x, by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩

variable (F K L) in
/-- The conclusion of `exists_comp`. -/
def CompK (N : ℕ) (P : Prop) : Prop :=
  ∀ (M : Type) [Field M] [Algebra F M] [Algebra K M] [Algebra L M] [IsScalarTower F K M]
    [IsScalarTower F L M] [IsScalarTower K L M] [FiniteDimensional K M] [FiniteDimensional L M]
    [FF F M] [IsGalois K M] [IsGalois L M], ByCst F K L M → N ∣ ncst F M → P

theorem comp_aux {N : ℕ} {P : Prop} (H : CompK F K L N P) (M : Type) [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] {h : Polynomial F} (hi : Irreducible h)
    (hN : h.natDegree = N) {a : L} {q : Polynomial K}
    (hroot : ∀ x : M, aeval x q = 0 →
      aeval x (minpoly K a) = 0 ∨ aeval x (h.map (algebraMap F K)) = 0)
    (hgen : Algebra.adjoin K (q.rootSet M) = ⊤) (f : L →ₐ[K] M) {y : M}
    (hy : aeval y (h.map (algebraMap F K)) = 0) : P := by
  let _ : Algebra L M := f.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let _ : Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply F K L, IsScalarTower.algebraMap_apply F K M,
      IsScalarTower.algebraMap_apply K L M]
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have := ff_ext F K M
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have hcst : ∀ y : M, aeval y (h.map (algebraMap F K)) = 0 → y ∈ cst F := fun y hy =>
    mem_algebraicClosure_iff.2 ⟨h, hi.ne_zero, by rwa [← Polynomial.aeval_map_algebraMap K]⟩
  refine H M (fun g hg hc => ?_) ?_
  · refine AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top hgen fun y hy => ?_)
    change g y = y
    rcases hroot y (Polynomial.mem_rootSet.1 hy).2 with hy | hy
    · obtain ⟨z, rfl⟩ := (Normal.splits (F := K) inferInstance a).mem_range_of_isRoot
        (i := algebraMap L M) (Polynomial.map_ne_zero
          (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))) (by
          rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot.def,
            Polynomial.eval_map_algebraMap]; exact hy)
      exact rs_eq_one.1 hg z
    · exact hc.fix (hcst y hy)
  · have := (ff (F := F) (K := M)).finiteDimensional_algebraicClosure
    let z : cst (K := M) F := ⟨y, hcst y hy⟩
    have hz : aeval z h = 0 := Subtype.ext (by
      rw [Polynomial.aeval_map_algebraMap] at hy
      exact (Polynomial.aeval_algHom_apply (cst (K := M) F).val z h).symm.trans hy)
    have hd := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := F) z)
    rwa [← hN, minpoly.Irreducible.eq_minpoly hi hz, Polynomial.natDegree_C_mul
      (Polynomial.leadingCoeff_ne_zero.2 hi.ne_zero)]

variable (F K L) in
/-- A composite of `L` with a constant extension of degree divisible by `N`. -/
theorem exists_comp {N : ℕ} (hN : 0 < N) {P : Prop} (H : CompK F K L N P) : P := by
  classical
  obtain ⟨h, hi, hs, rfl⟩ := exists_irr F hN
  let pb := Field.powerBasisOfFiniteOfSeparable K L
  let p := minpoly K pb.gen
  have hpi : Irreducible p := minpoly.irreducible pb.isIntegral_gen
  let h' : Polynomial K := h.map (algebraMap F K)
  have hs' : h'.Separable := hs.map
  obtain ⟨q, hq, hpq, hhq, hroot⟩ : ∃ q : Polynomial K, q.Separable ∧ p ∣ q ∧ h' ∣ q ∧
      ∀ (M : Type) [Field M] [Algebra K M] (x : M), aeval x q = 0 →
        aeval x p = 0 ∨ aeval x h' = 0 := by
    by_cases hd : p ∣ h'
    · exact ⟨h', hs', hd, dvd_rfl, fun _ _ _ _ hx => Or.inr hx⟩
    · refine ⟨p * h', (Algebra.IsSeparable.isSeparable K pb.gen).mul hs'
        (hpi.coprime_iff_not_dvd.2 hd), dvd_mul_right _ _, dvd_mul_left _ _, ?_⟩
      intro M _ _ x hx
      rwa [map_mul, mul_eq_zero] at hx
  have : IsGalois K q.SplittingField := IsGalois.of_separable_splitting_field hq
  have hsp := Polynomial.SplittingField.splits q
  have hq0 : q.map (algebraMap K q.SplittingField) ≠ 0 := Polynomial.map_ne_zero hq.ne_zero
  obtain ⟨x, hx⟩ := exists_root (Polynomial.natDegree_pos_iff_degree_pos.2 hpi.degree_pos).ne'
    (hsp.of_dvd hq0 (Polynomial.map_dvd _ hpq))
  obtain ⟨y, hy⟩ := exists_root (f := h') (by
      rw [Polynomial.natDegree_map]; exact hN.ne') (hsp.of_dvd hq0 (Polynomial.map_dvd _ hhq))
  exact comp_aux H q.SplittingField hi rfl (hroot _)
    (Polynomial.IsSplittingField.adjoin_rootSet _ q) (pb.lift x hx) hy

/-! ### The one-place theorem -/

theorem orderOf_of_ne (hl : (Module.finrank K L).Prime) {g : Gal(L/K)} (hg : g ≠ 1) :
    orderOf g = Module.finrank K L :=
  (orderOf_eq_card_of_forall_mem_zpowers (gen_of_ne hl hg)).trans
    (IsGalois.card_aut_eq_finrank K L)

theorem exists_ne_one (hl : (Module.finrank K L).Prime) : ∃ g : Gal(L/K), g ≠ 1 := by
  have : Nontrivial Gal(L/K) := Finite.one_lt_card_iff_nontrivial.1
    (by rw [IsGalois.card_aut_eq_finrank]; exact hl.one_lt)
  exact exists_ne 1

/-- An integral element with nonzero trace. -/
theorem exists_wit {g : Gal(L/K)} {w : Pl F L} (hfix : g • w = w) : ∃ (θ : L) (d : ℕ), Deep w 0 θ ∧
    tr g.toRingEquiv (orderOf g) θ ≠ 0 ∧ w.ord (tr g.toRingEquiv (orderOf g) θ) = d := by
  obtain ⟨θ, hθ⟩ := exists_tr_ne (orderOf_pos g) (orderOf_toRingEquiv g)
  obtain ⟨u, hu⟩ := exists_ord_eq {dn K w} fun _ => ((w.ord θ).natAbs : ℤ)
  have hu := hu _ (Finset.mem_singleton_self _)
  have h1 : tr g.toRingEquiv (orderOf g) (θ * algebraMap K L u) =
      tr g.toRingEquiv (orderOf g) θ * algebraMap K L u := tr_mul_fix (g.commutes _) _ _
  have hu0 : algebraMap K L u ≠ 0 := (map_ne_zero _).2 u.ne_zero
  have hθ0 : θ ≠ 0 := by rintro rfl; simp [tr] at hθ
  have h2 : Deep w 0 (θ * algebraMap K L u) := by
    rw [deep_iff (mul_ne_zero hθ0 hu0), w.ord_mul hθ0 hu0, ord_alg, hu]
    have : (1 : ℤ) ≤ ram K w := by exact_mod_cast ram_pos w
    have h3 := le_mul_of_one_le_left (Int.natCast_nonneg (w.ord θ).natAbs) this
    omega
  have h4 : tr g.toRingEquiv (orderOf g) (θ * algebraMap K L u) ≠ 0 := by
    rw [h1]; exact mul_ne_zero hθ hu0
  have h5 : Deep w 0 (tr g.toRingEquiv (orderOf g) (θ * algebraMap K L u)) :=
    deep_sum _ fun i _ => by rw [gpow_apply]; exact (deep_fix (smul_pow_fix hfix i)).2 h2
  exact ⟨_, _, h2, h4, (Int.toNat_of_nonneg (h5.le h4)).symm⟩

theorem eq_of_ram (hl : (Module.finrank K L).Prime) {w w' : Pl F L} (he : ram K w ≠ 1)
    (h : dn K w = dn K w') : w = w' := by
  have hc := card_fib_mul (K := K) w
  have h1 : ram K w = Module.finrank K L := ((Nat.dvd_prime hl).1 (ram_dvd w)).resolve_left he
  rw [h1, ← mul_assoc, mul_comm _ (Module.finrank K L), mul_assoc] at hc
  have h2 := Nat.eq_of_mul_eq_mul_left hl.pos (hc.trans (mul_one _).symm)
  exact Finset.card_le_one.1 (mul_eq_one.1 h2).1.le _ (self_mem_fib w) _ (mem_fib.2 h.symm)

section Comp
variable {M : Type} [Field M] [Algebra F M] [Algebra K M] [Algebra L M] [IsScalarTower F K M]
  [IsScalarTower F L M] [IsScalarTower K L M] [FiniteDimensional K M] [FiniteDimensional L M]
  [FF F M] [IsGalois K M] [IsGalois L M]

theorem frob_dvd (H : ByCst F K L M) (hl : (Module.finrank K L).Prime) {g0 : Gal(L/K)}
    (hg0 : g0 ≠ 1) (B : Bi F K M) (hσ : rs L B.σ = g0) (hτ : rs L B.τ = 1)
    (hBl : B.l = Module.finrank K L) {W : Pl F M} (he : ram K W = 1) {α : ℕ}
    (hα : IsFrob K W (B.σ ^ α * B.τ ^ B.β (dn K W))) (A : ℤ) :
    (B.l : ℤ) ∣ α * A ↔ (fv L (dn K W) : ℤ) ∣ A := by
  have := hα.rs (L := L)
  rw [map_mul, map_pow, map_pow, hσ, hτ, one_pow, mul_one] at this
  rw [hBl, ← dn_dn (L := L) W]
  exact ine_dvd_iff (orderOf_of_ne hl hg0) hl ((H.ram_eq W).symm.trans he) this A

/-- The witness condition at `v`. -/
def WitAt (g0 : Gal(L/K)) (v : Pl F K) (θ : L) (d : ℕ) : Prop :=
  Deep (abv L v) 0 θ ∧ tr g0.toRingEquiv (Module.finrank K L) θ ≠ 0 ∧
    (abv L v).ord (tr g0.toRingEquiv (Module.finrank K L) θ) = d

theorem one_place_comp (H : ByCst F K L M) (hl : (Module.finrank K L).Prime) {g0 : Gal(L/K)}
    (hg0 : g0 ≠ 1) (θ : Pl F K → L) (d : Pl F K → ℕ)
    (hθ : ∀ v ∈ rams K L, WitAt g0 v (θ v) (d v))
    (a : Kˣ) (v : Pl F K) (hv : v ∉ rams K L)
    (ha : ∀ w, w ≠ v → Triv L (fun v => 2 * d v + 1) w a)
    (hNM : ∀ w : Pl F K, (w ∈ rams K L ∨ w.ord a ≠ 0) →
      Module.finrank K L * w.degree ∣ ncst F M) : (fv L v : ℤ) ∣ v.ord a := by
  have hram : ∀ W : Pl F M, dn K W ∈ rams K L ↔ ram K W ≠ 1 := fun W => by
    rw [H.ram_eq, ← dn_dn (L := L) W, mem_rams]
  by_cases hgeo : ∃ σ : Gal(M/K), σ ≠ 1 ∧ Acts F σ 0
  swap
  · have hc : ∀ g : Gal(M/K), Acts F g 0 → g = 1 := fun g hg => by_contra fun h => hgeo ⟨g, h, hg⟩
    refine one_place_cst (M := M) hl hc a v fun w hw => (ha w hw).2 fun hr => ?_
    obtain ⟨W, rfl⟩ : ∃ W : Pl F M, dn K W = w := ⟨_, dn_abv w⟩
    obtain ⟨g, h1, -, hg⟩ := exists_inertia (K := K) W ((hram W).1 hr)
    exact h1 (hc g (acts_of_inertia hg))
  obtain ⟨B, hσ, hτ, hBl, hm, -⟩ := exists_bi H hl hg0 hgeo
  have hmul : ∀ w : Pl F K, (w ∈ rams K L ∨ w.ord a ≠ 0) → B.l * B.β w ∣ B.m := fun w hw => by
    refine Nat.dvd_of_mul_dvd_mul_left B.r_pos ?_
    rw [← hm, mul_left_comm B.r, ← B.deg_eq, hBl]
    exact hNM w hw
  obtain ⟨W₀, rfl⟩ : ∃ W : Pl F M, dn K W = v := ⟨_, dn_abv v⟩
  have he₀ : ram K W₀ = 1 := by_contra fun h => hv ((hram W₀).2 h)
  obtain ⟨α, hα⟩ := B.exists_frob W₀
  refine (frob_dvd H hl hg0 B hσ hτ hBl he₀ hα _).1 ?_
  refine B.one_place a W₀ he₀ hα ?_ ?_ ?_
  · exact fun W hW => hmul _ (hW.imp (hram W).2 id)
  · intro W hW
    have hr := (hram W).2 hW
    obtain ⟨h1, h2, h3⟩ := hθ _ hr
    have hw : abv L (dn K W) = dn L W := eq_of_ram hl
      ((mem_rams _).1 (by rwa [dn_abv])) (by rw [dn_abv, dn_dn])
    rw [hw] at h1 h3
    refine ⟨algebraMap L M (θ (dn K W)), d (dn K W), ⟨rs_eq_one.1 hτ _, deep_alg0.2 h1, ?_, ?_⟩, ?_⟩
    · rw [tr_rs, hσ, hBl]; exact (map_ne_zero _).2 h2
    · rw [tr_rs, hσ, hBl, ord_alg, H.ram_eq_one, h3]; simp
    · have h4 := cong_one.1 ((ha _ fun h => hv (h ▸ hr)).1 hr)
      refine (deep_sub_one_alg (w := W) |>.2 h4).mono ?_
      have h5 : (1 : ℤ) ≤ ram K W := by exact_mod_cast ram_pos W
      have h6 : (2 * d (dn K W) + 1 : ℤ) ≤ (max (2 * d (dn K W) + 1) 1 : ℕ) := by
        exact_mod_cast le_max_left _ _
      exact h6.trans (le_mul_of_one_le_left (Int.natCast_nonneg _) h5)
  · intro W he hne γ hγ
    have h1 : (fv L (dn K W) : ℤ) ∣ (dn K W).ord a := (ha (dn K W) hne).2 fun h => (hram W).1 h he
    exact (frob_dvd H hl hg0 B hσ hτ hBl he hγ _).2 h1

end Comp

/-- The one-place theorem for cyclic extensions of prime degree. -/
theorem onePlace (hl : (Module.finrank K L).Prime) : OnePlace F K L := by
  classical
  obtain ⟨g0, hg0⟩ := exists_ne_one hl
  have hwit : ∀ v : Pl F K, ∃ (θ : L) (d : ℕ), v ∈ rams K L → WitAt g0 v θ d := fun v => by
    by_cases hv : v ∈ rams K L
    · obtain ⟨g, h1, hg, -⟩ := exists_inertia (K := K) (abv L v)
        ((mem_rams _).1 (by rwa [dn_abv]))
      obtain ⟨i, hi⟩ : ∃ i : ℕ, g ^ i = g0 := mem_powers_iff_mem_zpowers.2 (gen_of_ne hl h1 g0)
      obtain ⟨θ, d, h⟩ := exists_wit (g := g0) (hi ▸ smul_pow_fix hg i)
      rw [orderOf_of_ne hl hg0] at h
      exact ⟨θ, d, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose θ d hθ using hwit
  refine ⟨fun v => 2 * d v + 1, fun a v hv ha => ?_⟩
  set S := rams K L ∪ (pdiv F a).support
  have hN : 0 < Module.finrank K L * ∏ w ∈ S, w.degree :=
    Nat.mul_pos hl.pos (Finset.prod_pos fun w _ => deg_pos w)
  refine exists_comp F K L hN ?_
  intro M _ _ _ _ _ _ _ _ _ _ _ _ H hNM
  refine one_place_comp H hl hg0 θ d hθ a v hv ha fun w hw => dvd_trans ?_ hNM
  refine mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun w : Pl F K => w.degree) ?_)
  exact Finset.mem_union.2 (hw.imp id fun h => Finsupp.mem_support_iff.2 (by rwa [pdiv_apply]))

end

end ClassField
