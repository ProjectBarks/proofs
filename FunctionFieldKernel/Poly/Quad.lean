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

public import FunctionFieldKernel.Poly.Main

/-!
# A detector from quadratic residue symbols
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- `f` is a square modulo `v`. -/
def ResSq (v f : F[X]) : Prop := ∃ x : F[X], v ∣ x * x - f

/-- The quadratic symbol in `ZMod 2`: `1` for a nonsquare. -/
def chi (v f : F[X]) : ZMod 2 := if ResSq v f then 0 else 1

lemma chi_eq_zero {v f : F[X]} : chi v f = 0 ↔ ResSq v f := by
  unfold chi; split_ifs with h <;> simp [h]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma resSq_congr {v f g : F[X]} (h : v ∣ f - g) : ResSq v f ↔ ResSq v g :=
  ⟨fun ⟨x, hx⟩ => ⟨x, by convert dvd_add hx h using 1; ring⟩,
   fun ⟨x, hx⟩ => ⟨x, by convert dvd_sub hx h using 1; ring⟩⟩

lemma chi_congr {v f g : F[X]} (h : v ∣ f - g) : chi v f = chi v g := by
  simp only [chi, resSq_congr h]

lemma resSq_one (v : F[X]) : ResSq v 1 := ⟨1, by simp⟩

lemma resSq_mk {v : F[X]} (f : F[X]) : ResSq v f ↔ IsSquare (AdjoinRoot.mk v f) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨AdjoinRoot.mk v x, by rw [← map_mul, eq_comm, AdjoinRoot.mk_eq_mk]; exact hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul, eq_comm, AdjoinRoot.mk_eq_mk] at hy
    exact ⟨x, hy⟩

lemma with_res {v : F[X]} (hv : Irreducible v) {R : Prop}
    (h : ∀ [Fact (Irreducible v)] [Fintype (AdjoinRoot v)], R) : R := by
  have : Fact (Irreducible v) := ⟨hv⟩
  have : Module.Finite F (AdjoinRoot v) := (AdjoinRoot.powerBasis hv.ne_zero).finite
  have : Finite (AdjoinRoot v) := Module.finite_of_finite F
  have := Fintype.ofFinite (AdjoinRoot v)
  exact h

lemma chi_mul {v f g : F[X]} (hv : Irreducible v) (hf : ¬ v ∣ f) (hg : ¬ v ∣ g) :
    chi v (f * g) = chi v f + chi v g := by
  refine with_res hv ?_
  intro _ _
  have hf' : AdjoinRoot.mk v f ≠ 0 := mt AdjoinRoot.mk_eq_zero.1 hf
  have hg' : AdjoinRoot.mk v g ≠ 0 := mt AdjoinRoot.mk_eq_zero.1 hg
  have k3 := quadraticChar_one_iff_isSquare (mul_ne_zero hf' hg')
  rw [map_mul, ← map_mul (AdjoinRoot.mk v)] at k3
  simp only [chi, resSq_mk, ← k3]
  rcases quadraticChar_dichotomy hf' with d1 | d1 <;> rcases quadraticChar_dichotomy hg' with d2 | d2 <;>
    simp only [← quadraticChar_one_iff_isSquare hf', ← quadraticChar_one_iff_isSquare hg', d1, d2] <;>
    norm_num <;> rfl

lemma exists_nonsq (hF : ringChar F ≠ 2) {v : F[X]} (hv : Irreducible v) :
    ∃ f : F[X], ¬ v ∣ f ∧ ¬ ResSq v f := by
  refine with_res hv ?_
  intro _ _
  have : ringChar (AdjoinRoot v) ≠ 2 := by
    rwa [← _root_.Algebra.ringChar_eq F (AdjoinRoot v)]
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one this
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  refine ⟨f, fun h => ?_, ?_⟩
  · rw [AdjoinRoot.mk_eq_zero.2 h, quadraticChar_zero] at ha; exact absurd ha (by norm_num)
  · rwa [resSq_mk, ← quadraticChar_neg_one_iff_not_isSquare]

/-- The vector of quadratic symbols at the places of `Q`. -/
def chis (Q : Finset F[X]) (f : F[X]) : Q → ZMod 2 := fun v => chi v f

/-- Simultaneous Chinese remaindering. -/
lemma crt_many (Q : Finset F[X]) (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) (r : F[X] → F[X]) :
    ∃ x : F[X], ∀ v ∈ Q, v ∣ x - r v := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v Q hv ih =>
    obtain ⟨x, hx⟩ := ih fun w hw => hQ w (mem_insert_of_mem hw)
    obtain ⟨hvi, hvm⟩ := hQ v (mem_insert_self _ _)
    have hc : IsCoprime (∏ w ∈ Q, w) v := IsCoprime.prod_left fun w hw => by
      obtain ⟨hwi, hwm⟩ := hQ w (mem_insert_of_mem hw)
      exact (hvi.coprime_iff_not_dvd.2 fun hd => hv (by
        rwa [eq_of_monic_of_associated hvm hwm (hvi.associated_of_dvd hwi hd)])).symm
    obtain ⟨a, b, hab⟩ := hc
    refine ⟨x + a * (∏ w ∈ Q, w) * (r v - x), fun w hw => ?_⟩
    rcases mem_insert.1 hw with rfl | hw
    · exact ⟨-b * (r w - x), by linear_combination (r w - x) * hab⟩
    · obtain ⟨k, hk⟩ := hx w hw
      obtain ⟨l, hl⟩ : w ∣ ∏ w ∈ Q, w := Finset.dvd_prod_of_mem (fun w : F[X] => w) hw
      exact ⟨k + a * l * (r v - x), by rw [hl]; linear_combination hk⟩

/-- A monic polynomial in any residue class. -/
lemma exists_monic_congr (M : Mon F) (x : F[X]) : ∃ c : F[X], c.Monic ∧ (M : F[X]) ∣ c - x := by
  refine ⟨M + x %ₘ (M : F[X]), M.monic.add_of_left ?_, ?_⟩
  · rw [degree_eq_natDegree M.ne]; exact res_lt M x
  · convert dvd_add (dvd_refl (M : F[X])) (res_dvd M x) using 1; ring

/-- The modulus attached to a set of places. -/
def modQ (Q : Finset F[X]) : Mon F := ∏ v ∈ Q, of v

variable {Q : Finset F[X]}

lemma dvd_modQ (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) {v : F[X]} (hv : v ∈ Q) :
    v ∣ (modQ Q : F[X]) := by
  have : (of v : F[X]) ∣ (modQ Q : F[X]) := dvd_iff.1 (dvd_prod_of_mem _ hv)
  rwa [coe_of_monic (hQ v hv).2] at this

lemma not_dvd_of_cop {v a : F[X]} (hv : Irreducible v) (h : IsCoprime a v) : ¬ v ∣ a :=
  hv.coprime_iff_not_dvd.1 h.symm

lemma chis_mul (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) {a b : F[X]}
    (ha : IsCoprime a (modQ Q : F[X])) (hb : IsCoprime b (modQ Q : F[X])) :
    chis Q (a * b) = chis Q a + chis Q b := by
  funext v
  exact chi_mul (hQ v v.2).1
    (not_dvd_of_cop (hQ v v.2).1 (ha.of_isCoprime_of_dvd_right (dvd_modQ hQ v.2)))
    (not_dvd_of_cop (hQ v v.2).1 (hb.of_isCoprime_of_dvd_right (dvd_modQ hQ v.2)))

lemma chis_congr (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) {a b : F[X]}
    (h : (modQ Q : F[X]) ∣ a - b) : chis Q a = chis Q b :=
  funext fun v => chi_congr ((dvd_modQ hQ v.2).trans h)

lemma chis_surj (hF : ringChar F ≠ 2) (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) (x : Q → ZMod 2) :
    ∃ c : F[X], c.Monic ∧ IsCoprime c (modQ Q : F[X]) ∧ chis Q c = x := by
  have key : ∀ v : F[X], ∃ r : F[X], ∀ hv : v ∈ Q, ¬ v ∣ r ∧ chi v r = x ⟨v, hv⟩ := fun v => by
    by_cases hv : v ∈ Q
    · rcases zmod2_cases (x ⟨v, hv⟩) with e | e
      · exact ⟨1, fun _ => ⟨fun h => (hQ v hv).1.not_isUnit (isUnit_of_dvd_one h),
          by rw [e, chi_eq_zero]; exact resSq_one v⟩⟩
      · obtain ⟨r, h1, h2⟩ := exists_nonsq hF (hQ v hv).1
        exact ⟨r, fun _ => ⟨h1, by rw [e, chi, ite_eq_right h2]⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose r hr using key
  obtain ⟨y, hy⟩ := crt_many Q hQ r
  obtain ⟨c, hc, hcy⟩ := exists_monic_congr (modQ Q) y
  have hcr : ∀ v ∈ Q, v ∣ c - r v := fun v hv => by
    convert dvd_add ((dvd_modQ hQ hv).trans hcy) (hy v hv) using 1; ring
  refine ⟨c, hc, ?_, funext fun v => (chi_congr (hcr v v.2)).trans (hr v v.2).2⟩
  rw [modQ, SubmonoidClass.coe_finsetProd]
  refine IsCoprime.prod_right fun v hv => ?_
  rw [coe_of_monic (hQ v hv).2]
  exact ((hQ v hv).1.coprime_iff_not_dvd.2 fun h => (hr v hv).1 ((dvd_iff_dvd_of_dvd_sub (hcr v hv)).1 h)).symm

lemma add_self_zmod2 {ι : Type} (x : ι → ZMod 2) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero _

/-- The detector of quadratic symbols at `Q` modulo a subgroup `D₀`. -/
def quadDet (Q : Finset F[X]) (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic)
    (D₀ : AddSubgroup (Q → ZMod 2)) : Detector F ((Q → ZMod 2) ⧸ D₀) where
  V := modQ Q
  W := modQ Q
  V_ne := (modQ Q).ne
  W_ne := (modQ Q).ne
  supp _ _ h := h
  det a := (chis Q a : Q → ZMod 2)
  mul a b _ _ ha hb := by rw [chis_mul hQ ha hb]; rfl
  two x := by
    induction x using QuotientAddGroup.induction_on with
    | H x => rw [← QuotientAddGroup.mk_add, add_self_zmod2]; rfl
  congr a b _ _ _ _ _ h := by rw [chis_congr hQ h]

lemma quadDet_eq_zero (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) (D₀ : AddSubgroup (Q → ZMod 2))
    (a : F[X]) : (quadDet Q hQ D₀).det a = 0 ↔ chis Q a ∈ D₀ :=
  QuotientAddGroup.eq_zero_iff _

lemma quadDet_thin (hF : ringChar F ≠ 2) (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic)
    (D₀ : AddSubgroup (Q → ZMod 2)) : (quadDet Q hQ D₀).Thin (Nat.card D₀ / 2 ^ #Q) := by
  have h := (quadDet Q hQ D₀).thin_of_surj (fun a b _ _ _ _ h => by
      change ((chis Q a : Q → ZMod 2) : (Q → ZMod 2) ⧸ D₀) = (chis Q b : Q → ZMod 2)
      rw [chis_congr hQ h]) fun x => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨c, h1, h2, rfl⟩ := chis_surj hF hQ x
    exact ⟨c, h1, h2, rfl⟩
  have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D₀
  have e2 : Nat.card (Q → ZMod 2) = 2 ^ #Q := by simp
  rw [e2] at e
  have h0 : (Nat.card D₀ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have : (Nat.card D₀ : ℝ) / 2 ^ #Q = 1 / Nat.card ((Q → ZMod 2) ⧸ D₀) := by
    rw [show (2 : ℝ) ^ #Q = ((2 ^ #Q : ℕ) : ℝ) by push_cast; rfl, e]
    push_cast
    rw [div_mul_cancel_right₀ h0, one_div]
  rwa [this]

/-! ### The subgroup `D₀` generated by finitely many elements -/

/-- The subgroup of subset sums of a finite family in an elementary abelian 2-group. -/
def sums {ι κ : Type} [Fintype κ] (g : κ → ι → ZMod 2) : AddSubgroup (ι → ZMod 2) where
  carrier := Set.range fun T : Finset κ => ∑ i ∈ T, g i
  zero_mem' := ⟨∅, by simp⟩
  add_mem' := by
    rintro _ _ ⟨T, rfl⟩ ⟨U, rfl⟩
    refine ⟨symmDiff T U, ?_⟩
    simp only
    rw [← sum_inter_add_sum_sdiff T U, ← sum_inter_add_sum_sdiff U T, inter_comm U,
      Finset.symmDiff_def, sum_union disjoint_sdiff_sdiff, add_add_add_comm, add_self_zmod2, zero_add]
  neg_mem' := by
    rintro _ ⟨T, rfl⟩
    exact ⟨T, (neg_eq_of_add_eq_zero_left (add_self_zmod2 _)).symm⟩

lemma mem_sums {ι κ : Type} [Fintype κ] (g : κ → ι → ZMod 2) (i : κ) : g i ∈ sums g :=
  ⟨{i}, by simp⟩

lemma card_sums_le {ι κ : Type} [Fintype κ] (g : κ → ι → ZMod 2) :
    Nat.card (sums g) ≤ 2 ^ Fintype.card κ := by
  rw [← Fintype.card_finset, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective
    (f := fun T : Finset κ => ∑ i ∈ T, g i))

/-- The monic primes dividing `M`. -/
def primesOf (M : F[X]) : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors M).toFinset

/-- Generators of the square classes supported on `M`: a constant `ε` and the primes of `M`. -/
def gens (ε : F) (M : F[X]) : Option (primesOf M) → F[X] := fun o => o.elim (C ε) fun p => p

/-- `D₀ = det(B₀)`. -/
def D0 (Q : Finset F[X]) (ε : F) (M : F[X]) : AddSubgroup (Q → ZMod 2) :=
  sums fun o => chis Q (gens ε M o)

lemma card_D0_le (Q : Finset F[X]) (ε : F) (M : F[X]) :
    Nat.card (D0 Q ε M) ≤ 2 ^ (#(primesOf M) + 1) := by
  have := card_sums_le fun o => chis Q (gens ε M o)
  rwa [Fintype.card_option, Fintype.card_coe] at this

lemma cop_modQ (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) {a : F[X]} (h : ∀ v ∈ Q, ¬ v ∣ a) :
    IsCoprime a (modQ Q : F[X]) := by
  rw [modQ, SubmonoidClass.coe_finsetProd]
  refine IsCoprime.prod_right fun v hv => ?_
  rw [coe_of_monic (hQ v hv).2]
  exact ((hQ v hv).1.coprime_iff_not_dvd.2 (h v hv)).symm

/-- Every polynomial supported on `M` has its symbol vector in `D₀`. -/
lemma chis_mem_D0 (hQ : ∀ v ∈ Q, Irreducible v ∧ v.Monic) {ε : F} (hε : ¬ IsSquare ε)
    {M b : F[X]} (hM : M ≠ 0) (hb : b ≠ 0) (hQM : ∀ v ∈ Q, ¬ v ∣ M)
    (hsupp : ∀ p : F[X], Irreducible p → p ∣ b → p ∣ M) : chis Q b ∈ D0 Q ε M := by
  have hcop : IsCoprime b (modQ Q : F[X]) := cop_modQ hQ fun v hv h => hQM v hv (hsupp v (hQ v hv).1 h)
  have hC : ∀ a : F, a ≠ 0 → IsCoprime (C a) (modQ Q : F[X]) := fun a ha =>
    ⟨C a⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ ha]; simp⟩
  have hsq : ∀ a : F[X], chis Q (a * a) = 0 := fun a => funext fun v =>
    chi_eq_zero.2 ⟨a, by simp⟩
  have hconst : ∀ a : F, a ≠ 0 → chis Q (C a) ∈ D0 Q ε M := fun a ha => by
    by_cases hs : IsSquare a
    · obtain ⟨s, rfl⟩ := hs; rw [C_mul, hsq]; exact zero_mem _
    · let := Fintype.ofFinite F
      have hε0 : ε ≠ 0 := fun e => hε (e ▸ IsSquare.zero)
      have : IsSquare (a * ε) := by
        rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha hε0), map_mul,
          quadraticChar_neg_one_iff_not_isSquare.2 hs, quadraticChar_neg_one_iff_not_isSquare.2 hε]
        norm_num
      obtain ⟨s, hs'⟩ := this
      have e : chis Q (C a) = chis Q (C ε) := by
        have := hsq (C s)
        rw [← C_mul, ← hs', C_mul, chis_mul hQ (hC a ha) (hC ε hε0)] at this
        rw [eq_neg_of_add_eq_zero_left this, neg_eq_of_add_eq_zero_left (add_self_zmod2 _)]
      rw [e]; exact mem_sums (fun o => chis Q (gens ε M o)) none
  have key : ∀ s : Multiset F[X], s ≤ UniqueFactorizationMonoid.normalizedFactors b →
      chis Q s.prod ∈ D0 Q ε M ∧ IsCoprime s.prod (modQ Q : F[X]) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.prod_zero]
      refine ⟨?_, isCoprime_one_left⟩
      rw [← mul_one (1 : F[X]), hsq]; exact zero_mem _
    | cons p s ih =>
      intro hs
      obtain ⟨h1, h2⟩ := ih ((Multiset.le_cons_self _ _).trans hs)
      obtain ⟨pi, pm, pd⟩ := (Polynomial.mem_normalizedFactors_iff hb).1
        (Multiset.mem_of_le hs (Multiset.mem_cons_self _ _))
      have h3 := hcop.of_isCoprime_of_dvd_left pd
      have hpM : p ∈ primesOf M := Multiset.mem_toFinset.2
        ((Polynomial.mem_normalizedFactors_iff hM).2 ⟨pi, pm, hsupp p pi pd⟩)
      rw [Multiset.prod_cons, chis_mul hQ h3 h2]
      exact ⟨add_mem (mem_sums (fun o => chis Q (gens ε M o)) (some ⟨p, hpM⟩)) h1, h3.mul_left h2⟩
  obtain ⟨h1, h2⟩ := key _ le_rfl
  rw [← leadingCoeff_mul_prod_normalizedFactors b,
    chis_mul hQ (hC _ (leadingCoeff_ne_zero.2 hb)) h2]
  exact add_mem (hconst _ (leadingCoeff_ne_zero.2 hb)) h1

end

end Polys
