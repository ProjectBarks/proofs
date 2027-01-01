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

public import FunctionFieldKernel.Local.Field

/-!
# Adic completions of Dedekind domains with finite residue fields are local fields
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

open IsDedekindDomain HeightOneSpectrum Filter Topology
open scoped WithZero
open WithZero (exp log)

variable {R : Type} [CommRing R] [IsDedekindDomain R] {k : Type} [Field k] [Algebra R k]
  [IsFractionRing R k] (v : HeightOneSpectrum R)

variable (k) in
/-- The embedding of `k` into its completion at `v`. -/
abbrev emb : k →+* v.adicCompletion k := algebraMap k _

theorem val_emb (x : k) : Valued.v (emb k v x) = v.valuation k x :=
  valuedAdicCompletion_eq_valuation' v x

theorem val_emb_int (x : R) : Valued.v (emb k v (algebraMap R k x)) = v.intValuation x := by
  rw [val_emb]; exact v.valuation_of_algebraMap x

theorem lt_one_of_le_exp_neg_one {γ : ℤᵐ⁰} (h : γ ≤ exp (-1)) : γ < 1 :=
  h.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)

/-- Every radius dominates some `exp (-n)`. -/
theorem exists_exp_lt (γ : (Valued.v : Valuation (v.adicCompletion k) ℤᵐ⁰).ValueGroup₀ˣ) :
    ∃ n : ℕ, ∀ x : v.adicCompletion k, Valued.v x ≤ exp (-(n : ℤ)) →
      Valued.v.restrict x < γ.1 := by
  obtain ⟨y, hy⟩ := valuedAdicCompletion_surjective k v (exp (-1))
  obtain ⟨n, hn⟩ := ((Valued.hasBasis_nhds_zero _ _).tendsto_right_iff.1
    (Valued.tendsto_zero_pow_of_le_exp_neg_one hy.le) γ trivial).exists
  refine ⟨n, fun x hx => lt_of_le_of_lt (Valuation.restrict_le_iff _ |>.2 ?_) hn⟩
  rwa [map_pow, hy, ← WithZero.exp_nsmul, show n • (-1 : ℤ) = -n by simp]

theorem adic_complete (f : ℕ → v.adicCompletion k)
    (hf : ∀ i : ℕ, Valued.v (f (i + 1) - f i) ≤ exp (-(i : ℤ))) :
    ∃ x, ∀ i : ℕ, Valued.v (x - f i) ≤ exp (-(i : ℤ)) := by
  have key : ∀ i j, i ≤ j → Valued.v (f j - f i) ≤ exp (-(i : ℤ)) := by
    intro i j hij
    induction hij with
    | refl => simp
    | @step j hij ih =>
      have : i ≤ j := hij
      have h1 : Valued.v (f (j + 1) - f j) ≤ exp (-(i : ℤ)) :=
        (hf j).trans (WithZero.exp_le_exp.2 (by omega))
      rw [← sub_add_sub_cancel _ (f j)]
      exact (Valuation.map_add _ _ _).trans (max_le h1 ih)
  have hc : CauchySeq f := by
    refine Valued.cauchy_iff.2 ⟨inferInstance, fun γ => ?_⟩
    obtain ⟨N, hN⟩ := exists_exp_lt v γ
    refine ⟨f '' Set.Ici N, image_mem_map (Ici_mem_atTop N), ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [← sub_sub_sub_cancel_right _ _ (f N)]
    exact hN _ ((Valuation.map_sub _ _ _).trans (max_le (key N j hj) (key N i hi)))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun i => ?_⟩
  obtain ⟨y, hy⟩ := valuedAdicCompletion_surjective k v (exp (-(i : ℤ)))
  rw [← hy, ← Valuation.restrict_le_iff]
  refine (Valued.isClosed_closedBall _ _).mem_of_tendsto (hx.sub_const (f i)) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [Valuation.restrict_le_iff, hy]; exact key i j hj

theorem exists_near (x : v.adicCompletion k) (n : ℤ) :
    ∃ y : k, Valued.v (emb k v y - x) < exp n := by
  obtain ⟨z, hz⟩ := valuedAdicCompletion_surjective k v (exp n)
  have hz0 : (Valued.v.restrict z) ≠ 0 := by
    rw [Ne, ← map_zero (Valued.v.restrict (R := v.adicCompletion k)),
      ← (Valuation.isEquiv_restrict _).eq_iff, hz, map_zero]
    exact WithZero.exp_ne_zero
  obtain ⟨y, hy⟩ := (denseRange_algebraMap (K := k) v).mem_nhds (x := x)
    (s := {w | Valued.v (w - x) < exp n}) (Valued.mem_nhds.2 ⟨Units.mk0 _ hz0, fun w hw => by
      change Valued.v (w - x) < _
      rwa [← hz, ← Valuation.restrict_lt_iff]⟩)
  exact ⟨y, hy⟩

/-- Every local integer is congruent modulo `v ^ n` to a global integer. -/
theorem exists_int_near {x : v.adicCompletion k} (hx : Valued.v x ≤ 1) (n : ℕ) :
    ∃ a : R, Valued.v (emb k v (algebraMap R k a) - x) ≤ exp (-(n : ℤ)) := by
  obtain ⟨y, hy⟩ := exists_near v x (-(n : ℤ))
  have hy' := hy.le
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← val_emb, ← sub_add_cancel (emb k v y) x]
    refine (Valuation.map_add _ _ _).trans (max_le (hy'.trans ?_) hx)
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy1
    (Units.mk0 (exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (emb k v y), ← map_sub]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ hy')
  rw [val_emb]; exact ha.le

theorem val_sub_lt_one_iff (a c : R) :
    Valued.v (emb k v (algebraMap R k a) - emb k v (algebraMap R k c)) < 1 ↔
      Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal c := by
  rw [← map_sub, ← map_sub, val_emb_int, intValuation_lt_one_iff_mem, Ideal.Quotient.eq]

/-- Nonzero quotients of `F[T]` are finite. -/
scoped instance finite_quot_poly {F : Type} [Field F] [Finite F] (v : HeightOneSpectrum (Polynomial F)) :
    Finite (Polynomial F ⧸ v.asIdeal) := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
  have hg0 : g ≠ 0 := by rintro rfl; exact v.ne_bot (by simpa using hg)
  have : Module.Finite F (Polynomial F ⧸ v.asIdeal) := by
    rw [hg]; exact (AdjoinRoot.powerBasis hg0).finite
  exact Module.finite_of_finite F

variable [Finite (R ⧸ v.asIdeal)]

instance : LField (v.adicCompletion k) where
  val := Valued.v
  unif := emb k v (v.valuation_exists_uniformizer k).choose
  val_unif := (val_emb v _).trans (v.valuation_exists_uniformizer k).choose_spec
  complete := adic_complete v
  finite_res := by
    classical
    have := Fintype.ofFinite (R ⧸ v.asIdeal)
    refine ⟨Finset.univ.image fun r : R ⧸ v.asIdeal =>
      emb k v (algebraMap R k (Quotient.out r : R)), fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := exists_int_near v hx 1
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Ideal.Quotient.mk v.asIdeal a)), ?_⟩
    have h2 := (val_sub_lt_one_iff (k := k) v a (Quotient.out (Ideal.Quotient.mk v.asIdeal a))).2
      (Ideal.Quotient.mk_out _).symm
    rw [← sub_add_sub_cancel _ (emb k v (algebraMap R k a))]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h2)
    rw [Valuation.map_sub_swap]
    exact lt_one_of_le_exp_neg_one (by simpa using ha)

theorem vl_adic (x : v.adicCompletion k) : vl x = Valued.v x := rfl

theorem sm_adic {n : ℤ} {x : v.adicCompletion k} : Sm n x ↔ Valued.v x ≤ exp (-n) := Iff.rfl

theorem sm_emb_int {n : ℕ} {a : R} : Sm n (emb k v (algebraMap R k a)) ↔ a ∈ v.asIdeal ^ n := by
  rw [sm_adic, val_emb_int, intValuation_le_pow_iff_mem]

theorem sm_one_emb_int {a : R} : Sm 1 (emb k v (algebraMap R k a)) ↔ a ∈ v.asIdeal := by
  rw [sm_one_iff, vl_adic, val_emb_int, intValuation_lt_one_iff_mem]

theorem sm_zero_emb_int (a : R) : Sm 0 (emb k v (algebraMap R k a)) :=
  Sm.of_le_one (by rw [vl_adic, val_emb_int]; exact v.intValuation_le_one a)

theorem vl_emb_int_eq_one {a : R} : vl (emb k v (algebraMap R k a)) = 1 ↔ a ∉ v.asIdeal := by
  rw [vl_adic, val_emb_int, intValuation_eq_one_iff]

theorem sm_emb {n : ℤ} {x : k} : Sm n (emb k v x) ↔ v.valuation k x ≤ exp (-n) := by
  rw [sm_adic, val_emb]

/-- The residue field has `|R / v|` elements. -/
theorem q_adic : q (v.adicCompletion k) = Nat.card (R ⧸ v.asIdeal) := by
  rw [q]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun r : R ⧸ v.asIdeal => red (emb k v (algebraMap R k (Quotient.out r : R)))) ⟨?_, ?_⟩)
  · intro r s h
    have h' := sm_one_iff.1 ((red_eq_iff (sm_zero_emb_int v _) (sm_zero_emb_int v _)).1 h)
    rw [vl_adic, val_sub_lt_one_iff, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at h'
    exact h'
  · intro s
    obtain ⟨a, ha⟩ := exists_int_near v (sm_lift s).le_one 1
    refine ⟨Ideal.Quotient.mk v.asIdeal a, ?_⟩
    change red _ = s
    rw [← red_lift s, red_eq_iff (sm_zero_emb_int v _) (sm_lift s)]
    refine sm_trans (y := emb k v (algebraMap R k a)) (sm_one_iff.2 ?_)
      (by simpa [sm_adic] using ha)
    exact (val_sub_lt_one_iff v _ a).2 (Ideal.Quotient.mk_out _)

theorem sm_one_natCast_adic {n : ℕ} :
    Sm 1 (n : v.adicCompletion k) ↔ (n : R) ∈ v.asIdeal := by
  have := sm_one_emb_int (k := k) v (a := (n : R))
  simpa using this

theorem rc_dvd_iff {n : ℕ} : rc (v.adicCompletion k) ∣ n ↔ (n : R) ∈ v.asIdeal := by
  rw [← sm_one_natCast (F := v.adicCompletion k), sm_one_natCast_adic]

theorem rc_ne_two_iff : rc (v.adicCompletion k) ≠ 2 ↔ (2 : R) ∉ v.asIdeal := by
  rw [Ne, ← Nat.prime_dvd_prime_iff_eq (Fact.out : (rc (v.adicCompletion k)).Prime)
    Nat.prime_two, rc_dvd_iff]; simp

end LocalGroup

end
