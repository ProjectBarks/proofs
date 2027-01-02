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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Local.Field

@[expose] public section

set_option linter.all false

/-!
# The completion of a number field at a finite place is a local field
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

open IsDedekindDomain HeightOneSpectrum NumberField Filter Topology
open scoped WithZero
open WithZero (exp log)

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

/-- The embedding of `k` into its completion at `v`. -/
abbrev emb : k →+* v.adicCompletion k := FinitePlace.embedding v

theorem val_emb (x : k) : Valued.v (emb v x) = v.valuation k x := valuedAdicCompletion_eq_valuation' v x

theorem val_emb_int (x : 𝓞 k) : Valued.v (emb v (x : k)) = v.intValuation x := by
  rw [val_emb]; exact v.valuation_of_algebraMap x

theorem one_lt_nm : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem norm_of_val {x : v.adicCompletion k} {n : ℤ} (h : Valued.v x = exp n) :
    ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ n := by
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp

theorem norm_le_iff_val {x : v.adicCompletion k} {n : ℤ} :
    ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n ↔ Valued.v x ≤ exp n := by
  obtain ⟨y, hy⟩ := valuedAdicCompletion_surjective k v (exp n)
  rw [← norm_of_val v hy, ← hy]
  exact Valued.toNormedField.norm_le_iff

theorem norm_le_inv_pow_iff {x : v.adicCompletion k} {n : ℕ} :
    ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ n ↔ Valued.v x ≤ exp (-(n : ℤ)) := by
  rw [← norm_le_iff_val, zpow_neg, zpow_natCast, inv_pow]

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
  have hr : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_nm v)
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact ((norm_le_inv_pow_iff v).2 (key N n hn)).trans_lt hN
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun i => (norm_le_inv_pow_iff v).1 ?_⟩
  refine le_of_tendsto ((hx.sub_const (f i)).norm) ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (norm_le_inv_pow_iff v).2 (key i j hj)

/-- Every local integer is congruent modulo `v ^ n` to a global integer. -/
theorem exists_int_near {x : v.adicCompletion k} (hx : Valued.v x ≤ 1) (n : ℕ) :
    ∃ a : 𝓞 k, Valued.v (emb v (a : k) - x) ≤ exp (-(n : ℤ)) := by
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ n :=
    pow_pos (inv_pos.2 (zero_lt_one.trans (one_lt_nm v))) _
  obtain ⟨y, hy⟩ := (denseRange_algebraMap (K := k) v).exists_dist_lt x hpos
  change dist x (emb v y) < _ at hy
  rw [dist_comm, dist_eq_norm] at hy
  have hy' := (norm_le_inv_pow_iff v).1 hy.le
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← val_emb, ← sub_add_cancel (emb v y) x]
    refine (Valuation.map_add _ _ _).trans (max_le (hy'.trans ?_) hx)
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy1
    (Units.mk0 (exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (emb v y), ← map_sub]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ hy')
  rw [val_emb]; exact ha.le

instance finite_quot : Finite (𝓞 k ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

theorem val_sub_lt_one_iff (a c : 𝓞 k) :
    Valued.v (emb v (a : k) - emb v (c : k)) < 1 ↔
      Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal c := by
  rw [← map_sub, show (a : k) - c = ((a - c : 𝓞 k) : k) by simp, val_emb_int,
    intValuation_lt_one_iff_mem, Ideal.Quotient.eq]

theorem val_le_exp_neg_one {γ : ℤᵐ⁰} (h : γ < 1) : γ ≤ exp (-1) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]; simpa using h

theorem lt_one_of_le_exp_neg_one {γ : ℤᵐ⁰} (h : γ ≤ exp (-1)) : γ < 1 :=
  h.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)

instance : LField (v.adicCompletion k) where
  val := Valued.v
  unif := emb v (v.valuation_exists_uniformizer k).choose
  val_unif := (val_emb v _).trans (v.valuation_exists_uniformizer k).choose_spec
  charZero := charZero_of_injective_ringHom (emb v).injective
  complete := adic_complete v
  finite_res := by
    classical
    have := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
    refine ⟨Finset.univ.image fun r : 𝓞 k ⧸ v.asIdeal => emb v ((Quotient.out r : 𝓞 k) : k),
      fun x hx => ?_⟩
    obtain ⟨a, ha⟩ := exists_int_near v hx 1
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Ideal.Quotient.mk v.asIdeal a)), ?_⟩
    have h2 := (val_sub_lt_one_iff v a (Quotient.out (Ideal.Quotient.mk v.asIdeal a))).2
      (Ideal.Quotient.mk_out _).symm
    rw [← sub_add_sub_cancel _ (emb v (a : k))]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h2)
    rw [Valuation.map_sub_swap]
    exact lt_one_of_le_exp_neg_one (by simpa using ha)

theorem vl_adic (x : v.adicCompletion k) : vl x = Valued.v x := rfl

theorem sm_adic {n : ℤ} {x : v.adicCompletion k} : Sm n x ↔ Valued.v x ≤ exp (-n) := Iff.rfl

theorem sm_iff_norm {n : ℤ} {x : v.adicCompletion k} :
    Sm n x ↔ ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-n) := (norm_le_iff_val v).symm

theorem sm_iff_norm_nat {n : ℕ} {x : v.adicCompletion k} :
    Sm n x ↔ ‖x‖ ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ n := (norm_le_inv_pow_iff v).symm

theorem vl_eq_one_iff_norm {x : v.adicCompletion k} : vl x = 1 ↔ ‖x‖ = 1 := by
  have := norm_le_iff_val v (x := x) (n := 0)
  rw [zpow_zero, WithZero.exp_zero] at this
  rw [le_antisymm_iff, le_antisymm_iff (a := ‖x‖), this]
  exact and_congr_right fun _ => Valued.toNormedField.one_le_norm_iff.symm

theorem sm_emb_int {n : ℕ} {a : 𝓞 k} : Sm n (emb v (a : k)) ↔ a ∈ v.asIdeal ^ n := by
  rw [sm_adic, val_emb_int, intValuation_le_pow_iff_mem]

theorem sm_one_emb_int {a : 𝓞 k} : Sm 1 (emb v (a : k)) ↔ a ∈ v.asIdeal := by
  rw [sm_one_iff, vl_adic, val_emb_int, intValuation_lt_one_iff_mem]

theorem sm_zero_emb_int (a : 𝓞 k) : Sm 0 (emb v (a : k)) :=
  Sm.of_le_one (by rw [vl_adic, val_emb_int]; exact v.intValuation_le_one a)

theorem vl_emb_int_eq_one {a : 𝓞 k} : vl (emb v (a : k)) = 1 ↔ a ∉ v.asIdeal := by
  rw [vl_adic, val_emb_int, intValuation_eq_one_iff]

theorem sm_emb {n : ℤ} {x : k} : Sm n (emb v x) ↔ v.valuation k x ≤ exp (-n) := by
  rw [sm_adic, val_emb]

/-- The residue field has `Nm(v)` elements. -/
theorem q_adic : q (v.adicCompletion k) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, q]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun r : 𝓞 k ⧸ v.asIdeal => red (emb v ((Quotient.out r : 𝓞 k) : k))) ⟨?_, ?_⟩)
  · intro r s h
    have h' := sm_one_iff.1 ((red_eq_iff (sm_zero_emb_int v _) (sm_zero_emb_int v _)).1 h)
    rw [vl_adic, val_sub_lt_one_iff, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at h'
    exact h'
  · intro s
    obtain ⟨a, ha⟩ := exists_int_near v (sm_lift s).le_one 1
    refine ⟨Ideal.Quotient.mk v.asIdeal a, ?_⟩
    change red _ = s
    rw [← red_lift s, red_eq_iff (sm_zero_emb_int v _) (sm_lift s)]
    refine sm_trans (y := emb v (a : k)) (sm_one_iff.2 ?_) (by simpa [sm_adic] using ha)
    exact (val_sub_lt_one_iff v _ a).2 (Ideal.Quotient.mk_out _)

theorem sm_one_natCast_adic {n : ℕ} :
    Sm 1 (n : v.adicCompletion k) ↔ (n : 𝓞 k) ∈ v.asIdeal := by
  have := sm_one_emb_int v (a := (n : 𝓞 k))
  simpa using this

theorem rc_dvd_iff {n : ℕ} : rc (v.adicCompletion k) ∣ n ↔ (n : 𝓞 k) ∈ v.asIdeal := by
  rw [← sm_one_natCast (F := v.adicCompletion k), sm_one_natCast_adic]

theorem rc_mem : ((rc (v.adicCompletion k) : ℕ) : 𝓞 k) ∈ v.asIdeal := (rc_dvd_iff v).1 dvd_rfl

theorem rc_eq {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 k) ∈ v.asIdeal) :
    rc (v.adicCompletion k) = p :=
  (Nat.prime_dvd_prime_iff_eq (Fact.out : (rc (v.adicCompletion k)).Prime) hp).1
    ((rc_dvd_iff v).2 h)

theorem rc_ne_two_iff : rc (v.adicCompletion k) ≠ 2 ↔ (2 : 𝓞 k) ∉ v.asIdeal := by
  rw [Ne, ← Nat.prime_dvd_prime_iff_eq (Fact.out : (rc (v.adicCompletion k)).Prime)
    Nat.prime_two, rc_dvd_iff]; simp

end GapTheory.QF.Local

end
