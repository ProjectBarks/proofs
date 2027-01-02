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

public import ThinPart.LevelTheory.FiltGroup

@[expose] public section

set_option linter.all false

/-!
# Lemma 6.2 for a filtered group
-/

namespace LevelTheory

open Finset Real

noncomputable section

namespace FiltGroup

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {S : FiltLie F V}
  {G : Type*} [Group G] [Fintype G] (Φ : FiltGroup S G)

/-- The additional input at a good place. -/
structure Good (D : ℝ) : Prop where
  /-- Landazuri–Seitz: nontrivial characters of `G ⧸ Q j₀` have degree at least `D`. -/
  ls : ∀ i : Irr G, i ≠ triv G → TrivOn i (Φ.Q Φ.j₀) → D ≤ deg i
  /-- Successive layers are abelian. -/
  abel : ∀ n : ℕ, Φ.j₀ < n → (n : ℤ) ≤ 2 * (n - 1) - Φ.κ₁
  /-- `Q j₀` acts trivially on successive layers. -/
  central : ∀ n : ℕ, Φ.j₀ < n → ∀ g ∈ Φ.Q Φ.j₀, ∀ h ∈ Φ.Q ((n : ℤ) - 1),
    h⁻¹ * (g * h * g⁻¹) ∈ Φ.Q n
  /-- `G` has no coinvariants on successive layers. -/
  coinv : ∀ n : ℕ, Φ.j₀ < n → Φ.Q ((n : ℤ) - 1) ≤ Subgroup.closure
    ((Φ.Q n : Set G) ∪ {c | ∃ g : G, ∃ h ∈ Φ.Q ((n : ℤ) - 1), c = h⁻¹ * (g * h * g⁻¹)})

variable {Φ}

/-- First half of Lemma 6.2. -/
theorem Good.le_deg {D : ℝ} (hG : Φ.Good D) {i : Irr G} (hi : i ≠ triv G) : D ≤ deg i := by
  obtain ⟨h0, h1⟩ := Φ.level_spec i
  rcases h0.eq_or_lt with he | hlt
  · exact hG.ls i hi (he ▸ h1)
  have h2 := Φ.not_trivOn_pred hlt
  set n := Φ.level i with hndef
  have ht : (Φ.j₀ : ℤ) ≤ n - 1 := by omega
  have htn : (n : ℤ) - 1 ≤ n := by omega
  have hn := hG.abel n hlt
  have := Fintype.ofFinite (G ⧸ Φ.Q n)
  have := Fintype.ofFinite (Φ.Ab ht htn hn)
  obtain ⟨i', e⟩ := exists_descend _ h1
  have hd : deg i' = deg i := deg_eq_of_chi_one (by rw [← QuotientGroup.mk_one, e, chi_one])
  set N := Φ.abN ht htn hn with hN
  obtain ⟨j, hj⟩ := N.exists_mult_ne_zero i'
  have hsurj : ∀ a, ∃ h ∈ Φ.Q ((n : ℤ) - 1), N.φ a = h := fun a => by
    obtain ⟨x, hx, rfl⟩ := Φ.ex_surj ht htn hn a
    exact ⟨_, Φ.exp_mem ht hx, Φ.abN_ex ht htn hn hx⟩
  have hle : Φ.Q Φ.j₀ ≤ (N.stab j).comap (QuotientGroup.mk' (Φ.Q n)) := by
    intro g hg
    refine N.mem_stab.2 fun a => ?_
    obtain ⟨h, hh, ea⟩ := hsurj a
    congr 1
    refine N.inj ?_
    rw [N.compat, ea, eq_comm]
    exact QuotientGroup.eq.2 (hG.central n hlt g hg h hh)
  have hne : (N.stab j).comap (QuotientGroup.mk' (Φ.Q n)) ≠ ⊤ := by
    intro htop
    have hfix : ∀ g a, chi j (N.act g a) = chi j a := fun g => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      exact N.mem_stab.1 (show g ∈ (N.stab j).comap (QuotientGroup.mk' (Φ.Q n)) from
        htop ▸ Subgroup.mem_top g)
    let K : Subgroup G := ((linChar j).ker.map N.φ).comap (QuotientGroup.mk' (Φ.Q n))
    have hK : Φ.Q ((n : ℤ) - 1) ≤ K := (hG.coinv n hlt).trans <| (Subgroup.closure_le _).2 <| by
      rintro c (hc | ⟨g, h, hh, rfl⟩)
      · exact ⟨1, one_mem _, by rw [map_one, eq_comm]; exact (QuotientGroup.eq_one_iff _).2 hc⟩
      · obtain ⟨x, hx, rfl⟩ := Φ.surj ht hh
        set a := Φ.ex ht htn hn x
        refine ⟨a⁻¹ * N.act g a, ?_, ?_⟩
        · change linChar j _ = 1
          rw [map_mul, linChar_apply j (N.act g a), hfix, ← linChar_apply, ← map_mul,
            inv_mul_cancel, map_one]
        · rw [map_mul, map_inv, N.compat, Φ.abN_ex ht htn hn hx]; rfl
    refine h2 fun h hh => ?_
    obtain ⟨a, ha, ea⟩ := hK hh
    rw [← e, ← hd, ← show N.φ a = h from ea]
    exact N.chi_eq_deg_of_mult hj fun g => by rw [hfix]; exact ha
  obtain ⟨k, hk, hk0, hkd⟩ := exists_deg_lt_index _ _ hle hne
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)] at hkd
  exact (hG.ls k hk hk0).trans (by exact_mod_cast (hkd.trans_le (N.index_stab_le hj)).le.trans hd.le)

open scoped Classical in
/-- Second half of Lemma 6.2, in explicit form. -/
theorem Good.zeta_le {D : ℝ} (hG : Φ.Good D) (hD : 0 < D) {q : ℕ} (hq2 : 2 ≤ q)
    (hq : ∀ a : ℕ, S.Scalars a (Fin (q ^ a))) {C K σ : ℝ} (hσ : 0 ≤ σ)
    (hCσ : C + 1 ≤ σ / 32)
    (hidx : ∀ n : ℕ, Φ.j₀ ≤ n → ((Φ.Q n).index : ℝ) ≤ (q : ℝ) ^ (C * (n + K))) :
    zeta G σ ≤ 1 + (q : ℝ) ^ (C * (Φ.thresh + K)) * D ^ (-σ) +
      2 * (q : ℝ) ^ (C * K) * (q : ℝ) ^ (-(σ / 32) * Φ.thresh) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  rw [zeta, ← add_sum_erase _ _ (mem_univ (triv G)), deg_triv, Nat.cast_one, one_rpow, add_assoc,
    ← sum_filter_add_sum_filter_not _ fun i => Φ.level i < Φ.thresh]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · calc _ ≤ ∑ _i ∈ (univ.erase (triv G)).filter fun i => Φ.level i < Φ.thresh, D ^ (-σ) :=
          sum_le_sum fun i hi => rpow_le_rpow_of_nonpos hD
            (hG.le_deg (ne_of_mem_erase (mem_filter.1 hi).1)) (by linarith)
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (hidx Φ.thresh (by unfold thresh; omega)))
            (by positivity)
          exact Nat.cast_le.2 (Φ.card_level_le (n := Φ.thresh) _ fun i hi => (mem_filter.1 hi).2.le)
  · set s := (univ.erase (triv G)).filter fun i => ¬ Φ.level i < Φ.thresh
    have hs : ∀ i ∈ s, Φ.thresh ≤ Φ.level i := fun i hi => not_lt.1 (mem_filter.1 hi).2
    have htail := Φ.tail_le hq2 hq (σ := σ / 2) (by linarith) (by linarith) hidx s hs
    calc ∑ i ∈ s, (deg i : ℝ) ^ (-σ)
        ≤ ∑ i ∈ s, (q : ℝ) ^ (-(σ / 32) * Φ.thresh) * (deg i : ℝ) ^ (-(σ / 2)) := by
          refine sum_le_sum fun i hi => ?_
          have hd : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
          rw [show -σ = -(σ / 2) + -(σ / 2) by ring, rpow_add hd]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hdeg : (q : ℝ) ^ ((Φ.thresh : ℝ) / 16) ≤ deg i :=
            le_trans (rpow_le_rpow_of_exponent_le (by linarith)
              (by gcongr; exact_mod_cast hs i hi)) (Φ.rpow_le_deg hq2 hq (hs i hi))
          refine le_trans (rpow_le_rpow_of_nonpos (by positivity) hdeg (by linarith)) ?_
          rw [← rpow_mul hq0.le]; apply le_of_eq; congr 1; ring
      _ = (q : ℝ) ^ (-(σ / 32) * Φ.thresh) * ∑ i ∈ s, (deg i : ℝ) ^ (-(σ / 2)) :=
          (mul_sum _ _ _).symm
      _ ≤ (q : ℝ) ^ (-(σ / 32) * Φ.thresh) * (2 * (q : ℝ) ^ (C * K)) := by gcongr
      _ = _ := by ring

end FiltGroup

/-- Choice of the exponent `σ` and the threshold `q₀` in Lemma 6.2. For `q ≥ q₀`, `D ≥ c q` and
`1 ≤ T ≤ T₀`, the bound of `FiltGroup.Good.zeta_le` is at most `1 + q⁻²`. -/
theorem exists_good_params {c C K T₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T₀) :
    ∃ σ q₀ : ℝ, 0 ≤ σ ∧ C + 1 ≤ σ / 32 ∧ 2 ≤ q₀ ∧ ∀ q D T : ℝ, q₀ ≤ q → c * q ≤ D → 1 ≤ T →
      T ≤ T₀ → q ^ (C * (T + K)) * D ^ (-σ) + 2 * q ^ (C * K) * q ^ (-(σ / 32) * T) ≤ q ^ (-2 : ℝ) := by
  set σ := 32 * (C * (T₀ + K + 1) + 4) with hσ
  have hA : 0 ≤ C * (T₀ + K + 1) := by positivity
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  refine ⟨σ, max 4 (c⁻¹ ^ 2), hσ0, by rw [hσ]; nlinarith, le_trans (by norm_num) (le_max_left _ _),
    fun q D T hq hD hT1 hT2 => ?_⟩
  have hq4 : 4 ≤ q := (le_max_left _ _).trans hq
  have hq0 : 0 < q := by linarith
  have hsq : c⁻¹ ≤ q ^ (1 / 2 : ℝ) := by
    rw [← sqrt_eq_rpow]
    exact le_sqrt_of_sq_le ((le_max_right _ _).trans hq)
  have hhalf : q ^ (1 / 2 : ℝ) ≤ D := by
    refine le_trans ?_ hD
    calc q ^ (1 / 2 : ℝ) = c * (c⁻¹ * q ^ (1 / 2 : ℝ)) := by field_simp
      _ ≤ c * (q ^ (1 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) := by gcongr
      _ = c * q := by rw [← rpow_add hq0]; norm_num
  have h1 : q ^ (C * (T + K)) * D ^ (-σ) ≤ q ^ (-3 : ℝ) := by
    calc _ ≤ q ^ (C * (T + K)) * (q ^ (1 / 2 : ℝ)) ^ (-σ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith))
            (by positivity)
      _ = q ^ (C * (T + K) + 1 / 2 * -σ) := by rw [← rpow_mul hq0.le, ← rpow_add hq0]
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) (by rw [hσ]; nlinarith)
  have h2 : q ^ (C * K) * q ^ (-(σ / 32) * T) ≤ q ^ (-3 : ℝ) := by
    rw [← rpow_add hq0]
    refine rpow_le_rpow_of_exponent_le (by linarith) ?_
    have : σ / 32 = C * (T₀ + K + 1) + 4 := by rw [hσ]; ring
    rw [this]; nlinarith
  have h3 : q ^ (-2 : ℝ) = q * q ^ (-3 : ℝ) := by
    nth_rw 2 [← rpow_one q]; rw [← rpow_add hq0]; norm_num
  have h4 : 0 ≤ q ^ (-3 : ℝ) := by positivity
  rw [h3]; nlinarith

end

end LevelTheory
