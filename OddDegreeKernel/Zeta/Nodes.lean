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

public import OddDegreeKernel.Zeta.Frob
import all OddDegreeKernel.Zeta.Frob

/-! # Nodes for the determinant and the bound for one Frobenius element -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open NumberField Module Finset Ideal Real

noncomputable section

/-- The least `T` with `R ≤ T ^ n`. -/
theorem exists_side {n R : ℕ} (hn : 0 < n) (hR : 1 ≤ R) :
    ∃ T : ℕ, 1 ≤ T ∧ R ≤ T ^ n ∧ T ^ n ≤ 2 ^ n * R := by
  have hex : ∃ T : ℕ, R ≤ T ^ n := ⟨R, Nat.le_self_pow hn.ne' R⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega, zero_pow hn.ne'] at this; omega
  · rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact (Nat.pow_le_pow_left (by omega) n).trans (Nat.le_mul_of_pos_right _ hR)
    · have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      calc _ ≤ (2 * (Nat.find hex - 1)) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (not_le.1 h1).le

variable {K : Type} [Field K] [NumberField K]

theorem exists_ab_smul (σ : K ≃ₐ[ℚ] K) (w : InfinitePlace K) :
    ∃ v : InfinitePlace K, ∀ x : 𝓞 K, ab w (σ • x) = ab v x :=
  ⟨InfinitePlace.mk (w.embedding.comp σ.toAlgHom.toRingHom), fun x => by rw [← norm_emb]; rfl⟩

/-- The additive error in the size of the nodes. -/
def nodeE (g : ℕ) (H : ℝ) : ℝ := g * log (2 * 2 * (g * H))

theorem one_le_nodeV {H : ℝ} (hH : 1 ≤ H) : 1 ≤ (finrank ℚ K : ℝ) * H :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast finrank_pos) hH

theorem nodeE_nonneg {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 1 ≤ H) : 0 ≤ nodeE g H :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg) hH)))

/-- **Mass bound for one automorphism.** -/
theorem qmass_le_of_frob {b : Fin (finrank ℚ K) → 𝓞 K}
    (hli : LinearIndependent ℚ fun i => algebraMap (𝓞 K) K (b i)) {H : ℝ} (hH : 1 ≤ H)
    (hb : ∀ i w, ab w (b i) ≤ H) {n S : ℕ} (hn : 1 ≤ n) (hS : 64 * n * finrank ℚ K ≤ S)
    (σ : K ≃ₐ[ℚ] K) (P : Finset (Ideal (𝓞 K)))
    (hP : ∀ q ∈ P, Prime q ∧ rp q ≤ 64 * n * finrank ℚ K * S ∧ Frob q σ) :
    2 * n * qmass P ≤ (2 * n + 1) * log (64 * n * finrank ℚ K * S : ℕ) +
      4 * n * (nodeE (finrank ℚ K) H + 2 * (64 * n * finrank ℚ K) * finrank ℚ K) := by
  let g := finrank ℚ K
  have hg : 0 < g := finrank_pos
  let R := 64 * n * g * S
  have hc : 0 < 64 * n * g := Nat.mul_pos (by omega) hg
  have hR : 0 < R := Nat.mul_pos hc (hc.trans_le hS)
  have hSR : S ≤ R := Nat.le_mul_of_pos_left _ hc
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_side (R := 2 * R) hg (by omega)
  have hV := one_le_nodeV (K := K) hH
  let x : (Fin g → Fin T) → 𝓞 K := fun a => comb b fun i => a i
  have hx : Function.Injective x := fun a a' h => by
    have key : ∀ a : Fin g → Fin T, algebraMap (𝓞 K) K (x a) =
        ∑ i, (((a i : ℕ) : ℚ)) • algebraMap (𝓞 K) K (b i) := fun a => by
      simp [x, comb, Rat.smul_def]; rfl
    have h' := congrArg (algebraMap (𝓞 K) K) h
    rw [key, key, ← sub_eq_zero, ← sum_sub_distrib] at h'
    simp only [← sub_smul] at h'
    funext i
    have := sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h' i)
    exact Fin.ext (by exact_mod_cast this)
  have hxb : ∀ a v, ab v (x a) ≤ T * (g * H) := fun a v => by
    have := ab_comb_le (T := T) (a := fun i => (a i : ℕ)) hb (mem_box.2 fun i => (a i).2) v
    rw [Fintype.card_fin] at this; exact this
  have hcard : R + S ≤ Fintype.card (Fin g → Fin T) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨f, hf⟩ := exists_minor_ne_zero (w := fun a => σ • x a) hcard hx
    ((MulAction.injective σ).comp hx)
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hU1 : (1 : ℝ) ≤ T * (g * H) := one_le_mul_of_one_le_of_one_le hT1' hV
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hUn : ((T : ℝ) * (g * H)) ^ g ≤ (2 * 2 * (g * H)) ^ g * R := by
    have h3 : (T : ℝ) ^ g ≤ 2 ^ g * (2 * R) := by exact_mod_cast hT3
    have h4 : (2 : ℝ) ≤ 2 ^ g := le_self_pow₀ one_le_two hg.ne'
    calc _ = (T : ℝ) ^ g * (g * H) ^ g := mul_pow _ _ _
      _ ≤ 2 ^ g * (2 ^ g * R) * (g * H) ^ g := by gcongr; exact h3.trans (by gcongr)
      _ = _ := by rw [mul_pow (2 * 2), mul_pow 2]; ring
  have hlog : g * log (T * (g * H)) ≤ log R + nodeE g H := by
    have := log_le_log (by positivity) hUn
    rw [log_mul (by positivity) hR0.ne', log_pow, log_pow] at this
    rw [nodeE]; linarith
  refine qmass_le hn hS hU1 (nodeE_nonneg hg hH) hlog hxb (fun a v => ?_) hf P
    fun q hq => ⟨(hP q hq).1, (hP q hq).2.1, fun a => (hP q hq).2.2 _⟩
  obtain ⟨v', hv'⟩ := exists_ab_smul σ v
  rw [hv']; exact hxb a v'

end

end CountPart.Zeta
