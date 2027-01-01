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

public import OddDegreeKernel.Zeta.Nodes
import all OddDegreeKernel.Zeta.Nodes

/-! # Splitting the mass of rational primes -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta

open NumberField Module Finset Ideal Real
open scoped Pointwise

noncomputable section

theorem ab_prod_le {K : Type} [Field K] [NumberField K] {α : Type*} (w : InfinitePlace K)
    (s : Finset α) (f : α → 𝓞 K) {c : ℝ} (h : ∀ a ∈ s, ab w (f a) ≤ c) :
    ab w (∏ a ∈ s, f a) ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ab]
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, ab_mul, pow_succ']
    have h1 := h a (mem_insert_self _ _)
    exact mul_le_mul h1 (ih fun b hb => h b (mem_insert_of_mem hb)) (ab_nonneg _ _)
      ((ab_nonneg _ _).trans h1)

/-- Bound for the mass of the primes at which two conjugates agree. -/
def badE (n g : ℕ) (D : ℝ) : ℝ := g * ((n * n : ℕ) * log (2 * primB n D))

/-- The total additive error charged to one automorphism. -/
def autE (n g : ℕ) (D : ℝ) : ℝ := nodeE g (basB n D) + 2 * (64 * n * g) * g

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]

namespace Clo

variable (c : Clo L K)

/-- The conjugate of `θ` under `φ`. -/
def t (φ : L →ₐ[ℚ] K) : 𝓞 K := im φ c.θ

theorem t_inj : Function.Injective c.t := fun φ ψ h =>
  (PowerBasis.ofAdjoinSimpleEqTop (K := ℚ) (IsIntegral.of_finite ℚ (c.θ : L))
    c.gen).algHom_ext (congrArg (algebraMap (𝓞 K) K) h)

theorem ext_t {σ : K ≃ₐ[ℚ] K} {φ : L →ₐ[ℚ] K} (h : σ • c.t φ = c.t φ) (y : 𝓞 L) :
    σ • im φ y = im φ y := by
  have : σ.toAlgHom.comp φ = φ :=
    (PowerBasis.ofAdjoinSimpleEqTop (K := ℚ) (IsIntegral.of_finite ℚ (c.θ : L))
      c.gen).algHom_ext (congrArg (algebraMap (𝓞 K) K) h)
  exact RingOfIntegers.ext (DFunLike.congr_fun this (y : L))

theorem smul_t (σ : K ≃ₐ[ℚ] K) (φ : L →ₐ[ℚ] K) : σ • c.t φ = c.t (σ.toAlgHom.comp φ) := rfl

open Classical in
/-- The product of the differences of distinct conjugates. -/
def δ : 𝓞 K := ∏ a ∈ (univ : Finset (L →ₐ[ℚ] K)).offDiag, (c.t a.1 - c.t a.2)

theorem δ_ne : c.δ ≠ 0 := prod_ne_zero_iff.2 fun _ ha =>
  sub_ne_zero.2 fun h => (mem_offDiag.1 ha).2.2 (c.t_inj h)

theorem sep {Q : Ideal (𝓞 K)} (hQ : c.δ ∉ Q) {φ ψ : L →ₐ[ℚ] K}
    (h : c.t φ - c.t ψ ∈ Q) : φ = ψ := by
  classical
  by_contra hne
  have hd : c.t φ - c.t ψ ∣ c.δ := dvd_prod_of_mem (fun a : (L →ₐ[ℚ] K) × (L →ₐ[ℚ] K) =>
    c.t a.1 - c.t a.2) (a := (φ, ψ)) (mem_offDiag.2 ⟨mem_univ φ, mem_univ ψ, hne⟩)
  exact hQ (Q.mem_of_dvd hd h)

theorem one_le_primB : 1 ≤ primB (finrank ℚ L) (dsc L) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one_le_dsc

theorem ab_δ_le (w : InfinitePlace K) :
    ab w c.δ ≤ (2 * primB (finrank ℚ L) (dsc L)) ^ (finrank ℚ L * finrank ℚ L) := by
  classical
  have h1 := one_le_primB (L := L)
  refine (ab_prod_le w _ _ (c := 2 * primB (finrank ℚ L) (dsc L)) fun a _ =>
    (ab_sub_le w _ _).trans (by
      have := c.bound a.1 w; have := c.bound a.2 w; unfold t; linarith)).trans
    (pow_le_pow_right₀ (by linarith) ?_)
  rw [offDiag_card, card_univ, c.card]; exact Nat.sub_le _ _

/-- Primes dividing `δ` carry little mass. -/
theorem bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ c.δ ∈ above K p) :
    rmass P ≤ badE (finrank ℚ L) (finrank ℚ K) (dsc L) := by
  have hI : span {c.δ} ≠ ⊥ := by simpa using c.δ_ne
  have hdiv := sum_log_le_of_pow_dvd P (above K) (fun _ => 1) hI (fun a ha b hb e => by
      rw [← (above_spec (K := K) (hP a ha).1).2, e, (above_spec (K := K) (hP b hb).1).2])
    fun p hp => ⟨(above_spec (hP p hp).1).1, by
      rw [pow_one]; exact dvd_span_singleton.2 (hP p hp).2⟩
  have hl := log_le_log (one_pos.trans_le (one_le_nm c.δ_ne)) (nm_le_pow c.ab_δ_le)
  rw [log_pow, log_pow] at hl
  refine le_trans (sum_le_sum fun p hp => ?_) (hdiv.trans hl)
  obtain ⟨h1, h2⟩ := above_spec (K := K) (hP p hp).1
  have hr := rp_le h1
  rw [h2] at hr
  rw [Nat.cast_one, one_mul]
  exact (div_le_self (log_natCast_nonneg p) (by exact_mod_cast (hP p hp).1.one_lt.le)).trans
    (log_le_log (Nat.cast_pos.2 (hP p hp).1.pos) hr)

theorem stab_le [IsGalois ℚ K] {Q : Ideal (𝓞 K)} (hQ : Prime Q) (hδ : c.δ ∉ Q) :
    rp Q ^ Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) Q) ≤ absNorm Q :=
  pow_card_stab_le hQ fun σ hσ => c.faith σ fun φ => by
    have h := hσ (c.t φ)
    rw [smul_t] at h
    exact congrArg (fun ψ : L →ₐ[ℚ] K => ψ c.θ) (c.sep hδ h)

/-- `σ` fixes no conjugate of `θ`. -/
def Free (σ : K ≃ₐ[ℚ] K) : Prop := ∀ φ, σ • c.t φ ≠ c.t φ

theorem free_conj {σ : K ≃ₐ[ℚ] K} (h : c.Free σ) (τ : K ≃ₐ[ℚ] K) : c.Free (τ * σ * τ⁻¹) :=
  fun φ e => h (τ⁻¹.toAlgHom.comp φ) (by
    rw [← smul_t, smul_smul]
    rw [mul_smul, mul_smul] at e
    exact (eq_inv_smul_iff.2 e))

theorem exists_deg_one {Q : Ideal (𝓞 K)} (hQ : Prime Q) {σ : K ≃ₐ[ℚ] K} (hσ : Frob Q σ)
    (hf : ¬ c.Free σ) : ∃ q : Ideal (𝓞 L), Prime q ∧ absNorm q = rp Q := by
  simp only [Free, not_forall, not_not] at hf
  obtain ⟨φ, hφ⟩ := hf
  have := isPrime_of_prime hQ
  have hp := rp_prime hQ
  have hm : (rp Q : 𝓞 L) ∈ Q.comap (im φ) := by rw [mem_comap, map_natCast]; exact rp_mem hQ
  have hq : Prime (Q.comap (im φ)) := prime_of_isPrime (fun h =>
    Nat.cast_ne_zero.2 hp.ne_zero (show (rp Q : 𝓞 L) = 0 by simpa [h] using hm)) inferInstance
  have he := rp_eq hq hp hm
  refine ⟨_, hq, ?_⟩
  rw [← he]
  refine absNorm_eq_of_pow hq fun y => ?_
  rw [he, mem_comap, map_sub, map_pow]
  have := hσ (im φ y)
  rwa [c.ext_t hφ] at this

open Classical in
/-- At most a `(1 - 1/n)` fraction of the automorphisms fix no conjugate. -/
theorem card_free_le :
    finrank ℚ L * (univ.filter c.Free).card + Fintype.card (K ≃ₐ[ℚ] K) ≤
      finrank ℚ L * Fintype.card (K ≃ₐ[ℚ] K) := by
  choose ρ hρ using c.trans
  let Fix := univ.filter fun σ : K ≃ₐ[ℚ] K => ¬ c.Free σ
  have hcov : (univ : Finset (K ≃ₐ[ℚ] K)) ⊆
      ((univ : Finset (L →ₐ[ℚ] K)) ×ˢ Fix).image fun a => ρ a.1 * a.2 := fun σ _ => by
    refine mem_image.2 ⟨(σ.toAlgHom.comp c.φ₀, (ρ (σ.toAlgHom.comp c.φ₀))⁻¹ * σ),
      mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun h => h c.φ₀ ?_⟩⟩, by simp⟩
    apply RingOfIntegers.coe_injective
    rw [coe_smul', AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact (hρ (σ.toAlgHom.comp c.φ₀)).symm
  have h1 : Fintype.card (K ≃ₐ[ℚ] K) ≤ finrank ℚ L * Fix.card := by
    have := (card_le_card hcov).trans card_image_le
    rwa [card_univ, card_product, card_univ, c.card] at this
  have h2 : (univ.filter c.Free).card + Fix.card = Fintype.card (K ≃ₐ[ℚ] K) :=
    card_filter_add_card_filter_not _
  rw [← h2] at h1 ⊢
  rw [mul_add]
  omega

theorem card_aut [IsGalois ℚ K] : Fintype.card (K ≃ₐ[ℚ] K) = finrank ℚ K := by
  rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]

end Clo

theorem split_arith {n g l M M' B E W : ℝ} (hn : 1 ≤ n) (hg : 1 ≤ g) (hl : 0 ≤ l)
    (hE : 0 ≤ E) (hW' : n * W + g ≤ n * g) (htot : l - 3 ≤ M + B + M')
    (hM' : 2 * n * (g * M') ≤ W * ((2 * n + 1) * l + 4 * n * E)) :
    l ≤ 2 * n * (M + B + 2 * E + 3) := by
  have hn0 : 0 < n := by linarith
  have hg0 : 0 < g := by linarith
  have h1 : g * (2 * n ^ 2 * M') ≤ g * ((n - 1) * ((2 * n + 1) * l + 4 * n * E)) := by
    calc _ = n * (2 * n * (g * M')) := by ring
      _ ≤ n * (W * ((2 * n + 1) * l + 4 * n * E)) := by gcongr
      _ = n * W * ((2 * n + 1) * l + 4 * n * E) := by ring
      _ ≤ (n * g - g) * ((2 * n + 1) * l + 4 * n * E) := by gcongr; linarith
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 hg0
  have h3 : 2 * n ^ 2 * (l - 3 - M - B) ≤ 2 * n ^ 2 * M' := by gcongr; linarith
  have h4 : n * l ≤ n * (2 * n * (M + B + 2 * E + 3)) := by
    have : 0 ≤ n * E := by positivity
    linarith
  exact le_of_mul_le_mul_left h4 hn0

theorem one_le_basB {n : ℕ} {D : ℝ} (hD : 1 ≤ D) : 1 ≤ basB n D :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hD)

theorem autE_nonneg (n : ℕ) {g : ℕ} {D : ℝ} (hg : 1 ≤ g) (hD : 1 ≤ D) : 0 ≤ autE n g D :=
  add_nonneg (nodeE_nonneg hg (one_le_basB hD)) (by positivity)

namespace Clo

variable [IsGalois ℚ K]

/-- **Mass of primes of degree one.** -/
theorem exists_mass (c : Clo L K) {S : ℕ} (hS : 64 * finrank ℚ L * finrank ℚ K ≤ S) :
    ∃ Sp : Finset (Ideal (𝓞 L)),
      (∀ q ∈ Sp, Prime q ∧ absNorm q ≤ 64 * finrank ℚ L * finrank ℚ K * S) ∧
      log (64 * finrank ℚ L * finrank ℚ K * S : ℕ) ≤ 2 * finrank ℚ L * (mass L Sp +
        badE (finrank ℚ L) (finrank ℚ K) (dsc L) +
        2 * autE (finrank ℚ L) (finrank ℚ K) (dsc L) + 3) := by
  classical
  have hn : 1 ≤ finrank ℚ L := finrank_pos
  have hg : 1 ≤ finrank ℚ K := finrank_pos
  let R := 64 * finrank ℚ L * finrank ℚ K * S
  have hc : 0 < 64 * finrank ℚ L * finrank ℚ K := Nat.mul_pos (by omega) hg
  have hR0 : 0 < R := Nat.mul_pos hc (hc.trans_le hS)
  have hpr : ∀ p ∈ Nat.primesLE R, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  let B := (Nat.primesLE R).filter fun p => c.δ ∈ above K p
  let G := (Nat.primesLE R).filter fun p => c.δ ∉ above K p ∧ ¬ c.Free (frobOf (above K p))
  let F := (Nat.primesLE R).filter fun p => c.δ ∉ above K p ∧ c.Free (frobOf (above K p))
  have hG : ∀ p ∈ G, ∃ q : Ideal (𝓞 L), Prime q ∧ absNorm q = p := fun p hp => by
    obtain ⟨h1, -, h3⟩ := mem_filter.1 hp
    obtain ⟨a1, a2⟩ := above_spec (K := K) (hpr p h1)
    have := c.exists_deg_one a1 (frobOf_spec a1) h3
    rwa [a2] at this
  choose! Q hQ using hG
  have hinj : Set.InjOn Q G := fun a ha b hb e => by rw [← (hQ a ha).2, e, (hQ b hb).2]
  refine ⟨G.image Q, fun q hq => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact ⟨(hQ p hp).1, by rw [(hQ p hp).2]; exact (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1⟩
  have e1 : mass L (G.image Q) = rmass G := by
    rw [mass, sum_image hinj]
    exact sum_congr rfl fun p hp => by rw [N, (hQ p hp).2]
  have hF : ∀ p ∈ F, p.Prime ∧
      rp (above K p) ^ Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) (above K p)) ≤
        absNorm (above K p) := fun p hp => by
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hp
    exact ⟨hpr p h1, c.stab_le (above_spec (hpr p h1)).1 h2⟩
  have hE := autE_nonneg (finrank ℚ L) hg (one_le_dsc (L := L))
  have hsum : (finrank ℚ K : ℝ) * rmass F = ∑ σ ∈ univ.filter c.Free, ∑ p ∈ F, wt σ p := by
    rw [sum_comm, rmass, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← card_aut, ← sum_wt p]
    refine (sum_subset (subset_univ _) fun σ _ hσ => ?_).symm
    have : cj σ p = ∅ := eq_empty_of_forall_notMem fun τ hτ => hσ (mem_filter.2 ⟨mem_univ _, by
      obtain rfl := (mem_filter.1 hτ).2
      exact c.free_conj (mem_filter.1 hp).2.2 τ⟩)
    rw [wt, this]; simp
  have hper : ∀ σ ∈ univ.filter c.Free, 2 * finrank ℚ L * ∑ p ∈ F, wt σ p ≤
      (2 * finrank ℚ L + 1) * log R + 4 * finrank ℚ L *
        autE (finrank ℚ L) (finrank ℚ K) (dsc L) := fun σ _ => by
    refine (mul_le_mul_of_nonneg_left (sum_wt_le σ F hF) (by positivity)).trans ?_
    refine qmass_le_of_frob c.indep (one_le_basB one_le_dsc) c.bbound hn hS σ _ fun q hq => ?_
    obtain ⟨h1, h2, h3⟩ := mem_frobSet (fun p hp => (hF p hp).1) hq
    exact ⟨h1, (Nat.mem_primesLE.1 (mem_filter.1 h2).1).1, h3⟩
  have hM' := sum_le_sum hper
  rw [← mul_sum, ← hsum, sum_const, nsmul_eq_mul] at hM'
  have e2 := c.bad_le B fun p hp => ⟨hpr p (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
  have e3 : rmass (Nat.primesLE R) ≤ rmass G + rmass B + rmass F := by
    simp only [rmass, G, B, F, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    split_ifs <;> simp_all
  have e4 := (Det.Primes.log_sub_lt_sum_log_div hR0).le
  change _ ≤ rmass _ at e4
  rw [e1]
  exact split_arith (by exact_mod_cast hn) (by exact_mod_cast hg) (log_natCast_nonneg _) hE
    (by rw [← card_aut (K := K)]; exact_mod_cast c.card_free_le) (by linarith) hM'

end Clo

end

end CountPart.Zeta
