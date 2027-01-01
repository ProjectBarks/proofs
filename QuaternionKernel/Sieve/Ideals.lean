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

public import QuaternionKernel.Sieve.Cosets

/-!
# Brun's sieve for prime ideals of a number field

Lemma 8 for any family `β` of regions in `K ⊗ ℝ`, given the lattice point count (Lemma 7) and
a bound on the mass `∑ 1 / N q` of the prime ideals in each block `[y, y²]`.
-/

@[expose] public section

namespace QuaternionKernel.Sieve

open Finset Real NumberField IsDedekindDomain

set_option linter.style.openClassical false
open scoped Classical

/-- Inside `z₀ + I₀`, a residue class modulo a prime `q` coprime to `I₀` is one coset of
`q * I₀`. -/
theorem exists_lift_reps {R : Type*} [CommRing R] {q I₀ : Ideal R} (hc : IsCoprime q I₀)
    (z₀ : R) (T : Finset R) (hT : ∀ r ∈ T, ∀ s ∈ T, r - s ∈ q → r = s) :
    ∃ T' : Finset R, T'.card = T.card ∧ GoodReps q I₀ z₀ T' ∧
      ∀ z : R, z - z₀ ∈ I₀ → (InCosets q I₀ T' z ↔ ∃ r ∈ T, z - r ∈ q) := by
  have hch : ∀ r : R, ∃ c : R, c - z₀ ∈ I₀ ∧ ∀ z : R, (z - z₀ ∈ I₀ ∧ z - r ∈ q) ↔
      z - c ∈ q * I₀ := fun r => by
    simpa using exists_coset_inter (I₀ := ⊤) hc (a := z₀) (b := r) Submodule.mem_top
  choose c hc1 hc2 using hch
  have hcr : ∀ r, c r - r ∈ q := fun r => ((hc2 r (c r)).mpr (by simp)).2
  have hinj : ∀ r ∈ T, ∀ s ∈ T, c r - c s ∈ q → r = s := fun r hr s hs h =>
    hT r hr s hs (sub_mem_trans (sub_mem_trans (sub_mem_symm (hcr r)) h) (hcr s))
  refine ⟨T.image c, card_image_of_injOn fun r hr s hs h => hinj r hr s hs (by simp [h]),
    ⟨fun x hx => ?_, fun x hx y hy h => ?_⟩, fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨r, -, rfl⟩ := mem_image.mp hx
    exact hc1 r
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    rw [hinj r hr s hs (Ideal.mul_le_left h)]
  · rintro ⟨x, hx, h⟩
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact ⟨r, hr, ((hc2 r z).mpr h).2⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨c r, mem_image_of_mem c hr, (hc2 r z).mp ⟨hz, h⟩⟩

variable {K : Type} [Field K] [NumberField K]

/-- The norm of a prime ideal as a real number. -/
noncomputable def pnorm (q : HeightOneSpectrum (𝓞 K)) : ℝ := Ideal.absNorm q.asIdeal

/-- **Lemma 8** for a family `β` of regions. `pts B I c` is the set of points of `B` in
`c + I` and `size B I` its expected size. The hypotheses are Lemma 7 and a bound `Λ` on
`∑ 1 / N q` over prime ideals with norms in `[y, y²]`. -/
theorem ideal_sieve {β : Type} (pts : β → Ideal (𝓞 K) → 𝓞 K → Finset (𝓞 K))
    (size : β → Ideal (𝓞 K) → ℝ) (C Λ : ℝ)
    (hpts : ∀ B I c z, I ≠ ⊥ → (z ∈ pts B I c ↔ z - c ∈ I ∧ z ∈ pts B ⊤ 0))
    (hsize0 : ∀ B I, I ≠ ⊥ → 0 ≤ size B I)
    (hsize : ∀ B J I, J ≠ ⊥ → I ≠ ⊥ → size B (J * I) = size B I / Ideal.absNorm J)
    (hcount : ∀ B I c, I ≠ ⊥ →
      |((pts B I c).card : ℝ) - size B I| ≤ C * (size B I ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1))
    (hmass : ∀ y : ℝ, 5 ≤ y → ∀ Q : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ q ∈ Q, y ≤ pnorm q ∧ pnorm q < y ^ 2) → ∑ q ∈ Q, 1 / pnorm q ≤ Λ) :
    ∃ κ : ℕ, 1 ≤ κ ∧ ∀ (B : β) (I₀ : Ideal (𝓞 K)) (z₀ : 𝓞 K) (w : ℝ)
      (P : Finset (HeightOneSpectrum (𝓞 K))) (Rq : HeightOneSpectrum (𝓞 K) → Finset (𝓞 K)),
      I₀ ≠ ⊥ → 5 ≤ w → (∀ q ∈ P, 5 ≤ pnorm q ∧ pnorm q < w) →
      (∀ q ∈ P, (Rq q).card ≤ 2 ∧ GoodReps q.asIdeal I₀ z₀ (Rq q)) →
      |(((pts B I₀ z₀).filter fun z => ∀ q ∈ P, ¬ InCosets q.asIdeal I₀ (Rq q) z).card : ℝ) -
          size B I₀ * ∏ q ∈ P, (1 - ((Rq q).card : ℝ) / pnorm q)| ≤
        size B I₀ * (∏ q ∈ P, (1 - ((Rq q).card : ℝ) / pnorm q)) / 2 +
          (size B I₀ ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1) * w ^ κ := by
  obtain ⟨κ, hκ, h⟩ := coset_sieve Λ C
  refine ⟨κ, hκ, fun B I₀ z₀ w P Rq hI hw hN hrep => ?_⟩
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hθ : 0 ≤ 1 - 1 / (Module.finrank ℚ K : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hd
  have hS : ∀ z ∈ pts B I₀ z₀, z - z₀ ∈ I₀ := fun z hz => ((hpts B I₀ z₀ z hI).mp hz).1
  refine h _ (pts B I₀ z₀) (size B I₀) I₀ z₀ HeightOneSpectrum.asIdeal pnorm w P Rq hθ hw
    (hsize0 B I₀ hI) hS hN (fun q _ q' _ hne => q.isCoprime_of_ne q' hne) hrep
    (fun y hy => hmass y hy _ fun q hq => (mem_filter.mp hq).2) fun J _ c hc => ?_
  have hJ : (∏ q ∈ J, q.asIdeal) ≠ ⊥ := prod_ne_zero_iff.mpr fun q _ => q.ne_bot
  have hJI : (∏ q ∈ J, q.asIdeal) * I₀ ≠ ⊥ := mul_ne_zero hJ hI
  have e1 : ((pts B I₀ z₀).filter fun z => z - c ∈ (∏ q ∈ J, q.asIdeal) * I₀) =
      pts B ((∏ q ∈ J, q.asIdeal) * I₀) c := by
    ext z
    rw [mem_filter, hpts B _ c z hJI, hpts B I₀ z₀ z hI]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub_mem_trans (Ideal.mul_le_right h.1) hc, h.2⟩, h.1⟩⟩
  have e2 : size B I₀ / ∏ q ∈ J, pnorm q = size B ((∏ q ∈ J, q.asIdeal) * I₀) := by
    rw [hsize B _ I₀ hJ hI, map_prod, Nat.cast_prod]; rfl
  rw [e1, e2]
  exact hcount B _ c hJI

/-- Lemma 8 when each prime `q`, coprime to `I₀`, excludes at most two residue classes
modulo `q` itself. -/
theorem residue_sieve {β : Type} (pts : β → Ideal (𝓞 K) → 𝓞 K → Finset (𝓞 K))
    (size : β → Ideal (𝓞 K) → ℝ) (C Λ : ℝ)
    (hpts : ∀ B I c z, I ≠ ⊥ → (z ∈ pts B I c ↔ z - c ∈ I ∧ z ∈ pts B ⊤ 0))
    (hsize0 : ∀ B I, I ≠ ⊥ → 0 ≤ size B I)
    (hsize : ∀ B J I, J ≠ ⊥ → I ≠ ⊥ → size B (J * I) = size B I / Ideal.absNorm J)
    (hcount : ∀ B I c, I ≠ ⊥ →
      |((pts B I c).card : ℝ) - size B I| ≤ C * (size B I ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1))
    (hmass : ∀ y : ℝ, 5 ≤ y → ∀ Q : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ q ∈ Q, y ≤ pnorm q ∧ pnorm q < y ^ 2) → ∑ q ∈ Q, 1 / pnorm q ≤ Λ) :
    ∃ κ : ℕ, 1 ≤ κ ∧ ∀ (B : β) (I₀ : Ideal (𝓞 K)) (z₀ : 𝓞 K) (w : ℝ)
      (P : Finset (HeightOneSpectrum (𝓞 K))) (T : HeightOneSpectrum (𝓞 K) → Finset (𝓞 K)),
      I₀ ≠ ⊥ → 5 ≤ w → (∀ q ∈ P, 5 ≤ pnorm q ∧ pnorm q < w) →
      (∀ q ∈ P, IsCoprime q.asIdeal I₀ ∧ (T q).card ≤ 2 ∧
        ∀ r ∈ T q, ∀ s ∈ T q, r - s ∈ q.asIdeal → r = s) →
      |(((pts B I₀ z₀).filter fun z => ∀ q ∈ P, ∀ r ∈ T q, z - r ∉ q.asIdeal).card : ℝ) -
          size B I₀ * ∏ q ∈ P, (1 - ((T q).card : ℝ) / pnorm q)| ≤
        size B I₀ * (∏ q ∈ P, (1 - ((T q).card : ℝ) / pnorm q)) / 2 +
          (size B I₀ ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1) * w ^ κ := by
  obtain ⟨κ, hκ, h⟩ := ideal_sieve pts size C Λ hpts hsize0 hsize hcount hmass
  refine ⟨κ, hκ, fun B I₀ z₀ w P T hI hw hN hT => ?_⟩
  have hch : ∀ q ∈ P, ∃ T' : Finset (𝓞 K), T'.card = (T q).card ∧ GoodReps q.asIdeal I₀ z₀ T' ∧
      ∀ z : 𝓞 K, z - z₀ ∈ I₀ → (InCosets q.asIdeal I₀ T' z ↔ ∃ r ∈ T q, z - r ∈ q.asIdeal) :=
    fun q hq => exists_lift_reps (hT q hq).1 z₀ (T q) (hT q hq).2.2
  choose! T' hcard hgood hiff using hch
  have key := h B I₀ z₀ w P T' hI hw hN fun q hq => ⟨(hcard q hq).le.trans (hT q hq).2.1, hgood q hq⟩
  have e1 : (∏ q ∈ P, (1 - ((T' q).card : ℝ) / pnorm q)) =
      ∏ q ∈ P, (1 - ((T q).card : ℝ) / pnorm q) :=
    prod_congr rfl fun q hq => by rw [hcard q hq]
  have e2 : ((pts B I₀ z₀).filter fun z => ∀ q ∈ P, ¬ InCosets q.asIdeal I₀ (T' q) z) =
      (pts B I₀ z₀).filter fun z => ∀ q ∈ P, ∀ r ∈ T q, z - r ∉ q.asIdeal := by
    refine filter_congr fun z hz => forall₂_congr fun q hq => ?_
    rw [hiff q hq z ((hpts B I₀ z₀ z hI).mp hz).1]
    simp
  rwa [e1, e2] at key

end QuaternionKernel.Sieve
