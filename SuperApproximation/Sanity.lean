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

public import SuperApproximation.Definitions

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended. Nothing in the proof
depends on this module.
-/

@[expose] public section

set_option linter.all false

open MeasureTheory
open scoped commutatorElement

namespace SuperApproximation.Sanity

noncomputable section

/-- `1/2` lies in `ℤ[1/2]`. -/
theorem sint_half : InSInt 2 (1/2) := ⟨1, by decide +kernel⟩

/-- `ratMod` inverts the denominator whenever it is prime to `q`. -/
theorem ratMod_mul_den {q : ℕ} {x : ℚ} (h : x.den.Coprime q) :
    ratMod q x * (x.den : ZMod q) = (x.num : ZMod q) := by
  unfold ratMod
  rw [mul_assoc, mul_comm ((x.den : ZMod q)⁻¹), ZMod.coe_mul_inv_eq_one _ h, mul_one]

/-- Denominators in `ℤ[1/q₀]` are prime to every `q` prime to `q₀`. -/
theorem coprime_den {q₀ q : ℕ} {x : ℚ} (hx : InSInt q₀ x) (hq : q.Coprime q₀) :
    x.den.Coprime q := by
  obtain ⟨k, hk⟩ := hx
  exact (Nat.Coprime.coprime_dvd_left hk (hq.symm.pow_left k))

/-- As in §1 of Salehi Golsefidy and Varjú (arXiv:1108.4900), edges join `x` to `s x` and
the boundary consists of the edges leaving `A`. -/
theorem mem_boundary {M : Type*} [Mul M] (S : Set M) (A : Finset M) (x s : M) :
    (x, s) ∈ boundary S A ↔ x ∈ A ∧ s ∈ S ∧ s * x ∉ A := Iff.rfl

/-- `SuperApprox` is the existence of one positive lower bound for the Cheeger ratio
`|∂A|/|A|` over all positive `q` prime to `q₀` (Definition 4 of Salehi Golsefidy and Zhang,
arXiv:1802.03561). -/
theorem superApprox_iff_ratio (q₀ : ℕ) {d : ℕ} (Ω : Finset (GL (Fin d) ℚ)) :
    SuperApprox q₀ Ω ↔ ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → Nat.gcd q q₀ = 1 →
      ∀ A : Finset (Matrix (Fin d) (Fin d) (ZMod q)),
        (A : Set _) ⊆ vertices Ω q → A.Nonempty → A.card ≤ (vertices Ω q).ncard / 2 →
          c ≤ ((boundary (labels Ω q) A).ncard : ℝ) / A.card := by
  refine exists_congr fun c => and_congr_right fun _ => ?_
  refine forall₂_congr fun q _ => forall_congr' fun _ => forall₂_congr fun A _ =>
    forall_congr' fun hA => ?_
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [le_div_iff₀ hpos, Nat.le_div_iff_mul_le (by norm_num), mul_comm A.card 2]

/-- The range of Question 2 of Salehi Golsefidy and Varjú (moduli whose prime factors all exceed some bound) is
contained in the range of `SuperApprox`. -/
theorem large_prime_factors {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (h : SuperApprox q₀ Ω) (B : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → Nat.Coprime q q₀ → (∀ p ∈ q.primeFactors, B < p) →
      ∀ A : Finset (Matrix (Fin d) (Fin d) (ZMod q)),
        (A : Set _) ⊆ vertices Ω q → A.Nonempty → 2 * A.card ≤ (vertices Ω q).ncard →
          c * A.card ≤ (boundary (labels Ω q) A).ncard := by
  obtain ⟨c, hc, H⟩ := h
  exact ⟨c, hc, fun q hq hco _ => H q hq hco⟩

/-- `IsPerfect H` for a subgroup `H` says that its abstract derived group is Zariski dense. -/
theorem isPerfect_iff {d : ℕ} (H : Subgroup (GL (Fin d) Qbar)) :
    IsPerfect (H : Set (GL (Fin d) Qbar)) ↔
      zariskiClosure ((⁅H, H⁆ : Subgroup (GL (Fin d) Qbar)) : Set (GL (Fin d) Qbar)) = H := by
  have e : {c | ∃ g ∈ (H : Set (GL (Fin d) Qbar)), ∃ h ∈ (H : Set (GL (Fin d) Qbar)), c = ⁅g, h⁆} =
      {c | ∃ g ∈ (H : Set (GL (Fin d) Qbar)), ∃ h ∈ (H : Set (GL (Fin d) Qbar)), ⁅g, h⁆ = c} := by
    ext c; simp [eq_comm]
  unfold IsPerfect
  rw [e]
  rfl

/-- The first clause of `HasGap` is `sup {λ ∈ spec T | λ < 1} < 1`. -/
theorem sup_lt_one {S : Set ℝ} {c : ℝ} (hc : c < 1) (h : ∀ l ∈ S, l < 1 → l ≤ c)
    (hne : {l ∈ S | l < 1}.Nonempty) : sSup {l ∈ S | l < 1} < 1 :=
  lt_of_le_of_lt (csSup_le hne fun l hl => h l hl.1 hl.2) hc

/-- The second clause of `HasGap` bounds every eigenvalue of the lazy walk in absolute value. -/
theorem lazy_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    {c l : ℝ} (f : E) (hf : f ≠ 0) (hT : T f = (l : ℂ) • f)
    (h : ‖(1 / 2 : ℂ) • (f + T f)‖ ≤ c * ‖f‖) : |(1 + l) / 2| ≤ c := by
  have e : (1 / 2 : ℂ) • (f + T f) = (((1 + l) / 2 : ℝ) : ℂ) • f := by
    rw [hT]
    have : f + (l : ℂ) • f = ((1 : ℂ) + l) • f := by rw [add_smul, one_smul]
    rw [this, smul_smul]
    congr 1
    push_cast; ring
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hf)

/-- Infiniteness of `Γ` forces `1 ≤ d`. -/
theorem one_le_d {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (h : Infinite (gen Ω)) : 1 ≤ d := by
  rcases d with _ | d
  · have : Subsingleton (gen Ω) :=
      ⟨fun a b => Subtype.ext (Units.ext (Matrix.ext fun i => i.elim0))⟩
    exact absurd h (not_infinite_iff_finite.2 inferInstance)
  · omega

/-- `1/2 ≡ 8` modulo `15`, since `2 * 8 = 16`. -/
theorem ratMod_half : ratMod 15 (1/2) = 8 := by
  have h := ratMod_mul_den (q := 15) (x := 1/2) (by decide +kernel)
  have hn : (1/2 : ℚ).num = 1 := by decide +kernel
  have hd : (1/2 : ℚ).den = 2 := by decide +kernel
  rw [hn, hd] at h
  have key : ∀ y : ZMod 15, y * ((2 : ℕ) : ZMod 15) = ((1 : ℤ) : ZMod 15) → y = 8 := by decide
  exact key _ h

/-- `1/3` does not lie in `ℤ[1/2]`. -/
theorem not_sint_third : ¬ InSInt 2 (1/3) := by
  rintro ⟨k, hk⟩
  have h3 : (1/3 : ℚ).den = 3 := by decide +kernel
  rw [h3] at hk
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hk) (by norm_num)

/-- Both `ncard`s in `SuperApprox` count finite sets. -/
theorem finite_counts {d q : ℕ} (hq : 0 < q) (S : Finset (GL (Fin d) ℚ))
    (A : Finset (Matrix (Fin d) (Fin d) (ZMod q))) :
    (vertices S q).Finite ∧ (boundary (labels S q) A).Finite := by
  have : NeZero q := ⟨hq.ne'⟩
  exact ⟨Set.toFinite _, Set.toFinite _⟩

/-- An element of the cyclic group of order `6`, written multiplicatively. -/
def cyc (a : ZMod 6) : Multiplicative (ZMod 6) := Multiplicative.ofAdd a

/-- On the 6-cycle the set `{0, 1}` has two boundary edges. -/
theorem boundary_cycle :
    (boundary ({cyc 1, cyc 5} : Set _) ({cyc 0, cyc 1} : Finset _)).ncard = 2 := by
  have : boundary ({cyc 1, cyc 5} : Set _) ({cyc 0, cyc 1} : Finset _) =
      {(cyc 1, cyc 1), (cyc 0, cyc 5)} := by
    ext ⟨x, s⟩
    simp only [boundary, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, cyc]
    revert x s; decide
  rw [this, Set.ncard_pair (by unfold cyc; decide)]

/-- The map `j`, which `SpectralGap` only quantifies over, always exists. -/
theorem exists_j {q₀ d : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} (ι : Γ →* ProfiniteGL q₀ d)
    (C : Subgroup (ProfiniteGL q₀ d)) (hC : (C : Set _) = closure (Set.range ι)) :
    ∃ j : Γ → C, ∀ g, (j g : ProfiniteGL q₀ d) = ι g :=
  ⟨fun g => ⟨ι g, by
    change ι g ∈ (C : Set _); rw [hC]; exact subset_closure ⟨g, rfl⟩⟩, fun _ => rfl⟩

/-- An empty generating set is excluded by infiniteness, so `|Ω|⁻¹` is never `0⁻¹`. -/
theorem nonempty_of_infinite {d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (h : Infinite (gen Ω)) :
    0 < Ω.card := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · have : gen (∅ : Finset (GL (Fin d) ℚ)) = ⊥ := by simp
    rw [this] at h
    exact (not_finite (⊥ : Subgroup (GL (Fin d) ℚ))).elim
  · exact hne.card_pos

end

end SuperApproximation.Sanity
