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

public import QuaternionKernel.Sieve.Brun

/-!
# Brun's sieve on cosets of an ideal

The Chinese remainder theorem for cosets of `q * I₀`, and Lemma 8 for an arbitrary region
whose points in each coset are counted with an error `C (size ^ θ + 1)`.
-/

@[expose] public section

namespace QuaternionKernel.Sieve

open Finset Real

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false
open scoped Classical

section Ring

variable {R : Type*} [CommRing R]

/-- The intersection of a coset of `M * I₀` and a coset of `q * I₀` inside one coset of `I₀`
is a coset of `q * M * I₀`, when `M` and `q` are coprime. -/
theorem exists_coset_inter {M q I₀ : Ideal R} (hc : IsCoprime q M) {a b : R}
    (hab : a - b ∈ I₀) :
    ∃ c : R, c - a ∈ M * I₀ ∧ ∀ z : R, (z - a ∈ M * I₀ ∧ z - b ∈ q * I₀) ↔ z - c ∈ q * M * I₀ := by
  have hsup : q * I₀ ⊔ M * I₀ = I₀ := by
    rw [← Ideal.sup_mul, Ideal.isCoprime_iff_sup_eq.mp hc, Ideal.top_mul]
  rw [← hsup] at hab
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hab
  have hca : a - v - a ∈ M * I₀ := by
    rw [show a - v - a = -v by ring]; exact neg_mem hv
  have hcb : a - v - b ∈ q * I₀ := by
    rw [show a - v - b = u by linear_combination -huv]; exact hu
  have hinf : ∀ x : R, x ∈ q * I₀ → x ∈ M * I₀ → x ∈ q * M * I₀ := by
    intro x hx hy
    obtain ⟨s, hs, t, ht, hst⟩ := Ideal.isCoprime_iff_exists.mp hc
    rw [← one_mul x, ← hst, add_mul]
    refine add_mem ?_ ?_
    · rw [mul_assoc]; exact Ideal.mul_mem_mul hs hy
    · rw [mul_comm q M, mul_assoc]; exact Ideal.mul_mem_mul ht hx
  have l1 : q * M * I₀ ≤ M * I₀ := by rw [mul_assoc]; exact Ideal.mul_le_right
  have l2 : q * M * I₀ ≤ q * I₀ := by rw [mul_comm q M, mul_assoc]; exact Ideal.mul_le_right
  refine ⟨a - v, hca, fun z => ⟨fun ⟨h1, h2⟩ => hinf _ ?_ ?_, fun h => ⟨?_, ?_⟩⟩⟩
  · convert sub_mem h2 hcb using 1; ring
  · convert sub_mem h1 hca using 1; ring
  · convert add_mem (l1 h) hca using 1; ring
  · convert add_mem (l2 h) hcb using 1; ring

theorem sub_mem_trans {I : Ideal R} {x y z : R} (h1 : x - y ∈ I) (h2 : y - z ∈ I) :
    x - z ∈ I := by
  convert add_mem h1 h2 using 1; ring

theorem sub_mem_symm {I : Ideal R} {x y : R} (h : x - y ∈ I) : y - x ∈ I := by
  rw [← neg_sub]; exact neg_mem h

variable {ι : Type*}

/-- `z` lies in one of the cosets `r + q * I₀` with `r ∈ Rq`. -/
def InCosets (q I₀ : Ideal R) (Rq : Finset R) (z : R) : Prop := ∃ r ∈ Rq, z - r ∈ q * I₀

/-- The representatives in `Rq` lie in `z₀ + I₀` and in distinct cosets of `q * I₀`. -/
def GoodReps (q I₀ : Ideal R) (z₀ : R) (Rq : Finset R) : Prop :=
  (∀ r ∈ Rq, r - z₀ ∈ I₀) ∧ ∀ r ∈ Rq, ∀ s ∈ Rq, r - s ∈ q * I₀ → r = s

/-- Counting the points of `S` in `a + M * I₀`, where `M = ∏_{K} idl`, that lie in an excluded
coset for every `q ∈ J`. -/
theorem coset_count (S : Finset R) (I₀ : Ideal R) (z₀ : R) (P : Finset ι) (idl : ι → Ideal R)
    (N : ι → ℝ) (Rq : ι → Finset R) (Y F : ℝ) (hF : 0 ≤ F)
    (hcop : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → IsCoprime (idl q) (idl q'))
    (hN : ∀ q ∈ P, ((Rq q).card : ℝ) ≤ N q)
    (hrep : ∀ q ∈ P, GoodReps (idl q) I₀ z₀ (Rq q))
    (hcount : ∀ K ⊆ P, ∀ c : R, c - z₀ ∈ I₀ →
      |((S.filter fun z => z - c ∈ (∏ q ∈ K, idl q) * I₀).card : ℝ) - Y / ∏ q ∈ K, N q| ≤ F)
    (J : Finset ι) : ∀ K : Finset ι, J ∪ K ⊆ P → Disjoint J K → ∀ a : R, a - z₀ ∈ I₀ →
      |((S.filter fun z => z - a ∈ (∏ q ∈ K, idl q) * I₀ ∧
          ∀ q ∈ J, InCosets (idl q) I₀ (Rq q) z).card : ℝ) -
        Y / (∏ q ∈ K, N q) * ∏ q ∈ J, ((Rq q).card : ℝ) / N q| ≤ F * ∏ q ∈ J, N q := by
  induction J using Finset.induction_on with
  | empty =>
    intro K hK _ a ha
    simpa using hcount K (by simpa using hK) a ha
  | insert q J hq ih =>
    intro K hK hD a ha
    rw [disjoint_insert_left] at hD
    have hqP : q ∈ P := hK (by simp)
    have hKP : K ⊆ P := fun x hx => hK (mem_union_right _ hx)
    have hcopK : IsCoprime (idl q) (∏ x ∈ K, idl x) :=
      IsCoprime.prod_right fun x hx => hcop q hqP x (hKP hx) fun h => hD.1 (h ▸ hx)
    have hch : ∀ r ∈ Rq q, ∃ c : R, c - a ∈ (∏ x ∈ K, idl x) * I₀ ∧ ∀ z : R,
        (z - a ∈ (∏ x ∈ K, idl x) * I₀ ∧ z - r ∈ idl q * I₀) ↔
          z - c ∈ (∏ x ∈ insert q K, idl x) * I₀ := fun r hr => by
      rw [prod_insert hD.1]
      exact exists_coset_inter hcopK (sub_mem_trans ha (sub_mem_symm ((hrep q hqP).1 r hr)))
    choose! c hc1 hc2 using hch
    let T : R → Finset R := fun r => S.filter fun z => z - c r ∈ (∏ x ∈ insert q K, idl x) * I₀ ∧
      ∀ x ∈ J, InCosets (idl x) I₀ (Rq x) z
    have hU : (S.filter fun z => z - a ∈ (∏ q ∈ K, idl q) * I₀ ∧
        ∀ x ∈ insert q J, InCosets (idl x) I₀ (Rq x) z) = (Rq q).biUnion T := by
      ext z
      simp only [T, mem_filter, mem_biUnion, forall_mem_insert]
      constructor
      · rintro ⟨hz, hza, ⟨r, hr, hzr⟩, hJ⟩
        exact ⟨r, hr, hz, (hc2 r hr z).mp ⟨hza, hzr⟩, hJ⟩
      · rintro ⟨r, hr, hz, hzc, hJ⟩
        obtain ⟨hza, hzr⟩ := (hc2 r hr z).mpr hzc
        exact ⟨hz, hza, ⟨r, hr, hzr⟩, hJ⟩
    have hdisj : (Rq q : Set R).PairwiseDisjoint T := by
      intro r hr s hs hrs
      refine disjoint_left.mpr fun z h1 h2 => hrs ?_
      have e1 := ((hc2 r hr z).mpr (mem_filter.mp h1).2.1).2
      have e2 := ((hc2 s hs z).mpr (mem_filter.mp h2).2.1).2
      exact (hrep q hqP).2 r hr s hs (sub_mem_trans (sub_mem_symm e1) e2)
    rw [hU, card_biUnion hdisj, prod_insert hq, prod_insert hq]
    have hsub : J ∪ insert q K ⊆ P := by
      intro x hx
      apply hK
      simp only [mem_union, mem_insert] at hx ⊢
      tauto
    have hbound : ∀ r ∈ Rq q, |((T r).card : ℝ) -
        Y / (N q * ∏ x ∈ K, N x) * ∏ x ∈ J, ((Rq x).card : ℝ) / N x| ≤ F * ∏ x ∈ J, N x := by
      intro r hr
      have := ih (insert q K) hsub (disjoint_insert_right.mpr ⟨hq, hD.2⟩) (c r)
        (sub_mem_trans (Ideal.mul_le_right (hc1 r hr)) ha)
      rwa [prod_insert (f := N) hD.1] at this
    have hFJ : 0 ≤ F * ∏ x ∈ J, N x := mul_nonneg hF (prod_nonneg fun x hx =>
      (Nat.cast_nonneg _).trans (hN x (hK (mem_union_left _ (mem_insert_of_mem hx)))))
    have e : Y / (∏ x ∈ K, N x) * ((Rq q).card / N q * ∏ x ∈ J, ((Rq x).card : ℝ) / N x) =
        ∑ _r ∈ Rq q, Y / (N q * ∏ x ∈ K, N x) * ∏ x ∈ J, ((Rq x).card : ℝ) / N x := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [e, Nat.cast_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ r ∈ Rq q, |((T r).card : ℝ) -
          Y / (N q * ∏ x ∈ K, N x) * ∏ x ∈ J, ((Rq x).card : ℝ) / N x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Rq q, F * ∏ x ∈ J, N x := sum_le_sum hbound
      _ = (Rq q).card * (F * ∏ x ∈ J, N x) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N q * (F * ∏ x ∈ J, N x) := mul_le_mul_of_nonneg_right (hN q hqP) hFJ
      _ = _ := by ring

end Ring

/-- Absorbing a constant factor into the exponent. -/
theorem exists_absorb (C : ℝ) : ∃ k : ℕ, ∀ w : ℝ, 5 ≤ w → C ≤ w ^ k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 5 by norm_num)
  exact ⟨k, fun w hw => hk.le.trans (pow_le_pow_left₀ (by norm_num) hw k)⟩

/-- **Brun's sieve on cosets** (Lemma 8 for an arbitrary finite set `S` in `z₀ + I₀`).
Each `q ∈ P` excludes at most two cosets of `idl q * I₀`. The only input is a count of the
points of `S` in each coset of `(∏ q ∈ K, idl q) * I₀` inside `z₀ + I₀`, with error
`C ((Y / ∏ K, N) ^ θ + 1)`. The exponent `κ` depends only on `Λ` and `C`. -/
theorem coset_sieve (Λ C : ℝ) : ∃ κ : ℕ, 1 ≤ κ ∧
    ∀ {R ι : Type} [CommRing R] (θ : ℝ) (S : Finset R) (Y : ℝ)
      (I₀ : Ideal R) (z₀ : R) (idl : ι → Ideal R) (N : ι → ℝ) (w : ℝ) (P : Finset ι)
      (Rq : ι → Finset R),
      0 ≤ θ → 5 ≤ w → 0 ≤ Y → (∀ z ∈ S, z - z₀ ∈ I₀) → (∀ q ∈ P, 5 ≤ N q ∧ N q < w) →
      (∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → IsCoprime (idl q) (idl q')) →
      (∀ q ∈ P, (Rq q).card ≤ 2 ∧ GoodReps (idl q) I₀ z₀ (Rq q)) →
      (∀ y : ℝ, 5 ≤ y → ∑ q ∈ P.filter (fun q => y ≤ N q ∧ N q < y ^ 2), 1 / N q ≤ Λ) →
      (∀ K ⊆ P, ∀ c : R, c - z₀ ∈ I₀ →
        |((S.filter fun z => z - c ∈ (∏ q ∈ K, idl q) * I₀).card : ℝ) - Y / ∏ q ∈ K, N q| ≤
          C * ((Y / ∏ q ∈ K, N q) ^ θ + 1)) →
      |((S.filter fun z => ∀ q ∈ P, ¬ InCosets (idl q) I₀ (Rq q) z).card : ℝ) -
          Y * ∏ q ∈ P, (1 - ((Rq q).card : ℝ) / N q)| ≤
        Y * (∏ q ∈ P, (1 - ((Rq q).card : ℝ) / N q)) / 2 + (Y ^ θ + 1) * w ^ κ := by
  obtain ⟨κ, hκ, h⟩ := brun_sieve Λ
  obtain ⟨k, hk⟩ := exists_absorb (max C 0)
  refine ⟨κ + k, by omega, ?_⟩
  intro R ι _ θ S Y I₀ z₀ idl N w P Rq hθ hw hY hS hN hcop hrep hM hcount
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hW : 0 ≤ Y ^ θ + 1 := by positivity
  have hprod : ∀ K ⊆ P, 1 ≤ ∏ q ∈ K, N q := fun K hK =>
    one_le_prod₀ fun q hq => by linarith [(hN q (hK hq)).1]
  have hcard : ∀ q ∈ P, ((Rq q).card : ℝ) ≤ 2 := fun q hq => by exact_mod_cast (hrep q hq).1
  have hcount' : ∀ K ⊆ P, ∀ c : R, c - z₀ ∈ I₀ →
      |((S.filter fun z => z - c ∈ (∏ q ∈ K, idl q) * I₀).card : ℝ) - Y / ∏ q ∈ K, N q| ≤
        max C 0 * (Y ^ θ + 1) := by
    intro K hK c hc
    have h1 := hprod K hK
    have h0 : 0 ≤ Y / ∏ q ∈ K, N q := div_nonneg hY (by linarith)
    refine (hcount K hK c hc).trans ?_
    calc C * ((Y / ∏ q ∈ K, N q) ^ θ + 1) ≤ max C 0 * ((Y / ∏ q ∈ K, N q) ^ θ + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add_left (rpow_le_rpow h0 (div_le_self hY h1) hθ) 1) hC'
  have key := h N w S Y (max C 0 * (Y ^ θ + 1)) P (fun q z => InCosets (idl q) I₀ (Rq q) z)
    (fun q => ((Rq q).card : ℝ) / N q) hw hY (by positivity) hN
    (fun q hq => by
      have : 0 ≤ N q := by linarith [(hN q hq).1]
      exact ⟨by positivity, div_le_div_of_nonneg_right (hcard q hq) this⟩) hM ?_
  · refine key.trans (add_le_add_right ?_ _)
    rw [pow_add]
    calc max C 0 * (Y ^ θ + 1) * w ^ κ ≤ w ^ k * (Y ^ θ + 1) * w ^ κ := by
          gcongr; exact hk w hw
      _ = _ := by ring
  · intro J hJ
    have := coset_count S I₀ z₀ P idl N Rq Y _ (by positivity) hcop
      (fun q hq => by linarith [hcard q hq, (hN q hq).1]) (fun q hq => (hrep q hq).2) hcount'
      J ∅ (by simpa using hJ) (disjoint_empty_right _) z₀ (by simp)
    simp only [prod_empty, one_mul, div_one] at this
    convert this using 5
    ext z
    simp only [mem_filter, and_congr_right_iff]
    exact fun hz => ⟨fun h => ⟨hS z hz, h⟩, fun h => h.2⟩

end QuaternionKernel.Sieve
