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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# An abstract upper bound sieve of Selberg type
-/

namespace CubicSupply.Pr

open Finset
set_option linter.style.openClassical false
open scoped Finset Classical

noncomputable section

variable {α ι : Type*} (X : Finset α) (hit : ι → α → Prop) (g : ι → ℝ)

/-- Indicator of `hit q x`. -/
def ind (q : ι) (x : α) : ℝ := if hit q x then 1 else 0

/-- Number of points of `X` hit by every `q ∈ J`. -/
def cnt (J : Finset ι) : ℝ := #{x ∈ X | ∀ q ∈ J, hit q x}

/-- Expanding a product of affine functions of the indicators. -/
lemma expand_le (Y E : ℝ) (a b : ι → ℝ) (U J : Finset ι) (hdis : Disjoint U J)
    (h : ∀ J', J' ⊆ U ∪ J → |cnt X hit J' - Y * ∏ q ∈ J', g q| ≤ E) :
    |∑ x ∈ X with ∀ q ∈ J, hit q x, ∏ q ∈ U, (a q + b q * ind hit q x) -
      Y * (∏ q ∈ J, g q) * ∏ q ∈ U, (a q + b q * g q)| ≤ E * ∏ q ∈ U, (|a q| + |b q|) := by
  induction U using Finset.induction_on generalizing J with
  | empty => simpa [cnt] using h J (by simp)
  | insert q U hqU ih =>
    rw [disjoint_insert_left] at hdis
    have h1 := ih J hdis.2 fun J' hJ' => h J' (hJ'.trans (union_subset_union_left (subset_insert _ _)))
    have h2 := ih (insert q J) (disjoint_insert_right.2 ⟨hqU, hdis.2⟩) fun J' hJ' =>
      h J' (by rwa [union_insert, ← insert_union] at hJ')
    rw [prod_insert hdis.1] at h2
    simp only [prod_insert hqU]
    set S := {x ∈ X | ∀ q ∈ J, hit q x}
    set f := fun x => ∏ q ∈ U, (a q + b q * ind hit q x)
    have e1 : ∑ x ∈ S, (a q + b q * ind hit q x) * f x =
        a q * ∑ x ∈ S, f x + b q * ∑ x ∈ X with ∀ r ∈ insert q J, hit r x, f x := by
      rw [mul_sum, mul_sum, sum_filter (s := X) (p := fun x => ∀ r ∈ insert q J, hit r x),
        show (∑ x ∈ X, if ∀ r ∈ insert q J, hit r x then b q * f x else 0) =
          ∑ x ∈ S, b q * ind hit q x * f x from ?_, ← sum_add_distrib]
      · exact sum_congr rfl fun x _ => by ring
      · rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        simp only [forall_mem_insert, ind]
        by_cases h3 : hit q x <;> by_cases h4 : ∀ r ∈ J, hit r x <;> simp [h3, h4]
    rw [e1]
    set A := ∑ x ∈ S, f x
    set B := ∑ x ∈ X with ∀ r ∈ insert q J, hit r x, f x
    set m := Y * (∏ q ∈ J, g q) * ∏ q ∈ U, (a q + b q * g q)
    set e := E * ∏ q ∈ U, (|a q| + |b q|)
    have e2 : a q * A + b q * B - Y * (∏ q ∈ J, g q) * ((a q + b q * g q) *
        ∏ q ∈ U, (a q + b q * g q)) = a q * (A - m) + b q * (B - g q * m) := by
      simp only [m]; ring
    rw [e2, show E * ((|a q| + |b q|) * ∏ q ∈ U, (|a q| + |b q|)) = |a q| * e + |b q| * e by
      simp only [e]; ring]
    have h2' : |B - g q * m| ≤ e := by
      convert h2 using 3; simp only [m]; ring
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> gcongr

/-- The weight `h q = g q / (1 - g q)`. -/
def hw (q : ι) : ℝ := g q / (1 - g q)

/-- Constant and linear coefficient of the factor of `φ_L φ_L'` at `q`. -/
def ca (L L' : Finset ι) (q : ι) : ℝ :=
  if q ∈ L ∧ q ∈ L' then hw g q ^ 2 else hw g q

def cb (L L' : Finset ι) (q : ι) : ℝ :=
  if q ∈ L ∧ q ∈ L' then (hw g q + -1 / (1 - g q)) ^ 2 - hw g q ^ 2 else -1 / (1 - g q)

/-- The orthogonal function attached to `L`. -/
def phi (L : Finset ι) (x : α) : ℝ := ∏ q ∈ L, (hw g q + -1 / (1 - g q) * ind hit q x)

lemma phi_mul_phi (L L' : Finset ι) (x : α) :
    phi hit g L x * phi hit g L' x =
      ∏ q ∈ L ∪ L', (ca g L L' q + cb g L L' q * ind hit q x) := by
  set ψ := fun q => hw g q + -1 / (1 - g q) * ind hit q x
  have e : ∀ M : Finset ι, M ⊆ L ∪ L' → phi hit g M x = ∏ q ∈ L ∪ L', if q ∈ M then ψ q else 1 :=
    fun M hM => by rw [prod_ite_mem, inter_eq_right.2 hM]; rfl
  rw [e L subset_union_left, e L' subset_union_right, ← prod_mul_distrib]
  refine prod_congr rfl fun q hq => ?_
  simp only [ca, cb, ψ, hw, ind]
  by_cases h1 : q ∈ L <;> by_cases h2 : q ∈ L' <;> by_cases h3 : hit q x <;>
    simp_all <;> ring

lemma phi_orth (L L' : Finset ι) (hg : ∀ q ∈ L ∪ L', 0 < g q ∧ g q ≤ 1 / 2) :
    ∏ q ∈ L ∪ L', (ca g L L' q + cb g L L' q * g q) = if L = L' then ∏ q ∈ L, hw g q else 0 := by
  split_ifs with h
  · subst h
    rw [union_self]
    refine prod_congr rfl fun q hq => ?_
    obtain ⟨h1, h2⟩ := hg q (mem_union_left _ hq)
    have : 1 - g q ≠ 0 := by intro h; linarith
    simp only [ca, cb, hw, hq, and_self, ite_true]
    field_simp; ring
  · obtain ⟨q, hq, hq'⟩ : ∃ q ∈ L ∪ L', ¬ (q ∈ L ∧ q ∈ L') := by
      by_contra hc
      push Not at hc
      exact h (ext fun q => ⟨fun h1 => (hc q (mem_union_left _ h1)).2,
        fun h2 => (hc q (mem_union_right _ h2)).1⟩)
    refine prod_eq_zero hq ?_
    simp only [ca, cb, hw, hq', ite_false]; ring

lemma phi_err (L L' : Finset ι) (hg : ∀ q ∈ L ∪ L', 0 < g q ∧ g q ≤ 1 / 2) :
    ∏ q ∈ L ∪ L', (|ca g L L' q| + |cb g L L' q|) ≤ 3 ^ #(L ∪ L') := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun q hq => ?_
  obtain ⟨h1, h2⟩ := hg q hq
  have h3 : 0 < 1 - g q := by linarith
  have h4 : 0 ≤ hw g q := div_nonneg h1.le h3.le
  unfold ca cb
  split_ifs
  · have e : hw g q + -1 / (1 - g q) = -1 := by
      rw [hw, ← add_div, div_eq_iff h3.ne']; ring
    have h5 : hw g q ≤ 1 := (div_le_one h3).2 (by linarith)
    have h6 : hw g q ^ 2 ≤ 1 := pow_le_one₀ h4 h5
    rw [e, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg h4, abs_div, abs_neg, abs_one, abs_of_pos h3, hw, ← add_div,
      div_le_iff₀ h3]
    linarith

/-- **Selberg's upper bound sieve.** `D` is any family of finite sets of indices containing
`∅`. The number of points of `X` hit by no index occurring in `D` is at most
`Y / G + E B #D²`, where `G = ∑_{L ∈ D} ∏_{q ∈ L} g q / (1 - g q) ≥ 1`. -/
theorem selberg (D : Finset (Finset ι)) (hD : ∅ ∈ D) (Y E B : ℝ) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hg : ∀ L ∈ D, ∀ q ∈ L, 0 < g q ∧ g q ≤ 1 / 2)
    (h : ∀ L ∈ D, ∀ L' ∈ D, ∀ J ⊆ L ∪ L', |cnt X hit J - Y * ∏ q ∈ J, g q| ≤ E)
    (hcard : ∀ L ∈ D, ∀ L' ∈ D, (3 : ℝ) ^ #(L ∪ L') ≤ B) :
    (#{x ∈ X | ∀ L ∈ D, ∀ q ∈ L, ¬ hit q x} : ℝ) ≤
      Y / (∑ L ∈ D, ∏ q ∈ L, hw g q) + E * B * #D ^ 2 := by
  set G := ∑ L ∈ D, ∏ q ∈ L, hw g q with hGdef
  have hG : 1 ≤ G := by
    have := single_le_sum (f := fun L => ∏ q ∈ L, hw g q) (fun L hL => prod_nonneg fun q hq =>
      div_nonneg (hg L hL q hq).1.le (by linarith [(hg L hL q hq).2])) hD
    simpa using this
  set F := fun x => ∑ L ∈ D, phi hit g L x
  have hsurv : (#{x ∈ X | ∀ L ∈ D, ∀ q ∈ L, ¬ hit q x} : ℝ) * G ^ 2 ≤ ∑ x ∈ X, F x ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ X) fun x _ _ => sq_nonneg (F x))
    rw [mem_filter] at hx
    congr 1
    exact sum_congr rfl fun L hL => prod_congr rfl fun q hq => by simp [ind, hx.2 L hL q hq]
  have hpair : ∀ L ∈ D, ∀ L' ∈ D, ∑ x ∈ X, phi hit g L x * phi hit g L' x ≤
      (if L = L' then Y * ∏ q ∈ L, hw g q else 0) + E * B := by
    intro L hL L' hL'
    have hg' : ∀ q ∈ L ∪ L', 0 < g q ∧ g q ≤ 1 / 2 := fun q hq =>
      (mem_union.1 hq).elim (hg L hL q) (hg L' hL' q)
    have := (abs_le.1 (expand_le X hit g Y E (ca g L L') (cb g L L') (L ∪ L') ∅
      (disjoint_empty_right _) (by simpa using h L hL L' hL'))).2
    simp only [notMem_empty, false_implies, implies_true, filter_true, prod_empty,
      mul_one, phi_orth g L L' hg', mul_ite, mul_zero] at this
    simp only [phi_mul_phi]
    have := mul_le_mul_of_nonneg_left ((phi_err g L L' hg').trans (hcard L hL L' hL')) hE
    linarith
  have hsq : ∑ x ∈ X, F x ^ 2 ≤ Y * G + E * B * #D ^ 2 := by
    calc ∑ x ∈ X, F x ^ 2 = ∑ L ∈ D, ∑ L' ∈ D, ∑ x ∈ X, phi hit g L x * phi hit g L' x := by
          simp only [F, sq, sum_mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun L _ => sum_comm
      _ ≤ ∑ L ∈ D, ∑ L' ∈ D, ((if L = L' then Y * ∏ q ∈ L, hw g q else 0) + E * B) :=
          sum_le_sum fun L hL => sum_le_sum fun L' hL' => hpair L hL L' hL'
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
          rw [sum_congr rfl fun L hL => ite_eq_left hL, ← mul_sum]; ring
  have hG0 : 0 < G := by linarith
  have h5 : E * B * #D ^ 2 ≤ E * B * #D ^ 2 * G ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hG)
  refine le_of_mul_le_mul_right (hsurv.trans (hsq.trans ?_)) (pow_pos hG0 2)
  rw [add_mul, show Y / G * G ^ 2 = Y * G by field_simp]
  linarith

end

end CubicSupply.Pr
end
