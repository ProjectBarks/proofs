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

public import QuaternionKernel.Squares.Bridge

/-!
# Integral members of the family
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical

namespace QuaternionKernel.Squares

open IsDedekindDomain NumberField Ideal

variable {K : Type} [Field K] [NumberField K] {T Q S q₀ : Finset (Pl K)} {A c z h : 𝓞 K}

theorem odd_of_six {q : Pl K} (h : (6 : 𝓞 K) ∉ q.asIdeal) : (2 : 𝓞 K) ∉ q.asIdeal := fun h2 =>
  h (by rw [show (6 : 𝓞 K) = 2 * 3 by norm_num]; exact mul_mem_right _ _ h2)

theorem ord_of_shape {q : Pl K} (hz : z ≠ 0) (hh : h ≠ 0) (hq : q ∈ q₀) (hqT : q ∈ T)
    (e : span {z} = rad q₀ * out T z) (hhT : h ∉ q.asIdeal) : ord q (up z * up h) = 1 := by
  rw [ord_mul q (coe_ne_zero' hz) (coe_ne_zero' hh), (ord_coe_eq_zero q hh).2 hhT,
    ord_eq_ex q hz, e, ex_mul q (rad_ne _) (out_ne _ _), ex_rad, ite_eq_left hq, out,
    ex_outI_of_mem T hqT]
  simp

theorem not_isSquare_of_shape {F : 𝓞 K} (hF : F ≠ 0) (hs : Squarefree (out T F))
    (h1 : out T F ≠ 1) : ¬ IsSquare (up F) := by
  rintro ⟨r, hr⟩
  apply h1
  refine eq_of_ex (out_ne _ _) one_ne_zero fun q => ?_
  rw [ex_one]
  by_cases hq : q ∈ T
  · exact ex_outI_of_mem T hq _
  have hle : ex q (out T F) ≤ 1 := by
    by_contra! hlt
    refine q.prime.not_isUnit (hs _ ((dvd_iff_ex (mul_ne_zero q.ne_bot q.ne_bot)
      (out_ne _ _)).2 fun w => ?_))
    rw [ex_mul w q.ne_bot q.ne_bot, ex_pl]
    split_ifs with e
    · subst e; exact hlt
    · exact Nat.zero_le _
  have he := even_ord_sq q r
  rw [← hr, ← ord_out T hq hF] at he
  obtain ⟨i, hi⟩ := he
  omega

theorem ord_ratio (hA : A ≠ 0) (hc : c ≠ 0) (hz : z ≠ 0) {v : Pl K} (hv : A ∉ v.asIdeal) :
    ord v (up c * up c * up z / up A) = 2 * ord v (up c) + ord v (up z) := by
  have hc' := coe_ne_zero' hc
  rw [ord_div v (mul_ne_zero (mul_ne_zero hc' hc') (coe_ne_zero' hz)) (coe_ne_zero' hA),
    ord_mul v (mul_ne_zero hc' hc') (coe_ne_zero' hz), ord_mul v hc' hc',
    (ord_coe_eq_zero v hA).2 hv]
  ring

theorem notMem_of_unitSq (hz : z ≠ 0) (hh : h ≠ 0) {v : Pl K} (hu : UnitSq v (up z * up h)) :
    z * h ∉ v.asIdeal := (ord_coe_eq_zero v (mul_ne_zero hz hh)).1 hu.2.1

/-- An integral member of the family satisfies the hypotheses of Lemma 5. -/
theorem fam_of_int (hs : Setting T Q) (hST : S ⊆ T) (hq : ∀ q ∈ q₀, q ∈ T)
    (hA : A ≠ 0) (hAS : ∀ v ∉ S, A ∉ v.asIdeal) (hc : c ≠ 0) (hz : z ≠ 0) (hh : h ≠ 0)
    (e : h = A + c ^ 2 * z) (ez : span {z} = rad q₀ * out T z)
    (hhT : ∀ v ∈ T, h ∉ v.asIdeal) (hneg : ∀ v ∈ Q, ResSq v (-1))
    (hsplit : ∀ v ∈ Q, c ∈ v.asIdeal ∧ UnitSq v (up z * up h)) (hsep : Separates T Q)
    (hstar : IsSquare (-1 : K) ∨ ∃ q ∈ q₀, ¬ ResSq q (-1)) (hcl : Setting.CleanI T Q z h) :
    Fam T Q S (up A) (up c) (up z) (up h) where
  A0 := coe_ne_zero' hA
  c0 := coe_ne_zero' hc
  z0 := coe_ne_zero' hz
  h0 := coe_ne_zero' hh
  eq := by rw [e, sq]; rfl
  sub := hST
  odd := hs.odd
  suppA q hq := (ord_coe_eq_zero q hA).2 (hAS q fun h => hq (hST h))
  int v hv := intAt_of_nonneg v (by
    rw [ord_ratio hA hc hz (hAS v hv)]
    have := ord_coe_nonneg v c; have := ord_coe_nonneg v z; omega)
  out := hs.disj
  negone v hv := by
    have := (sqAt_coe_iff v (a := -1)
      (by simpa using (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top)).2 (hneg v hv)
    simpa using this
  sqF v hv := (hsplit v hv).2
  small v hv := by
    rw [ord_ratio hA hc hz (hAS v fun h => hs.disj v hv (hST h))]
    have := (ord_coe_pos v hc).2 (hsplit v hv).1; have := ord_coe_nonneg v z; omega
  sep := hsep
  nonnorm := hstar.imp_right fun ⟨q, hq0, hn⟩ =>
    ⟨q, by rw [ord_of_shape hz hh hq0 (hq q hq0) ez (hhT q (hq q hq0))]; exact odd_one, hn⟩
  clean := hs.cleanEl hz hh (hs.adm_out (mul_ne_zero hz hh) fun v hv =>
    notMem_of_unitSq hz hh (hsplit v hv).2) hcl

/-- The choice of `q_*`. -/
theorem exists_star (S : Finset (Pl K))
    (hm : ∀ b : 𝓞 K, ¬ IsSquare (up b) → {v : Pl K | (2 : 𝓞 K) ∉ v.asIdeal ∧
      b ∉ v.asIdeal ∧ ¬ ResSq v b}.Infinite) :
    ∃ P : Finset (Pl K), (∀ q ∈ P, q ∉ S) ∧
      (IsSquare (-1 : K) ∨ ∃ q ∈ P, (2 : 𝓞 K) ∉ q.asIdeal ∧ ¬ ResSq q (-1)) := by
  by_cases h : IsSquare (-1 : K)
  · exact ⟨∅, by simp, Or.inl h⟩
  obtain ⟨q, ⟨h2, -, hn⟩, hq⟩ := ((hm (-1) (by simpa using h)).sdiff S.finite_toSet).nonempty
  exact ⟨{q}, by simpa using hq, Or.inr ⟨q, Finset.mem_singleton_self q, h2, hn⟩⟩

end QuaternionKernel.Squares
