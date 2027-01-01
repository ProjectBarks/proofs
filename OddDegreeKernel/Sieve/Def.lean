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

public import OddDegreeKernel.Inputs
public import OddDegreeKernel.Sieve.Sq
public import TauCeti.Algebra.Polynomial.MapZMod
import all TauCeti.Algebra.Polynomial.MapZMod

/-! Deficient polynomials lie in boundedly many classes modulo `q²`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs

noncomputable section

/-- `f` lies in `(q, h)²` for a monic `h` of degree `d`. -/
def Def (q d : ℕ) (f : ℤ[X]) : Prop :=
  ∃ h k r : ℤ[X], h.Monic ∧ h.natDegree = d ∧ k.Monic ∧ d + d + k.natDegree = f.natDegree ∧
    f = h ^ 2 * k + C (q : ℤ) * r ∧ castP (ZMod q) h ∣ castP (ZMod q) r

theorem castP_def {q : ℕ} {f h k r : ℤ[X]} (hf : f = h ^ 2 * k + C (q : ℤ) * r) :
    castP (ZMod q) f = castP (ZMod q) h ^ 2 * castP (ZMod q) k := by
  rw [hf]; simp [castP]

/-- Two deficient polynomials with the same factorization modulo `q` that agree outside the
coefficients of `x, …, x^d` agree modulo `q²`. -/
theorem dvd_sub_of_same {q d : ℕ} [Fact q.Prime] (hd1 : 1 ≤ d) {f f' h k r h' k' r' : ℤ[X]}
    (hm : h.Monic) (hd : h.natDegree = d)
    (hf : f = h ^ 2 * k + C (q : ℤ) * r) (hr : castP (ZMod q) h ∣ castP (ZMod q) r)
    (hf' : f' = h' ^ 2 * k' + C (q : ℤ) * r') (hr' : castP (ZMod q) h' ∣ castP (ZMod q) r')
    (hh : castP (ZMod q) h' = castP (ZMod q) h) (hk : castP (ZMod q) k' = castP (ZMod q) k)
    (h0 : f.coeff 0 = -1) (hagree : ∀ i, i = 0 ∨ d < i → f'.coeff i = f.coeff i) (i : ℕ) :
    (q : ℤ) ^ 2 ∣ f'.coeff i - f.coeff i := by
  obtain ⟨l, s, rfl⟩ := exists_eq_mul_add_C_mul_of_map_zmod_dvd hr
  obtain ⟨l', s', rfl⟩ := exists_eq_mul_add_C_mul_of_map_zmod_dvd hr'
  obtain ⟨a, ha⟩ := exists_C_mul_eq_sub_of_map_zmod_eq hh
  obtain ⟨b, hb⟩ := exists_C_mul_eq_sub_of_map_zmod_eq hk
  obtain rfl : h' = h + C (q : ℤ) * a := by rw [ha]; ring
  obtain rfl : k' = k + C (q : ℤ) * b := by rw [hb]; ring
  obtain ⟨m, t, hE⟩ : ∃ m t : ℤ[X], f' - f = C (q : ℤ) * (h * m + C (q : ℤ) * t) :=
    ⟨2 * a * k + h * b + l' - l,
      a ^ 2 * k + 2 * a * h * b + C (q : ℤ) * a ^ 2 * b + a * l' + s' - s, by
      rw [hf, hf']; ring⟩
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hEc : ∀ i, f'.coeff i - f.coeff i = q * (h * m + C (q : ℤ) * t).coeff i := fun i => by
    rw [← coeff_sub, hE, coeff_C_mul]
  have hEz : ∀ i, i = 0 ∨ d < i → (castP (ZMod q) (h * m + C (q : ℤ) * t)).coeff i = 0 :=
    fun i hi => by
    have := hEc i
    rw [hagree i hi, sub_self] at this
    rw [castP, coeff_map, (mul_eq_zero.1 this.symm).resolve_left hq0, map_zero]
  have hEm : castP (ZMod q) (h * m + C (q : ℤ) * t) = castP (ZMod q) h * castP (ZMod q) m := by
    simp [castP]
  have hh0 : (castP (ZMod q) h).coeff 0 ≠ 0 := fun hz => by
    have := congrArg (fun p => p.coeff 0) (castP_def hf)
    simp only [mul_coeff_zero, sq, hz, zero_mul] at this
    rw [castP, coeff_map, h0] at this
    simp at this
  have hcop : IsCoprime (castP (ZMod q) h) X :=
    ((irreducible_X (R := ZMod q)).coprime_iff_not_dvd.2 fun hx => hh0 (X_dvd_iff.1 hx)).symm
  obtain ⟨E', hE'⟩ := X_dvd_iff.2 (hEz 0 (Or.inl rfl))
  have hdvd : castP (ZMod q) h ∣ E' := hcop.dvd_of_dvd_mul_left ⟨_, hE' ▸ hEm⟩
  have hE'0 : E' = 0 := by
    by_contra hne
    have h1 : E'.natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [← coeff_X_mul, ← hE']; exact hEz _ (Or.inr (by omega))
    have h2 := natDegree_le_of_dvd hdvd hne
    rw [castP, hm.natDegree_map, hd] at h2
    omega
  have : (q : ℤ) ∣ (h * m + C (q : ℤ) * t).coeff i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (castP (ZMod q) (h * m + C (q : ℤ) * t)).coeff i = 0 := by rw [hE', hE'0]; simp
    rwa [castP, coeff_map] at this
  rw [hEc, sq]; exact mul_dvd_mul_left _ this

/-- Deficient polynomials lie in boundedly many classes modulo `q²`, for one degree `d`. -/
theorem exists_def_le {d e : ℕ} (hd : 1 ≤ d) :
    ∃ C q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ < q → ∀ T : Finset ℤ[X],
      (∀ f ∈ T, f.natDegree = d + d + e ∧ f.coeff 0 = -1 ∧ Def q d f) →
      (∀ f ∈ T, ∀ f' ∈ T, ∀ i, d < i → f.coeff i = f'.coeff i) →
      ∃ κ : ℤ[X] → ℕ, (∀ f ∈ T, κ f < C) ∧
        ∀ f ∈ T, ∀ f' ∈ T, κ f = κ f' → ∀ i, (q : ℤ) ^ 2 ∣ f'.coeff i - f.coeff i := by
  classical
  obtain ⟨C, q₀, hC⟩ := exists_sq_fiber_le (e := e) hd
  refine ⟨C, q₀, fun q hq hq₀ T hT hag => ?_⟩
  have : Fact q.Prime := ⟨hq⟩
  choose! h k r hm hdeg hkm hkd hf hr using fun f hf => (hT f hf).2.2
  have hke : ∀ f ∈ T, (k f).natDegree = e := fun f hfT => by
    have := hkd f hfT; rw [(hT f hfT).1] at this; omega
  let x : ℤ[X] → Fin d ⊕ Fin e → ZMod q := fun f =>
    Sum.elim (top d (castP (ZMod q) (h f))) (top e (castP (ZMod q) (k f)))
  have xh : ∀ f ∈ T, mon (x f ∘ Sum.inl) = castP (ZMod q) (h f) := fun f hfT =>
    mon_top ((hm f hfT).map _) (by rw [castP, (hm f hfT).natDegree_map, hdeg f hfT])
  have xk : ∀ f ∈ T, mon (x f ∘ Sum.inr) = castP (ZMod q) (k f) := fun f hfT =>
    mon_top ((hkm f hfT).map _) (by rw [castP, (hkm f hfT).natDegree_map, hke f hfT])
  have xc : ∀ f ∈ T, ∀ i ≤ d + d + e, (sqp (x f)).coeff i = (f.coeff (d + d + e - i) : ZMod q) :=
    fun f hfT i hi => by
      rw [← mon_sq_coeff _ hi, xh f hfT, xk f hfT, ← castP_def (hf f hfT), castP, coeff_map]; rfl
  have hcard : (T.image x).card ≤ C := by
    refine hC (ZMod q) (by rwa [ZMod.ringChar_zmod_n]) _ fun y hy y' hy' i hi => ?_
    obtain ⟨f, hfT, rfl⟩ := mem_image.1 hy
    obtain ⟨f', hfT', rfl⟩ := mem_image.1 hy'
    have hle : i ≤ d + d + e := by omega
    rw [xc f hfT i hle, xc f' hfT' i hle]
    rcases hi with hi | rfl
    · rw [hag f hfT f' hfT' _ (by omega)]
    · rw [Nat.sub_self, (hT f hfT).2.1, (hT f' hfT').2.1]
  let κ : (Fin d ⊕ Fin e → ZMod q) → ℕ := fun y =>
    if hy : y ∈ T.image x then ((T.image x).equivFin ⟨y, hy⟩ : ℕ) else 0
  refine ⟨fun f => κ (x f), fun f hfT => ?_, fun f hfT f' hfT' he => ?_⟩
  · simp only [κ, mem_image_of_mem x hfT, ↓reduceDIte]
    exact lt_of_lt_of_le (Fin.is_lt _) hcard
  · simp only [κ, mem_image_of_mem x hfT, mem_image_of_mem x hfT', ↓reduceDIte] at he
    have hx : x f = x f' := congrArg Subtype.val ((T.image x).equivFin.injective (Fin.ext he))
    refine dvd_sub_of_same hd (hm f hfT) (hdeg f hfT) (hf f hfT) (hr f hfT) (hf f' hfT') (hr f' hfT') ?_ ?_
      (hT f hfT).2.1 fun i hi => ?_
    · rw [← xh f hfT, ← xh f' hfT', hx]
    · rw [← xk f hfT, ← xk f' hfT', hx]
    · rcases hi with rfl | hi
      · rw [(hT f hfT).2.1, (hT f' hfT').2.1]
      · exact hag f' hfT' f hfT i hi

/-- The same bound, uniformly for `1 ≤ d` and `2d ≤ n`. -/
theorem exists_deficient_le (n : ℕ) :
    ∃ C q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ < q → ∀ d, 1 ≤ d → d + d ≤ n → ∀ T : Finset ℤ[X],
      (∀ f ∈ T, f.natDegree = n ∧ f.coeff 0 = -1 ∧ Def q d f) →
      (∀ f ∈ T, ∀ f' ∈ T, ∀ i, d < i → f.coeff i = f'.coeff i) →
      ∃ κ : ℤ[X] → ℕ, (∀ f ∈ T, κ f < C) ∧
        ∀ f ∈ T, ∀ f' ∈ T, κ f = κ f' → ∀ i, (q : ℤ) ^ 2 ∣ f'.coeff i - f.coeff i := by
  classical
  have H : ∀ d : ℕ, ∃ C q₀ : ℕ, 1 ≤ d → d + d ≤ n → ∀ q : ℕ, q.Prime → q₀ < q →
      ∀ T : Finset ℤ[X],
      (∀ f ∈ T, f.natDegree = n ∧ f.coeff 0 = -1 ∧ Def q d f) →
      (∀ f ∈ T, ∀ f' ∈ T, ∀ i, d < i → f.coeff i = f'.coeff i) →
      ∃ κ : ℤ[X] → ℕ, (∀ f ∈ T, κ f < C) ∧
        ∀ f ∈ T, ∀ f' ∈ T, κ f = κ f' → ∀ i, (q : ℤ) ^ 2 ∣ f'.coeff i - f.coeff i := fun d => by
    by_cases h : 1 ≤ d ∧ d + d ≤ n
    · obtain ⟨C, q₀, hC⟩ := exists_def_le (e := n - (d + d)) h.1
      rw [Nat.add_sub_cancel' h.2] at hC
      exact ⟨C, q₀, fun _ _ => hC⟩
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ h⟩
  choose C q₀ hC using H
  refine ⟨∑ d ∈ range (n + 1), C d, ∑ d ∈ range (n + 1), q₀ d, fun q hq hq₀ d hd hdn T hT hag => ?_⟩
  have hmem : d ∈ range (n + 1) := mem_range.2 (by omega)
  obtain ⟨κ, hκ, hκ'⟩ := hC d hd hdn q hq
    ((single_le_sum (f := q₀) (fun _ _ => Nat.zero_le _) hmem).trans_lt hq₀) T hT hag
  exact ⟨κ, fun f hf => (hκ f hf).trans_le (single_le_sum (f := C) (fun _ _ => Nat.zero_le _) hmem),
    hκ'⟩

end

end CountPart.Sv
