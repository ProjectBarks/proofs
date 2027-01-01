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

public import FunctionFieldKernel.Inputs.Defs
public import FunctionFieldKernel.Detect.Central
public import FunctionFieldKernel.Abelian.Exist

/-!
# Reduction of `NoCentral` to central quotients of prime order

A `PrimeQuot X q` is a continuous surjective homomorphism `C → 𝔽_q`, invariant under
conjugation by `Ĝ`. Its kernel `N` cuts out a central extension `1 → 𝔽_q → Ĝ/N → G(A_S) → 1`
split over `G(k)`. If no such quotient exists, `NoCentral Z` holds.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open KernelCore
open scoped Topology

set_option autoImplicit false

namespace Metaplectic

noncomputable section

/-- `ℝ/ℤ` has no small subgroups. -/
theorem circle_eq_zero {x : AddCircle (1 : ℝ)} (h : ∀ n : ℕ, ‖n • x‖ < 1 / 4) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H r => ?_
  set s : ℝ := r - round r with hs
  have hrs : (r : AddCircle (1 : ℝ)) = s := by
    rw [hs, AddCircle.coe_sub, eq_comm, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round r, by simp⟩
  change ∀ n : ℕ, ‖n • (r : AddCircle (1 : ℝ))‖ < 1 / 4 at h
  change (r : AddCircle (1 : ℝ)) = 0
  rw [hrs] at h ⊢
  have hnorm : ∀ t : ℝ, |t| ≤ 1 / 2 → ‖(t : AddCircle (1 : ℝ))‖ = |t| := fun t ht =>
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by simpa using ht)
  have key : ∀ k : ℕ, |(2 : ℝ) ^ k * s| < 1 / 4 := by
    intro k
    induction k with
    | zero =>
      have := h 1
      rw [one_nsmul, hnorm s (abs_sub_round r)] at this
      simpa using this
    | succ k ih =>
      have := h (2 ^ (k + 1))
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at this
      push_cast at this
      have e : |(2 : ℝ) ^ (k + 1) * s| = 2 * |(2 : ℝ) ^ k * s| := by
        rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc, abs_mul, abs_two]
      rw [hnorm _ (by rw [e]; linarith)] at this
      exact this
  by_contra hne
  have hs0 : 0 < |s| := abs_pos.2 fun h0 => hne (by rw [h0]; rfl)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / |s|) (one_lt_two : (1 : ℝ) < 2)
  have := key k
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at this
  rw [div_lt_iff₀ hs0] at hk
  linarith

variable {Z : Setup}

/-- A continuous surjective homomorphism `C → 𝔽_q` invariant under conjugation by `Ĝ`.
The values of `χ` outside `C` carry no meaning. -/
structure PrimeQuot (X : Completion Z) (q : ℕ) where
  prime : q.Prime
  χ : X.E → ZMod q
  mul : ∀ c ∈ X.C, ∀ d ∈ X.C, χ (c * d) = χ c + χ d
  conj : ∀ (e : X.E), ∀ c ∈ X.C, χ (e * c * e⁻¹) = χ c
  near : ∃ H : Subgroup X.E, IsOpen (H : Set X.E) ∧ ∀ c ∈ X.C, c ∈ H → χ c = 0
  ne : ∃ c ∈ X.C, χ c ≠ 0

/-- A nonzero invariant character of `C` yields a central quotient of prime order. -/
theorem exists_primeQuot (X : Completion Z) (hC : IsCompact (X.C : Set X.E))
    (χ : X.C → AddCircle (1 : ℝ)) (hc : Continuous χ) (hmul : ∀ c d, χ (c * d) = χ c + χ d)
    (hinv : ∀ (g : Z.G) (c d : X.C), (d : X.E) = X.ι g * c * (X.ι g)⁻¹ → χ d = χ c)
    {c₀ : X.C} (h₀ : χ c₀ ≠ 0) : ∃ q, Nonempty (PrimeQuot X q) := by
  classical
  let f : X.C →* Multiplicative (AddCircle (1 : ℝ)) :=
    { toFun := fun c => Multiplicative.ofAdd (χ c)
      map_one' := by
        have := hmul 1 1
        rw [mul_one] at this
        exact (by simpa using this : χ 1 = 0)
      map_mul' := hmul }
  have hinv' : ∀ (e : X.E) (c : X.C), χ (X.cj e c) = χ c := fun e c => by
    have hcont : Continuous fun e : X.E => χ (X.cj e c) :=
      hc.comp (Continuous.subtype_mk (by fun_prop) _)
    exact congrFun (X.dense_ι.equalizer hcont continuous_const
      (funext fun g => hinv g c _ rfl)) e
  -- the kernel is open
  have hopen : IsOpen {c : X.C | ‖χ c‖ < 1 / 4} :=
    isOpen_lt hc.norm continuous_const
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 hopen
  have h1 : χ 1 = 0 := map_one f
  have hU1 : (1 : X.E) ∈ U :=
    (Set.ext_iff.1 hUe 1).2 (show ‖χ 1‖ < 1 / 4 by rw [h1, norm_zero]; norm_num)
  obtain ⟨H, hH, hHU⟩ := X.basisE U (hU.mem_nhds hU1)
  have hker : H.subgroupOf X.C ≤ f.ker := fun c hcH => by
    change χ c = 0
    refine circle_eq_zero fun n => ?_
    have hn : χ (c ^ n) = n • χ c := map_pow f c n
    rw [← hn]
    exact (Set.ext_iff.1 hUe (c ^ n)).1 (hHU ((H.subgroupOf X.C).pow_mem hcH n))
  have : CompactSpace X.C := isCompact_iff_compactSpace.1 hC
  have hkerO : IsOpen (f.ker : Set X.C) :=
    Subgroup.isOpen_mono hker (hH.preimage continuous_subtype_val)
  have : Finite (X.C ⧸ f.ker) := Subgroup.quotient_finite_of_isOpen _ hkerO
  have : Finite f.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hne : f.rangeRestrict c₀ ≠ 1 := fun h => h₀ (congrArg Subtype.val h)
  obtain ⟨q, hq, ψ, x, hx⟩ := AbelianLayer.exists_char_of_finite hne
  obtain ⟨d, rfl⟩ := f.rangeRestrict_surjective x
  let Y : X.C →* Multiplicative (ZMod q) := ψ.comp f.rangeRestrict
  let y : X.C → ZMod q := fun c => Multiplicative.toAdd (Y c)
  have hy : ∀ c d, χ c = χ d → y c = y d := fun c d h => by
    have : f.rangeRestrict c = f.rangeRestrict d := Subtype.ext h
    simp only [y, Y, MonoidHom.comp_apply, this]
  refine ⟨q, ⟨⟨hq, fun e => if h : e ∈ X.C then y ⟨e, h⟩ else 0, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro c hc d hd
    rw [dite_eq_left (mul_mem hc hd), dite_eq_left hc, dite_eq_left hd]
    exact congrArg Multiplicative.toAdd (map_mul Y ⟨c, hc⟩ ⟨d, hd⟩)
  · intro e c hc
    rw [dite_eq_left (X.θ.normal_ker.conj_mem _ hc e), dite_eq_left hc]
    exact hy _ _ (hinv' e ⟨c, hc⟩)
  · refine ⟨H, hH, fun c hc hcH => ?_⟩
    rw [dite_eq_left hc]
    have : f.rangeRestrict ⟨c, hc⟩ = 1 := Subtype.ext (hker hcH)
    simp [y, Y, this]
  · exact ⟨d, d.2, by rw [dite_eq_left d.2]; exact hx⟩

/-- If no central quotient of prime order exists, `NoCentral Z` holds. -/
theorem noCentral_of_isEmpty (hG : GroupApi Z)
    (h : ∀ (X : Completion Z) (q : ℕ), IsEmpty (PrimeQuot X q)) : NoCentral Z :=
  fun X _ ⟨hle, _, hcl⟩ hcen => KernelCore.Detect.eq_of_central X.C X.ι X.basisE
    (fun χ hc hmul hinv c => by
      by_contra h₀
      obtain ⟨q, ⟨P⟩⟩ := exists_primeQuot X (hG.2.2.2.2 X).compact_C χ hc hmul hinv h₀
      exact (h X q).false P) hle hcl hcen

end

end Metaplectic
