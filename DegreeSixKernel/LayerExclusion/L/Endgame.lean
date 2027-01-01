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
public import DegreeSixKernel.LayerExclusion.L.InvSet
public import DegreeSixKernel.KernelCore.Defs
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The common end of the proofs in Sections 11 and 12

A window is a finite group `Q` containing an element `c`, with a homomorphism `q : Q →* P` and a homomorphism `Γ →* Q` whose image contains `ker q`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.L

open Real Filter

/-- A finite extension of `P` by `ker q` with a distinguished element `c`. -/
structure Window (Γ : Type) [Group Γ] where
  Q : Type
  P : Type
  [gQ : Group Q]
  [gP : Group P]
  [fQ : Finite Q]
  [fP : Finite P]
  pr : Γ →* Q
  q : Q →* P
  c : Q
  ker_le : q.ker ≤ pr.range

attribute [instance] Window.gQ Window.gP Window.fQ Window.fP

/-- Every good element `g` gives `[g, c]` commuting with some `s` such that
`|S(g,s)| ≤ ε |B|`. -/
def Window.Catches {Γ : Type} [Group Γ] (W : Window Γ) (good : Set Γ) (ε : ℝ) : Prop :=
  ∀ g ∈ good, ∃ s : Γ, Commute (cm (W.pr g) W.c) (W.pr s) ∧
    (Nat.card (commSet W.q W.c (W.q (W.pr g)) (W.q (W.pr s))) : ℝ) ≤ ε * Nat.card W.q.ker

/-- The image of `Γ` in `P`. -/
abbrev Window.img {Γ : Type} [Group Γ] (W : Window Γ) : Subgroup W.P := (W.q.comp W.pr).range

/-- Windows of scale `R = p^(3n)` for every `n ≥ 1`, with uniform constants bounding the
images of `Γ` in `P` and `Q`. -/
def Windows {Γ : Type} [Group Γ] (p : ℕ) (C c : ℝ) (d : ℕ) (good : Set Γ) : Prop :=
  ∀ n, 1 ≤ n → ∃ W : Window Γ,
    (Nat.card W.img : ℝ) ≤ C * ((p : ℝ) ^ (3 * n)) ^ d ∧
    log (Nat.card W.pr.range) ≤ C * ((p : ℝ) ^ (3 * n)) ^ d ∧
    W.Catches good (exp (-c * (p : ℝ) ^ (3 * n)))

/-- The least `n ≥ 1` with `L ≤ q^n`. -/
theorem exists_scale {q : ℝ} (hq : 1 < q) {L : ℝ} (hL : 1 ≤ L) :
    ∃ n, 1 ≤ n ∧ L ≤ q ^ n ∧ q ^ n ≤ q * L := by
  classical
  have hex : ∃ n, L ≤ q ^ n ∧ 1 ≤ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L hq
    exact ⟨n + 1, hn.le.trans (pow_le_pow_right₀ hq.le n.le_succ), by omega⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h2, h1, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hm, pow_succ']
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rcases m with _ | m
  · simpa using hL
  · exact (not_le.1 fun h => Nat.find_min hex (show m + 1 < Nat.find hex by omega) ⟨h, by omega⟩).le

/-- The invariant set over pairs in the image of `Γ`. -/
def Window.inv {Γ : Type} [Group Γ] (W : Window Γ) (ε : ℝ) : Set W.Q :=
  {x | ∃ g h : W.img, (Nat.card (commSet W.q W.c g h) : ℝ) ≤ ε * Nat.card W.q.ker ∧
    x ∈ commSet W.q W.c g h}

theorem Window.card_inv_le {Γ : Type} [Group Γ] (W : Window Γ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Nat.card (W.inv ε) : ℝ) ≤ (Nat.card W.img : ℝ) ^ 2 * (ε * Nat.card W.q.ker) := by
  classical
  have := Fintype.ofFinite W.Q
  have := Fintype.ofFinite W.img
  let U : W.img × W.img → Finset W.Q := fun gh =>
    if (Nat.card (commSet W.q W.c gh.1 gh.2) : ℝ) ≤ ε * Nat.card W.q.ker then
      Finset.univ.filter (· ∈ commSet W.q W.c gh.1 gh.2) else ∅
  have hU : ∀ gh, ((U gh).card : ℝ) ≤ ε * Nat.card W.q.ker := fun gh => by
    simp only [U]; split_ifs with h
    · rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hsub : W.inv ε ⊆ (Finset.univ.biUnion U : Finset W.Q) := by
    rintro x ⟨g, h, hle, hx⟩
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.mem_coe]
    exact ⟨(g, h), by
      simp only [U, hle, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx⟩
  have h1 : Nat.card (W.inv ε) ≤ ∑ gh, (U gh).card := by
    refine (Nat.card_mono (Finset.finite_toSet _) hsub).trans ?_
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact Finset.card_biUnion_le
  calc (Nat.card (W.inv ε) : ℝ) ≤ ∑ gh, ((U gh).card : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _gh : W.img × W.img, ε * Nat.card W.q.ker := Finset.sum_le_sum fun gh _ => hU gh
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card (α := W.img), Fintype.card_prod]; push_cast; ring

/-- `|pr(Γ)| ≤ |img| |ker q|`. -/
theorem Window.card_range_le {Γ : Type} [Group Γ] (W : Window Γ) :
    Nat.card W.pr.range ≤ Nat.card W.img * Nat.card W.q.ker := by
  let f : W.pr.range →* W.img := (W.q.comp W.pr.range.subtype).codRestrict _ (by
    rintro ⟨_, g, rfl⟩; exact ⟨g, rfl⟩)
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [h1]
  refine Nat.mul_le_mul ?_ ?_
  · rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
    exact Subgroup.card_le_card_group _
  · exact Nat.card_le_card_of_injective (fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩)
      fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : W.q.ker => z.1) h))

/-- A window yields a quotient of `Γ` covering `good`. -/
theorem Window.cover {Γ : Type} [Group Γ] (W : Window Γ) {good : Set Γ} {ε T : ℝ}
    (hε : 0 ≤ ε) (hcat : W.Catches good ε)
    (hP : (Nat.card W.img : ℝ) ^ 2 * ε ≤ exp (-T)) :
    ∃ Inv : Set W.pr.range, (Nat.card Inv : ℝ) ≤ exp (-T) * Nat.card W.pr.range ∧
      good ⊆ W.pr.rangeRestrict ⁻¹' Inv := by
  refine ⟨Subtype.val ⁻¹' W.inv ε, ?_, fun g hg => ?_⟩
  · have h1 : Nat.card (Subtype.val ⁻¹' W.inv ε : Set W.pr.range) ≤ Nat.card (W.inv ε) :=
      Nat.card_le_card_of_injective (fun x => ⟨x.1.1, x.2⟩) fun x y h => by
        have := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext this)
    have h2 : (Nat.card W.q.ker : ℝ) ≤ Nat.card W.pr.range := by
      exact_mod_cast Subgroup.card_le_of_le W.ker_le
    calc _ ≤ (Nat.card (W.inv ε) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := W.card_inv_le hε
      _ = (Nat.card W.img : ℝ) ^ 2 * ε * Nat.card W.q.ker := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨s, hs, hle⟩ := hcat g hg
    exact ⟨⟨_, g, rfl⟩, ⟨_, s, rfl⟩, hle, rfl, W.pr s, rfl, hs⟩

/-- Uniform windows for all allowed places contradict the criterion. -/
theorem false_of_windows {Γ : Type} [Group Γ] {ok : DegreeSixKernel.Place → Prop}
    {good : DegreeSixKernel.Place → Set Γ} (hcrit : KernelCore.NoCover ok good)
    {C c : ℝ} {d : ℕ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ v, ok v → 2 ≤ v.prime ∧ Windows v.prime C c d (good v)) : False := by
  set A := C * (2 / c + 1) ^ d with hA
  have hA0 : 0 < A := by positivity
  set e := 7 * d with he
  have hlog := (isLittleO_log_rpow_atTop (r := 1) one_pos).bound
    (c := 1 / (4 * (e + 1))) (by positivity)
  obtain ⟨T, ⟨v, hv, hvT, hno⟩, hT, hlog⟩ :=
    ((hcrit ((e : ℝ) + 1) (by positivity)).and
      ((eventually_ge_atTop (max 1 A)).and hlog)).exists
  obtain ⟨hp, hW⟩ := h v hv
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTA : A ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  set p : ℝ := (v.prime : ℝ) with hpdef
  have hp1 : (1 : ℝ) < p := by rw [hpdef]; exact_mod_cast hp
  have hq : 1 < p ^ 3 := one_lt_pow₀ hp1 (by norm_num)
  obtain ⟨n, hn, hL, hL'⟩ := exists_scale hq (L := 2 * T / c + 1)
    (le_add_of_nonneg_left (by positivity))
  obtain ⟨W, hP, hQ, hcat⟩ := hW n hn
  rw [pow_mul] at hP hQ hcat
  have hbound : C * ((p ^ 3) ^ n) ^ d ≤ A * T ^ e := by
    have : (p ^ 3) ^ n ≤ (2 / c + 1) * T ^ 7 := by
      calc (p ^ 3) ^ n ≤ p ^ 3 * (2 * T / c + 1) := hL'
        _ ≤ (T ^ 2) ^ 3 * ((2 / c + 1) * T) := by
          gcongr
          rw [add_mul, one_mul, div_mul_eq_mul_div]; linarith
        _ = _ := by ring
    rw [hA, mul_assoc, he, pow_mul, ← mul_pow]
    gcongr
  have hP0 : (0 : ℝ) < Nat.card W.img := by exact_mod_cast Nat.card_pos
  have hlP : 2 * log (Nat.card W.img) ≤ T := by
    have h1 : log (Nat.card W.img) ≤ log (A * T ^ e) := log_le_log hP0 (hP.trans hbound)
    rw [log_mul hA0.ne' (by positivity), log_pow] at h1
    rw [rpow_one, norm_of_nonneg (log_nonneg hT1), norm_of_nonneg hT0.le] at hlog
    have h3 : log A ≤ log T := log_le_log hA0 hTA
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlog
    nlinarith [log_nonneg hT1]
  have hcR : 2 * T ≤ c * (p ^ 3) ^ n := by
    have : 2 * T / c ≤ (p ^ 3) ^ n := by linarith
    rwa [div_le_iff₀' hc] at this
  obtain ⟨Inv, h2, h3⟩ := W.cover (T := T) (exp_pos _).le hcat (by
    rw [← exp_log hP0, ← exp_nat_mul, ← exp_add, exp_le_exp]; push_cast; linarith)
  refine hno W.pr.range W.pr.rangeRestrict W.pr.rangeRestrict_surjective Inv ?_ h2 h3
  rw [rpow_add_one hT0.ne', rpow_natCast]
  calc _ ≤ A * T ^ e := hQ.trans hbound
    _ ≤ T ^ e * T := by rw [mul_comm]; gcongr

end LayerExclusion.L
end
