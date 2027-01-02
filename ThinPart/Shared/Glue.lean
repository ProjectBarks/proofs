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

public import ThinPart.Shared.Split

@[expose] public section

set_option linter.all false

/-!
# Deduction of `GoodC` from the contracts of `Split`
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Shared

open MeasureTheory Matrix ThinPart Real OrbitGeom
open scoped ENNReal

noncomputable section

variable {A : Amb} {P : Arith A}

/-! ## Elementary facts -/

theorem famSet_mono {ι : Type} {t : ι → P.Γ} {R R' : ℝ} (h : R ≤ R') :
    famSet t R ⊆ famSet t R' := fun _ hx i => (hx i).trans h

theorem Rat.Seen.mono {r : Rat P} {R R' : ℝ} {x : A.G} (h : R ≤ R') :
    r.Seen R x → r.Seen R' x := fun ⟨N, t, ht, hx⟩ => ⟨N, t, ht, famSet_mono h hx⟩

theorem richLen_le (P : Arith A) : (richLen P.D : ℝ) ≤ richLen A.n := by
  have := GapTheory.dim_le_n P
  exact_mod_cast (by unfold richLen; gcongr : richLen P.D ≤ richLen A.n)

theorem Rat.seen_of_good (r : Rat P) {q : ℕ} (hq : 2 ≤ q) {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : x ∈ r.good q R) : r.Seen (richLen A.n * (R + P.deg)) x := by
  obtain ⟨t, ht, -, hd⟩ := exists_richFam r (N := 0) hq hR hx
  refine ⟨0, t, ht, famSet_mono ?_ hd⟩
  have := P.one_le_deg
  exact mul_le_mul (richLen_le P) (by linarith) hR (Nat.cast_nonneg _)

/-- The trivial bound: at most `[Δ : Γ]` orbits. -/
theorem orbLe_idx (r : Rat P) {N : ℕ} (W : EFam P.D N P.Γ → Prop) (R : ℝ) (h : r.idx ≠ 0) :
    OrbLe r W R r.idx := by
  classical
  have hpos : (0 : ℝ) ≤ r.idx := Nat.cast_nonneg _
  refine OrbLe.of_fixLe hpos fun t _ _ _ H hH hsep => ?_
  have : (P.Γ.subgroupOf r.over).FiniteIndex := ⟨h⟩
  let f : H → r.over ⧸ P.Γ.subgroupOf r.over := fun δ =>
    QuotientGroup.mk ⟨δ.1, (hH δ.1 δ.2).1⟩
  have hf : Function.Injective f := fun δ ε e => by
    have := QuotientGroup.eq.1 e
    exact Subtype.ext (hsep _ δ.2 _ ε.2 (Subgroup.mem_subgroupOf.1 this))
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard] at this
  exact_mod_cast this

/-! ## From the count to the volume -/

theorem goodC_of_count (h : CountC A) : GoodC A := by
  obtain ⟨q, N, L, C, α, hL, hC, hα, h⟩ := h
  obtain ⟨K, hK, hvol⟩ := exists_meas_richSet_le A N
  refine ⟨q, C + K * (L + 1), α, by positivity, hα, fun P r R hR => ?_⟩
  have hd := P.one_le_deg
  rcases (r.good q R).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]; simp [Lat.meas]
  obtain ⟨W, hW, hO⟩ := h P r
  have hR' : 0 ≤ L * (R + P.deg) := by positivity
  have hm : 0 ≤ exp (C * (R + P.deg)) * P.vol.toReal ^ (1 - α) := by positivity
  refine (measure_mono (hW R hR)).trans ((hvol P r W _ _ hR' hm (hO R hR x hx)).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_right_comm, ← exp_add]
  gcongr
  nlinarith [mul_nonneg hK hR]

/-! ## Numerics -/

/-- Interpolation between the level bound and the trivial bound, in logarithms. -/
theorem interp_log {ε b a B β : ℝ} (hε : 0 ≤ ε) (hb : 0 ≤ b) (ha : 0 < a) (hB : 0 ≤ B)
    (hβ : 0 < β) :
    ∃ s α : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 < α ∧ ∀ c₁ c₂ c₃ l x j v : ℝ, 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      0 ≤ l → 0 ≤ j → x ≤ c₂ + B * l → j + β * l ≤ c₃ + v →
      min j (c₁ + ε * l + b * x + (1 - a) * j) ≤ c₁ + b * c₂ + c₃ + (1 - α) * v := by
  set w := ε + b * B with hw
  have hw0 : 0 ≤ w := by positivity
  set s := min 1 (β / (2 * (w + 1))) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsw : s * w ≤ β / 2 := by
    have : s ≤ β / (2 * (w + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set α := min (s * a) (1 / 2) with hα
  have hα0 : 0 < α := lt_min (by positivity) (by norm_num)
  have hα1 : α ≤ s * a := min_le_left _ _
  have hα2 : α ≤ 1 / 2 := min_le_right _ _
  refine ⟨s, α, hs0, hs1, hα0, fun c₁ c₂ c₃ l x j v h1 h2 h3 hl hj hx hv => ?_⟩
  set u := c₁ + ε * l + b * x + (1 - a) * j
  have hmin : min j u ≤ (1 - s) * j + s * u := by
    have e1 := mul_le_mul_of_nonneg_left (min_le_left j u) (sub_nonneg.2 hs1)
    have e2 := mul_le_mul_of_nonneg_left (min_le_right j u) hs0.le
    linarith
  have hbx : b * x ≤ b * (c₂ + B * l) := mul_le_mul_of_nonneg_left hx hb
  have hu : u ≤ c₁ + b * c₂ + w * l + (1 - a) * j := by rw [hw]; simp only [u]; nlinarith
  have hsu := mul_le_mul_of_nonneg_left hu hs0.le
  have k1 : s * (c₁ + b * c₂) ≤ c₁ + b * c₂ :=
    mul_le_of_le_one_left (by positivity) hs1
  have k2 : s * w * l ≤ β / 2 * l := mul_le_mul_of_nonneg_right hsw hl
  have k3 : (1 - α) * (j + β * l - c₃) ≤ (1 - α) * v :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k4 : α * j ≤ s * a * j := mul_le_mul_of_nonneg_right hα1 hj
  have k5 : α * (β * l) ≤ 1 / 2 * (β * l) := mul_le_mul_of_nonneg_right hα2 (by positivity)
  have k6 : 0 ≤ α * c₃ := by positivity
  nlinarith

/-! ## Combining probes -/

/-- The union of two probes on complementary ranges. -/
def Probe.union {S S' : ℕ → Prop} (T : Probe A S) (T' : Probe A S') :
    Probe A fun D => S D ∨ S' D where
  q := max T.q T'.q
  M := T.M + T'.M
  len := max T.len T'.len
  len_nonneg := le_max_of_le_left T.len_nonneg
  ok {P} r s := open Classical in
    if S P.D then T.ok r fun i => s (Fin.castAdd _ i) else T'.ok r fun i => s (Fin.natAdd _ i)
  avail {P} r hS R x hR hx := by
    classical
    have hd := P.one_le_deg
    have hpos : 0 ≤ R + P.deg := by linarith
    by_cases h : S P.D
    · obtain ⟨s, hs, hsx⟩ := T.avail r h R x hR (GapTheory.good_anti r (le_max_left _ _) R hx)
      refine ⟨Fin.append s fun _ => 1, by simpa [h] using hs, fun i => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using (hsx i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
      · simpa [displ, (opLen A.c).len_one] using
          mul_nonneg (le_max_of_le_left T.len_nonneg) hpos
    · obtain ⟨s, hs, hsx⟩ := T'.avail r (hS.resolve_left h) R x hR
        (GapTheory.good_anti r (le_max_right _ _) R hx)
      refine ⟨Fin.append (fun _ => 1) s, by simpa [h] using hs, fun i => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [displ, (opLen A.c).len_one] using
          mul_nonneg (le_max_of_le_left T.len_nonneg) hpos
      · simpa using (hsx i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)

theorem BaseC.mono {S S' : ℕ → Prop} (h : BaseC A S) (hS : ∀ D, S' D → S D) : BaseC A S' := by
  obtain ⟨T, C, β, hC, hβ, h⟩ := h
  exact ⟨⟨T.q, T.M, T.len, T.len_nonneg, T.ok, fun r hr => T.avail r (hS _ hr)⟩, C, β, hC, hβ,
    fun P r hr => h P r (hS _ hr)⟩

theorem rpow_mono_dsc (P : Arith A) {u v : ℝ} (h : u ≤ v) : P.dsc ^ u ≤ P.dsc ^ v :=
  rpow_le_rpow_of_exponent_le P.one_le_dsc h

theorem BaseC.union {S S' : ℕ → Prop} (h : BaseC A S) (h' : BaseC A S') :
    BaseC A fun D => S D ∨ S' D := by
  classical
  obtain ⟨T, C, β, hC, hβ, h⟩ := h
  obtain ⟨T', C', β', hC', hβ', h'⟩ := h'
  refine ⟨T.union T', C + C', min β β', by positivity, lt_min hβ hβ', ?_⟩
  rintro P r hS R x hR ⟨hseen, s, hs, hsx⟩
  have hd := P.one_le_deg
  have key : ∀ c γ : ℝ, c ≤ C + C' → min β β' ≤ γ →
      (r.idx ≠ 0 ∧ (r.idx : ℝ) * P.dsc ^ γ ≤ exp (c * (R + P.deg)) * P.vol.toReal) →
      r.idx ≠ 0 ∧ (r.idx : ℝ) * P.dsc ^ min β β' ≤
        exp ((C + C') * (R + P.deg)) * P.vol.toReal := by
    rintro c γ hc hγ ⟨h0, hle⟩
    refine ⟨h0, le_trans ?_ (hle.trans ?_)⟩
    · exact mul_le_mul_of_nonneg_left (rpow_mono_dsc P hγ) (Nat.cast_nonneg _)
    · gcongr
  by_cases hc : S P.D
  · have hs' : T.ok r fun i => s (Fin.castAdd _ i) := by
      simpa [Probe.union, hc] using hs
    exact key C β (by linarith) (min_le_left _ _)
      (h P r hc R x hR ⟨hseen, _, hs', fun i => hsx _⟩)
  · have hs' : T'.ok r fun i => s (Fin.natAdd _ i) := by
      simpa [Probe.union, hc] using hs
    exact key C' β' (by linarith) (min_le_right _ _)
      (h' P r (hS.resolve_left hc) R x hR ⟨hseen, _, hs', fun i => hsx _⟩)

/-! ## The base bound through a subgroup -/

theorem baseC_of_core {S : ℕ → Prop} (Λ : CoreSel A) (hI : IndexC A S Λ)
    (hW : CovolC A S Λ) : BaseC A S := by
  obtain ⟨T, C, β, hC, hβ, hW⟩ := hW
  obtain ⟨C', hC', hI⟩ := hI (β / 2) (by positivity)
  refine ⟨T, C + C', β / 2, by positivity, by positivity, fun P r hS R x hR hx => ?_⟩
  obtain ⟨hle, hI0, hJ0, hIb⟩ := hI P r hS R x hR hx.1
  have hWb := hW P r hS R x hR hx hle hI0 hJ0
  have e1 := Subgroup.relIndex_inf_mul_relIndex P.Γ (Λ P r) r.over
  have e2 := Subgroup.relIndex_inf_mul_relIndex (Λ P r) P.Γ r.over
  rw [inf_eq_left.2 hle] at e1
  rw [inf_eq_left.2 (le_normz r), inf_comm] at e2
  have e3 := e2.trans e1.symm
  have hne : (Λ P r).relIndex P.Γ * P.Γ.relIndex r.over ≠ 0 := by rw [e3]; exact mul_ne_zero hJ0 hI0
  refine ⟨right_ne_zero_of_mul hne, ?_⟩
  have hm : (0 : ℝ) < (Λ P r).relIndex P.Γ :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne))
  have e4 : ((Λ P r).relIndex P.Γ : ℝ) * r.idx =
      (P.Γ.relIndex (Λ P r) : ℝ) * (Λ P r).relIndex r.over := by
    unfold Rat.idx
    rw [← Nat.cast_mul, ← Nat.cast_mul, e3]
  have hd0 : 0 < P.dsc := one_pos.trans_le P.one_le_dsc
  refine le_of_mul_le_mul_left ?_ hm
  calc ((Λ P r).relIndex P.Γ : ℝ) * (r.idx * P.dsc ^ (β / 2))
      = (P.Γ.relIndex (Λ P r) : ℝ) * P.dsc ^ (β / 2) * (Λ P r).relIndex r.over := by
        rw [← mul_assoc, e4]; ring
    _ ≤ (P.Γ.relIndex (Λ P r) : ℝ) * P.dsc ^ (β / 2) *
          (exp (C' * (R + P.deg)) * P.dsc ^ (capExp P.D + β / 2)) :=
        mul_le_mul_of_nonneg_left hIb (by positivity)
    _ = exp (C' * (R + P.deg)) *
          ((P.Γ.relIndex (Λ P r) : ℝ) * P.dsc ^ (capExp P.D + β)) := by
        rw [show capExp P.D + β = β / 2 + (capExp P.D + β / 2) by ring,
          rpow_add hd0 (β / 2)]; ring
    _ ≤ exp (C' * (R + P.deg)) *
          (exp (C * (R + P.deg)) * ((Λ P r).relIndex P.Γ : ℝ) * P.vol.toReal) :=
        mul_le_mul_of_nonneg_left hWb (by positivity)
    _ = _ := by rw [add_mul, exp_add]; ring

/-! ## The count from the three inputs -/

theorem countC_of_parts (hE : ExcessC A) (hL : LevelC A) (hB : BaseC A fun _ => True) :
    CountC A := by
  obtain ⟨C₂, B, hC₂, hB0, hE⟩ := hE
  obtain ⟨q, N, L, C₁, ε, b, a, hL0, hC₁, hε, hb, ha, hL⟩ := hL
  obtain ⟨T, C₃, β, hC₃, hβ, hB⟩ := hB
  obtain ⟨s, α, -, -, hα, hnum⟩ := interp_log hε hb ha hB0 hβ
  set L' : ℝ := L + T.len + richLen A.n with hL'
  have hT := T.len_nonneg
  have hr0 : (0 : ℝ) ≤ richLen A.n := Nat.cast_nonneg _
  have hL'0 : 0 ≤ L' := by positivity
  refine ⟨max 2 (max q T.q), N, L, (C₁ + b * C₂ + C₃) * (L' + 1), α, hL0, by positivity, hα,
    fun P r => ?_⟩
  obtain ⟨W, hW, hO⟩ := hL P r
  refine ⟨W, fun R hR => (GapTheory.good_anti r (le_max_of_le_right (le_max_left _ _)) R).trans
    (hW R hR), fun R hR x hx => ?_⟩
  have hd := P.one_le_deg
  have hu : 0 ≤ R + P.deg := by linarith
  set R' := L' * (R + P.deg) with hR'
  have hR'0 : 0 ≤ R' := by positivity
  have hle : ∀ c, c ≤ L' → c * (R + P.deg) ≤ R' := fun c hc =>
    mul_le_mul_of_nonneg_right hc hu
  have hseen : r.Seen R' x :=
    (r.seen_of_good (le_max_left _ _) hR hx).mono (hle _ (by rw [hL']; linarith))
  obtain ⟨t, ht, htx⟩ := T.avail r trivial R x hR
    (GapTheory.good_anti r (le_max_of_le_right (le_max_right _ _)) R hx)
  obtain ⟨h0, hX⟩ := hE P r R' x hR'0 hseen
  obtain ⟨-, hV⟩ := hB P r trivial R' x hR'0
    ⟨hseen, t, ht, famSet_mono (hle _ (by rw [hL']; linarith)) htx⟩
  set u := R' + P.deg with hu'
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ (L' + 1) * (R + P.deg) := by rw [hu', hR']; nlinarith
  have hδ : 1 ≤ P.dsc := P.one_le_dsc
  have hδ0 : 0 < P.dsc := by linarith
  have hJ : (1 : ℝ) ≤ r.idx := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have hJ0 : (0 : ℝ) < r.idx := by linarith
  set X := exp (C₂ * u) * P.dsc ^ B with hXd
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity))
    (one_le_rpow hδ hB0)
  have hX0 : 0 < X := by linarith
  have hlX : log X = C₂ * u + B * log P.dsc := by
    rw [hXd, log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hδ0]
  have hlδ : 0 ≤ log P.dsc := log_nonneg hδ
  have hlJ : 0 ≤ log r.idx := log_nonneg hJ
  have hV0 : 0 < P.vol.toReal := by
    have : 0 < exp (C₃ * u) * P.vol.toReal := lt_of_lt_of_le (by positivity) hV
    exact pos_of_mul_pos_right this (exp_pos _).le
  have hlV : log r.idx + β * log P.dsc ≤ C₃ * u + log P.vol.toReal := by
    have := log_le_log (by positivity) hV
    rwa [log_mul hJ0.ne' (by positivity), log_rpow hδ0, log_mul (exp_pos _).ne' hV0.ne',
      log_exp] at this
  have key := hnum (C₁ * u) (C₂ * u) (C₃ * u) _ _ _ _ (by positivity) (by positivity)
    (by positivity) hlδ hlJ hlX.le hlV
  have hfin : exp (C₁ * u + b * (C₂ * u) + C₃ * u + (1 - α) * log P.vol.toReal) ≤
      exp ((C₁ + b * C₂ + C₃) * (L' + 1) * (R + P.deg)) * P.vol.toReal ^ (1 - α) := by
    rw [exp_add, rpow_def_of_pos hV0, mul_comm (log _)]
    gcongr
    have : 0 ≤ C₁ + b * C₂ + C₃ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hu1 this]
  have hLR : L * (R + P.deg) ≤ R' := hle _ (by rw [hL']; linarith)
  rcases min_le_iff.1 key with hk | hk
  · refine (orbLe_idx r W R' h0).mono (fun _ h => h) hLR (le_trans ?_ hfin)
    rwa [← exp_log hJ0, exp_le_exp]
  · refine (hO R' X hR'0 hX1 h0 hX).mono (fun _ h => h) hLR (le_trans (le_of_eq ?_)
      ((exp_le_exp.2 hk).trans hfin))
    rw [exp_add, exp_add, exp_add, rpow_def_of_pos hδ0, rpow_def_of_pos hX0,
      rpow_def_of_pos hJ0, mul_comm ε, mul_comm b, mul_comm (1 - a)]

/-- `GoodC` from the three inputs. -/
theorem goodC_of_parts (hE : ExcessC A) (hL : LevelC A) (hB : BaseC A fun _ => True) :
    GoodC A := goodC_of_count (countC_of_parts hE hL hB)

end

end Shared
