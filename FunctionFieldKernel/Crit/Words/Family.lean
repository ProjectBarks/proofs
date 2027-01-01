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

public import FunctionFieldKernel.Crit.Words.Main

/-!
# The covering family of equal-order tests

The rest of the last two paragraphs of Section 10, in abstract form. A group `Γ` permutes a
finite set `Y` of copies of `Φ`, and the kernel of this permutation action acts on each
copy. For every permutation in the image that moves at least half of `Y` we choose `k`
disjoint pairs and attach the equal-order test. The family covers every element of `Φ^Y`
fixed by an automorphism lying over such a permutation, has at most as many members as the
image of the permutation action, and satisfies the size conditions of Proposition 20.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open Finset

/-- `σ` moves at least half of the points. -/
def MovesHalf {Y : Type} [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm Y) : Prop :=
  Fintype.card Y ≤ 2 * (univ.filter fun i => σ i ≠ i).card

/-- `k` disjoint pairs `(i, σ i)`. -/
theorem exists_pairs {Y : Type} [Fintype Y] [DecidableEq Y] {σ : Equiv.Perm Y} {k : ℕ}
    (hσ : MovesHalf σ) (hk : 6 * k ≤ Fintype.card Y) :
    ∃ e : Fin k × Bool ↪ Y, ∀ t, e (t, true) = σ (e (t, false)) := by
  obtain ⟨P, hP, rfl⟩ := exists_matching_card σ hσ hk
  let c : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  exact ⟨((c.prodCongr (Equiv.refl Bool)).toEmbedding).trans (matchingEmb hP), fun _ => rfl⟩

/-- Restriction of tuples along a map of index sets. -/
def restrictAlong {I J G : Type} [Group G] (e : I → J) : (J → G) →* (I → G) where
  toFun x i := x (e i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A window in a nonabelian layer: `Γ` permutes the copies of `Φ` indexed by `Y`, and the
kernel of this action acts on each copy, inducing all inner automorphisms. -/
structure Window (Γ Φ Y : Type) [Group Γ] [Group Φ] where
  perm : Γ →* Equiv.Perm Y
  act : perm.ker →* (Y → MulAut Φ)
  inner_le : ∀ x : Y → Φ, innerAut Φ Y x ∈ act.range

namespace Window

variable {Γ Φ Y : Type} [Group Γ] [Group Φ] [Fintype Y] [DecidableEq Y] (W : Window Γ Φ Y)

/-- The elements caught by the tests: elements acting as some `x ∈ Φ^Y` whose orders agree
along a permutation in the image that moves at least half of `Y`. -/
def caught : Set Γ :=
  {g | ∃ (h : g ∈ W.perm.ker) (x : Y → Φ) (s : Γ), W.act ⟨g, h⟩ = innerAut Φ Y x ∧
    MovesHalf (W.perm s) ∧ ∀ i, orderOf (x i) = orderOf (x (W.perm s i))}

omit [Fintype Y] [DecidableEq Y] in
theorem index_ker : W.perm.ker.index = Nat.card W.perm.range := Subgroup.index_ker _

end Window

/-- Bridge from an ambient group `Q` containing `Φ^Y`
through an injective `ι`. Suppose `π g = ι x`, `g` commutes with `s`, `perm s` moves at
least half of `Y`, and conjugation by `π s` carries each factor `i` isomorphically to the
factor `perm s i`. Then `g` is caught. -/
theorem Window.mem_caught_of_commute {Γ Φ Y Q : Type} [Group Γ] [Group Φ] [Group Q]
    [Fintype Y] [DecidableEq Y] (W : Window Γ Φ Y) (π : Γ →* Q) (ι : (Y → Φ) →* Q)
    (hι : Function.Injective ι) {g s : Γ} (hg : g ∈ W.perm.ker) {x : Y → Φ}
    (hx : W.act ⟨g, hg⟩ = innerAut Φ Y x) (hπ : π g = ι x) (hgs : Commute g s)
    (hs : MovesHalf (W.perm s)) (α : Y → MulAut Φ)
    (hα : ∀ y : Y → Φ, π s * ι y * (π s)⁻¹ = ι fun j => α ((W.perm s).symm j)
      (y ((W.perm s).symm j))) : g ∈ W.caught := by
  refine ⟨hg, x, s, hx, hs, orderOf_eq_of_fixed (W.perm s) α fun i => ?_⟩
  have h1 : π s * ι x * (π s)⁻¹ = ι x := by
    rw [← hπ, ← map_mul, ← hgs.eq, map_mul, mul_inv_cancel_right]
  rw [hα] at h1
  simpa using congrFun (hι h1) (W.perm s i)

/-- The equal-order test attached to one choice of pairs. -/
theorem Window.exists_test {Γ Φ Y : Type} [Group Γ] [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]
    (hΦ : ∃ a b : Φ, a * b ≠ b * a) (W : Window Γ Φ Y) {k : ℕ} (hk : 1 ≤ k)
    (e : Fin k × Bool ↪ Y) :
    ∃ t : Test W.perm.ker, t.θ = rho0 Φ ^ k ∧
      t.η = 1 / (4 * (k : ℝ)) ^ exponent Φ ∧
      Fintype.card t.Q ≤ Nat.card (MulAut Φ) ^ (2 * k) ∧
      ∀ (g : Γ) (h : g ∈ W.perm.ker) (x : Y → Φ), W.act ⟨g, h⟩ = innerAut Φ Y x →
        (∀ i, orderOf (x (e (i, false))) = orderOf (x (e (i, true)))) → g ∈ t.lift := by
  classical
  have := finite_mulAut Φ
  let r : W.perm.ker →* (Fin k × Bool → MulAut Φ) := (restrictAlong e).comp W.act
  have hr : ∀ x : Y → Φ, restrictAlong e (innerAut Φ Y x) =
      innerAut Φ (Fin k × Bool) fun p => x (e p) := fun _ => rfl
  have hK : (innerAut Φ (Fin k × Bool)).range ≤ r.range := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := W.inner_le (Function.extend e b 1)
    refine ⟨g, ?_⟩
    change restrictAlong e (W.act g) = _
    rw [hg, hr]
    congr 1
    funext p
    exact e.injective.extend_apply _ _ _
  obtain ⟨t, hθ, hη, hcard, hlift⟩ := exists_equalOrderTest hΦ W.perm.ker k hk r.range hK
    r.rangeRestrict r.rangeRestrict_surjective
  refine ⟨t, hθ, hη, ?_, fun g h x hx he => ?_⟩
  · rw [hcard]
    calc Nat.card r.range ≤ Nat.card (Fin k × Bool → MulAut Φ) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ = _ := by rw [Nat.card_fun]; simp [mul_comm]
  · rw [hlift]
    exact ⟨h, fun p => x (e p), by change restrictAlong e (W.act ⟨g, h⟩) = _; rw [hx, hr], he⟩

/-- The constant `c₁₀ = -log ρ₀` of Proposition 20 for the equal-order tests. -/
noncomputable def decayConst (Φ : Type) [Group Φ] [Fintype Φ] : ℝ := -Real.log (rho0 Φ)

/-- The constant `C₉` of Proposition 20 for the equal-order tests. -/
noncomputable def sizeConst (Φ : Type) [Group Φ] : ℝ :=
  max 1 (max (2 * (exponent Φ : ℝ)) (2 * Real.log (Nat.card (MulAut Φ))))

theorem decayConst_pos (Φ : Type) [Group Φ] [Fintype Φ] [Nontrivial Φ] : 0 < decayConst Φ :=
  neg_pos.2 (Real.log_neg (rho0_pos Φ) (rho0_lt_one Φ))

theorem one_le_sizeConst (Φ : Type) [Group Φ] : 1 ≤ sizeConst Φ := le_max_left _ _

/-- An equal-order test on `⌈√X⌉` pairs satisfies the size conditions of Proposition 20. -/
theorem admissible_of_bounds {Γ Φ : Type} [Group Γ] [Group Φ] [Fintype Φ] {H : Subgroup Γ}
    {X : ℝ} (hk : 1 ≤ width X) (t : Test H) (hθ : t.θ = rho0 Φ ^ width X)
    (hη : t.η = 1 / (4 * (width X : ℝ)) ^ exponent Φ)
    (hcard : Fintype.card t.Q ≤ Nat.card (MulAut Φ) ^ (2 * width X)) :
    t.Admissible (sizeConst Φ) (decayConst Φ) X := by
  have := finite_mulAut Φ
  set k := width X
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : (1 : ℝ) ≤ Nat.card (MulAut Φ) := by exact_mod_cast Nat.card_pos
  have hQ : (0 : ℝ) < Fintype.card t.Q := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ, decayConst, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (rho0_pos Φ)]
  · calc Real.log (Fintype.card t.Q) ≤ Real.log ((Nat.card (MulAut Φ) : ℝ) ^ (2 * k)) :=
          Real.log_le_log hQ (by exact_mod_cast hcard)
      _ = 2 * Real.log (Nat.card (MulAut Φ)) * k := by rw [Real.log_pow]; push_cast; ring
      _ ≤ sizeConst Φ * k := by
          gcongr
          exact le_max_of_le_right (le_max_right _ _)
  · rw [hη]
    have h2 : (1 : ℝ) ≤ 2 * k := by linarith
    calc (2 * (k : ℝ)) ^ (-sizeConst Φ) ≤ (2 * (k : ℝ)) ^ (-((2 * exponent Φ : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le h2 (neg_le_neg ?_)
          push_cast
          exact le_max_of_le_right (le_max_left _ _)
      _ = 1 / ((2 * (k : ℝ)) ^ 2) ^ exponent Φ := by
          rw [Real.rpow_neg (by linarith), Real.rpow_natCast, pow_mul, one_div]
      _ ≤ 1 / (4 * (k : ℝ)) ^ exponent Φ := by
          gcongr
          nlinarith

/-- **The covering family.** One equal-order test for each permutation in the image of
`perm` that moves at least half of `Y`. -/
theorem Window.exists_family {Γ Φ Y : Type} [Group Γ] [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]
    [Fintype Y] [DecidableEq Y] (hΦ : ∃ a b : Φ, a * b ≠ b * a) (W : Window Γ Φ Y) {X : ℝ}
    (hk : 1 ≤ width X) (hY : 6 * width X ≤ Fintype.card Y) :
    ∃ (m : ℕ) (t : Fin m → Test W.perm.ker), m ≤ Nat.card W.perm.range ∧
      (∀ i, (t i).Admissible (sizeConst Φ) (decayConst Φ) X) ∧ Covers W.caught t := by
  classical
  let I := {σ : W.perm.range // MovesHalf (σ : Equiv.Perm Y)}
  have : Fintype I := Fintype.ofFinite I
  have hone : ∀ σ : I, ∃ t : Test W.perm.ker, t.Admissible (sizeConst Φ) (decayConst Φ) X ∧
      ∀ (g : Γ) (h : g ∈ W.perm.ker) (x : Y → Φ), W.act ⟨g, h⟩ = innerAut Φ Y x →
        (∀ i, orderOf (x i) = orderOf (x ((σ.1 : Equiv.Perm Y) i))) → g ∈ t.lift := by
    intro σ
    obtain ⟨e, he⟩ := exists_pairs σ.2 hY
    obtain ⟨t, hθ, hη, hc, ht⟩ := W.exists_test hΦ hk e
    exact ⟨t, admissible_of_bounds hk t hθ hη hc, fun g h x hx ho =>
      ht g h x hx fun i => by rw [he]; exact ho _⟩
  choose t ht hcov using hone
  let c := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => t (c.symm i), ?_, fun i => ht _, ?_⟩
  · rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  · rintro g ⟨h, x, s, hx, hs, ho⟩
    refine Set.mem_iUnion.2 ⟨c ⟨⟨W.perm s, s, rfl⟩, hs⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hcov _ g h x hx ho

/-- **Conclusion of Section 10, in abstract form.** Given the criterion, for fixed `Φ`,
`C₁` and `C₈` and all large `X` there is no window on at least `6⌈√X⌉` copies of `Φ`, with
permutation image of order at most `X^C₈`, that catches every good element of a level of
size at most `X^C₁`. -/
theorem no_window (hcrit : CriterionStatement) {Γ V L : Type} [Group Γ] [MulAction Γ V]
    (M : Model Γ V) (size : L → ℝ) (good : L → Set Γ) (hsup : Supply M size good)
    {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
    {C₁ C₈ : ℝ} (h₁ : 1 ≤ C₁) (h₈ : 1 ≤ C₈) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (l : L) (Y : Type) [Fintype Y] [DecidableEq Y]
      (W : Window Γ Φ Y), size l ≤ X ^ C₁ → 6 * width X ≤ Fintype.card Y →
      (Nat.card W.perm.range : ℝ) ≤ X ^ C₈ → ¬ good l ⊆ W.caught := by
  obtain ⟨X₀, hX₀⟩ := hcrit Γ V M L size good hsup C₁ C₈ (sizeConst Φ) (decayConst Φ) h₁ h₈
    (one_le_sizeConst Φ) (decayConst_pos Φ)
  refine ⟨max X₀ 1, fun X hX l Y _ _ W hl hY hP hcov => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hk : 1 ≤ width X := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by linarith))
  obtain ⟨m, t, hm, ht, hc⟩ := W.exists_family hΦ hk hY
  refine hX₀ X (le_trans (le_max_left _ _) hX) l W.perm.ker m t
    ⟨hl, inferInstance, ⟨?_⟩, ?_, ?_, ht⟩ (hcov.trans hc)
  · rw [W.index_ker]; exact Nat.card_pos.ne'
  · rwa [W.index_ker]
  · exact le_trans (by exact_mod_cast hm) hP

end Crit.Words
