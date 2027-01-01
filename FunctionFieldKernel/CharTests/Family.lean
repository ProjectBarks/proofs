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

public import FunctionFieldKernel.CharTests.PointTest
public import FunctionFieldKernel.CharTests.Char

/-!
# The covering family of abelian tests

Let `H` be a normal subgroup of finite index in `Γ`. For every coset of `H` containing an
element `s` such that `k = ⌈√X⌉` characters of `H` have jointly surjective differences
`t ↦ f [s, t]`, we attach the point test of those differences. The family covers every
element of `H` commuting with such an `s`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CharTests

open Crit

variable {Γ : Type} [Group Γ]

/-- The constant `c₁₀ = log l`. -/
noncomputable def decayConst (l : ℕ) : ℝ := Real.log l

/-- The constant `C₉ = l`, which dominates `1` and `log l`. -/
def sizeConst (l : ℕ) : ℝ := l

theorem decayConst_pos {l : ℕ} (hl : l.Prime) : 0 < decayConst l :=
  Real.log_pos (by exact_mod_cast hl.one_lt)

theorem one_le_sizeConst {l : ℕ} (hl : l.Prime) : 1 ≤ sizeConst l := by
  unfold sizeConst; exact_mod_cast hl.one_lt.le

/-- The elements caught by the tests: elements of `H` commuting with a wide element. -/
def caught (l : ℕ) (H : Subgroup Γ) (k : ℕ) : Set Γ :=
  {t | t ∈ H ∧ ∃ s, Wide l H k s ∧ Commute s t}

theorem card_tuple (l k : ℕ) [NeZero l] :
    Fintype.card (Multiplicative (Fin k → ZMod l)) = l ^ k := by simp

theorem tuple_pow (l k : ℕ) (g : Multiplicative (Fin k → ZMod l)) : g ^ l = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp

/-- The test attached to one wide element. -/
theorem exists_test {l : ℕ} (hl : l.Prime) {H : Subgroup Γ} [H.Normal] {X : ℝ}
    (hk : 1 ≤ width X) {s : Γ} (hs : Wide l H (width X) s) :
    ∃ t : Test H, t.Admissible (sizeConst l) (decayConst l) X ∧
      ∀ x ∈ H, ∀ h ∈ H, Commute (s * h) x → x ∈ t.lift := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨f, hf, hon⟩ := hs
  have hd : ∀ i, IsChar H fun x => f i (comm s x) := fun i => (hf i).diff s
  have hsurj : Function.Surjective (tupleHom hd) := fun v => by
    obtain ⟨x, hx, hv⟩ := hon (Multiplicative.toAdd v)
    exact ⟨⟨x, hx⟩, Multiplicative.toAdd.injective (funext hv)⟩
  refine ⟨pointTest (tupleHom hd) hsurj hl.pos (tuple_pow l _), ?_, ?_⟩
  · have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.pos
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.one_lt.le
    have hk1 : (1 : ℝ) ≤ width X := by exact_mod_cast hk
    have hcard : ((Fintype.card (pointTest (tupleHom hd) hsurj hl.pos (tuple_pow l _)).Q : ℕ) : ℝ)
        = (l : ℝ) ^ width X := by
      change ((Fintype.card (Multiplicative (Fin (width X) → ZMod l)) : ℕ) : ℝ) = _
      rw [card_tuple]; push_cast; rfl
    refine ⟨?_, ?_, ?_⟩
    · change 1 / ((Fintype.card (Multiplicative (Fin (width X) → ZMod l)) : ℕ) : ℝ) ≤ _
      rw [card_tuple, decayConst, neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul,
        Real.exp_log hl0]
      push_cast; rw [one_div]
    · rw [hcard, Real.log_pow, mul_comm]
      gcongr
      exact (Real.log_le_sub_one_of_pos hl0).trans (by unfold sizeConst; linarith)
    · change (2 * (width X : ℝ)) ^ (-sizeConst l) ≤ 1 / l
      rw [Real.rpow_neg (by linarith), sizeConst, Real.rpow_natCast, one_div]
      refine inv_anti₀ hl0 ?_
      calc (l : ℝ) ≤ 2 ^ l := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ _ := by gcongr; linarith
  · intro x hx h hh hc
    refine ⟨hx, ?_⟩
    change tupleHom hd ⟨x, hx⟩ = 1
    apply Multiplicative.toAdd.injective
    funext i
    change f i (comm s x) = 0
    rw [← (hf i).diff_mul s hh hx, comm_eq_one hc, (hf i).one]

/-- **The covering family.** One test for each coset of `H` containing a wide element. -/
theorem exists_family {l : ℕ} (hl : l.Prime) (H : Subgroup Γ) [H.Normal] [H.FiniteIndex]
    {X : ℝ} (hk : 1 ≤ width X) :
    ∃ (m : ℕ) (t : Fin m → Test H), m ≤ H.index ∧
      (∀ i, (t i).Admissible (sizeConst l) (decayConst l) X) ∧
      Covers (caught l H (width X)) t := by
  classical
  let I := {q : Γ ⧸ H // Wide l H (width X) q.out}
  have : Fintype I := Fintype.ofFinite I
  choose t ht hcov using fun q : I => exists_test hl hk q.2
  let c := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => t (c.symm i), ?_, fun i => ht _, ?_⟩
  · rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  · rintro x ⟨hx, s, hs, hc⟩
    have h1 : s⁻¹ * (s : Γ ⧸ H).out ∈ H := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    have hw : Wide l H (width X) (s : Γ ⧸ H).out := by simpa using hs.mul_right h1
    refine Set.mem_iUnion.2 ⟨c ⟨s, hw⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hcov _ x hx _ (H.inv_mem h1) (by simpa using hc)

/-- **Conclusion of Proposition 21, in abstract form.** Given the criterion, for a fixed
prime `l` and fixed `C₁`, `C₈`, and for all large `X`, there is no normal subgroup `H` of
index at most `X^C₈` such that every good element of a level of size at most `X^C₁` lies
in `H` and commutes with an element that is wide for `⌈√X⌉` characters. -/
theorem no_window (hcrit : CriterionStatement) {V L : Type} [MulAction Γ V]
    (M : Model Γ V) (size : L → ℝ) (good : L → Set Γ) (hsup : Supply M size good)
    {l : ℕ} (hl : l.Prime) {C₁ C₈ : ℝ} (h₁ : 1 ≤ C₁) (h₈ : 1 ≤ C₈) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (lev : L) (H : Subgroup Γ), H.Normal → H.FiniteIndex →
      size lev ≤ X ^ C₁ → (H.index : ℝ) ≤ X ^ C₈ → ¬ good lev ⊆ caught l H (width X) := by
  obtain ⟨X₀, hX₀⟩ := hcrit Γ V M L size good hsup C₁ C₈ (sizeConst l) (decayConst l) h₁ h₈
    (one_le_sizeConst hl) (decayConst_pos hl)
  refine ⟨max X₀ 1, fun X hX lev H hN hF hlev hidx hcov => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hk : 1 ≤ width X := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by linarith))
  obtain ⟨m, t, hm, ht, hc⟩ := exists_family hl H hk
  exact hX₀ X (le_trans (le_max_left _ _) hX) lev H m t
    ⟨hlev, hN, hF, hidx, le_trans (by exact_mod_cast hm) hidx, ht⟩ (hcov.trans hc)

end CharTests
