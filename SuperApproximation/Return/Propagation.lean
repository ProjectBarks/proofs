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

public import SuperApproximation.Shared.Kernels
public import SuperApproximation.Algebraic.Zariski
public import SuperApproximation.Return.Definitions

/-!
# Propagation down a nilpotent filtration

Abstract form of Lemma 25 of Salehi Golsefidy, arXiv:1602.00409v2. If `X ⊆ U 0` covers `e` times the top layer
of a `NilTower`, then a bounded ball in `X` meets at least `∏ᵢ (Q / mᵢ) ^ D i` cosets of `K`,
where `mᵢ = e ^ (i + 1) s ^ i`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared Finset
open scoped commutatorElement

/-- The scale reached in layer `i`. -/
def layScale (e s i : ℕ) : ℕ := e ^ (i + 1) * s ^ i

/-- The word length used in layer `i`. -/
def layLen (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => t * (4 * layLen t i) + 1

/-- The total word length. -/
def propLen (r t : ℕ) : ℕ := ∑ i ∈ range r, layLen t i

/-- A set containing all multiples of `m` has at least `(Q / m) ^ d` elements. -/
theorem le_ncard_smul {Q d m : ℕ} (hQ : 0 < Q) (hm : 0 < m) {S : Set (Lay Q d)}
    (hS : ∀ w : Lay Q d, m • w ∈ S) : (Q : ℝ) ^ d ≤ (m : ℝ) ^ d * S.ncard := by
  have : NeZero Q := ⟨hQ.ne'⟩
  let f : Lay Q d → Lay Q d × (Fin d → Fin m) := fun w =>
    (m • fun i => (((w i).val / m : ℕ) : ZMod Q), fun i => ⟨(w i).val % m, Nat.mod_lt _ hm⟩)
  have hval : ∀ a : ZMod Q, ((m * (a.val / m) : ℕ) : ZMod Q).val = m * (a.val / m) := fun a =>
    ZMod.val_natCast_of_lt ((Nat.mul_div_le _ _).trans_lt a.val_lt)
  have h1 : Nat.card (Lay Q d) ≤ (S ×ˢ (Set.univ : Set (Fin d → Fin m))).ncard := by
    rw [← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn f (fun w _ => ⟨hS _, trivial⟩) fun a _ b _ h => ?_
    funext i
    have h2 := congrArg ZMod.val (congrFun (congrArg Prod.fst h) i)
    have h3 : (a i).val % m = (b i).val % m := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
    simp only [f, Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, hval] at h2
    apply ZMod.val_injective
    rw [← Nat.div_add_mod (a i).val m, ← Nat.div_add_mod (b i).val m, h2, h3]
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
    Nat.card_fin, mul_comm] at h1
  exact_mod_cast h1

variable {Γ : Type} [Group Γ]

/-- If `Z ⊆ H`, `K ≤ H` and `f` is constant on the cosets of `H` met by `Y`, the products
`y z` meet at least `|f(Y)| |Z K / K|` cosets of `K`. -/
theorem mul_kcard_le {K H : Subgroup Γ} [K.FiniteIndex] (hKH : K ≤ H) {α : Type*} (f : Γ → α)
    {Y Z W : Set Γ} (hZ : Z ⊆ H) (hW : ∀ y ∈ Y, ∀ z ∈ Z, y * z ∈ W)
    (hf : ∀ y ∈ Y, ∀ y' ∈ Y, y⁻¹ * y' ∈ H → f y = f y') :
    ((f '' Y).ncard : ℝ) * kcard K Z ≤ kcard K W := by
  have hfin : (f '' Y).Finite := (Set.toFinite ((fun x : Γ ⧸ K => f (krep K Y x)) ''
    ((QuotientGroup.mk : Γ → Γ ⧸ K) '' Y))).subset (by
      rintro _ ⟨y, hy, rfl⟩
      have hx : (QuotientGroup.mk y : Γ ⧸ K) ∈ (QuotientGroup.mk : Γ → Γ ⧸ K) '' Y := ⟨y, hy, rfl⟩
      exact ⟨_, hx, hf _ (krep_spec hx).1 _ hy (hKH (mk_eq_mk.1 (krep_spec hx).2))⟩)
  let g : α → Γ := fun a => Classical.epsilon fun y => y ∈ Y ∧ f y = a
  have hg : ∀ a ∈ f '' Y, g a ∈ Y ∧ f (g a) = a := fun a ha =>
    Classical.epsilon_spec (p := fun y => y ∈ Y ∧ f y = a) ha
  unfold kcard
  rw [← Nat.cast_mul, ← Set.ncard_prod]
  refine Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn
    (fun x : α × (Γ ⧸ K) => QuotientGroup.mk (g x.1 * krep K Z x.2)) ?_ ?_)
  · rintro ⟨a, x⟩ ⟨ha, hx⟩
    exact ⟨_, hW _ (hg a ha).1 _ (krep_spec hx).1, rfl⟩
  · rintro ⟨a, x⟩ ⟨ha, hx⟩ ⟨b, x'⟩ ⟨hb, hx'⟩ he
    have he := mk_eq_mk.1 he
    dsimp only at he ha hb hx hx'
    have hab : a = b := by
      rw [← (hg a ha).2, ← (hg b hb).2]
      refine hf _ (hg a ha).1 _ (hg b hb).1 ?_
      have := H.mul_mem (H.mul_mem (hZ (krep_spec hx).1) (hKH he))
        (H.inv_mem (hZ (krep_spec hx').1))
      convert this using 1; group
    subst hab
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at he
    rw [← (krep_spec hx).2, ← (krep_spec hx').2, mk_eq_mk.2 he]

/-- The two-factor count: `Z ⊆ H` multiplies the number of cosets of `H` met by `Y`. -/
theorem kcard_mul_kcard_le {K H : Subgroup Γ} [K.FiniteIndex] (hKH : K ≤ H) {Y Z W : Set Γ}
    (hZ : Z ⊆ H) (hW : ∀ y ∈ Y, ∀ z ∈ Z, y * z ∈ W) : kcard H Y * kcard K Z ≤ kcard K W :=
  mul_kcard_le hKH (QuotientGroup.mk : Γ → Γ ⧸ H) hZ hW fun _ _ _ _ h => mk_eq_mk.2 h

namespace NilTower

variable {K : Subgroup Γ} {Q r s t : ℕ} {D : ℕ → ℕ} (T : NilTower K Q r D s t)

theorem le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : T.U j ≤ T.U i := by
  induction hij with
  | refl => exact le_rfl
  | step h ih => exact (T.anti _ hj).trans (ih (by omega))

theorem ker_le {i : ℕ} (hi : i ≤ r) : K ≤ T.U i := T.le.trans (T.le_of_le hi le_rfl)

theorem eq_of_mem {i : ℕ} (hi : i < r) {g h : Γ} (hg : g ∈ T.U i) (hh : h ∈ T.U i)
    (hgh : g⁻¹ * h ∈ T.U (i + 1)) : T.φ i g = T.φ i h := by
  have := T.add i hi g hg _ (T.anti i hi hgh)
  rwa [mul_inv_cancel_left, T.zero i hi _ hgh, add_zero, eq_comm] at this

theorem prod_spec {i : ℕ} (hi : i < r) (l : List Γ) (hl : ∀ g ∈ l, g ∈ T.U i) :
    l.prod ∈ T.U i ∧ T.φ i l.prod = (l.map (T.φ i)).sum := by
  induction l with
  | nil => exact ⟨one_mem _, T.zero i hi _ (one_mem _)⟩
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ih fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hg := hl g List.mem_cons_self
    rw [List.prod_cons, List.map_cons, List.sum_cons, T.add i hi g hg _ h1, h2]
    exact ⟨mul_mem hg h1, rfl⟩

/-- `Y` covers `m` times layer `i`. -/
def Fills (i m : ℕ) (Y : Set Γ) : Prop := ∀ w : Lay Q (D i), ∃ y ∈ Y, T.φ i y = m • w

variable {T} {X : Set Γ} {e : ℕ}

/-- Each layer is filled at its scale by a bounded ball. -/
theorem fills (hX : X ⊆ T.U 0) (hF : T.Fills 0 e X) :
    ∀ i < r, T.Fills i (layScale e s i) (ball X (layLen t i) ∩ T.U i) := by
  intro i
  induction i with
  | zero =>
    intro _ w
    obtain ⟨y, hy, h⟩ := hF w
    exact ⟨y, ⟨mem_ball hy le_rfl, hX hy⟩, by simpa [layScale] using h⟩
  | succ i ih =>
    intro hi w
    obtain ⟨u, v, huv⟩ := T.span i hi w
    choose y hy hy' using fun j => ih (by omega) (u j)
    choose x hx hx' using fun j => hF (v j)
    have h1 : 1 ≤ layLen t i := by cases i <;> simp [layLen]
    obtain ⟨h2, h3⟩ := T.prod_spec hi (List.ofFn fun j => ⁅y j, x j⁆) (by
      simp only [List.forall_mem_ofFn_iff]
      exact fun j => T.comm_mem i hi _ (hy j).2 _ (hX (hx j)))
    refine ⟨_, ⟨?_, h2⟩, ?_⟩
    · have := prod_mem_ball (A := X) (C := 4 * layLen t i) (List.ofFn fun j => ⁅y j, x j⁆) (by
        simp only [List.forall_mem_ofFn_iff]
        exact fun j => comm_mem_ball (hy j).1 (mem_ball (hx j) h1))
      rw [List.length_ofFn] at this
      exact ball_le (Nat.le_succ _) this
    · rw [h3, List.map_ofFn, List.sum_ofFn]
      have : ∀ j, T.φ (i + 1) ⁅y j, x j⁆ = (layScale e s i * e) • T.β i (u j) (v j) := fun j => by
        rw [T.comm_eq i hi _ (hy j).2 _ (hX (hx j)), hy', hx', T.smul i hi]
      simp only [Function.comp_apply, this]
      rw [← smul_sum, huv, smul_smul]
      congr 1
      simp only [layScale]; ring

/-- Counting across the layers from `i` down. -/
theorem count [K.FiniteIndex] (hQ : 0 < Q) (he : 0 < e) (hs : 0 < s) (hX : X ⊆ T.U 0)
    (hF : T.Fills 0 e X) (k : ℕ) : ∀ i, i + k = r →
      (Q : ℝ) ^ (∑ j ∈ Ico i r, D j) ≤
        (∏ j ∈ Ico i r, (layScale e s j : ℝ) ^ D j) *
          kcard K (ball X (∑ j ∈ Ico i r, layLen t j) ∩ T.U i) := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = r := hi
    simpa using one_le_kcard (K := K) (A := ball X 0 ∩ T.U i) ⟨1, one_mem_ball, one_mem _⟩
  | succ k ih =>
    intro i hi
    have hlt : i < r := by omega
    have ih := ih (i + 1) (by omega)
    rw [sum_eq_sum_Ico_succ_bot hlt, prod_eq_prod_Ico_succ_bot hlt, sum_eq_sum_Ico_succ_bot hlt]
    have hm : 0 < layScale e s i := by unfold layScale; positivity
    have h1 := le_ncard_smul (S := T.φ i '' (ball X (layLen t i) ∩ T.U i)) hQ hm fun w => by
      obtain ⟨y, hy, h⟩ := fills hX hF i hlt w
      exact ⟨y, hy, h⟩
    have h2 := mul_kcard_le (T.ker_le hlt) (T.φ i)
      (Y := ball X (layLen t i) ∩ T.U i) (Z := ball X (∑ j ∈ Ico (i + 1) r, layLen t j) ∩ T.U (i + 1))
      (W := ball X (layLen t i + ∑ j ∈ Ico (i + 1) r, layLen t j) ∩ T.U i)
      Set.inter_subset_right
      (fun y hy z hz => ⟨mul_mem_ball hy.1 hz.1, mul_mem hy.2 (T.anti i hlt hz.2)⟩)
      fun y hy y' hy' h => T.eq_of_mem hlt hy.2 hy'.2 h
    rw [pow_add]
    refine (mul_le_mul h1 ih (by positivity) (by positivity)).trans ?_
    calc _ = (layScale e s i : ℝ) ^ D i * (∏ j ∈ Ico i.succ r, (layScale e s j : ℝ) ^ D j) *
          (((T.φ i '' (ball X (layLen t i) ∩ T.U i)).ncard : ℝ) *
            kcard K (ball X (∑ j ∈ Ico (i + 1) r, layLen t j) ∩ T.U (i + 1))) := by ring
      _ ≤ _ := by gcongr

/-- **Propagation.** A bounded ball in `X` meets at least `Q ^ totRank / (e s) ^ propExp`
cosets of `K` inside `U 0`. -/
theorem prop [K.FiniteIndex] (hQ : 0 < Q) (he : 0 < e) (hs : 0 < s) (hX : X ⊆ T.U 0)
    (hF : T.Fills 0 e X) :
    (Q : ℝ) ^ totRank r D ≤ ((e : ℝ) * s) ^ propExp r D * kcard K (ball X (propLen r t) ∩ T.U 0) := by
  have h := count hQ he hs hX hF r 0 (zero_add r)
  rw [← range_eq_Ico] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ kcard_nonneg)
  rw [propExp, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  rw [pow_mul]
  gcongr
  rw [mul_pow]
  unfold layScale; push_cast
  gcongr
  · exact_mod_cast hs
  · exact Nat.le_succ _

/-- **Propagation**, in the form `|U 0| ≤ C e ^ C |X^{≤C}|`, when `|U 0| ≤ c Q ^ totRank`. -/
theorem prop' [K.FiniteIndex] {c : ℕ} (hQ : 0 < Q) (he : 0 < e) (hs : 0 < s)
    (hc : kcard K (T.U 0) ≤ c * (Q : ℝ) ^ totRank r D) (hX : X ⊆ T.U 0) (hF : T.Fills 0 e X) :
    kcard K (T.U 0) ≤ c * (s : ℝ) ^ propExp r D * (e : ℝ) ^ propExp r D *
      kcard K (ball X (propLen r t)) := by
  have h := (prop hQ he hs hX hF).trans (mul_le_mul_of_nonneg_left
    (kcard_mono (Set.inter_subset_left)) (by positivity))
  calc kcard K (T.U 0) ≤ c * (((e : ℝ) * s) ^ propExp r D * kcard K (ball X (propLen r t))) :=
        hc.trans (by gcongr)
    _ = _ := by ring

end NilTower

end ProductTheory.Ret
