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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Quadratic.Pow

/-! Approximation of powers of a global element by elements supported on a set of places of positive density. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Tori

open ClassField Filter
open scoped Topology
open TauCeti (Divisor.degree)
open Inputs.Quadratic (ord_powU)

noncomputable section

open Classical

variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K]

/-- Divisors supported on `W`. -/
def onW (W : Set (Pl F K)) : AddSubgroup (Dv F K) where
  carrier := {D | ∀ v ∉ W, D v = 0}
  zero_mem' _ _ := rfl
  add_mem' hD hE v hv := by simp [hD v hv, hE v hv]
  neg_mem' hD v hv := by simp [hD v hv]

theorem single_mem_onW {W : Set (Pl F K)} {v : Pl F K} (hv : v ∈ W) (n : ℤ) :
    (Finsupp.single v n : Dv F K) ∈ onW W :=
  fun w hw => Finsupp.single_eq_of_ne (by rintro rfl; exact hw hv)

variable [FF F K] [Finite F]

/-- `W` has lower Dirichlet density at least `1/B`. -/
def Dense' (B : ℕ) (W : Set (Pl F K)) : Prop :=
  ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), lam s ≤ B * (zsys F K).zs W s + M

theorem Dense'.nonempty {B : ℕ} (hB : 0 < B) {W : Set (Pl F K)} (h : Dense' B W) : W.Nonempty := by
  obtain ⟨M, hM⟩ := h
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine ((zsys F K).infinite_of_lam_le (A := W) (c := 1 / B) (M := M / B)
    (by positivity) ?_).nonempty
  filter_upwards [hM] with s hs
  rw [one_div_mul_eq_div, div_le_iff₀ hB', add_mul, div_mul_cancel₀ _ hB'.ne']
  linarith

variable (T : Finset (Pl F K)) (e : ℕ) (W : Set (Pl F K))

/-- The ray relations together with the divisors supported on `W`. -/
def relW : AddSubgroup (Dv F K) := pdivs F (cong T e) ⊔ onW W

variable {T e W}

theorem mem_relW {D : Dv F K} : D ∈ relW T e W ↔ ∃ x ∈ cong T e, ∀ v ∉ W, v.ord x = D v := by
  rw [relW, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, h, E, hE, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_pdivs.1 h
    exact ⟨x, hx, fun v hv => by simp [hE v hv]⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, mem_pdivs.2 ⟨x, hx, rfl⟩, D - pdiv F x, fun v hv => by simp [h v hv], by abel⟩

/-- Finitely many divisors represent the classes modulo `relW`. -/
theorem exists_repsW {w : Pl F K} (hw : w ∈ W) (hwT : w ∉ T) :
    ∃ R : Finset (Dv F K), ∀ D ∈ away T, ∃ r ∈ R, D - r ∈ relW T e W := by
  obtain ⟨R, -, hR⟩ := exists_rayReps T e
  have hc : (0 : ℤ) < w.degree := by
    have := w.one_le_degree_of_isFunctionField ff; omega
  -- a fixed divisor of each degree
  let G : ℤ → Dv F K := fun j =>
    if h : ∃ D ∈ away T, Divisor.degree D = j then h.choose else 0
  have hG : ∀ D ∈ away T, G (Divisor.degree D) ∈ away T ∧
      Divisor.degree (G (Divisor.degree D)) = Divisor.degree D := fun D hD => by
    have h : ∃ D' ∈ away T, Divisor.degree D' = Divisor.degree D := ⟨D, hD, rfl⟩
    simp only [G, dite_eq_left h]
    exact h.choose_spec
  refine ⟨(Finset.range w.degree).biUnion fun j : ℕ => R.image fun r => r + G j,
    fun D hD => ?_⟩
  set c : ℤ := (w.degree : ℤ) with hcdef
  set m := Divisor.degree D / c with hm
  set E : Dv F K := Finsupp.single w m with hEdef
  have hE : D - E ∈ away T := sub_mem hD (single_mem_away hwT m)
  have hdeg : Divisor.degree (D - E) = Divisor.degree D % c := by
    rw [map_sub, hEdef, TauCeti.Divisor.degree_single, Int.emod_def, hm, hcdef]; ring
  obtain ⟨hG1, hG2⟩ := hG _ hE
  have h0 : 0 ≤ Divisor.degree (D - E) := hdeg ▸ Int.emod_nonneg _ hc.ne'
  have h1 : Divisor.degree (D - E) < c := hdeg ▸ Int.emod_lt_of_pos _ hc
  obtain ⟨r, hr, x, hx, hxr⟩ := hR (D - E - G (Divisor.degree (D - E))) (sub_mem hE hG1)
    (by rw [map_sub, hG2, sub_self])
  refine ⟨r + G (Divisor.degree (D - E)), Finset.mem_biUnion.2
    ⟨(Divisor.degree (D - E)).toNat, Finset.mem_range.2 (by omega),
    Finset.mem_image.2 ⟨r, hr, by rw [Int.toNat_of_nonneg h0]⟩⟩, ?_⟩
  refine AddSubgroup.mem_sup.2 ⟨_, mem_pdivs.2 ⟨x, hx, rfl⟩, E, single_mem_onW hw m, ?_⟩
  rw [hxr]; abel

/-- A power of `α` is approximated on `T` by an element that is a unit outside `T ∪ W`. -/
theorem exists_approxW {B N : ℕ} (hB : 0 < B) (hT : T.Nonempty) (hW : Dense' B W)
    (hWT : ∀ v ∈ W, v ∉ T) (hN : ∀ i, 0 < i → i ≤ B → i ∣ N) (α : Kˣ) :
    ∃ β : Kˣ, β / α ^ N ∈ cong T e ∧ ∀ v, v ∉ T → v ∉ W → v.ord β = 0 := by
  obtain ⟨w, hw⟩ := hW.nonempty hB
  obtain ⟨R, hR⟩ := exists_repsW (e := e) hw (hWT w hw)
  let H : AddSubgroup (away T) := (relW T e W).comap (away T).subtype
  let φ : away T →+ Additive (Multiplicative (away T ⧸ H)) :=
    (QuotientAddGroup.mk' H : away T →+ away T ⧸ H)
  have hφ : ∀ D : Dv F K, ext φ D = 1 ↔ (drop T D : Dv F K) ∈ relW T e W := fun D =>
    QuotientAddGroup.eq_zero_iff _
  have : Finite (away T ⧸ H) := by
    refine Set.finite_univ_iff.1 ((R.finite_toSet.image fun r =>
      (QuotientAddGroup.mk (drop T r) : away T ⧸ H)).subset fun q _ => ?_)
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨r, hr, h⟩ := hR D D.2
    refine ⟨r, hr, ?_⟩
    rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    change (D : Dv F K) - drop T r ∈ relW T e W
    obtain ⟨x, hx, h⟩ := mem_relW.1 h
    refine mem_relW.2 ⟨x, hx, fun v hv => ?_⟩
    rw [Finsupp.sub_apply]
    by_cases hvT : v ∈ T
    · rw [D.2 v hvT, (drop T r).2 v hvT, ord_of_mem_cong hx hvT, sub_self]
    · rw [h v hv, Finsupp.sub_apply, drop_of_notMem hvT]
  have : Finite (Multiplicative (away T ⧸ H)) := inferInstanceAs (Finite (away T ⧸ H))
  -- the index bound
  obtain ⟨M, hM⟩ := ray_density (e := e) hT φ QuotientAddGroup.mk_surjective fun x hx =>
    (hφ _).2 (by
      rw [drop_of_mem (pdiv_mem_away.2 (cong_le_unitsAt hx))]
      exact AddSubgroup.mem_sup_left (mem_pdivs.2 ⟨x, hx, rfl⟩))
  obtain ⟨M', hM'⟩ := hW
  set q := Nat.card (Multiplicative (away T ⧸ H)) with hq
  have hle : (q : ℝ) ≤ B := by
    refine le_of_mul_lam_le (M := B * M + q * M') ?_
    filter_upwards [hM, hM', self_mem_nhdsWithin] with s h1 h2 (hs : 1 < s)
    have h3 := (zsys F K).zs_mono (A := W)
      (B := {v | v ∉ T ∧ ext φ (Finsupp.single v 1) = 1}) (fun v hv => ⟨hWT v hv, (hφ _).2 (by
        rw [drop_of_mem (single_mem_away (hWT v hv) 1)]
        exact AddSubgroup.mem_sup_right (single_mem_onW hv 1))⟩) hs
    have h4 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg q)).trans h1) (Nat.cast_nonneg (α := ℝ) B)
    have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    linarith
  obtain ⟨k, rfl⟩ := hN q Nat.card_pos (by exact_mod_cast hle)
  have hpow : ext φ ((q * k) • -pdiv F α) = 1 := by
    rw [ext_nsmul, pow_mul, hq, pow_card_eq_one', one_pow]
  obtain ⟨x, hx, hxo⟩ := mem_relW.1 ((hφ _).1 hpow)
  refine ⟨x * α ^ (q * k), by rwa [mul_div_cancel_right], fun v hv hvW => ?_⟩
  rw [ord_mulU, ord_powU, hxo v hvW, drop_of_notMem hv]
  simp

end

end Tori
