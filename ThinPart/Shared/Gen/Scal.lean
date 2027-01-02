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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Independence of characters and traces for powers of a semilinear map
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Gen

open Finset Function

variable {F : Type} [Field F]

/-- The `k`-th power of a field endomorphism. -/
def pw (σ : F →+* F) : ℕ → F →+* F
  | 0 => RingHom.id F
  | k + 1 => σ.comp (pw σ k)

@[simp] theorem pw_apply (σ : F →+* F) (k : ℕ) (a : F) : pw σ k a = σ^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pw, RingHom.comp_apply, ih, iterate_succ_apply']

/-- The `k`-th power of an additive endomorphism. -/
def apw {V : Type} [AddCommGroup V] (f : V →+ V) : ℕ → V →+ V
  | 0 => AddMonoidHom.id V
  | k + 1 => f.comp (apw f k)

@[simp] theorem apw_apply {V : Type} [AddCommGroup V] (f : V →+ V) (k : ℕ) (a : V) :
    apw f k a = f^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [apw, AddMonoidHom.comp_apply, ih, iterate_succ_apply']

/-- The fixed field of the `m`-th power. -/
def fx (σ : F →+* F) (m : ℕ) : Subfield F := (pw σ m).eqLocusField (RingHom.id F)

theorem mem_fx {σ : F →+* F} {m : ℕ} {a : F} : a ∈ fx σ m ↔ σ^[m] a = a := by
  change pw σ m a = a ↔ _; rw [pw_apply]

/-! ### Periods -/

theorem fix_mul {α : Type} {f : α → α} {m n : ℕ} {a : α} (h : f^[m] a = a) (hd : m ∣ n) :
    f^[n] a = a := by
  obtain ⟨k, rfl⟩ := hd; exact IsPeriodicPt.mul_const h k

theorem per_pos {α : Type} [Finite α] {f : α → α} (hf : Injective f) (a : α) :
    0 < minimalPeriod f a :=
  minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts a)

theorem per_dvd {α : Type} {f : α → α} {a : α} {n : ℕ} : f^[n] a = a ↔ minimalPeriod f a ∣ n :=
  isPeriodicPt_iff_minimalPeriod_dvd

theorem per_fix {α : Type} (f : α → α) (a : α) : f^[minimalPeriod f a] a = a :=
  isPeriodicPt_minimalPeriod f a

theorem per_inj {α : Type} {f : α → α} {a : α} {m n : ℕ} (hm : m < minimalPeriod f a)
    (hn : n < minimalPeriod f a) (h : f^[m] a = f^[n] a) : m = n :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod hm hn).1 h

theorem per_mod {α : Type} (f : α → α) (a : α) (n : ℕ) : f^[n % minimalPeriod f a] a = f^[n] a :=
  iterate_mod_minimalPeriod_eq

/-! ### Traces -/

/-- The trace of a periodic orbit. -/
def trc {V : Type} [AddCommGroup V] (f : V →+ V) (n : ℕ) (v : V) : V := ∑ l ∈ range n, f^[l] v

theorem trc_fix {V : Type} [AddCommGroup V] (f : V →+ V) {n : ℕ} {v : V} (hv : f^[n] v = v) :
    f (trc f n v) = trc f n v := by
  rw [trc, map_sum]
  have := (sum_range_succ' (fun l => f^[l] v) n).symm.trans (sum_range_succ _ n)
  simp only [hv, iterate_zero_apply, add_left_inj] at this
  simpa only [iterate_succ_apply'] using this

/-- `σ` has exact order `n` on the fixed field of its `n`-th power. -/
def Ord (σ : F →+* F) (n : ℕ) : Prop :=
  0 < n ∧ ∀ l, 0 < l → l < n → ∃ a, σ^[n] a = a ∧ σ^[l] a ≠ a

/-- The first `n` powers of `σ` are independent on the fixed field of the `n`-th. -/
theorem Ord.ded {σ : F →+* F} {n : ℕ} (h : Ord σ n) (c : ℕ → F)
    (hc : ∀ a, σ^[n] a = a → ∑ l ∈ range n, c l * σ^[l] a = 0) : ∀ l < n, c l = 0 := by
  let χ : Fin n → fx σ n →* F := fun l => ((pw σ l).comp (fx σ n).subtype : fx σ n →* F)
  have hχ : ∀ l a, χ l a = σ^[l] a := fun l a => pw_apply _ _ _
  have key : ∀ a b : Fin n, a < b → χ a = χ b → False := fun a b hab e => by
    obtain ⟨k, hk, hne⟩ := h.2 (b - a) (Nat.sub_pos_of_lt hab) (by omega)
    refine hne (σ.injective.iterate a ?_)
    have := DFunLike.congr_fun e ⟨k, mem_fx.2 hk⟩
    rw [hχ, hχ] at this
    rw [← iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hab), this]
  have li : LinearIndependent F fun l => (χ l : fx σ n → F) :=
    (linearIndependent_monoidHom _ F).comp χ fun a b e => by
      rcases lt_trichotomy a b with h' | h' | h'
      exacts [(key a b h' e).elim, h', (key b a h' e.symm).elim]
  intro l hl
  refine Fintype.linearIndependent_iff.1 li (fun l => c l) (funext fun a => ?_) ⟨l, hl⟩
  rw [Finset.sum_apply, ← show ∑ l ∈ range n, c l * σ^[l] a = (0 : fx σ n → F) a from
    hc a (mem_fx.1 a.2), ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun l _ => by simp [hχ]

theorem Ord.pow {σ : F →+* F} {m e : ℕ} (h : Ord σ (m * e)) : Ord (pw σ m) e := by
  have hc : ((pw σ m : F →+* F) : F → F) = σ^[m] := funext (pw_apply σ m)
  refine ⟨Nat.pos_of_mul_pos_left h.1, fun l hl hle => ?_⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_right h.1
  simpa only [hc, ← iterate_mul] using
    h.2 (m * l) (Nat.mul_pos hm hl) (Nat.mul_lt_mul_of_pos_left hle hm)

theorem Ord.dvd {σ : F →+* F} {n l : ℕ} (h : Ord σ n) (hl : ∀ a, σ^[n] a = a → σ^[l] a = a) :
    n ∣ l := by
  by_contra hn
  obtain ⟨a, ha, hne⟩ := h.2 (l % n) (Nat.pos_of_ne_zero fun e => hn (Nat.dvd_of_mod_eq_zero e))
    (Nat.mod_lt _ h.1)
  exact hne ((IsPeriodicPt.iterate_mod_apply ha l).trans (hl a ha))

/-- Traces of multiples of a vector fixed by the `n`-th power of a semilinear map detect every
functional not vanishing on the vector. -/
theorem Ord.exists_trc {σ : F →+* F} {n : ℕ} (h : Ord σ n) {V : Type} [AddCommGroup V]
    [Module F V] (f : V →+ V) (hf : ∀ (r : F) x, f (r • x) = σ r • f x) {v : V}
    (hv : f^[n] v = v) (lam : V →ₗ[F] F) (h0 : lam v ≠ 0) :
    ∃ w, f w = w ∧ lam w ≠ 0 ∧ ∀ U : Submodule F V, (∀ l < n, f^[l] v ∈ U) → w ∈ U := by
  have hs : ∀ l (r : F), f^[l] (r • v) = σ^[l] r • f^[l] v := fun l r => by
    induction l with
    | zero => rfl
    | succ l ih => rw [iterate_succ_apply', ih, hf, iterate_succ_apply', iterate_succ_apply']
  by_contra! H
  refine h0 (h.ded (fun l => lam (f^[l] v)) (fun a ha => ?_) 0 h.1)
  have : lam (trc f n (a • v)) = 0 := by
    by_contra hne
    obtain ⟨U, hU, hw⟩ := H _ (trc_fix f (by rw [hs, ha, hv])) hne
    exact hw (sum_mem fun l hl => by rw [hs]; exact U.smul_mem _ (hU l (mem_range.1 hl)))
  rw [trc, map_sum] at this
  rw [← this]
  exact sum_congr rfl fun l _ => by rw [hs, map_smul, smul_eq_mul, mul_comm]

end Shared.Gen
