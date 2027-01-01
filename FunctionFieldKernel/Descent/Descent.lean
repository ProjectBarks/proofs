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

public import FunctionFieldKernel.Descent.Base

/-!
# Lemma 4 by descent: the norm classes of `{∞, P}`-units exceed any Klein group
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace UnitDescent

open Finset Polynomial Polys UniqueFactorizationMonoid
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-! ### Square classes -/

lemma sq_cancel {a b : F[X]} (hb : b ≠ 0) (h : IsSquare (a * (b * b))) : IsSquare a := by
  obtain ⟨r, hr⟩ := h; exact isSquare_of_mul_sq hb hr

lemma sq_mul {a b : F[X]} (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a * b) := ha.mul hb

lemma sq_comm {a b : F[X]} (h : IsSquare (a * b)) : IsSquare (b * a) := mul_comm a b ▸ h

lemma sq_trans {a b c : F[X]} (hb : b ≠ 0) (h : IsSquare (a * b)) (h' : IsSquare (b * c)) :
    IsSquare (a * c) := sq_cancel hb (by convert h.mul h' using 1; ring)

lemma sq_cancel' {a b : F[X]} (hb : b ≠ 0) (h : IsSquare b) (h' : IsSquare (a * b)) :
    IsSquare a := by
  obtain ⟨r, rfl⟩ := h; exact sq_cancel (left_ne_zero_of_mul hb) h'

namespace Ctx

variable (Z : Ctx F)

/-- `N(α)` lies in the square class of `1` or of `D`. -/
def Triv (α : El F) : Prop := IsSquare (Z.nm α) ∨ IsSquare (Z.nm α * Z.D)

variable {Z} {α β γ : El F} {k : ℕ}

lemma Triv.mul (h : Z.Triv α) (h' : Z.Triv β) : Z.Triv (Z.mul α β) := by
  rw [Triv, nm_mul]
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.mul h')
  · exact Or.inr (by rw [mul_assoc]; exact h.mul h')
  · exact Or.inr (by convert h.mul h' using 1; ring)
  · exact Or.inl (sq_cancel Z.sqf.ne_zero (by convert h.mul h' using 1; ring))

lemma triv_trans (hβ : Z.nm β ≠ 0) (h : Z.Triv (Z.mul α β)) (h' : Z.Triv (Z.mul γ β)) :
    Z.Triv (Z.mul α γ) := by
  have := h.mul h'
  simp only [Triv, nm_mul] at this ⊢
  exact this.imp (fun h => sq_cancel hβ (by convert h using 1; ring))
    fun h => sq_cancel hβ (by convert h using 1; ring)

lemma triv_congr {c : F[X]} (hc : c ≠ 0) (e : Z.nm β = c * c * Z.nm α) :
    Z.Triv β ↔ Z.Triv α := by
  rw [Triv, Triv, e]
  refine or_congr ⟨fun h => sq_cancel hc (sq_comm h), fun h => IsSquare.mul ⟨c, rfl⟩ h⟩
    ⟨fun h => sq_cancel hc (by convert h using 1; ring), fun h => ?_⟩
  convert IsSquare.mul ⟨c, rfl⟩ h using 1; ring

/-! ### Doubling -/

lemma tr_sq (α : El F) : Z.tr (Z.mul α α) = 2 * (Z.tr α * Z.tr α) - Z.nm α * Z.nm α := by
  simp only [tr, nm, mul]; ring

lemma int_sq (h0 : Z.nm α ≠ 0) (h : Z.Int (2 * k + 1) (Z.mul α α)) : Z.Int k α := by
  refine int_of_tr h0 ?_
  have h1 := h.1
  rw [tr_sq, nm_mul, mul_sub] at h1
  have h2 := dvd_add h1 (dvd_mul_left (Z.nm α * Z.nm α) (Z.P ^ (2 * k + 1)))
  rw [sub_add_cancel] at h2
  by_cases ht : Z.tr α = 0
  · rw [ht, mul_zero]; exact dvd_zero _
  have hP := Z.hP.2.ne_zero
  have hPk : Z.P ^ k ≠ 0 := pow_ne_zero _ hP
  have hPl : Z.P ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hP
  have h2t : (2 : F[X]) * (Z.tr α * Z.tr α) ≠ 0 := mul_ne_zero Z.two_ne (mul_ne_zero ht ht)
  rw [dvd_iff_ord h0 (mul_ne_zero hPk ht)]
  intro w hw
  have h3 := ord_le_of hw (mul_ne_zero hPl h2t) h2
  rw [ord_mul _ h0 h0, ord_mul _ hPl h2t, ord_mul _ Z.two_ne (mul_ne_zero ht ht),
    ord_mul _ ht ht, Z.ord_two hw, ord_pow] at h3
  rw [ord_mul _ hPk ht, ord_pow]
  by_cases hwP : w = Z.P
  · subst hwP
    rw [ord_self hw] at h3 ⊢
    omega
  · rw [ord_eq_zero hP (hw.not_dvd Z.hP hwP)] at h3 ⊢
    omega

lemma pP_sq (h : Z.Good α) : Z.pP (Z.mul α α) = 2 * Z.pP α := by
  have h1 := pP_le (h.int.mul h.int)
  have h2 := (h.mul h).int
  generalize Z.pP (Z.mul α α) = l at h1 h2 ⊢
  have h3 := pP_le (int_sq h.1 (h2.mono (show l ≤ 2 * (l / 2) + 1 by omega)))
  omega

include Z in
lemma deg_two_mul {f : F[X]} (hf : f ≠ 0) : ((2 : F[X]) * f).natDegree = f.natDegree := by
  rw [natDegree_mul Z.two_ne hf, natDegree_ofNat, zero_add]

lemma pI_sq (h0 : Z.nm α ≠ 0) : Z.pI (Z.mul α α) = 2 * Z.pI α := by
  rw [pI, pI, tr_sq, nm_mul, natDegree_mul h0 h0]
  by_cases hle : (Z.tr α).natDegree ≤ (Z.nm α).natDegree
  · have : (2 * (Z.tr α * Z.tr α) - Z.nm α * Z.nm α).natDegree ≤
        (Z.nm α).natDegree + (Z.nm α).natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by rw [natDegree_mul h0 h0]))
      exact natDegree_mul_le.trans (by
        rw [natDegree_ofNat]; have := natDegree_mul_le (p := Z.tr α) (q := Z.tr α); omega)
    omega
  · have ht : Z.tr α ≠ 0 := fun e => hle (by rw [e]; simp)
    have e : (2 * (Z.tr α * Z.tr α)).natDegree = (Z.tr α).natDegree + (Z.tr α).natDegree := by
      rw [Z.deg_two_mul (mul_ne_zero ht ht), natDegree_mul ht ht]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [e, natDegree_mul h0 h0]; omega), e]; omega

/-! ### Halving -/

lemma half_aux {n : F[X]} (h : Z.Good α) (hn : Z.nm α = n * n) (hne : α.1 + n ≠ 0) :
    ∃ δ, Z.Good δ ∧ Z.pP α = 2 * Z.pP δ ∧ Z.pI α = 2 * Z.pI δ := by
  set δ : El F := (α.1 + n, α.2) with hδ
  have e : Z.mul δ δ = sc (2 * (α.1 + n)) α := by
    simp only [mul, sc, hδ, Prod.mk.injEq]
    rw [nm] at hn
    constructor
    · linear_combination -hn
    · ring
  have hc : (2 : F[X]) * (α.1 + n) ≠ 0 := mul_ne_zero Z.two_ne hne
  have g2 : Z.Good (Z.mul δ δ) := by rw [e, Good, nm_sc]; exact ⟨mul_ne_zero (mul_ne_zero hc hc) h.1, _, (int_sc hc).2 h.int⟩
  have hδ0 : Z.nm δ ≠ 0 := by have := g2.1; rw [nm_mul] at this; exact left_ne_zero_of_mul this
  have g : Z.Good δ := ⟨hδ0, _, int_sq (k := Z.pP (Z.mul δ δ)) hδ0 (g2.int.mono (by omega))⟩
  refine ⟨δ, g, ?_, ?_⟩
  · rw [← pP_sq g, e, pP_congr fun _ => int_sc hc]
  · rw [← pI_sq hδ0, e, pI_congr (mul_ne_zero hc hc) h.1 (nm_sc _ _) (tr_sc _ _)]

lemma half_of_sq (h : Z.Good α) (hs : IsSquare (Z.nm α)) :
    ∃ δ, Z.Good δ ∧ Z.pP α = 2 * Z.pP δ ∧ Z.pI α = 2 * Z.pI δ := by
  obtain ⟨n, hn⟩ := hs
  by_cases hne : α.1 + n = 0
  · refine half_aux (n := -n) h (by rw [hn]; ring) fun h' => h.1 ?_
    have : n = 0 := by
      have : (2 : F[X]) * n = 0 := by linear_combination hne - h'
      exact (mul_eq_zero.1 this).resolve_left Z.two_ne
    rw [hn, this, mul_zero]
  · exact half_aux h hn hne

lemma half (h : Z.Good α) (ht : Z.Triv α) :
    ∃ δ, Z.Good δ ∧ Z.pP α = 2 * Z.pP δ ∧ Z.pI α = 2 * Z.pI δ := by
  rcases ht with ht | ht
  · exact half_of_sq h ht
  · obtain ⟨δ, g, e1, e2⟩ := half_of_sq (Z := Z) (α := Z.mul (0, 1) α) h.rt (by
      rw [nm_rt]
      obtain ⟨i, hi⟩ := Z.neg
      have : IsSquare (-1 : F[X]) := ⟨C i, by rw [← C_mul, ← hi, C_neg, C_1]⟩
      convert this.mul ht using 1; ring)
    exact ⟨δ, g, by rw [← e1, pP_congr fun _ => int_rt], by rw [← e2, pI_rt h.1]⟩

/-! ### Invariance -/

def cj (α : El F) : El F := (α.1, -α.2)

lemma nm_cj (α : El F) : Z.nm (cj α) = Z.nm α := by simp [nm, cj]
lemma tr_cj (α : El F) : Z.tr (cj α) = Z.tr α := by simp [tr, cj]

lemma int_cj (h : Z.Int k α) : Z.Int k (cj α) :=
  ⟨by rw [nm_cj, tr_cj]; exact h.1, by
    rw [nm_cj]; simpa [cj] using h.2⟩

lemma mul_cj (α β : El F) : Z.mul (Z.mul α β) (cj β) = sc (Z.nm β) α := by
  simp only [mul, cj, sc, nm, Prod.mk.injEq]; constructor <;> ring

lemma pP_mul (h : Z.Good α) (h' : Z.Good β) (h0 : Z.pP β = 0) : Z.pP (Z.mul α β) = Z.pP α := by
  have i0 : Z.Int 0 β := (int_iff h').2 h0.le
  refine le_antisymm (pP_le (k := Z.pP α + 0) (h.int.mul i0))
    (pP_le (k := Z.pP (Z.mul α β) + 0) ((int_sc h'.1).1 ?_))
  rw [← mul_cj]; exact (h.mul h').int.mul (int_cj i0)

/-! ### The descent -/

lemma exists_min {f : El F → ℕ} {A : El F → Prop} (h : ∃ α, A α) :
    ∃ α, A α ∧ ∀ β, A β → f α ≤ f β := by
  have h' : ∃ n, ∃ α, A α ∧ f α = n := let ⟨α, hα⟩ := h; ⟨_, α, hα, rfl⟩
  obtain ⟨α, hα, e⟩ := Nat.find_spec h'
  exact ⟨α, hα, fun β hβ => e ▸ Nat.find_min' h' ⟨β, hβ, rfl⟩⟩

lemma pI_pos {x y : F[X]} (hy : y ≠ 0) (h : Z.nm (x, y) = 1) : 0 < Z.pI (x, y) := by
  have hD : 0 < Z.D.natDegree := by
    by_contra h0
    exact Z.ns ⟨1, by rw [eq_one_of_monic_natDegree_zero Z.mon (by omega), mul_one]⟩
  have h1 : Z.D * (y * y) ≠ 0 := mul_ne_zero Z.sqf.ne_zero (mul_ne_zero hy hy)
  have e : Z.tr (x, y) = 2 * (Z.D * (y * y)) + 1 := by
    simp only [nm] at h; simp only [tr]; linear_combination h
  have hd : 0 < (2 * (Z.D * (y * y))).natDegree := by
    rw [Z.deg_two_mul h1, natDegree_mul Z.sqf.ne_zero (mul_ne_zero hy hy)]; omega
  rw [pI, h, e, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_one]), natDegree_one]
  exact hd

/-- **Lemma 4.** Some `{∞, P}`-unit has norm class outside `⟨D, N(τ)⟩`. -/
theorem exists_new {τ : El F} (hτ : Z.Good τ) (hτP : 0 < Z.pP τ) :
    ∃ α, Z.Good α ∧ ¬ Z.Triv α ∧ ¬ Z.Triv (Z.mul α τ) := by
  obtain ⟨m, hm⟩ := Z.even
  obtain ⟨x, y, hy, hxy⟩ := pell Z.two Z.mon (hm.trans (two_mul m).symm) Z.ns
  obtain ⟨u, ⟨gu, u0, u1⟩, umin⟩ := exists_min (f := Z.pI)
    (A := fun α => Z.Good α ∧ Z.pP α = 0 ∧ 0 < Z.pI α)
    ⟨(x, y), ⟨by rw [show Z.nm (x, y) = 1 from hxy]; exact one_ne_zero, 0, by
      rw [Int, show Z.nm (x, y) = 1 from hxy]; exact ⟨one_dvd _, one_dvd _⟩⟩,
      Nat.le_zero.1 (pP_le (by rw [Int, show Z.nm (x, y) = 1 from hxy]; exact ⟨one_dvd _, one_dvd _⟩)),
      pI_pos hy hxy⟩
  obtain ⟨a, ⟨ga, a1⟩, amin⟩ := exists_min (f := Z.pP) (A := fun α => Z.Good α ∧ 0 < Z.pP α)
    ⟨τ, hτ, hτP⟩
  have nP : ∀ β, Z.Good β → Z.pP β = Z.pP a → ¬ Z.Triv β := fun β gβ e t => by
    obtain ⟨δ, gδ, e1, -⟩ := half gβ t
    have := amin δ ⟨gδ, by omega⟩
    omega
  have nu : ¬ Z.Triv u := fun t => by
    obtain ⟨δ, gδ, e1, e2⟩ := half gu t
    have := umin δ ⟨gδ, by omega, by omega⟩
    omega
  by_cases hu : Z.Triv (Z.mul u τ)
  · exact ⟨a, ga, nP a ga rfl, fun ha => nP _ (ga.mul gu) (pP_mul ga gu u0) (triv_trans hτ.1 ha hu)⟩
  · exact ⟨u, gu, nu, hu⟩

end Ctx

end

end UnitDescent
