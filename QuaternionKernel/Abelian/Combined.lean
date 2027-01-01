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

public import QuaternionKernel.Abelian.Window
public import QuaternionKernel.Abelian.Extend

/-!
# The combined window over finitely many places
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open Module Submodule

noncomputable section

/-! ## Choice of the exponent -/

/-- If the level of depth `n` has size at most `A β ^ n` and the required width is at most
`R`, then for large `R` some exponent `e` has `wd R ≤ 2 ^ (2 e)` and size of depth
`m + 2 e` at most `R ^ C₁`. -/
theorem exists_scale (wd : ℝ → ℕ) {R₁ : ℝ} (hw : ∀ R : ℝ, R₁ ≤ R → (wd R : ℝ) ≤ R)
    (size : ℕ → ℝ)
    {A β : ℝ} (hβ : 1 ≤ β) (hs : ∀ n, size n ≤ A * β ^ n) (m : ℕ) :
    ∃ C₁ R₀ : ℝ, 1 ≤ C₁ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∃ e : ℕ, wd R ≤ 2 ^ (2 * e) ∧ size (m + 2 * e) ≤ R ^ C₁ := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt β (one_lt_two (α := ℝ))
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  refine ⟨((c + 1 : ℕ) : ℝ), max (max 1 R₁) (A * β ^ (m + 2)), by exact_mod_cast Nat.le_add_left 1 c,
    fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hR2 : R₁ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR)
  have hRA : A * β ^ (m + 2) ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hR1 (show (1 : ℝ) < 4 by norm_num)
  have h4 : ∀ k : ℕ, (2 : ℝ) ^ (2 * k) = 4 ^ k := fun k => by rw [pow_mul]; norm_num
  refine ⟨n + 1, ?_, ?_⟩
  · have : (wd R : ℝ) ≤ 2 ^ (2 * (n + 1)) := by rw [h4]; exact (hw R hR2).trans h2.le
    exact_mod_cast this
  · rw [Real.rpow_natCast, pow_succ']
    have h5 : β ^ (2 * n) ≤ R ^ c := by
      calc β ^ (2 * n) ≤ ((2 : ℝ) ^ c) ^ (2 * n) := pow_le_pow_left₀ hβ0 hc.le _
        _ = ((4 : ℝ) ^ n) ^ c := by rw [← h4, ← pow_mul, ← pow_mul, mul_comm]
        _ ≤ R ^ c := pow_le_pow_left₀ (by positivity) h1 _
    calc size (m + 2 * (n + 1)) ≤ A * β ^ (m + 2 * (n + 1)) := hs _
      _ = A * β ^ (m + 2) * β ^ (2 * n) := by rw [mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ R * R ^ c := mul_le_mul hRA h5 (by positivity) (zero_le_one.trans hR1)

/-! ## Sites -/

variable {X : Ext} {l : ℕ} [Fact l.Prime]

/-- The data attached to one moving place. -/
structure Site (X : Ext) (l : ℕ) [Fact l.Prime] (Kc : Subgroup X.A) where
  K : Type
  H : Type
  [fld : Field K]
  [grp : Group H]
  L : Loc K H
  ι : H →* X.A
  R : Subgroup X.A
  amb : Amb L ι Kc R
  hp : (L.val.p : ZMod l) ≠ 0
  s : Seed L ι (repA X l)

attribute [instance] Site.fld Site.grp

variable {Kc : Subgroup X.A}

/-- The window at one site. -/
abbrev Site.win (t : Site X l Kc) (e : ℕ) : Submodule (ZMod l) (W X l) :=
  window t.L t.ι (repA X l) Kc t.s.y e

/-- `a = ι g * r` with `g` shallow. -/
def Site.Shallow (t : Site X l Kc) (a : X.A) : Prop :=
  ∃ g, ∃ r ∈ t.R, t.L.Shallow g ∧ a = t.ι g * r

theorem Site.le_dispRank (hK : IsCompact (X.θ ⁻¹' Kc)) (t : Site X l Kc) (e : ℕ) {a : X.A}
    (ha : t.Shallow a) : 2 ^ (2 * e) ≤ dispRank (t.win e) (repA X l a⁻¹) := by
  obtain ⟨g, r, hr, hg, rfl⟩ := ha
  have := finite_orbitSpan hK (repA X l (t.ι (t.L.b ^ e)) t.s.y)
  have hgK : t.ι g * r ∈ Kc := by
    obtain ⟨k, hk, u, hu, -, rfl⟩ := hg
    exact Kc.mul_mem (t.amb.lift _ ((t.L.C 0).mul_mem ((t.L.C 0).mul_mem hk (t.L.dg_mem u hu))
      ((t.L.C 0).inv_mem hk))) (t.amb.le hr)
  exact ((Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)).trans
    (t.amb.le_dispRank t.hp t.s e hr hg)).trans
    (dispRank_le_inv fun _ hz => orbitSpan_stable hgK hz)

/-- The data describing levels for a family of sites, relative to a subgroup `U`. -/
structure Levels {κ : Type} (t : κ → Site X l Kc) (U : Subgroup X.A) (Lev : Type) where
  /-- The fixed level prime to the sites. -/
  mfix : Lev
  /-- `K^{Qv}(mfix)`. -/
  B : Subgroup X.A
  B_le : B ≤ U
  B_norm : ∀ k ∈ Kc, ∀ b ∈ B, k⁻¹ * b * k ∈ B
  B_comm : ∀ i g, ∀ b ∈ B, Commute ((t i).ι g) b
  /-- A subgroup fixing the seeds, normalized by `Kc`. -/
  M : Subgroup X.A
  M_le : M ≤ U
  M_norm : ∀ k ∈ Kc, ∀ b ∈ M, k⁻¹ * b * k ∈ M
  /-- The level of depth `n` at every site. -/
  lev : ℕ → Lev
  mem : ℕ → Set X.A
  split : ∀ n, ∀ a ∈ mem n, ∀ i, ∃ g ∈ (t i).L.C n, ∃ u ∈ M ⊓ (t i).R, a = (t i).ι g * u
  size : Lev → ℝ
  A : ℝ
  β : ℝ
  one_le : 1 ≤ β
  size_le : ∀ n, size (lev n) ≤ A * β ^ n

/-- A combined window of scale `R`. -/
structure Win {κ : Type} {Lev : Type} (t : κ → Site X l Kc) {U : Subgroup X.A}
    (D : Levels t U Lev) (wd : ℝ → ℕ) (C₁ R : ℝ) where
  n : ℕ
  pos : 1 ≤ n
  le : D.size (D.lev n) ≤ R ^ C₁
  Y : Set (X.C → ZMod l)
  char : ∀ y ∈ Y, IsChar y
  ext : ∀ y ∈ Y, X.Extends D.B y
  fixes : ∀ y ∈ Y, ∀ e : X.E, X.θ e ∈ D.mem n → X.Fixes e y
  rank : ∀ (e : X.E) (i : κ), (t i).Shallow (X.θ e) → ∃ y : Fin (wd R) → X.C → ZMod l,
    (∀ j, y j ∈ Y) ∧ Function.Surjective fun (c : X.C) j => y j (X.cj e c) - y j c

/-- **The combined window.** -/
theorem exists_windows (hK : IsCompact (X.θ ⁻¹' Kc)) {κ Lev : Type} [Finite κ]
    (t : κ → Site X l Kc) (wd : ℝ → ℕ) {R₁ : ℝ} (hw : ∀ R : ℝ, R₁ ≤ R → (wd R : ℝ) ≤ R)
    (mk : ∀ U : Subgroup X.A, (∃ O : Subgroup X.E, IsOpen (O : Set X.E) ∧ O.map X.θ = U) →
      Levels t U Lev) :
    ∃ (U : Subgroup X.A) (D : Levels t U Lev) (C₁ R₀ : ℝ), (∃ h, D = mk U h) ∧ 1 ≤ C₁ ∧
      ∀ R : ℝ, R₀ ≤ R → Nonempty (Win t D wd C₁ R) := by
  obtain ⟨U, hU, hfix, hext⟩ := exists_open_ext fun i => (t i).s.y
  let D := mk U hU
  have := Fintype.ofFinite κ
  let m := (Finset.univ.sup fun i => (t i).s.m) + 1
  obtain ⟨C₁, R₀, hC, hsc⟩ := exists_scale wd hw (fun n => D.size (D.lev n)) D.one_le D.size_le m
  refine ⟨U, D, C₁, R₀, ⟨hU, rfl⟩, hC, fun R hR => ?_⟩
  obtain ⟨e, he, hle⟩ := hsc R hR
  refine ⟨{ n := m + 2 * e, pos := by omega, le := hle,
            Y := {y | ∃ i, ∃ z ∈ (t i).win e, z.1 = y}, char := ?_, ext := ?_, fixes := ?_,
            rank := ?_ }⟩
  · rintro _ ⟨i, z, -, rfl⟩; exact W.isChar z
  · rintro _ ⟨i, z, hz, rfl⟩
    refine extends_of_mem (orbitSpan_le (fun k hk => repA_mem_extSub (D.B_norm k hk)
      (repA_mem_extSub_of_commute (D.B_comm i _) (hext D.B D.B_le i))) hz)
  · rintro _ ⟨i, z, hz, rfl⟩ x hx
    obtain ⟨g, hg, u, hu, he'⟩ := D.split _ _ hx i
    have hm : (t i).s.m + 1 + 2 * e ≤ m + 2 * e :=
      Nat.add_le_add_right (Nat.succ_le_succ (Finset.le_sup (f := fun i => (t i).s.m)
        (Finset.mem_univ i))) _
    refine fixes_of_mem_stab ?_
    rw [he']
    exact (t i).amb.fixes (t i).s inf_le_right
      (fun r hr u hu => ⟨D.M_norm r ((t i).amb.le hr) u hu.1,
        (t i).R.mul_mem ((t i).R.mul_mem ((t i).R.inv_mem hr) hu.2) hr⟩)
      (fun u hu => hfix i u (D.M_le hu.1)) ((t i).L.anti hm hg) hu hz
  · intro x i hx
    obtain ⟨y, hy, hsurj⟩ := exists_surjective_of_le_dispRank (e := x)
      (he.trans (by rw [map_inv]; exact (t i).le_dispRank hK e hx))
    exact ⟨fun j => (y j).1, fun j => ⟨i, y j, hy j, rfl⟩, hsurj⟩

end

end QuaternionKernel.Abelian
