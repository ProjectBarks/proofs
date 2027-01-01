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

public import FunctionFieldKernel.ClassField.Prim

/-! Frobenius exponents on constants and compatibility in towers. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]

/-! ### Towers -/

theorem smul_congr {E : Type} [Field E] [Algebra F E] [Algebra E L] [IsScalarTower F E L]
    {g : Gal(L/K)} {g' : Gal(L/E)} (h : ∀ x, g x = g' x) (w : Pl F L) : g • w = g' • w :=
  TauCeti.Place.ext (Valuation.ext fun x => by
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [TauCeti.Place.valuation_smul_apply, h, TauCeti.Place.valuation_smul_apply])

theorem gal_congr {E : Type} [Field E] [Algebra E L] {g : Gal(L/K)} {g' : Gal(L/E)}
    (h : ∀ x, g x = g' x) : gal g = gal g' := MonoidHom.ext fun x => Units.ext (h x)

theorem re_congr {E : Type} [Field E] [Algebra E L] {g : Gal(L/K)} {g' : Gal(L/E)}
    (h : ∀ x, g x = g' x) : g.toRingEquiv = g'.toRingEquiv := RingEquiv.ext h

theorem deep_alg1 {w : Pl F L} {x : K} : Deep w 1 (algebraMap K L x) ↔ Deep (dn K w) 1 x := by
  by_cases hx : x = 0
  · subst hx; simp [deep_zero]
  have hx' : algebraMap K L x ≠ 0 := by simpa using hx
  rw [deep_iff hx, deep_iff hx', ord_alg]
  have h0 : (0 : ℤ) < ram K w := by exact_mod_cast ram_pos w
  constructor <;> intro h <;> by_contra h' <;> nlinarith

theorem dn_smul_of {M : Type} [Field M] [Algebra F M] [Algebra K M] [Algebra L M]
    [IsScalarTower F K M] [IsScalarTower F L M] [IsScalarTower K L M] [FiniteDimensional K M]
    [FiniteDimensional L M] {g : Gal(M/K)} {g' : Gal(L/K)}
    (h : ∀ x, algebraMap L M (g' x) = g (algebraMap L M x)) {W : Pl F M} (hg : g • W = W) :
    g' • dn L W = dn L W := by
  refine ((TauCeti.Place.restrict_eq_iff_forall_ord_pos F L W _).2 fun x hx => ?_).symm
  obtain ⟨y, rfl⟩ := g'.surjective x
  rw [TauCeti.Place.ord_smul_apply] at hx
  have := TauCeti.Place.ord_smul_apply g W (algebraMap L M y)
  rw [hg] at this
  rw [h, this, ord_alg]
  exact mul_pos (by exact_mod_cast ram_pos W) hx

variable [FF F K] [FF F L] [Finite F]

/-- The product formula for divisibility. -/
theorem dvd_of_ne (b : Kˣ) (v : Pl F K) (n : ℤ)
    (h : ∀ w, w ≠ v → n ∣ w.degree * w.ord b) : n ∣ v.degree * v.ord b := by
  classical
  have hs : ∑ w ∈ insert v (pdiv F b).support, (w.degree : ℤ) * w.ord b = 0 := by
    rw [← sum_deg_pdiv (F := F) b]
    refine (Finset.sum_subset (Finset.subset_insert _ _) fun w _ hw => ?_).symm
    rw [Finsupp.notMem_support_iff, pdiv_apply] at hw
    rw [hw, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self v _)] at hs
  rw [eq_neg_of_add_eq_zero_left hs, dvd_neg]
  exact Finset.dvd_sum fun w hw => h w (Finset.ne_of_mem_erase hw)

variable (F L) in
/-- The degree of the constants. -/
abbrev ncst : ℕ := Module.finrank F (cst (K := L) F)

theorem ncst_pos : 0 < ncst F L :=
  have := (ff (F := F) (K := L)).finiteDimensional_algebraicClosure
  Module.finrank_pos

theorem pow_modEq {x : L} (hx : x ∈ cst F) {i j : ℕ} (h : i ≡ j [MOD ncst F L]) :
    x ^ Nat.card F ^ i = x ^ Nat.card F ^ j := by
  have key : ∀ i, x ^ Nat.card F ^ i = x ^ Nat.card F ^ (i % ncst F L) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod i (ncst F L), pow_add, pow_mul,
      pow_cst hx (dvd_mul_right _ _)]
  rw [key i, key j, h]

variable (F) in
/-- `g` acts on the constants as the `e`-th power of Frobenius. -/
def Acts (g : Gal(L/K)) (e : ℕ) : Prop := ∀ x ∈ cst (K := L) F, g x = x ^ Nat.card F ^ e

theorem Acts.mul {g g' : Gal(L/K)} {e e' : ℕ} (h : Acts F g e) (h' : Acts F g' e') :
    Acts F (g * g') (e + e') := fun x hx => by
  rw [AlgEquiv.mul_apply, h' x hx, map_pow, h x hx, ← pow_mul, ← pow_add]

theorem acts_one : Acts F (1 : Gal(L/K)) 0 := fun x _ => by simp

theorem Acts.pow {g : Gal(L/K)} {e : ℕ} (h : Acts F g e) (i : ℕ) : Acts F (g ^ i) (e * i) := by
  induction i with
  | zero => exact acts_one
  | succ i ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

theorem Acts.congr {g : Gal(L/K)} {e e' : ℕ} (h : Acts F g e) (he : e ≡ e' [MOD ncst F L]) :
    Acts F g e' := fun x hx => (h x hx).trans (pow_modEq hx he)

theorem Acts.modEq {g : Gal(L/K)} {e e' : ℕ} (h : Acts F g e) (h' : Acts F g e') :
    e ≡ e' [MOD ncst F L] := by
  obtain ⟨ζ, hζ, -, -, H⟩ := exists_gen_cst (F := F) (K := L)
  exact H _ _ ((h ζ hζ).symm.trans (h' ζ hζ))

theorem Acts.fix {g : Gal(L/K)} (h : Acts F g 0) {x : L} (hx : x ∈ cst F) : g x = x := by
  simpa using h x hx

theorem acts_of_fix {g : Gal(L/K)} (h : ∀ x ∈ cst (K := L) F, g x = x) : Acts F g 0 :=
  fun x hx => by simpa using h x hx

theorem Acts.eq_on {g g' : Gal(L/K)} {e : ℕ} (h : Acts F g e) (h' : Acts F g' e) {x : L}
    (hx : x ∈ cst F) : g x = g' x := (h x hx).trans (h' x hx).symm

/-- The least positive exponent realized in a set of automorphisms closed under powers. -/
theorem exists_gen_exp (S : Set Gal(L/K)) (h1 : 1 ∈ S) (hmul : ∀ g ∈ S, ∀ g' ∈ S, g * g' ∈ S)
    (hex : ∀ g ∈ S, ∃ e, Acts F g e) :
    ∃ (r : ℕ) (g : Gal(L/K)), 0 < r ∧ r ∣ ncst F L ∧ g ∈ S ∧ Acts F g r ∧
      ∀ g' ∈ S, ∀ e, Acts F g' e → r ∣ e := by
  classical
  have hn : Acts F (1 : Gal(L/K)) (ncst F L) := acts_one.congr (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
  have hex' : ∃ r, 0 < r ∧ ∃ g ∈ S, Acts F g r := ⟨_, ncst_pos, 1, h1, hn⟩
  obtain ⟨hr, g, hg, hgr⟩ := Nat.find_spec hex'
  set r := Nat.find hex'
  have hpow : ∀ i, g ^ i ∈ S := fun i => by
    induction i with
    | zero => exact h1
    | succ i ih => rw [pow_succ]; exact hmul _ ih _ hg
  have key : ∀ g' ∈ S, ∀ e, Acts F g' e → r ∣ e := fun g' hg' e he => by
    by_contra hne
    have hpos : 0 < e % r := Nat.pos_of_ne_zero fun h => hne (Nat.dvd_of_mod_eq_zero h)
    set t := ncst F L * (e / r) - e / r
    have ht : Acts F (g' * g ^ t) (e % r) := (he.mul (hgr.pow t)).congr (by
      have : e + r * t = e % r + ncst F L * (r * (e / r)) := by
        have h2 := Nat.mod_add_div e r
        have h3 : e / r ≤ ncst F L * (e / r) := Nat.le_mul_of_pos_left _ ncst_pos
        have h4 : r * t + r * (e / r) = ncst F L * (r * (e / r)) := by
          rw [← mul_add, Nat.sub_add_cancel h3]; ring
        omega
      rw [this]; exact Nat.add_mul_mod_self_left _ _ _)
    exact Nat.find_min hex' (Nat.mod_lt e hr) ⟨hpos, _, hmul _ hg' _ (hpow t), ht⟩
  exact ⟨r, g, hr, key 1 h1 _ hn, hg, hgr, key⟩

end

end ClassField
