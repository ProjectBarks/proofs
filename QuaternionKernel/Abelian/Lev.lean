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

public import QuaternionKernel.Defs.Completion

/-!
# Arithmetic of levels and the congruence subgroups of the adelic group
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open NumberField IsDedekindDomain UniqueFactorizationMonoid Finset
open scoped Classical

noncomputable section

section Ideals

variable {k : Type} [Field k] [NumberField k] {I J : Ideal (𝓞 k)}

theorem expo_mul (v : Place k) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : expo v (I * J) = expo v I + expo v J := by
  rw [expo, normalizedFactors_mul hI hJ, Multiset.count_add]; rfl

theorem expo_ne_zero_iff (v : Place k) (hI : I ≠ ⊥) : expo v I ≠ 0 ↔ I ≤ v.asIdeal := by
  rw [expo, ← Nat.pos_iff_ne_zero, Multiset.count_pos, Ideal.mem_normalizedFactors_iff hI]
  exact and_iff_right v.isPrime

theorem expo_of_not_le (v : Place k) (hI : I ≠ ⊥) (h : ¬ I ≤ v.asIdeal) : expo v I = 0 :=
  not_not.1 (mt (expo_ne_zero_iff v hI).1 h)

theorem expo_pow (v : Place k) (I : Ideal (𝓞 k)) (n : ℕ) : expo v (I ^ n) = n * expo v I := by
  rw [expo, normalizedFactors_pow, Multiset.count_nsmul]; rfl

theorem expo_self (v : Place k) : expo v v.asIdeal = 1 := by
  rw [expo, normalizedFactors_irreducible v.irreducible, normalize_eq, Multiset.count_singleton_self]

theorem expo_other {v w : Place k} (h : v ≠ w) : expo v w.asIdeal = 0 :=
  expo_of_not_le v w.ne_bot fun hle =>
    h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hle).symm)

/-- The product `∏_{v ∈ T} v ^ f v`. -/
def ppow (T : Finset (Place k)) (f : Place k → ℕ) : Ideal (𝓞 k) := ∏ v ∈ T, v.asIdeal ^ f v

theorem ppow_ne_bot (T : Finset (Place k)) (f : Place k → ℕ) : ppow T f ≠ ⊥ :=
  prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot

theorem expo_ppow (T : Finset (Place k)) (f : Place k → ℕ) (v : Place k) :
    expo v (ppow T f) = if v ∈ T then f v else 0 := by
  induction T using Finset.induction_on with
  | empty => simp [ppow, expo]
  | insert w T hw ih =>
    rw [show ppow (insert w T) f = w.asIdeal ^ f w * ppow T f from prod_insert hw,
      expo_mul v (pow_ne_zero _ w.ne_bot) (ppow_ne_bot T f), ih, expo_pow]
    by_cases e : v = w
    · subst e; simp [hw, expo_self]
    · simp [e, expo_other e]

theorem dvd_ppow {T : Finset (Place k)} {f g : Place k → ℕ} (h : ∀ v ∈ T, f v ≤ g v) :
    ppow T f ∣ ppow T g := prod_dvd_prod_of_dvd _ _ fun v hv => pow_dvd_pow _ (h v hv)

theorem absNorm_ppow (T : Finset (Place k)) (n : ℕ) :
    Ideal.absNorm (ppow T fun _ => n) = (∏ v ∈ T, Ideal.absNorm v.asIdeal) ^ n := by
  rw [ppow, map_prod, ← prod_pow]
  exact prod_congr rfl fun v _ => map_pow _ _ _

/-- The places above a nonzero natural number. -/
def above (k : Type) [Field k] [NumberField k] (n : ℕ) : Finset (Place k) :=
  if h : (n : 𝓞 k) = 0 then ∅ else
    (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.1 h)).toFinset

theorem mem_above {n : ℕ} (hn : n ≠ 0) {v : Place k} : v ∈ above k n ↔ (n : 𝓞 k) ∈ v.asIdeal := by
  have h : (n : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [above, dite_eq_right h, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Ideal.dvd_span_singleton]

end Ideals

section Lev

variable {Z : Setup}

/-- The level `∏_{v ∈ T} v ^ f v`, for `T` disjoint from `S`. -/
def levOf (T : Finset (Place Z.k)) (hT : ∀ v ∈ T, v ∉ Z.S) (f : Place Z.k → ℕ) : Z.Lev :=
  ⟨ppow T f, ppow_ne_bot T f, fun v hv hle => by
    have := (expo_ne_zero_iff v (ppow_ne_bot T f)).2 hle
    rw [expo_ppow, ite_eq_right fun h => hT v h hv] at this
    exact this rfl⟩

/-- The product of two levels. -/
def levMul (M N : Z.Lev) : Z.Lev :=
  ⟨M.1 * N.1, mul_ne_zero M.2.1 N.2.1, fun v hv hle => by
    have := (expo_ne_zero_iff v (mul_ne_zero M.2.1 N.2.1)).2 hle
    rw [expo_mul v M.2.1 N.2.1, expo_of_not_le v M.2.1 (M.2.2 v hv),
      expo_of_not_le v N.2.1 (N.2.2 v hv)] at this
    exact this rfl⟩

theorem expo_levMul (v : Place Z.k) (M N : Z.Lev) :
    expo v (levMul M N).1 = expo v M.1 + expo v N.1 := expo_mul v M.2.1 N.2.1

/-- The places dividing a level. -/
def supp (M : Z.Lev) : Finset (Place Z.k) := (Ideal.finite_factors M.2.1).toFinset

theorem mem_supp {M : Z.Lev} {v : Place Z.k} : v ∈ supp M ↔ M.1 ≤ v.asIdeal := by
  rw [supp, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le]

/-- The part of `M` prime to `Qv`. -/
def strip (M : Z.Lev) (Qv : Finset (Place Z.k)) : Z.Lev :=
  levOf ((supp M).filter (· ∉ Qv)) (fun v hv hS => M.2.2 v hS (mem_supp.1 (mem_filter.1 hv).1))
    fun v => expo v M.1

theorem expo_strip (M : Z.Lev) (Qv : Finset (Place Z.k)) (v : Place Z.k) :
    expo v (strip M Qv).1 = if v ∈ Qv then 0 else expo v M.1 := by
  rw [strip, levOf, expo_ppow]
  by_cases hv : v ∈ Qv
  · simp [hv]
  · by_cases hs : M.1 ≤ v.asIdeal
    · simp [hv, mem_supp, hs]
    · simp [hv, mem_supp, hs, expo_of_not_le v M.2.1 hs]

/-- The absolute norm of a level. -/
def nm (M : Z.Lev) : ℝ := Ideal.absNorm M.1

end Lev

/-! ## Congruence subgroups -/

/-- The facts about `K_v(n)` used here. -/
structure KApi (Z : Setup) : Prop where
  mul : ∀ v n (g h : Z.Gv v), Z.InK v n g → Z.InK v n h → Z.InK v n (g * h)
  inv : ∀ v n (g : Z.Gv v), Z.InK v n g → Z.InK v n g⁻¹
  conj : ∀ v n (k g : Z.Gv v), Z.InK v 0 k → Z.InK v n g → Z.InK v n (k * g * k⁻¹)

variable {Z : Setup}

theorem inK_one (v : Place Z.k) (n : ℕ) : Z.InK v n 1 := by
  rw [Setup.InK, SL1.val_one, sub_self]; exact zero_mem _

theorem inK_anti {v : Place Z.k} {m n : ℕ} (h : m ≤ n) {g : Z.Gv v} (hg : Z.InK v n g) :
    Z.InK v m g := Submodule.smul_mono_left (Ideal.pow_le_pow_right h) hg

/-- The subgroup of `G(A_S)` cut out by `K_v(f v)`. -/
def Kf (hK : KApi Z) (X : Completion Z) (f : Place Z.k → ℕ) : Subgroup X.A where
  carrier := {x | ∀ v : Z.Out, Z.InK v.1 (f v.1) (X.comp v x)}
  one_mem' v := by rw [map_one]; exact inK_one _ _
  mul_mem' hx hy v := by rw [map_mul]; exact hK.mul _ _ _ _ (hx v) (hy v)
  inv_mem' hx v := by rw [map_inv]; exact hK.inv _ _ _ (hx v)

variable (hK : KApi Z) (X : Completion Z)

/-- `K`. -/
abbrev K0 : Subgroup X.A := Kf hK X fun _ => 0

/-- `K(M)`. -/
abbrev KM (M : Z.Lev) : Subgroup X.A := Kf hK X fun v => expo v M.1

/-- `K^{Qv}(M)`. -/
def Kout (Qv : Finset (Place Z.k)) (M : Z.Lev) : Subgroup X.A where
  carrier := {x | ∀ v : Z.Out, if v.1 ∈ Qv then X.comp v x = 1 else Z.InKl v.1 M (X.comp v x)}
  one_mem' v := by rw [map_one]; split_ifs; exacts [rfl, inK_one _ _]
  mul_mem' hx hy v := by
    have h1 := hx v; have h2 := hy v
    rw [map_mul]; split_ifs at h1 h2 ⊢
    · rw [h1, h2, mul_one]
    · exact hK.mul _ _ _ _ h1 h2
  inv_mem' hx v := by
    have h1 := hx v
    rw [map_inv]; split_ifs at h1 ⊢
    · rw [h1, inv_one]
    · exact hK.inv _ _ _ h1

variable {hK X}

theorem conj_mem_Kf {f : Place Z.k → ℕ} {k x : X.A} (hk : k ∈ K0 hK X) (hx : x ∈ Kf hK X f) :
    k⁻¹ * x * k ∈ Kf hK X f := fun v => by
  have := hK.conj v.1 _ _ _ ((K0 hK X).inv_mem hk v) (hx v)
  rwa [← map_inv, inv_inv, ← map_mul, ← map_mul] at this

theorem mem_Kout_of_mem {Qv : Finset (Place Z.k)} {M : Z.Lev} {x : X.A}
    (hx : x ∈ Kout hK X Qv M) {v : Z.Out} (hv : v.1 ∈ Qv) : X.comp v x = 1 := by
  have := hx v; rwa [ite_eq_left hv] at this

theorem mem_Kout_of_not_mem {Qv : Finset (Place Z.k)} {M : Z.Lev} {x : X.A}
    (hx : x ∈ Kout hK X Qv M) {v : Z.Out} (hv : v.1 ∉ Qv) : Z.InKl v.1 M (X.comp v x) := by
  have := hx v; rwa [ite_eq_right hv] at this

theorem conj_mem_Kout {Qv : Finset (Place Z.k)} {M : Z.Lev} {k x : X.A} (hk : k ∈ K0 hK X)
    (hx : x ∈ Kout hK X Qv M) : k⁻¹ * x * k ∈ Kout hK X Qv M := fun v => by
  split_ifs with hv
  · rw [map_mul, map_mul, mem_Kout_of_mem hx hv, mul_one, ← map_mul, inv_mul_cancel, map_one]
  · have := hK.conj v.1 _ _ _ ((K0 hK X).inv_mem hk v) (mem_Kout_of_not_mem hx hv)
    rwa [← map_inv, inv_inv, ← map_mul, ← map_mul] at this

theorem commute_incl {v : Z.Out} (g : Z.Gv v.1) {x : X.A} (hx : X.comp v x = 1) :
    Commute (X.incl v g) x := X.ext _ _ fun w => by
  rw [map_mul, map_mul]
  by_cases hw : w = v
  · subst hw; rw [hx, mul_one, one_mul]
  · rw [X.comp_incl_ne v w hw, mul_one, one_mul]

theorem incl_mem_Kf {f : Place Z.k → ℕ} {v : Z.Out} {g : Z.Gv v.1} (hg : Z.InK v.1 (f v.1) g) :
    X.incl v g ∈ Kf hK X f := fun w => by
  by_cases hw : w = v
  · subst hw; rwa [X.comp_incl]
  · rw [X.comp_incl_ne v w hw]; exact inK_one _ _

variable (X) in
/-- The part of `a` away from `v`. -/
def away (v : Z.Out) (a : X.A) : X.A := a * (X.incl v (X.comp v a))⁻¹

theorem comp_away (v : Z.Out) (a : X.A) : X.comp v (away X v a) = 1 := by
  rw [away, map_mul, map_inv, X.comp_incl, mul_inv_cancel]

theorem comp_away_ne {v w : Z.Out} (hw : w ≠ v) (a : X.A) :
    X.comp w (away X v a) = X.comp w a := by
  rw [away, map_mul, map_inv, X.comp_incl_ne v w hw, inv_one, mul_one]

theorem eq_incl_mul_away (v : Z.Out) (a : X.A) : a = X.incl v (X.comp v a) * away X v a := by
  refine X.ext _ _ fun w => ?_
  by_cases hw : w = v
  · subst hw; rw [map_mul, X.comp_incl, comp_away, mul_one]
  · rw [map_mul, X.comp_incl_ne v w hw, comp_away_ne hw, one_mul]

theorem away_mem_Kf {f : Place Z.k → ℕ} (v : Z.Out) {a : X.A}
    (ha : ∀ w : Z.Out, w ≠ v → Z.InK w.1 (f w.1) (X.comp w a)) : away X v a ∈ Kf hK X f :=
  fun w => by
    by_cases hw : w = v
    · subst hw; rw [comp_away]; exact inK_one _ _
    · rw [comp_away_ne hw]; exact ha w hw

end

end QuaternionKernel.Abelian
