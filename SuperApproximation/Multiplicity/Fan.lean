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

public import SuperApproximation.Nori.Rich

/-!
# Multiplicative dimension bounds from orbits of eigenvalues

A `Fan ρ D W m` is a nonzero subspace `W'` of `W`, stable under everything commuting with
`D`, such that every subspace of `W'` has `m` independent translates under `D` inside `W`.
Fans of pairwise commuting subgroups multiply.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Module
open scoped commutatorElement

noncomputable section

variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Γ →* End ℂ V)

/-- `g` preserves `W`. -/
def Keeps (g : Γ) (W : Submodule ℂ V) : Prop := ∀ w ∈ W, ρ g w ∈ W

/-- `D` preserves `W`. -/
def KeepsG (D : Subgroup Γ) (W : Submodule ℂ V) : Prop := ∀ g ∈ D, Keeps ρ g W

/-- The elements fixing `W` pointwise. -/
def fixK (W : Submodule ℂ V) : Subgroup Γ where
  carrier := {g | ∀ w ∈ W, ρ g w = w}
  mul_mem' {a b} ha hb w hw := by rw [map_mul, End.mul_apply, hb w hw, ha w hw]
  one_mem' w _ := by rw [map_one, End.one_apply]
  inv_mem' {a} ha w hw := by
    conv_lhs => rw [← ha w hw]
    rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply]

/-- The `μ`-eigenspace of `g` inside `W`. -/
def eigIn (W : Submodule ℂ V) (g : Γ) (μ : ℂ) : Submodule ℂ V := W ⊓ (ρ g).eigenspace μ

/-- `D` multiplies the dimension of subspaces of some `W' ≤ W` by `m` inside `W`. -/
def Fan (D : Subgroup Γ) (W : Submodule ℂ V) (m : ℕ) : Prop :=
  ∃ W' : Submodule ℂ V, W' ≤ W ∧ W' ≠ ⊥ ∧
    (∀ h, (∀ g ∈ D, Commute (ρ h) (ρ g)) → Keeps ρ h W → Keeps ρ h W') ∧
    ∀ U ≤ W', m * finrank ℂ U ≤ finrank ℂ W

variable {ρ} {W W' : Submodule ℂ V} {g h : Γ} {μ : ℂ} {w : V} {D : Subgroup Γ} {m : ℕ}

theorem mem_fixK : g ∈ fixK ρ W ↔ ∀ w ∈ W, ρ g w = w := Iff.rfl

theorem exists_not_fix (h : ¬ D ≤ fixK ρ W) : ∃ g ∈ D, g ∉ fixK ρ W := by
  by_contra hc; push Not at hc; exact h hc

theorem act_mul (g h : Γ) (w : V) : ρ g (ρ h w) = ρ (g * h) w := by rw [map_mul, End.mul_apply]

theorem act_one (w : V) : ρ (1 : Γ) w = w := by rw [map_one, End.one_apply]

theorem act_inv_act (g : Γ) (w : V) : ρ g⁻¹ (ρ g w) = w := by
  rw [act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : Γ) (w : V) : ρ g (ρ g⁻¹ w) = w := by
  rw [act_mul, mul_inv_cancel, act_one]

theorem commute_act (hc : ρ ⁅g, h⁆ = 1) : Commute (ρ g) (ρ h) := by
  have e : g * h = ⁅g, h⁆ * (h * g) := by rw [commutatorElement_def]; group
  change ρ g * ρ h = ρ h * ρ g
  rw [← map_mul, ← map_mul, e, map_mul, hc, one_mul]

theorem mem_eigIn : w ∈ eigIn ρ W g μ ↔ w ∈ W ∧ ρ g w = μ • w := by
  rw [eigIn, Submodule.mem_inf, End.mem_eigenspace_iff]

theorem eigIn_le : eigIn ρ W g μ ≤ W := inf_le_left

theorem Keeps.eigIn (hW : Keeps ρ h W) (hc : Commute (ρ h) (ρ g)) :
    Keeps ρ h (eigIn ρ W g μ) := fun w hw => by
  obtain ⟨h1, h2⟩ := mem_eigIn.1 hw
  refine mem_eigIn.2 ⟨hW w h1, ?_⟩
  rw [← End.mul_apply, ← hc.eq, End.mul_apply, h2, map_smul]

theorem act_pow_eig (h : ρ g w = μ • w) (k : ℕ) : ρ (g ^ k) w = μ ^ k • w := by
  induction k with
  | zero => rw [pow_zero, pow_zero, act_one, one_smul]
  | succ k ih => rw [pow_succ, ← act_mul, h, map_smul, ih, smul_smul, pow_succ']

theorem exists_eigIn (hW : W ≠ ⊥) (hg : Keeps ρ g W) : ∃ μ, eigIn ρ W g μ ≠ ⊥ := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue ((ρ g).restrict hg)
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, (Submodule.ne_bot_iff _).2 ⟨v, mem_eigIn.2 ⟨v.2, ?_⟩, ?_⟩⟩
  · exact congrArg Subtype.val (End.mem_eigenspace_iff.1 hv)
  · exact fun e => hv0 (Subtype.ext e)

theorem eig_pow_eq_one {N : ℕ} (hN : ρ (g ^ N) = 1) (h : eigIn ρ W g μ ≠ ⊥) : μ ^ N = 1 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  have := act_pow_eig (mem_eigIn.1 hv).2 N
  rw [hN, End.one_apply] at this
  exact smul_left_injective ℂ hv0 (this.symm.trans (one_smul ℂ v).symm)

/-- An eigenvalue on which `g ^ k` is nontrivial. -/
theorem exists_eigIn_ne {N k : ℕ} (hN0 : 0 < N) (hN : ρ (g ^ N) = 1) (hg : Keeps ρ g W)
    (hk : g ^ k ∉ fixK ρ W) : ∃ μ, eigIn ρ W g μ ≠ ⊥ ∧ μ ^ k ≠ 1 := by
  have hkW : Keeps ρ (g ^ k) W := by
    clear hk
    induction k with
    | zero => intro w hw; rwa [pow_zero, act_one]
    | succ k ih => intro w hw; rw [pow_succ, ← act_mul]; exact ih _ (hg w hw)
  set T : End ℂ V := ρ (g ^ k) with hT
  set U := W.map (T - 1) with hU
  have hUW : U ≤ W := by
    rintro _ ⟨w, hw, rfl⟩; exact sub_mem (hkW w hw) hw
  have hU0 : U ≠ ⊥ := fun e => hk fun w hw => by
    have : (T - 1) w ∈ U := ⟨w, hw, rfl⟩
    rw [e, Submodule.mem_bot] at this
    exact sub_eq_zero.1 this
  have hc : Commute (ρ g) (T - 1) :=
    ((Commute.self_pow g k).map ρ).sub_right (Commute.one_right _)
  have hgU : Keeps ρ g U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨ρ g w, hg w hw, by rw [← End.mul_apply, ← hc.eq, End.mul_apply]⟩
  obtain ⟨μ, hμ⟩ := exists_eigIn hU0 hgU
  refine ⟨μ, fun e => hμ (eq_bot_iff.2 (e ▸ inf_le_inf_right _ hUW)), fun h1 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hμ
  obtain ⟨⟨w, -, rfl⟩, hv⟩ := mem_eigIn.1 hv
  have hTv : T ((T - 1) w) = (T - 1) w := by rw [hT, act_pow_eig hv, h1, one_smul]
  have hpow : ∀ i : ℕ, (T ^ i) ((T - 1) w) = (T - 1) w := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, End.mul_apply, hTv, ih]
  have hTN : T ^ N = 1 := by
    rw [hT, ← map_pow, ← pow_mul, mul_comm, pow_mul, map_pow, hN, one_pow]
  have h2 := LinearMap.congr_fun (geom_sum_mul T N) w
  rw [hTN, sub_self, LinearMap.zero_apply, End.mul_apply, LinearMap.sum_apply] at h2
  simp only [hpow, sum_const, card_range] at h2
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h2
  exact hv0 ((smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 hN0.ne'))

/-! ### Fans -/

theorem Fan.one (hW : W ≠ ⊥) : Fan ρ D W 1 :=
  ⟨W, le_rfl, hW, fun _ _ h => h, fun U hU => by rw [one_mul]; exact Submodule.finrank_mono hU⟩

theorem Fan.mono {m' : ℕ} (h : Fan ρ D W m) (hm : m' ≤ m) : Fan ρ D W m' :=
  let ⟨W', h1, h2, h3, h4⟩ := h
  ⟨W', h1, h2, h3, fun U hU => (Nat.mul_le_mul_right _ hm).trans (h4 U hU)⟩

theorem sum_finrank_le {ι : Type*} (A : ι → Submodule ℂ V) (hA : iSupIndep A) (s : Finset ι) :
    ∑ i ∈ s, finrank ℂ (A i) ≤ finrank ℂ (s.sup A : Submodule ℂ V) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sup_insert]
    have hd : Disjoint (A i) (s.sup A) := by
      rw [Finset.sup_eq_iSup]; exact hA.disjoint_biSup hi
    have := Submodule.finrank_sup_add_finrank_inf_eq (A i) (s.sup A)
    rw [hd.eq_bot, finrank_bot, add_zero] at this
    omega

theorem finrank_le_map_act (g : Γ) (U : Submodule ℂ V) :
    finrank ℂ U ≤ finrank ℂ (U.map (ρ g)) := by
  have := Submodule.finrank_map_le (ρ g⁻¹) (U.map (ρ g))
  rwa [← Submodule.map_comp, ← End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    End.one_eq_id, Submodule.map_id] at this

/-- A fan from translates of `W'` lying in distinct eigenspaces of `t`. -/
theorem fan_of {ι : Type*} [Fintype ι] (hD : KeepsG ρ D W) (hle : W' ≤ W) (h0 : W' ≠ ⊥)
    (hst : ∀ h, (∀ g ∈ D, Commute (ρ h) (ρ g)) → Keeps ρ h W → Keeps ρ h W')
    (t : Γ) (c : ι → Γ) (hc : ∀ i, c i ∈ D) (ν : ι → ℂ) (hν : Function.Injective ν)
    (he : ∀ i, ∀ w ∈ W', ρ t (ρ (c i) w) = ν i • ρ (c i) w) :
    Fan ρ D W (Fintype.card ι) := by
  refine ⟨W', hle, h0, hst, fun U hU => ?_⟩
  have hI : iSupIndep fun i => U.map (ρ (c i)) :=
    ((ρ t).eigenspaces_iSupIndep.comp hν).mono fun i => by
      rintro _ ⟨w, hw, rfl⟩; exact End.mem_eigenspace_iff.2 (he i w (hU hw))
  calc Fintype.card ι * finrank ℂ U = ∑ _i : ι, finrank ℂ U := by simp
    _ ≤ ∑ i, finrank ℂ (U.map (ρ (c i))) := sum_le_sum fun i _ => finrank_le_map_act _ _
    _ ≤ _ := sum_finrank_le _ hI univ
    _ ≤ _ := Submodule.finrank_mono (Finset.sup_le fun i _ => by
      rintro _ ⟨w, hw, rfl⟩; exact hD _ (hc i) w (hle (hU hw)))

/-- Translating an eigenvector. -/
theorem act_inv_of_rel {t c s : Γ} {ν : ℂ} (hrel : ρ (c * t) = ρ (s * c))
    (hs : ρ s w = ν • w) : ρ t (ρ c⁻¹ w) = ν • ρ c⁻¹ w := by
  have : t * c⁻¹ = c⁻¹ * (c * t) * c⁻¹ := by group
  rw [act_mul, this, map_mul, map_mul, hrel, ← map_mul, ← map_mul, mul_assoc c⁻¹,
    mul_inv_cancel_right, ← act_mul, hs, map_smul]

/-! ### The two kinds of fans -/

/-- `u` has order dividing `p` under `ρ` and is conjugate in `D` to its square powers. -/
def RichIn (ρ : Γ →* End ℂ V) (p : ℕ) (D : Subgroup Γ) (u : Γ) : Prop :=
  u ∈ D ∧ ρ (u ^ p) = 1 ∧ ∀ t : ZMod p, t ≠ 0 → ∃ g ∈ D, ρ (g * u) = ρ (u ^ (t ^ 2).val * g)

theorem fan_rich {p : ℕ} [Fact p.Prime] {u : Γ} (hD : KeepsG ρ D W) (hu : RichIn ρ p D u)
    (hk : u ∉ fixK ρ W) : Fan ρ D W (sqs p).card := by
  obtain ⟨huD, hp1, hconj⟩ := hu
  obtain ⟨μ, hμ, hμ1⟩ := exists_eigIn_ne (k := 1) (Fact.out : p.Prime).pos hp1 (hD u huD)
    (by rwa [pow_one])
  rw [pow_one] at hμ1
  have hprim : IsPrimitiveRoot μ p :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (eig_pow_eq_one hp1 hμ) hμ1)
  have : ∀ e : sqs p, ∃ g ∈ D, ρ (g * u) = ρ (u ^ e.1.val * g) := fun ⟨e, he⟩ => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    exact hconj t (ne_of_mem_erase ht)
  choose c hc hrel using this
  rw [← Fintype.card_coe]
  exact fan_of hD eigIn_le hμ (fun h hh hW => hW.eigIn (hh u huD)) u (fun e => (c e)⁻¹)
    (fun e => inv_mem (hc e)) (fun e => μ ^ e.1.val)
    (fun a b e => Subtype.ext (ZMod.val_injective p (hprim.pow_inj a.1.val_lt b.1.val_lt e)))
    fun e w hw => act_inv_of_rel (hrel e) (act_pow_eig (mem_eigIn.1 hw).2 _)

/-- A Heisenberg pair: `⁅x, y⁆` commutes with `x` and `y` and has `p`-power order. -/
def Heis (ρ : Γ →* End ℂ V) (p : ℕ) (D : Subgroup Γ) (x y : Γ) : Prop :=
  x ∈ D ∧ y ∈ D ∧ ρ ⁅x, ⁅x, y⁆⁆ = 1 ∧ ρ ⁅y, ⁅x, y⁆⁆ = 1 ∧ ∃ N, ρ (⁅x, y⁆ ^ p ^ N) = 1

theorem heis_rel {x y : Γ} (hx : Commute (ρ x) (ρ ⁅x, y⁆)) (a : ℕ) :
    ρ (x ^ a * y) = ρ (⁅x, y⁆ ^ a * y * x ^ a) := by
  have e : x * y = ⁅x, y⁆ * y * x := by rw [commutatorElement_def]; group
  have e' : ρ x * ρ y = ρ ⁅x, y⁆ * ρ y * ρ x := by rw [← map_mul, e, map_mul, map_mul]
  generalize ⁅x, y⁆ = z at *
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [map_mul, map_pow] at ih ⊢
    rw [pow_succ' (ρ x), mul_assoc, ih, ← mul_assoc, ← mul_assoc, (hx.pow_right a).eq,
      mul_assoc _ (ρ x), e', pow_succ (ρ z)]
    simp only [mul_assoc]

theorem fan_heis {p t : ℕ} (hp : p.Prime) {x y : Γ} (hD : KeepsG ρ D W) (hH : Heis ρ p D x y)
    (hk : ⁅x, y⁆ ^ p ^ t ∉ fixK ρ W) : Fan ρ D W (p ^ (t + 1)) := by
  obtain ⟨hxD, hyD, hxz, hyz, N, hN⟩ := hH
  have cx := commute_act hxz
  have cy := commute_act hyz
  have hrel := heis_rel cx
  have hzD : ⁅x, y⁆ ∈ D := by
    rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem hxD hyD) (inv_mem hxD)) (inv_mem hyD)
  generalize ⁅x, y⁆ = z at *
  obtain ⟨ζ, hζ, hζ1⟩ := exists_eigIn_ne (pow_pos hp.pos N) hN (hD z hzD) hk
  obtain ⟨l, hl⟩ := exists_eigIn hζ ((hD y hyD).eigIn cy)
  have hl0 : l ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hl
    have := act_inv_act (ρ := ρ) y v
    rw [(mem_eigIn.1 hv).2, zero_smul, map_zero] at this
    exact hv0 this.symm
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (eig_pow_eq_one hN hζ))
  have htj : t + 1 ≤ j := by
    by_contra hc
    exact hζ1 (orderOf_dvd_iff_pow_eq_one.1 (hj ▸ pow_dvd_pow p (by omega)))
  have hprim : IsPrimitiveRoot ζ (p ^ j) := IsPrimitiveRoot.iff_orderOf.2 hj
  have hlt : ∀ a : Fin (p ^ (t + 1)), a.1 < p ^ j := fun a =>
    a.2.trans_le (Nat.pow_le_pow_right hp.pos htj)
  have := fan_of (ι := Fin (p ^ (t + 1))) hD (eigIn_le.trans eigIn_le) hl
    (fun h hh hW => (hW.eigIn (hh z hzD)).eigIn (hh y hyD)) y (fun a => (x ^ a.1)⁻¹)
    (fun a => inv_mem (pow_mem hxD _)) (fun a => ζ ^ a.1 * l)
    (fun a b e => Fin.ext (hprim.pow_inj (hlt a) (hlt b) (mul_right_cancel₀ hl0 e)))
    fun a w hw => by
      obtain ⟨hw, h2⟩ := mem_eigIn.1 hw
      refine act_inv_of_rel (hrel a) ?_
      rw [← act_mul, h2, map_smul, act_pow_eig (mem_eigIn.1 hw).2, smul_smul, mul_comm]
  rwa [Fintype.card_fin] at this

/-- Fans of pairwise commuting subgroups multiply. -/
theorem prod_le_finrank {ι : Type*} (I : Finset ι) (D : ι → Subgroup Γ) (m : ι → ℕ)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ g ∈ D i, ∀ h ∈ D j, Commute (ρ g) (ρ h))
    (hF : ∀ i ∈ I, ∀ W, W ≠ ⊥ → KeepsG ρ (D i) W → Fan ρ (D i) W (m i))
    (W : Submodule ℂ V) (hW : W ≠ ⊥) (hS : ∀ i ∈ I, KeepsG ρ (D i) W) :
    ∏ i ∈ I, m i ≤ finrank ℂ W := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty => rw [prod_empty]; exact Submodule.one_le_finrank_iff.2 hW
  | insert i I hi ih =>
    obtain ⟨W', hle, h0, hst, hm⟩ :=
      hF i (mem_insert_self i I) W hW (hS i (mem_insert_self i I))
    have hs : ∀ j ∈ I, j ∈ insert i I := fun j hj => mem_insert_of_mem hj
    have := ih (fun a ha b hb => hc a (hs a ha) b (hs b hb)) (fun a ha => hF a (hs a ha)) W' h0
      fun j hj g hg => hst g (fun h hh => hc j (hs j hj) i (mem_insert_self i I)
        (fun e => hi (e ▸ hj)) g hg h hh) (hS j (hs j hj) g hg)
    rw [prod_insert hi]
    exact (Nat.mul_le_mul_left _ this).trans (hm W' le_rfl)

end

end StrongApprox
