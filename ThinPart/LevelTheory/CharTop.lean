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

public import ThinPart.LevelTheory.Fraczyk
public import ThinPart.LevelTheory.RootTorus
public import ThinPart.LevelTheory.GlobalLevel
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent

@[expose] public section

set_option linter.all false

/-!
# Fixed cosets from one regular element

Let `M` be a finite group, `T` an abelian subgroup and `γ ∈ T` avoiding finitely many
subgroups `K i` of `T` such that every `t ∈ T` avoiding them is conjugated into `T` by at
most `c |T|` elements. Then every irreducible character of `M` is bounded at `γ` by
`4 ^ #K c`. If moreover every nontrivial character has degree at least `d`, then `γ` fixes
at most `1 + 4 ^ #K c J / d` cosets of any subgroup of index `J`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace LevelTheory

open Finset Real TauCeti
open scoped Classical

noncomputable section

section Fin

variable {M : Type*} [Group M] [Fintype M]

/-- The number of elements conjugating `t` into `T`. -/
def nInto (T : Subgroup M) (t : M) : ℕ := (univ.filter fun u : M => u * t * u⁻¹ ∈ T).card

theorem nInto_conj (T : Subgroup M) (t g : M) : nInto T (g * t * g⁻¹) = nInto T t := by
  refine card_equiv (Equiv.mulRight g) fun u => ?_
  simp [mul_assoc]

/-- An abelian subgroup with walls, outside which elements are conjugated into it by at most
`c |T|` elements. -/
structure RegTor (M : Type*) [Group M] [Fintype M] (γ : M) (w c : ℕ) where
  T : Subgroup M
  comm : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x
  mem : γ ∈ T
  K : Fin w → Subgroup M
  avoid : ∀ i, γ ∉ K i
  reg : ∀ t ∈ T, (∀ i, t ∉ K i) → nInto T t ≤ c * Nat.card T

/-- Averaging over conjugates. -/
theorem sum_reg_le (T : Subgroup M) (i : Irr M) (R : M → Prop) {N : ℝ} (hN : 0 < N)
    (hR : ∀ t ∈ T, R t → nInto T t ≤ N) :
    ∑ t : M, (if t ∈ T ∧ R t then ‖chi i t‖ ^ 2 / N else 0) ≤ 1 := by
  set f : M → ℝ := fun t => if t ∈ T ∧ R t then ‖chi i t‖ ^ 2 / N else 0 with hf
  have hG : (0 : ℝ) < Fintype.card M := Nat.cast_pos.2 Fintype.card_pos
  have h1 : (Fintype.card M : ℝ) * ∑ t, f t = ∑ g : M, ∑ u : M, f (u * g * u⁻¹) := by
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun u _ => ?_
    exact (Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun g => rfl).symm
  have h2 : ∀ g : M, ∑ u : M, f (u * g * u⁻¹) ≤ ‖chi i g‖ ^ 2 := fun g => by
    by_cases hg : ∃ u : M, u * g * u⁻¹ ∈ T ∧ R (u * g * u⁻¹)
    · obtain ⟨u₀, hu₀⟩ := hg
      have hle : (nInto T g : ℝ) ≤ N := nInto_conj T g u₀ ▸ hR _ hu₀.1 hu₀.2
      calc ∑ u : M, f (u * g * u⁻¹)
          ≤ ∑ u : M, if u * g * u⁻¹ ∈ T then ‖chi i g‖ ^ 2 / N else 0 :=
            sum_le_sum fun u _ => by
              simp only [hf, chi_conj]
              split_ifs with h h' h' <;> first | exact le_rfl | exact absurd h.1 h' | positivity
        _ = nInto T g * (‖chi i g‖ ^ 2 / N) := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
        _ ≤ N * (‖chi i g‖ ^ 2 / N) := by gcongr
        _ = _ := by field_simp
    · push Not at hg
      rw [sum_eq_zero fun u _ => ite_eq_right fun h => hg u h.1 h.2]; positivity
  rw [← sum_normSq_chi i, Nat.card_eq_fintype_card, le_inv_mul_iff₀ hG, h1]
  exact sum_le_sum fun g _ => h2 g

theorem comp_mem_virtual {T : Type*} [Group T] [Fintype T] (φ : T →* M) (i : Irr M) :
    (fun t => chi i (φ t)) ∈ virtualCharacters ℂ T := by
  have : (fun t => chi i (φ t)) = ∑ j, (mult φ i j) • chi j := by
    funext t; simp [chi_comp]
  rw [this]
  exact sum_mem fun j _ => nsmul_mem (chi_mem_virtual j) _

/-- **Fraczyk's bound** for the characters of `M`. -/
theorem RegTor.norm_le {γ : M} {w c : ℕ} (D : RegTor M γ w c) (i : Irr M) :
    ‖chi i γ‖ ≤ 4 ^ w * c := by
  let T := AbSub D.T D.comm
  have : Fintype T := Fintype.ofFinite T
  let φ : T →* M := D.T.subtype
  let K : Fin w → Subgroup T := fun k => (D.K k).comap φ
  let γ' : T := AbSub.mk D.comm γ D.mem
  have hT : (0 : ℝ) < Nat.card D.T := Nat.cast_pos.2 Nat.card_pos
  have hpos : 0 < nInto D.T γ := card_pos.2 ⟨1, by simpa using D.mem⟩
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by
    have := D.reg γ D.mem D.avoid; simp only [h, zero_mul] at this; omega
  set N : ℝ := c * Nat.card D.T with hNdef
  have hN : 0 < N := by positivity
  obtain ⟨R, hR⟩ : ∃ R : M → Prop, ∀ t, R t ↔ ∀ k, t ∉ D.K k := ⟨_, fun _ => Iff.rfl⟩
  let wt : T → ℝ := fun t => if R (φ t) then N⁻¹ else 0
  have hwt : ∀ t, R (φ t) → wt t = N⁻¹ := fun t h => ite_eq_left h
  have hγ : wt γ' = N⁻¹ := hwt _ ((hR _).2 D.avoid)
  have hsum : ∑ t : T, wt t * ‖chi i (φ t)‖ ^ 2 =
      ∑ t : M, if t ∈ D.T ∧ R t then ‖chi i t‖ ^ 2 / N else 0 := by
    have e : ∀ t : M, (if t ∈ D.T ∧ R t then ‖chi i t‖ ^ 2 / N else 0) =
        if t ∈ D.T then (if R t then N⁻¹ else 0) * ‖chi i t‖ ^ 2 else 0 := fun t => by
      by_cases h : t ∈ D.T <;> by_cases h' : R t <;> simp [h, h', div_eq_inv_mul]
    simp only [e]
    rw [← sum_filter, sum_subtype (p := (· ∈ D.T)) _ (by simp)]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
  have key := fraczyk_bound (T := T) univ K (γ := γ') (fun k _ => D.avoid k)
    (comp_mem_virtual φ i) wt
    (fun t => by simp only [wt]; split_ifs <;> positivity) (by rw [hγ]; positivity)
    (fun t ht => by rw [hγ, hwt t ((hR _).2 fun k => ht k (mem_univ k))])
    (W := (Nat.card D.T : ℝ)⁻¹) (by
      rw [hsum]
      exact mul_le_of_le_one_right (by positivity) (sum_reg_le D.T i R hN fun t ht hr => by
        rw [hNdef]; exact_mod_cast D.reg t ht ((hR t).1 hr)))
  rw [hγ, card_univ, Fintype.card_fin] at key
  refine key.trans (le_of_eq ?_)
  rw [hNdef]; field_simp

/-- Convolution of a character with itself. -/
theorem exists_conv_chi (i : Irr M) :
    ∃ c : ℂ, ∀ y : M, ∑ x : M, chi i x⁻¹ * chi i (y * x) = c * chi i y := by
  refine ⟨TauCeti.Representation.centralCharacter (rep i)
    (TauCeti.Representation.characterSumCenter (rep i)), fun y => ?_⟩
  have := TauCeti.Representation.trace_mul_asAlgebraHom_characterSum (rep i) (rep i) y⁻¹
  rw [inv_inv, ← TauCeti.Representation.characterSumCenter_coe,
    TauCeti.Representation.asAlgebraHom_center, ← Module.End.one_eq_id, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul] at this
  simp only [character_rep] at this
  rw [← this, ← character_rep]; rfl

/-- The sum of `chi i` over the coset `H g`. -/
def cosetSum (H : Subgroup M) [Fintype H] (i : Irr M) (g : M) : ℂ := ∑ h : H, chi i (h * g)

variable (H : Subgroup M) [Fintype H] (i : Irr M)

theorem chi_mul_comm (a b : M) : chi i (a * b) = chi i (b * a) := by
  rw [← chi_conj i (b * a) a]; congr 1; group

theorem cosetSum_mul {k : M} (hk : k ∈ H) (g : M) : cosetSum H i (g * k) = cosetSum H i g :=
  Fintype.sum_equiv (Equiv.mulLeft (⟨k, hk⟩ : H)) _ _ fun h => by
    rw [← mul_assoc, chi_mul_comm]; simp [mul_assoc]

theorem cosetSum_inv (g : M) : cosetSum H i g⁻¹ = starRingEnd ℂ (cosetSum H i g) := by
  rw [cosetSum, cosetSum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
  rw [← chi_inv, chi_mul_comm]; simp

theorem cosetSum_one : cosetSum H i 1 = Nat.card H * invDim H.subtype i := by
  have := ip_comp (φ := H.subtype) i (triv H)
  simp only [ip, chi_triv, mul_one] at this
  rw [invDim, ← this, mul_inv_cancel_left₀ card_ne_zero']
  simp [cosetSum]

/-- The sum of a character over a coset is largest on the subgroup itself. -/
theorem norm_cosetSum_le (g : M) : ‖cosetSum H i g‖ ≤ Nat.card H * invDim H.subtype i := by
  obtain ⟨c, hc⟩ := exists_conv_chi i
  have h2 : ∀ a k y : M, ∑ x : M, chi i (a * x) * chi i (k * (x⁻¹ * y)) =
      c * chi i (a * (y * k)) := fun a k y => by
    rw [← hc]
    refine Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.inv M)) _ _ fun x => ?_
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.inv_apply, inv_inv]
    rw [show a * (y * k) * (a * x)⁻¹ = a * (y * k * x⁻¹) * a⁻¹ by group, chi_conj,
      ← mul_assoc k, chi_mul_comm i (k * x⁻¹), mul_assoc]
  set K : ℂ := Nat.card H * c
  have h3 : ∀ y, ∑ x : M, cosetSum H i x * cosetSum H i (x⁻¹ * y) = K * cosetSum H i y :=
    fun y => by
      have : ∑ x : M, cosetSum H i x * cosetSum H i (x⁻¹ * y) =
          ∑ a : H, c * cosetSum H i (y * a) := by
        calc _ = ∑ x : M, ∑ k : H, ∑ a : H, chi i (a * x) * chi i (k * (x⁻¹ * y)) := by
              simp only [cosetSum, mul_sum, sum_mul]
          _ = ∑ k : H, ∑ a : H, ∑ x : M, chi i (a * x) * chi i (k * (x⁻¹ * y)) := by
              rw [sum_comm]
              exact sum_congr rfl fun a _ => sum_comm
          _ = _ := by simp only [h2, cosetSum, mul_sum]
      simp only [this, fun a : H => cosetSum_mul H i a.2 y, sum_const, card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, K, mul_assoc]
  have h0 : ‖cosetSum H i 1‖ = Nat.card H * invDim H.subtype i := by
    rw [cosetSum_one]; simp
  rw [← h0]
  have hsq : ∑ x : M, ‖cosetSum H i x‖ ^ 2 = ‖K‖ * ‖cosetSum H i 1‖ := by
    have : ∑ x : M, cosetSum H i x * cosetSum H i (x⁻¹ * 1) =
        ((∑ x : M, ‖cosetSum H i x‖ ^ 2 : ℝ) : ℂ) := by
      simp [cosetSum_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← norm_mul, ← h3, this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  by_cases hK : K = 0
  · have : ∑ x : M, ‖cosetSum H i x‖ ^ 2 = 0 := by rw [hsq, hK]; simp
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 this g (mem_univ g)
    rw [pow_eq_zero_iff two_ne_zero |>.1 this]; positivity
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 hK)
  rw [← norm_mul, ← h3, ← hsq]
  refine (norm_sum_le _ _).trans ?_
  have e : ∑ x : M, ‖cosetSum H i (x⁻¹ * g)‖ ^ 2 = ∑ x : M, ‖cosetSum H i x‖ ^ 2 :=
    Fintype.sum_equiv ((Equiv.inv M).trans (Equiv.mulRight g)) _ _ fun _ => rfl
  calc ∑ x : M, ‖cosetSum H i x * cosetSum H i (x⁻¹ * g)‖
      ≤ ∑ x : M, (‖cosetSum H i x‖ ^ 2 + ‖cosetSum H i (x⁻¹ * g)‖ ^ 2) / 2 :=
        sum_le_sum fun x _ => by
          rw [norm_mul]; nlinarith [sq_nonneg (‖cosetSum H i x‖ - ‖cosetSum H i (x⁻¹ * g)‖)]
    _ = _ := by rw [← sum_div, sum_add_distrib, e]; ring

/-- The hypotheses on a finite group and one of its elements. -/
def CharB (γ : M) (C d : ℝ) : Prop :=
  (∀ i : Irr M, ‖chi i γ‖ ≤ C) ∧ ∀ i : Irr M, i ≠ triv M → d ≤ deg i

/-- The number of `u` with `u⁻¹ γ u γ⁻¹ ∈ H`. -/
theorem card_dsp_le {γ : M} {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hB : CharB γ C d) :
    ((univ.filter fun u : M => dsp u γ ∈ H).card : ℝ) ≤
      Nat.card H * (1 + C * H.index / d) := by
  have hH : (0 : ℝ) < Nat.card H := Nat.cast_pos.2 Nat.card_pos
  have h1 : ((univ.filter fun u : M => dsp u γ ∈ H).card : ℂ) =
      ∑ i : Irr M, chi i γ * cosetSum H i γ⁻¹ := by
    have : ∀ i : Irr M, chi i γ * cosetSum H i γ⁻¹ = ∑ h : H, chi i γ * chi i ((h : M) * γ)⁻¹ :=
      fun i => by
        rw [cosetSum, mul_sum]
        exact Fintype.sum_equiv (Equiv.inv H) _ _ fun h => by
          rw [chi_mul_comm]; simp
    have e : ∀ (u : M) (h : H), ind (u⁻¹ * γ * u⁻¹⁻¹ = h * γ) = ind (dsp u γ = h) := fun u h =>
      ind_congr (by rw [inv_inv, dsp, mul_inv_eq_iff_eq_mul])
    calc _ = ∑ u : M, ∑ h : H, ind (u⁻¹ * γ * u⁻¹⁻¹ = h * γ) := by
          rw [card_filter, Nat.cast_sum]
          refine sum_congr rfl fun u _ => ?_
          simp only [e]
          by_cases hu : dsp u γ ∈ H
          · rw [ite_eq_left hu, Nat.cast_one, ← sum_ind_eq (⟨_, hu⟩ : H)]
            exact sum_congr rfl fun h _ => ind_congr (by rw [Subtype.ext_iff, eq_comm])
          · rw [ite_eq_right hu, Nat.cast_zero]
            exact (sum_eq_zero fun (h : H) _ => ind_neg fun (e' : dsp u γ = h) =>
              hu (e' ▸ h.2)).symm
      _ = ∑ h : H, ∑ i : Irr M, chi i γ * chi i ((h : M) * γ)⁻¹ := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_chi_mul_chi_inv]
          exact Fintype.sum_equiv (Equiv.inv M) _ _ fun _ => rfl
      _ = _ := by simp only [this]; exact sum_comm
  have hsum := sum_invDim_mul_deg (φ := H.subtype) Subtype.val_injective
  rw [← H.index_mul_card, Nat.cast_mul, mul_div_cancel_right₀ _ hH.ne'] at hsum
  have h2 : ((univ.filter fun u : M => dsp u γ ∈ H).card : ℝ) ≤
      ∑ i : Irr M, Nat.card H * (invDim H.subtype i * ‖chi i γ‖) := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_natCast, h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, ← mul_assoc]
    gcongr
    exact norm_cosetSum_le H i _
  refine h2.trans ?_
  rw [← mul_sum]
  gcongr
  rw [← add_sum_erase _ _ (mem_univ (triv M)), invDim_triv]
  simp only [chi_triv, norm_one, Nat.cast_one, mul_one]
  gcongr
  rw [← hsum, mul_sum, sum_div]
  refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    fun _ _ _ => by positivity)
  rw [le_div_iff₀ hd, mul_assoc]
  calc _ ≤ (invDim H.subtype i : ℝ) * (C * deg i) := by
        gcongr
        exacts [hB.1 i, hB.2 i (ne_of_mem_erase hi)]
    _ = _ := by ring

/-- Every proper subgroup has index larger than `d`. -/
theorem lt_index_of_deg {H : Subgroup M} (hH : H ≠ ⊤) {d : ℝ}
    (hdeg : ∀ i : Irr M, i ≠ triv M → d ≤ deg i) : d < H.index := by
  obtain ⟨i, hi, -, hlt⟩ := exists_deg_lt_index ⊥ H bot_le hH
  exact (hdeg i hi).trans_lt (Nat.cast_lt.2 hlt)

/-- A separated set of representatives of fixed cosets. -/
theorem card_le_of_charB {α : Type*} {g : M} (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) {C d : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) (hB : CharB g C d) (A : Finset α)
    (f : α → M) (hf : ∀ a ∈ A, dsp (f a) g ∈ H)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, (f a)⁻¹ * f b ∈ H → a = b) :
    (A.card : ℝ) ≤ 1 + C * H.index / d := by
  have hH : (0 : ℝ) < Nat.card H := Nat.cast_pos.2 Nat.card_pos
  refine le_of_mul_le_mul_left (le_trans ?_ (card_dsp_le H hC hd hB)) hH
  rw [mul_comm]
  have : A.card * Nat.card H ≤ (univ.filter fun u : M => dsp u g ∈ H).card := by
    rw [Nat.card_eq_fintype_card, ← card_univ (α := H), ← card_product]
    refine card_le_card_of_injOn (fun p => f p.1 * p.2) (fun p hp => ?_) fun p hp q hq e => ?_
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [dsp_mul]
      refine mul_mem (mul_mem (mul_mem (inv_mem p.2.2) (hf p.1 (mem_product.1 hp).1)) p.2.2) ?_
      simpa [dsp, mul_assoc] using mul_mem (inv_mem p.2.2) (hg _ p.2.2)
    · have hp := (mem_product.1 hp).1
      have hq := (mem_product.1 hq).1
      have e1 : f p.1 * p.2 = f q.1 * q.2 := e
      have : p.1 = q.1 := hsep _ hp _ hq (by
        rw [show (f p.1)⁻¹ * f q.1 = p.2 * (q.2 : M)⁻¹ by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e1]; group]
        exact mul_mem p.2.2 (inv_mem q.2.2))
      rw [this] at e1
      exact Prod.ext this (Subtype.ext (mul_left_cancel e1))
  exact_mod_cast this

end Fin

section Transfer

variable {G M : Type*} [Group G] [Group M] [Fintype M] {φ : G →* M} {W H S N : Subgroup G}
  {e : ℕ}

/-- The preimage of the image of `H`. -/
abbrev sat (φ : G →* M) (H : Subgroup G) : Subgroup G := (H.map φ).comap φ

theorem relIndex_sat_le (hN : W ⊓ N ≤ H) (hH : H ≤ W) (h0 : N.relIndex φ.ker ≠ 0) :
    H.relIndex (sat φ H ⊓ W) ≠ 0 ∧ H.relIndex (sat φ H ⊓ W) ≤ N.relIndex φ.ker := by
  have h1 : N.relIndex (φ.ker ⊓ W) ≠ 0 := relIndex_ne_zero_of_le h0 inf_le_left
  have hle : N ⊓ (φ.ker ⊓ W) ≤ H := fun x hx => hN ⟨hx.2.2, hx.1⟩
  have h1' : (N ⊓ (φ.ker ⊓ W)).relIndex (φ.ker ⊓ W) ≠ 0 := by
    rwa [Subgroup.inf_relIndex_right]
  have h2 : H.relIndex (φ.ker ⊓ W) ≠ 0 := fun h =>
    h1' (Subgroup.relIndex_eq_zero_of_le_left hle h)
  have e : sat φ H ⊓ W = (φ.ker ⊓ W) ⊔ H := by
    refine le_antisymm (fun x hx => ?_) (sup_le (le_inf (fun x hx => ?_) inf_le_right)
      (le_inf (Subgroup.le_comap_map _ _) hH))
    · obtain ⟨h, hh, e⟩ := hx.1
      rw [show x = x * h⁻¹ * h by group]
      exact mul_mem (Subgroup.mem_sup_left (show x * h⁻¹ ∈ φ.ker ⊓ W from
        ⟨by simp [e], W.mul_mem hx.2 (W.inv_mem (hH hh))⟩)) (Subgroup.mem_sup_right hh)
    · change φ x ∈ H.map φ
      rw [MonoidHom.mem_ker.1 hx.1]; exact one_mem _
  have hst : Stable H (φ.ker ⊓ W) := fun s hs x hx =>
    ⟨(inferInstance : φ.ker.Normal).conj_mem x hx.1 s,
      W.mul_mem (W.mul_mem (hH hs) hx.2) (W.inv_mem (hH hs))⟩
  rw [e, relIndex_sup_of_stable hst]
  refine ⟨h2, (Subgroup.relIndex_le_of_le_left hle h1').trans ?_⟩
  rw [Subgroup.inf_relIndex_right]
  exact Subgroup.relIndex_le_of_le_right inf_le_left h0

theorem relIndex_eq_mul (hW : W.map φ = ⊤) (hH : H ≤ W) :
    H.relIndex W = H.relIndex (sat φ H ⊓ W) * (H.map φ).index := by
  rw [← Subgroup.relIndex_top_right (H := H.map φ), ← hW, ← Subgroup.relIndex_comap,
    ← Subgroup.inf_relIndex_right (H := sat φ H),
    Subgroup.relIndex_mul_relIndex _ _ _ (le_inf (Subgroup.le_comap_map _ _) hH) inf_le_right]

/-- Fixed cosets upstairs are controlled by fixed cosets in the quotient. -/
theorem card_le_of_charB' {γ : G} (hγ : γ ∈ S) (hS : Stable S H) {C d : ℝ} (hC : 0 ≤ C)
    (hd : 0 < d) (hB : CharB (φ γ) C d) (hN : W ⊓ N ≤ H) (hH : H ≤ W)
    (h0 : N.relIndex φ.ker ≠ 0) (he : N.relIndex φ.ker ≤ e) (A : Finset G)
    (hA : Sep (fixSet W H S) H A) :
    (A.card : ℝ) ≤ e * (1 + C * (H.map φ).index / d) := by
  obtain ⟨B, hBA, hB', hcov⟩ := exists_transversal (sat φ H) A
  have := Fintype.ofFinite (H.map φ)
  have h1 : (B.card : ℝ) ≤ 1 + C * (H.map φ).index / d := by
    refine card_le_of_charB (H.map φ) ?_ hC hd hB B φ (fun x hx => ?_) fun x hx y hy e' =>
      hB' x hx y hy ?_
    · rintro _ ⟨h, hh, rfl⟩
      exact ⟨_, hS γ hγ h hh, by simp⟩
    · simpa [dsp] using Subgroup.mem_map_of_mem φ ((hA.1 x (hBA hx)).2 γ hγ)
    · change φ (x⁻¹ * y) ∈ H.map φ
      simpa using e'
  obtain ⟨h0', hle⟩ := relIndex_sat_le hN hH h0
  have h2 : A.card ≤ e * B.card := by
    refine (card_le_mul_card_image_of_maps_to (f := fun x : G => (x : G ⧸ sat φ H))
      (t := B.image fun x : G => (x : G ⧸ sat φ H)) (fun y hy => ?_) e fun q hq => ?_).trans
      (Nat.mul_le_mul_left _ card_image_le)
    · obtain ⟨x, hx, hxy⟩ := hcov y hy
      exact mem_image.2 ⟨x, hx, QuotientGroup.eq.2 hxy⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
      have hxW := (hA.1 x (hBA hx)).1
      refine ((cntLe_relIndex (X := (sat φ H ⊓ W : Subgroup G)) le_rfl h0').comap
        (X := {y ∈ fixSet W H S | x⁻¹ * y ∈ sat φ H}) (E := H) (H.one_mem) (fun y => x⁻¹ * y)
        (fun y hy => ⟨hy.2, W.mul_mem (W.inv_mem hxW) hy.1.1⟩) fun y _ z _ e' => by
          simpa [mul_assoc] using e').mono (hle.trans he) _ ⟨fun y hy =>
        ⟨hA.1 y (mem_filter.1 hy).1, QuotientGroup.eq.1 (mem_filter.1 hy).2.symm⟩,
        fun y hy z hz => hA.2 y (mem_filter.1 hy).1 z (mem_filter.1 hz).1⟩
  calc (A.card : ℝ) ≤ e * B.card := by exact_mod_cast h2
    _ ≤ _ := by gcongr

end Transfer

/-- Parameters attached to a bound `F ≤ e (1 + C J / d)` with `d ≥ q / m` and `J ≤ q ^ n`. -/
def charPar (n e : ℕ) (C m : ℝ) : TopPar where
  α := 1 / (n + 1)
  κ := log (max 1 (e * (1 + C * m)))
  β := 1 / 2
  α_pos := by positivity
  α_le := by rw [div_le_one (by positivity)]; simp
  κ_nonneg := log_nonneg (le_max_left _ _)
  β_pos := by norm_num

/-- **The top-layer bound from character bounds.** -/
theorem topB_of_charB {G M : Type*} [Group G] [Group M] [Fintype M] {φ : G →* M}
    {W H S N : Subgroup G} {n e : ℕ} {γ : G} (hγ : γ ∈ S) (hS : Stable S H) {C d m l : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) (hl : 0 ≤ l) (hd : exp (l / 2) ≤ d) (hd' : exp l ≤ m * d)
    (hJ : log (H.map φ).index ≤ n * l) (hB : CharB (φ γ) C d) (hW : W.map φ = ⊤)
    (hN : W ⊓ N ≤ H) (hH : H ≤ W) (h0 : N.relIndex φ.ker ≠ 0) (he : N.relIndex φ.ker ≤ e)
    (hfull : (H.map φ) = ⊤ → W ≤ H) :
    TopB W H S (1 - (charPar n e C m).α) (charPar n e C m).κ ((charPar n e C m).β * l) := by
  by_cases htop : H.map φ = ⊤
  · left
    rw [Subgroup.relIndex_eq_one.2 (hfull htop)]
    simpa using fixB_zero (hfull htop)
  have hd0 : 0 < d := (exp_pos _).trans_le hd
  have hidx : 0 < (H.map φ).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hidx' : (0 : ℝ) < (H.map φ).index := Nat.cast_pos.2 hidx
  have hlt : l / 2 ≤ log (H.map φ).index :=
    ((lt_log_iff_exp_lt hidx').2 (hd.trans_lt (lt_index_of_deg htop hB.2))).le
  obtain ⟨h0', -⟩ := relIndex_sat_le hN hH h0
  have hJ0 : H.relIndex W ≠ 0 := by rw [relIndex_eq_mul hW hH]; exact mul_ne_zero h0' hidx.ne'
  have hle : log (H.map φ).index ≤ log (H.relIndex W) :=
    log_le_log hidx' (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hJ0)
      (relIndex_eq_mul hW hH ▸ dvd_mul_left _ _)))
  refine .inr ⟨by change 1 / 2 * l ≤ _; linarith, fun A hA =>
    (card_le_of_charB' hγ hS hC hd0 hB hN hH h0 he A hA).trans ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hθ : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hn]; simp
  set X := exp ((1 - 1 / ((n : ℝ) + 1)) * log (H.relIndex W)) with hX
  have hX1 : 1 ≤ X := one_le_exp (mul_nonneg hθ (log_natCast_nonneg _))
  have hX2 : ((H.map φ).index : ℝ) / d ≤ m * X := by
    rw [div_le_iff₀ hd0]
    calc ((H.map φ).index : ℝ) = exp (log (H.map φ).index) := (exp_log hidx').symm
      _ ≤ exp ((1 - 1 / ((n : ℝ) + 1)) * log (H.relIndex W) + l) := by
        refine exp_le_exp.2 ?_
        have : log (H.map φ).index / (n + 1) ≤ l := by
          rw [div_le_iff₀ hn]; linarith
        have := mul_le_mul_of_nonneg_left hle hθ
        rw [sub_mul, one_mul, one_div_mul_eq_div] at this
        linarith
      _ = X * exp l := exp_add _ _
      _ ≤ X * (m * d) := by gcongr
      _ = _ := by ring
  change _ ≤ exp (log (max 1 (e * (1 + C * m))) + _)
  rw [exp_add, exp_log (one_pos.trans_le (le_max_left _ _))]
  calc (e : ℝ) * (1 + C * (H.map φ).index / d) ≤ e * (X + C * (m * X)) := by
        rw [mul_div_assoc]; gcongr
    _ = e * (1 + C * m) * X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

end

end LevelTheory
