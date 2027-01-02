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

public import SuperApproximation.PerfectMult.Linear

/-!
# The local bound at small exponents for large primes
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset Module
open Shared (Quasirandom Presents)
open StrongApprox (Keeps KeepsG fixK Fan act_mul act_one act_inv_act act_act_inv commute_act fan_heis)
open scoped commutatorElement

noncomputable section

/-- Descending a homomorphism along a surjection. -/
theorem exists_desc {Γ G M : Type} [Group Γ] [Group G] [Monoid M] {π : Γ →* G}
    (hπ : Function.Surjective π) (τ : Γ →* M) (h : ∀ g, π g = 1 → τ g = 1) :
    ∃ τ' : G →* M, ∀ g, τ' (π g) = τ g := by
  have key : ∀ a b, π a = π b → τ a = τ b := fun a b e => by
    have := h (a⁻¹ * b) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    rw [show b = a * (a⁻¹ * b) by group, map_mul, this, mul_one]
  choose l hl using hπ
  exact ⟨{ toFun := fun x => τ (l x)
           map_one' := by rw [key _ 1 (by rw [hl, map_one]), map_one]
           map_mul' := fun x y => by
             rw [← map_mul]; exact key _ _ (by rw [hl, map_mul, hl, hl]) },
    fun g => key _ _ (hl _)⟩

variable {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

/-- Every nontrivial representation killing `N` has dimension at least `m / 2`. -/
def QuasiOn (N : Subgroup Γ) (m : ℝ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (τ : Γ →* End ℂ M),
    N ≤ kerE τ → ∀ g, τ g ≠ 1 → m ≤ 2 * finrank ℂ M

theorem quasiOn_of {N : Subgroup Γ} {m : ℝ} {G : Type} [Group G] [Fintype G] {π : Γ →* G}
    (hπ : Presents (N : Set Γ) π) (hq : Quasirandom G m) : QuasiOn N m := by
  intro M _ _ _ τ hN g hg
  obtain ⟨τ', h⟩ := exists_desc hπ.1 τ fun g hg => mem_kerE.1 (hN ((hπ.2 g).1 hg))
  exact quasi_le hq τ' (g₀ := π g) (by rwa [h])

variable (τ : Γ →* End ℂ M)

/-- The commutant of `N`. -/
def cmt (N : Subgroup Γ) : Submodule ℂ (End ℂ M) where
  carrier := {T | ∀ h ∈ N, Commute T (τ h)}
  add_mem' ha hb h hh := (ha h hh).add_left (hb h hh)
  zero_mem' _ _ := Commute.zero_left _
  smul_mem' c _ hT h hh := (hT h hh).smul_left c

/-- Conjugation. -/
def conjE : Γ →* End ℂ (End ℂ M) where
  toFun g := LinearMap.mulLeft ℂ (τ g) * LinearMap.mulRight ℂ (τ g⁻¹)
  map_one' := by ext T : 1; simp
  map_mul' g h := by ext T : 1; simp [mul_assoc]

variable {τ}

theorem conjE_apply (g : Γ) (T : End ℂ M) : conjE τ g T = τ g * T * τ g⁻¹ := by
  simp [conjE, mul_assoc]

theorem inv_cmt (N : Subgroup Γ) [N.Normal] : Inv (conjE τ) (cmt τ N) := fun g T hT h hh => by
  rw [conjE_apply]
  have h1 := hT _ (Subgroup.Normal.conj_mem' inferInstance h hh g)
  have e : τ h = τ g * τ (g⁻¹ * h * g) * τ g⁻¹ := by
    rw [← map_mul, ← map_mul]; congr 1; group
  have e2 : τ g⁻¹ * τ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  change _ * _ = _ * _
  rw [e]
  calc τ g * T * τ g⁻¹ * (τ g * τ (g⁻¹ * h * g) * τ g⁻¹)
      = τ g * (T * (τ g⁻¹ * τ g) * τ (g⁻¹ * h * g)) * τ g⁻¹ := by simp only [mul_assoc]
    _ = τ g * (τ (g⁻¹ * h * g) * (τ g⁻¹ * τ g) * T) * τ g⁻¹ := by
      rw [e2, mul_one, mul_one, h1.eq]
    _ = _ := by simp only [mul_assoc]

theorem schur_top (hI : Irr τ ⊤) {T : End ℂ M} (hT : ∀ g, Commute T (τ g)) :
    ∃ c : ℂ, T = c • 1 := by
  obtain ⟨c, hc⟩ := hI.schur (T := T) fun u _ => ⟨trivial, fun g => LinearMap.congr_fun (hT g).eq u⟩
  exact ⟨c, LinearMap.ext fun u => hc u trivial⟩

theorem commute_of_scalar {T : End ℂ M} {c : ℂ} (h : T = c • 1) (S : End ℂ M) : Commute T S := by
  rw [h]; exact (Commute.one_left S).smul_left c

theorem comm_eq_one {a b : Γ} (h : Commute (τ a) (τ b)) : τ ⁅a, b⁆ = 1 := by
  rw [commutatorElement_def, map_mul, map_mul, map_mul, h.eq, mul_assoc (τ b), ← map_mul,
    mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- The local hypotheses at a large prime: `P` is a normal `p`-group modulo `N`, and the
quotient by `N` is perfect. -/
structure Shal (P N : Subgroup Γ) (p : ℕ) : Prop where
  prime : p.Prime
  normal : P.Normal
  pow : ∀ g ∈ P, ∃ k, g ^ p ^ k ∈ N
  nil : ∃ k, P.lowerCentralSeries k ≤ N
  perf : commutator Γ ⊔ N = ⊤

/-- The bound for an irreducible representation at a large prime. -/
theorem Shal.bound {P N : Subgroup Γ} {p : ℕ} {m : ℝ} (hS : Shal P N p) (hN : N ≤ kerE τ)
    (hq : QuasiOn P m) (hI : Irr τ ⊤) (hne : kerE τ ≠ ⊤) :
    m ≤ 2 * (finrank ℂ M : ℝ) ^ 2 ∨ p ≤ finrank ℂ M := by
  classical
  have := hS.normal
  let κ := sub (conjE τ) (inv_cmt (τ := τ) P)
  have hκ : P ≤ kerE κ := fun h hh => mem_kerE.2 (LinearMap.ext fun T => Subtype.ext (by
    change conjE τ h T = T
    rw [conjE_apply, ← (T.2 h hh).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]))
  by_cases hA : ∃ g, κ g ≠ 1
  · obtain ⟨g, hg⟩ := hA
    left
    refine (hq _ κ hκ g hg).trans ?_
    have := Submodule.finrank_le (cmt τ P)
    rw [finrank_linearMap, ← sq] at this
    gcongr; exact_mod_cast this
  push Not at hA
  have hsc : ∀ T ∈ cmt τ P, ∃ c : ℂ, T = c • 1 := fun T hT => schur_top hI fun g => by
    have : conjE τ g T = T := congrArg Subtype.val (LinearMap.congr_fun (hA g) ⟨T, hT⟩)
    rw [conjE_apply] at this
    change T * τ g = τ g * T
    conv_lhs => rw [← this]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hcm : ∀ z, (∀ h ∈ P, ⁅z, h⁆ ∈ kerE τ) → τ z ∈ cmt τ P := fun z hz h hh =>
    commute_act (mem_kerE.1 (hz h hh))
  have hex : ∃ j, ⁅P.lowerCentralSeries j, P⁆ ≤ kerE τ :=
    let ⟨k, hk⟩ := hS.nil; ⟨k, (Subgroup.commutator_mono (hk.trans hN) le_rfl).trans
      (Subgroup.commutator_le_left _ _)⟩
  right
  rcases hj : Nat.find hex with _ | j
  · exfalso
    have h0 := Nat.find_spec hex
    rw [hj] at h0
    have hall : ∀ T : End ℂ M, ∃ c : ℂ, T = c • 1 := fun T => hsc T fun h hh => by
      obtain ⟨c, hc⟩ := hsc _ (hcm h fun h' hh' =>
        h0 (Subgroup.commutator_mem_commutator hh hh'))
      exact (commute_of_scalar hc T).symm
    refine hne (top_le_iff.1 (hS.perf ▸ sup_le (Subgroup.commutator_le.2 fun a _ b _ => ?_) hN))
    obtain ⟨c, hc⟩ := hall (τ a)
    exact mem_kerE.2 (comm_eq_one (commute_of_scalar hc _))
  · have h1 := Nat.find_spec hex
    rw [hj] at h1
    have h2 := Nat.find_min hex (show j < Nat.find hex by omega)
    rw [Subgroup.commutator_le] at h2
    push Not at h2
    obtain ⟨x, hx, y, hy, hz⟩ := h2
    have hzN : ⁅x, y⁆ ∈ P.lowerCentralSeries (j + 1) :=
      Subgroup.commutator_mem_commutator hx hy
    obtain ⟨c, hc⟩ := hsc _ (hcm _ fun h hh => h1 (Subgroup.commutator_mem_commutator hzN hh))
    have hcen : ∀ w, τ ⁅w, ⁅x, y⁆⁆ = 1 := fun w => comm_eq_one (commute_of_scalar hc _).symm
    obtain ⟨k, hk⟩ := hS.pow _ (P.lowerCentralSeries_antitone (Nat.zero_le _) hzN)
    obtain ⟨W', hle, h0, -, hm⟩ := fan_heis (D := ⊤) (W := ⊤) (t := 0) hS.prime
      (fun _ _ _ _ => trivial) ⟨trivial, trivial, hcen x, hcen y, k,
        mem_kerE.1 (hN hk)⟩ (by rw [pow_zero, pow_one]; exact hz)
    have h3 := hm W' le_rfl
    rw [finrank_top] at h3
    have h4 := Submodule.one_le_finrank_iff.2 h0
    simp only [zero_add, pow_one] at h3
    nlinarith

theorem Irr.sub_top {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {σ : Γ →* End ℂ V} {U : Submodule ℂ V} (hU : Irr σ U) : Irr (sub σ hU.2.1) ⊤ := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU.1
  refine ⟨top_ne_bot, fun _ _ _ => trivial, fun S _ hS => ?_⟩
  rcases hU.2.2 (S.map U.subtype) (Submodule.map_subtype_le _ _) (by
    rintro g _ ⟨u, hu, rfl⟩; exact ⟨_, hS g u hu, rfl⟩) with h | h
  · left; exact Submodule.map_injective_of_injective U.subtype_injective (by rw [h, Submodule.map_bot])
  · right; exact Submodule.map_injective_of_injective U.subtype_injective
      (by rw [h, Submodule.map_subtype_top])

end

end ProductTheory.Ret
