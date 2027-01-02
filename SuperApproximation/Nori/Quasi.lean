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

public import SuperApproximation.BoundedAffine.Levi
public import SuperApproximation.Nori.Strong

/-!
# Quasirandomness of the reductions modulo large primes
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset
open SuperApproximation (gen)
open Shared (Model moduli)
open Expansion (plker places mker_normal exists_of_sup_top)
open scoped commutatorElement

noncomputable section

section Act
variable {G : Type*} [Group G] {E : Submodule ℝ (G → ℝ)}

/-- `E` is invariant under right translations. -/
def RInv (E : Submodule ℝ (G → ℝ)) : Prop := ∀ f ∈ E, ∀ s : G, (fun g => f (g * s)) ∈ E

/-- The action by right translations. -/
def ract (hE : RInv E) : G →* Module.End ℝ E where
  toFun s :=
    { toFun := fun f => ⟨fun g => f.1 (g * s), hE f.1 f.2 s⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f g; simp
  map_mul' s t := by ext f g; simp [mul_assoc]

theorem ract_apply (hE : RInv E) (s : G) (f : E) (g : G) : (ract hE s f).1 g = f.1 (g * s) := rfl

theorem ract_eq_one (hE : RInv E) (s : G) :
    ract hE s = 1 ↔ ∀ f ∈ E, ∀ g, f (g * s) = f g :=
  ⟨fun h f hf g => congrFun (congrArg Subtype.val (LinearMap.congr_fun h ⟨f, hf⟩)) g,
    fun h => LinearMap.ext fun f => Subtype.ext (funext (h f.1 f.2))⟩

/-- A central extension of exponent `c` preserves richness after taking `c`-th powers. -/
theorem RichK.central {Γ : Type} [Group Γ] {p c : ℕ} {K : Subgroup Γ} {u : Γ}
    (h : RichK p K u) (π : Γ →* G) (hc : ∀ z ∈ K, π z ∈ Subgroup.center G)
    (hz : ∀ z ∈ K, π z ^ c = 1) : Rich p (π u ^ c) := by
  refine rich_of_group (by rw [← pow_mul, mul_comm, pow_mul, ← map_pow]; exact hz _ h.1)
    fun t ht => ?_
  obtain ⟨g, hg⟩ := h.2 t ht
  refine ⟨π g, ?_⟩
  obtain ⟨z, hzdef⟩ : ∃ z, z = π ((g * u)⁻¹ * (u ^ (t ^ 2).val * g)) := ⟨_, rfl⟩
  have hcz : ∀ v, Commute v z := fun v => hzdef ▸ Subgroup.mem_center_iff.1 (hc _ hg) v
  have hz1 : z ^ c = 1 := hzdef ▸ hz _ hg
  have e : π u ^ (t ^ 2).val * π g = π g * π u * z := by
    rw [hzdef, ← map_pow, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  have e2 : π u ^ (t ^ 2).val = π g * π u * (π g)⁻¹ * z := by
    rw [mul_assoc (π g * π u), (hcz _).eq, ← mul_assoc, ← e, mul_inv_cancel_right]
  have e3 := congrArg (· ^ c) e2
  simp only [(hcz _).mul_pow, hz1, mul_one, conj_pow] at e3
  rw [← pow_mul, mul_comm c, pow_mul, e3, inv_mul_cancel_right]

/-- Central factors do not affect commutators. -/
theorem comm_mul_central {x y z w : G} (hz : z ∈ Subgroup.center G)
    (hw : w ∈ Subgroup.center G) : ⁅x * z, y * w⁆ = ⁅x, y⁆ := by
  have c1 : ∀ v, z * v = v * z := fun v => (Subgroup.mem_center_iff.1 hz v).symm
  have c2 : ∀ v, w * v = v * w := fun v => (Subgroup.mem_center_iff.1 hw v).symm
  simp only [commutatorElement_def, _root_.mul_inv_rev]
  calc x * z * (y * w) * (z⁻¹ * x⁻¹) * (w⁻¹ * y⁻¹)
      = x * (z * y) * (w * (z⁻¹ * x⁻¹ * w⁻¹)) * y⁻¹ := by simp only [mul_assoc]
    _ = x * y * (z * (z⁻¹ * x⁻¹)) * y⁻¹ := by
      rw [c1 y, c2, inv_mul_cancel_right]; simp only [mul_assoc]
    _ = x * y * x⁻¹ * y⁻¹ := by group

end Act

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- Quasirandomness of perfect central extensions of quotients of the reduction. -/
theorem RichAt.quasi [hp : Fact p.Prime] (h : RichAt M p) {G : Type} [Group G] [Fintype G]
    {π : gen Ω →* G} {N : Subgroup (gen Ω)} (hπ : Function.Surjective π)
    (hperf : commutator G = ⊤) (hN : M.ker p ≤ N) (hc : N.map π ≤ Subgroup.center G)
    (hlt : Nat.card (N.map π) < p) {E : Submodule ℝ (G → ℝ)} (hE0 : E ≠ ⊥)
    (hsum : ∀ f ∈ E, ∑ x, f x = 0) (hE : RInv E) : p - 1 ≤ 2 * Module.finrank ℝ E := by
  set c := Nat.card (N.map π) with hcdef
  have hc0 : 0 < c := Nat.card_pos
  have hz : ∀ z ∈ M.ker p, π z ^ c = 1 := fun z hz => by
    have := pow_card_eq_one' (G := N.map π) (x := ⟨π z, z, hN hz, rfl⟩)
    exact congrArg Subtype.val this
  by_contra hlt'
  obtain ⟨K, hKn, hKm⟩ : ∃ K : Subgroup (gen Ω), K.Normal ∧ ∀ g, g ∈ K ↔ ract hE (π g) = 1 :=
    ⟨kerM ((ract hE).comp π), inferInstance, fun _ => mem_kerM⟩
  have hK : K ⊔ M.ker p = ⊤ := h.covers_of_places fun e he =>
    (h.dich (h.prim_of_mem he) K).resolve_left fun hle => by
      obtain ⟨u, -, hu, hr⟩ := h.exists_rich (h.prim_of_mem he)
      have h1 : u ^ c ∈ K := (hKm _).2 (by
        by_contra hne
        rw [map_pow] at hne
        exact hlt' (((hr.central π (fun z hz => hc ⟨z, hN hz, rfl⟩) hz).map
          (ract hE)).le_finrank (Nat.cast_ne_zero.2 hp.out.ne_zero) hne))
      have h2 : u ^ c ∈ plker M p e := hle h1
      have h3 : u ^ p ∈ plker M p e :=
        Expansion.mker_le_plker M h.mod (h.prim_of_mem he).1 hr.1
      exact hu (mem_of_pow_coprime (hp.out.coprime_iff_not_dvd.2
        (Nat.not_dvd_of_pos_of_lt hc0 hlt)) h3 h2)
  have := mker_normal M h.mod
  have hcomm : commutator G ≤ kerM (ract hE) := Subgroup.commutator_le.2 fun a _ b _ => by
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    obtain ⟨a', ha', z, hz', rfl⟩ := exists_of_sup_top hK a
    obtain ⟨b', hb', w, hw', rfl⟩ := exists_of_sup_top hK b
    rw [map_mul, map_mul, comm_mul_central (hc ⟨z, hN hz', rfl⟩) (hc ⟨w, hN hw', rfl⟩),
      ← map_commutatorElement]
    have : ⁅a', b'⁆ ∈ K := Subgroup.commutator_le_self K
      (Subgroup.commutator_mem_commutator ha' hb')
    exact mem_kerM.2 ((hKm _).1 this)
  refine hE0 (eq_bot_iff.2 fun f hf => funext fun x => ?_)
  have hconst : ∀ y, f y = f 1 := fun y => by
    simpa using (ract_eq_one hE y).1 (mem_kerM.1 (hcomm (hperf ▸ Subgroup.mem_top y))) f hf 1
  have := hsum f hf
  rw [sum_congr rfl fun y _ => hconst y, sum_const, card_univ, nsmul_eq_mul] at this
  rw [hconst x]
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Quasirandomness. -/
theorem quasi : Shared.QuasiC := by
  intro q₀ d Ω M
  refine ⟨1 / 2, by norm_num, fun B => ?_⟩
  obtain ⟨p₀, H⟩ := exists_richAt M
  refine ⟨max (max p₀ B) 9, fun p hp hq hlt G _ _ π N hπ hperf hN hc hB E hE0 hsum hE => ?_⟩
  simp only [max_lt_iff] at hlt
  obtain ⟨_, h⟩ := H p hp hq hlt.1.1
  have h1 := h.quasi hπ hperf hN hc (by omega) hE0 hsum hE
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (Nat.cast_nonneg _)]
  have h2 : p ≤ Module.finrank ℝ E ^ 2 := by
    have : 9 < p := hlt.2
    generalize Module.finrank ℝ E = n at h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have : p ≤ 2 * (m + 5) + 1 := by omega
    nlinarith
  exact_mod_cast h2

end

end StrongApprox
