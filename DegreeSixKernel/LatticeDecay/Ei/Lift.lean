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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Loc
public import DegreeSixKernel.LatticeDecay.Ei.Ext
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The class group of the centralizer and Lemma 5. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
open Classical

variable {Z : Setup} {I : Invol Z} {v : Place}

/-- `c` as a unit, `1` for `c = 0`. -/
def toU {K : Type} [Field K] (c : K) : Kˣ := if h : c = 0 then 1 else Units.mk0 c h

section U
variable {K : Type} [Field K] {c d : K}
@[simp] theorem val_toU (h : c ≠ 0) : (toU c : K) = c := by rw [toU, dif_neg h]; rfl
@[simp] theorem toU_one : toU (1 : K) = 1 := Units.ext (val_toU one_ne_zero)
theorem toU_mul (h : c ≠ 0) (h' : d ≠ 0) : toU (c * d) = toU c * toU d :=
  Units.ext (by rw [Units.val_mul, val_toU h, val_toU h', val_toU (mul_ne_zero h h')])
@[simp] theorem toU_val (u : Kˣ) : toU (u : K) = u := Units.ext (val_toU u.ne_zero)
end U

theorem finite_not_ua {x : Z.D} (hx : x ≠ 0) : {v : Place | ¬ UA v x}.Finite :=
  ((finite_not_dp x).union (finite_not_dp x⁻¹)).subset fun v hv ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv ⟨hx, h⟩

/-- The group of deep elements. -/
def nrG (K : Type) [Field K] [NumberField K] (m k : ℕ) : Subgroup Kˣ where
  carrier := {c | Nr m (k + 1) (c : K)}
  one_mem' := nr_one
  mul_mem' := by
    intro a b ha hb
    change Nr m (k + 1) ((a * b : Kˣ) : K); rw [Units.val_mul]; exact Nr.mul ha hb
  inv_mem' := by
    intro a ha
    change Nr m (k + 1) ((a⁻¹ : Kˣ) : K); rw [Units.val_inv_eq_inv_val]
    exact Nr.inv ha k.succ_ne_zero

/-- The group of units at `v`. -/
def unG (K : Type) [Field K] [NumberField K] (v : Place) : Subgroup Kˣ where
  carrier := {c | Un1 v (c : K)}
  one_mem' := un1_one
  mul_mem' := by
    intro a b ha hb
    change Un1 v ((a * b : Kˣ) : K); rw [Units.val_mul]; exact Un1.mul ha hb
  inv_mem' := by
    intro a ha
    change Un1 v ((a⁻¹ : Kˣ) : K); rw [Units.val_inv_eq_inv_val]; exact Un1.inv ha

namespace Cen
variable (E : Cen I)

/-- The reduced norm as a homomorphism on units. -/
def Nu : E.Aˣ →* E.Fˣ := Units.map E.N

/-- The reduced norm in `Fˣ`. -/
def nu (x : E.A) : E.Fˣ := toU (E.N x)

variable {E} in
@[simp] theorem val_nu {x : E.A} (hx : x ≠ 0) : (E.nu x : E.F) = E.N x := val_toU (E.N_ne hx)

@[simp] theorem nu_one : E.nu 1 = 1 := by rw [nu, map_one, toU_one]

variable {E} in
theorem nu_mul {x y : E.A} (hx : x ≠ 0) (hy : y ≠ 0) : E.nu (x * y) = E.nu x * E.nu y := by
  rw [nu, map_mul, toU_mul (E.N_ne hx) (E.N_ne hy)]; rfl

variable {E} in
theorem nu_inv {x : E.A} (hx : x ≠ 0) : E.nu x⁻¹ = (E.nu x)⁻¹ :=
  Units.ext (by rw [val_nu (inv_ne_zero hx), Units.val_inv_eq_inv_val, val_nu hx, N_inv])

variable {E} in
theorem nu_mem {x : E.A} (hx : x ≠ 0) : E.nu x ∈ E.Nu.range :=
  ⟨Units.mk0 x hx, Units.ext (val_nu hx).symm⟩

theorem mem_range_Nu {c : E.Fˣ} : c ∈ E.Nu.range ↔ ∃ x, x ≠ 0 ∧ E.nu x = c :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.ne_zero, Units.ext (by rw [val_nu x.ne_zero, ← hx]; rfl)⟩,
    fun ⟨_, hx, e⟩ ↦ e ▸ nu_mem hx⟩

theorem exists_of_mem_Nu {c : E.Fˣ} (h : c ∈ E.Nu.range) : ∃ x, x ≠ 0 ∧ E.N x = c :=
  let ⟨x, hx, e⟩ := E.mem_range_Nu.1 h; ⟨x, hx, by rw [← val_nu hx, e]⟩

/-- `u` lies in `U_v`. -/
def InA (V : Finset Place) (k : ℕ) (v : Place) (u : E.A) : Prop :=
  UA v (E.ι u) ∧ (v ∈ V → GD v k (E.ι u - 1))

variable {E} {V : Finset Place} {k : ℕ} {u w : E.A}

theorem InA.ne (h : E.InA V k v u) : u ≠ 0 := fun e ↦ h.1.1 (by rw [e, map_zero])

theorem inA_one : E.InA V k v 1 := by
  rw [InA, map_one, sub_self]; exact ⟨ua_one, fun _ ↦ gd_zero _⟩

theorem InA.mul (h : E.InA V k v u) (h' : E.InA V k v w) : E.InA V k v (u * w) := by
  rw [InA, map_mul]; exact ⟨h.1.mul h'.1, fun hv ↦ gd_sub_one_mul h.1.2.1 (h.2 hv) (h'.2 hv)⟩

theorem InA.inv (h : E.InA V k v u) : E.InA V k v u⁻¹ := by
  rw [InA, map_inv₀]; exact ⟨h.1.inv, fun hv ↦ gd_sub_one_inv h.1 (h.2 hv)⟩

theorem inA_of_gd (h : GD v (k + 1 : ℕ) (E.ι u - 1)) : E.InA V k v u :=
  ⟨ua_of_gd h, fun _ ↦ h.mono (by omega)⟩

theorem InA.inU (h : E.InA V k v u) : InU I V k v (E.ι u) := ⟨E.unC h.ne, h.1.2.1, h.1.2.2, h.2⟩

variable (E)

/-- The norms of `U_v`. -/
def WG (V : Finset Place) (k : ℕ) (v : Place) : Subgroup E.Fˣ where
  carrier := {c | ∃ u, E.InA V k v u ∧ E.nu u = c}
  one_mem' := ⟨1, inA_one, E.nu_one⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩; exact ⟨u * w, hu.mul hw, nu_mul hu.ne hw.ne⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨u⁻¹, hu.inv, nu_inv hu.ne⟩

/-- The class group data. -/
def cg (V : Finset Place) (k : ℕ) : CG Place E.Fˣ where
  V := V
  Gm := E.Nu.range
  W v := if v ∈ V then E.WG V k v else unG E.F v
  le v hv := by
    rw [if_pos hv]; rintro _ ⟨u, hu, rfl⟩; exact nu_mem hu.ne

variable {E} {c : E.Fˣ}

theorem mem_W_in (hv : v ∈ V) : c ∈ (E.cg V k).W v ↔ ∃ u, E.InA V k v u ∧ E.nu u = c := by
  simp only [cg, if_pos hv]; rfl

theorem mem_W_out (hv : v ∉ V) : c ∈ (E.cg V k).W v ↔ Un1 v (c : E.F) := by
  simp only [cg, if_neg hv]; rfl

theorem InA.mem (h : E.InA V k v u) : E.nu u ∈ (E.cg V k).W v := by
  by_cases hv : v ∈ V
  · exact (mem_W_in hv).2 ⟨u, h, rfl⟩
  · rw [mem_W_out hv, val_nu h.ne]; exact E.un1_N h.1

theorem ok_nu {x : E.A} (hx : x ≠ 0) : (E.cg V k).Ok v (E.nu x) := fun _ ↦ nu_mem hx

theorem fin_W (c : E.Fˣ) : {v | c ∉ (E.cg V k).W v}.Finite :=
  (V.finite_toSet.union (finite_not_un1 c.ne_zero)).subset fun v hv ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at h
    exact hv ((mem_W_out h.1).2 h.2)

theorem ad_nu {x : Place → E.A} (hx : ∀ v, x v ≠ 0) (hf : {v | x v ≠ 1}.Finite) :
    (E.cg V k).Ad fun v ↦ E.nu (x v) :=
  ⟨hf.subset fun v hv e ↦ hv (by simp [e]), fun v ↦ ok_nu (hx v)⟩

namespace Base
variable (B : E.Base) (hB : B.S.V ⊆ V)
include hB

theorem exists_inA {x : E.A} (hx : x ≠ 0) (h : E.nu x ∈ (E.cg V k).W v) :
    ∃ z, E.InA V k v z ∧ E.N z = E.N x := by
  by_cases hv : v ∈ V
  · obtain ⟨z, hz, e⟩ := (mem_W_in hv).1 h
    exact ⟨z, hz, by rw [← val_nu hz.ne, e, val_nu hx]⟩
  · rw [mem_W_out hv, val_nu hx] at h
    obtain ⟨z, hz, e⟩ := B.exists_unit (fun h' ↦ hv (hB h')) hx h
    exact ⟨z, ⟨hz, fun h' ↦ absurd h' hv⟩, e⟩

/-- **Lemma 5.** -/
theorem lift {x : Place → E.A} (hx : ∀ v, x v ≠ 0) (hf : {v | x v ≠ 1}.Finite)
    (h : (E.cg V k).tot (fun v ↦ E.nu (x v)) = 1) :
    ∃ ξ : E.A, ξ ≠ 0 ∧ ∀ v, E.InA V k v (ξ⁻¹ * x v) := by
  obtain ⟨g, hg, hW⟩ := (CG.tot_eq_one (ad_nu hx hf)).1 h
  obtain ⟨ξ, hξ, rfl⟩ := E.mem_range_Nu.1 hg
  have hy : ∀ v, ξ⁻¹ * x v ≠ 0 := fun v ↦ mul_ne_zero (inv_ne_zero hξ) (hx v)
  let T := V ∪ hf.toFinset ∪ (finite_not_ua (E.ι_ne hξ)).toFinset
  have hT : ∀ v ∉ T, v ∉ V ∧ x v = 1 ∧ UA v (E.ι ξ) := fun v hv ↦ by
    simpa [T, and_assoc] using hv
  have hz : ∀ v, ∃ z, E.InA V k v z ∧ E.N z = E.N (ξ⁻¹ * x v) ∧ (v ∉ T → z = ξ⁻¹ * x v) :=
    fun v ↦ by
      by_cases hv : v ∈ T
      · obtain ⟨z, hz, e⟩ := B.exists_inA hB (hy v) (by
          rw [nu_mul (inv_ne_zero hξ) (hx v), nu_inv hξ]; exact hW v)
        exact ⟨z, hz, e, fun h' ↦ absurd hv h'⟩
      · obtain ⟨h1, h2, h3⟩ := hT v hv
        exact ⟨_, ⟨by rw [h2, mul_one, map_inv₀]; exact h3.inv, fun h' ↦ absurd h' h1⟩, rfl,
          fun _ ↦ rfl⟩
  choose z hz hzN hzT using hz
  let t : Place → E.SL := fun v ↦ E.mkS (ξ⁻¹ * x v * (z v)⁻¹) (by
    rw [map_mul, N_inv, hzN, mul_inv_cancel₀ (E.N_ne (hy v))])
  obtain ⟨a, ha, ha'⟩ := E.strong T t (k + 1)
  refine ⟨ξ * E.av a, mul_ne_zero hξ (av_ne a), fun v ↦ ?_⟩
  have e : (ξ * E.av a)⁻¹ * x v = E.av ((t v)⁻¹ * a)⁻¹ * z v := by
    simp only [t, av_inv, av_mul, av_mkS, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel_right₀ (hz v).ne]
  rw [e]
  refine InA.mul ?_ (hz v)
  by_cases hv : v ∈ T
  · have := (E.mem_K).1 (inv_mem (ha v hv))
    rw [vc, map_sub, map_one] at this
    exact inA_of_gd this
  · have h0 := inv_mem (ha' v hv)
    have ht : t v = 1 := sl_ext (by
      simp only [t, av_mkS, av_one, hzT v hv, mul_inv_cancel₀ (hy v)])
    rw [ht, inv_one, one_mul]
    refine ⟨⟨E.ι_ne (av_ne _), (E.mem_K0).1 h0, ?_⟩, fun h' ↦ absurd h' (hT v hv).1⟩
    rw [← map_inv₀, ← av_inv, inv_inv]; exact (E.mem_K0).1 (ha' v hv)

/-- Deep norms at a single place of `V`. -/
theorem exists_deep1 (k : ℕ) : ∃ k' : ℕ, ∀ v ∈ V, ∀ c : E.Fˣ, c ∈ E.Nu.range →
    c ∈ nrG E.F (modV {v}) k' → c ∈ (E.cg V k).W v := by
  obtain ⟨k', hk⟩ := B.deep_of hB k
  refine ⟨k', fun v hv c hc hn ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := E.mem_range_Nu.1 hc
  have hn : Nr (modV {v}) (k' + 1) (E.N x) := by rw [← val_nu hx]; exact hn
  obtain ⟨y, hy0, hy⟩ := E.exists_approxN V (fun w ↦ if w = v then 1 else x)
    (fun w _ ↦ by split_ifs <;> simp [hx]) (k + k')
  have hyv := hy v hv
  simp only [↓reduceIte, inv_one, one_mul, map_one, div_one] at hyv
  obtain ⟨z, hz, hz'⟩ := hk (E.N (y⁻¹ * x)) (sm_of_each fun w hw ↦ by
    change Nr _ _ _
    rw [map_mul, N_inv, ← div_eq_inv_mul]
    by_cases e : w = v
    · subst e; exact hn.div (hyv.2.mono (by omega)) k'.succ_ne_zero
    · have := (hy w hw).2
      rw [if_neg e] at this
      rw [← inv_div]; exact (this.inv (by omega)).mono (by omega))
  have hz1 := hz' v hv
  rw [map_sub, map_one] at hz1 hyv
  refine (mem_W_in hv).2 ⟨y * z, (inA_of_gd (hyv.1.mono (by omega))).mul (inA_of_gd hz1), ?_⟩
  rw [nu, nu, map_mul, hz, map_mul, N_inv, mul_inv_cancel_left₀ (E.N_ne hy0)]

theorem mem_Nu_of_deep (k : ℕ) : ∃ k' : ℕ, ∀ c : E.Fˣ, c ∈ nrG E.F (modV V) k' →
    c ∈ E.Nu.range ∧ ∀ v ∈ V, c ∈ (E.cg V k).W v := by
  obtain ⟨k', hk⟩ := B.deep_of hB k
  refine ⟨k', fun c hc ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := hk c hc
  have hz0 : z ≠ 0 := E.ne_of_N (hz ▸ c.ne_zero)
  have e : E.nu z = c := Units.ext (by rw [val_nu hz0, hz])
  subst e
  refine ⟨nu_mem hz0, fun v hv ↦ InA.mem (inA_of_gd ?_)⟩
  have := hz' v hv
  rwa [map_sub, map_one] at this

end Base
end Cen

end

end LatticeDecay.Ei
end
