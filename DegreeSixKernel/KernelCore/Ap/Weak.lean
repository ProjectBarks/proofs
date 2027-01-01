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
public import DegreeSixKernel.KernelCore.Ap.Base
public import DegreeSixKernel.KernelCore.Isotropic
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Weak approximation for `SL₁(D)` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KernelCore.Ap

open DegreeSixKernel NumberField TensorProduct Module WithZero KernelCore KernelCore.Ord

noncomputable section
open scoped commutatorElement

variable {Z : Setup} {v : Place}

/-- The commutator `a b a⁻¹ b⁻¹` in `G(k)`. -/
def cmG {a b : Z.D} (ha : a ≠ 0) (hb : b ≠ 0) : Z.G :=
  mkG (a * b * a⁻¹ * b⁻¹) (by
    have h1 := nrdQ_eq_zero.not.2 ha
    have h2 := nrdQ_eq_zero.not.2 hb
    simp only [map_mul, nrdQ_inv]; field_simp)

theorem commutator_le_Gv : commutator (Z.Dv v)ˣ ≤
    ((nrdBase Z.φ (Kv v)).comp (Units.coeHom (Z.Dv v))).ker :=
  Subgroup.commutator_le.2 fun a _ b _ ↦ by
    refine (nrdBase_eq_one_iff _).2 ?_
    change nrdB ((a * b * a⁻¹ * b⁻¹ : (Z.Dv v)ˣ) : Z.Dv v) = 1
    have e : ∀ u : (Z.Dv v)ˣ, nrdB u.1 * nrdB (u⁻¹).1 = 1 := fun u ↦ by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [Units.val_mul, map_mul]
    rw [mul_right_comm (nrdB a.1), e, one_mul, e]

/-- The commutator `a b a⁻¹ b⁻¹` in `G_v`. -/
def cmL (a b : (Z.Dv v)ˣ) : Z.Gv v :=
  ⟨⁅a, b⁆, commutator_le_Gv (Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
    (Subgroup.mem_top b))⟩

theorem lval_cmL (a b : (Z.Dv v)ˣ) :
    Z.lval (cmL a b) = ((a * b * a⁻¹ * b⁻¹ : (Z.Dv v)ˣ) : Z.Dv v) := rfl

/-- Elements close to a unit are nonzero. -/
theorem ne_zero_of_near {l m : ℤ} (a : (Z.Dv v)ˣ) (ha : Dp v (-l) (a⁻¹).1) (hm : l + 1 ≤ m)
    {x : Z.D} (h : Dp v m (Z.loc v x - a.1)) : x ≠ 0 := by
  rintro rfl
  have := ha.mul h
  rw [map_zero, zero_sub, mul_neg, Units.inv_mul] at this
  exact not_dp_one (v := v) (Z := Z) ((by simpa using this.neg : Dp v _ _).mono (by omega))

/-- Continuity of the commutator. -/
theorem cm_cont (a b : (Z.Dv v)ˣ) (n : ℕ) :
    ∃ m : ℕ, ∀ (a' b' : Z.D), Dp v m (Z.loc v a' - a.1) →
      Dp v m (Z.loc v b' - b.1) → ∃ (ha' : a' ≠ 0) (hb' : b' ≠ 0),
        (cmL a b)⁻¹ * Z.toLoc v (cmG ha' hb') ∈ Ksub Z v n := by
  obtain ⟨l, hl⟩ := exists_dp_all (Z := Z) (v := v)
    ![a.1, b.1, (a⁻¹).1, (b⁻¹).1, Z.lval (cmL a b), Z.lval (cmL a b)⁻¹]
  have ha : Dp v (-l) a.1 := hl 0
  have hb : Dp v (-l) b.1 := hl 1
  have hai : Dp v (-l) (a⁻¹).1 := hl 2
  have hbi : Dp v (-l) (b⁻¹).1 := hl 3
  have hg : Dp v (-l) (Z.lval (cmL a b)) := hl 4
  have hgi : Dp v (-l) (Z.lval (cmL a b)⁻¹) := hl 5
  refine ⟨n + 6 * l + 1, fun a' b' h1 h2 ↦ ?_⟩
  push_cast at h1 h2
  have ha' := ne_zero_of_near a hai (by omega) h1
  have hb' := ne_zero_of_near b hbi (by omega) h2
  refine ⟨ha', hb', ?_⟩
  set g := Z.lval (cmL a b) with hgdef
  set A := Z.loc v a'
  set B := Z.loc v b'
  set g' := Z.loc v (val (cmG ha' hb')) with hg'
  have hA : Dp v (-l) A := by simpa using (h1.mono (by omega)).add ha
  have hB : Dp v (-l) B := by simpa using (h2.mono (by omega)).add hb
  have e : g * (b.1 * a.1) = a.1 * b.1 :=
    congrArg Units.val (show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group)
  have e' : g' * (B * A) = A * B := by
    simp only [hg', A, B, ← map_mul, cmG, val_mkG]
    congr 1; simp [mul_assoc, ha', hb']
  have dAB : Dp v (n + 5 * l + 1) (A * B - a.1 * b.1) := by
    rw [show A * B - a.1 * b.1 = (A - a.1) * B + a.1 * (B - b.1) by noncomm_ring]
    exact ((h1.mul hB).mono (by omega)).add ((ha.mul h2).mono (by omega))
  have dBA : Dp v (n + 5 * l + 1) (B * A - b.1 * a.1) := by
    rw [show B * A - b.1 * a.1 = (B - b.1) * A + b.1 * (A - a.1) by noncomm_ring]
    exact ((h2.mul hA).mono (by omega)).add ((hb.mul h1).mono (by omega))
  have d1 : Dp v (n + 4 * l + 1) ((g' - g) * (B * A)) := by
    rw [sub_mul, e', show A * B - g * (B * A) = (A * B - a.1 * b.1) - g * (B * A - b.1 * a.1) by
      rw [mul_sub, e]; abel]
    exact (dAB.mono (by omega)).sub ((hg.mul dBA).mono (by omega))
  set c : Z.Dv v := (a⁻¹).1 * (b⁻¹).1 with hc
  have hc1 : c * (b.1 * a.1) = 1 :=
    congrArg Units.val (show a⁻¹ * b⁻¹ * (b * a) = 1 by group)
  have hcd : Dp v (-l + -l) c := hai.mul hbi
  set d : Z.Dv v := Z.loc v (a'⁻¹ * b'⁻¹) with hd
  have hd1 : B * A * d = 1 := by
    simp only [A, B, hd, ← map_mul]
    rw [show b' * a' * (a'⁻¹ * b'⁻¹) = 1 by simp [mul_assoc, ha', hb'], map_one]
  have hdc : Dp v 0 (d * (b.1 * a.1)) := by
    refine dp_inv_of_near (x := c * (B * A)) ?_ ?_
    · rw [← hc1, ← mul_sub]; exact (hcd.mul dBA).mono (by omega)
    · rw [mul_assoc, ← mul_assoc (B * A), hd1, one_mul, hc1]
  have hdd : Dp v (-l + -l) d := by
    have := hdc.mul hcd
    rwa [mul_assoc, show b.1 * a.1 * c = 1 from
      congrArg Units.val (show b * a * (a⁻¹ * b⁻¹) = 1 by group), mul_one, zero_add] at this
  have d2 : Dp v (n + l) (g' - g) := by
    have := d1.mul hdd
    rw [mul_assoc, hd1, mul_one] at this
    exact this.mono (by omega)
  change Dp v n _
  rw [lval_mul, ← lval_inv_mul (cmL a b), ← mul_sub]
  exact (hgi.mul d2).mono (by omega)

/-- The closure of `G(k)` in `∏_{v ∈ T} G_v`. -/
def wcl (Z : Setup) (T : Finset Place) : Subgroup (∀ v, Z.Gv v) where
  carrier := {x | ∀ n, ∃ r : Z.G, (sys Z).Close T n x r}
  one_mem' n := ⟨1, fun v _ ↦ by simp⟩
  mul_mem' {x y} hx hy n := by
    obtain ⟨n', hn'⟩ := Sys.exists_conj (X := sys Z) T y n
    obtain ⟨r, hrx⟩ := hx n'
    obtain ⟨s, hsy⟩ := hy n
    refine ⟨r * s, fun v hv ↦ ?_⟩
    have := mul_mem (hn' v hv _ (hrx v hv)) (hsy v hv)
    convert this using 1
    simp [mul_assoc]
  inv_mem' {x} hx n := by
    obtain ⟨n', hn'⟩ := Sys.exists_conj (X := sys Z) T x⁻¹ n
    obtain ⟨r, hrx⟩ := hx n'
    refine ⟨r⁻¹, fun v hv ↦ ?_⟩
    have := hn' v hv _ (inv_mem (hrx v hv))
    convert this using 1
    simp [mul_assoc]

theorem cmL_one : cmL (1 : (Z.Dv v)ˣ) 1 = 1 := lval_inj (by simp [lval_cmL])

open Classical in
theorem cmL_mem_wcl (T : Finset Place) (v : Place) (a b : (Z.Dv v)ˣ) :
    Pi.mulSingle v (cmL a b) ∈ wcl Z T := by
  intro n
  let A : ∀ w, (Z.Dv w)ˣ := Pi.mulSingle v a
  let B : ∀ w, (Z.Dv w)ˣ := Pi.mulSingle v b
  have hE : ∀ w, (Pi.mulSingle v (cmL a b) : ∀ w, Z.Gv w) w = cmL (A w) (B w) := fun w ↦ by
    by_cases h : w = v
    · subst h; simp [A, B]
    · simp [A, B, h, cmL_one]
  choose m hm using fun w ↦ cm_cont (A w) (B w) n
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ insert v T, m w ≤ N :=
    ⟨_, fun w hw ↦ Finset.le_sup (f := m) hw⟩
  obtain ⟨x, hx⟩ := exists_approx_k (insert v T) (fun w ↦ (A w).1) N
  obtain ⟨y, hy⟩ := exists_approx_k (insert v T) (fun w ↦ (B w).1) N
  have key : ∀ w ∈ insert v T, ∃ (hx0 : x ≠ 0) (hy0 : y ≠ 0),
      (cmL (A w) (B w))⁻¹ * Z.toLoc w (cmG hx0 hy0) ∈ Ksub Z w n := fun w hw ↦
    hm w x y (dp_swap ((hx w hw).mono (Int.ofNat_le.2 (hN w hw))))
      (dp_swap ((hy w hw).mono (Int.ofNat_le.2 (hN w hw))))
  obtain ⟨hx0, hy0, -⟩ := key v (Finset.mem_insert_self v T)
  refine ⟨cmG hx0 hy0, fun w hw ↦ ?_⟩
  rw [hE]
  obtain ⟨_, _, h⟩ := key w (Finset.mem_insert_of_mem hw)
  exact h

/-- A subgroup of `G_v` containing all commutators of units is everything. -/
theorem eq_top_of_cmL (hS : LocalSK Z) (H : Subgroup (Z.Gv v)) (hH : ∀ a b, cmL a b ∈ H) :
    H = ⊤ := by
  have : commutator (Z.Dv v)ˣ ≤ H.map (Subgroup.subtype _) :=
    Subgroup.commutator_le.2 fun a _ b _ ↦ ⟨cmL a b, hH a b, rfl⟩
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨h, hh, e⟩ := this (hS v g)
  rwa [← Subtype.ext e]

open Classical in
/-- **Weak approximation.** -/
theorem weak (hS : LocalSK Z) : (sys Z).Weak := by
  intro T g n
  have key : ∀ W : Finset Place, (fun v ↦ if v ∈ W then g v else 1) ∈ wcl Z T := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact one_mem (wcl Z T)
    | insert v W hvW ih =>
      have := eq_top_of_cmL hS ((wcl Z T).comap (MonoidHom.mulSingle Z.Gv v)) (cmL_mem_wcl T v)
      have hv : Pi.mulSingle v (g v) ∈ wcl Z T :=
        (this ▸ Subgroup.mem_top (g v) : g v ∈ (wcl Z T).comap (MonoidHom.mulSingle Z.Gv v))
      convert mul_mem hv ih using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvW]
      · simp [hw]
  obtain ⟨r, hr⟩ := key T n
  exact ⟨r, fun v hv ↦ by simpa [hv] using hr v hv⟩

end

end KernelCore.Ap
end
