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

public import CubicKernel.Base
public import CubicKernel.Group.GroupApi
public import CubicKernel.Group.Abs.Reduce
public import CubicKernel.Group.SL3

@[expose] public section

/-!
# Passage from `S = ∅` to every admissible `S`
-/

set_option linter.unusedSectionVars false

namespace CubicKernel.Layers

open CubicKernel.Defs CubicKernel.Core TensorProduct Filter Topology
open Abs

noncomputable section

variable {Z : Setup} {S : Finset Place}

/-! ## Components of `G(A_S)` -/

/-- Evaluation as an algebra map. -/
def evA (v : Out S) : Adeles S →ₐ[ℚ] Kv v.1 := { ev v with commutes' := fun _ => rfl }

variable (Z) in
/-- The component at `v` of an element of `A_S ⊗ D`. -/
def cmp (v : Out S) : DA Z.D S →ₐ[ℚ] Z.Dv v.1 :=
  Algebra.TensorProduct.map (evA v) (AlgHom.id ℚ Z.D)

theorem lco_cmp (v : Out S) (x : DA Z.D S) (i) :
    lco Z v.1 (cmp Z v x) i = ev v ((fr Z).co S x i) := by
  change _ = ev v ((fr Z).lc (Adeles S) x i)
  induction x using TensorProduct.inductionOn with
  | tmul a d =>
    rw [Frame.lc_tmul]
    change (fr Z).lc _ (ev v a ⊗ₜ d) i = _
    rw [Frame.lc_tmul, map_mul, ev_algebraMap]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem cmp_inc (v : Out S) (x : Z.D) : cmp Z v (inc S x) = Z.loc v.1 x := rfl

theorem mem_nOhat_iff_cmp {n : ℕ} (hn : n ≠ 0) {x : DA Z.D S} :
    x ∈ (fr Z).nOhat S n ↔ ∀ v : Out S, Z.InOv v.1 (n.factorization v.1.prime) (cmp Z v x) := by
  simp only [inOv_iff, vdeep_iff (valued_of_factorization _ hn), lco_cmp, Frame.nOhat,
    Set.mem_ofPred_eq, nZhat_eq_preimage hn, Set.mem_preimage, mem_Zhat, map_mul,
    ev_algebraMap, map_inv₀, map_natCast]
  refine ⟨fun h v i => ?_, fun h i v => ?_⟩
  · simpa using h i v
  · simpa using h v i

theorem mem_Ohat_iff_cmp {x : DA Z.D S} :
    x ∈ (fr Z).Ohat S ↔ ∀ v : Out S, Z.InOv v.1 0 (cmp Z v x) := by
  simp only [inOv_iff, lco_cmp, Frame.mem_Ohat, mem_Zhat, Nat.cast_zero, vdeep_zero]
  exact forall_comm

theorem finite_not_inOv_cmp (x : DA Z.D S) :
    {v : Out S | ¬ Z.InOv v.1 0 (cmp Z v x)}.Finite := by
  have : ∀ᶠ v : Out S in cofinite, ∀ i, ev v ((fr Z).co S x i) ∈ Ov v.1 :=
    eventually_all.2 fun i => eventually_ev_mem _
  refine Set.Finite.subset this fun v hv h => ?_
  exact hv (inOv_iff.2 fun i => by rw [lco_cmp, Nat.cast_zero, vdeep_zero]; exact h i)

/-- The component at `v` of an element of `G(A_S)`. -/
def gcmp (v : Out S) : GA Z.φ S →* Z.Gv v.1 :=
  ((Units.map (cmp Z v).toMonoidHom).comp (GA Z.φ S).subtype).codRestrict _ fun a => by
    have := isCubic Z
    have h : CubicKernel.Arith.nrdB (aval a) = 1 := (CubicKernel.Arith.nrdBase_eq_one_iff Z.φ _).1 a.2
    refine (CubicKernel.Arith.nrdBase_eq_one_iff Z.φ _).2 ?_
    change CubicKernel.Arith.nrdB (cmp Z v (aval a)) = 1
    rw [cmp, CubicKernel.Arith.nrdB_map, h, map_one]

theorem lval_gcmp (v : Out S) (a : GA Z.φ S) : Z.lval (gcmp v a) = cmp Z v (aval a) := rfl

theorem gcmp_toGA (v : Out S) (g : Z.G) : gcmp v (toGA Z.φ S g) = Z.toLoc v.1 g := rfl

theorem inKn_gcmp_iff {n : ℕ} (hn : n ≠ 0) {a : GA Z.φ S} :
    aval a - 1 ∈ (fr Z).nOhat S n ↔ ∀ v : Out S, Z.InKn v.1 n (gcmp v a) := by
  rw [mem_nOhat_iff_cmp hn]
  simp only [Setup.InKn, Setup.InK, lval_gcmp, map_sub, map_one]

theorem mem_Kn_iff_gcmp (hO : OrderApi Z) {n : ℕ} (hn : n ≠ 0) {a : GA Z.φ S} :
    a ∈ Kn Z.φ Z.maxO.1 S n ↔ ∀ v : Out S, Z.InKn v.1 n (gcmp v a) := by
  rw [mem_Kn, inKn_gcmp_iff hn, and_iff_right_iff_imp, mem_Kc, mem_Ohat_iff_cmp,
    mem_Ohat_iff_cmp]
  intro h
  refine ⟨fun v => inK_zero_iff.1 (hO.anti _ _ _ _ (Nat.zero_le _) (h v)), fun v => ?_⟩
  have : gcmp v a⁻¹ ∈ Kloc hO v.1 0 := by
    rw [map_inv]
    exact inv_mem (mem_Kloc.2 (hO.anti _ _ _ _ (Nat.zero_le _) (h v)))
  exact inK_zero_iff.1 (mem_Kloc.1 this)

/-! ## Density -/

theorem denseRange_toGA (hO : OrderApi Z) (hs : StrongApprox Z) :
    DenseRange (toGA Z.φ S) := by
  classical
  intro a
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [← map_mul_left_nhds_one a, mem_map] at hU
  obtain ⟨n, hn, hsub⟩ := exists_Kn_subset (φ := Z.φ) (hO := Z.maxO.1) hU
  let f : ∀ v, Z.Gv v := fun v => if h : v ∈ S then 1 else gcmp ⟨v, h⟩ a
  have hf : ∀ v : Out S, f v.1 = gcmp v a := fun v => dite_eq_right v.2
  let T : Finset Place := (finite_not_inOv_cmp (aval a)).toFinset.image Subtype.val ∪ placesOf n
  obtain ⟨g, h1, h2⟩ := hs T f n hn
  have hg : a⁻¹ * toGA Z.φ S g ∈ Kn Z.φ Z.maxO.1 S n := by
    refine (mem_Kn_iff_gcmp hO hn).2 fun v => ?_
    rw [map_mul, map_inv, gcmp_toGA]
    by_cases hv : v.1 ∈ T
    · have := h1 v.1 hv; rwa [hf] at this
    · have h3 := not_or.1 (mt Finset.mem_union.2 hv)
      have ha : gcmp v a ∈ Kloc hO v.1 0 := mem_Kloc.2 (inK_zero_iff.2 (by_contra fun h =>
        h3.1 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 h))))
      rw [Setup.InKn, Nat.factorization_eq_zero_of_not_dvd (mt (mem_placesOf hn).2 h3.2)]
      exact mem_Kloc.1 (mul_mem (inv_mem ha) (mem_Kloc.2 (h2 v.1 hv)))

  exact ⟨_, by simpa using hsub hg, g, rfl⟩

/-! ## The congruence subgroup property for `Γ_S` -/

theorem inOS_iff_inOv (x : Z.D) : InOS Z.O S x ↔ ∀ v : Out S, Z.InOv v.1 0 (Z.loc v.1 x) := by
  rw [← (fr Z).inc_mem_Ohat, mem_Ohat_iff_cmp]; rfl

theorem inNOS_iff_inOv {n : ℕ} (hn : n ≠ 0) (x : Z.D) : InNOS Z.O S n x ↔
    ∀ v : Out S, Z.InOv v.1 (n.factorization v.1.prime) (Z.loc v.1 x) := by
  rw [← (fr Z).inc_mem_nOhat hn, mem_nOhat_iff_cmp hn]; rfl

theorem arith_eq (hO : OrderApi Z) :
    arith Z.φ Z.maxO.1 S = (sys Z hO).gamW S (sys Z hO).one := by
  ext g
  rw [mem_arith, inOS_iff_inOv, inOS_iff_inOv, Sys.mem_gamW]
  constructor
  · exact fun h v hv => mem_sysK1.2 (inK_zero_iff.2 (h.1 ⟨v, hv⟩))
  · intro h
    refine ⟨fun v => inK_zero_iff.1 (mem_sysK1.1 (h v.1 v.2)), fun v => ?_⟩
    have := inv_mem (h v.1 v.2)
    rw [← map_inv] at this
    exact inK_zero_iff.1 (mem_sysK1.1 this)

theorem noFiniteIndex_Gv (hO : OrderApi Z) {v : Place} (hv : ¬ Z.Ram v) :
    NoFiniteIndex (Z.Gv v) := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective
  obtain ⟨M⟩ := hO.model v hv
  have h : NoFiniteIndex (SL3 (Kv v)) := fun H _ => eq_top_of_finiteIndex H
  exact h.of_surjective M.e.symm.toMonoidHom M.e.symm.surjective

theorem csp_of_csp (hO : OrderApi Z) (hs : StrongApprox Z) (hc : Z.CSP)
    (hS : ∀ v ∈ S, ¬ Ramifies Z.D v) : CSP Z.φ Z.maxO.1 S := by
  intro H hH
  have h := Sys.cspW_of_csp (approx_sys (hO := hO) hs) (csp_iff.2 hc) (S : Set Place)
    fun v hv => noFiniteIndex_Gv hO (hS v hv)
  obtain ⟨n, hn⟩ := transport_csp (arith_eq hO).symm
    (fun n g => g ∈ (sys Z hO).gamW S n) h H hH
  refine ⟨n.1, n.2, fun g hg => hn g fun v hv => mem_sysK.2 ?_⟩
  have := (inNOS_iff_inOv (Z := Z) (S := S) n.2 _).1 (mem_cong.1 hg) ⟨v, hv⟩
  rwa [map_sub, map_one] at this

/-- The statements of the main theorem for every admissible `S`. -/
theorem bridge : Contract.Bridge := fun _ ⟨hO, hs, _⟩ hc S hS =>
  ⟨inducesArithmeticTopology, surjective_theta (denseRange_toGA hO hs),
    kernel_eq_bot (csp_of_csp hO hs hc hS)⟩

end

end CubicKernel.Layers
