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
public import DegreeSixKernel.KernelCore.GroupApi
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The adelic groups of the challenge -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open DegreeSixKernel TensorProduct KernelCore.Gr KernelCore.Gr.Abs

variable {Z : Setup} {S : Finset Place}

/-! ## Components of `G(A_S)` -/

/-- Evaluation as an algebra map. -/
def evA (v : Out S) : Adeles S →ₐ[ℚ] Kv v.1 := { ev v with commutes' := fun _ => rfl }

/-- The component at `v` of an element of `A_S ⊗ D`. -/
def cmp (v : Out S) : DA Z.D S →ₐ[ℚ] Z.Dv v.1 :=
  Algebra.TensorProduct.map (evA v) (AlgHom.id ℚ Z.D)

theorem lco_cmp (v : Out S) (x : DA Z.D S) (i) :
    lco Z v.1 (cmp v x) i = ev v ((fr Z).co S x i) := by
  change _ = ev v ((fr Z).lc (Adeles S) x i)
  induction x using TensorProduct.inductionOn with
  | tmul a d =>
    rw [Frame.lc_tmul]
    change (fr Z).lc _ (ev v a ⊗ₜ d) i = _
    rw [Frame.lc_tmul, map_mul, ev_algebraMap]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem cmp_inc (v : Out S) (x : Z.D) : cmp v (inc S x) = Z.loc v.1 x := rfl

theorem mem_nOhat_iff_cmp {n : ℕ} (hn : n ≠ 0) {x : DA Z.D S} :
    x ∈ (fr Z).nOhat S n ↔ ∀ v : Out S, Z.InOv v.1 (n.factorization v.1.prime) (cmp v x) := by
  simp only [inOv_iff, vdeep_iff (valued_of_factorization _ hn), lco_cmp, Frame.nOhat,
    Set.mem_ofPred_eq, nZhat_eq_preimage hn, Set.mem_preimage, mem_Zhat, map_mul,
    ev_algebraMap, map_inv₀, map_natCast]
  refine ⟨fun h v i => ?_, fun h i v => ?_⟩
  · simpa using h i v
  · simpa using h v i

theorem mem_Ohat_iff_cmp {x : DA Z.D S} :
    x ∈ (fr Z).Ohat S ↔ ∀ v : Out S, Z.InOv v.1 0 (cmp v x) := by
  simp only [inOv_iff, lco_cmp, Frame.mem_Ohat, mem_Zhat, Nat.cast_zero, vdeep_zero]
  exact forall_comm

theorem finite_not_inOv_cmp (x : DA Z.D S) :
    {v : Out S | ¬ Z.InOv v.1 0 (cmp v x)}.Finite := by
  have : ∀ᶠ v : Out S in cofinite, ∀ i, ev v ((fr Z).co S x i) ∈ Ov v.1 :=
    eventually_all.2 fun i => eventually_ev_mem _
  refine Set.Finite.subset this fun v hv h => ?_
  exact hv (inOv_iff.2 fun i => by rw [lco_cmp, Nat.cast_zero, vdeep_zero]; exact h i)

/-- The component at `v` of an element of `G(A_S)`. -/
def gcmp (v : Out S) : GA Z.φ S →* Z.Gv v.1 :=
  ((Units.map (cmp v).toMonoidHom).comp (GA Z.φ S).subtype).codRestrict _ fun a => by
    have h : KernelCore.Ord.nrdB (aval a) = 1 := (KernelCore.Ord.nrdBase_eq_one_iff _).1 a.2
    refine (KernelCore.Ord.nrdBase_eq_one_iff _).2 ?_
    change KernelCore.Ord.nrdB (cmp v (aval a)) = 1
    rw [cmp, KernelCore.Ord.nrdB_map, h, map_one]

theorem lval_gcmp (v : Out S) (a : GA Z.φ S) : Z.lval (gcmp v a) = cmp v (aval a) := rfl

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

theorem cmp_ext {x y : DA Z.D S} (h : ∀ v, cmp v x = cmp v y) : x = y :=
  ((fr Z).co S).injective (funext fun i ↦ ev_ext fun v ↦ by rw [← lco_cmp, ← lco_cmp, h])

theorem exists_cmp_eq (f : ∀ v : Out S, Z.Dv v.1)
    (hf : {v : Out S | ¬ Z.InOv v.1 0 (f v)}.Finite) :
    ∃ x : DA Z.D S, ∀ v, cmp v x = f v := by
  have hc : ∀ i, ∀ᶠ v : Out S in cofinite, lco Z v.1 (f v) i ∈ Ov v.1 := fun i ↦
    hf.subset fun v hv h ↦ hv (by simpa [vdeep_zero] using inOv_iff.1 h i)
  refine ⟨((fr Z).co S).symm fun i ↦ mkAd (fun v ↦ lco Z v.1 (f v) i) (hc i), fun v ↦ ?_⟩
  refine (lco Z v.1).injective (funext fun i ↦ ?_)
  rw [lco_cmp, ContinuousLinearEquiv.apply_symm_apply]; rfl

theorem gcmp_ext {a b : GA Z.φ S} (h : ∀ v, gcmp v a = gcmp v b) : a = b :=
  Subtype.ext (Units.ext (cmp_ext fun v ↦ congrArg Z.lval (h v)))

variable {hO : OrderApi Z}

theorem finite_bad_gcmp (a : GA Z.φ S) :
    {v : Out S | gcmp v a ∉ (sys Z hO).K v.1 (sys Z hO).one}.Finite :=
  (finite_not_inOv_cmp (aval a)).subset fun _ hv h ↦ hv (mem_sysK1.2 (inK_zero_iff.2 h))

theorem exists_gcmp_eq (f : ∀ v : Out S, Z.Gv v.1)
    (hf : {v : Out S | f v ∉ (sys Z hO).K v.1 (sys Z hO).one}.Finite) :
    ∃ a : GA Z.φ S, ∀ v, gcmp v a = f v := by
  obtain ⟨x, hx⟩ := exists_cmp_eq (fun v ↦ Z.lval (f v))
    (hf.subset fun _ hv h ↦ hv (inK_zero_iff.1 (mem_sysK1.1 h)))
  obtain ⟨y, hy⟩ := exists_cmp_eq (fun v ↦ Z.lval (f v)⁻¹)
    (hf.subset fun _ hv h ↦ hv (inK_zero_iff.1 (mem_sysK1.1 (inv_mem_iff.1 h))))
  have h1 : x * y = 1 := cmp_ext fun v ↦ by rw [map_mul, hx, hy, lval_mul_inv, map_one]
  have h2 : y * x = 1 := cmp_ext fun v ↦ by rw [map_mul, hx, hy, lval_inv_mul, map_one]
  have h3 : Ord.nrdB x = 1 := ev_ext fun v ↦ by
    have := (Ord.nrdBase_eq_one_iff _).1 (f v).2
    change Ord.nrdB (Z.lval (f v)) = 1 at this
    rw [← hx, cmp, Ord.nrdB_map] at this
    rw [map_one]; exact this
  exact ⟨⟨⟨x, y, h1, h2⟩, (Ord.nrdBase_eq_one_iff _).2 h3⟩, fun v ↦ Gv_ext (hx v)⟩

/-- The box of level `n` in `G(A_S)`. -/
abbrev KS (hO : OrderApi Z) (S : Finset Place) (n : Lev) : Subgroup (GA Z.φ S) :=
  ⨅ v : Out S, ((sys Z hO).K v.1 n).comap (gcmp v)

theorem mem_KS {n : Lev} {a : GA Z.φ S} :
    a ∈ KS hO S n ↔ ∀ v : Out S, gcmp v a ∈ (sys Z hO).K v.1 n := by
  simp [KS, Subgroup.mem_iInf]

theorem KS_eq (n : Lev) : KS hO S n = Kn Z.φ Z.maxO.1 S n.1 :=
  Subgroup.ext fun _ ↦ mem_KS.trans ((forall_congr' fun _ ↦ mem_sysK).trans
    (mem_Kn_iff_gcmp hO n.2).symm)

theorem isOpen_KS (n : Lev) : IsOpen (KS hO S n : Set (GA Z.φ S)) := by
  rw [KS_eq]; exact isOpen_Kn n.2

theorem exists_KS_subset {U : Set (GA Z.φ S)} (hU : U ∈ 𝓝 (1 : GA Z.φ S)) :
    ∃ n : Lev, (KS hO S n : Set (GA Z.φ S)) ⊆ U := by
  obtain ⟨n, hn, h⟩ := exists_Kn_subset (φ := Z.φ) (hO := Z.maxO.1) hU
  exact ⟨⟨n, hn⟩, by rw [KS_eq]; exact h⟩

theorem isCompact_KS : IsCompact (KS hO S lev1 : Set (GA Z.φ S)) :=
  isCompact_Kc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_KS _))
    fun _ h ↦ ((KS_eq (hO := hO) lev1).le h).1

theorem toGA_mem_KS {g : Z.G} : toGA Z.φ S g ∈ KS hO S lev1 ↔ g ∈ arith Z.φ Z.maxO.1 S := by
  refine ⟨fun h ↦ toGA_mem_Kc.1 ((KS_eq (hO := hO) lev1).le h).1, fun h ↦ ?_⟩
  exact mem_KS.2 fun v ↦
    mem_sysK1.2 (inK_zero_iff.2 (mem_Ohat_iff_cmp.1 (toGA_mem_Kc.2 h).1 v))

/-! ## Comparison with the abstract adelic group -/

/-- Restriction to the places outside `S`. -/
def res (hO : OrderApi Z) (S : Finset Place) : (sys Z hO).GA →* GA Z.φ S :=
  let f : (sys Z hO).GA → GA Z.φ S := fun x ↦ (exists_gcmp_eq (S := S)
    (fun v ↦ (sys Z hO).comp v.1 x) ((Sys.finite_bad x).preimage Subtype.val_injective.injOn)).choose
  have hf : ∀ x v, gcmp v (f x) = (sys Z hO).comp v.1 x := fun x ↦ (exists_gcmp_eq (S := S)
    (fun v ↦ (sys Z hO).comp v.1 x) ((Sys.finite_bad x).preimage
      Subtype.val_injective.injOn)).choose_spec
  { toFun := f
    map_one' := gcmp_ext fun v ↦ by rw [hf, map_one, map_one]
    map_mul' x y := gcmp_ext fun v ↦ by rw [map_mul, hf, hf, hf, map_mul] }

theorem gcmp_res (v : Out S) (x : (sys Z hO).GA) : gcmp v (res hO S x) = (sys Z hO).comp v.1 x :=
  (exists_gcmp_eq (S := S) (fun v ↦ (sys Z hO).comp v.1 x)
    ((Sys.finite_bad x).preimage Subtype.val_injective.injOn)).choose_spec v

theorem res_toGA (g : Z.G) : res hO S ((sys Z hO).toGA g) = toGA Z.φ S g :=
  gcmp_ext fun v ↦ gcmp_res v _

theorem res_mem_KS {n : Lev} {x : (sys Z hO).GA} :
    res hO S x ∈ KS hO S n ↔ ∀ v ∉ S, (sys Z hO).comp v x ∈ (sys Z hO).K v n := by
  simp only [mem_KS, gcmp_res]
  exact ⟨fun h v hv ↦ h ⟨v, hv⟩, fun h v ↦ h v.1 v.2⟩

theorem continuous_res : Continuous (res hO S) :=
  continuous_of_continuousAt_one (res hO S) fun U hU ↦ by
    rw [map_one] at hU
    obtain ⟨n, hn⟩ := exists_KS_subset hU
    refine mem_map.2 (mem_of_superset ((sys Z hO).B_mem_nhds n) fun x hx ↦ hn ?_)
    exact res_mem_KS.2 fun v _ ↦ Sys.mem_box.1 hx v

open Classical in
/-- Extension by `1` at the places of `S`. -/
def lift (hO : OrderApi Z) (a : GA Z.φ S) : (sys Z hO).GA :=
  (sys Z hO).mkGA (fun v ↦ if h : v ∈ S then 1 else gcmp ⟨v, h⟩ a)
    (((finite_bad_gcmp (hO := hO) a).image Subtype.val).subset fun v hv ↦ by
      by_cases h : v ∈ S
      · simp [h] at hv
      · exact ⟨⟨v, h⟩, by simpa [h] using hv, rfl⟩)

theorem res_lift (a : GA Z.φ S) : res hO S (lift hO a) = a :=
  gcmp_ext fun v ↦ by rw [gcmp_res, lift, Sys.comp_mk, dite_eq_right v.2]

theorem lift_mem_B {n : Lev} {a : GA Z.φ S} (ha : a ∈ KS hO S n) : lift hO a ∈ (sys Z hO).B n :=
  Sys.mem_box.2 fun v ↦ by
    by_cases h : v ∈ S
    · rw [lift, Sys.comp_mk, dite_eq_left h]; exact one_mem _
    · rw [← gcmp_res ⟨v, h⟩, res_lift]; exact mem_KS.1 ha ⟨v, h⟩

end

end KernelCore.Br
end
