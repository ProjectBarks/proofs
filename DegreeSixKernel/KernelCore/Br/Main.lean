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
public import DegreeSixKernel.KernelCore.Br.Adelic
public import DegreeSixKernel.KernelCore.Br.Inst
public import DegreeSixKernel.KernelCore.Br.Asm
public import DegreeSixKernel.KernelCore.Br.Inj
public import DegreeSixKernel.KernelCore.Ord.Model
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The conclusions of the challenge -/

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

open KernelCore.Gr KernelCore.Gr.Abs DegreeSixKernel

variable {Z : Setup} {hO : OrderApi Z} {S : Finset Place}

/-- The inner completion. -/
abbrev XX (hO : OrderApi Z) (hs : StrongApprox Z) : Cov Z.G (sys Z hO).GA (sys Z hO).cdata.E where
  θ := (sys Z hO).cdata.θ
  cont := (build hO hs).continuous_θ
  isOpenMap := (build hO hs).isOpenMap_θ
  surj := (build hO hs).surjective_θ
  ι := (sys Z hO).cdata.ι'
  dense := (sys Z hO).cdata.dense_ι'
  K := (sys Z hO).B (sys Z hO).one
  isOpen_K := (sys Z hO).isOpen_B _
  compact := (Sys.good (cpt Z hO) (approx_sys hs)).isCompact
  basisA U hU := let ⟨m, hm⟩ := ((sys Z hO).mem_nhds_GA U).1 hU; ⟨_, (sys Z hO).isOpen_B m, hm⟩
  basisE := (sys Z hO).cdata.basisE
  univ := transport_univ (A := (sys Z hO).gam (sys Z hO).one)
    (Subgroup.ext fun _ ↦ (Sys.toGA_mem_B (S := sys Z hO)).symm) (sys Z hO).cdata.ι'
    (fun U : Subgroup (sys Z hO).cdata.E ↦ IsOpen (U : Set (sys Z hO).cdata.E)) (Sys.universal (S := sys Z hO))

instance : T2Space (GA Z.φ S) := t2_GA Z.maxO.1

instance : FirstCountableTopology (sys Z hO).GA :=
  firstCountable_of (fun m ↦ ((sys Z hO).B m : Set _)) (sys Z hO).B_mem_nhds
    fun U ↦ ((sys Z hO).mem_nhds_GA U).1

instance : FirstCountableTopology (GA Z.φ S) :=
  firstCountable_of (fun m : Lev ↦ (Kn Z.φ Z.maxO.1 S m.1 : Set _)) (fun m ↦ Kn_mem_nhds m.2)
    fun _ hU ↦ let ⟨m, hm, h⟩ := exists_Kn_subset (hO := Z.maxO.1) hU; ⟨⟨m, hm⟩, h⟩

variable (S) in
/-- The completion of the challenge. -/
def YY (hO : OrderApi Z) (hs : StrongApprox Z) : Cov Z.G (GA Z.φ S) (Ghat Z.φ Z.maxO.1 S) :=
  covC good_toGA (KS hO S lev1) (isOpen_KS _) isCompact_KS (fun _ ↦ toGA_mem_KS)
    (denseRange_toGA hO hs) fun _ hU ↦ let ⟨m, hm⟩ := exists_KS_subset (hO := hO) hU; ⟨_, isOpen_KS m, hm⟩

instance (hO : OrderApi Z) (hs : StrongApprox Z) : TopologicalSpace (Multiplicative (YY S hO hs).Mk) := ⊥

instance (hO : OrderApi Z) (hs : StrongApprox Z) : DiscreteTopology (Multiplicative (YY S hO hs).Mk) := ⟨rfl⟩

theorem comp_lift_mem {v : Place} (hv : v ∈ S) (a : GA Z.φ S) : (sys Z hO).comp v (lift hO a) = 1 :=
  dite_eq_left hv

theorem comp_lift (v : Out S) (a : GA Z.φ S) : (sys Z hO).comp v.1 (lift hO a) = gcmp v a := by
  rw [← gcmp_res, res_lift]

theorem mem_ker_res {x : (sys Z hO).GA} : x ∈ (res hO S).ker ↔ ∀ v ∉ S, (sys Z hO).comp v x = 1 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ gcmp_ext fun v ↦ ?_⟩
  · rw [← gcmp_res ⟨v, hv⟩, h, map_one]
  · rw [gcmp_res, map_one]; exact h _ v.2

/-- The section of `res`. -/
def liftH (hO : OrderApi Z) (S : Finset Place) : GA Z.φ S →* (sys Z hO).GA where
  toFun := lift hO
  map_one' := Sys.extGA fun v ↦ by
    by_cases hv : v ∈ S
    · rw [comp_lift_mem hv, map_one]
    · rw [comp_lift ⟨v, hv⟩, map_one, map_one]
  map_mul' a b := Sys.extGA fun v ↦ by
    rw [map_mul]
    by_cases hv : v ∈ S
    · rw [comp_lift_mem hv, comp_lift_mem hv, comp_lift_mem hv, mul_one]
    · rw [comp_lift ⟨v, hv⟩, comp_lift ⟨v, hv⟩, comp_lift ⟨v, hv⟩, map_mul]

theorem continuous_liftH : Continuous (liftH hO S) :=
  continuous_of_continuousAt_one (liftH hO S) fun U hU ↦ by
    rw [map_one] at hU
    obtain ⟨n, hn⟩ := ((sys Z hO).mem_nhds_GA U).1 hU
    exact mem_map.2 (mem_of_superset ((isOpen_KS n).mem_nhds (one_mem _))
      fun a ha ↦ hn (lift_mem_B ha))

theorem incl_mem_ker {v : Place} (hv : v ∈ S) : ((sys Z hO).incl v).range ≤ (res hO S).ker := by
  rintro _ ⟨g, rfl⟩
  exact mem_ker_res.2 fun w hw ↦ (sys Z hO).comp_incl_ne (fun e : w = v ↦ hw (e ▸ hv)) g

theorem nofin (hl : LocalApi Z) (hS : ∀ v ∈ S, ¬ Z.An v) (H : Subgroup (sys Z hO).GA)
    (hH : (H.subgroupOf (res hO S).ker).FiniteIndex) : (res hO S).ker ≤ H := fun x hx ↦ by
  refine (sys Z hO).mem_of_supported S (fun v hv g ↦ ?_) (mem_ker_res.1 hx)
  let j : Z.Gv v →* (res hO S).ker := ((sys Z hO).incl v).codRestrict _ fun g ↦ incl_mem_ker hv ⟨g, rfl⟩
  have : g ∈ (H.subgroupOf (res hO S).ker).comap j := by
    rw [hl.no_finite_index v (hS v hv) ((H.subgroupOf (res hO S).ker).comap j) inferInstance]
    trivial
  exact this

/-! ## The hypotheses of duality -/

theorem fin_X (hO : OrderApi Z) (hs : StrongApprox Z) (hf : FinAb Z) : (XX hO hs).Fin := fun H hle hH χ hχ ↦ by
  have e : (XX hO hs).Γ = arith Z.φ Z.maxO.1 ∅ :=
    (Subgroup.ext fun _ ↦ Sys.toGA_mem_B (S := sys Z hO)).trans (gamma_eq hO).symm
  rw [e] at hH hle
  let j := (H.subgroupOfEquivOfLe hle).toMonoidHom
  refine hχ.finite_image ((hf _ hH (hχ.toHom.comp j)).subset ?_)
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨⟨g, hle g.2⟩, g.2⟩, rfl⟩

/-- Elements deep at the anisotropic places. -/
def Nr (hO : OrderApi Z) (m : ℕ) : Subgroup (sys Z hO).GA where
  carrier := {x | ∀ v, Z.An v → (sys Z hO).comp v x ∈ Kloc hO v m}
  one_mem' v _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb v hv := by rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact inv_mem (ha v hv)

theorem Kloc_anti (hO : OrderApi Z) {v : Place} {m n : ℕ} (h : m ≤ n) : Kloc hO v n ≤ Kloc hO v m :=
  fun g hg ↦ mem_Kloc.2 (hO.anti v m n g h (mem_Kloc.1 hg))

theorem isOpen_Nr (hO : OrderApi Z) (m : ℕ) : IsOpen (Nr hO m : Set (sys Z hO).GA) := by
  classical
  obtain ⟨n, hn⟩ := (sys Z hO).refine hO.finite_ram.toFinset fun v ↦ levPow v m
  refine Subgroup.isOpen_mono (H₁ := (sys Z hO).B n) (fun x hx v hv ↦ ?_)
    ((sys Z hO).isOpen_B _)
  have := (mem_Kloc (hO := hO)).1 (hn v (hO.finite_ram.mem_toFinset.2 (Ord.ram_of_an' hv))
    (Sys.mem_box.1 hx v))
  rw [levPow_fac] at this
  exact mem_Kloc.2 this

theorem fac_le_sup {f : Place → ℕ} (T : Finset Place) (h : ∀ w ∉ T, f w = 0) (v : Place) :
    f v ≤ T.sup f := by
  by_cases hv : v ∈ T
  · exact Finset.le_sup hv
  · rw [h v hv]; exact Nat.zero_le _

theorem inj_X (hO : OrderApi Z) (hs : StrongApprox Z) (hl : LocalApi Z) (hA : SemiAb Z) :
    (XX hO hs).Inj := by
  classical
  refine Cov.inj_of (Nr hO) (isOpen_Nr hO) (fun U hU hcomm ↦ ?_) fun m q hq χ hχ ↦
    (let ⟨m', h'⟩ := hA m q hq χ fun g h hg hh ↦ hχ g h (fun v hv ↦ mem_Kloc.2 (hg v hv))
      fun v hv ↦ mem_Kloc.2 (hh v hv)
    ⟨m', fun g hg ↦ h' g fun v hv ↦ mem_Kloc.1 (hg v hv)⟩)
  obtain ⟨n, hn⟩ := ((sys Z hO).mem_nhds_GA _).1
    (((XX hO hs).isOpenMap _ hU).mem_nhds ⟨1, U.one_mem, map_one _⟩)
  refine ⟨((sys Z hO).supp n).sup fun v ↦ n.1.factorization v.prime, fun x hx ↦ ?_⟩
  have hloc : ∀ v, ¬ Z.An v → ∀ g, (sys Z hO).incl v g ∈ U.map (XX hO hs).θ := fun v hv g ↦ by
    have h1 : ((sys Z hO).incl v).range ≤ Subgroup.map (XX hO hs).θ ⁅(⊤ : Subgroup (sys Z hO).cdata.E), ⊤⁆ := by
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (XX hO hs).surj,
        ← Subgroup.map_top, ← hl.perfect v hv, commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact Subgroup.map_mono hcomm (h1 ⟨g, rfl⟩)
  let T := ((Sys.finite_bad x).toFinset ∪ (sys Z hO).supp n).filter fun v ↦ ¬ Z.An v
  rw [← (sys Z hO).proj_mul_proj_compl T x]
  refine mul_mem ((sys Z hO).mem_of_supported T (fun v hv ↦ hloc v (Finset.mem_filter.1 hv).2)
    fun v hv ↦ (sys Z hO).comp_proj_of_notMem _ hv) (hn (Sys.mem_box.2 fun v ↦ ?_))
  by_cases hv : v ∈ T
  · rw [(sys Z hO).comp_proj_of_notMem _ (not_not.2 hv)]; exact one_mem _
  rw [(sys Z hO).comp_proj_of_mem _ hv]
  by_cases ha : Z.An v
  · exact Kloc_anti hO (v := v) (m := n.1.factorization v.prime)
      (fac_le_sup (f := fun v : Place ↦ n.1.factorization v.prime) ((sys Z hO).supp n)
        (fun w hw ↦ Nat.factorization_eq_zero_of_not_dvd (mt (mem_placesOf n.2).2 hw)) v) (hx v ha)
  · simp only [T, Finset.mem_filter, Finset.mem_union, ha, not_false_eq_true, and_true,
      not_or] at hv
    rw [(sys Z hO).supp_spec n v hv.2]
    simpa using hv.1

/-! ## Conclusion -/

theorem bound_X (hO : OrderApi Z) (hs : StrongApprox Z) (hM : MetaBound Z)
    {Sp : Subgroup (sys Z hO).cdata.E → Prop}
    (hSp : ∀ N, Sp N → ∃ v, ¬ Z.An v ∧ (build hO hs).SplitsAt N v) :
    Bound (XX hO hs) Sp :=
  fun N a b c d ↦
    let h := hM (build hO hs) N ⟨a, b, c⟩ d
    ⟨h.1, fun e ↦ let ⟨v, hv, h'⟩ := hSp N e; h.2 v hv h'⟩

theorem conclusion (hO : OrderApi Z) (hs : StrongApprox Z) (hl : LocalApi Z)
    (hA : SemiAb Z) (hf : FinAb Z) (hcen : CentralKernel Z) (hM : MetaBound Z)
    (hS : ∀ v ∈ S, ¬ Z.An v) : Conclusion Z.φ Z.maxO.1 S := by
  have : T2Space (sys Z hO).cdata.E := Sys.t2E (cpt Z hO) (approx_sys hs)
  have : T2Space (Ghat Z.φ Z.maxO.1 S) := t2_compl
  have hK : ∀ a, res hO S a ∈ (YY S hO hs).K → ∃ k ∈ (XX hO hs).K, res hO S k = res hO S a :=
    fun a ha ↦ ⟨lift hO (res hO S a), lift_mem_B (n := lev1) ha, res_lift _⟩
  have hKX : ∀ a ∈ (XX hO hs).K, res hO S a ∈ (YY S hO hs).K :=
    fun a ha ↦ (res_mem_KS (n := lev1)).2 fun v _ ↦ Sys.mem_box.1 ha v
  have hd : ∀ g, res hO S ((XX hO hs).d g) = (YY S hO hs).d g := fun g ↦ res_toGA g
  obtain ⟨L⟩ := nonempty_link (X := XX hO hs) (Y := YY S hO hs) (π := res hO S) continuous_res
    hKX hd
  have hcX : ∀ e, ∀ c ∈ (XX hO hs).C, e * c * e⁻¹ * c⁻¹ = 1 :=
    fun e c hc ↦ Subgroup.mem_bot.1 (hcen (build hO hs) c hc e)
  suffices h : Concl (YY S hO hs) S.Nonempty from
    ⟨inducesArithmeticTopology, (YY S hO hs).surj, h⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact asm_iso (Sp := fun _ ↦ False) L (nofin hl hS) hK
      (fun x y h ↦ Sys.extGA fun v ↦ by
        rw [← gcmp_res (S := ∅) ⟨v, Finset.notMem_empty v⟩, h,
          gcmp_res (S := ∅) ⟨v, Finset.notMem_empty v⟩])
      (fun a ha ↦ Sys.mem_box.2 fun v ↦ (res_mem_KS (n := lev1)).1 ha v (Finset.notMem_empty v))
      hKX hcX (fin_X hO hs hf) (inj_X hO hs hl hA) (bound_X hO hs hM fun _ h ↦ h.elim)
      Finset.not_nonempty_empty
  · exact asm_split L (nofin hl hS) hK hcX (fin_X hO hs hf)
      (bound_X hO hs hM fun N h ↦ ⟨v, hS v hv, h⟩) continuous_res hd (liftH hO S) continuous_liftH
      res_lift _ (incl_mem_ker hv) fun _ h ↦ h

end

end KernelCore.Br
end
