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

public import OddDegreeKernel.Completion.Adelic

/-!
# The completion of `G(ℚ)`

Reduction of the statements about `Ghat` to strong approximation and the congruence subgroup
property in finite-index form.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Gr

open OddDegreeKernel Filter Topology Set

noncomputable section

variable {D : Type} [DivisionRing D] [Algebra ℚ D] {O : Submodule ℤ D} {S : Finset Place}
  {dg : ℕ} {φ : Splitting D dg}

/-- The underlying element of `A_S ⊗ D`. -/
abbrev aval (a : GA φ S) : DA D S := ((a : (DA D S)ˣ) : DA D S)

@[simp] theorem aval_toGA (g : G φ) : aval (toGA φ S g) = inc S (val g) := rfl
@[simp] theorem aval_mul (a b : GA φ S) : aval (a * b) = aval a * aval b := rfl
@[simp] theorem aval_one : aval (1 : GA φ S) = 1 := rfl
@[simp] theorem aval_mul_inv (a : GA φ S) : aval a * aval a⁻¹ = 1 := (a : (DA D S)ˣ).mul_inv
@[simp] theorem aval_inv_mul (a : GA φ S) : aval a⁻¹ * aval a = 1 := (a : (DA D S)ˣ).inv_mul

theorem continuous_aval : Continuous (aval (φ := φ) (S := S)) :=
  Units.continuous_val.comp continuous_subtype_val

theorem Frame.smul_mem_nOhat (F : Frame O) {n : ℕ} {x : DA D S} (hx : x ∈ F.Ohat S) :
    (n : Adeles S) • x ∈ F.nOhat S n := fun i => ⟨_, hx i, by rw [map_smul]; rfl⟩

theorem Frame.exists_of_mem_nOhat (F : Frame O) {n : ℕ} {x : DA D S} (hx : x ∈ F.nOhat S n) :
    ∃ y ∈ F.Ohat S, (n : Adeles S) • y = x := by
  choose y hy e using hx
  refine ⟨(F.co S).symm y, fun i => by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy i,
    (F.co S).injective (funext fun i => ?_)⟩
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]; exact e i

theorem Frame.mem_nOhat_iff (F : Frame O) {n : ℕ} {x : DA D S} :
    x ∈ F.nOhat S n ↔ ∃ y ∈ F.Ohat S, (n : Adeles S) • y = x :=
  ⟨F.exists_of_mem_nOhat, fun ⟨_, hy, e⟩ => e ▸ F.smul_mem_nOhat hy⟩

/-- `K`, the group of units of `Ô` of reduced norm one. -/
def Kc {dg : ℕ} (φ : Splitting D dg) (hO : IsOrder O) (S : Finset Place) : Subgroup (GA φ S) := ((frame hO).OhatM hO S).units.comap (GA φ S).subtype

/-- The principal congruence subgroup of level `n` in `G(A_S)`. -/
def Kn {dg : ℕ} (φ : Splitting D dg) (hO : IsOrder O) (S : Finset Place) (n : ℕ) : Subgroup (GA φ S) where
  carrier := {a | a ∈ Kc φ hO S ∧ aval a - 1 ∈ (frame hO).nOhat S n}
  one_mem' := ⟨one_mem _, by rw [aval_one, sub_self]; exact Frame.zero_mem_nOhat _ n⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    obtain ⟨x, hx, ex⟩ := (Frame.mem_nOhat_iff _).1 ha.2
    obtain ⟨y, hy, ey⟩ := (Frame.mem_nOhat_iff _).1 hb.2
    refine (Frame.mem_nOhat_iff _).2 ⟨x * aval b + y,
      add_mem (Frame.mul_mem_Ohat _ hO hx hb.1.1) hy, ?_⟩
    rw [smul_add, ← smul_mul_assoc, ex, ey, aval_mul, sub_mul, one_mul, sub_add_sub_cancel]
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, ?_⟩
    obtain ⟨x, hx, ex⟩ := (Frame.mem_nOhat_iff _).1 ha.2
    refine (Frame.mem_nOhat_iff _).2 ⟨-(aval a⁻¹ * x),
      neg_mem (Frame.mul_mem_Ohat _ hO ha.1.2 hx), ?_⟩
    rw [smul_neg, ← mul_smul_comm, ex, mul_sub, aval_inv_mul, mul_one, neg_sub]

variable {hO : IsOrder O}

theorem mem_Kc {a : GA φ S} :
    a ∈ Kc φ hO S ↔ aval a ∈ (frame hO).Ohat S ∧ aval a⁻¹ ∈ (frame hO).Ohat S := Iff.rfl

theorem mem_Kn {n : ℕ} {a : GA φ S} :
    a ∈ Kn φ hO S n ↔ a ∈ Kc φ hO S ∧ aval a - 1 ∈ (frame hO).nOhat S n := Iff.rfl

theorem toGA_mem_Kc {g : G φ} : toGA φ S g ∈ Kc φ hO S ↔ g ∈ arith φ hO S := by
  rw [mem_Kc, ← map_inv, aval_toGA, aval_toGA, Frame.inc_mem_Ohat, Frame.inc_mem_Ohat]; rfl

theorem toGA_mem_Kn {n : ℕ} (hn : n ≠ 0) {g : G φ} :
    toGA φ S g ∈ Kn φ hO S n ↔ ∃ h : g ∈ arith φ hO S, ⟨g, h⟩ ∈ cong φ hO S n := by
  rw [mem_Kn, toGA_mem_Kc, aval_toGA, ← map_one (inc (D := D) S), ← map_sub,
    Frame.inc_mem_nOhat _ hn]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem Kn_le_of_dvd {m n : ℕ} (h : m ∣ n) : Kn φ hO S n ≤ Kn φ hO S m :=
  fun _ ha => ⟨ha.1, Frame.nOhat_subset_of_dvd _ h ha.2⟩

variable [FiniteDimensional ℚ D]

theorem isOpen_Kc : IsOpen (Kc φ hO S : Set (GA φ S)) :=
  ((frame hO).isOpen_Ohat.preimage continuous_aval).inter
    ((frame hO).isOpen_Ohat.preimage (continuous_aval.comp continuous_inv))

theorem isOpen_Kn {n : ℕ} (hn : n ≠ 0) : IsOpen (Kn φ hO S n : Set (GA φ S)) :=
  isOpen_Kc.inter (((frame hO).isOpen_nOhat hn).preimage
    (continuous_aval.sub continuous_const))

theorem t2_GA (hO : IsOrder O) : T2Space (GA φ S) :=
  have := (frame hO).t2 (S := S); inferInstance

theorem isCompact_Kc : IsCompact (Kc φ hO S : Set (GA φ S)) := by
  have := (frame hO).t2 (S := S)
  have hc : IsClosed (GA φ S : Set (DA D S)ˣ) :=
    (isClosed_nrdBase (frame hO) φ).preimage Units.continuous_val
  exact hc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (Submonoid.units_isCompact (S := (frame hO).OhatM hO S) (frame hO).isCompact_Ohat)

/-- The groups `K(n)` form a basis of neighbourhoods of `1` in `G(A_S)`. -/
theorem exists_Kn_subset {U : Set (GA φ S)} (hU : U ∈ 𝓝 (1 : GA φ S)) :
    ∃ n : ℕ, n ≠ 0 ∧ (Kn φ hO S n : Set (GA φ S)) ⊆ U := by
  rw [nhds_subtype, Units.isEmbedding_embedProduct.nhds_eq_comap, comap_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  rw [nhds_prod_eq] at hW
  obtain ⟨W₁, h₁, W₂, h₂, hW⟩ := mem_prod_iff.1 hW
  have h₂' : MulOpposite.op ⁻¹' W₂ ∈ 𝓝 (1 : DA D S) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds h₂
  have h₃ : (fun x : DA D S => x + 1) ⁻¹' (W₁ ∩ MulOpposite.op ⁻¹' W₂) ∈ 𝓝 (0 : DA D S) :=
    (continuous_add_const (1 : DA D S)).continuousAt.preimage_mem_nhds
      (by rw [zero_add]; exact inter_mem h₁ h₂')
  obtain ⟨n, hn, hsub⟩ := (frame hO).exists_nOhat_subset h₃
  refine ⟨n, hn, fun a ha => hWU (hW ⟨?_, ?_⟩)⟩
  · simpa using (hsub ha.2).1
  · have := (hsub (inv_mem ha).2).2
    simp only [sub_add_cancel] at this
    exact this

theorem Kn_mem_nhds {n : ℕ} (hn : n ≠ 0) : (Kn φ hO S n : Set (GA φ S)) ∈ 𝓝 (1 : GA φ S) :=
  (isOpen_Kn hn).mem_nhds (one_mem _)

/-- The preimage in `Γ_S` of an open subgroup has finite index. -/
theorem finiteIndex_comap {U : Subgroup (GA φ S)} (hU : IsOpen (U : Set (GA φ S))) :
    (U.comap ((toGA φ S).comp (arith φ hO S).subtype)).FiniteIndex := by
  have : CompactSpace (Kc φ hO S) := isCompact_iff_compactSpace.1 isCompact_Kc
  have : Finite (Kc φ hO S ⧸ U.subgroupOf (Kc φ hO S)) :=
    Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
  have := Subgroup.finiteIndex_of_finite_quotient (H := U.subgroupOf (Kc φ hO S))
  let j : arith φ hO S →* Kc φ hO S :=
    ((toGA φ S).comp (arith φ hO S).subtype).codRestrict _ fun g => toGA_mem_Kc.2 g.2
  exact inferInstanceAs ((U.subgroupOf (Kc φ hO S)).comap j).FiniteIndex

theorem finiteIndex_cong {n : ℕ} (hn : n ≠ 0) : (cong φ hO S n).FiniteIndex := by
  have := finiteIndex_comap (φ := φ) (hO := hO) (isOpen_Kn (φ := φ) (hO := hO) (S := S) hn)
  refine Subgroup.finiteIndex_of_le (H := (Kn φ hO S n).comap
    ((toGA φ S).comp (arith φ hO S).subtype)) fun g hg => ?_
  exact ((toGA_mem_Kn hn).1 hg).2

theorem commensurated : Commensurated (arith φ hO S) := fun g => by
  let U := (Kc φ hO S).comap (MulAut.conj (toGA φ S g)⁻¹).toMonoidHom
  have hU : IsOpen (U : Set (GA φ S)) :=
    isOpen_Kc.preimage (f := fun a => (toGA φ S g)⁻¹ * a * (toGA φ S g)⁻¹⁻¹) (by fun_prop)
  have := finiteIndex_comap (hO := hO) hU
  refine Subgroup.finiteIndex_of_le (H := U.comap ((toGA φ S).comp (arith φ hO S).subtype))
    fun x hx => (smul_coset_eq_iff ⊤).2 ⟨⟨g⁻¹ * x * g, toGA_mem_Kc.1 ?_⟩, trivial, rfl⟩
  rw [map_mul, map_mul, map_inv]
  simpa [U] using hx

theorem good_toGA : Good (arith φ hO S) (toGA φ S) where
  comm := commensurated
  coarse V hV := by
    obtain ⟨n, hn, hsub⟩ := exists_Kn_subset (φ := φ) (hO := hO) hV
    exact ⟨_, finiteIndex_cong hn, fun x hx => hsub ((toGA_mem_Kn hn).2 ⟨x.2, hx⟩)⟩

/-! ## The statements of the main theorem -/

/-- Every finite-index subgroup of `Γ_S` contains a principal congruence subgroup. -/
def CSP {dg : ℕ} (φ : Splitting D dg) (hO : IsOrder O) (S : Finset Place) : Prop :=
  ∀ H : Subgroup (arith φ hO S), H.FiniteIndex → ∃ n : ℕ, n ≠ 0 ∧ cong φ hO S n ≤ H

theorem inducesArithmeticTopology : InducesArithmeticTopology φ hO S := good_toGA.mem_comap_iff

theorem surjective_theta (hd : DenseRange (toGA φ S)) : Function.Surjective (theta φ hO S) := by
  have := t2_GA (φ := φ) (S := S) hO
  intro a
  obtain ⟨p, hp, e⟩ := good_toGA.exists_compl isCompact_Kc (isOpen_Kc.mem_nhds (one_mem _))
    (fun _ => toGA_mem_Kc) hd a
  exact ⟨⟨p, hp⟩, e⟩

theorem kernel_eq_bot (h : CSP φ hO S) : kernel φ hO S = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext ?_
  refine good_toGA.eq_one_of_openIn (fun H hH => ?_) x.2 hx
  obtain ⟨n, hn, hle⟩ := h H hH
  exact ⟨_, Kn_mem_nhds hn, fun g hg =>
    let ⟨hg, hc⟩ := (toGA_mem_Kn hn).1 hg; ⟨⟨g, hg⟩, hle hc, rfl⟩⟩

theorem csp_of_kernel_eq_bot (h : kernel φ hO S = ⊥) : CSP φ hO S := by
  have := t2_GA (φ := φ) (S := S) hO
  intro H hH
  obtain ⟨V, hV, hVH⟩ := good_toGA.openIn_of_eq_one isCompact_Kc
    (isOpen_Kc.mem_nhds (one_mem _)) (fun _ => toGA_mem_Kc) (fun p hp h1 =>
      congrArg Subtype.val ((Subgroup.eq_bot_iff_forall _).1 h ⟨p, hp⟩ h1)) H hH
  obtain ⟨n, hn, hsub⟩ := exists_Kn_subset (φ := φ) (hO := hO) hV
  refine ⟨n, hn, fun g hg => ?_⟩
  obtain ⟨y, hy, e⟩ := hVH g (hsub ((toGA_mem_Kn hn).2 ⟨g.2, hg⟩))
  rwa [← Subtype.ext e]

theorem congruenceSubgroupProperty (h : CSP φ hO ∅) : CongruenceSubgroupProperty φ hO := by
  intro H hH
  obtain ⟨n, hn, hle⟩ := h H hH
  exact ⟨n, Nat.one_le_iff_ne_zero.2 hn, fun g ⟨y, hy, e⟩ => hle ⟨y, inOS_of_mem hy, e⟩⟩

end

end CountPart.Gr
