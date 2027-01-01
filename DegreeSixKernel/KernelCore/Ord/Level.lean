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
public import DegreeSixKernel.KernelCore.Ord.Lat
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Bases of local lattices and congruence subgroups -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace KernelCore.Ord

open KernelCore DegreeSixKernel NumberField TensorProduct Module WithZero Polynomial KernelCore.Ord

noncomputable section
/-! ## Bases of local lattices -/

section Basis

variable {v : Place}

/-- An `O_v`-lattice in a `k_v`-vector space. -/
structure IsLat (v : Place) {V : Type} [AddCommGroup V] [Module (Kv v) V] (L : AddSubgroup V) : Prop where
  smul : ∀ r x, VDeep v 0 r → x ∈ L → r • x ∈ L
  full : ∀ x, ∃ c : Kv v, c ≠ 0 ∧ c • x ∈ L
  bdd : ∀ f : V →ₗ[Kv v] Kv v, ∃ c : Kv v, c ≠ 0 ∧ ∀ x ∈ L, VDeep v 0 (c * f x)

/-- Every lattice has a basis. -/
theorem IsLat.exists_basis {ι V : Type} [Fintype ι] [AddCommGroup V] [Module (Kv v) V]
    (b₀ : Basis ι (Kv v) V) {L : AddSubgroup V} (hL : IsLat v L) :
    ∃ b : Basis ι (Kv v) V, ∀ x, x ∈ L ↔ ∀ i, VDeep v 0 (b.repr x i) := by
  let M : Submodule (Ov v) V :=
    { L with smul_mem' := fun r x hx ↦ hL.smul r x (mem_Ov.1 r.2) hx }
  have hfg : M.FG := by
    choose c hc h using fun i ↦ hL.bdd (b₀.coord i)
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range fun i ↦ (c i)⁻¹ • b₀ i))
      fun x hx ↦ ?_
    rw [← b₀.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have := Submodule.smul_mem (Submodule.span (Ov v) (Set.range fun i ↦ (c i)⁻¹ • b₀ i))
      (⟨c i * b₀.repr x i, mem_Ov.2 (h i x hx)⟩ : Ov v) (Submodule.subset_span ⟨i, rfl⟩)
    change (c i * b₀.repr x i) • (c i)⁻¹ • b₀ i ∈ _ at this
    rwa [smul_smul, mul_comm (c i), mul_inv_cancel_right₀ (hc i)] at this

  have : M.IsFullLattice (Kv v) :=
    { toIsLattice := Submodule.IsLattice.of_fg (Kv v) hfg
      span_eq_top := eq_top_iff.2 fun x _ ↦
        let ⟨c, hc, h⟩ := hL.full x
        (Submodule.smul_mem_iff _ hc).1 (Submodule.subset_span h) }
  have := Submodule.IsLattice.finite (Kv v) M
  have := Submodule.IsLattice.free (Kv v) M
  let b := (finBasis (Ov v) M).reindex
    (((finBasis (Ov v) M).extendOfIsFullLattice (Kv v)).indexEquiv b₀)

  let B := b.extendOfIsFullLattice (Kv v)
  have hB : ∀ i, B i = b i := Basis.extendOfIsFullLattice_apply (Kv v) b
  refine ⟨B, fun x ↦ ⟨fun hx i ↦ ?_, fun h ↦ ?_⟩⟩
  · have e : ∑ i, ((b.repr ⟨x, hx⟩ i : Ov v) : Kv v) • B i = x := by
      conv_rhs => rw [show x = M.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩]
      simp only [map_sum, hB]; rfl
    have := congrFun (B.repr_sum_self fun i ↦ ((b.repr ⟨x, hx⟩ i : Ov v) : Kv v)) i
    rw [e] at this
    rw [this]; exact mem_Ov.1 (b.repr ⟨x, hx⟩ i).2
  · rw [← B.sum_repr x]
    exact L.sum_mem fun i _ ↦ hL.smul _ _ (h i) (by rw [hB]; exact (b i).2)

/-- The inverse of an endomorphism of determinant one preserving a lattice preserves it. -/
theorem IsLat.inv_mem {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    [Module (Kv v) V] (b₀ : Basis ι (Kv v) V) {L : AddSubgroup V} (hL : IsLat v L)
    (f g : V →ₗ[Kv v] V) (hf : ∀ x ∈ L, f x ∈ L) (hfg : f ∘ₗ g = LinearMap.id)
    (hd : LinearMap.det f = 1) {x : V} (hx : x ∈ L) : g x ∈ L := by
  obtain ⟨b, hb⟩ := hL.exists_basis b₀
  have hbi : ∀ j, b j ∈ L := fun j ↦ (hb _).2 fun i ↦ by
    rw [Basis.repr_self, Finsupp.single_apply]; split_ifs
    exacts [vdeep_one, vdeep_null _]
  let A : Matrix ι ι (Ov v) := Matrix.of fun i j ↦
    ⟨LinearMap.toMatrix b b f i j, mem_Ov.2 (by
      rw [LinearMap.toMatrix_apply]; exact (hb _).1 (hf _ (hbi j)) i)⟩
  have hA : A.map (algebraMap (Ov v) (Kv v)) = LinearMap.toMatrix b b f := rfl
  have hdet : A.det = 1 := Subtype.ext (by
    change algebraMap (Ov v) (Kv v) A.det = algebraMap (Ov v) (Kv v) 1
    rw [RingHom.map_det, map_one, RingHom.mapMatrix_apply, hA, LinearMap.det_toMatrix, hd])
  have hg : LinearMap.toMatrix b b g = A.adjugate.map (algebraMap (Ov v) (Kv v)) := by
    have h1 : LinearMap.toMatrix b b f * LinearMap.toMatrix b b g = 1 := by
      rw [← LinearMap.toMatrix_comp b b b, hfg, LinearMap.toMatrix_id]
    have h2 : A.adjugate.map (algebraMap (Ov v) (Kv v)) * LinearMap.toMatrix b b f = 1 := by
      rw [← hA, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        Matrix.adjugate_mul, hdet, one_smul, map_one]
    rw [← one_mul (LinearMap.toMatrix b b g), ← h2, mul_assoc, h1, mul_one]
  refine (hb _).2 fun i ↦ ?_
  rw [← congrFun (LinearMap.toMatrix_mulVec_repr b b g x) i, hg]
  exact vdeep_sum _ fun j _ ↦ vd_mul0 (mem_Ov.1 (A.adjugate i j).2) ((hb x).1 hx j)

end Basis

variable {Z : Setup} {v : Place}

theorem exists_pw_smul (x : Z.Dv v) : ∃ m : ℕ, Dp v 0 (pw v m • x) :=
  let ⟨m, h⟩ := exists_dp x; ⟨m, by simpa using (dp_smul_of_eq (valued_pw m)).2 h⟩

theorem pw_ne (m : ℕ) : pw v m ≠ 0 := ne_zero_of_valued (valued_pw m)

theorem isLat_dp (v : Place) : IsLat v (dpG (Z := Z) v 0) where
  smul _ _ hr hx := Dp.smul0 hr hx
  full x := let ⟨m, h⟩ := exists_pw_smul x; ⟨_, pw_ne m, h⟩
  bdd f := by
    obtain ⟨m, h⟩ := exists_dp_linear f
    refine ⟨_, pw_ne m, fun x hx ↦ ?_⟩
    have := (vdeep_mul_of_eq (valued_pw (v := v) m)).2 (h 0 x hx)
    simpa using this

/-! ## Local groups -/

@[simp] theorem lval_mul (g h : Z.Gv v) : Z.lval (g * h) = Z.lval g * Z.lval h := rfl
@[simp] theorem lval_one : Z.lval (1 : Z.Gv v) = 1 := rfl
@[simp] theorem lval_toLoc (g : Z.G) : Z.lval (Z.toLoc v g) = Z.loc v (val g) := rfl
theorem lval_mul_inv (g : Z.Gv v) : Z.lval g * Z.lval g⁻¹ = 1 := (g : (Z.Dv v)ˣ).mul_inv
theorem lval_inv_mul (g : Z.Gv v) : Z.lval g⁻¹ * Z.lval g = 1 := (g : (Z.Dv v)ˣ).inv_mul
theorem nrdB_lval (g : Z.Gv v) : nrdB (Z.lval g) = 1 := (nrdBase_eq_one_iff _).1 g.2
theorem nrdQ_val (g : Z.G) : nrdQ (val g) = 1 := (mem_G_iff _).1 g.2
theorem lval_inj : Function.Injective (Z.lval (v := v)) := fun _ _ h ↦ Subtype.ext (Units.ext h)

/-- The element of `G_v` with underlying element `x`. -/
def mkGv (x : Z.Dv v) (h : nrdB x = 1) : Z.Gv v :=
  ⟨(isUnit_of_nrdB (x := x) (by rw [h]; exact one_ne_zero)).unit, (nrdBase_eq_one_iff _).2 h⟩

@[simp] theorem lval_mkGv (x : Z.Dv v) (h : nrdB x = 1) : Z.lval (mkGv x h) = x := rfl

/-- The element of `G(k)` with underlying element `x`. -/
def mkG (x : Z.D) (h : nrdQ x = 1) : Z.G :=
  ⟨Units.mk0 x (by rintro rfl; simp at h), (mem_G_iff _).2 h⟩

@[simp] theorem val_mkG (x : Z.D) (h : nrdQ x = 1) : val (mkG x h) = x := rfl
@[simp] theorem val_mul (g h : Z.G) : val (g * h) = val g * val h := rfl
@[simp] theorem val_one : val (1 : Z.G) = 1 := rfl
@[simp] theorem val_inv (g : Z.G) : val g⁻¹ = (val g)⁻¹ := Units.val_inv_eq_inv_val _

theorem dp_inv {g : Z.Gv v} (h : Dp v 0 (Z.lval g)) : Dp v 0 (Z.lval g⁻¹) := by
  have := (isLat_dp (Z := Z) v).inv_mem ((ob Z).baseChange (Kv v))
    (Algebra.lmul (Kv v) _ (Z.lval g)) (Algebra.lmul (Kv v) _ (Z.lval g⁻¹))
    (fun x hx ↦ h.mul' hx) (LinearMap.ext fun x ↦ by
      change Z.lval g * (Z.lval g⁻¹ * x) = x; rw [← mul_assoc, lval_mul_inv, one_mul])
    (by rw [det_lmul_B, nrdB_lval, one_pow]) dp_one
  change Dp v 0 (Z.lval g⁻¹ * 1) at this
  rwa [mul_one] at this

theorem dp_of_inK {n : ℕ} {g : Z.Gv v} (h : Dp v n (Z.lval g - 1)) : Dp v 0 (Z.lval g) := by
  simpa using (h.mono (Int.natCast_nonneg n)).add dp_one

theorem dp_sub_one_inv {n : ℕ} {g : Z.Gv v} (h : Dp v n (Z.lval g - 1)) :
    Dp v n (Z.lval g⁻¹ - 1) := by
  rw [show Z.lval g⁻¹ - 1 = Z.lval g⁻¹ * (1 - Z.lval g) by rw [mul_sub, mul_one, lval_inv_mul]]
  exact (dp_inv (dp_of_inK h)).mul0 (by simpa using h.neg)

theorem dp_sub_one_mul {n : ℕ} {g h : Z.Gv v} (hg : Dp v n (Z.lval g - 1))
    (hh : Dp v n (Z.lval h - 1)) : Dp v n (Z.lval (g * h) - 1) := by
  rw [lval_mul, show Z.lval g * Z.lval h - 1 = Z.lval g * (Z.lval h - 1) + (Z.lval g - 1) by
    noncomm_ring]
  exact ((dp_of_inK hg).mul0 hh).add hg

variable (Z v) in
/-- `K_v(n)` as a subgroup. -/
def Ksub (n : ℕ) : Subgroup (Z.Gv v) where
  carrier := {g | Dp v n (Z.lval g - 1)}
  one_mem' := by simpa using dp_zero (Z := Z) (v := v) n
  mul_mem' := dp_sub_one_mul
  inv_mem' := dp_sub_one_inv

theorem mem_Ksub {n : ℕ} {g : Z.Gv v} : g ∈ Ksub Z v n ↔ Z.InK v n g := Iff.rfl

theorem mem_Ksub0 {g : Z.Gv v} : g ∈ Ksub Z v 0 ↔ Dp v 0 (Z.lval g) :=
  ⟨dp_of_inK, fun h ↦ h.sub dp_one⟩

theorem Ksub_anti {m n : ℕ} (h : m ≤ n) : Ksub Z v n ≤ Ksub Z v m :=
  fun _ hg ↦ Dp.mono hg (Int.ofNat_le.2 h)

theorem conj_sub_one (c g : Z.Gv v) :
    Z.lval (c * g * c⁻¹) - 1 = Z.lval c * (Z.lval g - 1) * Z.lval c⁻¹ := by
  rw [mul_sub, sub_mul, mul_one, lval_mul_inv]; rfl

theorem conj_mem_Ksub {n : ℕ} {c g : Z.Gv v} (hc : c ∈ Ksub Z v 0) (hg : g ∈ Ksub Z v n) :
    c * g * c⁻¹ ∈ Ksub Z v n := by
  change Dp v n _
  rw [conj_sub_one]
  exact ((mem_Ksub0.1 hc).mul0 hg).mul0' (dp_inv (mem_Ksub0.1 hc))

theorem inv_mul_mem_Ksub {n : ℕ} {c g : Z.Gv v} (hc : Dp v 0 (Z.lval c))
    (h : Dp v n (Z.lval g - Z.lval c)) : c⁻¹ * g ∈ Ksub Z v n := by
  change Dp v n _
  rw [lval_mul, ← lval_inv_mul c, ← mul_sub]
  exact (dp_inv hc).mul0 h

theorem dp_sub_of_inv_mul {n : ℕ} {c g : Z.Gv v} (hc : Dp v 0 (Z.lval c))
    (h : c⁻¹ * g ∈ Ksub Z v n) : Dp v n (Z.lval g - Z.lval c) := by
  have : Z.lval g - Z.lval c = Z.lval c * (Z.lval (c⁻¹ * g) - 1) := by
    rw [mul_sub, mul_one, ← lval_mul, mul_inv_cancel_left]
  rw [this]; exact hc.mul0 h

/-! ## Finiteness of quotients -/

/-- Finitely many elements of `O` meet every class modulo `n`. -/
theorem exists_reps {n : ℕ} (hn : n ≠ 0) :
    ∃ T : Finset Z.D, ∀ y ∈ Z.O, ∃ t ∈ T, Z.InNO n (y - t) := by
  classical
  let A := Z.O.toAddSubgroup
  have : AddGroup.FG A := (AddGroup.fg_iff_addSubgroup_fg _).2
    ((Submodule.fg_iff_addSubgroup_fg _).1 Z.maxO.1.fg)
  have := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg (A := A) hn
  have := Fintype.ofFinite (A ⧸ (nsmulAddMonoidHom (α := A) n).range)
  refine ⟨Finset.univ.image fun q : A ⧸ (nsmulAddMonoidHom (α := A) n).range ↦ (q.out : Z.D),
    fun y hy ↦ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientAddGroup.mk ⟨y, hy⟩)), ?_⟩⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq'
    (QuotientAddGroup.mk (s := (nsmulAddMonoidHom (α := A) n).range) (⟨y, hy⟩ : A)))
  refine ⟨w, w.2, ?_⟩
  have := congrArg Subtype.val hw
  simp only [nsmulAddMonoidHom_apply, AddSubgroupClass.coe_nsmul, AddSubgroup.coe_add,
    NegMemClass.coe_neg] at this
  rw [natCast_zsmul, this, sub_eq_neg_add]

theorem exists_index (n : ℕ) : ∃ T : Finset (Z.Gv v), ∀ g ∈ Ksub Z v 0, ∃ c ∈ T,
    c⁻¹ * g ∈ Ksub Z v n := by
  classical
  have hN : nv v ^ n ≠ 0 := pow_ne_zero _ (nv_ne_zero v)
  obtain ⟨T, hT⟩ := exists_reps (Z := Z) hN
  let P : Z.D → Z.Gv v → Prop := fun t g ↦ g ∈ Ksub Z v 0 ∧ Dp v n (Z.lval g - Z.loc v t)
  refine ⟨T.image fun t ↦ if h : ∃ g, P t g then h.choose else 1, fun g hg ↦ ?_⟩
  obtain ⟨y, hy, hd⟩ := exists_near (mem_Ksub0.1 hg) n
  obtain ⟨t, ht, he⟩ := hT y hy
  have hg' : Dp v n (Z.lval g - Z.loc v t) := by
    rw [← sub_add_sub_cancel _ (Z.loc v y), ← map_sub]
    exact hd.add (((inNO_iff' hN _).1 he v).mono (Int.ofNat_le.2 (le_ordN_nv_pow v n)))
  have hP : ∃ g, P t g := ⟨g, hg, hg'⟩
  refine ⟨hP.choose, Finset.mem_image.2 ⟨t, ht, dite_eq_left hP⟩, ?_⟩
  obtain ⟨hc, hc'⟩ := hP.choose_spec
  exact inv_mul_mem_Ksub (mem_Ksub0.1 hc) (by simpa using hg'.sub hc')

/-! ## Global groups -/

theorem mem_gamma' (g : Z.G) : g ∈ arith Z.φ Z.maxO.1 ∅ ↔ val g ∈ Z.O := by
  change InOS Z.O ∅ (val g) ∧ InOS Z.O ∅ (val g⁻¹) ↔ _
  rw [inOS_empty_iff, inOS_empty_iff, val_inv]
  exact ⟨And.left, fun h ↦ ⟨h, inv_mem_O h (nrdQ_val g)⟩⟩

theorem elt_mem (g : Z.Gamma) : Z.elt g ∈ Z.O := (mem_gamma' _).1 g.2

theorem inNO_iff_Ksub {n : ℕ} (hn : n ≠ 0) (g : Z.G) :
    Z.InNO n (val g - 1) ↔ ∀ v, Z.toLoc v g ∈ Ksub Z v (ordN v n) := by
  simp [inNO_iff' hn, mem_Ksub, Setup.InK, inOv_iff]

variable (Z) in
/-- `Γ(n)`. -/
def congSub (n : ℕ) : Subgroup Z.Gamma :=
  (⨅ v : Place, (Ksub Z v (ordN v n)).comap (Z.toLoc v)).subgroupOf _

theorem mem_congSub' {n : ℕ} {g : Z.Gamma} :
    g ∈ congSub Z n ↔ ∀ v, Z.toLoc v g ∈ Ksub Z v (ordN v n) := by
  simp [congSub, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]

theorem mem_congSub {n : ℕ} (hn : n ≠ 0) {g : Z.Gamma} :
    g ∈ congSub Z n ↔ Z.InNO n (Z.elt g - 1) := by
  rw [mem_congSub', inNO_iff_Ksub hn]

theorem toLoc_mem_Ksub0 (g : Z.Gamma) : Z.toLoc v g ∈ Ksub Z v 0 :=
  mem_Ksub0.2 (dp_loc (elt_mem g))

theorem congSub_normal (n : ℕ) : (congSub Z n).Normal := ⟨fun g hg c ↦ by
  rw [mem_congSub'] at *
  intro v
  simpa using conj_mem_Ksub (toLoc_mem_Ksub0 c) (hg v)⟩

theorem congSub_finiteIndex {n : ℕ} (hn : n ≠ 0) : (congSub Z n).FiniteIndex := by
  classical
  obtain ⟨T, hT⟩ := exists_reps (Z := Z) hn
  choose t ht ht' using fun g : Z.Gamma ↦ hT _ (elt_mem g)
  let f : Z.Gamma → T := fun g ↦ ⟨t g, ht g⟩
  let s : T → Z.Gamma := fun a ↦ if h : ∃ g, f g = a then h.choose else 1
  have : Finite (Z.Gamma ⧸ congSub Z n) := by
    refine Finite.of_surjective (fun a : T ↦ (QuotientGroup.mk (s a) : Z.Gamma ⧸ congSub Z n))
      fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H g => ?_
    have h : ∃ g', f g' = f g := ⟨g, rfl⟩
    refine ⟨f g, QuotientGroup.eq.2 ?_⟩
    have hs : f (s (f g)) = f g := by simp only [s, dite_eq_left h]; exact h.choose_spec
    have he : t (s (f g)) = t g := congrArg Subtype.val hs
    rw [mem_congSub']
    intro v
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    refine inv_mul_mem_Ksub (dp_loc (elt_mem _)) ?_
    have := ((inNO_iff' hn _).1 (ht' g) v).sub ((inNO_iff' hn _).1 (ht' (s (f g))) v)
    rw [he] at this
    simpa using this
  exact Subgroup.finiteIndex_of_finite_quotient

end

end KernelCore.Ord
end
