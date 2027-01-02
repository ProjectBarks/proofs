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

public import SuperApproximation.Algebraic.Envelope

/-!
# The centroid of a semisimple Lie algebra over `ℚ`

The operators commuting with `ad` form a product of number fields, and the algebra generated
by `ad` is their centralizer.
-/

@[expose] public section

set_option linter.all false

open Module Finset

namespace ModelSetup

noncomputable section

/-! ### Decomposition of reduced finite algebras -/

/-- A decomposition of a ring into number fields. -/
structure FDec (A : Type) [Ring A] where
  r : ℕ
  K : Fin r → Type
  [field : ∀ i, Field (K i)]
  [nf : ∀ i, NumberField (K i)]
  E : A ≃+* ∀ i, K i

attribute [instance] FDec.field FDec.nf

theorem nf_of_surj {A K : Type} [CommRing A] [Module ℚ A] [IsScalarTower ℚ A A]
    [Module.Finite ℚ A] [Field K] (g : A →+* K) (hg : Function.Surjective g) : NumberField K := by
  let φ : ℚ →+* K :=
    { toFun := fun c => g (c • (1 : A))
      map_one' := by simp
      map_mul' := fun a b => by rw [← map_mul, smul_mul_smul_comm, mul_one]
      map_zero' := by simp
      map_add' := fun a b => by rw [add_smul, map_add] }
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  have : FiniteDimensional ℚ K := Module.Finite.of_surjective g.toAddMonoidHom.toRatLinearMap hg
  exact {}

theorem nonempty_fdec (A : Type) [CommRing A] [Module ℚ A] [IsScalarTower ℚ A A]
    [Module.Finite ℚ A] [IsReduced A] : Nonempty (FDec A) := by
  have := IsArtinianRing.of_finite ℚ A
  letI : ∀ I : MaximalSpectrum A, Field (A ⧸ I.asIdeal) := fun I => Ideal.Quotient.field _
  haveI : ∀ I : MaximalSpectrum A, NumberField (A ⧸ I.asIdeal) := fun I =>
    nf_of_surj (Ideal.Quotient.mk I.asIdeal) Ideal.Quotient.mk_surjective
  have := Fintype.ofFinite (MaximalSpectrum A)
  let e := Fintype.equivFin (MaximalSpectrum A)
  exact ⟨⟨_, fun i => A ⧸ (e.symm i).asIdeal,
    (IsArtinianRing.equivPi A).toRingEquiv.trans (RingEquiv.piCongrLeft (fun I => A ⧸ I.asIdeal) e.symm).symm⟩⟩

namespace FDec
variable {A : Type} [Ring A] (C : FDec A)

/-- Inclusion of a factor. -/
def inc (i : Fin C.r) : C.K i →+ A :=
  C.E.symm.toAddMonoidHom.comp (AddMonoidHom.single C.K i)

theorem E_inc (i : Fin C.r) (x : C.K i) : C.E (C.inc i x) = Pi.single i x := by simp [inc]

theorem inc_mul (i : Fin C.r) (x y : C.K i) : C.inc i (x * y) = C.inc i x * C.inc i y :=
  C.E.injective (by simp only [map_mul, E_inc, Pi.single_mul])

theorem inc_ne (i : Fin C.r) : C.inc i 1 ≠ 0 := fun h => by
  have := congrFun (congrArg C.E h) i
  simp [E_inc] at this

theorem inc_mul_inc {i j : Fin C.r} (h : i ≠ j) (x : C.K i) (y : C.K j) :
    C.inc i x * C.inc j y = 0 := C.E.injective (by
  rw [map_mul, E_inc, E_inc, map_zero]; ext l
  by_cases hl : l = i
  · subst hl; simp [h]
  · simp [hl])

theorem sum_inc (y : A) : ∑ i, C.inc i (C.E y i) = y := C.E.injective (by
  rw [map_sum]; simp only [E_inc]; exact Finset.univ_sum_single _)

end FDec

/-! ### The centroid -/

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]

variable (L) in
/-- `ad` as a linear map. -/
def adL : L →ₗ[ℚ] Module.End ℚ L where
  toFun x := { toFun := fun y => ⁅x, y⁆, map_add' := lie_add x, map_smul' := fun c y => lie_smul c x y }
  map_add' x y := LinearMap.ext fun z => add_lie x y z
  map_smul' c x := LinearMap.ext fun z => smul_lie c x z

@[simp] theorem adL_apply (x y : L) : adL L x y = ⁅x, y⁆ := rfl

theorem adL_lie (x y : L) : adL L ⁅x, y⁆ = adL L x * adL L y - adL L y * adL L x :=
  LinearMap.ext fun z => lie_lie x y z

/-- `c` lies in the centroid. -/
def IsCtr (c : Module.End ℚ L) : Prop := ∀ x y : L, c ⁅x, y⁆ = ⁅x, c y⁆

theorem isCtr_iff {c : Module.End ℚ L} : IsCtr c ↔ ∀ x, c * adL L x = adL L x * c :=
  ⟨fun h x => LinearMap.ext (h x), fun h x y => LinearMap.congr_fun (h x) y⟩

theorem IsCtr.left {c : Module.End ℚ L} (hc : IsCtr c) (x y : L) : c ⁅x, y⁆ = ⁅c x, y⁆ := by
  rw [← lie_skew, map_neg, hc, lie_skew]

variable (L) in
/-- The centroid. -/
def ctr : Subalgebra ℚ (Module.End ℚ L) where
  carrier := {c | IsCtr c}
  mul_mem' ha hb x y := by
    rw [Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  add_mem' ha hb x y := by rw [LinearMap.add_apply, LinearMap.add_apply, ha, hb, lie_add]
  algebraMap_mem' r x y := by simp

theorem mem_ctr {c : Module.End ℚ L} : c ∈ ctr L ↔ IsCtr c := Iff.rfl

theorem ctr_apply (c : ctr L) (x y : L) : (c : Module.End ℚ L) ⁅x, y⁆ = ⁅x, (c : Module.End ℚ L) y⁆ :=
  c.2 x y

variable [LieAlgebra.IsKilling ℚ L] [FiniteDimensional ℚ L]

theorem eq_zero_of_lie {x : L} (h : ∀ y : L, ⁅x, y⁆ = 0) : x = 0 := by
  refine (LieAlgebra.IsKilling.killingForm_nondegenerate ℚ L).1 _ fun y ↦ ?_
  have had : LieModule.toEnd ℚ L L x = 0 := LinearMap.ext h
  rw [LieModule.traceForm_apply_apply, had]
  simp

theorem adL_inj : Function.Injective (adL L) :=
  (injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_lie (LinearMap.congr_fun hx)

/-- Induction on brackets. -/
theorem lie_ind {P : L → Prop} (h : ∀ x y : L, P ⁅x, y⁆) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : ℚ) x, P x → P (c • x)) (x : L) : P x := by
  have : Submodule.span ℚ {z | ∃ x y : L, z = ⁅x, y⁆} = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
      inferInstance
    have hvanish (y z : L) : φ ⁅y, z⁆ = 0 := by
      have := Submodule.mem_map_of_mem (f := φ)
        (Submodule.subset_span (R := ℚ) (s := {z | ∃ x y : L, z = ⁅x, y⁆}) ⟨y, z, rfl⟩)
      rw [hmap] at this
      simpa using this
    have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℚ L
    obtain ⟨x, hx⟩ : ∃ x : L, ∀ y, killingForm ℚ L x y = φ y :=
      ⟨(killingForm ℚ L).toDual hnd |>.symm φ, fun y ↦
        LinearMap.BilinForm.apply_toDual_symm_apply φ y⟩
    have hx0 : x = 0 := eq_zero_of_lie fun y => hnd.1 _ fun z ↦ by
      rw [LieModule.traceForm_apply_lie_apply ℚ L L x y z, hx, hvanish]
    exact hφ (by ext y; rw [← hx, hx0]; simp)
  have hx : x ∈ Submodule.span ℚ {z | ∃ x y : L, z = ⁅x, y⁆} := this ▸ trivial
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨x, y, rfl⟩ := hz; exact h x y
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem ext_of_lie {W : Type*} [AddCommGroup W] [Module ℚ W] {g g' : L →ₗ[ℚ] W}
    (h : ∀ x y : L, g ⁅x, y⁆ = g' ⁅x, y⁆) : g = g' :=
  LinearMap.ext (lie_ind h (by simp) (fun x y hx hy => by simp [hx, hy])
    fun c x hx => by simp [hx])

theorem IsCtr.comm {c c' : Module.End ℚ L} (hc : IsCtr c) (hc' : IsCtr c') : c * c' = c' * c :=
  ext_of_lie fun x y => by
    simp only [Module.End.mul_apply]
    rw [hc', hc.left, hc.left, hc']

instance : IsMulCommutative (ctr L) := ⟨⟨fun a b => Subtype.ext (IsCtr.comm a.2 b.2)⟩⟩

open scoped IsMulCommutative

/-- An ideal from a stable subspace. -/
def mkIdl (W : Submodule ℚ L) (hW : ∀ x : L, ∀ w ∈ W, ⁅x, w⁆ ∈ W) : LieIdeal ℚ L :=
  { W with lie_mem := fun {x w} hw => hW x w hw }

theorem IsCtr.eq_zero {c : Module.End ℚ L} (hc : IsCtr c) (h : c * c = 0) : c = 0 := by
  let I := mkIdl (LinearMap.range c) (by rintro x _ ⟨w, rfl⟩; exact ⟨⁅x, w⁆, hc x w⟩)
  have : IsLieAbelian I := ⟨fun a b => by
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    apply Subtype.ext
    change ⁅(a : L), (b : L)⁆ = 0
    rw [← hx, ← hy, ← hc.left, ← hc, ← Module.End.mul_apply, h]; rfl⟩
  have hI := LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian I
  ext x
  have : c x ∈ I := ⟨x, rfl⟩
  rwa [hI] at this

instance : IsReduced (ctr L) := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun c hc =>
  Subtype.ext (IsCtr.eq_zero c.2 (by rw [sq] at hc; exact congrArg Subtype.val hc))

variable (L) in
/-- The decomposition of the centroid into number fields. -/
def cdec : FDec (ctr L) := (nonempty_fdec (ctr L)).some

/-- The action of a factor of the centroid. -/
def cinc (i : Fin (cdec L).r) : (cdec L).K i →ₗ[ℚ] Module.End ℚ L :=
  ((ctr L).val.toAddMonoidHom.comp ((cdec L).inc i)).toRatLinearMap

theorem cinc_apply (i : Fin (cdec L).r) (a : (cdec L).K i) :
    cinc i a = ((cdec L).inc i a : ctr L) := rfl

theorem isCtr_cinc (i : Fin (cdec L).r) (a : (cdec L).K i) : IsCtr (cinc i a) :=
  ((cdec L).inc i a).2

theorem cinc_mul (i : Fin (cdec L).r) (a b : (cdec L).K i) :
    cinc i (a * b) = cinc i a * cinc i b := by
  rw [cinc_apply, FDec.inc_mul]; rfl

theorem cinc_ne (i : Fin (cdec L).r) : cinc i 1 ≠ 0 := fun h => (cdec L).inc_ne i (Subtype.ext h)

theorem cinc_orth {i j : Fin (cdec L).r} (h : i ≠ j) : cinc i 1 * cinc j 1 = 0 :=
  congrArg Subtype.val ((cdec L).inc_mul_inc h 1 1)

theorem sum_cinc (c : ctr L) : ∑ i, cinc i ((cdec L).E c i) = c := by
  conv_rhs => rw [← (cdec L).sum_inc c]
  simp [cinc_apply]

theorem sum_cinc_one : ∑ i, cinc (L := L) i 1 = 1 := by
  simpa using sum_cinc (1 : ctr L)

/-! ### The enveloping algebra -/

theorem complRed_adL : ComplRed (adL L) := fun W hW =>
  let I := mkIdl W hW
  ⟨(I.killingCompl : Submodule ℚ L), LieSubmodule.isCompl_toSubmodule.2 I.isCompl_killingCompl,
    fun _ _ hw => I.killingCompl.lie_mem hw⟩

theorem one_mem_envE_adL : (1 : Module.End ℚ L) ∈ envE (adL L) :=
  one_mem_envE complRed_adL fun w hw => eq_zero_of_lie fun y => by
    rw [← lie_skew, show ⁅y, w⁆ = 0 from hw y, neg_zero]

theorem mem_envE_of_algE {a : Module.End ℚ L} (ha : a ∈ algE (adL L)) : a ∈ envE (adL L) := by
  simpa using mul_mem_envE_of_algE ha one_mem_envE_adL

theorem adL_mem_wsp_two (x : L) : adL L x ∈ wsp (adL L) 2 :=
  lie_ind (P := fun x => adL L x ∈ wsp (adL L) 2) (fun x y => by
      rw [adL_lie]
      exact sub_mem (mul_mem_wsp_succ x (mem_wsp_one y)) (mul_mem_wsp_succ y (mem_wsp_one x)))
    (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) x

theorem isCtr_comm_envE {c a : Module.End ℚ L} (hc : IsCtr c) (ha : a ∈ envE (adL L)) :
    a * c = c * a := (comm_algE (isCtr_iff.1 hc) (envE_le_algE ha)).symm

/-- The centralizer of the factors of the centroid is generated by `ad`. -/
theorem mem_envE_of_comm {y : Module.End ℚ L}
    (hy : ∀ i a, y * cinc i a = cinc i a * y) : y ∈ envE (adL L) :=
  mem_envE_of_algE (mem_algE_of_comm complRed_adL fun c hc => by
    have := sum_cinc (⟨c, isCtr_iff.2 hc⟩ : ctr L)
    change _ = c at this
    rw [← this, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => hy i _)

end

end ModelSetup
