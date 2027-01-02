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

public import SuperApproximation.Affine.Local
public import SuperApproximation.Algebraic.Centroid

/-!
# The `LieModel` of a semisimple Lie algebra over `ℚ`

Given an embedding `amb` of a nonzero semisimple Lie algebra `L` into `ι → ℚ` whose integral
points are closed under the bracket, `lframe` builds a `LieModel` for `L`. Its lattice
consists of the `x` such that `amb (o x)` is integral for every integral `o` in the centroid.
-/

@[expose] public section

set_option linter.all false

open Module Finset Matrix Shared
open scoped NumberField
open Expansion (sint)

namespace ModelSetup

noncomputable section

/-! ### Matrices of operators -/

section Mat
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {D : ℕ} (e : QVec D ≃ₗ[ℚ] V)

/-- The matrix of an operator in the coordinates `e`. -/
def matE : Module.End ℚ V ≃ₐ[ℚ] QMat D :=
  (e.symm.conjAlgEquiv ℚ).trans LinearMap.toMatrixAlgEquiv'

theorem matE_mulVec (T : Module.End ℚ V) (x : QVec D) : e (matE e T *ᵥ x) = T (e x) := by
  change e (LinearMap.toMatrix' (e.symm.conj T) *ᵥ x) = _
  rw [LinearMap.toMatrix'_mulVec]; simp

theorem matE_symm_apply (A : QMat D) (x : QVec D) : (matE e).symm A (e x) = e (A *ᵥ x) := by
  rw [← matE_mulVec, AlgEquiv.apply_symm_apply]

theorem eq_matE {T : Module.End ℚ V} {A : QMat D} (h : ∀ x, e (A *ᵥ x) = T (e x)) :
    A = matE e T := mat_ext_mulVec fun x => e.injective ((h x).trans (matE_mulVec e T x).symm)

theorem trace_matE (T : Module.End ℚ V) : (matE e T).trace = LinearMap.trace ℚ V T := by
  change (LinearMap.toMatrix' (e.symm.conj T)).trace = _
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix', LinearMap.trace_conj']

theorem mat_apply_eq (A : QMat D) (i j : Fin D) : A i j = (A *ᵥ Pi.single j 1) i := by simp

theorem single_mem (S : Subring ℚ) (j i : Fin D) : (Pi.single j 1 : QVec D) i ∈ S := by
  rw [Pi.single_apply]; split_ifs
  exacts [S.one_mem, S.zero_mem]

theorem mulVec_mem (S : Subring ℚ) {A : QMat D} {x : QVec D} (hA : ∀ i j, A i j ∈ S)
    (hx : ∀ i, x i ∈ S) (i : Fin D) : (A *ᵥ x) i ∈ S :=
  show ∑ j, A i j * x j ∈ S from S.sum_mem fun j _ => S.mul_mem (hA i j) (hx j)

theorem mat_mem_of_mulVec (S : Subring ℚ) {A : QMat D}
    (h : ∀ x : QVec D, (∀ i, x i ∈ S) → ∀ i, (A *ᵥ x) i ∈ S) (i j : Fin D) : A i j ∈ S := by
  rw [mat_apply_eq A]; exact h _ (single_mem S j) i

end Mat

/-- The integers inside `ℚ`. -/
def zq : Subring ℚ where
  carrier := {x | x.den = 1}
  mul_mem' {a b} ha hb := by
    obtain ⟨a, rfl⟩ := (den_one_iff a).1 ha; obtain ⟨b, rfl⟩ := (den_one_iff b).1 hb
    exact (den_one_iff _).2 ⟨a * b, by push_cast; rfl⟩
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    obtain ⟨a, rfl⟩ := (den_one_iff a).1 ha; obtain ⟨b, rfl⟩ := (den_one_iff b).1 hb
    exact (den_one_iff _).2 ⟨a + b, by push_cast; rfl⟩
  zero_mem' := rfl
  neg_mem' {a} ha := by
    obtain ⟨a, rfl⟩ := (den_one_iff a).1 ha
    exact (den_one_iff _).2 ⟨-a, by push_cast; rfl⟩

theorem mem_zq {x : ℚ} : x ∈ zq ↔ x.den = 1 := Iff.rfl

theorem exists_zsmul_ob {K : Type} [Field K] [NumberField K] (a : 𝓞 K) :
    ∃ z : Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ,
      (a : K) = ∑ k, z k • NumberField.integralBasis K k := by
  refine ⟨fun k => (NumberField.RingOfIntegers.basis K).repr a k, ?_⟩
  have := congrArg (algebraMap (𝓞 K) K) ((NumberField.RingOfIntegers.basis K).sum_repr a)
  rw [map_sum] at this
  simp only [map_zsmul, ← NumberField.integralBasis_apply] at this
  exact this.symm

/-! ### The frame -/

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {ι : Type} [Fintype ι]

/-- `o` is an integral element of a factor of the centroid. -/
def IsOInt [LieAlgebra.IsKilling ℚ L] [FiniteDimensional ℚ L] (o : Module.End ℚ L) : Prop :=
  ∃ (i : Fin (cdec L).r) (a : 𝓞 ((cdec L).K i)), o = cinc i a

/-- A `LieModel` for `L` with lattice induced by `amb`. -/
structure LFrame [LieAlgebra.IsKilling ℚ L] [FiniteDimensional ℚ L]
    (amb : L →ₗ[ℚ] (ι → ℚ)) where
  𝔤 : LieModel
  e : QVec 𝔤.D ≃ₗ[ℚ] L
  ad_eq : ∀ x, 𝔤.ad x = matE e (adL L (e x))
  mem_E : ∀ T, matE e T ∈ 𝔤.E ↔ T ∈ envE (adL L)
  lat : ∀ (q₀ : ℕ), 1 ≤ q₀ → ∀ x, (∀ i, x i ∈ sint q₀) ↔
    ∀ o, IsOInt o → ∀ j, amb (o (e x)) j ∈ sint q₀
  lat_int : ∀ x, IntV x ↔ ∀ o, IsOInt o → ∀ j, (amb (o (e x)) j).den = 1

variable [LieAlgebra.IsKilling ℚ L] [FiniteDimensional ℚ L]

/-- Index of an integral basis of the centroid. -/
abbrev OIdx (L : Type) [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsKilling ℚ L]
    [FiniteDimensional ℚ L] : Type := Σ i : Fin (cdec L).r, Free.ChooseBasisIndex ℤ (𝓞 ((cdec L).K i))

/-- An element of an integral basis of the centroid. -/
def obas (k : OIdx L) : Module.End ℚ L := cinc k.1 (NumberField.integralBasis _ k.2)

theorem isOInt_obas (k : OIdx L) : IsOInt (obas k) :=
  ⟨k.1, NumberField.RingOfIntegers.basis _ k.2, by rw [obas, NumberField.integralBasis_apply]⟩

theorem IsOInt.isCtr {o : Module.End ℚ L} (h : IsOInt o) : IsCtr o := by
  obtain ⟨i, a, rfl⟩ := h; exact isCtr_cinc i a

/-- The embedding `x ↦ (amb (o x))_o`. -/
def oEmb (amb : L →ₗ[ℚ] (ι → ℚ)) : L →ₗ[ℚ] (OIdx L × ι → ℚ) where
  toFun x k := amb (obas k.1 x) k.2
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

theorem oEmb_mem_iff (amb : L →ₗ[ℚ] (ι → ℚ)) (S : Subring ℚ) (x : L) :
    (∀ k, oEmb amb x k ∈ S) ↔ ∀ o, IsOInt o → ∀ j, amb (o x) j ∈ S := by
  refine ⟨fun h o ho j => ?_, fun h k => h _ (isOInt_obas k.1) k.2⟩
  obtain ⟨i, a, rfl⟩ := ho
  obtain ⟨z, hz⟩ := exists_zsmul_ob a
  rw [hz]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply]
  exact S.sum_mem fun k _ => S.zsmul_mem (h (⟨i, k⟩, j)) _

theorem lat_amb_mem (amb : L →ₗ[ℚ] (ι → ℚ)) (S : Subring ℚ) {x : L}
    (h : ∀ o, IsOInt o → ∀ j, amb (o x) j ∈ S) (j : ι) : amb x j ∈ S := by
  have : x = ∑ i, cinc i 1 x := by
    rw [← LinearMap.sum_apply, sum_cinc_one]; rfl
  rw [this, map_sum, Finset.sum_apply]
  exact S.sum_mem fun i _ => h _ ⟨i, 1, by simp⟩ j

theorem oEmb_inj {amb : L →ₗ[ℚ] (ι → ℚ)} (hamb : Function.Injective amb) :
    Function.Injective (oEmb amb) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => hamb ?_
  rw [map_zero]
  ext j
  have key : ∀ i, amb (cinc i 1 x) j = 0 := fun i => by
    rw [← (NumberField.integralBasis ((cdec L).K i)).sum_repr 1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply]
    refine sum_eq_zero fun k _ => ?_
    rw [show amb (cinc i (NumberField.integralBasis _ k) x) j = 0 from congrFun hx (⟨i, k⟩, j),
      smul_zero]
  have : x = ∑ i, cinc i 1 x := by rw [← LinearMap.sum_apply, sum_cinc_one]; rfl
  rw [this, map_sum, Finset.sum_apply]
  exact sum_eq_zero fun i _ => key i

theorem nonempty_lframe [Nontrivial L] {amb : L →ₗ[ℚ] (ι → ℚ)} (hamb : Function.Injective amb)
    (hbr : ∀ x y : L, (∀ j, (amb x j).den = 1) → (∀ j, (amb y j).den = 1) →
      ∀ j, (amb ⁅x, y⁆ j).den = 1) : Nonempty (LFrame amb) := by
  let C := coord (LinearMap.range (oEmb amb))
  let e : QVec C.n ≃ₗ[ℚ] L :=
    (LinearEquiv.ofBijective (C.emb.codRestrict _ C.emb_mem) ⟨fun x y h => by
      have := congrArg (fun z : LinearMap.range (oEmb amb) => C.co z) h
      simpa [C.co_emb] using this, fun z => ⟨C.co z, Subtype.ext (C.emb_co _ z.2)⟩⟩).trans
      (LinearEquiv.ofInjective _ (oEmb_inj hamb)).symm
  have he : ∀ x, oEmb amb (e x) = C.emb x := fun x =>
    LinearEquiv.ofInjective_symm_apply (h := oEmb_inj hamb) _ _
  have hlat : ∀ x, IntV x ↔ ∀ o, IsOInt o → ∀ j, (amb (o (e x)) j).den = 1 := fun x => by
    rw [C.int, ← he]; exact oEmb_mem_iff amb zq _
  have hmat : ∀ T : Module.End ℚ L, (∀ x : L, (∀ o, IsOInt o → ∀ j, (amb (o x) j).den = 1) →
      ∀ o, IsOInt o → ∀ j, (amb (o (T x)) j).den = 1) → IntM (matE e T) := fun T hT =>
    mat_mem_of_mulVec zq fun x hx => (hlat _).2 (by rw [matE_mulVec]; exact hT _ ((hlat x).1 hx))
  let ad : QVec C.n →ₗ[ℚ] QMat C.n := (matE e).toLinearMap ∘ₗ adL L ∘ₗ e.toLinearMap
  have had : ∀ x, ad x = matE e (adL L (e x)) := fun _ => rfl
  let sc : ∀ i, (cdec L).K i →ₗ[ℚ] QMat C.n := fun i => (matE e).toLinearMap ∘ₗ cinc i
  have hsc : ∀ i a, sc i a = matE e (cinc i a) := fun _ _ => rfl
  have hE : ∀ T, (∀ i a, matE e T * sc i a = sc i a * matE e T) ↔ T ∈ envE (adL L) := fun T => by
    simp only [hsc, ← map_mul, (matE e).injective.eq_iff]
    exact ⟨mem_envE_of_comm, fun h i a => isCtr_comm_envE (isCtr_cinc i a) h⟩
  obtain ⟨R, hR, hsp⟩ := exists_wsp_eq (adL_mem_wsp_two (L := L))
  refine ⟨⟨{ D := C.n
             D_pos := by rw [← finrank_fin_fun ℚ (n := C.n), e.finrank_eq]; exact finrank_pos
             ad := ad
             alt := fun x => e.injective (by rw [had, matE_mulVec]; simp)
             jacobi := fun x y => by
               rw [had, had, had, matE_mulVec, adL_apply, adL_lie, map_sub, map_mul, map_mul]
             kill := fun h => ?_
             ad_int := fun x hx => hmat (adL L (e x)) fun y hy o ho j => by
               rw [adL_apply, ho.isCtr]
               exact hbr _ _ (lat_amb_mem amb zq ((hlat x).1 hx)) (hy o ho) j
             r := (cdec L).r
             K := (cdec L).K
             sc := sc
             sc_mul := fun i a b => by rw [hsc, hsc, hsc, cinc_mul, map_mul]
             sc_ne := fun i h => cinc_ne i ((map_eq_zero_iff _ (matE e).injective).1 h)
             sc_orth := fun i j h => by rw [hsc, hsc, ← map_mul, cinc_orth h, map_zero]
             sc_sum := by simp only [hsc, ← map_sum, sum_cinc_one, map_one]
             sc_ad := fun i a x => by
               rw [hsc, had, had, matE_mulVec, ← map_mul]
               exact congrArg _ (LinearMap.ext ((isCtr_cinc i a).left (e x)))
             sc_int := fun i a => hmat _ fun y hy o ho j => ?_
             gen_ad := ⟨R, hR, fun y hy => ?_⟩ }, e, had, hE, fun q₀ hq x => ?_, hlat⟩⟩
  · obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine hv (e.map_eq_zero_iff.1 ((LieAlgebra.IsKilling.killingForm_nondegenerate ℚ L).1 _
      fun y => ?_))
    have hk : ∀ i j, killing ad i j = killingForm ℚ L (e (Pi.single i 1)) (e (Pi.single j 1)) :=
      fun i j => by
        change (ad _ * ad _).trace = _
        rw [had, had, ← map_mul, trace_matE]; rfl
    obtain ⟨w, rfl⟩ := e.surjective y
    have : v ⬝ᵥ killing ad *ᵥ w = killingForm ℚ L (e v) (e w) := by
      conv_rhs => rw [pi_eq_sum_univ' v, pi_eq_sum_univ' w]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dotProduct,
        mulVec, hk, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [← this, dotProduct_mulVec, h0, zero_dotProduct]
  · obtain ⟨i', a', rfl⟩ := ho
    rw [← Module.End.mul_apply, cinc_apply, cinc_apply, ← Subalgebra.coe_mul]
    by_cases h : i' = i
    · subst h
      rw [← FDec.inc_mul]
      exact hy _ ⟨i', a' * a, by rw [cinc_apply]; push_cast; rfl⟩ j
    · rw [(cdec L).inc_mul_inc h]; simp
  · obtain ⟨T, rfl⟩ := (matE e).surjective y
    have := hsp ((hE T).1 hy)
    have hle : wsp (adL L) R ≤ (Submodule.span ℚ (adWords ad R)).comap (matE e).toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨t, rfl⟩
        refine Submodule.subset_span ⟨fun k => e.symm (t k), ?_⟩
        change matE e _ = _
        rw [wpr, map_list_prod, List.map_ofFn]
        congr 2; ext k : 1; simp [had])
    exact hle this
  · rw [← oEmb_mem_iff, he]
    exact ⟨C.emb_sint, fun h => by simpa [C.co_emb] using C.co_sint hq (C.emb_mem x) h⟩

/-- The chosen frame. -/
def lframe [Nontrivial L] {amb : L →ₗ[ℚ] (ι → ℚ)} (hamb : Function.Injective amb)
    (hbr : ∀ x y : L, (∀ j, (amb x j).den = 1) → (∀ j, (amb y j).den = 1) →
      ∀ j, (amb ⁅x, y⁆ j).den = 1) : LFrame amb := (nonempty_lframe hamb hbr).some

namespace LFrame
variable {amb : L →ₗ[ℚ] (ι → ℚ)} (F : LFrame amb)

/-- The matrix of an operator. -/
abbrev mat : Module.End ℚ L ≃ₐ[ℚ] QMat F.𝔤.D := matE F.e

theorem mat_mulVec (T : Module.End ℚ L) (x : QVec F.𝔤.D) : F.e (F.mat T *ᵥ x) = T (F.e x) :=
  matE_mulVec _ _ _

theorem e_ad (x y : QVec F.𝔤.D) : F.e (F.𝔤.ad x *ᵥ y) = ⁅F.e x, F.e y⁆ := by
  rw [F.ad_eq, matE_mulVec]; rfl

theorem mem_E' (A : QMat F.𝔤.D) : A ∈ F.𝔤.E ↔ F.mat.symm A ∈ envE (adL L) := by
  rw [← F.mem_E, AlgEquiv.apply_symm_apply]

theorem isAut_mat {T : Module.End ℚ L} (hT : T ∈ envE (adL L))
    (h : ∀ x y : L, T ⁅x, y⁆ = ⁅T x, T y⁆) : F.𝔤.IsAut (F.mat T) :=
  ⟨(F.mem_E T).2 hT, fun x => by
    rw [F.ad_eq, F.ad_eq, matE_mulVec, ← map_mul, ← map_mul]
    exact congrArg _ (LinearMap.ext (h (F.e x)))⟩

theorem amb_int {x : QVec F.𝔤.D} (hx : IntV x) (j : ι) : (amb (F.e x) j).den = 1 :=
  lat_amb_mem amb zq ((F.lat_int x).1 hx) j

theorem amb_sint {q₀ : ℕ} (hq : 1 ≤ q₀) {x : QVec F.𝔤.D} (hx : ∀ i, x i ∈ sint q₀) (j : ι) :
    amb (F.e x) j ∈ sint q₀ := lat_amb_mem amb _ ((F.lat q₀ hq x).1 hx) j

/-- Operators commuting with the centroid that preserve the ambient lattice preserve the
lattice of the model. -/
theorem mat_sint {q₀ : ℕ} (hq : 1 ≤ q₀) {T : Module.End ℚ L}
    (hT : ∀ c, IsCtr c → T * c = c * T)
    (h : ∀ x, (∀ j, amb x j ∈ sint q₀) → ∀ j, amb (T x) j ∈ sint q₀) (i j : Fin F.𝔤.D) :
    F.mat T i j ∈ sint q₀ :=
  mat_mem_of_mulVec _ (fun x hx => (F.lat q₀ hq _).2 fun o ho => by
    rw [matE_mulVec, ← Module.End.mul_apply, ← hT o ho.isCtr]
    exact h _ ((F.lat q₀ hq x).1 hx o ho)) i j

/-- The representation attached to an action on `L`. -/
def rep {Γ : Type*} [Group Γ] (τ : Γ →* Module.End ℚ L) : Γ →* GL (Fin F.𝔤.D) ℚ :=
  ((F.mat : Module.End ℚ L →* QMat F.𝔤.D).comp τ).toHomUnits

theorem glMat_rep {Γ : Type*} [Group Γ] (τ : Γ →* Module.End ℚ L) (g : Γ) :
    glMat (F.rep τ g) = F.mat (τ g) := rfl

/-- A fixed multiple of every vector with integral ambient coordinates is integral. -/
theorem exists_den (hamb : Function.Injective amb) : ∃ N : ℕ, 0 < N ∧ ∀ x : QVec F.𝔤.D, (∀ j, (amb (F.e x) j).den = 1) →
    IntV ((N : ℚ) • x) := by
  obtain ⟨ρ, hρ⟩ := amb.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hamb)
  classical
  obtain ⟨N, hN, h⟩ := exists_common_den fun kj : Fin F.𝔤.D × ι =>
    F.e.symm (ρ (Pi.single kj.2 1)) kj.1
  refine ⟨N, hN, fun x hx k => ?_⟩
  have : x = ∑ j, amb (F.e x) j • F.e.symm (ρ (Pi.single j 1)) := by
    have h1 : ρ (amb (F.e x)) = F.e x := LinearMap.congr_fun hρ _
    have h2 := congrArg F.e.symm h1
    rw [LinearEquiv.symm_apply_apply] at h2
    conv_lhs => rw [← h2, pi_eq_sum_univ' (amb (F.e x))]
    simp only [map_sum, map_smul]
  change (N : ℚ) * x k ∈ zq
  rw [this, Finset.sum_apply, mul_sum]
  refine zq.sum_mem fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact zq.mul_mem (hx j) (h (k, j))

end LFrame

end

end ModelSetup
