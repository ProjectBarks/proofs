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

public import ThinPart.Shared.Approx
public import ThinPart.LieArith.IdxFin
public import ThinPart.LevelTheory.Casimir

@[expose] public section

set_option linter.all false

/-!
# The canonical Lie lattice of the order `𝓞 k [Γ]`

`lieLat r` consists of the vectors whose adjoint operator lies in `𝓞 k [Γ]`. It is a lattice
closed under the bracket and stable under the normalizer of the order. Given `D` vectors of
`lieLat r` coming from the orbit of one vector under the order, and a family of `D²`
elements of the order, at every prime dividing neither discriminant the lattice is self-dual
and the order is its endomorphism ring.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lat

open Matrix Finset ThinPart Shared NumberField
open LieArith (repLat mem_repLat repLat_mul_mem intLat_repLat ad_mulVec_cju normK)
open LevelTheory.Ad (adL adL_apply kilL kilL_apply)
open scoped Pointwise

noncomputable section

/-! ### Expansion by Cramer's rule -/

section Cramer

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  (f : ι → V) (φ : ι → V →ₗ[K] K)

/-- The matrix of pairings. -/
def gm : Matrix ι ι K := Matrix.of fun i j => φ i (f j)

/-- The coefficients of `det (gm f φ) • x`. -/
def cf (x : V) : ι → K := (gm f φ).cramer fun j => φ j x

theorem gm_comb (d : ι → K) : (fun j => φ j (∑ i, d i • f i)) = gm f φ *ᵥ d := by
  ext j
  simp only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, gm, of_apply, mul_comm]

/-- Cramer's rule when the functionals separate the points of `W`. -/
theorem sum_cf {W : Submodule K V} (hf : ∀ i, f i ∈ W) {x : V} (hx : x ∈ W)
    (hsep : ∀ y ∈ W, (∀ j, φ j y = 0) → y = 0) :
    ∑ i, cf f φ x i • f i = (gm f φ).det • x := by
  refine sub_eq_zero.1 (hsep _ (sub_mem (sum_mem fun i _ => W.smul_mem _ (hf i))
    (W.smul_mem _ hx)) fun j => ?_)
  rw [map_sub, congrFun (gm_comb f φ _) j, cf, mulVec_cramer, map_smul]; simp

theorem cf_eq (P : K → Prop) (hdet : ∀ M : Matrix ι ι K, (∀ i j, P (M i j)) → P M.det)
    (hG : ∀ i j, P (φ i (f j))) {x : V} (hx : ∀ j, P (φ j x)) (i : ι) : P (cf f φ x i) := by
  rw [cf, cramer_apply]
  refine hdet _ fun a b => ?_
  rw [updateCol_apply]; split_ifs
  exacts [hx a, hG a b]

/-- With as many vectors as the dimension and nonzero determinant, the family spans. -/
theorem span_of_gm [FiniteDimensional K V] (hι : Fintype.card ι = Module.finrank K V)
    (h : (gm f φ).det ≠ 0) : Submodule.span K (Set.range f) = ⊤ := by
  have hinj : Function.Injective (Fintype.linearCombination K f) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    refine eq_zero_of_mulVec_eq_zero h ?_
    rw [← gm_comb, ← Fintype.linearCombination_apply, hd]; ext; simp
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hι])).1 hinj

theorem sum_cf' [FiniteDimensional K V] (hι : Fintype.card ι = Module.finrank K V)
    (h : (gm f φ).det ≠ 0) (x : V) : ∑ i, cf f φ x i • f i = (gm f φ).det • x := by
  have hs := span_of_gm f φ hι h
  refine sum_cf f φ (W := ⊤) (fun _ => trivial) trivial fun y _ hy => ?_
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hs ▸ Submodule.mem_top (x := y))
  have : d = 0 := eq_zero_of_mulVec_eq_zero h (by rw [← gm_comb]; exact funext hy)
  simp [this]

end Cramer

/-! ### Integral scalars -/

section Int

variable {k V : Type} [Field k] [NumberField k] [AddCommGroup V] [Module k V] [Module (𝓞 k) V]
  [IsScalarTower (𝓞 k) k V]

theorem smul_mem' (L : Submodule (𝓞 k) V) {s : k} (hs : IsIntegral ℤ s) {x : V} (hx : x ∈ L) :
    s • x ∈ L := by
  let a : 𝓞 k := ⟨s, hs⟩
  exact (algebraMap_smul k a x ▸ L.smul_mem a hx :)

theorem sum_smul_mem {ι : Type} [Fintype ι] (L : Submodule (𝓞 k) V) {s : ι → k} {f : ι → V}
    (hs : ∀ i, IsIntegral ℤ (s i)) (hf : ∀ i, f i ∈ L) : ∑ i, s i • f i ∈ L :=
  sum_mem fun i _ => smul_mem' L (hs i) (hf i)

theorem int_cf {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → V} {φ : ι → V →ₗ[k] k}
    (hG : ∀ i j, IsIntegral ℤ (φ i (f j))) {x : V} (hx : ∀ j, IsIntegral ℤ (φ j x)) (i : ι) :
    IsIntegral ℤ (cf f φ x i) := cf_eq f φ _ (fun _ h => IsIntegral.det h) hG hx i

theorem notMem_mul {v : Plc k} {a b : 𝓞 k} (ha : a ∉ v.asIdeal) (hb : b ∉ v.asIdeal) :
    a * b ∉ v.asIdeal := v.asIdeal.primeCompl.mul_mem ha hb

end Int

/-! ### The lattice -/

variable {A : Amb} {P : Arith A} (r : Rat P)

/-- The vectors whose adjoint operator lies in the order `𝓞 k [Γ]`. -/
def lieLat : Submodule (𝓞 P.k) (Vec P.D P.k) :=
  (repLat r.σ).comap ((adL P.ck).restrictScalars (𝓞 P.k))

variable {r}

theorem mem_lieLat {y : Vec P.D P.k} : y ∈ lieLat r ↔ ad P.ck y ∈ repLat r.σ := Iff.rfl

theorem br_mem_lieLat {y z : Vec P.D P.k} (hy : y ∈ lieLat r) (hz : z ∈ lieLat r) :
    br P.ck y z ∈ lieLat r := by
  rw [mem_lieLat, LevelTheory.Ad.ad_br P.simple.2.1]
  exact sub_mem (repLat_mul_mem _ hy hz) (repLat_mul_mem _ hz hy)

theorem stab_lieLat {g : (Mat P.D P.k)ˣ} (hg : g ∈ normK r) {y : Vec P.D P.k}
    (hy : y ∈ lieLat r) : (g : Mat P.D P.k) *ᵥ y ∈ lieLat r := by
  rw [mem_lieLat, ad_mulVec_cju hg.1]; exact (hg.2 _).2 hy

theorem stab_lieLat_iff {g : (Mat P.D P.k)ˣ} (hg : g ∈ normK r) (y : Vec P.D P.k) :
    (g : Mat P.D P.k) *ᵥ y ∈ lieLat r ↔ y ∈ lieLat r := by
  rw [mem_lieLat, mem_lieLat, ad_mulVec_cju hg.1]; exact hg.2 _

theorem ad_rat (γ : P.Γ) (y : Vec P.D P.k) :
    ad P.ck (r.σ γ *ᵥ y) = r.σ γ * ad P.ck y * r.σ γ⁻¹ :=
  ad_mulVec_cju (u := r.σ.toHomUnits γ) (r.aut γ) y

theorem rat_mem_lieLat (γ : P.Γ) {y : Vec P.D P.k} (hy : y ∈ lieLat r) :
    r.σ γ *ᵥ y ∈ lieLat r := by
  rw [mem_lieLat, ad_rat]
  exact repLat_mul_mem _ (repLat_mul_mem _ (mem_repLat _ _) hy) (mem_repLat _ _)

theorem int_tr {M N : Mat P.D P.k} (hM : M ∈ repLat r.σ) (hN : N ∈ repLat r.σ) :
    IsIntegral ℤ (M * N).trace := intLat_repLat r.σ r.integral M hM N hN

variable (r) in
theorem isLattice_lieLat : IsLattice (lieLat r) := by
  refine ⟨Submodule.fg_of_fg_map_injective ((adL P.ck).restrictScalars (𝓞 P.k))
    (LieArith.ad_injective P.simple.2.1)
    ((LieArith.fg_repLat r.integral r.span).of_le (Submodule.map_comap_le _ _)),
    eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨d, hd, h⟩ := LieArith.exists_nat_smul_mem (L := repLat r.σ) (x := ad P.ck y)
    (LieArith.span_repLat r ▸ Submodule.mem_top)
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hd.ne' : (d : P.k) ≠ 0)).1
    (Submodule.subset_span ?_)
  change adL P.ck _ ∈ repLat r.σ
  rwa [map_smul]

/-! ### Local properties off the discriminants -/

/-- The Killing Gram matrix of a family. -/
def kgram {D : ℕ} {K : Type} [Field K] (c : Bracket D K) (z : Fin D → Vec D K) : Mat D K :=
  Matrix.of fun i j => killing c (z i) (z j)

/-- The Killing functionals of a family. -/
def kφ {D : ℕ} {K : Type} [Field K] (c : Bracket D K) (z : Fin D → Vec D K) (i : Fin D) :
    Vec D K →ₗ[K] K := kilL c (z i)

/-- The trace functionals of a family. -/
def tφ {D : ℕ} {K : Type} [Field K] (b : Fin D × Fin D → Mat D K) (i : Fin D × Fin D) :
    Mat D K →ₗ[K] K := traceLinearMap (Fin D) K K ∘ₗ LinearMap.mulLeft K (b i)

theorem card_fin {D : ℕ} {K : Type} [Field K] :
    Fintype.card (Fin D) = Module.finrank K (Vec D K) := by simp

theorem card_fin2 {D : ℕ} {K : Type} [Field K] :
    Fintype.card (Fin D × Fin D) = Module.finrank K (Mat D K) := by
  simp [Module.finrank_matrix]

theorem int_kg {z : Fin P.D → Vec P.D P.k} (hz : ∀ i, z i ∈ lieLat r) :
    IsIntegral ℤ (kgram P.ck z).det := IsIntegral.det fun i j => int_tr (hz i) (hz j)

theorem int_tg {b : Fam P.D (Mat P.D P.k)} (hb : ∀ i, b i ∈ repLat r.σ) :
    IsIntegral ℤ (gm b (tφ b)).det := IsIntegral.det fun i j => int_tr (hb i) (hb j)

theorem coe_smul' {k V : Type} [Field k] [NumberField k] [AddCommGroup V] [Module k V]
    [Module (𝓞 k) V] [IsScalarTower (𝓞 k) k V] (a : 𝓞 k) (x : V) : a • x = (a : k) • x :=
  (algebraMap_smul k a x).symm

section Loc

variable {z : Fin P.D → Vec P.D P.k} (hz : ∀ i, z i ∈ lieLat r) {β : 𝓞 P.k} (hβ0 : β ≠ 0)
  (hβ : (kgram P.ck z).det = β)

include hz hβ0 hβ

/-- `β L` lies in the span of the family. -/
theorem smul_mem_of_kg {L : Submodule (𝓞 P.k) (Vec P.D P.k)} (hL : ∀ i, z i ∈ L)
    {y : Vec P.D P.k} (hy : y ∈ lieLat r) : (β : P.k) • y ∈ L := by
  have h : (gm z (kφ P.ck z)).det = β := hβ
  have := sum_cf' z (kφ P.ck z) card_fin (h ▸ RingOfIntegers.coe_ne_zero_iff.2 hβ0) y
  rw [h] at this
  rw [← this]
  exact sum_smul_mem L (int_cf (fun i j => int_tr (hz i) (hz j)) fun j => int_tr (hz j) hy) hL

/-- Off the discriminant the lattice is self-dual. -/
theorem selfDualAt_lieLat {v : Plc P.k} (hv : β ∉ v.asIdeal) : SelfDualAt (lieLat r) v P.ck := by
  intro y hy h
  choose a ha ha' using fun i => h (z i) (hz i)
  let G : Mat P.D (𝓞 P.k) := Matrix.of fun i j => ⟨_, int_tr (hz i) (hz j)⟩
  have hG : G.map (algebraMap (𝓞 P.k) P.k) = gm z (kφ P.ck z) := rfl
  have h' : (gm z (kφ P.ck z)).det = β := hβ
  have := sum_cf' z (kφ P.ck z) card_fin (h' ▸ RingOfIntegers.coe_ne_zero_iff.2 hβ0) y
  have e : (fun j => kφ P.ck z j y) = algebraMap (𝓞 P.k) P.k ∘ a :=
    funext fun j => ((ha' j).trans (trace_mul_comm _ _)).symm
  have hc : cf z (kφ P.ck z) y = algebraMap (𝓞 P.k) P.k ∘ (G.adjugate *ᵥ a) := by
    rw [cf, e, cramer_eq_adjugate_mulVec, ← hG]
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  rw [h', hc] at this
  refine ⟨β, hv, ?_⟩
  rw [coe_smul', ← this, pow_one]
  have hm : ∀ i, (G.adjugate *ᵥ a) i ∈ v.asIdeal := fun i => by
    change ∑ j, G.adjugate i j * a j ∈ _
    exact sum_mem fun j _ => v.asIdeal.mul_mem_left _ (ha j)
  exact sum_mem fun i _ => Submodule.smul_mem_smul (hm i) (hz i)

variable {b : Fam P.D (Mat P.D P.k)} (hb : ∀ i, b i ∈ repLat r.σ) {δ : 𝓞 P.k} (hδ0 : δ ≠ 0)
  (hδ : (gm b (tφ b)).det = δ) {x₀ : Vec P.D P.k}
  (hx₀ : ∀ M ∈ repLat r.σ, M *ᵥ x₀ ∈ lieLat r) (hzx : ∀ i, ∃ M ∈ repLat r.σ, z i = M *ᵥ x₀)

include hb hδ0 hδ hx₀ hzx

/-- Off both discriminants the order is the endomorphism ring of the lattice. -/
theorem endAt_lieLat {v : Plc P.k} (hv : δ * β ∉ v.asIdeal) : r.EndAt (lieLat r) v := by
  have hvβ : β ∉ v.asIdeal := fun h => hv (v.asIdeal.mul_mem_left _ h)
  have hvδ : δ ∉ v.asIdeal := fun h => hv (v.asIdeal.mul_mem_right _ h)
  let O : Submodule (𝓞 P.k) (Vec P.D P.k) :=
    (repLat r.σ).map ((mulVecBilin P.k P.k).flip x₀ |>.restrictScalars (𝓞 P.k))
  have hO : ∀ i, z i ∈ O := fun i => (hzx i).imp fun _ h => ⟨h.1, h.2.symm⟩
  have hst : ∀ M ∈ repLat r.σ, ∀ y ∈ lieLat r, (β : P.k) • M *ᵥ y ∈ lieLat r := fun M hM y hy => by
    obtain ⟨N, hN, e⟩ := smul_mem_of_kg hz hβ0 hβ hO hy
    change N *ᵥ x₀ = _ at e
    rw [← mulVec_smul, ← e, mulVec_mulVec]
    exact hx₀ _ (repLat_mul_mem _ hM hN)
  have hpow : ∀ y : Vec P.D P.k, y ∈ (v.asIdeal ^ 0) • lieLat r ↔ y ∈ lieLat r := fun y => by
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  intro M
  constructor
  · rintro ⟨d, hd, hM⟩ y hy
    refine ⟨β * d, notMem_mul hvβ hd, (hpow _).2 ?_⟩
    have := hst _ hM y hy
    rwa [coe_smul' d, smul_mulVec, smul_smul] at this
  · intro h
    choose d hd hd' using fun i => h (z i) (hz i)
    let e : 𝓞 P.k := ∏ i, d i
    have he : e ∉ v.asIdeal := prod_mem (S := v.asIdeal.primeCompl) fun i _ => hd i
    let M₁ : Mat P.D P.k := ((β : P.k) * e) • M
    have hst₁ : ∀ y ∈ lieLat r, M₁ *ᵥ y ∈ lieLat r := fun y hy => by
      have := smul_mem_of_kg hz hβ0 hβ
        (L := (lieLat r).comap ((mulVecLin ((e : P.k) • M)).restrictScalars (𝓞 P.k)))
        (fun i => ?_) hy
      · change ((e : P.k) • M) *ᵥ ((β : P.k) • y) ∈ lieLat r at this
        rw [mulVec_smul, smul_mulVec, smul_smul] at this; rwa [smul_mulVec]
      change ((e : P.k) • M) *ᵥ z i ∈ lieLat r
      obtain ⟨f, hf⟩ := dvd_prod_of_mem d (mem_univ i)
      rw [smul_mulVec, ← coe_smul', show e = f * d i by rw [mul_comm]; exact hf, mul_smul]
      exact Submodule.smul_mem _ _ ((hpow _).1 (hd' i))
    have hL := isLattice_lieLat r
    have htr : ∀ j, IsIntegral ℤ (tφ b j ((β : P.k) • M₁)) := fun j =>
      LieArith.isIntegral_int_trace_of_preserves (M := b j * ((β : P.k) • M₁))
        hL.1 hL.2 fun y hy => by
          rw [← mulVec_mulVec, smul_mulVec, mulVec_smul]; exact hst _ (hb j) _ (hst₁ y hy)
    refine ⟨δ * (β * (β * e)), notMem_mul hvδ (notMem_mul hvβ (notMem_mul hvβ he)), ?_⟩
    have := sum_cf' b (tφ b) card_fin2 (hδ ▸ RingOfIntegers.coe_ne_zero_iff.2 hδ0)
      ((β : P.k) • M₁)
    rw [hδ] at this
    rw [show (δ * (β * (β * e))) • M = (δ : P.k) • (β : P.k) • M₁ by
      rw [coe_smul', smul_smul, smul_smul, mul_assoc]; rfl, ← this]
    exact sum_smul_mem _ (int_cf (fun i j => int_tr (hb i) (hb j)) htr) hb

end Loc

end

end GapTheory.Lat
