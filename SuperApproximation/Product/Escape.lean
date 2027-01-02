/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
Functoriality/SmallRank/GroupTheory/Adequacy/PolynomialTranslations.lean, licensed under the Apache License, Version 2.0.
Modifications: the argument is restated in the setting and notation of this
development.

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

public import SuperApproximation.Nori.Sl2
public import SuperApproximation.Product.Factor

/-!
# Escape from subvarieties

If all products `S g S` have the dimension of `S`, the closure of `S` is a normal subgroup.
In a group spanning the enveloping algebra of a factor no such subgroup of intermediate
dimension exists. The argument follows constantterm/gln,
Functoriality/SmallRank/GroupTheory/Adequacy/PolynomialTranslations.lean (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false

open Matrix Module Shared.Dim
open StrongApprox hiding Mat Vec
open Shared (LieModel)

namespace ProductTheory

noncomputable section

section Gen
variable {ι K : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- The left factor of a pair of matrices. -/
def lf {R : Type} (w : (ι × ι) ⊕ (ι × ι) → R) : Mat ι R := ofCo (w ∘ Sum.inl)
/-- The right factor of a pair of matrices. -/
def rt {R : Type} (w : (ι × ι) ⊕ (ι × ι) → R) : Mat ι R := ofCo (w ∘ Sum.inr)

/-- The polynomial of `(x, y) ↦ x c y`. -/
def tri (c : Mat ι K) : (ι × ι) → MvPolynomial ((ι × ι) ⊕ (ι × ι)) K :=
  co ((lf fun s => MvPolynomial.X s) * cst c * rt fun s => MvPolynomial.X s)

theorem pmap_tri (c : Mat ι K) (w : (ι × ι) ⊕ (ι × ι) → K) :
    Shared.Dim.pmap (tri c) w = co (lf w * c * rt w) := by
  change co ((lf (fun s => MvPolynomial.X s) * cst c * rt fun s => MvPolynomial.X s).map
    (MvPolynomial.eval w)) = _
  have h1 : (lf fun s => (MvPolynomial.X s : MvPolynomial ((ι × ι) ⊕ (ι × ι)) K)).map
      (MvPolynomial.eval w) = lf w := by ext i j; simp [lf, ofCo]
  have h2 : (rt fun s => (MvPolynomial.X s : MvPolynomial ((ι × ι) ⊕ (ι × ι)) K)).map
      (MvPolynomial.eval w) = rt w := by ext i j; simp [rt, ofCo]
  have h3 : (cst c : Mat ι (MvPolynomial ((ι × ι) ⊕ (ι × ι)) K)).map (MvPolynomial.eval w) = c := by
    ext i j; simp [cst]
  rw [Matrix.map_mul, Matrix.map_mul, h1, h2, h3]

/-- The set `S c S`. -/
def prod3 (S : Set (Mat ι K)) (c : Mat ι K) : Set (Mat ι K) :=
  {z | ∃ x ∈ S, ∃ y ∈ S, x * c * y = z}

theorem cs_prod3 (S : Set (Mat ι K)) (c : Mat ι K) :
    cs (prod3 S c) = Shared.Dim.pmap (tri c) '' productSet (cs S) (cs S) := by
  ext w
  constructor
  · rintro ⟨x, hx, y, hy, e⟩
    exact ⟨Sum.elim (co x) (co y), ⟨hx, hy⟩, by rw [pmap_tri]; exact congrArg co e⟩
  · rintro ⟨v, hv, rfl⟩
    rw [pmap_tri]
    exact ⟨_, hv.1, _, hv.2, rfl⟩

theorem MIrr.prod3 {S : Set (Mat ι K)} (h : MIrr S) (c : Mat ι K) : MIrr (prod3 S c) := by
  unfold MIrr; rw [cs_prod3]; exact Geo'.image_irr _ (Geo'.prod_irr h h)

variable {S : Set (Mat ι K)} {a : ℕ}

theorem prod3_sub (h1 : (1 : Mat ι K) ∈ S) (hn : ¬ MDim S a) {c c' : Mat ι K} (hc : c * c' = 1)
    (hI : MIrr S) (hd : MDim (prod3 S c) (a + 1)) :
    prod3 S c ⊆ mcl ((· * c) '' S) := fun _ hz =>
  mcl_sub_of_dim (by rintro _ ⟨x, hx, rfl⟩; exact sub_mcl _ ⟨x, hx, 1, h1, Matrix.mul_one _⟩)
    (hI.prod3 c) hd (not_mdim_mulR hc hn) (sub_mcl _ hz)

/-- A set containing `1` whose square has the same dimension has a group as closure. -/
theorem mgrp_of_prod3 (h1 : (1 : Mat ι K) ∈ S) (hn : ¬ MDim S a) (hI : MIrr S)
    (hd : MDim S (a + 1)) (hG : ∀ g ∈ mcl S, ∃ g', g * g' = 1) (h : MDim (prod3 S 1) (a + 1)) :
    MGrp (mcl S) := by
  have hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ mcl S := fun x hx y hy =>
    mcl_mono (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
      (prod3_sub h1 hn (Matrix.mul_one 1) hI h ⟨x, hx, y, hy, by rw [Matrix.mul_one]⟩)
  have hm1 : ∀ x ∈ S, ∀ y ∈ mcl S, x * y ∈ mcl S := fun x hx y hy =>
    (isMMap_mulL x).cl (hm x hx) hy
  have hm2 : ∀ x ∈ mcl S, ∀ y ∈ mcl S, x * y ∈ mcl S := fun x hx y hy =>
    (isMMap_mulR y).cl (fun x hx => hm1 x hx y hy) hx
  refine ⟨sub_mcl S h1, hm2, fun g hg => ?_⟩
  obtain ⟨g', e⟩ := hG g hg
  refine ⟨g', ?_, e⟩
  have hsub : (g * ·) '' S ⊆ mcl S := by rintro _ ⟨x, hx, rfl⟩; exact hm2 g hg x (sub_mcl S hx)
  have := mcl_sub_of_dim hsub hI hd (not_mdim_mulL e hn) (sub_mcl S h1)
  have := (isMMap_mulL g').cl (T := S) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [← Matrix.mul_assoc, mul_comm_one e, Matrix.one_mul]; exact sub_mcl S hx) this
  simpa using this

theorem conj_of_prod3 (h1 : (1 : Mat ι K) ∈ S) (hn : ¬ MDim S a) (hI : MIrr S)
    {c c' : Mat ι K} (hc : c * c' = 1) (h : MDim (prod3 S c) (a + 1)) :
    ∀ y ∈ mcl S, c * y * c' ∈ mcl S := fun y hy =>
  (isMMap_mul c c').cl (fun y hy => by
    have := (isMMap_mulR c').cl (T := S) (by
      rintro _ ⟨x, hx, rfl⟩
      rw [Matrix.mul_assoc, hc, Matrix.mul_one]; exact sub_mcl S hx)
      (prod3_sub h1 hn hc hI h ⟨1, h1, y, hy, by rw [Matrix.one_mul]⟩)
    exact this) hy

/-- The normalizer of a closed set is closed. -/
theorem conj_of_mcl {H T : Set (Mat ι K)} (inv : Mat ι K →ₗ[K] Mat ι K)
    (h : ∀ g ∈ T, ∀ y ∈ H, g * y * inv g ∈ mcl H) {g : Mat ι K} (hg : g ∈ mcl T) :
    ∀ y ∈ H, g * y * inv g ∈ mcl H := fun y hy =>
  IsMMap.cl (f := fun g => g * y * inv g)
    ⟨gen ι K * cst y * linM inv, fun g => by simp [Matrix.map_mul]⟩ (fun g hg => h g hg y hy) hg

theorem conj_ext {H : Set (Mat ι K)} {a b : Mat ι K} (h : ∀ y ∈ H, a * y * b ∈ mcl H) :
    ∀ y ∈ mcl H, a * y * b ∈ mcl H := fun _ hy => (isMMap_mul a b).cl h hy

/-- A component of maximal dimension. -/
theorem exists_comp {Γ : Set (Mat ι K)} (hΓ : Γ.Nonempty) :
    ∃ (a : ℕ) (C : Set (Mat ι K)), C ⊆ Γ ∧ MIrr C ∧ ¬ MDim C a ∧ MDim Γ (a + 1) := by
  obtain ⟨a, hn, hd⟩ := mexact_dim hΓ
  by_contra hc
  refine hn (Geo'.dim_of_irr fun T hT hI => ?_)
  by_contra hT'
  exact hc ⟨a, co ⁻¹' T, fun g hg => hT hg, hI, hT', hd⟩

end Gen

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

namespace Fac
variable {F : Fac 𝔤 K}

theorem mul_inv {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) : g * invL g = 1 := mul_invL hg.1.toIsHom
theorem inv_mul {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) : invL g * g = 1 := mul_comm_one (mul_inv hg)

theorem inv_mul_eq {g h : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (hh : h ∈ F.G) :
    invL (g * h) = invL h * invL g := inv_unique (mul_inv (G_grp.mul _ hg _ hh)) (by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc h, mul_inv hh, Matrix.one_mul, mul_inv hg])

theorem inv_inv {g : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) : invL (invL g) = g :=
  inv_unique (mul_inv (inv_mem hg)) (inv_mul hg)

theorem conj_mem {g h : Mat (Fin 𝔤.D) K} (hg : g ∈ F.G) (hh : h ∈ F.G) :
    g * h * invL g ∈ F.G := G_grp.mul _ (G_grp.mul _ hg _ hh) _ (inv_mem hg)

theorem grp_cl {H : Set (Mat (Fin 𝔤.D) K)} (hH : MGrp H) (h : H ⊆ F.G) : MGrp (mcl H) :=
  mgrp_cl hH fun g hg => (h hg).1.toIsHom

/-- The Lie algebra inside the factor. -/
def lieV (H : Set (Mat (Fin 𝔤.D) K)) : Submodule K (Fin 𝔤.D → K) :=
  (lie H).comap (ad 𝔤 K) ⊓ F.sp

theorem mem_lieV {H : Set (Mat (Fin 𝔤.D) K)} {x : Fin 𝔤.D → K} :
    x ∈ F.lieV H ↔ ad 𝔤 K x ∈ lie H ∧ x ∈ F.sp := Iff.rfl

/-- A group of automorphisms of the factor spanning its enveloping algebra. -/
structure Dense (F : Fac 𝔤 K) (Γ : Set (Mat (Fin 𝔤.D) K)) : Prop where
  grp : MGrp Γ
  sub : Γ ⊆ F.G
  span : ∀ y ∈ EK 𝔤 K, F.e * y ∈ Submodule.span K Γ

theorem Dense.inv {Γ : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ) {g : Mat (Fin 𝔤.D) K}
    (hg : g ∈ Γ) : invL g ∈ Γ := by
  obtain ⟨b, hb, e⟩ := hΓ.grp.inv g hg
  rwa [inv_unique (mul_inv (hΓ.sub hg)) e]

theorem Dense.conj {Γ : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ) {g h : Mat (Fin 𝔤.D) K}
    (hg : g ∈ Γ) (hh : h ∈ Γ) : g * h * invL g ∈ Γ :=
  hΓ.grp.mul _ (hΓ.grp.mul _ hg _ hh) _ (hΓ.inv hg)

/-- A nonzero subspace stable under a dense group is everything. -/
theorem Dense.full {Γ : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ)
    {I : Submodule K (Fin 𝔤.D → K)} (hle : I ≤ F.sp) (hI : ∀ g ∈ Γ, ∀ y ∈ I, g *ᵥ y ∈ I)
    {x : Fin 𝔤.D → K} (hx : x ∈ I) (h0 : x ≠ 0) : I = F.sp := by
  refine (eq_sp hle fun z _ y hy => ?_).resolve_left fun h => h0 (by simpa [h] using hx)
  have h1 : F.e * ad 𝔤 K z ∈ I.comap (appL y) :=
    (Submodule.span_le.2 fun g hg => hI g hg y hy : _ ≤ I.comap (appL y)) (hΓ.span _ (ad_mem_EK z))
  change (F.e * ad 𝔤 K z) *ᵥ y ∈ I at h1
  rwa [← mulVec_mulVec, mem_sp.1 (br_mem z (hle hy))] at h1

/-- A positive-dimensional subgroup normalized by a dense group has full Lie algebra. -/
theorem Dense.ad_mem {Γ H : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ) (hH : MGrp H)
    (hsub : H ⊆ F.G) (hpos : ¬ MDim H 1) (hn : ∀ g ∈ Γ, ∀ y ∈ H, g * y * invL g ∈ mcl H) :
    ∀ x ∈ F.sp, ad 𝔤 K x ∈ lie H := by
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ F.lieV H, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hpos (mdim_of_ad hH hsub ⊥ (fun x hx h' => h x ⟨h', hx⟩) (by simp))
  have : F.lieV H = F.sp := hΓ.full inf_le_right (fun g hg y hy =>
    ⟨show ad 𝔤 K _ ∈ lie H by
      rw [← conj_ad (hΓ.sub hg)]; exact lie_conj (mul_inv (hΓ.sub hg)) (hn g hg) hy.1,
      G_mem (hΓ.sub hg) hy.2⟩) hx h0
  exact fun x hx => (mem_lieV.1 (this ▸ hx : x ∈ F.lieV H)).1

theorem Dense.not_mdim {Γ H : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ) (hH : MGrp H)
    (hsub : H ⊆ F.G) (hpos : ¬ MDim H 1) (hn : ∀ g ∈ Γ, ∀ y ∈ H, g * y * invL g ∈ mcl H) :
    ¬ MDim H F.d := not_mdim_of_ad hH F.sp (hΓ.ad_mem hH hsub hpos hn) le_rfl

/-- Escape: for a set `S` of intermediate dimension in `Γ` and a generating set `X`, some
product `S (g s⁻¹) S` has larger dimension. -/
theorem Dense.escape {Γ X S : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ) (hX : X ⊆ Γ)
    (h1 : (1 : Mat (Fin 𝔤.D) K) ∈ X)
    (hgen : ∀ M : Set (Mat (Fin 𝔤.D) K), X ⊆ M →
      (∀ a ∈ M, ∀ b ∈ M, a ∈ Γ → b ∈ Γ → a * b ∈ M) → Γ ⊆ mcl (M ∩ Γ))
    (hS : S ⊆ Γ) (hI : MIrr S) {b : ℕ} (hn : ¬ MDim S b) (hd : MDim S (b + 1)) (hb : 0 < b)
    (hb' : b < F.d) : ∃ s ∈ S, ∃ g ∈ X, ¬ MDim (prod3 S (g * invL s)) (b + 1) := by
  obtain ⟨s, hs⟩ := hI.nonempty
  by_contra hc
  push Not at hc
  have hc := hc s hs
  have hsG := hΓ.sub (hS hs)
  set T := (invL s * ·) '' S with hT
  have hT1 : (1 : Mat (Fin 𝔤.D) K) ∈ T := ⟨s, hs, inv_mul hsG⟩
  have hTI : MIrr T := (isMMap_mulL _).irr hI
  have hTn : ¬ MDim T b := not_mdim_mulL (inv_mul hsG) hn
  have hTd : MDim T (b + 1) := (isMMap_mulL _).dim hd
  have hTc : ∀ g ∈ X, MDim (prod3 T g) (b + 1) := fun g hg =>
    MDim.mono (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, by simp only [Matrix.mul_assoc]⟩) le_rfl
      ((isMMap_mulL (invL s)).dim (hc g hg))
  have hTG : T ⊆ Γ := by rintro _ ⟨x, hx, rfl⟩; exact hΓ.grp.mul _ (hΓ.inv (hS hs)) _ (hS hx)
  have hcl : mcl T ⊆ F.G := (mcl_mono hTG).trans (G_cl hΓ.grp hΓ.sub)
  have hH := mgrp_of_prod3 hT1 hTn hTI hTd (fun g hg => ⟨_, mul_inv (hcl hg)⟩) (hTc 1 h1)
  have hnorm : ∀ g ∈ Γ, ∀ y ∈ mcl T, g * y * invL g ∈ mcl T := by
    let M : Set (Mat (Fin 𝔤.D) K) := {g | ∀ y ∈ mcl T, g * y * invL g ∈ mcl T}
    have hM := hgen M (fun g hg =>
      conj_of_prod3 hT1 hTn hTI (mul_inv (hΓ.sub (hX hg))) (hTc g hg)) fun a ha c hc ha' hc' y hy => by
        rw [inv_mul_eq (hΓ.sub ha') (hΓ.sub hc')]
        simpa only [Matrix.mul_assoc] using ha _ (hc y hy)
    intro g hg y hy
    have := conj_of_mcl (H := mcl T) (T := M ∩ Γ) invL
      (fun g hg y hy => sub_mcl _ (hg.1 y hy)) (hM hg) y hy
    rwa [mcl_mcl] at this
  have hpos : ¬ MDim (mcl T) 1 := fun h => hTn (h.mono (sub_mcl T) hb)
  exact hΓ.not_mdim hH hcl hpos (fun g hg y hy => sub_mcl _ (hnorm g hg y hy))
    (hTd.cl.mono subset_rfl hb')

/-- If `Γ` has no proper subgroup of finite index cut out by a closed set, `Γ` is
irreducible. -/
theorem Dense.irr {Γ : Set (Mat (Fin 𝔤.D) K)} (hΓ : F.Dense Γ)
    (hidx : ∀ H : Set (Mat (Fin 𝔤.D) K), MGrp H → mcl H ⊆ H →
      (∃ R : Finset (Mat (Fin 𝔤.D) K), (R : Set _) ⊆ Γ ∧ ∀ g ∈ Γ, ∃ r ∈ R, invL r * g ∈ H) →
      Γ ⊆ H) : MIrr Γ := by
  classical
  obtain ⟨a, C, hC, hI, hn, hd⟩ := exists_comp hΓ.grp.nonempty
  obtain ⟨c, hc⟩ := hI.nonempty
  have hcG := hΓ.sub (hC hc)
  set S := (invL c * ·) '' C with hSdef
  have hS : S ⊆ Γ := by rintro _ ⟨x, hx, rfl⟩; exact hΓ.grp.mul _ (hΓ.inv (hC hc)) _ (hC hx)
  have h1 : (1 : Mat (Fin 𝔤.D) K) ∈ S := ⟨c, hc, inv_mul hcG⟩
  have hSI : MIrr S := (isMMap_mulL _).irr hI
  have hSn : ¬ MDim S a := not_mdim_mulL (inv_mul hcG) hn
  have hSd : MDim S (a + 1) := hd.mono hS le_rfl
  have hSc : ∀ g ∈ Γ, MDim (prod3 S g) (a + 1) := fun g hg => hd.mono (by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hΓ.grp.mul _ (hΓ.grp.mul _ (hS hx) _ hg) _ (hS hy)) le_rfl
  have hcl : mcl S ⊆ F.G := (mcl_mono hS).trans (G_cl hΓ.grp hΓ.sub)
  have hH := mgrp_of_prod3 h1 hSn hSI hSd (fun g hg => ⟨_, mul_inv (hcl hg)⟩)
    (hSc 1 hΓ.grp.one)
  obtain ⟨m, P, hcov, hirr⟩ := Geo'.comp (cs Γ)
  let D : Fin m → Set (Mat (Fin 𝔤.D) K) := fun i => {g ∈ Γ | ∀ Q ∈ P i, ev g Q = 0}
  have hD : ∀ g ∈ Γ, ∃ i, (g * ·) '' S ⊆ mcl (D i) := fun g hg => by
    by_contra hno
    push Not at hno
    have hno' : ∀ i, ∃ Q, MVan (D i) Q ∧ ¬ MVan ((g * ·) '' S) Q := fun i => by
      obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 (hno i)
      simp only [mcl, Set.mem_ofPred_eq, not_forall] at hy'
      obtain ⟨Q, hQ, hyQ⟩ := hy'
      exact ⟨Q, hQ, fun h => hyQ (h y hy)⟩
    choose Q hQ hQ' using hno'
    obtain ⟨w, ⟨y, hy, e⟩, hz⟩ := Geo'.irr_prod_list Finset.univ
      ((isMMap_mulL g).irr hSI) Q fun i _ => by
        have := hQ' i
        unfold MVan at this
        push Not at this
        obtain ⟨y, hy, h⟩ := this
        exact ⟨co y, hy, h⟩
    obtain rfl : co (g * y) = w := congrArg co e
    have hgx := hΓ.grp.mul _ hg _ (hS hy)
    obtain ⟨i, hi⟩ := hcov (co (g * y)) hgx
    rw [map_prod] at hz
    exact Finset.prod_ne_zero_iff.1 hz i (Finset.mem_univ _) (hQ i _ ⟨hgx, hi⟩)
  have : Nonempty (Fin m) := ⟨(hD 1 hΓ.grp.one).choose⟩
  choose! idx hidx' using hD
  have hdense : ∀ g ∈ Γ, D (idx g) ⊆ mcl ((g * ·) '' S) := fun g hg =>
    (sub_mcl _).trans (mcl_sub_of_dim (hidx' g hg) (hirr (idx g))
      (hd.mono (fun _ h => h.1) le_rfl) (not_mdim_mulL (mul_inv (hΓ.sub hg)) hSn))
  let rep : Fin m → Mat (Fin 𝔤.D) K := fun i =>
    if h : ∃ g ∈ Γ, idx g = i then h.choose else 1
  have hrep : ∀ i, rep i ∈ Γ := fun i => by
    simp only [rep]; split_ifs with h
    · exact h.choose_spec.1
    · exact hΓ.grp.one
  have hsub : Γ ⊆ mcl S := hidx _ hH (mcl_mcl S).le ⟨Finset.univ.image rep, by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    exact hrep i, fun g hg => ⟨rep (idx g), by simp, ?_⟩⟩
  · refine irr_congr (S := cs (mcl S)) (fun Q => ?_) hSI.cl ⟨co 1, hΓ.grp.one⟩
    rw [mvan_iff, mvan_iff]
    exact ⟨fun h g hg => h g (hsub hg), fun h => mvan_mcl.2 fun g hg => h g (hS hg)⟩
  · have hex : ∃ r ∈ Γ, idx r = idx g := ⟨g, hg, rfl⟩
    have hr : rep (idx g) = hex.choose := dif_pos hex
    rw [hr]
    obtain ⟨hr1, hr2⟩ := hex.choose_spec
    generalize hex.choose = r at hr1 hr2
    have hgD : g ∈ mcl (D (idx g)) := hidx' g hg ⟨1, h1, Matrix.mul_one g⟩
    have hgR : g ∈ mcl ((r * ·) '' S) := by
      rw [← mcl_mcl]; refine mcl_mono ?_ hgD; rw [← hr2]; exact hdense _ hr1
    exact (isMMap_mulL _).cl (by
      rintro _ ⟨x, hx, rfl⟩
      rw [← Matrix.mul_assoc, inv_mul (hΓ.sub hr1), Matrix.one_mul]; exact sub_mcl S hx) hgR

end Fac

end

end ProductTheory
