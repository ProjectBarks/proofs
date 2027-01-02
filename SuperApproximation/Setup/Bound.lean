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

public import SuperApproximation.Setup.Central

/-!
# The kernel of the adjoint map modulo large primes is bounded

The centralizer of the Lie algebra in the closure of `Γ` is finite. By the Nullstellensatz
every entry of an element of this centralizer is a root of a fixed integer polynomial, and
this persists modulo large primes.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp br)
open Calculus.Ad (tp vp PVec Ds Dv ds_smul_dp)
open ProductTheory (ev MVan co ofCo)

namespace ModelSetup

noncomputable section

variable {d : ℕ}

/-! ### Descent of the closure -/

/-- A polynomial over `ℚ̄` is a combination of its rational projections. -/
theorem exists_decomp_projP (f : Poly d) : ∃ (n : ℕ) (b : Fin n → Qbar)
    (φ : Fin n → Qbar →ₗ[ℚ] ℚ), f = ∑ k, C (b k) * upP (projP (φ k) f) := by
  classical
  let V : Submodule ℚ Qbar := Submodule.span ℚ (f.support.image fun e => f.coeff e)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Finset.finite_toSet _)
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let B := Module.finBasis ℚ V
  refine ⟨_, fun k => B k, fun k => B.coord k ∘ₗ π, ?_⟩
  conv_lhs => rw [f.as_sum]
  simp only [projP, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hV : f.coeff e ∈ V := Submodule.subset_span (mem_image_of_mem _ he)
  have hπe : π (f.coeff e) = ⟨_, hV⟩ := LinearMap.congr_fun hπ ⟨_, hV⟩
  have := congrArg V.subtype (B.sum_repr ⟨_, hV⟩)
  rw [map_sum] at this
  conv_lhs => rw [show f.coeff e = _ from this.symm]
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_monomial, C_mul_monomial, LinearMap.comp_apply, hπe, Basis.coord_apply,
    Submodule.subtype_apply, Submodule.coe_smul, Rat.smul_def, mul_comm, eq_ratCast]

/-- Evaluation of a rational polynomial over `ℚ̄`. -/
def evB (z : MB d) : QPoly d →+* Qbar := eval₂Hom (algebraMap ℚ Qbar) (co z)

theorem evB_eq (z : MB d) (f : QPoly d) : evB z f = ev z (upP f) := (eval_map _ _ _).symm

theorem aeval_eq_evB (x : Fin d × Fin d → Qbar) (f : QPoly d) : aeval x f = evB (ofCo x) f := rfl

theorem mem_zclG_of_evB {Γ : Subgroup (GL (Fin d) ℚ)} {g : GB d}
    (h : ∀ f : QPoly d, MVan (mq Γ) f → evB g f = 0) : g ∈ zclG (bar Γ) := fun f hf => by
  obtain ⟨n, b, φ, e⟩ := exists_decomp_projP f
  change ev (g : MB d) f = 0
  rw [e, map_sum]
  refine sum_eq_zero fun k _ => ?_
  rw [map_mul, ← evB_eq, h _ (mvan_projP (mvan_ms.2 hf) _), mul_zero]

/-! ### Univariate polynomials in one entry -/

/-- `F` evaluated at `x`. -/
def evZ {R : Type*} [CommRing R] (F : Polynomial ℤ) (x : R) : R := F.eval₂ (Int.castRingHom R) x

theorem map_evZ {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (F : Polynomial ℤ)
    (x : R) : φ (evZ F x) = evZ F (φ x) := by
  rw [evZ, evZ, Polynomial.hom_eval₂, RingHom.ext_int (φ.comp _) (Int.castRingHom R')]

/-- A nonzero integer polynomial vanishing on a finite set. -/
theorem exists_poly_vanish {A : Set Qbar} (hA : A.Finite) :
    ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ a ∈ A, evZ F a = 0 := by
  have : ∀ a : Qbar, ∃ F : Polynomial ℤ, F ≠ 0 ∧ evZ F a = 0 := fun a => by
    obtain ⟨F, hF, h⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2
      (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨F, hF, ?_⟩
    rw [evZ, ← h, Polynomial.aeval_def, RingHom.ext_int (algebraMap ℤ Qbar) (Int.castRingHom _)]
  choose F hF h using this
  refine ⟨∏ a ∈ hA.toFinset, F a, prod_ne_zero_iff.2 fun a _ => hF a, fun a ha => ?_⟩
  rw [evZ, Polynomial.eval₂_finsetProd]
  exact prod_eq_zero (hA.mem_toFinset.2 ha) (h a)

theorem extL_ext {L : QMat d →ₗ[ℚ] QMat d} {M : MB d →ₗ[Qbar] MB d}
    (h : ∀ x, M (mb d x) = mb d (L x)) : extL L = M := LinearMap.ext fun y => by
  conv_rhs => rw [Calculus.Ad.mat_eq_sum y]
  simp only [extL_apply, map_sum, map_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← h]; congr 2; ext a b; simp [Matrix.single_apply]

theorem projM_mul_right (φ : Qbar →ₗ[ℚ] ℚ) (y : MB d) (w : QMat d) :
    projM φ (y * mb d w) = projM φ y * w := by
  have := projM_extL (LinearMap.mulRight ℚ w) φ y
  rwa [extL_ext (L := LinearMap.mulRight ℚ w) (M := LinearMap.mulRight Qbar (mb d w)) fun x => (map_mul (mb d) x w).symm] at this

theorem projM_mul_left (φ : Qbar →ₗ[ℚ] ℚ) (y : MB d) (w : QMat d) :
    projM φ (mb d w * y) = w * projM φ y := by
  have := projM_extL (LinearMap.mulLeft ℚ w) φ y
  rwa [extL_ext (L := LinearMap.mulLeft ℚ w) (M := LinearMap.mulLeft Qbar (mb d w)) fun x => (map_mul (mb d) w x).symm] at this

/-! ### The centralizer -/

/-- The entries of `[X, w]`. -/
def brP (w : QMat d) : Matrix (Fin d) (Fin d) (QPoly d) :=
  ProductTheory.gen (Fin d) ℚ * ProductTheory.cst w - ProductTheory.cst w * ProductTheory.gen (Fin d) ℚ

theorem map_brP {R : Type*} [CommRing R] (φ : QPoly d →+* R) (w : QMat d) :
    (brP w).map φ = (ProductTheory.gen (Fin d) ℚ).map φ * w.map (φ.comp C) -
      w.map (φ.comp C) * (ProductTheory.gen (Fin d) ℚ).map φ := by
  rw [brP, Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul]; rfl

theorem map_gen_evB (z : MB d) : (ProductTheory.gen (Fin d) ℚ).map (evB z) = z := by
  ext i j; exact eval₂Hom_X' _ _ _

theorem map_C_evB (z : MB d) (w : QMat d) : w.map ((evB z).comp C) = mb d w := by
  ext i j; exact eval₂Hom_C _ _ _

namespace AdSys
variable {Γ : Subgroup (GL (Fin d) ℚ)} (S : AdSys Γ)

theorem eq_zero_of_comm {x : QVec S.𝔤.D} (h : ∀ y, S.emb x * S.emb y = S.emb y * S.emb x) :
    x = 0 := Calculus.Ad.ad_inj S.𝔤 (by
  rw [map_zero]
  exact mat_ext_mulVec fun y => S.emb_inj (by rw [S.emb_ad, h, sub_self]; simp))

/-- The centralizer of the Lie algebra. -/
abbrev ctr (Γ : Subgroup (GL (Fin d) ℚ)) : Subgroup (GB d) :=
  cent (zclG (bar Γ)) (lieG (zclG (bar Γ)))

include S in
theorem finite_ctr : (ctr Γ : Set (GB d)).Finite := by
  have h0 : lieG (ctr Γ) = ⊥ := eq_bot_iff.2 fun y hy => by
    obtain ⟨hy, hc⟩ := (mem_lieG_cent (zclosed_zclG _)).1 hy
    rw [lieG_zclG_bar] at hy hc
    rw [Submodule.mem_bot]
    refine mb_ext_proj fun φ => ?_
    have := projM_mem hy φ
    have h0 : S.co (projM φ y) = 0 := S.eq_zero_of_comm fun v => by
      rw [S.emb_co _ this, ← projM_mul_right, ← projM_mul_left, hc _ (mb_mem_extB (S.emb_mem v))]
    rw [← S.emb_co _ this, h0, map_zero]
    ext; simp [projM]
  have := ProductTheory.mdim_of_lie (mgrp (ctr Γ)) (d := 0) (by
    change finrank Qbar (lieG (ctr Γ)) ≤ 0
    rw [h0]; simp)
  exact (ProductTheory.mdim_one.1 this).of_finite_image fun _ _ _ _ e => Units.ext e

/-- The equations of the centralizer. -/
def ctrEqs : Set (QPoly d) :=
  {f | MVan (mq Γ) f} ∪ {f | ∃ k i j, f = brP (S.emb (eb k)) i j}

theorem mem_ctr_of_eqs {g : GB d} (h : ∀ f ∈ S.ctrEqs, evB g f = 0) : g ∈ ctr Γ := by
  refine mem_cent.2 ⟨mem_zclG_of_evB fun f hf => h f (Or.inl hf), fun w hw => ?_⟩
  rw [Ad_eq_self_iff, ← sub_eq_zero]
  rw [lieG_zclG_bar] at hw
  refine (extB_le (T := LinearMap.ker (brB Qbar d g)) fun x hx => ?_) hw
  rw [← S.emb_co x hx, Calculus.Ad.vec_eq_sum (S.co x), map_sum, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul, mb_smul]
  refine Submodule.smul_mem _ _ ?_
  have : (brP (S.emb (eb k))).map (evB g) = 0 := by
    ext i j; exact h _ (Or.inr ⟨k, i, j, rfl⟩)
  rwa [map_brP, map_gen_evB, map_C_evB] at this

/-- A fixed integer polynomial vanishing on all entries of the centralizer, with a
certificate. -/
theorem exists_cert : ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ ij : Fin d × Fin d, ∃ n : ℕ,
    ((ProductTheory.gen (Fin d) ℚ).det * evZ F (X ij : QPoly d)) ^ n ∈ Ideal.span S.ctrEqs := by
  obtain ⟨F, hF, h⟩ := exists_poly_vanish (A := ⋃ ij : Fin d × Fin d,
    (fun g : GB d => (g : MB d) ij.1 ij.2) '' ctr Γ)
    (Set.finite_iUnion fun _ => S.finite_ctr.image _)
  refine ⟨F, hF, fun ij => ?_⟩
  change _ ∈ (Ideal.span S.ctrEqs).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
  intro x hx
  rw [aeval_eq_evB, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_gen_evB, map_evZ,
    show evB (ofCo x) (X ij) = x ij from eval₂Hom_X' _ _ _]
  by_cases hd : (ofCo x).det = 0
  · rw [hd, zero_mul]
  obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)
  have : g ∈ ctr Γ := S.mem_ctr_of_eqs fun f hf => by
    rw [hg]; exact hx f (Ideal.subset_span hf)
  refine mul_eq_zero_of_right _ (h _ (Set.mem_iUnion.2 ⟨ij, g, this, ?_⟩))
  change (g : MB d) ij.1 ij.2 = _
  rw [hg]; rfl

end AdSys

/-! ### Reduction modulo large primes -/

theorem ev_brP (z w : QMat d) : (brP w).map (ev z) = z * w - w * z := by
  rw [map_brP, ProductTheory.ev_gen]
  have : w.map ((ev z).comp C) = w := by ext i j; exact eval_C _
  rw [this]

/-- The roots of `F` modulo `p`. -/
def rootsMod (F : Polynomial ℤ) (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (F.map (Int.castRingHom (ZMod p))).roots.toFinset

theorem card_rootsMod (F : Polynomial ℤ) (p : ℕ) [Fact p.Prime] :
    (rootsMod F p).card ≤ F.natDegree :=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)

theorem map_ne_zero_mod {F : Polynomial ℤ} (hF : F ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : F.leadingCoeff.natAbs < p) : F.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  have h1 : ((F.leadingCoeff : ℤ) : ZMod p) = 0 := by
    simpa using congrArg (fun G : Polynomial (ZMod p) => G.coeff F.natDegree) h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (Polynomial.leadingCoeff_ne_zero.2 hF)
  exact absurd (Nat.le_of_dvd h2 (Int.natCast_dvd.1 h1)) (not_le.2 hp)

theorem mem_rootsMod {q₀ p : ℕ} [hp : Fact p.Prime] (hq : ¬ p ∣ q₀) {F : Polynomial ℤ}
    (hF : F.map (Int.castRingHom (ZMod p)) ≠ 0) (x : Expansion.sint q₀)
    (h : Ds 1 (evZ F ((x : ℚ) : ℚ_[p]))) :
    Expansion.sintMod (Calculus.Ad.coprime_p hq) x ∈ rootsMod F p := by
  have h1 : Expansion.Dv (p ^ 1) (evZ F x) := Expansion.dv_iff_dvdS.2
    ((Calculus.Ad.dvdS_iff_ds hq (evZ F x).2 1).2 (by
      change Ds _ ((Rat.castHom ℚ_[p]).comp (Expansion.sint q₀).subtype (evZ F x))
      rw [map_evZ]; exact h))
  rw [pow_one, Expansion.dv_sint_iff (Expansion.prime_mem_moduli hp.out hq), map_evZ] at h1
  rw [rootsMod, Multiset.mem_toFinset, Polynomial.mem_roots hF, Polynomial.IsRoot,
    Polynomial.eval_map]
  exact h1

/-- The number of matrices with entries in a fixed set. -/
theorem card_le_of_entries {p : ℕ} {X : Type*} [Finite X] (A : Finset (ZMod p))
    (f : X → Expansion.RMat p d) (hf : Function.Injective f) (h : ∀ x i j, f x i j ∈ A) :
    Nat.card X ≤ A.card ^ (d * d) := by
  refine (Nat.card_le_card_of_injective (fun x i j => (⟨f x i j, h x i j⟩ : A))
    fun x y e => hf (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun e i) j))).trans ?_
  simp [pow_mul]

namespace Cmp
variable {Γ : Subgroup (GL (Fin d) ℚ)} {S : AdSys Γ} {q₀ : ℕ} {G : Type} [Group G]
  (T : Cmp S q₀ G)

/-- Elements of the ideal of the centralizer are small on elements that act trivially
modulo `p`. -/
theorem bnd_span {f : QPoly d} (hf : f ∈ Ideal.span S.ctrEqs) : Bnd fun c p _ =>
    ¬ p ∣ q₀ → ∀ g, Dp 1 (T.aP p g - 1) → Ds (1 - c) (evP (T.oP p g) f) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with hf | ⟨k, i, j, rfl⟩
    · refine Bnd.of_forall fun c p _ _ g _ => ?_
      rw [oP_apply, evP_tp, mvan_mq.1 hf _ (T.mem g), Rat.cast_zero]
      exact Ds.zero _
    · refine (T.ctl_emb (eb k)).imp fun c p _ h hq g hV => ?_
      have e : ev (glMat (T.σ g)) (brP (S.emb (eb k)) i j) =
          (glMat (T.σ g) * S.emb (eb k) - S.emb (eb k) * glMat (T.σ g)) i j :=
        congrFun (congrFun (ev_brP _ _) i) j
      have e' : br (T.oP p g) (tp p (S.emb (eb k))) =
          tp p (glMat (T.σ g) * S.emb (eb k) - S.emb (eb k) * glMat (T.σ g)) := by
        rw [map_sub, map_mul, map_mul]; rfl
      have := h hq 1 g hV i j
      rw [e'] at this
      rwa [oP_apply, evP_tp, e]
  | zero => exact Bnd.of_forall fun c p _ _ g _ => by rw [map_zero]; exact Ds.zero _
  | add f f' _ _ h h' =>
    exact (h.and h').imp fun c p _ h hq g hV => by
      rw [map_add]; exact (h.1 hq g hV).add (h.2 hq g hV)
  | smul r f _ h =>
    exact (h.and (bnd_evP r)).scale 2 fun c c' p _ hc h hq g hV => by
      rw [smul_eq_mul, map_mul]
      exact ((h.2 _ (dp_pRep T.σ T.σ_int hq g)).mul (h.1 hq g hV)).mono (by omega)

theorem mem_kA_one {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) (g : G) :
    g ∈ T.kA p ↔ Dp 1 (T.aP p g - 1) := by
  simpa using mem_kfam_pow T.ρ T.ρ_int hq 1 g

/-- At large primes the kernel of the adjoint map modulo `p` has bounded size. -/
theorem exists_bound : ∃ B p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ →
    (T.kO p).relIndex (T.kA p) ≤ B := by
  obtain ⟨F, hF, h⟩ := S.exists_cert
  choose n hn using h
  obtain ⟨p₀, H⟩ := (Bnd.all fun ij => T.bnd_span (hn ij)).large
  refine ⟨F.natDegree ^ (d * d), p₀ + F.leadingCoeff.natAbs, fun p hp hlt hq => ?_⟩
  have hmod := Expansion.prime_mem_moduli hp.out hq
  have hF' := map_ne_zero_mod hF (p := p) (by omega)
  let φ := ((redOf (sRep T.σ T.σ_int) hmod.2).toHomUnits).comp (T.kA p).subtype
  have e : (T.kO p).subgroupOf (T.kA p) = φ.ker := by
    rw [← MonoidHom.comap_ker, ← (redFam_kfam T.σ T.σ_int).eq_ker hmod]; rfl
  rw [Subgroup.relIndex, e, Subgroup.index_ker]
  refine (card_le_of_entries (rootsMod F p) (fun x : φ.range => ((x : (Expansion.RMat p d)ˣ) :
    Expansion.RMat p d)) (fun x y e => Subtype.ext (Units.ext e)) ?_).trans
    (Nat.pow_le_pow_left (card_rootsMod F p) _)
  rintro ⟨_, g, rfl⟩ i j
  refine mem_rootsMod hq hF' (sRep T.σ T.σ_int g i j) ?_
  have h1 := H p (by omega) (i, j) hq g ((T.mem_kA_one hq g).1 g.2)
  rw [oP_apply, evP_tp, map_pow, map_mul, ev_det, ProductTheory.ev_gen, show (glMat (T.σ g)).det = 1 from det_eq_one S.conn (T.mem g), one_mul, map_evZ,
    ProductTheory.ev_X, Rat.cast_pow] at h1
  have h2 : evZ F ((glMat (T.σ g) i j : ℚ) : ℚ_[p]) = ((evZ F (glMat (T.σ g) i j) : ℚ) : ℚ_[p]) :=
    (map_evZ (Rat.castHom ℚ_[p]) F _).symm
  change Ds 1 (evZ F ((glMat (T.σ g) i j : ℚ) : ℚ_[p]))
  rw [h2]
  by_contra hc
  have h3 := Ds.of_not (i := 0) hc
  rw [neg_zero, zpow_zero] at h3
  exact Ds.not_of (i := 0) (by rw [neg_zero, zpow_zero, norm_pow]; exact one_le_pow₀ h3)
    (h1.mono (by simp))

end Cmp

end

end ModelSetup
