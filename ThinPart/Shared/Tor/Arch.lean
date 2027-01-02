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

public import ThinPart.Shared.Tor.Coll
public import ThinPart.Shared.Torus
public import ThinPart.OrbitGeom.PlacesC
public import ThinPart.GapTheory.AdjCartan

@[expose] public section

set_option linter.all false

/-!
# The archimedean torus

Every vector `u` in the real span of the logarithms of `k`-points of the torus is realized by
an element `t u` of `G` acting on the root spaces with eigenvalues `exp (-u)`. Conjugating a
point of the torus between two such elements shifts its logarithms accordingly.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.deprecated false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Torus
open OrbitGeom (cplx realC idem Pl MultFree blk locRep Compl plSet mem_plSet blkL)

noncomputable section

/-! ### Additive characters of monomials -/

theorem mono_hom {r : ℕ} {G H : Type} [CommGroup G] [AddCommGroup H] (f : G → H)
    (hf : ∀ x y, f (x * y) = f x + f y) (z : Fin r → G) (a : Fin r → ℤ) :
    f (mono z a) = ∑ j, a j • f (z j) := by
  let F : G →* Multiplicative H := MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x)) hf
  change Multiplicative.toAdd (F (∏ j, z j ^ a j)) = _
  rw [map_prod, toAdd_prod]
  exact sum_congr rfl fun j _ => by rw [map_zpow]; rfl

theorem ev_hom {S : RSys} {G R : Type} [CommGroup G] [CommRing R] (f : G → R)
    (hf : ∀ x y, f (x * y) = f x + f y) (z : Fin S.r → G) (i : Fin S.m) :
    S.ev (fun j => f (z j)) i = f (mono z (S.A i)) := by
  rw [mono_hom f hf, RSys.ev_apply]; simp

/-- Extension of a ring homomorphism to `ℂ`. -/
theorem exists_ext {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    (σ : k →+* ℂ) : ∃ τ : L →+* ℂ, τ.comp (algebraMap k L) = σ := by
  letI := σ.toAlgebra
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  exact ⟨(IsAlgClosed.lift : L →ₐ[k] ℂ).toRingHom, (IsAlgClosed.lift : L →ₐ[k] ℂ).comp_algebraMap⟩

/-- Descent of the property of preserving the bracket. -/
theorem preserves_down {D : ℕ} {k L : Type} [Field k] [Field L] (f : k →+* L)
    {c : Bracket D k} {a : Mat D k} (h : PreservesBracket (c.map f) (a.map f)) :
    PreservesBracket c a := fun x y => comp_inj f (by
  change f ∘ _ = f ∘ _
  rw [← map_mulVec', ← br_map, ← br_map, ← map_mulVec', ← map_mulVec', h])

/-! ### Real interpolation -/

theorem exists_real_interp {ι : Type} [Fintype ι] (d : ι → ℂ) (cj : ι → ι)
    (hcj : ∀ a, d (cj a) = starRingEnd ℂ (d a)) :
    ∃ κ : Fin (Fintype.card ι) → ℝ, ∀ a, ∑ j, (κ j : ℂ) * d a ^ (j : ℕ) = Real.log ‖d a‖ := by
  obtain ⟨κ, hκ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (mem_span_pow d (fun a => (Real.log ‖d a‖ : ℂ)) fun a b e => by rw [e])
  have h : ∀ a, ∑ j, κ j * d a ^ (j : ℕ) = Real.log ‖d a‖ := fun a => by
    simpa using congrFun hκ a
  refine ⟨fun j => (κ j).re, fun a => ?_⟩
  have h2 := congrArg (starRingEnd ℂ) (h (cj a))
  simp only [map_sum, map_mul, map_pow, hcj, Complex.conj_conj, Complex.norm_conj,
    Complex.conj_ofReal] at h2
  have h3 : ∀ j, ((κ j).re : ℂ) * d a ^ (j : ℕ) =
      (κ j * d a ^ (j : ℕ) + starRingEnd ℂ (κ j) * d a ^ (j : ℕ)) / 2 := fun j => by
    rw [Complex.re_eq_add_conj]; ring
  simp only [h3, ← sum_div, sum_add_distrib, h, h2]; ring

/-! ### Blocks -/

section Blocks
variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ} {P : Proj ck c φ} (hf : MultFree P) (σ : Pl P)

/-- The restriction of a real matrix to a block. -/
def locR : Mat n ℝ →ₗ[ℝ] Mat D ℂ where
  toFun M := (blk hf σ).loc (cplx n M)
  map_add' M N := by simp [OrbitGeom.Block.loc, Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by
    have : cplx n (r • M) = (r : ℂ) • cplx n M := by ext i j; simp [OrbitGeom.cplx_apply]
    simp [OrbitGeom.Block.loc, this]

theorem locR_apply (M : Mat n ℝ) : locR hf σ M = (blk hf σ).loc (cplx n M) := rfl

theorem locR_real (a : Mat D k) : locR hf σ (P.real a) = a.map σ := (blk hf σ).loc_ρ a

theorem locR_ad (x : Vec D k) :
    locR hf σ (ad c (φ x)) = ad (ck.map σ) ((σ : k →+* ℂ) ∘ x) := by
  rw [← P.real_ad, locR_real, ad_map]

theorem exists_locR_ad (X : Vec n ℝ) : ∃ y, locR hf σ (ad c X) = ad (ck.map σ) y :=
  P.induction (p := fun X => ∃ y, locR hf σ (ad c X) = ad (ck.map σ) y)
    (fun x => ⟨_, locR_ad hf σ x⟩) ⟨0, by simp⟩
    (fun _ _ ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [ad_add, map_add, hy, hy', ad_add]⟩)
    (fun r _ ⟨y, hy⟩ => ⟨(r : ℂ) • y, by rw [ad_smul, map_smul, hy, ad_smul]; rfl⟩) X

/-- The projection onto inner derivations is compatible with the blocks. -/
theorem locR_proj (hc : IsSemisimple c) (M : Mat n ℝ) {y : Vec D ℂ}
    (hy : locR hf σ M = ad (ck.map σ) y) :
    locR hf σ (ad c (LevelTheory.Ad.proj c M)) = ad (ck.map σ) y := by
  obtain ⟨y', hy'⟩ := exists_locR_ad hf σ (LevelTheory.Ad.proj c M)
  rw [hy']
  congr 1
  have hcσ := isSemisimple_map (σ : k →+* ℂ) P.simple.2.1
  refine LevelTheory.Ad.kil_ext hcσ fun z => ?_
  let N := ad c (LevelTheory.Ad.proj c M) - M
  have hN : locR hf σ N = ad (ck.map σ) (y' - y) := by
    rw [map_sub, hy, hy', ← adL_apply, ← adL_apply, ← adL_apply, map_sub]
  have key : ∀ x : Vec D k, killing (ck.map σ) (y' - y) ((σ : k →+* ℂ) ∘ x) = 0 := fun x => by
    rw [killing, ← hN, ad_map, locR_apply, ← (blk hf σ).loc_mul_ρ, (blk hf σ).trace_loc, idem,
      sum_mul, trace_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, trace_smul,
      show realC P (ad ck x) = cplx n (ad c (φ x)) by rw [← P.real_ad]; rfl,
      OrbitGeom.scalC_realC, ← map_mul, ← map_mul, OrbitGeom.trace_cplx, trace_mul_comm,
      Matrix.mul_assoc, ← (P.commute_scal_ad _ _).eq, ← P.real_ad, ← P.real_smul, ← ad_smul,
      P.real_ad, sub_mul, trace_sub, ← LevelTheory.Ad.kil_proj hc M]
    simp [killing]
  rw [← LevelTheory.Ad.expand z, ← kilL_apply, ← kilL_apply, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, kilL_apply, kilL_apply, ← sub_eq_zero, ← smul_sub, LevelTheory.Ad.bas,
    ← comp_single (σ : k →+* ℂ), ← kilL_apply, ← kilL_apply, ← LinearMap.sub_apply, ← map_sub,
    kilL_apply, key, smul_zero]

/-- The exponential acts on eigenvectors by the exponential. -/
theorem mexp_eig {M : Mat n ℝ} {v : Vec n ℂ} {r : ℝ} (h : cplx n M *ᵥ v = (r : ℂ) • v) :
    cplx n (NormedSpace.exp M) *ᵥ v = (Real.exp r : ℂ) • v := by
  let ℓ : Mat n ℝ →ₗ[ℝ] Vec n ℂ :=
    { toFun := fun M => cplx n M *ᵥ v
      map_add' := fun M N => by rw [map_add, add_mulVec]
      map_smul' := fun s M => by
        have : cplx n (s • M) = (s : ℂ) • cplx n M := by ext i j; simp [OrbitGeom.cplx_apply]
        rw [this, smul_mulVec]; rfl }
  have hp : ∀ j : ℕ, cplx n (M ^ j) *ᵥ v = ((r ^ j : ℝ) : ℂ) • v := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul]; simp [pow_succ']
  have h1 := (GapTheory.hasSum_mexp M).map ℓ ℓ.continuous_of_finiteDimensional
  have h2 : HasSum (fun j : ℕ => ((j.factorial : ℝ)⁻¹) • r ^ j) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' r
  let ℓ' : ℝ →ₗ[ℝ] Vec n ℂ := (LinearMap.toSpanSingleton ℝ _ v)
  refine h1.unique (show HasSum _ (ℓ' (Real.exp r)) from ?_)
  convert h2.map ℓ' ℓ'.continuous_of_finiteDimensional using 1
  ext j : 1
  change ℓ _ = ℓ' _
  rw [map_smul, map_smul]
  change _ • (cplx n (M ^ j) *ᵥ v) = _ • ((r ^ j : ℝ) • v)
  rw [hp]; rfl

theorem locR_exp {M : Mat n ℝ} (hM : Commute (cplx n M) (idem (realC P) σ))
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D ℂ) {d : ι → ℝ}
    (hd : locR hf σ M = B.dg fun a => d a) :
    locR hf σ (NormedSpace.exp M) = B.dg fun a => Real.exp (d a) := by
  refine B.eq_dg fun a => ?_
  have e : (blk hf σ).emb *ᵥ ((d a : ℂ) • B.v a) = cplx n M *ᵥ ((blk hf σ).emb *ᵥ B.v a) := by
    rw [← B.dg_v (fun a => (d a : ℂ)), ← hd, mulVec_mulVec, mulVec_mulVec, locR_apply,
      (blk hf σ).emb_loc hM]
  rw [mulVec_smul] at e
  rw [locR_apply, OrbitGeom.Block.loc, ← mulVec_mulVec, ← mulVec_mulVec, mexp_eig e.symm,
    mulVec_smul, mulVec_mulVec, (blk hf σ).pr_emb, one_mulVec]

theorem le_len_of_eig {g x : AdjointGroup c} {v : Vec D ℂ} {l : ℂ} (hv : v ≠ 0)
    (h : locRep hf σ g *ᵥ v = l • v) : ‖l‖ ≤ Real.exp ((OrbitGeom.opLen c).len (x⁻¹ * (g * x))) := by
  let w := locRep hf σ x⁻¹ *ᵥ v
  have hw : locRep hf σ x *ᵥ w = v := by
    simp only [w, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  have h1 := OrbitGeom.norm_blkL_le hf σ (x⁻¹ * (g * x)) w
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hw, h, mulVec_smul, map_smul,
    norm_smul] at h1
  refine le_of_mul_le_mul_right h1 (norm_pos_iff.2 fun h0 => hv ?_)
  rw [← hw, show w = 0 from (map_eq_zero_iff _ (OrbitGeom.blkL_injective hf σ)).1 h0, mulVec_zero]

open scoped ComplexOrder in
open scoped ComplexOrder in
/-- Eigenvalues at compact places have absolute value one. -/
theorem norm_eig_cpt (Q : Compl P) {τ : k →+* ℂ} (hτ : τ ∉ plSet P) {a : (Mat D k)ˣ}
    (ha : PreservesBracket ck (a : Mat D k)) {v : Vec D ℂ} {l : ℂ} (hv : v ≠ 0)
    (h : (a : Mat D k).map τ *ᵥ v = l • v) : ‖l‖ = 1 := by
  have h0 : OrbitGeom.mult (realC P) (OrbitGeom.idx0 P) τ = 0 := not_not.1 (mt mem_plSet.2 hτ)
  have h1 : OrbitGeom.mult (realC Q.pr) (OrbitGeom.idx0 P) τ ≠ 0 := by have := Q.one τ; omega
  let b := blk Q.free' ⟨τ, h1⟩
  have hH := OrbitGeom.posDef_neg_killing Q.cpt b.emb_injective
  have hK : (cplx Q.n' (Q.pr.real a))ᴴ * cplx Q.n' (-killingMat Q.c') * cplx Q.n' (Q.pr.real a) =
      cplx Q.n' (-killingMat Q.c') := by
    rw [OrbitGeom.conjTranspose_cplx, ← map_mul, ← map_mul, Matrix.mul_neg, Matrix.neg_mul,
      OrbitGeom.real_preserves Q.pr ha]
  have hinv := OrbitGeom.herm_pull_invariant (b.ρ_emb a).symm hK
  have hpos := (hH.dotProduct_mulVec_pos hv).ne'
  generalize b.embᴴ * cplx Q.n' (-killingMat Q.c') * b.emb = H at hinv hpos
  have h2 : star ((a : Mat D k).map τ *ᵥ v) ⬝ᵥ H *ᵥ ((a : Mat D k).map τ *ᵥ v) =
      star v ⬝ᵥ H *ᵥ v := by
    conv_rhs => rw [← hinv]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul] at h2
  have h3 : star l * l = 1 := mul_right_cancel₀ hpos (h2.trans (one_mul _).symm)
  have h4 := congrArg norm h3
  rw [norm_mul, norm_star, norm_one] at h4
  nlinarith [norm_nonneg l]

end Blocks

/-! ### The torus at infinity -/

/-- The value of a function on roots at a basis vector. -/
def ixv (S : RSys) (v : Fin S.m → ℝ) : S.Ix → ℝ := Sum.elim (fun _ => 0) v

theorem ixv_add (S : RSys) (v w : Fin S.m → ℝ) (a : S.Ix) : ixv S (v + w) a = ixv S v a + ixv S w a := by
  cases a <;> simp [ixv]

theorem ixv_smul (S : RSys) (r : ℝ) (v : Fin S.m → ℝ) (a : S.Ix) : ixv S (r • v) a = r * ixv S v a := by
  cases a <;> simp [ixv]

theorem ixv_zero (S : RSys) (a : S.Ix) : ixv S 0 a = 0 := by cases a <;> rfl

theorem ixv_neg (S : RSys) (v : Fin S.m → ℝ) (a : S.Ix) : ixv S (-v) a = -ixv S v a := by
  cases a <;> simp [ixv]

section Main
variable {A : Amb} {P : Arith A} {L : Type} [Field L] [NumberField L] [Algebra P.k L]
  [IsGalois P.k L] {hc : IsSemisimple P.ck} {g : Mat P.D P.k} (G : GTor hc L g)

/-- The logarithms of a point of the torus. -/
abbrev lg (z : Fin G.S.r → Lˣ) : LogVec L G.S.m := logOf (monoM G.S.A z)

/-- The real span of the logarithms of `k`-points. -/
def logSp : Submodule ℝ (LogVec L G.S.m) := Submodule.span ℝ {u | ∃ z, G.Rat' z ∧ u = lg G z}

theorem log_mono_mul (τ : L →+* ℂ) (x y : Lˣ) :
    Real.log ‖τ ((x * y : Lˣ) : L)‖ = Real.log ‖τ x‖ + Real.log ‖τ y‖ := by
  rw [Units.val_mul, map_mul, norm_mul, Real.log_mul (by simp) (by simp)]

theorem ixv_lg (z : Fin G.S.r → Lˣ) (τ : L →+* ℂ) (a : G.S.Ix) :
    ixv G.S (lg G z τ) a = Real.log ‖τ ((tor z a : Lˣ) : L)‖ := by
  cases a <;> simp [ixv, lg, logOf, monoM]

theorem logSp_neg {u : LogVec L G.S.m} (hu : u ∈ logSp G) (τ : L →+* ℂ) (i : Fin G.S.m) :
    u τ (G.S.neg i) = -u τ i := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨z, hz, rfl⟩ := hu
    simp [lg, logOf, monoM, G.S.A_neg]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]; ring
  | smul r _ _ h => simp [h]

/-- The frame at an embedding. -/
abbrev bas (τ : L →+* ℂ) : DBas G.S.Ix P.D ℂ := G.R.toDBas.map τ

theorem map_eq_dg {z : Fin G.S.r → Lˣ} {a : Mat P.D P.k}
    (ha : a.map (algebraMap P.k L) = G.R.T z) (τ : L →+* ℂ) :
    a.map (τ.comp (algebraMap P.k L)) = (bas G τ).dg fun b => τ ((tor z b : Lˣ) : L) := by
  change (a.map (algebraMap P.k L)).map τ = _
  rw [ha, coe_T]; exact (G.R.map_dg τ _).symm

theorem aut_of_T {z : Fin G.S.r → Lˣ} {a : (Mat P.D P.k)ˣ}
    (ha : (a : Mat P.D P.k).map (algebraMap P.k L) = G.R.T z) : a ∈ autGroup P.ck :=
  preserves_down (algebraMap P.k L) (by rw [ha]; exact G.R.T_mem G.ss z)

theorem v_ne {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} (B : DBas ι D ℂ) (a : ι) :
    B.v a ≠ 0 := fun h => by simpa [h] using B.co_v_self a

/-- Logarithms vanish at compact places. -/
theorem logSp_cpt (Q : Compl P.pr) {u : LogVec L G.S.m} (hu : u ∈ logSp G) {τ : L →+* ℂ}
    (hτ : τ.comp (algebraMap P.k L) ∉ plSet P.pr) (i : Fin G.S.m) : u τ i = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨z, hz, rfl⟩ := hu
    obtain ⟨a, ha⟩ := (G.exists_down_iff z).2 hz
    refine Real.log_eq_zero.2 (.inr (.inl (norm_eig_cpt Q hτ (aut_of_T G ha)
      (v_ne (bas G τ) (.inr i)) ?_)))
    rw [map_eq_dg G ha, DBas.dg_v]; rfl
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul r _ _ h => simp [h]

variable (hf : MultFree P.pr)

/-- `M` acts on the root spaces with eigenvalues `f (u τ i)`. -/
def Acts (f : ℝ → ℝ) (u : LogVec L G.S.m) (M : Pl P.pr → Mat P.D ℂ) : Prop :=
  ∀ (τ : L →+* ℂ) (σ : Pl P.pr), τ.comp (algebraMap P.k L) = σ →
    M σ = (bas G τ).dg fun a => f (ixv G.S (u τ) a)

theorem exists_lie_lg {z : Fin G.S.r → Lˣ} (hz : G.Rat' z) :
    ∃ X : Vec A.n ℝ, Acts G id (lg G z) fun σ => locR hf σ (ad A.c X) := by
  classical
  obtain ⟨a, ha⟩ := (G.exists_down_iff z).2 hz
  let d : (L →+* ℂ) × G.S.Ix → ℂ := fun p => p.1 ((tor z p.2 : Lˣ) : L)
  obtain ⟨κ, hκ⟩ := exists_real_interp d
    (fun p => ((starRingEnd ℂ).comp p.1, p.2)) fun p => rfl
  let M : Mat A.n ℝ := ∑ j, κ j • P.pr.real ((a : Mat P.D P.k) ^ (j : ℕ))
  refine ⟨LevelTheory.Ad.proj A.c M, fun τ σ e => ?_⟩
  obtain ⟨σ, hσ⟩ := σ
  subst e
  have hM : locR hf ⟨_, hσ⟩ M = (bas G τ).dg fun b => ixv G.S (lg G z τ) b := by
    simp only [M, map_sum, map_smul, locR_real, Matrix.map_pow, map_eq_dg G ha, DBas.dg_pow]
    simp only [← Complex.coe_smul, DBas.dg_smul, DBas.dg_sum]
    congr 1; ext b
    rw [ixv_lg, Finset.sum_apply]; exact hκ (τ, b)
  have had : ad ((P.ck.map (algebraMap P.k L)).map τ)
      ((G.R.map τ).cart fun j => (Real.log ‖τ (z j)‖ : ℂ)) =
      (bas G τ).dg fun b => ixv G.S (lg G z τ) b := by
    rw [ad_cart]; congr 1; ext b
    rw [ixv_lg]
    rcases b with b | i
    · simp [RSys.evI]
    · rw [tor_inr, ← ev_hom (S := G.S) (fun x : Lˣ => Real.log ‖τ x‖) (log_mono_mul τ)]
      simp [RSys.evI, RSys.ev_apply]
  exact (locR_proj hf ⟨_, hσ⟩ A.adm.2.1 M (hM.trans had.symm)).trans had

theorem exists_lie {u : LogVec L G.S.m} (hu : u ∈ logSp G) :
    ∃ X : Vec A.n ℝ, Acts G id u fun σ => locR hf σ (ad A.c X) := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨z, hz, rfl⟩ := hu; exact exists_lie_lg G hf hz
  | zero => exact ⟨0, fun τ σ _ => by simp [ixv_zero, DBas.dg]⟩
  | add u u' _ _ h1 h2 =>
    obtain ⟨X, hX⟩ := h1; obtain ⟨Y, hY⟩ := h2
    refine ⟨X + Y, fun τ σ e => ?_⟩
    simp only [ad_add, map_add, hX τ σ e, hY τ σ e, DBas.dg_add]
    congr 1; ext b; simp [ixv_add]
  | smul r u _ h =>
    obtain ⟨X, hX⟩ := h
    refine ⟨r • X, fun τ σ e => ?_⟩
    simp only [ad_smul, map_smul, hX τ σ e, ← Complex.coe_smul, DBas.dg_smul]
    congr 1; ext b; simp [ixv_smul]

theorem eq_of_acts {g₁ g₂ : A.G}
    (h : ∀ (τ : L →+* ℂ) (σ : Pl P.pr), τ.comp (algebraMap P.k L) = σ →
      locRep hf σ g₁ = locRep hf σ g₂) : g₁ = g₂ := by
  refine OrbitGeom.mat_injective (Matrix.ext fun i j => Complex.ofReal_injective ?_)
  refine congrFun (congrFun (OrbitGeom.eq_of_loc_eq hf
    (fun σ => OrbitGeom.commute_idem_mat hf g₁ σ) (fun σ => OrbitGeom.commute_idem_mat hf g₂ σ)
    fun σ => ?_) i) j
  obtain ⟨τ, e⟩ := exists_ext (L := L) (σ : P.k →+* ℂ)
  exact h τ σ e

/-- **Archimedean shifts.** -/
theorem exists_shift : ∃ t : LogVec L G.S.m → A.G,
    ∀ u ∈ logSp G, ∀ u' ∈ logSp G, ∀ (z : Fin G.S.r → Lˣ) (a : (Mat P.D P.k)ˣ) (h : A.G),
      (a : Mat P.D P.k).map (algebraMap P.k L) = G.R.T z → P.pr.real a = mat h →
      t u * h = h * t u ∧ ∀ (x : A.G) τ i,
        |lg G z τ i + u τ i - u' τ i| ≤ A.disp ((t u)⁻¹ * h * t u') x := by
  classical
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  let hf : MultFree P.pr := Q.free
  let t : LogVec L G.S.m → A.G := fun u =>
    if hu : u ∈ logSp G then GapTheory.expG A.adm.2.1 (exists_lie G hf (neg_mem hu)).choose else 1
  have ht : ∀ u ∈ logSp G, ∀ (τ : L →+* ℂ) (σ : Pl P.pr), τ.comp (algebraMap P.k L) = σ →
      locRep hf σ (t u) = (bas G τ).dg fun a => Real.exp (ixv G.S (-u τ) a) := fun u hu τ σ e =>
    by
      simp only [t, dif_pos hu]
      exact locR_exp hf σ (OrbitGeom.commute_idem_ad P.pr σ _).symm _ (d := ixv G.S (-u τ))
        ((exists_lie G hf (neg_mem hu)).choose_spec τ σ e)
  refine ⟨t, fun u hu u' hu' z a h ha hh => ?_⟩
  have hl : ∀ (τ : L →+* ℂ) (σ : Pl P.pr), τ.comp (algebraMap P.k L) = σ →
      locRep hf σ h = (bas G τ).dg fun b => τ ((tor z b : Lˣ) : L) := by
    rintro τ ⟨σ, _⟩ rfl; rw [OrbitGeom.locRep_eq hf _ hh, map_eq_dg G ha]
  refine ⟨eq_of_acts (L := L) hf fun τ σ e => ?_, fun x τ i => ?_⟩
  · rw [map_mul, map_mul, hl τ σ e, ht u hu τ σ e, DBas.dg_mul, DBas.dg_mul, mul_comm]
  by_cases hτ : τ.comp (algebraMap P.k L) ∈ plSet P.pr
  swap
  · have hz : G.Rat' z := (G.exists_down_iff z).1 ⟨a, ha⟩
    rw [logSp_cpt G Q (u := lg G z) (Submodule.subset_span ⟨z, hz, rfl⟩) hτ,
      logSp_cpt G Q hu hτ, logSp_cpt G Q hu' hτ]
    simp only [add_zero, sub_zero, abs_zero]
    exact (OrbitGeom.opLen A.c).len_nonneg _
  let σ : Pl P.pr := ⟨_, mem_plSet.1 hτ⟩
  have hinv : locRep hf σ (t u)⁻¹ = (bas G τ).dg fun b => Real.exp (ixv G.S (u τ) b) := by
    have : locRep hf σ (t u) * (bas G τ).dg (fun b => Real.exp (ixv G.S (u τ) b)) = 1 := by
      rw [ht u hu τ σ rfl, DBas.dg_mul, ← (bas G τ).dg_one]
      congr 1; ext b
      simp only [Pi.neg_apply, ixv_neg, Pi.mul_apply, Pi.one_apply, ← Complex.ofReal_mul,
        ← Real.exp_add]; simp
    rw [← mul_one (locRep hf σ (t u)⁻¹), ← this, ← mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, one_mul]
  let l : G.S.Ix → ℂ := fun b => Real.exp (ixv G.S (u τ) b) * τ ((tor z b : Lˣ) : L) *
    Real.exp (ixv G.S (-u' τ) b)
  have hl' : locRep hf σ ((t u)⁻¹ * h * t u') = (bas G τ).dg l := by
    rw [map_mul, map_mul, hinv, hl τ σ rfl, ht u' hu' τ σ rfl, DBas.dg_mul, DBas.dg_mul]; rfl
  have key : ∀ i, lg G z τ i + u τ i - u' τ i ≤ A.disp ((t u)⁻¹ * h * t u') x := fun i => by
    have := le_len_of_eig hf σ (x := x) (v_ne (bas G τ) (.inr i))
      (by rw [hl']; exact DBas.dg_v _ _ _)
    have h0 : 0 < ‖τ ((mono z (G.S.A i) : Lˣ) : L)‖ := by simp
    have hn : ‖l (.inr i)‖ = Real.exp (lg G z τ i + u τ i - u' τ i) := by
      simp only [l, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ixv, Sum.elim_inr, Pi.neg_apply, tor_inr, Real.exp_sub, Real.exp_add, Real.exp_neg, norm_inv,
        lg, logOf, monoM, Real.exp_log h0]
      ring
    rwa [hn, Real.exp_le_exp] at this
  rw [abs_le]
  refine ⟨?_, key i⟩
  have h1 := key (G.S.neg i)
  rw [logSp_neg G (Submodule.subset_span ⟨z, (G.exists_down_iff z).1 ⟨a, ha⟩, rfl⟩),
    logSp_neg G hu, logSp_neg G hu'] at h1
  linarith

end Main

end

end Shared.Tor
