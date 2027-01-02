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

public import ThinPart.OrbitGeom.OpLen
public import ThinPart.OrbitGeom.Places
public import ThinPart.LieArith.RealProj

@[expose] public section

set_option linter.all false

/-!
# The places of a real projection

For a real projection `φ : k^D → ℝ^n` with compact complement `ψ : k^D → ℝ^n'`, each complex
embedding of `k` occurs exactly once in `ℝ^n ⊗ ℂ` or in `ℝ^n' ⊗ ℂ`. The adjoint group commutes
with the action of `k` and acts on each block of `ℝ^n ⊗ ℂ`, preserving a nonzero bilinear form.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith
open scoped Classical

noncomputable section

variable {k : Type} [Field k] [NumberField k] {D n n' : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

/-- Complexification of real matrices. -/
def cplx (n : ℕ) : Mat n ℝ →+* Mat n ℂ := Complex.ofRealHom.mapMatrix

theorem cplx_apply (A : Mat n ℝ) (i j : Fin n) : cplx n A i j = A i j := rfl

theorem trace_cplx (A : Mat n ℝ) : (cplx n A).trace = A.trace := by simp [cplx, trace]

theorem cplx_transpose (A : Mat n ℝ) : cplx n Aᵀ = (cplx n A)ᵀ := rfl

/-- The complexified realization. -/
def realC (P : Proj ck c φ) : Mat D k →+* Mat n ℂ := (cplx n).comp P.real

theorem scalC_realC (P : Proj ck c φ) (r : k) : scalC (realC P) r = cplx n (P.scal r) := rfl

/-! ### Each embedding occurs once -/

/-- The index `0` in `Fin D`. -/
def idx0 (P : Proj ck c φ) : Fin D := ⟨0, P.simple.1⟩

theorem scal_mulVec (P : Proj ck c φ) (r : k) (x : Vec D k) : P.scal r *ᵥ φ x = φ (r • x) := by
  rw [P.scal_apply, P.real_mulVec, smul_mulVec, one_mulVec]

/-- The trace of multiplication by `r` on `k^D ⊗ ℝ`. -/
theorem trace_add_trace {c' : Bracket n' ℝ} {ψ : Vec D k →+ Vec n' ℝ} (P : Proj ck c φ)
    (P' : Proj ck c' ψ) (hdim : n + n' = D * finrank ℚ k)
    (hspan : Submodule.span ℝ (Set.range fun x => (φ x, ψ x)) = ⊤) (r : k) :
    (P.scal r).trace + (P'.scal r).trace = D * (Algebra.trace ℚ k r : ℝ) := by
  let b := finBasis ℚ k
  let B : Basis (Σ _ : Fin D, Fin (finrank ℚ k)) ℚ (Vec D k) := Pi.basis fun _ => b
  let Φ : Vec D k →+ Vec n ℝ × Vec n' ℝ := φ.prod ψ
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i => Φ (B i)) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change Φ x ∈ _
    rw [← B.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B' := basisOfTopLeSpanOfCardEqFinrank _ hsp (by simp [hdim])
  have hB' : ∀ i, B' i = Φ (B i) := fun i => by simp [B']
  let T := (toLin' (P.scal r)).prodMap (toLin' (P'.scal r))
  have hT : ∀ x, T (Φ x) = Φ (r • x) := fun x => Prod.ext (scal_mulVec P r x) (scal_mulVec P' r x)
  have hrepr : ∀ x i, B'.repr (Φ x) i = B.repr x i := fun x i => by
    have : Φ x = ∑ j, ((B.repr x j : ℚ) : ℝ) • B' j := by
      conv_lhs => rw [← B.sum_repr x]
      simp only [map_sum, map_rat_smul, hB', Rat.cast_smul_eq_qsmul]
    rw [this, B'.repr_sum_self]
  have h1 : LinearMap.trace ℝ _ T = (P.scal r).trace + (P'.scal r).trace := by
    rw [LinearMap.trace_prodMap', trace_toLin'_eq, trace_toLin'_eq]
  rw [← h1, LinearMap.trace_eq_matrix_trace ℝ B', Algebra.trace_apply,
    LinearMap.trace_eq_matrix_trace ℚ b]
  simp only [trace, Matrix.diag, LinearMap.toMatrix_apply, hB', hT, hrepr, Fintype.sum_sigma]
  have : ∀ i j, B.repr (r • B ⟨i, j⟩) ⟨i, j⟩ = b.repr (r * b j) j := fun i j => by
    simp [B, Pi.basis_apply, Pi.basis_repr]
  simp [this]

theorem eq_of_sum_emb_eq {f g : (k →+* ℂ) → ℂ}
    (h : ∀ r, ∑ σ : k →+* ℂ, f σ * σ r = ∑ σ : k →+* ℂ, g σ * σ r) : f = g := by
  have hli : LinearIndependent ℂ fun σ : k →+* ℂ => (σ : k → ℂ) :=
    (linearIndependent_monoidHom k ℂ).comp (fun σ : k →+* ℂ => (σ : k →* ℂ))
      fun σ τ h => RingHom.ext fun x => DFunLike.congr_fun h x
  rw [← sub_eq_zero]
  funext σ
  refine Fintype.linearIndependent_iff.1 hli (f - g) (funext fun r => ?_) σ
  simpa [sub_mul, sum_sub_distrib, sub_eq_zero] using h r

theorem trace_scalC (ρ : Mat D k →+* Mat n ℂ) (i₀ : Fin D) (r : k) :
    (scalC ρ r).trace = D * ∑ σ, (mult ρ i₀ σ : ℂ) * σ r := by
  rw [scalC_apply, trace_ρ ρ i₀, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [trace_smul]; ring

/-- Each complex embedding occurs exactly once in the two factors together. -/
theorem mult_add_mult {c' : Bracket n' ℝ} {ψ : Vec D k →+ Vec n' ℝ} (P : Proj ck c φ)
    (P' : Proj ck c' ψ) (hdim : n + n' = D * finrank ℚ k)
    (hspan : Submodule.span ℝ (Set.range fun x => (φ x, ψ x)) = ⊤) (σ : k →+* ℂ) :
    mult (realC P) (idx0 P) σ + mult (realC P') (idx0 P) σ = 1 := by
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast P.simple.1.ne'
  have := eq_of_sum_emb_eq (k := k)
    (f := fun σ => (mult (realC P) (idx0 P) σ : ℂ) + mult (realC P') (idx0 P) σ) (g := fun _ => 1)
    fun r => by
      apply mul_left_cancel₀ hD
      simp only [add_mul, sum_add_distrib, one_mul, mul_add, ← trace_scalC, sum_emb_eq_trace,
        scalC_realC, trace_cplx]
      simpa using congrArg (fun x : ℝ => (x : ℂ)) (trace_add_trace P P' hdim hspan r)
  exact_mod_cast congrFun this σ

/-! ### The adjoint group commutes with scalars -/

theorem commute_of_commute_ad (P : Proj ck c φ) {g : AdjointGroup c} {r : k} (a : Mat D k) :
    Commute (mat g * P.scal r * mat g⁻¹) (P.real a) := by
  refine P.commute_real (fun x => ?_) a
  have had : ∀ (g : AdjointGroup c) v, ad c (mat g *ᵥ v) = mat g * ad c v * mat g⁻¹ :=
    fun g v => by rw [← ad_mulVec_of_preserves (preserves_mat g), Matrix.mul_assoc, mat_mul_inv,
      Matrix.mul_one]
  have := (P.commute_scal_ad r (mat g⁻¹ *ᵥ φ x)).eq
  rw [had] at this
  change _ * _ = _ * _
  calc mat g * P.scal r * mat g⁻¹ * ad c (φ x)
      = mat g * (P.scal r * (mat g⁻¹ * ad c (φ x) * mat g⁻¹⁻¹)) * mat g⁻¹ := by
        simp only [inv_inv, Matrix.mul_assoc, mat_mul_inv, Matrix.mul_one]
    _ = _ := by
        rw [this]
        simp only [inv_inv, ← Matrix.mul_assoc, mat_mul_inv, Matrix.one_mul]

theorem commute_realC_of {X : Mat n ℝ} (P : Proj ck c φ) (h : ∀ a, Commute X (P.real a))
    (a : Mat D k) : Commute (cplx n X) (realC P a) := (h a).map (cplx n)

theorem continuous_cplx : Continuous (cplx n) :=
  continuous_id.matrix_map Complex.continuous_ofReal

/-- The embeddings of `k` occurring in `ℝ^n`. -/
abbrev Pl (P : Proj ck c φ) : Type := {σ : k →+* ℂ // mult (realC P) (idx0 P) σ ≠ 0}

/-- Multiplicities in `ℝ^n` are at most one. -/
def MultFree (P : Proj ck c φ) : Prop := ∀ σ, mult (realC P) (idx0 P) σ ≤ 1

theorem MultFree.eq_one {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) :
    mult (realC P) (idx0 P) σ = 1 := le_antisymm (h σ) (Nat.pos_of_ne_zero σ.2)

/-- The block attached to an embedding occurring in `ℝ^n`. -/
def blk {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) : Block (realC P) (idem (realC P) σ) σ :=
  (nonempty_block _ _ (h.eq_one σ)).some

theorem eq_of_loc_eq {P : Proj ck c φ} (h : MultFree P) {X Y : Mat n ℂ}
    (hX : ∀ σ : Pl P, Commute X (idem (realC P) σ)) (hY : ∀ σ : Pl P, Commute Y (idem (realC P) σ))
    (hXY : ∀ σ : Pl P, (blk h σ).loc X = (blk h σ).loc Y) : X = Y := by
  have : ∀ σ, X * idem (realC P) σ = Y * idem (realC P) σ := fun σ => by
    by_cases h0 : mult (realC P) (idx0 P) σ = 0
    · simp [idem_eq_zero _ _ h0]
    let b := blk h ⟨σ, h0⟩
    have e : ∀ Z, Commute Z (idem (realC P) σ) → Z * idem (realC P) σ = b.emb * b.loc Z * b.pr :=
      fun Z hZ => by rw [b.emb_loc hZ, Matrix.mul_assoc, b.emb_pr]
    rw [e X (hX ⟨σ, h0⟩), e Y (hY ⟨σ, h0⟩), hXY]
  rw [← mul_one X, ← mul_one Y, ← sum_idem (realC P), mul_sum, mul_sum]
  exact sum_congr rfl fun σ _ => this σ

theorem sum_emb_pr {P : Proj ck c φ} (h : MultFree P) : ∑ σ : Pl P, (blk h σ).emb * (blk h σ).pr = 1 := by
  simp only [Block.emb_pr]
  rw [← sum_idem (realC P), ← sum_subtype (univ.filter fun σ => mult (realC P) (idx0 P) σ ≠ 0)
    (p := fun σ => mult (realC P) (idx0 P) σ ≠ 0) (by simp) (idem (realC P))]
  exact sum_filter_of_ne fun σ _ hne h0 => hne (idem_eq_zero _ _ h0)

/-- Elements of the adjoint group commute with the action of `k`. -/
theorem commute_scalC_mat {P : Proj ck c φ} (h : MultFree P) (g : AdjointGroup c) (r : k) :
    Commute (cplx n (mat g)) (scalC (realC P) r) := by
  let X : AdjointGroup c → Mat D k → Mat n ℂ := fun g a =>
    cplx n (mat g) * realC P a * cplx n (mat g⁻¹)
  let S : AdjointGroup c → k → Mat n ℂ := fun g r => X g (r • 1)
  have hS : ∀ g r, S g r = cplx n (mat g * P.scal r * mat g⁻¹) := fun g r => by
    simp only [S, X, map_mul, P.scal_apply]; rfl
  have hcomm : ∀ g r a, Commute (S g r) (realC P a) := fun g r => by
    rw [hS]; exact commute_realC_of P (commute_of_commute_ad P)
  have hidem : ∀ g r (σ : k →+* ℂ), Commute (S g r) (idem (realC P) σ) := fun g r =>
    commute_idem_of _ fun s => by rw [scalC_apply]; exact hcomm g r _
  have hinv : ∀ g : AdjointGroup c, cplx n (mat g⁻¹) * cplx n (mat g) = 1 := fun g => by
    rw [← map_mul, mat_inv_mul, map_one]
  have hinv' : ∀ g : AdjointGroup c, cplx n (mat g) * cplx n (mat g⁻¹) = 1 := fun g => by
    rw [← map_mul, mat_mul_inv, map_one]
  have hS1 : ∀ r, S 1 r = scalC (realC P) r := fun r => by simp [S, X, scalC_apply]
  have key : S g r = S 1 r := by
    refine eq_of_loc_eq h (fun σ => hidem g r σ) (fun σ => hidem 1 r σ) fun σ => ?_
    let b := blk h σ
    let i₀ := idx0 P
    let z : AdjointGroup c → k → ℂ := fun g r => b.loc (S g r) i₀ i₀
    have hz : ∀ g r, b.loc (S g r) = z g r • 1 := fun g r => by
      obtain ⟨w, hw⟩ := b.exists_loc_eq_smul (hcomm g r)
      simp [z, hw, i₀]
    have hmul : ∀ g r s, z g (r * s) = z g r * z g s := fun g r s => by
      have : S g (r * s) = S g r * S g s := by
        simp only [S, X, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (cplx n (mat g⁻¹)), hinv, Matrix.one_mul,
          ← Matrix.mul_assoc (realC P _), ← map_mul, smul_mul_smul_comm, mul_one]
      simp only [z]
      rw [this, b.loc_mul _ (hidem g s σ), hz, hz]
      simp [mul_comm]
    have hadd : ∀ g r s, z g (r + s) = z g r + z g s := fun g r s => by
      simp [z, S, X, add_smul, Matrix.mul_add, Matrix.add_mul, Block.loc]
    have hone : ∀ g, z g 1 = 1 := fun g => by simp [z, S, X, hinv', b.loc_one]
    let χ : AdjointGroup c → k →+* ℂ := fun g =>
      { toFun := z g, map_one' := hone g, map_mul' := hmul g, map_add' := hadd g,
        map_zero' := by simp [z, S, X, Block.loc] }
    have hcont : Continuous fun g => z g r := by
      have : Continuous fun g : AdjointGroup c => S g r :=
        ((continuous_cplx.comp continuous_mat).matrix_mul continuous_const).matrix_mul
          (continuous_cplx.comp (continuous_mat.comp continuous_inv))
      exact ((continuous_const.matrix_mul this).matrix_mul continuous_const).matrix_elem i₀ i₀
    have hfin : (Set.range fun τ : k →+* ℂ => τ r).Finite := Set.finite_range _
    have := isPreconnected_adjointGroup.constant_of_mapsTo hfin.isDiscrete hcont.continuousOn
      (fun g _ => ⟨χ g, rfl⟩) (Set.mem_univ g) (Set.mem_univ 1)
    rw [hz, hz, this]
  rw [hS1] at key
  change _ * _ = _ * _
  conv_rhs => rw [← key]
  simp only [S, X, ← scalC_apply, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-! ### Action on the blocks and invariant forms -/

theorem commute_idem_mat {P : Proj ck c φ} (h : MultFree P) (g : AdjointGroup c) (σ : k →+* ℂ) :
    Commute (cplx n (mat g)) (idem (realC P) σ) := commute_idem_of _ (commute_scalC_mat h g) σ

/-- The action of the adjoint group on a block. -/
def locRep {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) : AdjointGroup c →* Mat D ℂ where
  toFun g := (blk h σ).loc (cplx n (mat g))
  map_one' := by rw [mat_one, map_one, Block.loc_one]
  map_mul' g g' := by rw [mat_mul, map_mul, Block.loc_mul _ _ (commute_idem_mat h g' σ)]

theorem locRep_apply {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : AdjointGroup c) :
    locRep h σ g = (blk h σ).loc (cplx n (mat g)) := rfl

theorem gram_of_preserves {g : GL (Fin n) ℝ} (hg : PreservesBracket c (g : Mat n ℝ)) :
    (g : Mat n ℝ)ᵀ * killingMat c * (g : Mat n ℝ) = killingMat c := by
  refine Matrix.ext fun i j => ?_
  have := killing_mulVec hg (Pi.single i 1) (Pi.single j 1)
  rwa [← form_killingMat, ← form_killingMat, ← form_transpose_mul, ← form_mul, form_single,
    form_single] at this

theorem mat_ext_form {A B : Mat n ℝ} (h : ∀ x y, form A x y = form B x y) : A = B :=
  Matrix.ext fun i j => by simpa [form_single] using h (Pi.single i 1) (Pi.single j 1)

theorem killing_real (P : Proj ck c φ) (x y : Vec D k) :
    killing c (φ x) (φ y) = (P.real (ad ck x * ad ck y)).trace := by
  rw [killing, map_mul, P.real_ad, P.real_ad]

/-- Scalars are self-adjoint for the Killing form. -/
theorem scal_selfAdj (P : Proj ck c φ) (r : k) :
    (P.scal r)ᵀ * killingMat c = killingMat c * P.scal r := by
  refine mat_ext_form fun u v => ?_
  rw [form_transpose_mul, form_mul]
  refine P.induction (p := fun u => form (killingMat c) (P.scal r *ᵥ u) v =
    form (killingMat c) u (P.scal r *ᵥ v))
    (fun x => ?_) (by simp [form_zero_left])
    (fun a b ha hb => by simp only [mulVec_add, form_add_left, ha, hb])
    (fun s a ha => by simp only [mulVec_smul, form_smul_left, ha]) u
  refine P.induction (p := fun v => form (killingMat c) (P.scal r *ᵥ φ x) v =
    form (killingMat c) (φ x) (P.scal r *ᵥ v)) (fun y => ?_) (by simp [form_zero_right])
    (fun a b ha hb => by simp only [mulVec_add, form_add_right, ha, hb])
    (fun s a ha => by simp only [mulVec_smul, form_smul_right, ha]) v
  simp only [form_killingMat, scal_mulVec, killing_real P, ad_smul, smul_mul_assoc, mul_smul_comm]

theorem idem_selfAdj (P : Proj ck c φ) (σ : k →+* ℂ) :
    (idem (realC P) σ)ᵀ * cplx n (killingMat c) = cplx n (killingMat c) * idem (realC P) σ := by
  simp only [idem, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc,
    mul_smul_comm, scalC_realC, ← cplx_transpose, ← map_mul, scal_selfAdj]

/-- The restriction of the Killing form to a block. -/
def blkForm {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) : Mat D ℂ :=
  (blk h σ).embᵀ * cplx n (killingMat c) * (blk h σ).emb

theorem locRep_pres {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) (g : AdjointGroup c) :
    (locRep h σ g)ᵀ * blkForm h σ * locRep h σ g = blkForm h σ := by
  have e := (blk h σ).emb_loc (commute_idem_mat h g σ)
  have hg : (cplx n (mat g))ᵀ * cplx n (killingMat c) * cplx n (mat g) =
      cplx n (killingMat c) := by
    rw [← cplx_transpose, ← map_mul, ← map_mul, gram_of_preserves (preserves_mat g)]
  rw [locRep_apply, blkForm]
  calc _ = ((blk h σ).emb * (blk h σ).loc (cplx n (mat g)))ᵀ * cplx n (killingMat c) *
        ((blk h σ).emb * (blk h σ).loc (cplx n (mat g))) := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [e, transpose_mul]
        conv_rhs => rw [← hg]
        simp only [Matrix.mul_assoc]

theorem blkForm_ne (hc : IsSemisimple c) {P : Proj ck c φ} (h : MultFree P) (σ : Pl P) :
    blkForm h σ ≠ 0 := fun h0 => by
  have h1 : (idem (realC P) σ)ᵀ * cplx n (killingMat c) * idem (realC P) σ = 0 := by
    have : (blk h σ).prᵀ * blkForm h σ * (blk h σ).pr = 0 := by rw [h0]; simp
    rw [← (blk h σ).emb_pr, transpose_mul]
    simpa only [blkForm, Matrix.mul_assoc] using this
  rw [idem_selfAdj, Matrix.mul_assoc, idem_mul_self] at h1
  have h2 : idem (realC P) σ = 0 := by
    have := congrArg (cplx n (killingMat c)⁻¹ * ·) h1
    simpa only [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul _ hc.nondeg, map_one,
      Matrix.one_mul, Matrix.mul_zero] using this
  have := trace_idem_mul (realC P) (idx0 P) σ 1
  rw [show idem (realC P) σ = 0 from h2, h.eq_one σ] at this
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast P.simple.1.ne'
  exact hD (by simpa using this.symm)

end

end OrbitGeom
