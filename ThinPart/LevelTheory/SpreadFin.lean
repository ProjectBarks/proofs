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

public import ThinPart.LevelTheory.Count
public import ThinPart.LevelTheory.RootGrp
public import TauCeti.RingTheory.Derivation.Matrix
public import TauCeti.RingTheory.MvPolynomial.Dominant

@[expose] public section

set_option linter.all false

/-!
# Generation of unipotent automorphisms over finite fields

Over a finite field `F` of large characteristic `p`, let `c` be a semisimple bracket and `y` a
basis of nilpotent elements. A group containing all lines `t ↦ exp (t ad y_i)` contains every
unipotent automorphism of `c`: the products of elements of the lines number `≫ |F| ^ D`, all
automorphisms number `O(|F| ^ D)`, and an element of order `p` outside the group would give
`p` disjoint cosets. The counting strategy follows
an earlier Lean development on super-approximation from the same proof search.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Filter Finset Matrix ThinPart MvPolynomial
open LieArith (adL ad_mulVec mul_ad_of_preserves ad_smul autGroup)

noncomputable section

variable {D : ℕ}

/-! ### The equations of the automorphism group -/

section Eqs
variable {R S : Type} [CommRing R] [CommRing S]

/-- The equations cutting out the automorphisms. -/
def eqs (c : Bracket D R) (g : Mat D R) : Option (Fin D) → Mat D R
  | some i => g * ad c (Pi.single i 1) - ad c (g *ᵥ Pi.single i 1) * g
  | none => gᵀ * killingMat c * g - killingMat c

theorem map_eqs (f : R →+* S) (c : Bracket D R) (g : Mat D R) (o : Option (Fin D)) :
    (eqs c g o).map f = eqs (c.map f) (g.map f) o := by
  have hv : ∀ x : Vec D R, g.map f *ᵥ (f ∘ x) = f ∘ (g *ᵥ x) := fun x =>
    funext fun i => (f.map_mulVec _ _ i).symm
  cases o with
  | none =>
    simp only [eqs, LieArith.killingMat_map, Matrix.map_sub _ (map_sub f), Matrix.map_mul,
      transpose_map]
  | some i =>
    simp only [eqs, ← LieArith.comp_single f, hv, LieArith.ad_map, Matrix.map_sub _ (map_sub f),
      Matrix.map_mul]

theorem eqs_eq_zero {c : Bracket D R} {g : (Mat D R)ˣ} (hg : PreservesBracket c (g : Mat D R))
    (o : Option (Fin D)) : eqs c (g : Mat D R) o = 0 := by
  cases o with
  | some i => exact sub_eq_zero.2 (mul_ad_of_preserves hg _)
  | none =>
    refine sub_eq_zero.2 (Matrix.ext fun i j => ?_)
    have := LieArith.killing_mulVec hg (Pi.single i 1) (Pi.single j 1)
    rw [LieArith.killing_eq, mulVec_mulVec, ← vecMul_transpose,
      ← dotProduct_mulVec, mulVec_mulVec] at this
    simpa [killingMat, Matrix.mul_assoc] using this

end Eqs

section Char0
variable {K : Type} [Field K] [CharZero K] {c : Bracket D K}

/-- The generic matrix. -/
def genM : Mat D (MvPolynomial (Fin D × Fin D) K) := Matrix.of fun i j => X (i, j)

/-- The ideal of the automorphism group. -/
def autI (c : Bracket D K) : Ideal (MvPolynomial (Fin D × Fin D) K) :=
  Ideal.span {P | ∃ o i j, P = eqs (c.map C) genM o i j}

theorem eqs_aeval {L : Type} [CommRing L] [Algebra K L] (g : Fin D × Fin D → L)
    (o : Option (Fin D)) :
    (eqs (c.map C) genM o).map (aeval (R := K) g) =
      eqs (c.map (algebraMap K L)) (Matrix.of fun i j => g (i, j)) o := by
  have := map_eqs (aeval (R := K) g).toRingHom (c.map C) genM o
  rw [show (c.map C).map (aeval (R := K) g).toRingHom = c.map (algebraMap K L) by
    ext; simp [Bracket.map]] at this
  rw [show (genM (D := D) (K := K)).map (aeval (R := K) g).toRingHom =
    Matrix.of fun i j => g (i, j) by ext; simp [genM]] at this
  exact this

variable {L : Type} [Field L] [Algebra K L]

/-- The logarithmic derivative of a generic automorphism is inner. -/
theorem logDer_inner {cL : Bracket D L} (hcL : IsSemisimple cL) (δ : Derivation K L L)
    (hδ : ∀ x : Vec D L, (ad cL x).map δ = ad cL (δ ∘ x)) {G G' : Mat D L} (h1 : G' * G = 1)
    (hI : ∀ i, G * ad cL (Pi.single i 1) = ad cL (G *ᵥ Pi.single i 1) * G) :
    G' * G.map δ = ad cL (Ad.proj cL (G' * G.map δ)) := by
  have h2 : G * G' = 1 := mul_eq_one_comm.1 h1
  have hI' : ∀ x, G * ad cL x = ad cL (G *ᵥ x) * G := fun x =>
    LinearMap.congr_fun ((Pi.basisFun L (Fin D)).ext
      (f₁ := LinearMap.mulLeft L G ∘ₗ adL cL)
      (f₂ := LinearMap.mulRight L G ∘ₗ adL cL ∘ₗ G.mulVecLin) fun i => by
        simpa using hI i) x
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, G.map δ = G * Δ :=
    ⟨G' * G.map δ, by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]⟩
  rw [hΔ, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have key : ∀ i, Δ * ad cL (Pi.single i 1) =
      ad cL (Δ *ᵥ Pi.single i 1) + ad cL (Pi.single i 1) * Δ := fun i => by
    have e := congrArg (fun M : Mat D L => M.map δ) (hI i)
    have hc0 : δ ∘ (Pi.single i 1 : Vec D L) = 0 := by
      ext j; by_cases h : j = i <;> simp [h]
    have hv : δ ∘ (G *ᵥ Pi.single i 1) = G.map δ *ᵥ Pi.single i 1 := by ext; simp
    simp only [Derivation.map_matrix_mul, hδ, hc0, hv, LieArith.ad_zero, Matrix.mul_zero,
      add_zero] at e
    rw [hΔ, ← mulVec_mulVec, ← hI', ← Matrix.mul_assoc (ad cL _), ← hI'] at e
    have e' := congrArg (G' * ·) e
    simpa only [Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc G', h1,
      Matrix.one_mul] using e'
  have key' : ∀ x, Δ * ad cL x = ad cL (Δ *ᵥ x) + ad cL x * Δ := fun x =>
    LinearMap.congr_fun ((Pi.basisFun L (Fin D)).ext
      (f₁ := LinearMap.mulLeft L Δ ∘ₗ adL cL)
      (f₂ := adL cL ∘ₗ Δ.mulVecLin + LinearMap.mulRight L Δ ∘ₗ adL cL) fun i => by
        simpa using key i) x
  refine Ad.eq_ad_proj hcL fun u v => ?_
  have := congrArg (· *ᵥ v) (key' u)
  simpa only [add_mulVec, ← mulVec_mulVec, ad_mulVec] using this

/-- The automorphism group has dimension at most `D`. -/
theorem dimLe_autI (hc : IsSemisimple c) : DimLe (autI c) D 0 := by
  intro L _ _ g hg k f hf
  have hcL := LieArith.isSemisimple_map (algebraMap K L) hc
  set cL := c.map (algebraMap K L) with hcLdef
  set G : Mat D L := Matrix.of fun i j => g (i, j) with hG
  have h0 : ∀ o, eqs cL G o = 0 := fun o => by
    rw [← eqs_aeval]; ext i j; exact hg _ (Ideal.subset_span ⟨o, i, j, rfl⟩)
  have hK : Gᵀ * killingMat cL * G = killingMat cL := sub_eq_zero.1 (h0 none)
  obtain ⟨G', h1⟩ : ∃ G' : Mat D L, G' * G = 1 :=
    ⟨(killingMat cL)⁻¹ * (Gᵀ * killingMat cL), by
      rw [Matrix.mul_assoc, hK, nonsing_inv_mul _ hcL.nondeg]⟩
  have hder : ∀ δ : Derivation K L L, G' * G.map δ = ad cL (Ad.proj cL (G' * G.map δ)) :=
    fun δ => logDer_inner hcL δ (fun x => by
      ext l j; simp [hcLdef, ad, Bracket.map, map_sum, Derivation.leibniz, mul_comm]) h1
      fun i => sub_eq_zero.1 (h0 (some i))
  let Φ : Derivation K L L →ₗ[L] Vec D L :=
    { toFun := fun δ => Ad.proj cL (G' * G.map δ)
      map_add' := fun δ δ' => by
        rw [← map_add, ← Matrix.mul_add]; rfl
      map_smul' := fun r δ => by
        rw [RingHom.id_apply, ← map_smul, ← Matrix.mul_smul]; rfl }
  refine le_of_deriv hf Φ fun δ hδ i => ?_
  have : G.map δ = 0 := by
    rw [← Matrix.one_mul (G.map δ), ← mul_eq_one_comm.1 h1, Matrix.mul_assoc, hder δ]
    change G * ad cL (Φ δ) = 0
    rw [hδ, LieArith.ad_zero, Matrix.mul_zero]
  exact congrFun (congrFun this (f i).1) (f i).2

end Char0

/-! ### Products of exponentials -/

section Prod
variable {K A B : Type} [Field K] [CommRing A] [CommRing B]

/-- `ex (t • y)` computed in an algebra. -/
def exG (ι : K →+* A) (y : Mat D K) (t : A) : Mat D A :=
  Matrix.of fun a b => ∑ i ∈ range D, ι ((i.factorial : K)⁻¹ * (y ^ i) a b) * t ^ i

/-- The product of the `ex (t i • y i)`. -/
def prG (ι : K →+* A) (y : Fin D → Mat D K) (t : Fin D → A) : Mat D A :=
  ((List.finRange D).map fun i => exG ι (y i) (t i)).prod

/-- A linear map on matrices given by coefficients. -/
def linG (ι : K →+* A) (l : Fin D → Mat D K) (M : Mat D A) : Fin D → A :=
  fun i => ∑ a, ∑ b, ι (l i a b) * M a b

theorem map_prG (ι : K →+* A) (ψ : A →+* B) (y : Fin D → Mat D K) (l : Fin D → Mat D K)
    (t : Fin D → A) (i : Fin D) :
    ψ (linG ι l (prG ι y t) i) = linG (ψ.comp ι) l (prG (ψ.comp ι) y fun j => ψ (t j)) i := by
  have : (prG ι y t).map ψ = prG (ψ.comp ι) y fun j => ψ (t j) := by
    change ψ.mapMatrix _ = _
    rw [prG, prG, map_list_prod, List.map_map]
    congr 2; funext j
    ext a b; simp [exG]
  rw [← this]; simp [linG]

theorem exG_id (y : Mat D K) (t : K) : exG (RingHom.id K) y t = ex (t • y) := by
  ext a b
  simp only [exG, ex, smul_pow, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.id_apply]
  exact sum_congr rfl fun i _ => by ring

end Prod

section Jac
variable {K : Type} [Field K]

/-- The matrix `1 + ε M` over the dual numbers. -/
def jet (M : Mat D K) : Mat D (DualNumber K) :=
  Matrix.of fun a b => TrivSqZeroExt.inl ((1 : Mat D K) a b) + TrivSqZeroExt.inr (M a b)

theorem fst_jet (M : Mat D K) (a b : Fin D) : (jet M a b).fst = (1 : Mat D K) a b := by simp [jet]
theorem snd_jet (M : Mat D K) (a b : Fin D) : (jet M a b).snd = M a b := by simp [jet]

theorem jet_mul (M N : Mat D K) : jet M * jet N = jet (M + N) := by
  ext a b
  · simp [Matrix.mul_apply, fst_jet, TrivSqZeroExt.fst_sum, Matrix.one_apply]
  · simp [Matrix.mul_apply, fst_jet, snd_jet, TrivSqZeroExt.snd_sum, sum_add_distrib,
      Matrix.one_apply, add_comm]

theorem jet_zero : jet (0 : Mat D K) = 1 := by
  ext a b
  · rw [fst_jet]; simp only [Matrix.one_apply]; split_ifs <;> simp
  · rw [snd_jet]; simp only [Matrix.one_apply]; split_ifs <;> simp

theorem exG_jet (hD : 1 < D) (y : Mat D K) (w : K) :
    exG (algebraMap K (DualNumber K)) y (TrivSqZeroExt.inr w) = jet (w • y) := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m + 2 := ⟨D - 2, by omega⟩
  have hz : ∀ i ∈ range m, (TrivSqZeroExt.inr w : DualNumber K) ^ (i + 1 + 1) = 0 := fun i _ => by
    rw [pow_succ, pow_succ, mul_assoc, TrivSqZeroExt.inr_mul_inr, mul_zero]
  ext a b <;> simp only [exG, of_apply, sum_range_succ', fst_jet, snd_jet] <;>
    rw [sum_eq_zero fun i hi => by rw [hz i hi, mul_zero]] <;>
    simp [TrivSqZeroExt.algebraMap_eq_inl, mul_comm]

theorem prG_jet (hD : 1 < D) (y : Fin D → Mat D K) (w : Fin D → K) :
    prG (algebraMap K (DualNumber K)) y (fun j => TrivSqZeroExt.inr (w j)) =
      jet (∑ j, w j • y j) := by
  rw [prG, Fin.sum_univ_def]
  induction List.finRange D with
  | nil => simp [jet_zero]
  | cons j l ih => rw [List.map_cons, List.prod_cons, ih, exG_jet hD, jet_mul]; simp

/-- The coordinates of a product of `D` independent one-parameter groups are algebraically
independent. -/
theorem exists_indep_prG (hD : 1 < D) (y l : Fin D → Mat D K)
    (hl : ∀ i j, linG (RingHom.id K) l (y j) i = if i = j then 1 else 0) :
    ∃ φ : Fin D → MvPolynomial (Fin D) K, AlgebraicIndependent K φ ∧
      ∀ t, (fun i => eval t (φ i)) = linG (RingHom.id K) l (prG (RingHom.id K) y t) := by
  refine ⟨linG C l (prG C y X),
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt (v := 0)
    fun w => ⟨w, funext fun i => ?_⟩, fun t => funext fun i => ?_⟩
  · rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]
    set ψ : MvPolynomial (Fin D) K →+* DualNumber K := (aeval (R := K) fun j =>
      (TrivSqZeroExt.inl ((0 : Fin D → K) j) + TrivSqZeroExt.inr (w j) : DualNumber K)).toRingHom
      with hψ
    change (ψ _).snd = _
    rw [map_prG]
    have e1 : ψ.comp C = algebraMap K _ := by ext <;> simp [hψ]
    have e2 : (fun j => ψ (X j)) = fun j => TrivSqZeroExt.inr (w j) := by ext <;> simp [hψ]
    rw [e1, e2, prG_jet hD]
    let L : Mat D K →ₗ[K] K :=
      { toFun := fun M => linG (RingHom.id K) l M i
        map_add' := fun M N => by simp [linG, mul_add, sum_add_distrib]
        map_smul' := fun r M => by simp [linG, mul_sum, mul_left_comm] }
    have : (linG (algebraMap K (DualNumber K)) l (jet (∑ j, w j • y j)) i).snd =
        L (∑ j, w j • y j) := by
      change _ = linG _ _ _ _
      simp [linG, TrivSqZeroExt.snd_sum, snd_jet, TrivSqZeroExt.algebraMap_eq_inl]
    rw [map_sum] at this
    simp only [map_smul, smul_eq_mul, show ∀ j, L (y j) = _ from hl i] at this
    simpa using this
  · rw [map_prG]
    have e1 : (eval t).comp C = RingHom.id K := by ext; simp
    simp [e1]

end Jac

/-! ### The statement -/

section Stmt
variable {F : Type} [Field F]

/-- The product of `exp (t i • ad (column i of Y))`. -/
def prE (c : Bracket D F) (Y : Mat D F) (t : Vec D F) : Mat D F :=
  ((List.finRange D).map fun i => ex (t i • ad c (Y.col i))).prod

/-- Coordinates of a matrix along the columns of `Y`. -/
def crd (c : Bracket D F) (Y M : Mat D F) : Vec D F := Y⁻¹ *ᵥ Ad.proj c M

/-- The lines through the columns of an invertible `Y` of nilpotents. -/
def Lines (c : Bracket D F) (Y : Mat D F) (H : Subgroup (Mat D F)ˣ) : Prop :=
  ∀ i (t : F), ∃ h ∈ H, (h : Mat D F) = ex (t • ad c (Y.col i))

variable (D F) in
/-- Lines through the translates of one nilpotent by a spanning set of automorphisms generate
all unipotent automorphisms. -/
def SpreadAt : Prop :=
  Finite F → ∀ c : Bracket D F, IsSemisimple c → ∀ G : Set (Mat D F)ˣ,
    (∀ g ∈ G, PreservesBracket c (g : Mat D F)) →
    Submodule.span F ((fun g : (Mat D F)ˣ => (g : Mat D F)) '' G) = ⊤ →
    ∀ x : Vec D F, x ≠ 0 → ad c x ^ D = 0 →
    (∀ (k : ℕ) (t : F), ex (t • ad c x) ^ k = ex (((k : F) * t) • ad c x)) ∧
    ∀ H : Subgroup (Mat D F)ˣ,
      (∀ g ∈ G, ∀ t : F, ∃ h ∈ H, (h : Mat D F) = ex (t • ad c ((g : Mat D F) *ᵥ x))) →
      ∀ u, Unip c u → ∃ h ∈ H, (h : Mat D F) = u

theorem exists_basis_orbit {c : Bracket D F} {G : Set (Mat D F)ˣ}
    (hG : ∀ g ∈ G, PreservesBracket c (g : Mat D F))
    (hs : Submodule.span F ((fun g : (Mat D F)ˣ => (g : Mat D F)) '' G) = ⊤)
    {x : Vec D F} (hx : x ≠ 0) (hn : ad c x ^ D = 0) :
    ∃ Y : Mat D F, IsUnit Y ∧ (∀ i, ad c (Y.col i) ^ D = 0) ∧
      ∀ i, ∃ g ∈ G, Y.col i = (g : Mat D F) *ᵥ x := by
  let ev : Mat D F →ₗ[F] Vec D F := (Matrix.mulVecBilin F F).flip x
  have hsurj : Function.Surjective ev := fun w => by
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.1 hx
    refine ⟨Matrix.of fun i l => if l = j then w i / x j else 0, funext fun i => ?_⟩
    change (∑ l, _ * x l) = _
    simp [hj]
  set S : Set (Vec D F) := ev '' ((fun g : (Mat D F)ˣ => (g : Mat D F)) '' G)
  have hS : Submodule.span F S = ⊤ := by
    rw [← Submodule.map_span, hs, Submodule.map_top, LinearMap.range_eq_top]; exact hsurj
  have key := Submodule.exists_fun_fin_finrank_span_eq F S
  rw [hS, finrank_top, Module.finrank_fin_fun] at key
  obtain ⟨f, hf, -, hli⟩ := key
  have hf' : ∀ i, ∃ g ∈ G, f i = (g : Mat D F) *ᵥ x := fun i => by
    obtain ⟨_, ⟨g, hg, rfl⟩, e⟩ := hf i; exact ⟨g, hg, e.symm⟩
  refine ⟨(Matrix.of f)ᵀ, (isUnit_transpose _).2 (linearIndependent_rows_iff_isUnit.1 hli),
    fun i => ?_, hf'⟩
  obtain ⟨g, hg, e⟩ := hf' i
  change ad c (f i) ^ D = 0
  rw [e, LieArith.ad_mulVec_units (hG g hg), Units.conj_pow, hn, mul_zero, zero_mul]

theorem prE_mem {c : Bracket D F} {Y : Mat D F} {H : Subgroup (Mat D F)ˣ}
    (hH : Lines c Y H) (t : Vec D F) : ∃ h ∈ H, (h : Mat D F) = prE c Y t := by
  unfold prE
  induction List.finRange D with
  | nil => exact ⟨1, H.one_mem, rfl⟩
  | cons i l ih =>
    obtain ⟨a, ha, ea⟩ := hH i (t i); obtain ⟨b, hb, eb⟩ := ih
    exact ⟨a * b, H.mul_mem ha hb, by rw [List.map_cons, List.prod_cons, Units.val_mul, ea, eb]⟩

/-- An element of prime order `p` outside a subgroup gives `p` disjoint cosets. -/
theorem mul_card_le {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (H : Subgroup G)
    {u : G} (hu : u ^ p = 1) (hn : u ∉ H) : p * Nat.card H ≤ Nat.card G := by
  have key : ∀ i j : ℕ, i < j → j < p → ∀ a ∈ H, ∀ b ∈ H, u ^ i * a = u ^ j * b → False := by
    intro i j hij hj a ha b hb e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [add_assoc, pow_add, mul_assoc] at e
    have hk : u ^ (k + 1) ∈ H := by
      rw [eq_mul_inv_of_mul_eq (mul_left_cancel e).symm]; exact H.mul_mem ha (H.inv_mem hb)
    have hcop : (k + 1).Coprime p := (hp.coprime_iff_not_dvd.2 fun hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by omega)).symm
    obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
    have := H.pow_mem hk m
    rw [← pow_mul, ← Nat.div_add_mod ((k + 1) * m) p, hm, pow_add, pow_mul, hu, one_pow, one_mul,
      pow_one] at this
    exact hn this
  have hinj : Function.Injective fun z : Fin p × H => u ^ (z.1 : ℕ) * (z.2 : G) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact (key i j h j.2 _ a.2 _ b.2 e).elim
    · obtain rfl := Fin.ext h; exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    · exact (key j i h i.2 _ b.2 _ a.2 e.symm).elim
  simpa using Nat.card_le_card_of_injective _ hinj

/-- The matrices of a group of invertible matrices. -/
def pts (H : Subgroup (Mat D F)ˣ) : Set (Fin D × Fin D → F) :=
  (fun (g : (Mat D F)ˣ) (ij : Fin D × Fin D) => (g : Mat D F) ij.1 ij.2) '' H

theorem ncard_pts (H : Subgroup (Mat D F)ˣ) : (pts H).ncard = Nat.card H := by
  rw [pts, Set.ncard_image_of_injective _ fun g h e =>
    Units.ext (Matrix.ext fun i j => congrFun e (i, j))]
  rfl

theorem mem_of_card [Finite F] {p C C' N : ℕ} [hp : Fact p.Prime] [CharP F p] (hD : D ≤ p)
    (hC : C * C' < p) {c : Bracket D F} {Y : Mat D F} {H : Subgroup (Mat D F)ˣ}
    (hH : Lines c Y H) (hpres : ∀ i (t : F), PreservesBracket c (ex (t • ad c (Y.col i))))
    (hlo : N ≤ C * (Set.range fun t => crd c Y (prE c Y t)).ncard)
    (hhi : Nat.card (autGroup c) ≤ C' * N) (u : Mat D F) (hu : Unip c u) :
    ∃ h ∈ H, (h : Mat D F) = u := by
  have hup := pow_p_of_nil (p := p) hD hu.2
  let u' : autGroup c := ⟨Units.ofPowEqOne u _ hup hp.out.ne_zero, hu.1⟩
  by_contra hnot
  set K := H.subgroupOf (autGroup c)
  have h1 := mul_card_le hp.out K (u := u')
    (Subtype.ext (Units.ext (by simpa [u'] using hup))) fun h => hnot ⟨u', h, rfl⟩
  have h2 : (Set.range fun t => crd c Y (prE c Y t)).ncard ≤ Nat.card K := by
    let f : K → Vec D F := fun h => crd c Y (((h : autGroup c) : (Mat D F)ˣ) : Mat D F)
    rw [← Set.ncard_univ (α := K)]
    refine le_trans (Set.ncard_le_ncard (t := f '' Set.univ) ?_) Set.ncard_image_le
    rintro _ ⟨t, rfl⟩
    obtain ⟨h, hh, e⟩ := prE_mem (c := c) (Y := Y) (H := H ⊓ autGroup c) (fun i t => by
      obtain ⟨h, hh, e⟩ := hH i t
      exact ⟨h, ⟨hh, show PreservesBracket c (h : Mat D F) from e ▸ hpres i t⟩, e⟩) t
    exact ⟨⟨⟨h, hh.2⟩, hh.1⟩, trivial, congrArg (crd c Y) e⟩
  have hpos : 0 < Nat.card K := Nat.card_pos
  have h3 : (C * C' + 1) * Nat.card K ≤ C * C' * Nat.card K :=
    calc _ ≤ p * Nat.card K := Nat.mul_le_mul_right _ hC
      _ ≤ C' * (C * Nat.card K) := (h1.trans hhi).trans
        (Nat.mul_le_mul_left _ (hlo.trans (Nat.mul_le_mul_left _ h2)))
      _ = _ := by ring
  rw [add_mul] at h3; omega

end Stmt

section Char0'
variable {K : Type} [Field K] [CharZero K] {c : Bracket D K}

theorem ex_pow {x : Mat D K} (hx : x ^ D = 0) (t : K) (k : ℕ) :
    ex (t • x) ^ k = ex (((k : K) * t) • x) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_smul, ex_eq (pow_D IsNilpotent.zero),
      IsNilpotent.exp_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← ex_add (((Commute.refl _).smul_left _).smul_right _) (smul_pow_D hx _)
      (smul_pow_D hx _), ← add_smul]
    congr 2; push_cast; ring

theorem one_lt_of_isUnit (hc : IsSemisimple c) {Y : Mat D K} (hY : IsUnit Y) {i : Fin D}
    (hi : ad c (Y.col i) ^ D = 0) : 1 < D := by
  by_contra hD
  obtain rfl : D = 1 := by have := i.2; omega
  have h0 : Y.col i = 0 := LieArith.ad_injective hc (by simpa using hi)
  have : Y = 0 := Matrix.ext fun a b => by
    obtain rfl := Subsingleton.elim b i; exact congrFun h0 a
  exact not_isUnit_zero (this ▸ hY)

theorem exists_indep_crd (hc : IsSemisimple c) (hD : 1 < D) {Y : Mat D K} (hY : IsUnit Y) :
    ∃ φ : Fin D → MvPolynomial (Fin D) K, AlgebraicIndependent K φ ∧
      ∀ t, (fun i => eval t (φ i)) = crd c Y (prE c Y t) := by
  let l : Fin D → Mat D K := fun i => Matrix.of fun a b => crd c Y (Matrix.single a b 1) i
  have hl : ∀ M, linG (RingHom.id K) l M = crd c Y M := fun M => by
    let L : Mat D K →ₗ[K] Vec D K := (Y⁻¹).mulVecLin ∘ₗ Ad.proj c
    change _ = L M
    ext i
    conv_rhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, Finset.sum_apply, linG, l, of_apply, RingHom.id_apply]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_comm, show Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : K) by simp,
      map_smul]; rfl
  have hp : ∀ t, prG (RingHom.id K) (fun i => ad c (Y.col i)) t = prE c Y t := fun t => by
    simp only [prG, prE, exG_id]
  obtain ⟨φ, h1, h2⟩ := exists_indep_prG hD (fun i => ad c (Y.col i)) l fun i j => by
    rw [hl, crd, Ad.proj_ad hc]
    have : Y⁻¹ *ᵥ Y.col j = (1 : Mat D K).col j := by
      rw [← nonsing_inv_mul Y ((isUnit_iff_isUnit_det _).1 hY)]; rfl
    rw [this]; simp [Matrix.one_apply]
  exact ⟨φ, h1, fun t => by rw [h2, hl, hp]⟩

end Char0'

/-! ### Transfer -/

namespace UP
variable {W : UP}

theorem m_prE (c : ∀ n, Bracket D (W.F n)) (Y : ∀ n, Mat D (W.F n)) (t : ∀ n, Vec D (W.F n)) :
    W.m D (fun n => prE (c n) (Y n) (t n)) = prE (W.b c) (W.m D Y) (W.v t) := by
  unfold prE
  induction List.finRange D with
  | nil => exact m_one'
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, m_mul, ih, m_ex, m_smul, b_ad]; rfl

theorem ev_lines (hfin : W.Ev fun n => Finite (W.F n)) {c : ∀ n, Bracket D (W.F n)}
    (hc : IsSemisimple (W.b c)) {Y : ∀ n, Mat D (W.F n)} (hY : IsUnit (W.m D Y))
    (hn : ∀ i, ad (W.b c) ((W.m D Y).col i) ^ D = 0) (H : ∀ n, Subgroup (Mat D (W.F n))ˣ)
    (hH : W.Ev fun n => Lines (c n) (Y n) (H n)) :
    W.Ev fun n => ∀ u, Unip (c n) u → ∃ h ∈ H n, (h : Mat D (W.F n)) = u := by
  rcases Nat.eq_zero_or_pos D with rfl | hD0
  · exact Eventually.of_forall fun n u _ => ⟨1, (H n).one_mem, Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ, hφe⟩ := exists_indep_crd hc (one_lt_of_isUnit hc hY (hn ⟨0, hD0⟩)) hY
  obtain ⟨C, hC⟩ := ge_of_indep hfin hφ (fun n t => crd (c n) (Y n) (prE (c n) (Y n) t))
    fun a => by rw [hφe]; unfold crd; rw [m_mulVec, m_inv, b_proj, m_prE]
  obtain ⟨C', hC'⟩ := bd_of_dimLe hfin (autI (W.b c)) (dimLe_autI hc)
    (fun n => pts (autGroup (c n))) (Ideal.span_le.2 (by
      rintro _ ⟨o, i, j, rfl⟩ a ha
      obtain ⟨g, hg⟩ := ev_ex ha
      have hp : PreservesBracket (W.b c) (W.m D fun n => (g n : Mat D (W.F n))) :=
        (b_pres c _).2 (hg.mono fun n h => h.1)
      have hu : IsUnit (W.m D fun n => (g n : Mat D (W.F n))) :=
        m_unit.2 (Eventually.of_forall fun n => (g n).isUnit)
      have h0 := eqs_eq_zero (g := hu.unit) hp o
      have e := eqs_aeval (c := W.b c) (W.v a) o
      rw [show (W.b c).map (algebraMap W.K W.K) = W.b c from rfl,
        show (Matrix.of fun i j => W.v a (i, j)) = (hu.unit : Mat D W.K) from
          (m_eq (a := fun n => Matrix.of fun i j => a n (i, j))).2
            (hg.mono fun n h => by rw [← h.2]; rfl), h0] at e
      exact congrFun (congrFun e i) j))
  have hpres : W.Ev fun n => ∀ i (t : W.F n), PreservesBracket (c n) (ex (t • ad (c n) ((Y n).col i))) :=
    eventually_all.2 fun i => ev_all fun t => (b_pres c _).1 (by
      rw [m_ex, m_smul, b_ad, ← ad_smul]; exact (unip_E hc (hn i) _).1)
  filter_upwards [hfin, hH, hC, hC', hpres, W.ev_gt (C * C' + D)] with n _ hH hC hC' hpres hgt
  rw [pow_zero, one_mul, ncard_pts] at hC'
  have : Fact (W.p n).Prime := ⟨CharP.char_is_prime (W.F n) _⟩
  exact mem_of_card (p := W.p n) (by omega) (by omega) hH hpres hC hC'

end UP

open UP in
/-- **Generation over finite fields of large characteristic.** -/
theorem large_spreadAt (D : ℕ) : Large fun F _ _ => SpreadAt D F :=
  large_of_up fun W => ev_imp.1 fun hfin => ev_all fun c => ev_imp.1 fun hc =>
    ev_all fun G => ev_imp.1 fun hG => ev_imp.1 fun hs => ev_all fun x => ev_imp.1 fun hx =>
    ev_imp.1 fun hn => by
  have hc' := (b_semi c).2 hc
  have hn' : ad (W.b c) (W.v x) ^ D = 0 := by rw [← b_ad, ← m_pow]; exact m_zero.2 hn
  have hpow : W.Ev fun n => ∀ (k : ℕ) (t : W.F n),
      ex (t • ad (c n) (x n)) ^ k = ex (((k : W.F n) * t) • ad (c n) (x n)) := by
    have : W.Ev fun n => ex ((0 : W.F n) • ad (c n) (x n)) = 1 ∧ ∀ s t : W.F n,
        ex ((s + t) • ad (c n) (x n)) = ex (s • ad (c n) (x n)) * ex (t • ad (c n) (x n)) := by
      refine Eventually.and (m_one.1 ?_) (ev_all fun s => ev_all fun t => m_eq.1 ?_)
      · rw [m_ex, m_smul, b_ad, show W.π (fun _ => 0) = 0 from map_zero _]
        simpa using (ex_pow hn' 0 0).symm
      · rw [m_mul, m_ex, m_ex, m_ex, m_smul, m_smul, m_smul, b_ad, ← ad_smul, ← ad_smul, ← ad_smul,
          show W.π (fun n => s n + t n) = W.π s + W.π t from map_add _ _ _]
        exact E_add hn' _ _
    refine this.mono fun n h k t => ?_
    induction k with
    | zero => simpa using h.1.symm
    | succ k ih => rw [pow_succ, ih, ← h.2, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨Y, hY⟩ := ev_ex (P := fun n (Y : Mat D (W.F n)) => IsUnit Y ∧
    (∀ i, ad (c n) (Y.col i) ^ D = 0) ∧ ∀ i, ∃ g ∈ G n, Y.col i = (g : Mat D (W.F n)) *ᵥ x n)
    (by filter_upwards [hG, hs, hx, hn] with n a b d e using exists_basis_orbit a b d e)
  refine hpow.and (ev_all fun H => ev_imp.1 fun hH => ev_lines hfin hc' (Y := Y)
    (m_unit.2 (hY.mono fun _ h => h.1)) (fun i => ?_) H ?_)
  · exact (by
      have := m_zero.2 (hY.mono fun _ h => h.2.1 i)
      rwa [m_pow, b_ad] at this)
  · filter_upwards [hY, hH] with n h hH i t
    obtain ⟨g, hg, e⟩ := h.2.2 i
    rw [e]; exact hH g hg t

end

end LevelTheory.Loc
