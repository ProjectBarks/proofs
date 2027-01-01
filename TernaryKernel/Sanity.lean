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

public import TernaryKernel.Defs

/-!
# Checks on the definitions

A few facts confirming that the definitions of the statement mean what they are meant to.
-/

@[expose] public section

set_option linter.all false

open NumberField IsDedekindDomain Filter Topology
open scoped Matrix

namespace TernaryKernel.Sanity

section Field

/-! ### The field and its conjugation -/

variable {K : Type} [Field K] [NumberField K]

/-- `IsImagQuad K` means: degree two and no embedding into `ℝ`. -/
theorem isImagQuad_iff : IsImagQuad K ↔ Module.finrank ℚ K = 2 ∧ IsEmpty (K →+* ℝ) := by
  refine and_congr Iff.rfl ⟨fun h => ⟨fun f => ?_⟩, fun h => ⟨fun w => ?_⟩⟩
  · have hc := h.isComplex (InfinitePlace.mk (Complex.ofRealHom.comp f))
    rw [← InfinitePlace.not_isReal_iff_isComplex] at hc
    refine hc ⟨Complex.ofRealHom.comp f, ?_, rfl⟩
    rw [ComplexEmbedding.isReal_iff]
    ext x
    simp [ComplexEmbedding.conjugate_coe_eq]
  · exact InfinitePlace.not_isReal_iff_isComplex.1 fun hw =>
      h.false (InfinitePlace.isReal_iff.1 hw).embedding

/-- The nontrivial automorphism exists and is unique. -/
theorem conj_unique (hK : IsImagQuad K) : ∃! σ : K ≃ₐ[ℚ] K, IsConj σ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK.1⟩
  have : Nat.card (K ≃ₐ[ℚ] K) = 2 := hK.1 ▸ IsGalois.card_aut_eq_finrank ℚ K
  exact (Nat.card_eq_two_iff' 1).1 this

variable {σ : K ≃ₐ[ℚ] K}

theorem conj_invol (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) : σ (σ x) = x := by
  have h : σ⁻¹ = σ := (conj_unique hK).unique (fun e => hσ (inv_eq_one.1 e)) hσ
  have h2 : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
  rwa [h] at h2

theorem fixed_iff (hK : IsImagQuad K) (hσ : IsConj σ) (x : K) :
    σ x = x ↔ ∃ r : ℚ, (r : K) = x := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK.1⟩
  refine ⟨fun h => ?_, by rintro ⟨r, rfl⟩; simp⟩
  obtain ⟨r, hr⟩ := (IsGalois.mem_bot_iff_fixed (F := ℚ) x).2 fun ρ => by
    by_cases hρ : _root_.TernaryKernel.IsConj ρ
    · rwa [(conj_unique hK).unique hρ hσ]
    · rw [not_not.1 hρ]; rfl
  exact ⟨r, hr⟩

/-! ### Definiteness under a complex embedding -/

/-- The usual notion of definiteness: under a complex embedding the values `h(x,x)` for
`x ≠ 0` are all positive or all negative real numbers. -/
def UsualDefinite (σ : K ≃ₐ[ℚ] K) (J : Mat K) (φ : K →+* ℂ) : Prop :=
  (∀ i j, J j i = σ (J i j)) ∧
    ((∀ x : Fin 3 → K, x ≠ 0 → 0 < (φ (herm σ J x x)).re) ∨
      ∀ x : Fin 3 → K, x ≠ 0 → (φ (herm σ J x x)).re < 0)

theorem herm_swap {J : Mat K} (hJ : ∀ i j, J j i = σ (J i j)) (hσ : ∀ x, σ (σ x) = x)
    (x y : Fin 3 → K) : herm σ J y x = σ (herm σ J x y) := by
  have hJ' : ∀ i j, σ (J i j) = J j i := fun i j => (hJ i j).symm
  simp only [herm, dotProduct, Matrix.mulVec, Fin.sum_univ_three, map_add, map_mul, hσ, hJ']
  ring

theorem isDefinite_iff (hK : IsImagQuad K) (hσ : IsConj σ) (J : Mat K) (φ : K →+* ℂ) :
    IsDefinite σ J ↔ UsualDefinite σ J φ := by
  refine and_congr_right fun hJ => ?_
  have hrat : ∀ x, ∃ r : ℚ, herm σ J x x = r := fun x =>
    let ⟨r, hr⟩ := (fixed_iff hK hσ _).1 (herm_swap hJ (conj_invol hK hσ) x x).symm
    ⟨r, hr.symm⟩
  refine or_congr (forall₂_congr fun x _ => ?_) (forall₂_congr fun x _ => ?_) <;>
  · obtain ⟨r, hr⟩ := hrat x
    rw [hr, map_ratCast, Complex.ratCast_re]
    constructor
    · rintro ⟨s, hs, e⟩
      obtain rfl : r = s := by exact_mod_cast e
      exact_mod_cast hs
    · intro h; exact ⟨r, by exact_mod_cast h, rfl⟩

end Field

variable {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (J : Mat K)
  (L : Submodule (𝓞 K) (Fin 3 → K)) (S : Finset Place)

/-! ### `G(ℚ)` is the group of isometries of determinant one -/

theorem herm_mulVec (g : Mat K) (x y : Fin 3 → K) :
    herm σ J (g *ᵥ x) (g *ᵥ y) = herm σ (gᵀ * J * g.map (σ : K →+* K)) x y := by
  have e : (fun i ↦ σ ((g *ᵥ y) i)) = g.map (σ : K →+* K) *ᵥ fun i ↦ σ (y i) := by
    funext i; exact RingHom.map_mulVec (σ : K →+* K) g y i
  unfold herm
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
  generalize J *ᵥ g.map (σ : K →+* K) *ᵥ (fun i ↦ σ (y i)) = z
  rw [dotProduct_comm (g *ᵥ x), Matrix.dotProduct_mulVec, dotProduct_comm]

theorem herm_single (A : Mat K) (i j : Fin 3) :
    herm σ A (Pi.single i 1) (Pi.single j 1) = A i j := by
  have e : (fun k ↦ σ ((Pi.single j (1 : K) : Fin 3 → K) k)) = Pi.single j 1 := by
    funext k; by_cases h : k = j <;> simp [h]
  simp [herm, e]

/-- `g ∈ G(ℚ)` exactly when `g` preserves `h` (and has determinant one). -/
theorem mem_G_iff (g : Matrix.SpecialLinearGroup (Fin 3) K) :
    g ∈ G σ J ↔ ∀ x y, herm σ J ((g : Mat K) *ᵥ x) ((g : Mat K) *ᵥ y) = herm σ J x y := by
  constructor
  · intro h x y
    have h' : (g : Mat K)ᵀ * J * (g : Mat K).map (σ : K →+* K) = J := h
    rw [herm_mulVec, h']
  · intro h
    change (g : Mat K)ᵀ * J * (g : Mat K).map (σ : K →+* K) = J
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rwa [herm_mulVec, herm_single, herm_single] at this

/-- The other convention `a* M a = M` gives the same group
for `J = τ(M)`. -/
theorem mem_SU_iff_star {R : Type} [CommRing R] (τ : R →+* R) (hτ : ∀ x, τ (τ x) = x)
    (M : Mat R) (g : Matrix.SpecialLinearGroup (Fin 3) R) :
    g ∈ SU τ (M.map τ) ↔ ((g : Mat R).map τ)ᵀ * M * (g : Mat R) = M := by
  have e : ∀ A : Mat R, (A.map τ).map τ = A := fun A ↦ by ext i j; simp [hτ]
  have e2 : (((g : Mat R).map τ)ᵀ * M * (g : Mat R)).map τ =
      (g : Mat R)ᵀ * M.map τ * (g : Mat R).map τ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e]
  change (g : Mat R)ᵀ * M.map τ * (g : Mat R).map τ = M.map τ ↔ _
  rw [← e2]
  exact ⟨fun h ↦ (e _).symm.trans ((congrArg (Matrix.map · τ) h).trans (e M)), fun h ↦ by rw [h]⟩

/-- The half-turn `diag(1,-1,-1)` of `PROOF.md` lies in `G(ℚ)` for diagonal forms. -/
theorem halfTurn_mem (d : Fin 3 → K) :
    (⟨Matrix.diagonal ![1, -1, -1], by simp [Fin.prod_univ_three]⟩ :
      Matrix.SpecialLinearGroup (Fin 3) K) ∈ G σ (Matrix.diagonal d) := by
  change (Matrix.diagonal ![1, -1, -1])ᵀ * Matrix.diagonal d *
    (Matrix.diagonal ![1, -1, -1]).map (σ : K →+* K) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-! ### Definiteness -/

theorem herm_diag_single (d : Fin 3 → ℚ) (i : Fin 3) :
    herm σ (Matrix.diagonal fun k ↦ (d k : K)) (Pi.single i 1) (Pi.single i 1) = d i := by
  simp [herm_single]

theorem single_ne (i : Fin 3) : (Pi.single i 1 : Fin 3 → K) ≠ 0 := by
  intro h; simpa using congrFun h i

/-- An indefinite form `⟨1, 1, -1⟩` is excluded. -/
theorem not_definite_indefinite :
    ¬ IsDefinite σ (Matrix.diagonal fun k ↦ ((![1, 1, -1] : Fin 3 → ℚ) k : K)) := by
  rintro ⟨-, h | h⟩
  · obtain ⟨r, hr, e⟩ := h _ (single_ne 2)
    rw [herm_diag_single] at e
    have : (-1 : ℚ) = r := by exact_mod_cast e
    linarith
  · obtain ⟨r, hr, e⟩ := h _ (single_ne 0)
    rw [herm_diag_single] at e
    have : (1 : ℚ) = r := by exact_mod_cast e
    linarith

/-- A degenerate form `⟨1, 1, 0⟩` is excluded. -/
theorem not_definite_degenerate :
    ¬ IsDefinite σ (Matrix.diagonal fun k ↦ ((![1, 1, 0] : Fin 3 → ℚ) k : K)) := by
  rintro ⟨-, h | h⟩ <;> obtain ⟨r, hr, e⟩ := h _ (single_ne 2) <;>
    rw [herm_diag_single] at e <;> have : (0 : ℚ) = r := (by exact_mod_cast e) <;> linarith

/-- Negative definite forms are included. -/
theorem isDefinite_neg (h : IsDefinite σ J) : IsDefinite σ (-J) := by
  have e : ∀ x, herm σ (-J) x x = - herm σ J x x := fun x ↦ by
    simp [herm, Matrix.neg_mulVec]
  refine ⟨fun i j ↦ by simp [h.1 i j], ?_⟩
  rcases h.2 with h | h
  · exact Or.inr fun x hx ↦ let ⟨r, hr, e'⟩ := h x hx; ⟨-r, by linarith, by simp [e, e']⟩
  · exact Or.inl fun x hx ↦ let ⟨r, hr, e'⟩ := h x hx; ⟨-r, by linarith, by simp [e, e']⟩

/-! ### Places and `L[1/p]` -/

theorem prime_prime (v : Place) : v.prime.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2

theorem prime_inj {v w : Place} (h : v.prime = w.prime) : v = w :=
  Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

theorem prime_symm (q : Nat.Primes) :
    Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm q) = q :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q)

/-- For `S = {p}`, `InLS L S` is membership in `L[1/p]`. -/
theorem inLS_single (p : Place) (x : Fin 3 → K) :
    InLS L {p} x ↔ ∃ k : ℕ, ((p.prime ^ k : ℕ) : ℤ) • x ∈ L := by
  constructor
  · rintro ⟨m, ⟨hm, h⟩, hx⟩
    have e : m = p.prime ^ m.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hm fun {d} hd hdv ↦ by
        have e1 : Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨d, hd⟩) = d :=
          prime_symm ⟨d, hd⟩
        have := Finset.mem_singleton.1 (h _ (e1.symm ▸ hdv))
        rw [← this]; exact e1.symm
    exact ⟨_, e ▸ hx⟩
  · rintro ⟨k, hk⟩
    refine ⟨_, ⟨pow_ne_zero _ (prime_prime p).ne_zero, fun v hv ↦ ?_⟩, hk⟩
    exact Finset.mem_singleton.2 (prime_inj ((Nat.prime_dvd_prime_iff_eq (prime_prime v)
      (prime_prime p)).1 ((prime_prime v).dvd_of_dvd_pow hv)))

/-- `arith` is `{g | g L_S = L_S}`. -/
theorem mem_arith_iff (g : G σ J) :
    g ∈ arith σ J L S ↔ (val g *ᵥ ·) '' {x | InLS L S x} = {x | InLS L S x} := by
  have h1 : ∀ x, val g *ᵥ (val g⁻¹ *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
      mul_inv_cancel]; simp
  have h2 : ∀ x, val g⁻¹ *ᵥ (val g *ᵥ x) = x := fun x ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
      inv_mul_cancel]; simp
  constructor
  · intro h
    ext x
    exact ⟨fun ⟨y, hy, e⟩ ↦ e ▸ (h y hy).1, fun hx ↦ ⟨_, (h x hx).2, h1 x⟩⟩
  · intro h x hx
    have h' : ∀ z, InLS L S z ↔ ∃ y, InLS L S y ∧ val g *ᵥ y = z := fun z ↦ (Set.ext_iff.1 h z).symm
    refine ⟨(h' _).2 ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨y, hy, rfl⟩ := (h' x).1 hx
    rwa [h2]

/-! ### The adelic group and the completion -/

/-- The topology on `G(A_S)` is the one induced from matrices over `A_S ⊗ K`. -/
theorem isInducing_GA :
    IsInducing fun a : GA σ J S ↦ ((a : Matrix.SpecialLinearGroup (Fin 3) (KA K S)) :
      Mat (KA K S)) :=
  have h1 : IsInducing fun g : Matrix.SpecialLinearGroup (Fin 3) (KA K S) ↦
    (g : Mat (KA K S)) := ⟨rfl⟩
  have h2 : IsInducing fun g : GA σ J S ↦ (g : Matrix.SpecialLinearGroup (Fin 3) (KA K S)) :=
    ⟨rfl⟩
  h1.comp h2

/-- `θ` extends the diagonal embedding `G(ℚ) → G(A_S)`. -/
theorem theta_diag (g : G σ J) :
    theta σ J L S ⟨diag σ J L S g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩ = toGA σ J S g :=
  rfl

/-- `G(ℚ)` is dense in `Ghat`. -/
theorem dense_diag : Dense {x : Ghat σ J L S | x.1 ∈ (diag σ J L S).range} := by
  intro x
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have : Subtype.val '' {x : Ghat σ J L S | x.1 ∈ (diag σ J L S).range} =
      ((diag σ J L S).range : Set _) := by
    ext y
    exact ⟨fun ⟨z, hz, e⟩ ↦ e ▸ hz, fun hy ↦ ⟨⟨y, Subgroup.le_topologicalClosure _ hy⟩, hy, rfl⟩⟩
  exact (congrArg (fun T ↦ x.1 ∈ closure T) this).mpr x.2

/-- A definite form is nondegenerate. -/
theorem isUnit_det (hJ : IsDefinite σ J) : IsUnit J.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hxJ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hz : herm σ J x x = 0 := by rw [herm, Matrix.dotProduct_mulVec, hxJ, zero_dotProduct]
  rcases hJ.2 with h | h
  · obtain ⟨r, hr, e⟩ := h x hx
    rw [hz] at e
    exact hr.ne' (by exact_mod_cast e.symm)
  · obtain ⟨r, hr, e⟩ := h x hx
    rw [hz] at e
    exact hr.ne (by exact_mod_cast e.symm)

/-- The main statement, read off for one choice of data. -/
theorem read_off (h : Statement) (hK : IsImagQuad K) (hσ : IsConj σ) (hJ : IsDefinite σ J)
    (hL : IsLattice L) {p : Place} (hpS : p ∈ S) (hp : Splits K p) :
    Function.Surjective (theta σ J L S) ∧ kernel σ J L S = ⊥ ∧
      CongruenceSubgroupProperty σ J L p :=
  let h := (h.2 K hK).2.2 σ hσ J hJ L hL
  ⟨(h.1 S ⟨p, hpS, hp⟩).2.1, (h.1 S ⟨p, hpS, hp⟩).2.2, h.2 p hp⟩

end TernaryKernel.Sanity
