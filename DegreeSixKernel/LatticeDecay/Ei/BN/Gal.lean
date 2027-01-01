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
public import DegreeSixKernel.LatticeDecay.Ei.BN.Core
public import DegreeSixKernel.LatticeDecay.Ei.BN.Adjust
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Galois-theoretic preliminaries for the binorm principle over `ℚ` -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial
open scoped Pointwise AdicCompletionExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Ei.BN

noncomputable section
/-! ### Cubics -/

/-- The monic cubic `X³ - a X² + b X - c`. -/
def cpoly {R : Type} [CommRing R] (a b c : R) : R[X] := X ^ 3 - C a * X ^ 2 + C b * X - C c

/-- Its value. -/
def cval {R : Type} [CommRing R] (a b c x : R) : R := x ^ 3 - a * x ^ 2 + b * x - c

/-- Its discriminant. -/
def cdisc {R : Type} [CommRing R] (a b c : R) : R :=
  18 * a * b * c - 4 * a ^ 3 * c + a ^ 2 * b ^ 2 - 4 * b ^ 3 - 27 * c ^ 2

theorem cdisc_eq {R : Type} [CommRing R] (x y z : R) :
    cdisc (x + y + z) (x * y + x * z + y * z) (x * y * z) = ((x - y) * (x - z) * (y - z)) ^ 2 := by
  unfold cdisc; ring

theorem cpoly_coeff {R : Type} [CommRing R] (a b c : R) (n : ℕ) : (cpoly a b c).coeff n =
    if n = 0 then -c else if n = 1 then b else if n = 2 then -a else if n = 3 then 1 else 0 := by
  rcases n with _ | _ | _ | _ | n <;> simp [cpoly, coeff_X_pow, coeff_C_mul, coeff_X]

theorem cpoly_natDegree {R : Type} [CommRing R] [Nontrivial R] (a b c : R) :
    (cpoly a b c).natDegree = 3 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_) ?_
  · rw [cpoly_coeff]; split_ifs <;> first | rfl | omega
  · simp [cpoly_coeff]

theorem cpoly_monic {R : Type} [CommRing R] (a b c : R) : (cpoly a b c).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, cpoly_natDegree, cpoly_coeff]; simp

theorem aeval_cpoly {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a b c : R) (x : A) :
    aeval x (cpoly a b c) = cval (algebraMap R A a) (algebraMap R A b) (algebraMap R A c) x := by
  simp [cpoly, cval, Algebra.smul_def]

theorem map_cpoly {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (a b c : R) :
    (cpoly a b c).map f = cpoly (f a) (f b) (f c) := by
  simp [cpoly]

theorem cval_diff {R : Type} [Field R] {a b c x y : R} (hx : cval a b c x = 0)
    (hy : cval a b c y = 0) (hxy : x ≠ y) : x ^ 2 + x * y + y ^ 2 - a * (x + y) + b = 0 := by
  have : (x - y) * (x ^ 2 + x * y + y ^ 2 - a * (x + y) + b) = 0 := by
    unfold cval at hx hy; linear_combination hx - hy
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)

theorem vieta {R : Type} [Field R] {a b c x y z : R} (hx : cval a b c x = 0)
    (hy : cval a b c y = 0) (hz : cval a b c z = 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a = x + y + z ∧ b = x * y + x * z + y * z ∧ c = x * y * z := by
  have h1 := cval_diff hx hy hxy
  have h2 := cval_diff hx hz hxz
  have h3 : (y - z) * (x + y + z - a) = 0 := by linear_combination h1 - h2
  have ha : a = x + y + z := by
    have := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hyz)
    linear_combination -this
  subst ha
  have hb : b = x * y + x * z + y * z := by linear_combination h1
  subst hb
  exact ⟨rfl, rfl, by unfold cval at hx; linear_combination -hx⟩

/-! ### Automorphisms and depth -/

section Aut

variable {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [Algebra B E]

theorem exists_smul_pl (σ : E ≃ₐ[B] E) (w : Pl E) : ∃ w' : Pl E, w'.asIdeal = σ • w.asIdeal := by
  let e := MulSemiringAction.toRingEquiv (E ≃ₐ[B] E) (𝓞 E) σ⁻¹
  refine ⟨HeightOneSpectrum.comap (e : 𝓞 E →+* 𝓞 E) e.surjective w, ?_⟩
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]; rfl

theorem Sm.aut {m k : ℕ} (σ : E ≃ₐ[B] E) {x : E} (h : Sm m k x) : Sm m k (σ x) := fun w hw ↦ by
  obtain ⟨w', hw'⟩ := exists_smul_pl σ⁻¹ w
  have key : ∀ y, vl w y = vl w' (σ⁻¹ y) := fun y ↦
    (valuation_apply_eq_of_asIdeal_eq_smul σ⁻¹ hw' y).symm
  have hm' : vl w (m : E) = vl w' (m : E) := by rw [key, map_natCast]
  have : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
  rw [key, this, hm']
  exact h w' (by rw [Abv, ← hm']; exact hw)

theorem Nr.aut {m k : ℕ} (σ : E ≃ₐ[B] E) {x : E} (h : Nr m k x) : Nr m k (σ x) := by
  rw [Nr, ← map_one σ, ← map_sub]; exact Sm.aut σ h

theorem nr_prod {ι : Type} {m k : ℕ} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, Nr m k (f i)) :
    Nr m k (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Nr m k) (fun _ _ ↦ Nr.mul) nr_one h

theorem sm_prod {ι : Type} {m : ℕ} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, Sm m 0 (f i)) :
    Sm m 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Sm m 0) (fun _ _ ↦ Sm.mul) sm_one h

end Aut

/-! ### Norms as products of conjugates -/

section Norm

variable {L K E : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Field E]
  [NumberField E] [Algebra L K] [Algebra K E] [Algebra L E] [IsScalarTower L K E] [IsGalois L E]

/-- The norm of `K/L`, read in a Galois extension `E/L`, is a product of conjugates. -/
theorem exists_norm_eq_prod :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → E ≃ₐ[L] E), ∀ x : K,
      algebraMap L E (Algebra.norm L x) = ∏ i, g i (algebraMap K E x) := by
  classical
  let A := AlgebraicClosure E
  have hsp : ∀ x : K, ((minpoly L x).map (algebraMap L E)).Splits := fun x ↦ by
    rw [← minpoly.algebraMap_eq (algebraMap K E).injective x]
    exact Normal.splits inferInstance _
  let e := Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := L) (K := K) A E hsp
  refine ⟨K →ₐ[L] A, inferInstance, fun τ ↦ AlgEquiv.ofBijective ((e.symm τ).liftNormal E)
    (Algebra.IsAlgebraic.algHom_bijective _), fun x ↦ ?_⟩
  apply (algebraMap E A).injective
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings L A x, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [AlgEquiv.ofBijective_apply, AlgHom.liftNormal_commutes]
  change τ x = e (e.symm τ) x
  rw [e.apply_symm_apply]

theorem Nr.norm (E : Type) [Field E] [NumberField E] [Algebra K E] [Algebra L E] [IsScalarTower L K E] [IsGalois L E] {m k : ℕ} {x : K} (h : Nr m k x) : Nr m k (Algebra.norm L x) := by
  obtain ⟨ι, _, g, hg⟩ := exists_norm_eq_prod (L := L) (K := K) (E := E)
  rw [← nr_algebraMap_iff (L := E), hg]
  exact nr_prod _ _ fun i _ ↦ ((nr_algebraMap_iff (L := E)).2 h).aut (g i)

theorem Sm.norm (E : Type) [Field E] [NumberField E] [Algebra K E] [Algebra L E] [IsScalarTower L K E] [IsGalois L E] {m : ℕ} {x : K} (h : Sm m 0 x) : Sm m 0 (Algebra.norm L x) := by
  obtain ⟨ι, _, g, hg⟩ := exists_norm_eq_prod (L := L) (K := K) (E := E)
  rw [← sm_algebraMap_iff (L := E), hg]
  exact sm_prod _ _ fun i _ ↦ ((sm_algebraMap_iff (L := E)).2 h).aut (g i)

end Norm

/-! ### Root triples -/

section Tri

variable {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [Algebra B E]

/-- A monic irreducible cubic. -/
structure Irr3 (f : B[X]) : Prop where
  monic : f.Monic
  irr : Irreducible f
  deg : f.natDegree = 3

theorem Irr3.minpoly_eq {f : B[X]} (hf : Irr3 f) {A : Type} [Field A] [Algebra B A] {x : A}
    (hx : aeval x f = 0) : minpoly B x = f :=
  (minpoly.eq_of_irreducible_of_monic hf.irr hx hf.monic).symm

/-- The three roots of `f` in `E`. -/
structure Tri (f : B[X]) (E : Type) [Field E] [Algebra B E] where
  r : Fin 3 → E
  inj : Function.Injective r
  root : ∀ x : E, aeval x f = 0 ↔ ∃ i, r i = x

theorem nonempty_tri {f : B[X]} (hf : Irr3 f) (hs : (f.map (algebraMap B E)).Splits) :
    Nonempty (Tri f E) := by
  have hc : Fintype.card (f.rootSet E) = 3 := by
    rw [card_rootSet_eq_natDegree hf.irr.separable hs, hf.deg]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨⟨fun i ↦ e i, fun i j h ↦ e.injective (Subtype.ext h), fun x ↦ ⟨fun h ↦ ?_, ?_⟩⟩⟩
  · exact ⟨e.symm ⟨x, mem_rootSet.2 ⟨hf.monic.ne_zero, h⟩⟩, by simp⟩
  · rintro ⟨i, rfl⟩; exact (mem_rootSet.1 (e i).2).2

variable {f : B[X]} (t : Tri f E)

theorem Tri.aeval_r (i : Fin 3) : aeval (t.r i) f = 0 := (t.root _).2 ⟨i, rfl⟩

theorem Tri.exists_idx (g : E ≃ₐ[B] E) (i : Fin 3) : ∃ j, t.r j = g (t.r i) :=
  (t.root _).1 (by rw [aeval_algHom_apply, t.aeval_r, map_zero])

/-- The index of the image. -/
def Tri.idx (g : E ≃ₐ[B] E) (i : Fin 3) : Fin 3 := (t.exists_idx g i).choose

theorem Tri.r_idx (g : E ≃ₐ[B] E) (i : Fin 3) : t.r (t.idx g i) = g (t.r i) :=
  (t.exists_idx g i).choose_spec

theorem Tri.idx_eq {g : E ≃ₐ[B] E} {i j : Fin 3} (h : g (t.r i) = t.r j) : t.idx g i = j :=
  t.inj (by rw [t.r_idx, h])

/-- The action on the roots. -/
def Tri.act : (E ≃ₐ[B] E) →* Equiv.Perm (Fin 3) where
  toFun g :=
    { toFun := t.idx g
      invFun := t.idx g⁻¹
      left_inv := fun i ↦ t.idx_eq (by rw [t.r_idx]; exact g.symm_apply_apply _)
      right_inv := fun i ↦ t.idx_eq (by rw [t.r_idx]; exact g.apply_symm_apply _) }
  map_one' := Equiv.ext fun i ↦ t.idx_eq rfl
  map_mul' g h := Equiv.ext fun i ↦ t.idx_eq (by
    change g (h _) = t.r (t.idx g (t.idx h i)); rw [t.r_idx, t.r_idx])

theorem Tri.r_act (g : E ≃ₐ[B] E) (i : Fin 3) : t.r (t.act g i) = g (t.r i) := t.r_idx g i

theorem Tri.act_eq_iff (g : E ≃ₐ[B] E) (i j : Fin 3) : t.act g i = j ↔ g (t.r i) = t.r j := by
  rw [← t.r_act, t.inj.eq_iff]

theorem Tri.trans [IsGalois B E] (hf : Irr3 f) (i j : Fin 3) :
    ∃ g : E ≃ₐ[B] E, t.act g i = j := by
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root (K := B) (x := t.r i) (y := t.r j)
    (Algebra.IsAlgebraic.isAlgebraic _) (by rw [hf.minpoly_eq (t.aeval_r j), t.aeval_r])
  exact ⟨g, (t.act_eq_iff g i j).2 hg⟩

end Tri

/-! ### Permutations of three letters -/

theorem perm3_cube : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p = 1 → p ^ 3 = 1 := by decide

theorem perm3_fix : ∀ (p : Equiv.Perm (Fin 3)) (i : Fin 3),
    Equiv.Perm.sign p = 1 → p i = i → p = 1 := by decide

theorem perm3_comm : ∀ p q : Equiv.Perm (Fin 3),
    Equiv.Perm.sign p = 1 → Equiv.Perm.sign q = 1 → p * q = q * p := by decide

theorem perm3_moved : ∀ p q : Equiv.Perm (Fin 3), p 0 = 1 → q 0 = 2 →
    (p * p) 0 = 0 → (q * q) 0 = 0 → (p * q * (p * q)) 0 = 0 → False := by decide

theorem perm3_card : Fintype.card {p : Equiv.Perm (Fin 3) // Equiv.Perm.sign p = 1} = 3 := by
  decide

theorem sign_sq (s : ℤˣ) : s * s = 1 := Int.units_mul_self s

end

end LatticeDecay.Ei.BN
end
