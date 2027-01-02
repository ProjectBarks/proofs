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

public import ThinPart.LevelTheory.RootGrp
public import Mathlib.FieldTheory.ChevalleyWarning
public import TauCeti.Algebra.Lie.AdjointAction.CentralizerFiltration
public import TauCeti.Algebra.Lie.Weights.Rank
public import TauCeti.LinearAlgebra.Charpoly.Comp
public import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

@[expose] public section

set_option linter.all false

/-!
# Nilpotent elements over finite fields of large characteristic

A semisimple Lie algebra over a field of characteristic zero satisfying the Chevalley–Warning
property for coefficients of characteristic polynomials has a nonzero nilpotent element.
Otherwise the Engel subalgebras are centralizers, and a smallest nonabelian centralizer
contains two elements with abelian centralizers of different dimensions.
-/

set_option autoImplicit false
set_option linter.all false

namespace WeightModel

open Module Finset Matrix Polynomial Filter ThinPart LinearMap

noncomputable section

/-! ### The Chevalley–Warning property -/

/-- Some nontrivial combination of `m + 1` matrices kills the coefficient of degree `m`. -/
def CW (D : ℕ) (F : Type) [Field F] : Prop :=
  ∀ m : Fin D, ∀ M : Fin (m + 2) → Mat D F, ∃ t : Fin (m + 2) → F, t ≠ 0 ∧
    (∑ i, t i • M i).charpoly.coeff (D - (m + 1)) = 0

theorem cw_of_finite (D : ℕ) (F : Type) [Field F] [Finite F] (p : ℕ) [CharP F p] : CW D F := by
  classical
  have := Fintype.ofFinite F
  intro m M
  have hm := m.2
  let φ : (Fin (m + 2) → F) →ₗ[F] End F (Vec D F) :=
    Fintype.linearCombination F fun i => toLin' (M i)
  let b := Pi.basisFun F (Fin (m + 2))
  have hev : ∀ t, MvPolynomial.eval t ((φ.polyCharpoly b).coeff (D - (m + 1))) =
      (∑ i, t i • M i).charpoly.coeff (D - (m + 1)) := fun t => by
    rw [show MvPolynomial.eval t = MvPolynomial.eval (b.repr t) from rfl, polyCharpoly_coeff_eval,
      ← charpoly_toLin']
    simp [φ, Fintype.linearCombination_apply]
  have hdeg := (polyCharpoly_coeff_isHomogeneous φ b (D - (m + 1)) (m + 1)
    (by rw [finrank_fin_fun]; omega)).totalDegree_le
  have hd := char_dvd_card_solutions (K := F) p (f := (φ.polyCharpoly b).coeff (D - (m + 1)))
    (by rw [Fintype.card_fin]; omega)
  have h0 : MvPolynomial.eval 0 ((φ.polyCharpoly b).coeff (D - (m + 1))) = 0 := by
    rw [hev]; simp [coeff_X_pow]; omega
  have : 1 < Fintype.card { x : Fin (m + 2) → F //
      MvPolynomial.eval x ((φ.polyCharpoly b).coeff (D - (m + 1))) = 0 } := by
    have hp := CharP.char_is_prime F p
    have : Nonempty { x : Fin (m + 2) → F //
      MvPolynomial.eval x ((φ.polyCharpoly b).coeff (D - (m + 1))) = 0 } := ⟨⟨0, h0⟩⟩
    exact hp.one_lt.trans_le (Nat.le_of_dvd Fintype.card_pos hd)
  obtain ⟨⟨t, ht⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card this ⟨0, h0⟩
  exact ⟨t, fun e => hne (Subtype.ext e), (hev t).symm.trans ht⟩

section Lin
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable (K V) in
/-- The Chevalley–Warning property for endomorphisms. -/
def CWE : Prop :=
  ∀ m, 0 < m → m ≤ finrank K V → ∀ φ : (Fin (m + 1) → K) →ₗ[K] End K V, ∃ t, t ≠ 0 ∧
    (φ t).charpoly.coeff (finrank K V - m) = 0

theorem CWE.sub {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] (h : CWE K V)
    (i : W →ₗ[K] V) (hi : ker i = ⊥) : CWE K W := by
  intro m hm hmW φ
  obtain ⟨π, hπ⟩ := i.exists_leftInverse_of_injective hi
  have hle := finrank_le_finrank_of_injective (ker_eq_bot.1 hi)
  obtain ⟨t, ht, e⟩ := h m hm (hmW.trans hle)
    (llcomp K V W V i ∘ₗ (llcomp K V W W).flip π ∘ₗ φ)
  refine ⟨t, ht, ?_⟩
  have := congrArg (fun q : K[X] => q.coeff (finrank K W - m + finrank K V))
    (X_pow_finrank_mul_charpoly_comp_comm i (φ t ∘ₗ π))
  simp only [LinearMap.comp_assoc, hπ, comp_id, coeff_X_pow_mul] at this
  rw [show finrank K W - m + finrank K V = finrank K V - m + finrank K W by omega,
    coeff_X_pow_mul] at this
  exact this.trans e

theorem CWE.exists {U : Type} [AddCommGroup U] [Module K U] (h : CWE K V) (φ : U →ₗ[K] End K V)
    {m : ℕ} (hm : 0 < m) (hmV : m ≤ finrank K V) (hlt : m < finrank K (range φ)) :
    ∃ u, φ u ≠ 0 ∧ (φ u).charpoly.coeff (finrank K V - m) = 0 := by
  let b := finBasis K (range φ)
  let b' : Fin (m + 1) → range φ := b ∘ Fin.castLE hlt
  have hb : LinearIndependent K b' := b.linearIndependent.comp _ (Fin.castLE_injective hlt)
  choose u hu using fun i => (b' i).2
  obtain ⟨t, ht, e⟩ := h m hm hmV (φ ∘ₗ Fintype.linearCombination K u)
  refine ⟨_, fun e0 => ht (funext (Fintype.linearIndependent_iff.1 hb t (Subtype.ext ?_))), e⟩
  rw [ZeroMemClass.coe_zero, ← e0]
  simp [Fintype.linearCombination_apply, hu]

/-! ### Endomorphisms of index one -/

/-- The kernel equals the generalized kernel. -/
def I1 (f : End K V) : Prop := ∀ v, f (f v) = 0 → f v = 0

theorem I1.pow {f : End K V} (h : I1 f) {n : ℕ} {v : V} (hv : (f ^ n) v = 0) : f v = 0 := by
  induction n generalizing v with
  | zero => rw [show v = 0 from hv, map_zero]
  | succ n ih =>
    cases n with
    | zero => simpa using hv
    | succ n => exact h v (ih (v := f v) (by rwa [pow_succ] at hv))

theorem I1.eq {f : End K V} (h : I1 f) {a b : V} (e : f (f a) = f (f b)) : f a = f b := by
  rw [← sub_eq_zero, ← map_sub]; exact h _ (by rw [map_sub, map_sub, e, sub_self])

/-- An inverse on the range. -/
theorem I1.exists_inv {A : End K V} (hA : I1 A) : ∃ R : End K V, ∀ v, R (A (A v)) = A v := by
  obtain ⟨G, hG⟩ := (A.comp A).exists_comp_comp_eq_self
  exact ⟨A ∘ₗ G, fun v => hA.eq (a := G (A (A v))) (b := v) (LinearMap.congr_fun hG v)⟩

theorem exists_comb [Infinite K] {A B : End K V} (hA : I1 A) (hAB : ∀ v, A (B v) = B (A v)) :
    ∃ t : K, ∀ v, A v + t • B v = 0 ↔ A v = 0 ∧ B v = 0 := by
  obtain ⟨R, hG'⟩ := hA.exists_inv
  let T : End K V := R ∘ₗ B
  obtain ⟨μ, hμ, hμ0⟩ := ((End.finite_hasEigenvalue T).infinite_compl.sdiff
    (Set.finite_singleton 0)).nonempty
  have hμ0 : μ ≠ 0 := hμ0
  refine ⟨-μ⁻¹, fun v => ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  have h1 : A v = 0 := by
    by_contra h0
    refine hμ (End.hasEigenvalue_of_hasEigenvector (x := A v) ⟨?_, h0⟩)
    rw [End.mem_eigenspace_iff]
    change R (B (A v)) = _
    rw [← hAB]
    have h2 := congrArg A h
    rw [map_add, map_smul, map_zero, neg_smul, add_neg_eq_zero] at h2
    rw [show A (B v) = μ • A (A v) by rw [h2, smul_inv_smul₀ hμ0], map_smul, hG']
  rw [h1, zero_add] at h
  exact ⟨h1, (smul_eq_zero.1 h).resolve_left (neg_ne_zero.2 (inv_ne_zero hμ0))⟩

end Lin

/-! ### The abstract argument -/

section Abs
open LieAlgebra LieSubalgebra
variable {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- The centralizer of `x` is abelian. -/
def Ab (x : L) : Prop := ∀ y z : L, ⁅x, y⁆ = 0 → ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0

variable (hI : ∀ x : L, I1 (ad K L x))
include hI

theorem mem_engel' {x y : L} : y ∈ engel K x ↔ ⁅x, y⁆ = 0 :=
  ⟨fun h => let ⟨_, hn⟩ := (mem_engel_iff K x y).1 h; (hI x).pow hn,
    fun h => (mem_engel_iff K x y).2 ⟨1, by simpa using h⟩⟩

theorem mem_engel_sub {x : L} {y z : engel K x} : z ∈ engel K y ↔ ⁅(y : L), (z : L)⁆ = 0 := by
  rw [mem_engel_iff]
  refine ⟨fun ⟨n, hn⟩ => (hI y).pow (n := n) ?_, fun h => ⟨1, Subtype.ext (by simpa using h)⟩⟩
  rw [← coe_ad_pow]; exact congrArg Subtype.val hn

theorem exists_comb' (x : L) (y : engel K x) :
    ∃ w : L, finrank K (engel K w) = finrank K (engel K y) := by
  have hxy := (mem_engel' hI).1 y.2
  obtain ⟨t, ht⟩ := exists_comb (hI x) (B := ad K L y) fun v => by
    simp [leibniz_lie x (y : L) v, hxy]
  refine ⟨x + t • (y : L), ?_⟩
  have : (engel K y).toSubmodule.map (engel K x).toSubmodule.subtype =
      (engel K (x + t • (y : L))).toSubmodule := by
    ext z
    rw [mem_toSubmodule, mem_engel' hI, add_lie, smul_lie]
    refine Iff.trans ?_ (ht z).symm
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨(mem_engel' hI).1 z.2, (mem_engel_sub hI).1 hz⟩,
      fun h => ⟨⟨z, (mem_engel' hI).2 h.1⟩, (mem_engel_sub hI).2 h.2, rfl⟩⟩
  exact (congrArg (fun S : Submodule K L => finrank K S) this).symm.trans
    (Submodule.finrank_map_subtype_eq _ _)

attribute [local instance 100] LieRing.ofAssociativeRing

theorem not_ab_step (hC : CWE K L) {r : ℕ} (hr : ∀ x : L, Ab x → finrank K (engel K x) = r)
    (x : L) (ih : ∀ w : L, finrank K (engel K w) < finrank K (engel K x) → Ab w) : Ab x := by
  by_contra hx
  have key : ∀ y : engel K x, (ad K (engel K x) y) ≠ 0 →
      finrank K (engel K y) = r ∧ r < finrank K (engel K x) := fun y hy => by
    have hlt : finrank K (engel K y) < finrank K (engel K x) :=
      (Submodule.finrank_le (engel K y).toSubmodule).lt_of_ne fun e => hy (LinearMap.ext
        fun z => Subtype.ext ((mem_engel_sub hI).1 (show z ∈ (engel K y).toSubmodule by
          rw [Submodule.eq_top_of_finrank_eq e]; trivial)))
    obtain ⟨w, hw⟩ := exists_comb' hI x y
    rw [← hw] at hlt ⊢
    have := hr w (ih w hlt)
    exact ⟨this, this ▸ hlt⟩
  have hz : ∀ y z : engel K x, ad K (engel K x) y = 0 → ⁅(y : L), (z : L)⁆ = 0 :=
    fun y z hy => congrArg Subtype.val (LinearMap.congr_fun hy z)
  obtain ⟨y₀, hy₀⟩ := exists_isRegular K (engel K x)
  rw [isRegular_iff_finrank_engel_eq_rank] at hy₀
  have h0 : ad K (engel K x) y₀ ≠ 0 := fun e => hx fun y z hy hz' => by
    let y' : engel K x := ⟨y, (mem_engel' hI).2 hy⟩
    have h1 : (engel K y₀).toSubmodule = ⊤ := eq_top_iff.2 fun z _ =>
      (mem_engel_sub hI).2 (hz y₀ z e)
    have h2 : finrank K (engel K y₀) = finrank K (engel K x) :=
      (congrArg (fun S : Submodule K (engel K x) => finrank K S) h1).trans (finrank_top _ _)
    have h3 : (engel K y').toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) ((h2.symm.trans hy₀).le.trans
        (rank_le_finrank_engel K y')))
    exact (mem_engel_sub hI (y := y') (z := ⟨z, (mem_engel' hI).2 hz'⟩)).1
      (show _ ∈ (engel K y').toSubmodule by rw [h3]; trivial)
  obtain ⟨hr0, hrn⟩ := key y₀ h0
  rw [hy₀] at hr0
  let φ : engel K x →ₗ[K] End K (engel K x) := (ad K (engel K x)).toLinearMap
  have hker : finrank K (ker φ) < r := by
    rw [← hr0, ← hy₀]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun z hz1 => ?_) fun e =>
      h0 (show y₀ ∈ ker φ by rw [e]; exact self_mem_engel K y₀))
    refine (mem_engel_sub hI).2 ?_
    rw [← lie_skew, hz z y₀ hz1, neg_zero]
  have hsum : finrank K (range φ) + finrank K (ker φ) = finrank K (engel K x) :=
    finrank_range_add_finrank_ker φ
  obtain ⟨y, hy, hc⟩ := (hC.sub (W := engel K x) (engel K x).toSubmodule.subtype
    (Submodule.ker_subtype _)).exists φ (m := finrank K (engel K x) - r) (by omega)
    (Nat.sub_le _ _) (by omega)
  have h2 := (key y hy).1
  rw [finrank_engel] at h2
  rw [Nat.sub_sub_self hrn.le, ← h2] at hc
  exact coeff_natTrailingDegree_ne_zero.2 (ad K (engel K x) y).charpoly_monic.ne_zero hc

theorem ab_of_cw (hC : CWE K L) {r : ℕ} (hr : ∀ x : L, Ab x → finrank K (engel K x) = r)
    (n : ℕ) : ∀ x : L, finrank K (engel K x) = n → Ab x := by
  induction n using Nat.strong_induction_on with
  | _ n ih => exact fun x hn => not_ab_step hI hC hr x fun w hw => ih _ (hn ▸ hw) w rfl

end Abs

/-! ### Brackets -/

section Br
open LieAlgebra LieSubalgebra LieArith
variable {D : ℕ} {K : Type} [Field K] [CharZero K]

theorem cwe_of_cw (h : CW D K) : CWE K (Vec D K) := by
  rintro (_ | m) hm hmD φ
  · omega
  rw [finrank_fin_fun] at hmD ⊢
  obtain ⟨t, ht, e⟩ := h ⟨m, hmD⟩ fun i => LinearMap.toMatrix' (φ (Pi.single i 1))
  refine ⟨t, ht, ?_⟩
  have : φ t = toLin' (∑ i, t i • LinearMap.toMatrix' (φ (Pi.single i 1))) := by
    conv_lhs => rw [pi_eq_sum_univ' t]
    simp
  rwa [this, charpoly_toLin']

theorem finrank_engel_eq {F : Type} [Field F] (B : SBr D F) (x : Vec D F) :
    finrank F (engel F ((LieOf.vec B).symm x)) = (ad B.c x).charpoly.natTrailingDegree := by
  rw [finrank_engel, LieOf.ad_eq]; exact congrArg natTrailingDegree (charpoly_toLin' (ad B.c x))

theorem nul_map {F : Type} [Field F] (f : K →+* F) {q : K[X]} (hq : q ≠ 0) :
    (q.map f).natTrailingDegree = q.natTrailingDegree :=
  le_antisymm (natTrailingDegree_le_of_ne_zero (by
    rw [coeff_map]; exact (map_ne_zero f).2 (coeff_natTrailingDegree_ne_zero.2 hq)))
    (le_natTrailingDegree ((Polynomial.map_ne_zero_iff f.injective).2 hq) fun j hj => by
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero])

/-- An abelian centralizer has the dimension of a Cartan subalgebra. -/
theorem rank_of_ab (B : SBr D K) (x : Vec D K) (hI : I1 (toLin' (ad B.c x)))
    (hab : ∀ y z, br B.c x y = 0 → br B.c x z = 0 → br B.c y z = 0) :
    finrank K (engel K ((LieOf.vec B).symm x)) =
      LieAlgebra.rank (AlgebraicClosure K) (LieOf (sbr B.c B.hc)) := by
  obtain ⟨A, hA⟩ : ∃ A, A = ad B.c x := ⟨_, rfl⟩
  rw [← hA] at hI
  have hA2 : ∀ v, A *ᵥ v = br B.c x v := fun v => hA ▸ ad_mulVec _ _ _
  obtain ⟨R₀, h1⟩ := hI.exists_inv
  obtain ⟨G₀, h2⟩ := (toLin' A).exists_comp_comp_eq_self
  obtain ⟨R, hR⟩ : ∃ R : Mat D K, R * A * A = A :=
    ⟨toMatrix' R₀, toLin'.injective (LinearMap.ext fun v => by
      rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']; exact h1 v)⟩
  obtain ⟨G, hR'⟩ : ∃ G : Mat D K, A * G * A = A :=
    ⟨toMatrix' G₀, toLin'.injective (by rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']; exact h2)⟩
  have hPv : ∀ v, br B.c x ((1 - G * A) *ᵥ v) = 0 := fun v => by
    rw [← hA2, mulVec_mulVec, mul_sub, mul_one, ← mul_assoc, hR', sub_self, zero_mulVec]
  let f := algebraMap K (AlgebraicClosure K)
  let B' := sbr B.c B.hc
  let x' : LieOf B' := (LieOf.vec B').symm (f ∘ x)
  have hA' : ad B'.c (f ∘ x) = A.map f := by rw [hA]; exact ad_map _ _
  have hmv : ∀ (M : Mat D K) v, M.map f *ᵥ (f ∘ v) = f ∘ (M *ᵥ v) := fun M v =>
    funext fun i => (f.map_mulVec _ _ i).symm
  have hbr : ∀ v, br B'.c (f ∘ x) v = A.map f *ᵥ v := fun v => by rw [← hA', ad_mulVec]
  have hR2 : R.map f * A.map f * A.map f = A.map f := by rw [← Matrix.map_mul, ← Matrix.map_mul, hR]
  have hP' : (1 - G * A).map f = 1 - G.map f * A.map f := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul]; simp
  have hI' : I1 (LieAlgebra.ad (AlgebraicClosure K) (LieOf B') x') := fun v hv => by
    have key : ∀ w : Vec D (AlgebraicClosure K), br B'.c (f ∘ x) (br B'.c (f ∘ x) w) = 0 →
        br B'.c (f ∘ x) w = 0 := fun w hw => by
      rw [hbr, hbr] at hw; rw [hbr, ← hR2, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero]
    exact key v hv
  have hmem : ∀ v : Vec D (AlgebraicClosure K),
      (LieOf.vec B').symm v ∈ engel (AlgebraicClosure K) x' →
      (1 - G * A).map f *ᵥ v = v := fun v hv => by
    obtain ⟨n, hn⟩ := (mem_engel_iff _ _ _).1 hv
    have : br B'.c (f ∘ x) v = 0 := hI'.pow hn
    rw [hbr] at this
    rw [hP', sub_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, sub_zero]
  obtain ⟨P, hP⟩ : ∃ P, P = (1 - G * A).map f := ⟨_, rfl⟩
  rw [← hP] at hmem
  have hbil : (brL B'.c).compl₁₂ (toLin' P) (toLin' P) = 0 :=
    bilin_ext fun i j => by
      change br (B.c.map f) (P *ᵥ _) (P *ᵥ _) = 0
      rw [hP, ← comp_single f, ← comp_single f, hmv, hmv, br_map, hab _ _ (hPv _) (hPv _)]
      exact funext fun _ => map_zero f
  have : IsLieAbelian (engel (AlgebraicClosure K) x') := ⟨fun y z => Subtype.ext (by
    have key : ∀ u w : Vec D (AlgebraicClosure K), P *ᵥ u = u → P *ᵥ w = w → br B'.c u w = 0 :=
      fun u w hu hw => by
        have : br B'.c (P *ᵥ u) (P *ᵥ w) = 0 := LinearMap.congr_fun₂ hbil u w
        rwa [hu, hw] at this
    exact key _ _ (hmem _ y.2) (hmem _ z.2))⟩
  have : (engel (AlgebraicClosure K) x').IsCartanSubalgebra :=
    ⟨inferInstance, normalizer_engel _ _⟩
  rw [rank_eq_finrank_cartan (engel (AlgebraicClosure K) x'), finrank_engel_eq,
    finrank_engel_eq B' (f ∘ x), hA', charpoly_map, nul_map f (Matrix.charpoly_monic A).ne_zero,
    hA]

/-- **Existence of a nilpotent element.** -/
theorem exists_nil (hD : 0 < D) (hC : CW D K) (B : SBr D K) :
    ∃ x : Vec D K, x ≠ 0 ∧ ad B.c x ^ D = 0 := by
  by_contra! hno
  have hI : ∀ x : LieOf B, I1 (LieAlgebra.ad K (LieOf B) x) := fun x a h =>
    by_contra fun h0 => by
      have hn := TauCeti.isNilpotent_ad_lie_of_lie_lie_eq_zero (K := K) h
      rw [LieOf.ad_eq] at hn
      exact hno _ h0 (LevelTheory.Loc.pow_D (LieOf.isNilpotent_toLin_iff.1 hn))
  have := ab_of_cw hI (L := LieOf B) (cwe_of_cw hC) (fun x hx => rank_of_ab B (LieOf.vec B x)
    (fun v hv => by
      rw [toLin'_apply, toLin'_apply, ad_mulVec, ad_mulVec] at hv
      rw [toLin'_apply, ad_mulVec]; exact hI x v hv) hx) _ 0 rfl
  let x : Vec D K := Pi.single ⟨0, hD⟩ 1
  refine hno x (fun e => by simpa [x] using congrFun e ⟨0, hD⟩) ?_
  have h0 : ad B.c x = 0 := toLin'.injective (LinearMap.ext fun y => by
    rw [toLin'_apply, toLin'_apply, ad_mulVec, zero_mulVec]
    exact this x y (br_zero_left _ _) (br_zero_left _ _))
  rw [h0, zero_pow hD.ne']

end Br

open LevelTheory.Loc LevelTheory.Loc.UP in
theorem cw_up {W : UP} {D : ℕ} (h : W.Ev fun n => CW D (W.F n)) : CW D W.K := by
  intro m M
  choose M' hM using fun i => m_surj (M i)
  obtain rfl : M = fun i => W.m D (M' i) := funext fun i => (hM i).symm
  obtain ⟨t, ht⟩ := ev_ex (h.mono fun n hn => hn m fun i => M' i n)
  refine ⟨W.v t, fun e => ?_, ?_⟩
  · rw [← v_zero, v_eq] at e
    obtain ⟨n, a, b⟩ := (ht.and e).exists; exact a.1 b
  · have hc : ∀ a : ∀ n, Mat D (W.F n), (W.m D a).charpoly.coeff (D - (m + 1)) =
        W.π fun n => (a n).charpoly.coeff (D - (m + 1)) := fun a => by
      rw [show (fun n => (a n).charpoly.coeff (D - (m + 1))) =
        (pm a).charpoly.coeff (D - (m + 1)) from funext fun n => by
          rw [← pm_eval a n, charpoly_map, coeff_map]; rfl]
      change ((pm a).map W.π).charpoly.coeff _ = _
      rw [charpoly_map, coeff_map]
    have := hc fun n => ∑ i, t n i • M' i n
    simp only [m_sum, m_smul] at this
    exact this.trans (zero_iff.2 (ht.mono fun n hn => hn.2))

open LevelTheory.Loc LevelTheory.Loc.UP in
/-- **Nilpotent elements in large characteristic.** -/
theorem large_nil {D : ℕ} (hD : 0 < D) : Large fun F _ _ => Finite F →
    ∀ c : Bracket D F, IsSemisimple c → ∃ x : Vec D F, x ≠ 0 ∧ ad c x ^ D = 0 :=
  large_of_up fun W => ev_imp.1 fun hF => ev_all fun c => ev_imp.1 fun hc => by
  obtain ⟨x, hx, h⟩ := exists_nil hD (cw_up (hF.mono fun n _ => cw_of_finite D _ (W.p n)))
    ⟨_, (b_semi c).2 hc⟩
  obtain ⟨x, rfl⟩ := v_surj x
  change ad (W.b c) _ ^ D = 0 at h
  rw [← b_ad, ← m_pow, m_zero] at h
  rw [← v_zero, Ne, v_eq, ← Ultrafilter.eventually_not] at hx
  filter_upwards [hx, h] with n a b using ⟨_, a, b⟩

end

end WeightModel
