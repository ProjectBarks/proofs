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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Eigenfunctionals of commuting families of operators -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open Module Finset

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The rank of `S - 1` on the subspace `Y`. -/
noncomputable def dispRank (Y : Submodule F V) (S : End F V) : ℕ :=
  finrank F (Y.map (S - 1))

/-- The restriction of `T` to `Z`, or `0` if `T` does not preserve `Z`. -/
noncomputable def res (Z : Submodule F V) (T : End F V) : End F Z := by
  classical
  exact if h : ∀ x ∈ Z, T x ∈ Z then T.restrict h else 0

theorem res_apply {Z : Submodule F V} {T : End F V} (h : ∀ x ∈ Z, T x ∈ Z) (x : Z) :
    (res Z T x : V) = T x := by
  rw [res, dite_eq_left h]; rfl

/-- A common eigenvector of finitely many commuting operators in a stable subspace. -/
theorem exists_common_eig {L M ι : Type*} [Field L] [IsAlgClosed L] [AddCommGroup M]
    [Module L M] [FiniteDimensional L M] (A : ι → End L M)
    (hA : ∀ i j x, A i (A j x) = A j (A i x)) (s : Finset ι) (P : Submodule L M) (hP : P ≠ ⊥)
    (hst : ∀ i, ∀ x ∈ P, A i x ∈ P) : ∃ x ∈ P, x ≠ 0 ∧ ∀ i ∈ s, ∃ μ : L, A i x = μ • x := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty =>
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    exact ⟨x, hx, hx0, by simp⟩
  | insert i s _ ih =>
    have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP
    obtain ⟨μ, hμ⟩ := End.exists_eigenvalue ((A i).restrict (hst i))
    obtain ⟨y, hy, hy0⟩ := hμ.exists_hasEigenvector
    have hy' : A i y = μ • (y : M) := congrArg Subtype.val (End.mem_eigenspace_iff.mp hy)
    let Q : Submodule L M := P ⊓ (A i).eigenspace μ
    have hQ : Q ≠ ⊥ := (Submodule.ne_bot_iff Q).mpr
      ⟨y, ⟨y.2, End.mem_eigenspace_iff.mpr hy'⟩, fun h => hy0 (Subtype.ext h)⟩
    obtain ⟨x, hx, hx0, hxs⟩ := ih Q hQ fun j x hx => by
      refine ⟨hst j x hx.1, End.mem_eigenspace_iff.mpr ?_⟩
      rw [hA, End.mem_eigenspace_iff.mp hx.2, map_smul]
    refine ⟨x, hx.1, hx0, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨μ, End.mem_eigenspace_iff.mp hx.2⟩
    · exact hxs j hj

variable {L : Type*} [Field L] [_root_.Algebra F L]

/-- `φ` is an eigenfunctional on `Z` for the operators `T a`, `a ∈ A`, with eigenvalues `ζ`. -/
def IsEig {α : Type*} (Z : Submodule F V) (A : Set α) (T : α → End F V) (φ : V →ₗ[F] L)
    (ζ : α → L) : Prop :=
  ∀ a ∈ A, ∀ z ∈ Z, φ (T a z) = ζ a * φ z

/-- Existence of a common eigenfunctional on `Z` for a commuting family that takes finitely
many values, with eigenvalue different from `1` at an operator `T t` of order dividing `p`. -/
theorem exists_isEig [IsAlgClosed L] {α : Type*} {Z : Submodule F V} [FiniteDimensional F Z]
    {A : Set α} {T : α → End F V} (hT : ∀ a ∈ A, ∀ z ∈ Z, T a z ∈ Z)
    (hc : ∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ Z, T a (T b z) = T b (T a z))
    (s : Finset α) (hs : ∀ a ∈ s, a ∈ A) (hcov : ∀ a ∈ A, ∃ b ∈ s, ∀ z ∈ Z, T a z = T b z)
    {t : α} (ht : t ∈ A) {p : ℕ} (hp : (p : L) ≠ 0) (T' : ℕ → End F V)
    (hT' : ∀ i, ∃ a ∈ A, T' i = T a) (h0 : ∀ z ∈ Z, T' 0 z = z) (hp' : ∀ z ∈ Z, T' p z = z)
    (hsucc : ∀ i, ∀ z ∈ Z, T t (T' i z) = T' (i + 1) z) {w : V} (hw : w ∈ Z) (hwt : T t w ≠ w) :
    ∃ (φ : V →ₗ[F] L) (ζ : α → L), IsEig Z A T φ ζ ∧ (∃ z ∈ Z, φ z ≠ 0) ∧ ζ t ≠ 1 := by
  classical
  let B : A → End L (Z →ₗ[F] L) := fun a => LinearMap.lcomp L L (res Z (T a))
  have hB : ∀ a φ z, B a φ z = φ (res Z (T a) z) := fun _ _ _ => rfl
  have hcomm : ∀ a b φ, B a (B b φ) = B b (B a φ) := fun a b φ => by
    ext z
    rw [hB, hB, hB, hB]
    congr 1
    apply Subtype.ext
    rw [res_apply (hT _ b.2), res_apply (hT _ a.2), res_apply (hT _ a.2), res_apply (hT _ b.2)]
    exact hc _ b.2 _ a.2 _ z.2
  have hT'm : ∀ i, ∀ z ∈ Z, T' i z ∈ Z := fun i => by
    obtain ⟨a, ha, e⟩ := hT' i; rw [e]; exact hT a ha
  let N : End F Z := ∑ i ∈ range p, res Z (T' i)
  have hN : ∀ z : Z, (N z : V) = ∑ i ∈ range p, T' i z := fun z => by
    simp only [N, LinearMap.sum_apply, Submodule.coe_sum]
    exact sum_congr rfl fun i _ => res_apply (hT'm i) z
  let P : Submodule L (Z →ₗ[F] L) := LinearMap.ker (LinearMap.lcomp L L N)
  have hP : ∀ φ, φ ∈ P ↔ ∀ z, φ (N z) = 0 := fun φ => by
    rw [LinearMap.mem_ker, LinearMap.ext_iff]; rfl
  -- `P` is nonzero
  let w' : Z := ⟨w, hw⟩
  let d : Z := res Z (T t) w' - w'
  have hd : d ≠ 0 := fun h => hwt (by
    have := congrArg Subtype.val (sub_eq_zero.mp h)
    rwa [res_apply (hT t ht)] at this)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F hd
  let φ₀ : Z →ₗ[F] L := (_root_.Algebra.linearMap F L) ∘ₗ ψ ∘ₗ (res Z (T t) - 1)
  have hφ₀ : φ₀ w' = 1 := by
    change algebraMap F L (ψ d) = 1
    rw [hψ, map_one]
  have htel : ∀ z : Z, res Z (T t) (N z) = N z := fun z => by
    apply Subtype.ext
    rw [res_apply (hT t ht), hN, map_sum, sum_congr rfl fun i _ => hsucc i z z.2]
    have := sum_range_sub (fun i => T' i z) p
    rw [sum_sub_distrib, hp' z z.2, h0 z z.2, sub_self] at this
    exact sub_eq_zero.mp this
  have hP0 : P ≠ ⊥ := (Submodule.ne_bot_iff P).mpr ⟨φ₀, (hP φ₀).mpr fun z => by
    change algebraMap F L (ψ (res Z (T t) (N z) - N z)) = 0
    rw [htel, sub_self, map_zero, map_zero], fun h => by
    rw [h] at hφ₀; exact zero_ne_one hφ₀⟩
  have hst : ∀ a, ∀ φ ∈ P, B a φ ∈ P := fun a φ hφ => (hP _).mpr fun z => by
    rw [hB, ← (hP φ).mp hφ (res Z (T a) z)]
    congr 1
    apply Subtype.ext
    rw [res_apply (hT _ a.2), hN, hN, map_sum, res_apply (hT _ a.2)]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb, e⟩ := hT' i
    rw [e]; exact hc _ a.2 _ hb _ z.2
  obtain ⟨φ, hφP, hφ0, hφ⟩ := exists_common_eig B hcomm
    (insert ⟨t, ht⟩ (s.subtype (· ∈ A))) P hP0 hst
  have hall : ∀ a ∈ A, ∃ μ : L, ∀ z : Z, φ (res Z (T a) z) = μ * φ z := fun a ha => by
    obtain ⟨b, hb, hab⟩ := hcov a ha
    obtain ⟨μ, hμ⟩ := hφ ⟨b, hs b hb⟩ (mem_insert_of_mem (mem_subtype.mpr hb))
    refine ⟨μ, fun z => ?_⟩
    have : res Z (T a) z = res Z (T b) z := Subtype.ext (by
      rw [res_apply (hT a ha), res_apply (hT b (hs b hb)), hab z z.2])
    rw [this]; exact congr($hμ z)
  choose! ζ hζ using hall
  obtain ⟨ψ', hψ'⟩ := φ.exists_extend
  have hext : ∀ z : Z, ψ' z = φ z := fun z => congr($hψ' z)
  obtain ⟨z₀, hz₀⟩ := DFunLike.ne_iff.mp hφ0
  have hz₀ : φ z₀ ≠ 0 := hz₀
  have heig : IsEig Z A T ψ' ζ := fun a ha z hz => by
    have := hζ a ha ⟨z, hz⟩
    rwa [← hext, ← hext, res_apply (hT a ha)] at this
  refine ⟨ψ', ζ, heig, ⟨z₀, z₀.2, by rwa [hext]⟩, fun h1 => ?_⟩
  have hit : ∀ i, ψ' (T' i z₀) = ψ' z₀ := fun i => by
    induction i with
    | zero => rw [h0 z₀ z₀.2]
    | succ i ih => rw [← hsucc i z₀ z₀.2, heig t ht _ (hT'm i z₀ z₀.2), h1, one_mul, ih]
  have := (hP φ).mp hφP z₀
  rw [← hext, hN, map_sum, sum_congr rfl fun i _ => hit i, sum_const, card_range, nsmul_eq_mul,
    hext] at this
  exact mul_ne_zero hp hz₀ this

/-- Eigenfunctionals with pairwise distinct eigenvalues are linearly independent on `Z`. -/
theorem eig_indep {α ι : Type*} {Z : Submodule F V} {A : Set α} {T : α → End F V}
    (hT : ∀ a ∈ A, ∀ z ∈ Z, T a z ∈ Z) (φ : ι → V →ₗ[F] L) (ζ : ι → α → L) (s : Finset ι)
    (heig : ∀ i ∈ s, IsEig Z A T (φ i) (ζ i)) (hne : ∀ i ∈ s, ∃ z ∈ Z, φ i z ≠ 0)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ a ∈ A, ζ i a ≠ ζ j a) (c : ι → L)
    (hsum : ∀ z ∈ Z, ∑ i ∈ s, c i * φ i z = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert j s hj ih =>
    have heig' := fun i hi => heig i (mem_insert_of_mem hi)
    have hne' := fun i hi => hne i (mem_insert_of_mem hi)
    have hdist' := fun i hi k hk => hdist i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    have hs : ∀ i ∈ s, c i = 0 := fun i hi => by
      obtain ⟨a, ha, hai⟩ := hdist i (mem_insert_of_mem hi) j (mem_insert_self _ _)
        (fun h => hj (h ▸ hi))
      have := ih heig' hne' hdist' (fun k => c k * (ζ k a - ζ j a)) (fun z hz => by
        have h1 := hsum _ (hT a ha z hz)
        have h2 := hsum z hz
        rw [sum_insert hj, heig j (mem_insert_self _ _) a ha z hz,
          sum_congr rfl fun k hk => by rw [heig' k hk a ha z hz]] at h1
        rw [sum_insert hj] at h2
        have h3 : ∑ k ∈ s, c k * (ζ k a - ζ j a) * φ k z =
            ∑ k ∈ s, c k * (ζ k a * φ k z) - ζ j a * ∑ k ∈ s, c k * φ k z := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by ring
        rw [h3]
        linear_combination h1 - ζ j a * h2) i hi
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hai)
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · obtain ⟨z, hz, hzi⟩ := hne i (mem_insert_self _ _)
      have := hsum z hz
      rw [sum_insert hj, sum_eq_zero fun k hk => by rw [hs k hk, zero_mul], add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hzi
    · exact hs i hi

/-- If `n` functionals restrict to linearly independent functionals on `Y.map T`, then
`n ≤ finrank F (Y.map T)`. -/
theorem le_finrank_map {Y : Submodule F V} [FiniteDimensional F Y] (T : End F V) {n : ℕ}
    (φ : Fin n → V →ₗ[F] L)
    (h : ∀ c : Fin n → L, (∀ z ∈ Y, ∑ i, c i * φ i (T z) = 0) → ∀ i, c i = 0) :
    n ≤ finrank F (Y.map T) := by
  have hli : LinearIndependent L fun i => φ i ∘ₗ (Y.map T).subtype := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine h c fun z hz => ?_
    have := congr($hc ⟨T z, z, hz, rfl⟩)
    simpa using this
  simpa [Module.finrank_linearMap_self] using hli.fintype_card_le_finrank

end LayerExclusion.AB
end
