/-
Original code: github.com/constantterm/gln, Apache License 2.0,
ForMathlib/NumberTheory/ClassFieldTheory/NormIndex/NormalBasisGroup.lean.
Copyright 2026 Brandon Barker (modifications).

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

/- Adapted from the code of github.com/constantterm/gln named above. Changes: the declarations
were moved to the namespace `ClassField`, a module docstring and a `module` header were added,
and the construction was reworked and shortened, several declarations were renamed or added, and
documentation was added. -/

public import Mathlib

/-! A Galois-stable congruence subgroup of `Lˣ` built from a normal basis, whose invariant
classes come from `Kˣ`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ClassField
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem exists_normalBasis_trace_eq_one : ∃ θ θ' : L, Algebra.trace K L θ' = 1 ∧
    ∀ l : L, l = ∑ τ : Gal(L/K), algebraMap K L (Algebra.trace K L (θ' * τ⁻¹ l)) * τ θ := by
  let b := IsGalois.normalBasis K L
  have hb : ∀ τ : Gal(L/K), b τ = τ (b 1) := fun τ => IsGalois.normalBasis_apply τ
  have hco : ∀ (τ : Gal(L/K)) (l : L), b.repr (τ⁻¹ l) 1 = b.repr l τ := by
    intro τ l
    have : (b.coord 1) ∘ₗ (τ⁻¹).toLinearMap = b.coord τ := by
      refine b.ext fun ρ => ?_
      have h1 : (τ⁻¹) (b ρ) = b (τ⁻¹ * ρ) := by rw [hb ρ, hb (τ⁻¹ * ρ)]; rfl
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, h1, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, inv_mul_eq_one, eq_comm]
    exact LinearMap.congr_fun this l
  set t := Algebra.trace K L (b 1) with ht
  have hsum : algebraMap K L t = ∑ τ, b τ := by
    rw [ht, trace_eq_sum_automorphisms]
    exact Finset.sum_congr rfl fun τ _ => (hb τ).symm
  have h1 : t * b.repr 1 1 = 1 := by
    have : b.repr (t • (1 : L)) 1 = 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, hsum, map_sum, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simpa using this
  have ht0 : t ≠ 0 := left_ne_zero_of_mul_eq_one h1
  obtain ⟨θ', hθ'⟩ := (LinearMap.BilinForm.toDual (Algebra.traceForm K L)
    (traceForm_nondegenerate K L)).surjective (t • b.coord 1)
  have hθ : ∀ l, Algebra.trace K L (θ' * l) = t * b.repr l 1 := by
    intro l
    have := LinearMap.congr_fun hθ' l
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply] at this
    simpa using this
  refine ⟨t⁻¹ • b 1, θ', by simpa [h1] using hθ 1, fun l => ?_⟩
  conv_lhs => rw [← b.sum_repr l]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hθ, hco, map_smul, ← hb, ← Algebra.smul_def, smul_smul]
  congr 1
  field_simp

/-- Elements whose coordinates in the normal basis lie in `S`. -/
def coordLattice (S : Subring L) (ε : L →ₗ[K] K) : AddSubgroup L where
  carrier := {l | ∀ τ : Gal(L/K), algebraMap K L (ε (τ l)) ∈ S}
  add_mem' := fun {a b} ha hb τ => by
    rw [map_add, map_add, map_add]; exact S.add_mem (ha τ) (hb τ)
  zero_mem' := fun τ => by simp
  neg_mem' := fun {a} ha τ => by
    rw [map_neg, map_neg, map_neg]; exact S.neg_mem (ha τ)

/-- Data for the congruence group `1 + c^6 Λ`, where `Λ` is the coordinate lattice. -/
structure NBData (S : Subring L) (ε : L →ₗ[K] K) (θ : L) (c : K) : Prop where
  stab : ∀ (τ : Gal(L/K)), ∀ s ∈ S, τ s ∈ S
  c0 : c ≠ 0
  cS : algebraMap K L c ∈ S
  inv : ∀ s ∈ S, ∃ w ∈ S, (1 + algebraMap K L c * s) * w = 1
  one : ε 1 = 1
  exp : ∀ l : L, l = ∑ τ : Gal(L/K), algebraMap K L (ε (τ⁻¹ l)) * τ θ
  cθ : algebraMap K L c * θ ∈ S
  cε : ∀ s ∈ S, algebraMap K L c * algebraMap K L (ε s) ∈ S

theorem apply_mem_coordLattice {S : Subring L} {ε : L →ₗ[K] K} {l : L}
    (hl : l ∈ coordLattice S ε) (ρ : Gal(L/K)) : ρ l ∈ coordLattice S ε :=
  fun τ => hl (τ * ρ)

theorem apply_alg_mul (ε : L →ₗ[K] K) (a : K) (l : L) :
    algebraMap K L (ε (algebraMap K L a * l)) = algebraMap K L a * algebraMap K L (ε l) := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]

namespace NBData

variable {S : Subring L} {ε : L →ₗ[K] K} {θ : L} {c : K} (h : NBData S ε θ c)
include h

theorem mul_mem_lat {s : L} (hs : s ∈ S) : algebraMap K L c * s ∈ coordLattice S ε := by
  intro τ
  rw [map_mul, AlgEquiv.commutes, apply_alg_mul]
  exact h.cε _ (h.stab τ s hs)

theorem mul_mem_of_lat {l : L} (hl : l ∈ coordLattice S ε) : algebraMap K L c * l ∈ S := by
  rw [h.exp l, Finset.mul_sum]
  refine S.sum_mem fun τ _ => ?_
  have := h.stab τ _ h.cθ
  rw [map_mul, AlgEquiv.commutes] at this
  rw [mul_left_comm]
  exact S.mul_mem (hl _) this

/-- The group `1 + c^6 Λ`. -/
def grp : Subgroup Lˣ where
  carrier := {x | ∃ l ∈ coordLattice S ε, (x : L) = 1 + algebraMap K L c ^ 6 * l}
  one_mem' := ⟨0, zero_mem _, by simp⟩
  mul_mem' := by
    rintro x y ⟨l, hl, hx⟩ ⟨m, hm, hy⟩
    refine ⟨l + m + algebraMap K L c * (algebraMap K L c ^ 3 *
      ((algebraMap K L c * l) * (algebraMap K L c * m))), ?_, ?_⟩
    · exact add_mem (add_mem hl hm) (h.mul_mem_lat (S.mul_mem (S.pow_mem h.cS _)
        (S.mul_mem (h.mul_mem_of_lat hl) (h.mul_mem_of_lat hm))))
    · rw [Units.val_mul, hx, hy]; ring
  inv_mem' := by
    rintro x ⟨l, hl, hx⟩
    obtain ⟨w, hw, hw1⟩ := h.inv (algebraMap K L c ^ 4 * (algebraMap K L c * l))
      (S.mul_mem (S.pow_mem h.cS _) (h.mul_mem_of_lat hl))
    refine ⟨-l + algebraMap K L c * (algebraMap K L c ^ 3 *
      ((algebraMap K L c * l) * (algebraMap K L c * l)) * w), ?_, ?_⟩
    · exact add_mem (neg_mem hl) (h.mul_mem_lat (S.mul_mem (S.mul_mem (S.pow_mem h.cS _)
        (S.mul_mem (h.mul_mem_of_lat hl) (h.mul_mem_of_lat hl))) hw))
    · rw [Units.val_inv_eq_inv_val]
      apply inv_eq_of_mul_eq_one_right
      rw [hx]
      linear_combination (algebraMap K L c ^ 6 * l) ^ 2 * hw1

theorem map_mem_grp (τ : Gal(L/K)) {x : Lˣ} (hx : x ∈ h.grp) :
    Units.map (τ : L →* L) x ∈ h.grp := by
  obtain ⟨l, hl, hx⟩ := hx
  refine ⟨τ l, apply_mem_coordLattice hl τ, ?_⟩
  simp [hx]

theorem exists_of_mem_grp {x : Lˣ} (hx : x ∈ h.grp) :
    ∃ s ∈ S, (x : L) = 1 + algebraMap K L c ^ 5 * s := by
  obtain ⟨l, hl, hx⟩ := hx
  exact ⟨_, h.mul_mem_of_lat hl, by rw [hx]; ring⟩

theorem mem_grp_of {x : Lˣ} {s : L} (hs : s ∈ S) (hx : (x : L) = 1 + algebraMap K L c ^ 7 * s) :
    x ∈ h.grp :=
  ⟨_, h.mul_mem_lat hs, by rw [hx]; ring⟩

theorem sum_conj_eq_one : ∑ τ : Gal(L/K), τ θ = 1 := by
  have := h.exp 1
  simpa [h.one] using this.symm

theorem step1 (x : L) (hx0 : x ≠ 0)
    (hx : ∀ τ : Gal(L/K), ∃ l ∈ coordLattice S ε, τ x = x * (1 + algebraMap K L c ^ 6 * l)) :
    ∃ z : K, z ≠ 0 ∧ ∃ s ∈ S, x = algebraMap K L z * (1 + algebraMap K L c ^ 4 * s) := by
  choose l hl hx using hx
  set s : L := ∑ τ : Gal(L/K), (algebraMap K L c * τ θ) * (algebraMap K L c * l τ) with hs
  have hsS : s ∈ S := S.sum_mem fun τ _ => S.mul_mem
    (by simpa using h.stab τ _ h.cθ) (h.mul_mem_of_lat (hl τ))
  have hz : algebraMap K L (Algebra.trace K L (θ * x)) = x * (1 + algebraMap K L c ^ 4 * s) := by
    rw [trace_eq_sum_automorphisms, hs, ← h.sum_conj_eq_one, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, hx τ]; ring
  obtain ⟨w, hw, hw1⟩ := h.inv (algebraMap K L c ^ 3 * s) (S.mul_mem (S.pow_mem h.cS _) hsS)
  refine ⟨Algebra.trace K L (θ * x), fun h0 => ?_, -(s * w), S.neg_mem (S.mul_mem hsS hw), ?_⟩
  · rw [h0, map_zero] at hz
    apply hx0
    linear_combination (-w) * hz - x * hw1
  · rw [hz]
    linear_combination (x * algebraMap K L c ^ 4 * s) * hw1

theorem step2 (x s : L) (hs : s ∈ S) (hxs : x = 1 + algebraMap K L c ^ 4 * s)
    (hx : ∀ τ : Gal(L/K), ∃ l ∈ coordLattice S ε, τ x = x * (1 + algebraMap K L c ^ 6 * l)) :
    ∃ z : K, z ≠ 0 ∧ ∃ l ∈ coordLattice S ε,
      x = algebraMap K L z * (1 + algebraMap K L c ^ 6 * l) := by
  have hz : algebraMap K L (ε x) = 1 + algebraMap K L c ^ 4 * algebraMap K L (ε s) := by
    have := apply_alg_mul ε (c ^ 4) s
    rw [map_pow] at this
    rw [hxs, map_add, map_add, h.one, map_one, this]
  obtain ⟨w, hw, hw1⟩ := h.inv (algebraMap K L c ^ 2 * (algebraMap K L c * algebraMap K L (ε s)))
    (S.mul_mem (S.pow_mem h.cS _) (h.cε s hs))
  have hzw : algebraMap K L (ε x) * w = 1 := by rw [hz]; linear_combination hw1
  have hz0 : algebraMap K L (ε x) ≠ 0 := left_ne_zero_of_mul_eq_one hzw
  have hz0' : ε x ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero])
  have hwz : w = algebraMap K L (ε x)⁻¹ := by
    rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right hzw
  have hc0 : c ^ 6 ≠ 0 := pow_ne_zero _ h.c0
  refine ⟨ε x, hz0', (c ^ 6)⁻¹ • ((ε x)⁻¹ • x - 1), fun τ => ?_, ?_⟩
  · obtain ⟨l, hl, hτ⟩ := hx τ
    set ν : L := l + algebraMap K L c * (algebraMap K L c ^ 2 * s * (algebraMap K L c * l))
      with hν
    have hνL : ν ∈ coordLattice S ε := add_mem hl (h.mul_mem_lat (S.mul_mem (S.mul_mem
      (S.pow_mem h.cS _) hs) (h.mul_mem_of_lat hl)))
    have h1 : τ x = x + (c ^ 6) • ν := by
      rw [Algebra.smul_def, map_pow, hτ, hν, hxs]; ring
    have h2 : ε (τ ((c ^ 6)⁻¹ • ((ε x)⁻¹ • x - 1))) = (ε x)⁻¹ * ε ν := by
      simp only [map_smul, map_sub, map_one, h1, map_add, h.one, smul_eq_mul]
      rw [mul_add, add_sub_right_comm, inv_mul_cancel₀ hz0', sub_self, zero_add, mul_left_comm,
        inv_mul_cancel_left₀ hc0]
    rw [h2, map_mul, ← hwz]
    exact S.mul_mem hw (hνL 1)
  · rw [← map_pow, Algebra.smul_def, Algebra.smul_def, map_inv₀, map_inv₀]
    have : algebraMap K L (c ^ 6) ≠ 0 := by simpa using hc0
    field_simp
    ring

theorem exists_div_mem_grp (x : Lˣ)
    (hx : ∀ τ : Gal(L/K), Units.map (τ : L →* L) x / x ∈ h.grp) :
    ∃ z : Kˣ, x / Units.map (algebraMap K L : K →* L) z ∈ h.grp := by
  have hx' : ∀ τ : Gal(L/K), ∃ l ∈ coordLattice S ε,
      τ (x : L) = x * (1 + algebraMap K L c ^ 6 * l) := by
    intro τ
    obtain ⟨l, hl, h1⟩ := hx τ
    refine ⟨l, hl, ?_⟩
    rw [← h1]
    simp [mul_div_cancel₀]
  obtain ⟨z, hz, s, hs, h1⟩ := h.step1 x x.ne_zero hx'
  have hzL : algebraMap K L z ≠ 0 := by simpa using hz
  obtain ⟨z', hz', l, hl, h2⟩ := h.step2 _ s hs rfl (fun τ => by
    obtain ⟨l, hl, h3⟩ := hx' τ
    refine ⟨l, hl, ?_⟩
    rw [h1, map_mul, AlgEquiv.commutes, mul_assoc (algebraMap K L z)] at h3
    exact mul_left_cancel₀ hzL h3)
  have hzL' : algebraMap K L z' ≠ 0 := by simpa using hz'
  refine ⟨Units.mk0 (z * z') (mul_ne_zero hz hz'), l, hl, ?_⟩
  rw [Units.val_div_eq_div_val, h1, h2]
  simp only [Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, map_mul]
  field_simp

end NBData

theorem map_div_mem_of_generator {A : Subgroup Lˣ} (σ : Gal(L/K))
    (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (hA : ∀ x ∈ A, Units.map (σ : L →* L) x ∈ A) (x : Lˣ)
    (hx : Units.map (σ : L →* L) x / x ∈ A) (τ : Gal(L/K)) :
    Units.map (τ : L →* L) x / x ∈ A := by
  obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  induction n with
  | zero =>
    have : Units.map ((σ ^ 0 : Gal(L/K)) : L →* L) x = x := by ext; simp
    simp only [this, div_self']
    exact A.one_mem
  | succ n ih =>
    have : Units.map ((σ ^ (n + 1) : Gal(L/K)) : L →* L) x / x =
        Units.map (σ : L →* L) (Units.map ((σ ^ n : Gal(L/K)) : L →* L) x / x) *
          (Units.map (σ : L →* L) x / x) := by
      rw [map_div, div_mul_div_cancel]
      congr 1
      ext
      simp [pow_succ']
    simp only [this]
    exact A.mul_mem (hA _ ih) hx

end ClassField
end
