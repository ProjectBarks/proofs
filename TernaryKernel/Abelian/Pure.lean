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

public import TernaryKernel.Abelian.Aug
public import TernaryKernel.Layers.Graded

/-!
# Linear algebra for Lemma 15
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.AB

open Module Submodule Finset

noncomputable section

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ## Operators of finite order -/

/-- The sum over the powers of `U`. -/
def nrm (U : End F V) (p : ℕ) : End F V := ∑ i ∈ range p, U ^ i

theorem nrm_apply (U : End F V) (p : ℕ) (z : V) : nrm U p z = ∑ i ∈ range p, (U ^ i) z := by
  simp [nrm]

section
variable {U : End F V} {p : ℕ} {z : V}

theorem nrm_fixed (h : (U ^ p) z = z) : U (nrm U p z) = nrm U p z := by
  rw [nrm_apply]; exact orbitSum_fixed h

theorem pow_fixed (h : U z = z) (i : ℕ) : (U ^ i) z = z := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, End.mul_apply, h, ih]

theorem nrm_of_fixed (h : U z = z) : nrm U p z = (p : F) • z := by
  rw [nrm_apply, sum_congr rfl fun i _ => pow_fixed h i, sum_const, card_range,
    Nat.cast_smul_eq_nsmul]

theorem nrm_comm {S : End F V} (h : ∀ w, S (U w) = U (S w)) (w : V) :
    S (nrm U p w) = nrm U p (S w) := by
  have hc : Commute S U := LinearMap.ext h
  rw [nrm_apply, nrm_apply, map_sum]
  exact sum_congr rfl fun i _ => congr($((hc.pow_right i).eq) w)

theorem nrm_sub (h : (U ^ p) z = z) : nrm U p (U z - z) = 0 := by
  rw [map_sub, ← nrm_comm (S := U) (fun _ => rfl), nrm_fixed h, sub_self]

theorem nrm_nrm (h : (U ^ p) z = z) : nrm U p (nrm U p z) = (p : F) • nrm U p z :=
  nrm_of_fixed (nrm_fixed h)

/-- The complementary projection, up to the factor `p`. -/
def pur (U : End F V) (p : ℕ) (z : V) : V := (p : F) • z - nrm U p z

theorem nrm_pur (h : (U ^ p) z = z) : nrm U p (pur U p z) = 0 := by
  rw [pur, map_sub, map_smul, nrm_nrm h, sub_self]

theorem pur_ne_zero (h : (U ^ p) z = z) (hp : (p : F) ≠ 0) (hz : U z ≠ z) : pur U p z ≠ 0 := by
  intro h0
  have e := sub_eq_zero.1 h0
  apply hz
  apply smul_right_injective V hp
  change (p : F) • U z = (p : F) • z
  rw [← map_smul, e, nrm_fixed h]

theorem ne_of_nrm (h : nrm U p z = 0) (hp : (p : F) ≠ 0) (hz : z ≠ 0) : U z ≠ z := fun e => by
  rw [nrm_of_fixed e] at h
  exact hz ((smul_eq_zero.1 h).resolve_left hp)

/-- If `U^p` fixes `z` and the norm kills `z`, then `z` lies in every subspace containing the
displacements of the orbit of `z`. -/
theorem mem_of_nrm {M : Submodule F V} (h : nrm U p z = 0) (hp : (p : F) ≠ 0)
    (hM : ∀ i, (U ^ i) z - z ∈ M) : z ∈ M := by
  have : (p : F) • z = -∑ i ∈ range p, ((U ^ i) z - z) := by
    rw [sum_sub_distrib, ← nrm_apply, h, sum_const, card_range, Nat.cast_smul_eq_nsmul]; simp
  exact (M.smul_mem_iff hp).1 (this ▸ neg_mem (sum_mem fun i _ => hM i))

theorem pow_sub_mem_map {Y : Submodule F V} (hY : ∀ w ∈ Y, U w ∈ Y) (hz : z ∈ Y) (i : ℕ) :
    (U ^ i) z - z ∈ Y.map (U - 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : (U ^ i) z ∈ Y := by
      clear ih
      induction i with
      | zero => simpa
      | succ i ih => rw [pow_succ', End.mul_apply]; exact hY _ ih
    have : U ((U ^ i) z) - (U ^ i) z ∈ Y.map (U - 1) := ⟨_, hi, rfl⟩
    rw [pow_succ', End.mul_apply]
    simpa using add_mem this ih

theorem nrm_of_mem_map {Y : Submodule F V} (hY : ∀ w ∈ Y, (U ^ p) w = w)
    (hz : z ∈ Y.map (U - 1)) : nrm U p z = 0 := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact nrm_sub (hY w hw)

theorem mem_map_of_nrm {Y : Submodule F V} (hY : ∀ w ∈ Y, U w ∈ Y) (hz : z ∈ Y)
    (h : nrm U p z = 0) (hp : (p : F) ≠ 0) : z ∈ Y.map (U - 1) :=
  mem_of_nrm h hp (pow_sub_mem_map hY hz)

/-- The kernel of the norm does not depend on the generator. -/
theorem nrm_transfer {Y : Submodule F V} {U' : End F V} (hY : ∀ w ∈ Y, U w ∈ Y)
    (h' : ∀ w ∈ Y, (U' ^ p) w = w) {k : ℕ} (hk : ∀ w ∈ Y, U w = (U' ^ k) w)
    (hY' : ∀ w ∈ Y, U' w ∈ Y) (hz : z ∈ Y) (h : nrm U p z = 0) (hp : (p : F) ≠ 0) :
    nrm U' p z = 0 := by
  obtain ⟨w, hw, rfl⟩ := mem_map_of_nrm hY hz h hp
  refine nrm_of_mem_map h' ?_
  change U w - w ∈ _
  rw [hk w hw]
  exact pow_sub_mem_map hY' hw k

end

/-! ## Transfer of rank from the dual -/

variable {L : Type*} [Field L] [_root_.Algebra F L]

/-- The dual action by precomposition. -/
def pre {M : Type*} [AddCommGroup M] [Module F M] (t : End F M) : End L (M →ₗ[F] L) :=
  LinearMap.lcomp L L t

theorem pre_apply {M : Type*} [AddCommGroup M] [Module F M] (t : End F M) (φ : M →ₗ[F] L)
    (m : M) : pre t φ m = φ (t m) := rfl

theorem pre_pow {M : Type*} [AddCommGroup M] [Module F M] (t : End F M) (j : ℕ) :
    (pre t : End L (M →ₗ[F] L)) ^ j = pre (t ^ j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, ih, pow_succ']; rfl

/-- The operator `(c - 1)(s - 1)`. -/
def dd (c s : End F V) : End F V := (c - 1) * (s - 1)

theorem dd_apply (c s : End F V) (z : V) : dd c s z = c (s z) - c z - (s z - z) := by
  change c (s z - z) - (s z - z) = _; rw [map_sub]

/-- The rank of `(c - 1)(s - 1)` on the fixed vectors of `t` in `Y`. -/
def qRank (Y : Submodule F V) (t s c : End F V) : ℕ := finrank F ((Y ⊓ fixedBy t).map (dd c s))

/-- The rank of `(c - 1)(s - 1)` on the fixed vectors of `t` is at least the corresponding
rank on the dual. -/
theorem finrank_le_qRank {Y Zs : Submodule F V} [FiniteDimensional F Y] (hZ : Zs ≤ Y)
    {t s c : End F V} (ht : ∀ z ∈ Zs, t z ∈ Zs) (hs : ∀ z ∈ Zs, s z ∈ Zs)
    (hc' : ∀ z ∈ Zs, c z ∈ Zs) {r : ℕ}
    (hts : ∀ z ∈ Zs, s (t z) = t (s z)) (htc : ∀ z ∈ Zs, t (c (t z)) = c z)
    (hr : (r : F) ≠ 0) (htr : ∀ z ∈ Zs, (t ^ r) z = z) :
    finrank L (LinearMap.range (((pre (s.restrict hs) - 1) * (pre (c.restrict hc') - 1) :
      End L (Zs →ₗ[F] L)) ∘ₗ
      (LinearMap.ker (pre (t.restrict ht) - 1 : End L (Zs →ₗ[F] L))).subtype)) ≤
      qRank Y t s c := by
  have : FiniteDimensional F Zs := Submodule.finiteDimensional_of_le hZ
  set t' := t.restrict ht
  set s' := s.restrict hs
  set c' := c.restrict hc'
  have hpow : ∀ j (z : Zs), ((t' ^ j) z : V) = (t ^ j) z := fun j z => by
    rw [Module.End.pow_restrict]
    rfl
  have hfix : ∀ z : Zs, (t' ^ r) z = z := fun z => Subtype.ext (by rw [hpow, htr z z.2])
  have hc : ∀ z, s' (nrm t' r z) = nrm t' r (s' z) :=
    nrm_comm (U := t') (S := s') (fun w => Subtype.ext (hts w w.2))
  -- `c` inverts `t`
  have hinv : ∀ j z, (t' ^ j) (c' ((t' ^ j) z)) = c' z := fun j z => by
    induction j generalizing z with
    | zero => simp
    | succ j ih =>
      rw [show (t' ^ (j + 1)) z = t' ((t' ^ j) z) by rw [pow_succ']; rfl, pow_succ t',
        End.mul_apply,
        show t' (c' (t' ((t' ^ j) z))) = c' ((t' ^ j) z) from
          Subtype.ext (htc _ ((t' ^ j) z).2), ih]
  have hAv : ∀ z : Zs, (nrm t' r z : V) ∈ Y ⊓ fixedBy t := fun z =>
    ⟨hZ (nrm t' r z).2, mem_fixedBy.2 (congrArg Subtype.val (nrm_fixed (hfix z)))⟩
  let D : End F Zs := dd c' s' * nrm t' r
  let M := LinearMap.range D
  have hM : finrank F M ≤ qRank Y t s c := by
    rw [(Submodule.equivMapOfInjective _ Zs.injective_subtype M).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, hAv z, rfl⟩
  have hrL : (r : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]; exact (_root_.map_ne_zero _).mpr hr
  let R : (M →ₗ[F] L) →ₗ[L] (Zs →ₗ[F] L) := LinearMap.lcomp L L D.rangeRestrict
  have hle : LinearMap.range (((pre s' - 1) * (pre c' - 1) : End L (Zs →ₗ[F] L)) ∘ₗ
      (LinearMap.ker (pre t' - 1 : End L (Zs →ₗ[F] L))).subtype) ≤ LinearMap.range R := by
    rintro _ ⟨⟨φ, hφ⟩, rfl⟩
    have hφ' : pre t' φ = φ := sub_eq_zero.1 hφ
    have hφA : ∀ z, φ (nrm t' r z) = (r : L) * φ z := fun z => by
      have := congr($(nrm_of_fixed (p := r) hφ') z)
      rw [nrm_apply, LinearMap.sum_apply] at this
      simp only [nrm_apply, map_sum]
      simpa [pre_pow, pre_apply] using this
    have hφc : ∀ z, φ (c' (nrm t' r z)) = (r : L) * φ (c' z) := fun z => by
      have h1 : ∀ j, φ (c' ((t' ^ j) z)) = φ (c' z) := fun j => by
        have h2 : (pre t' : End L (Zs →ₗ[F] L)) ^ j = pre (t' ^ j) := pre_pow t' j
        have h3 := congrArg (fun ψ : Zs →ₗ[F] L => ψ (c' ((t' ^ j) z)))
          (pow_fixed (V := Zs →ₗ[F] L) (U := pre t') hφ' j)
        simp only [h2, pre_apply, hinv] at h3
        exact h3.symm
      simp only [nrm_apply, map_sum, h1, sum_const, card_range, nsmul_eq_mul]
    refine ⟨(r : L)⁻¹ • φ ∘ₗ M.subtype, LinearMap.ext fun z => ?_⟩
    change (r : L)⁻¹ * φ (dd c' s' (nrm t' r z)) = (φ (c' (s' z)) - φ (s' z)) - (φ (c' z) - φ z)
    rw [dd_apply]
    simp only [map_sub]
    rw [hc, hφc, hφc, hφA, hφA]
    field_simp; ring
  exact (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le R).trans
    ((Module.finrank_linearMap_self (R := F) (S := L) (M := M)).trans_le hM))

end

end LayerLib.AB
