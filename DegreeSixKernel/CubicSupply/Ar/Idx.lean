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
public import DegreeSixKernel.KernelCore.Defs
public import DegreeSixKernel.CubicSupply.Ar.Crit
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The index of `ℤ[u]` and its relation to the discriminants -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ar

open NumberField Module Finset Filter Polynomial

noncomputable section
/-- The cubic of the contract with coefficients `(A, B, C)`. -/
theorem poly_eq (R : Type) [CommRing R] (f : KernelCore.Cub) :
    f.poly R = cubicP (-(f.a : R)) f.b (-(f.c : R)) := by
  simp only [KernelCore.Cub.poly, cubicP, map_neg]; ring

theorem poly_eq_pol (f : KernelCore.Cub) : f.poly ℚ = pol (-f.a) f.b (-f.c) := by
  rw [poly_eq, pol]; push_cast; rfl

theorem aeval_poly {S : Type*} [CommRing S] (f : KernelCore.Cub) (x : S) :
    aeval x (f.poly ℤ) = cub ((-f.a : ℤ) : S) f.b ((-f.c : ℤ) : S) x := by
  rw [poly_eq, aeval_cubicP]; simp [cub]

variable {L : Type} [Field L] [NumberField L] {a b c : ℤ} {u : 𝓞 L}

/-- An embedding triple of any cubic field. -/
def Emb.any (h3 : finrank ℚ L = 3) : Emb L := Emb.ofFirst h3 (Classical.arbitrary _)

/-- The group `ℤ[u]`. -/
def ord (u : 𝓞 L) : AddSubgroup (𝓞 L) :=
  (Algebra.adjoin ℤ ({u} : Set (𝓞 L))).toSubmodule.toAddSubgroup

theorem idx_eq (u : 𝓞 L) : KernelCore.idx u = (ord u).index := rfl

theorem z3_mem (u : 𝓞 L) (i j k : ℤ) : z3 u i j k ∈ ord u := by
  change z3 u i j k ∈ Algebra.adjoin ℤ ({u} : Set (𝓞 L))
  have hu : u ∈ Algebra.adjoin ℤ ({u} : Set (𝓞 L)) := Algebra.self_mem_adjoin_singleton ℤ u
  exact add_mem (add_mem (intCast_mem _ i) (mul_mem (intCast_mem _ j) hu))
    (mul_mem (intCast_mem _ k) (pow_mem hu 2))

theorem exists_z3 (hu : cub (a : 𝓞 L) b c u = 0) {y : 𝓞 L} (hy : y ∈ ord u) :
    ∃ i j k : ℤ, y = z3 u i j k := by
  change y ∈ Algebra.adjoin ℤ ({u} : Set (𝓞 L)) at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]; exact ⟨0, 1, 0, by simp [z3, el]⟩
  | algebraMap r => exact ⟨r, 0, 0, by simp [z3, el]⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, j, k, rfl⟩ := hx; obtain ⟨i', j', k', rfl⟩ := hy
    exact ⟨i + i', j + j', k + k', by unfold z3 el; push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, j, k, rfl⟩ := hx; obtain ⟨i', j', k', rfl⟩ := hy
    refine ⟨i * i' - c * (j * k' + k * j') - c * (k * k' * (-a)),
      i * j' + j * i' - b * (j * k' + k * j') - c * (k * k') - b * (k * k' * (-a)),
      i * k' + j * j' + k * i' - a * (j * k' + k * j') - b * (k * k') - a * (k * k' * (-a)), ?_⟩
    unfold z3 el; unfold cub at hu; push_cast
    linear_combination ((j * k' + k * j' : 𝓞 L) + k * k' * (u - a)) * hu

/-- A prime dividing the index gives a witness. -/
theorem crit_of_dvd (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) {p : ℕ}
    (hp : p ∈ (ord u).index.primeFactors) : Def p a b c ∧ Emb.Wit p a b u := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have : Finite (𝓞 L ⧸ ord u) := Nat.finite_of_card_ne_zero (Nat.mem_primeFactors.1 hp).2.2
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ ord u) p
    (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine exists_crit E hno hu Fact.out y (exists_z3 hu ?_) fun i j k h => ?_
  · rw [← QuotientAddGroup.eq_zero_iff, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul, ← hx,
      addOrderOf_nsmul_eq_zero]
  · rw [h, (QuotientAddGroup.eq_zero_iff _).2 (z3_mem u i j k), addOrderOf_zero] at hx
    exact (Fact.out : p.Prime).one_lt.ne hx

/-! ### Bases and determinants -/

/-- An integral basis. -/
def Emb.bas (E : Emb L) : Basis (Fin 3) ℤ (𝓞 L) := (RingOfIntegers.basis L).reindex
  (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
    E.deg]))

/-- The embedding matrix of three elements. -/
def Emb.mat (E : Emb L) (w : Fin 3 → L) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => E.σ i (w j)

theorem Emb.det_mat (E : Emb L) (w : Fin 3 → L) : (E.mat w).det = E.dl (w 0) (w 1) (w 2) := by
  rw [Matrix.det_fin_three]; simp only [mat, dl, det3, Matrix.of_apply]; ring

/-- Gram matrices of trace forms. -/
theorem Emb.gram (E : Emb L) (w : Fin 3 → L) (s : L) :
    (E.mat w).transpose * Matrix.diagonal (fun i => E.σ i s) * E.mat w =
      Matrix.of fun i j => E.tr (s * (w i * w j)) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, mat, Matrix.of_apply, tr, map_mul]
  ring

theorem Emb.det_gram (E : Emb L) (w : Fin 3 → L) (s : L) :
    (Matrix.of fun i j => E.tr (s * (w i * w j))).det = E.nm s * (E.mat w).det ^ 2 := by
  rw [← gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Fin.prod_univ_three, nm]; ring

theorem det_intCast (G : Matrix (Fin 3) (Fin 3) ℤ) :
    (G.map (Int.cast : ℤ → ℂ)).det = ((G.det : ℤ) : ℂ) :=
  ((Int.castRingHom ℂ).map_det G).symm

theorem Emb.det_bas (E : Emb L) : (E.mat fun j => (E.bas j : L)).det ^ 2 = discr L := by
  have h := E.det_gram (fun j => (E.bas j : L)) 1
  rw [show E.nm 1 = 1 by simp [nm], one_mul] at h
  rw [← h, ← discr_eq_discr L E.bas, Algebra.discr_def, ← det_intCast]
  congr 1; ext i j
  simp only [Matrix.of_apply, one_mul, tr_eq, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  rw [← map_mul, ← Algebra.coe_trace_int]; simp

/-- The power basis of `ℤ[u]`. -/
def pw (u : 𝓞 L) : Fin 3 → 𝓞 L := ![1, u, u ^ 2]

theorem pw_comb (u : 𝓞 L) (g : Fin 3 → ℤ) : ∑ i, g i • pw u i = z3 u (g 0) (g 1) (g 2) := by
  simp [Fin.sum_univ_three, pw, z3, el]

theorem Emb.det_pw (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    (E.mat fun j => (pw u j : L)).det ^ 2 = (dsc a b c : ℤ) := by
  rw [det_mat, ← E.dl_pow hno (cub_coe hu)]; simp [pw]

/-- `disc f = [O_L : ℤ[u]]² disc L`. -/
theorem Emb.dsc_eq_idx (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    dsc a b c = ((ord u).index : ℤ) ^ 2 * discr L := by
  let v : Fin 3 → ord u := fun i => ⟨pw u i, by
    fin_cases i
    · simpa [pw, z3, el] using z3_mem u 1 0 0
    · simpa [pw, z3, el] using z3_mem u 0 1 0
    · simpa [pw, z3, el] using z3_mem u 0 0 1⟩
  have hv : ∀ g : Fin 3 → ℤ, ((∑ i, g i • v i : ord u) : 𝓞 L) = z3 u (g 0) (g 1) (g 2) :=
    fun g => by rw [← pw_comb]; simp [v]
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hv g
    rw [hg] at this
    obtain ⟨h0, h1, h2⟩ := el_inj' hno hu (i' := 0) (j' := 0) (k' := 0)
      (this.symm.trans (by simp [el]))
    fin_cases i <;> assumption
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨i, j, k, rfl⟩ := exists_z3 hu hy
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨![i, j, k], Subtype.ext (hv _)⟩
  let bN := Basis.mk hli hsp
  have hbN : (fun i => ((bN i : ord u) : 𝓞 L)) = pw u := by funext i; simp [bN, v]
  rw [AddSubgroup.index_eq_natAbs_det E.bas (ord u) bN]
  change _ = ((E.bas.det fun i => ((bN i : ord u) : 𝓞 L)).natAbs : ℤ) ^ 2 * _
  rw [hbN, Int.natCast_natAbs, sq_abs, Basis.det_apply]
  have hm : E.mat (fun j => (pw u j : L)) =
      E.mat (fun j => (E.bas j : L)) * (E.bas.toMatrix (pw u)).map (Int.cast : ℤ → ℂ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [mat, Matrix.of_apply, Matrix.map_apply, Basis.toMatrix_apply]
    conv_lhs => rw [← E.bas.sum_repr (pw u j)]
    simp [mul_comm]
  have := E.det_pw hno hu
  rw [hm, Matrix.det_mul, mul_pow, det_intCast, E.det_bas, mul_comm] at this
  exact_mod_cast this.symm

theorem Emb.abs_dsc (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    |dsc a b c| = ((ord u).index : ℤ) ^ 2 * |discr L| := by
  rw [E.dsc_eq_idx hno hu, abs_mul, abs_of_nonneg (sq_nonneg _)]

theorem Emb.idx_pos (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    0 < (ord u).index := by
  refine Nat.pos_of_ne_zero fun h => E.dsc_ne hno hu ?_
  rw [E.dsc_eq_idx hno hu, h]; simp

theorem Emb.isCC (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0)
    (hneg : dsc a b c < 0) : KernelCore.IsCC L := by
  refine ⟨E.deg, Nat.pos_of_ne_zero fun h => ?_⟩
  have hs := sign_discr L
  rw [h, pow_zero, Int.sign_eq_one_iff_pos] at hs
  rw [E.dsc_eq_idx hno hu] at hneg
  exact hneg.not_ge (mul_nonneg (sq_nonneg _) hs.le)

/-- `f'(u)`. -/
def der (a b : ℤ) (u : L) : L := 3 * u ^ 2 + 2 * a * u + b

theorem der_eq (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    aeval (u : L) (derivative (minpoly ℚ (u : L))) = der a b (u : L) := by
  rw [minpoly_eq hno (cub_coe hu)]
  simp [pol, cubicP, der]; ring

theorem Emb.nm_der (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) :
    E.nm (der a b (u : L)) = -((dsc a b c : ℤ) : ℂ) := by
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno (cub_coe hu)
  rw [cast_dsc, ha, hb, hc]; unfold tr md nm; rw [dsc_roots]
  simp only [nm, der, map_add, map_mul, map_pow, map_intCast, map_ofNat]
  rw [ha, hb]; unfold tr md; ring

/-- If `d O_L` is integral for `Tr(z z'/f'(u))`, then `|disc f| ≤ d⁶ |disc L|`. -/
theorem Emb.idx_le (E : Emb L) (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0) {d : ℕ}
    (hd : d ≠ 0) (h : KernelCore.SelfDual d u) : (ord u).index ≤ d ^ 3 := by
  have hint : ∀ i j, ∃ m : ℤ, E.tr ((d : L) ^ 2 / der a b (u : L) * ((E.bas i : L) * E.bas j)) = m :=
    fun i j => by
      obtain ⟨m, hm⟩ := (h (E.bas i)).2 (E.bas i).isIntegral_coe (E.bas j)
      refine ⟨m, ?_⟩
      rw [der_eq hno hu] at hm
      rw [tr_eq, show (d : L) ^ 2 / der a b (u : L) * ((E.bas i : L) * E.bas j) =
        (d : L) ^ 2 * E.bas i * E.bas j / der a b (u : L) by ring, hm]; simp
  choose G hG using hint
  have key := E.det_gram (fun j => (E.bas j : L)) ((d : L) ^ 2 / der a b (u : L))
  have hG' : (Matrix.of fun i j => E.tr ((d : L) ^ 2 / der a b (u : L) * ((E.bas i : L) * E.bas j))) =
      (Matrix.of G).map (Int.cast : ℤ → ℂ) := by ext i j; exact hG i j
  have hnm : E.nm ((d : L) ^ 2 / der a b (u : L)) = (d : ℂ) ^ 6 / E.nm (der a b (u : L)) := by
    simp only [nm, map_div₀, map_pow, map_natCast]; ring
  have hD : ((dsc a b c : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (E.dsc_ne hno hu)
  rw [hG', det_intCast, hnm, E.nm_der hno hu, E.det_bas] at key
  have key' : (Matrix.of G).det * -dsc a b c = (d : ℤ) ^ 6 * discr L := by
    have : ((Matrix.of G).det : ℂ) * -((dsc a b c : ℤ) : ℂ) = (d : ℂ) ^ 6 * discr L := by
      rw [key]; field_simp
    exact_mod_cast this
  have hL : 0 < |discr L| := abs_pos.2 (discr_ne_zero L)
  have hd0 : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have habs := congrArg abs key'
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (pow_pos hd0 6), E.abs_dsc hno hu] at habs
  have hG0 : (Matrix.of G).det ≠ 0 := fun h0 => by
    rw [h0] at key'; simp at key'
    rcases key' with h1 | h1
    · exact hd h1
    · exact discr_ne_zero L h1
  have hle : ((ord u).index : ℤ) ^ 2 * |discr L| ≤ ((d : ℤ) ^ 3) ^ 2 * |discr L| := by
    rw [← pow_mul, ← habs]
    exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hG0)
  have := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_mul_le_mul_right hle hL)
  exact_mod_cast this

end

end CubicSupply.Ar
end
