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

public import ThinPart.LieArith.GTor
public import ThinPart.LieArith.Different
public import ThinPart.LieArith.MatCount
public import ThinPart.LieArith.IntTrace

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # Degree and discriminant of the splitting field -/

open NumberField Real Polynomial

theorem sub_dvd_hank {R : Type} [CommRing R] {m : ℕ} (v w : Fin m → R) {a b : Fin m}
    (hab : a ≠ b) : v a - v b ∣ hank m fun k => ∑ i, w i * v i ^ k := by
  have : (Matrix.of fun i j : Fin m => ∑ l, w l * v l ^ ((i : ℕ) + j)) =
      (vandermonde v)ᵀ * diagonal w * vandermonde v := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ l, w l * v l ^ ((i : ℕ) + j) = ∑ l, _
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_diagonal]; simp; ring
  rw [hank, this, det_mul, det_mul, det_transpose, det_vandermonde]
  refine dvd_mul_of_dvd_right ?_ _
  rcases lt_or_gt_of_ne hab with h | h
  · rw [← neg_sub, neg_dvd]
    exact (dvd_prod_of_mem (fun j => v j - v a) (mem_Ioi.2 h)).trans
      (dvd_prod_of_mem (fun i => ∏ j ∈ Ioi i, (v j - v i)) (mem_univ a))
  · exact (dvd_prod_of_mem (fun j => v j - v b) (mem_Ioi.2 h)).trans
      (dvd_prod_of_mem (fun i => ∏ j ∈ Ioi i, (v j - v i)) (mem_univ b))

theorem isIntegral_of_eig {D : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L] {g : Mat D k}
    (hg : IsIntegral ℤ g) {v : Vec D L} {l : L} (hv : v ≠ 0)
    (hl : g.map (algebraMap k L) *ᵥ v = l • v) : IsIntegral ℤ l := by
  obtain ⟨p, hp, h0⟩ := hg
  let φ : Mat D k →ₐ[ℤ] Mat D L := (algebraMap k L).mapMatrix.toIntAlgHom
  have h1 : aeval (g.map (algebraMap k L)) p = 0 := by
    change aeval (φ g) p = 0
    rw [aeval_algHom_apply, show aeval g p = 0 from h0, map_zero]
  have hpow : ∀ n : ℕ, g.map (algebraMap k L) ^ n *ᵥ v = l ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hl, mulVec_smul, ih, smul_smul, pow_succ']
  have : aeval (g.map (algebraMap k L)) p *ᵥ v = aeval l p • v := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_mulVec, Finset.sum_smul]
    exact sum_congr rfl fun n _ => by rw [smul_mulVec, hpow, smul_assoc]
  rw [h1, zero_mulVec] at this
  exact ⟨p, hp, (smul_eq_zero.1 this.symm).resolve_right hv⟩

namespace GTor
variable {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k}
  {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc (SF g) g)

theorem π_injective : Function.Injective G.π := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have : (σ : SF g →ₐ[k] SF g) = AlgHom.id k _ := by
    refine AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet (SF g) g.charpoly)
      fun l hl => ?_
    have hl' : (g.map (algebraMap k (SF g))).charpoly.IsRoot l := by
      rw [charpoly_map, IsRoot, eval_map, ← aeval_def]; exact (mem_rootSet.1 hl).2
    rw [G.eq, RFr.coe_T] at hl'
    obtain ⟨a | i, rfl⟩ := G.R.exists_eq_of_isRoot hl'
    · simp
    · change σ (G.lam i) = G.lam i
      rw [← lam_π, hσ]; rfl
  exact AlgEquiv.ext fun x => DFunLike.congr_fun this x

theorem finrank_le : finrank k (SF g) ≤ G.S.m.factorial := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective _ G.π_injective

theorem isIntegral_lam (hg : IsIntegral ℤ g) (i : Fin G.S.m) : IsIntegral ℤ (G.lam i) :=
  isIntegral_of_eig hg (G.R.e_ne_zero i) (G.g_e i)

theorem trace_pow (n : ℕ) : algebraMap k (SF g) (g ^ n).trace =
    G.S.r + ∑ i, G.lam i ^ n := by
  rw [AddMonoidHom.map_trace (algebraMap k (SF g)), Matrix.map_pow, G.eq, RFr.coe_T,
    G.R.dg_pow, G.R.trace_dg]
  simp [lam]

/-- The relative discriminant is controlled by the Hankel determinant. -/
theorem log_relDisc_le_hgram (hr : 0 < G.S.r) (hg : IsIntegral ℤ g) (ht : ∀ n, IsIntegral ℤ (g ^ n).trace) :
    ∃ d : 𝓞 k, (d : k) = hgram (G.S.m + 1) g ∧ d ≠ 0 ∧
      log (relDisc k (SF g)) ≤ (finrank k (SF g)) ^ 2 * log (nm d) := by
  let s : ℕ → 𝓞 k := fun n => ⟨_, ht n⟩
  let d : 𝓞 k := hank (G.S.m + 1) s
  have hd : (d : k) = hgram (G.S.m + 1) g := map_hank (algebraMap (𝓞 k) k) _ s
  have hd0 : d ≠ 0 := fun h => (G.R.hgram_T_iff hr G.z).2 G.reg (by
    rw [← G.eq, ← map_hgram, ← hd, h]; simp)
  refine ⟨d, hd, hd0, ?_⟩
  let l : Fin G.S.m → 𝓞 (SF g) := fun i => ⟨G.lam i, G.isIntegral_lam hg i⟩
  let v : Fin (G.S.m + 1) → 𝓞 (SF g) := Fin.cons 1 l
  let w : Fin (G.S.m + 1) → 𝓞 (SF g) := Fin.cons (G.S.r : 𝓞 (SF g)) 1
  have hup : ∀ x : 𝓞 k, ((algebraMap (𝓞 k) (𝓞 (SF g)) x : 𝓞 (SF g)) : SF g) =
      algebraMap k (SF g) x := fun _ => rfl
  have hseq : (fun n => algebraMap (𝓞 k) (𝓞 (SF g)) (s n)) = fun n => ∑ i, w i * v i ^ n := by
    funext n
    apply RingOfIntegers.coe_injective
    change ((algebraMap (𝓞 k) (𝓞 (SF g)) (s n) : 𝓞 (SF g)) : SF g) =
      algebraMap (𝓞 (SF g)) (SF g) _
    rw [hup, map_sum, Fin.sum_univ_succ]
    change algebraMap k (SF g) (g ^ n).trace = _
    rw [G.trace_pow]
    simp only [v, w, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, map_mul, map_pow, map_one,
      map_natCast, one_pow, mul_one, one_mul]
    rfl
  have hmv : ∀ σ : Gal(SF g/k), ∃ i, σ ≠ 1 → G.π σ i ≠ i := fun σ => by
    by_cases h : σ = 1
    · obtain ⟨i, -⟩ : ∃ i : Fin G.S.m, True := by
        have := G.R.card_eq
        exact ⟨G.S.s ⟨0, hr⟩, trivial⟩
      exact ⟨i, fun h' => absurd h h'⟩
    · obtain ⟨i, hi⟩ : ∃ i, G.π σ i ≠ i := by
        by_contra! h'
        exact h (G.π_injective (by rw [map_one]; exact Equiv.ext h'))
      exact ⟨i, fun _ => hi⟩
  choose a ha using hmv
  have h0 : algebraMap (𝓞 k) (𝓞 (SF g)) d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hd0
  have := log_relDisc_le (a := fun σ => l (a σ)) h0 fun σ hσ => by
    have e : gact σ (l (a σ)) = l (G.π σ (a σ)) := RingOfIntegers.coe_injective (by
      change ((gact σ (l (a σ)) : 𝓞 (SF g)) : SF g) = G.lam _
      rw [coe_gact, lam_π]; rfl)
    rw [e, map_hank, hseq]
    exact sub_dvd_hank v w (a := (G.π σ (a σ)).succ) (b := (a σ).succ)
      (fun h => ha σ hσ (Fin.succ_injective _ h))
  rw [nm_algebraMap, log_pow] at this
  linarith

end GTor

end

end LieArith
