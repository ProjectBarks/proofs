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

public import Fried.Pankau.Graph
public import Fried.Pankau.Cheb
public import Fried.Pankau.Spec

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000

namespace Fried.Pankau

open Finset Matrix Filter Polynomial
set_option linter.style.openClassical false
open scoped Classical

lemma four_squares {d : ℚ} (hd : 0 ≤ d) : ∃ h : Fin 4 → ℚ, ∑ s, h s ^ 2 = d := by
  obtain ⟨a, b, c, e, hs⟩ := Nat.sum_four_squares (d.num.toNat * d.den)
  have hden : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_nz
  have hn : ((d.num.toNat : ℕ) : ℚ) = d * d.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hd)
  have hs' : (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = d * d.den * d.den := by
    rw [← hn]; exact_mod_cast hs
  refine ⟨![a / d.den, b / d.den, c / d.den, e / d.den], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  field_simp
  linear_combination hs'

/-- `q` is an integer. -/
def IsZ (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

lemma IsZ.add {p q : ℚ} (hp : IsZ p) (hq : IsZ q) : IsZ (p + q) := by
  obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq; exact ⟨a + b, by push_cast; rfl⟩
lemma IsZ.mul {p q : ℚ} (hp : IsZ p) (hq : IsZ q) : IsZ (p * q) := by
  obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq; exact ⟨a * b, by push_cast; rfl⟩
lemma isZ_int (z : ℤ) : IsZ z := ⟨z, rfl⟩
lemma IsZ.sum {ι : Type*} (s : Finset ι) {f : ι → ℚ} (h : ∀ i ∈ s, IsZ (f i)) : IsZ (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsZ (fun _ _ => IsZ.add) ⟨0, by simp⟩ h

lemma common_den {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, IsZ (D * f i) := by
  refine ⟨∏ i, (f i).den, prod_pos fun i _ => (f i).den_pos, fun i => ?_⟩
  obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
  refine ⟨m * (f i).num, ?_⟩
  rw [hm]; push_cast
  rw [← Rat.mul_den_eq_num]; ring

lemma isZ_aeval {K : Type*} [Field K] [Algebra ℚ K] (x : K) {f : ℤ[X]} (hf : f.Monic)
    (hfx : aeval x f = 0) (L : K →ₗ[ℚ] ℚ) (D : ℚ)
    (hD : ∀ j : Fin f.natDegree, IsZ (D * L (x ^ (j : ℕ)))) (g : ℤ[X]) :
    IsZ (D * L (aeval x g)) := by
  rw [← aeval_modByMonic_eq_self_of_root hfx]
  have hlt : (g %ₘ f).natDegree < f.natDegree ∨ g %ₘ f = 0 := by
    by_cases h1 : f = 1
    · right; simp [h1]
    · exact Or.inl (natDegree_modByMonic_lt g hf h1)
  generalize g %ₘ f = p at hlt
  rcases hlt with hlt | rfl
  · rw [aeval_eq_sum_range' hlt, map_sum, mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine IsZ.sum _ fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul, mul_left_comm]
    exact (isZ_int _).mul (hD j)
  · exact ⟨0, by simp⟩

section
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

lemma trace_re (hre : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0) (y : K) :
    ((Algebra.trace ℚ K y : ℚ) : ℝ) = ∑ σ : K →ₐ[ℚ] ℂ, (σ y).re := by
  have := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := y))
  simpa using this

lemma re_mul {z w : ℂ} (hz : z.im = 0) : (z * w).re = z.re * w.re := by simp [hz]

lemma re_cheb {z : ℂ} (hz : z.im = 0) (k : ℕ) : (cheb z k).re = cheb z.re k := by
  have : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz])
  conv_lhs => rw [← this]
  rw [← Complex.ofRealHom_eq_coe, ← map_cheb]; rfl

/-- An orthonormal frame in which multiplication in `K` is rational. -/
lemma exists_frame (hre : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0) :
    ∃ (W : Type) (_ : Fintype W) (u : (K →ₐ[ℚ] ℂ) → W → ℝ) (Q : K →ₗ[ℚ] Matrix W W ℚ),
      Ortho u ∧ ∀ c a b, ((Q c a b : ℚ) : ℝ) = ∑ σ, (σ c).re * u σ a * u σ b := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := Algebra.traceForm ℚ K) ⟨fun x y => by simp [mul_comm]⟩
  let n := Module.finrank ℚ K
  let d : Fin n → ℚ := fun i => Algebra.trace ℚ K (b i * b i)
  have hG : ∀ i j, ∑ σ : K →ₐ[ℚ] ℂ, (σ (b i)).re * (σ (b j)).re = if i = j then (d i : ℝ) else 0 := by
    intro i j
    have := trace_re hre (b i * b j)
    simp only [map_mul, re_mul (hre _ _)] at this
    rw [← this]
    split_ifs with h
    · subst h; rfl
    · have := hb h
      simp only [Algebra.traceForm_apply] at this
      simp [this]
  have hd : ∀ i, 0 < d i := by
    intro i
    have h0 : (0 : ℝ) ≤ d i := by
      have := hG i i; rw [if_pos rfl] at this; rw [← this]
      exact sum_nonneg fun _ _ => mul_self_nonneg _
    refine lt_of_le_of_ne (by exact_mod_cast h0) fun e => ?_
    apply b.ne_zero i
    refine (traceForm_nondegenerate ℚ K).1 _ fun y => ?_
    have : (Algebra.traceForm ℚ K (b i)) = 0 := b.ext fun j => by
      rw [LinearMap.zero_apply, Algebra.traceForm_apply]
      by_cases h : i = j
      · subst h; exact e.symm
      · exact hb h
    rw [this]; rfl
  have hd' : ∀ i, (d i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hd i).ne'
  choose h hh using fun i => four_squares (hd i).le
  let w : Fin n × Fin 4 → ℚ := fun a => h a.1 a.2 / d a.1
  let u : (K →ₐ[ℚ] ℂ) → Fin n × Fin 4 → ℝ := fun σ a => (w a : ℝ) * (σ (b a.1)).re
  refine ⟨Fin n × Fin 4, inferInstance, u,
    { toFun := fun c => Matrix.of fun a a' => w a * w a' * Algebra.trace ℚ K (c * b a.1 * b a'.1)
      map_add' := fun c c' => by ext; simp [add_mul, mul_add]
      map_smul' := fun r c => by ext; simp; ring }, ?_, ?_⟩
  · let E : Matrix (K →ₐ[ℚ] ℂ) (Fin n) ℝ := Matrix.of fun σ i => (σ (b i)).re
    let F : Matrix (K →ₐ[ℚ] ℂ) (Fin n) ℝ := Matrix.of fun σ i => (σ (b i)).re / d i
    have h1 : Eᵀ * F = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [E, F, transpose_apply, of_apply, mul_div_assoc', ← sum_div, hG, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact div_self (hd' i)
      · simp
    have h2 : F * Eᵀ = 1 :=
      (mul_eq_one_comm_of_card_eq _ _ _ (by simp [n, AlgHom.card])).1 h1
    intro σ τ
    rw [show (if σ = τ then (1 : ℝ) else 0) = (F * Eᵀ) σ τ by rw [h2, Matrix.one_apply],
      Matrix.mul_apply, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ s, (h i s : ℝ) ^ 2 = d i := by exact_mod_cast hh i
    calc ∑ s, u σ (i, s) * u τ (i, s)
        = (∑ s, (h i s : ℝ) ^ 2) * ((σ (b i)).re * (τ (b i)).re / (d i) ^ 2) := by
          rw [sum_mul]; refine sum_congr rfl fun s _ => ?_
          simp only [u, w]; push_cast; ring
      _ = _ := by rw [this]; simp only [E, F, transpose_apply, of_apply]; field_simp [hd' i]
  · intro c a a'
    simp only [LinearMap.coe_mk, AddHom.coe_mk, of_apply]
    push_cast
    rw [trace_re hre, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [u, map_mul, Complex.mul_re, hre, mul_zero, zero_mul, sub_zero]
    ring

lemma toR_refl {W : Type} [Fintype W] [DecidableEq W] (w : W → ℚ) :
    (refl w).map (Rat.castHom ℝ) = refl fun a => (w a : ℝ) := by
  ext a b
  simp only [refl, map_apply, of_apply, dotProduct, Rat.coe_castHom]
  split_ifs <;> push_cast <;> rfl

/-- The main construction over an abstract totally real field. -/
theorem realize_of_field (hre : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0) (x : K)
    (hx : IsIntegral ℤ x) (o : K →ₐ[ℚ] ℂ) {μ ρ : ℝ} (hρ : 1 ≤ ρ) (hμ : ρ < μ)
    (ho : (o x).re = μ + μ⁻¹)
    (hc : ∀ σ : K →ₐ[ℚ] ℂ, σ ≠ o → ∀ k, |cheb (σ x).re k| ≤ 2 * ρ ^ k) :
    ∃ k : ℕ, 1 ≤ k ∧ ThurstonRealizes ((μ ^ k) ^ 2) := by
  obtain ⟨W, _, u, Q, hu, hQ⟩ := exists_frame hre
  have hμ1 : 1 < μ := by linarith
  have hμ0 : μ ≠ 0 := by positivity
  obtain ⟨w, hw⟩ := exists_refl (v := u o) (by simpa using hu o o)
  let R := refl w
  let u' : (K →ₐ[ℚ] ℂ) → W → ℝ := fun σ => refl (fun a => (w a : ℝ)) *ᵥ u σ
  have hu' : Ortho u' := fun i j => by simp only [u', refl_dot]; exact hu i j
  let Q' : K →ₗ[ℚ] Matrix W W ℚ :=
    { toFun := fun c => R * Q c * R
      map_add' := fun c c' => by simp [mul_add, add_mul]
      map_smul' := fun r c => by simp }
  let f := minpoly ℤ x
  have hf : f.Monic := minpoly.monic hx
  have hfx : aeval x f = 0 := minpoly.aeval ℤ x
  obtain ⟨D, hD0, hD⟩ := common_den fun t : Fin f.natDegree × W × W => Q' (x ^ (t.1 : ℕ)) t.2.1 t.2.2
  obtain ⟨k0, hk0, hper⟩ := cheb_periodic hf D hD0
  let c : (K →ₐ[ℚ] ℂ) → ℕ → ℝ := fun σ k => cheb (σ x).re k
  let c0 : ℕ → ℝ := fun k => ((cheb (0 : ℤ) k : ℤ) : ℝ)
  have hco : ∀ k, c o k = μ ^ k + (μ ^ k)⁻¹ := fun k => by
    simp only [c, ho, cheb_add_inv hμ0, inv_pow]
  have hev := eventually_pos_specMat u' o hw c0 c hρ hμ cheb_at_zero_bound
    (fun k => by rw [hco]; exact le_add_of_nonneg_right (by positivity)) hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨g, hg⟩ := hper (N + 1)
  set k := k0 * (N + 1) with hk
  have hkN : N ≤ k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := Nat.mul_pos hk0 (Nat.succ_pos _)
  have hpos := hN k hkN
  let z0 : ℤ := cheb (0 : ℤ) k
  let S : Matrix W W ℚ := (z0 : ℚ) • (1 : Matrix W W ℚ) + Q' (cheb x k - z0)
  have hdiff : cheb x k - z0 = (D : ℚ) • aeval x g := by
    have := map_dvd (aeval x) hg
    rw [hfx, zero_dvd_iff] at this
    rw [map_sub, map_sub, map_mul, map_cheb, aeval_X, aeval_C, aeval_C, sub_eq_zero] at this
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; simpa [z0] using this
  have hSint : ∀ a b, IsZ (S a b) := by
    intro a b
    simp only [S, hdiff, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    refine IsZ.add ((isZ_int z0).mul ?_) ?_
    · split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
    · exact isZ_aeval x hf hfx ((Matrix.entryLinearMap ℚ ℚ a b).comp Q') D
        (fun j => hD (j, a, b)) g
  have hS : S.map (Rat.castHom ℝ) = specMat u' (c0 k) fun σ => c σ k := by
    simp only [u']
    rw [← refl_conj, ← toR_refl]
    have hsq : R * R = 1 := by
      apply Matrix.map_injective (Rat.cast_injective (α := ℝ))
      change (R * R).map (Rat.castHom ℝ) = (1 : Matrix W W ℚ).map (Rat.castHom ℝ)
      rw [Matrix.map_mul, toR_refl, Matrix.map_one _ (map_zero _) (map_one _)]
      have := refl_conj (I := Empty) (fun a => (w a : ℝ)) (fun e => e.elim) 1 (fun e => e.elim)
      have e1 : ∀ u : Empty → W → ℝ, specMat u 1 (fun e => e.elim) = 1 := fun u => by
        ext a b; simp [specMat, Matrix.one_apply]
      rwa [e1, e1, mul_one] at this
    have hQ0 : ((z0 : ℚ) • (1 : Matrix W W ℚ) + Q (cheb x k - z0)).map (Rat.castHom ℝ) =
        specMat u (c0 k) fun σ => c σ k := by
      ext a b
      simp only [specMat, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Rat.coe_castHom]
      push_cast
      rw [hQ]
      congr 1
      · split_ifs <;> simp [c0, z0]
      · refine sum_congr rfl fun σ _ => ?_
        rw [map_sub, map_cheb, map_intCast, Complex.sub_re, re_cheb (hre σ x)]
        simp [c, c0, z0]
    rw [← hQ0, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    change _ = R * _ * R
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hsq]
    rfl
  have hSa : ∀ a b, ((S a b : ℚ) : ℝ) = specMat u' (c0 k) (fun σ => c σ k) a b := fun a b => by
    rw [← hS]; rfl
  have hnat : ∀ a b, ∃ m : ℕ, (m : ℝ) = specMat u' (c0 k) (fun σ => c σ k) a b := by
    intro a b
    obtain ⟨z, hz⟩ := hSint a b
    have e : (z : ℝ) = specMat u' (c0 k) (fun σ => c σ k) a b := by rw [← hSa, ← hz]; simp
    have : (0 : ℝ) ≤ z := by rw [e]; linarith [hpos a b]
    refine ⟨z.toNat, ?_⟩
    rw [← e]; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast this)
  choose M hM using hnat
  have hne : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hu' o o
    simp [dotProduct] at this
  obtain ⟨a0⟩ := id hne
  have ha0 : u' o a0 ≠ 0 := fun e => by have := hw a0 a0; change 0 < u' o a0 * u' o a0 at this; simp [e] at this
  refine ⟨k, hk1, realize_of_matrix (Matrix.of M) (fun a b => ?_) (fun a b => ?_)
    (fun a => u' o a0 * u' o a) (hw a0) (one_lt_pow₀ hμ1 (by omega)) fun a => ?_⟩
  · have : (M a b : ℝ) = M b a := by
      rw [hM, hM]; simp only [specMat, of_apply, eq_comm (a := a)]
      congr 1; exact sum_congr rfl fun _ _ => by ring
    exact_mod_cast this
  · have := hpos a b; rw [← hM] at this; exact_mod_cast this
  · simp only [of_apply, hM]
    rw [← hco]
    calc ∑ b, specMat u' (c0 k) (fun σ => c σ k) a b * (u' o a0 * u' o b)
        = u' o a0 * ∑ b, specMat u' (c0 k) (fun σ => c σ k) a b * u' o b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [specMat_mulVec hu']; ring

end

end Fried.Pankau
