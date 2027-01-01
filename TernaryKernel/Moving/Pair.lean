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

public import TernaryKernel.Moving.Apx
public import TernaryKernel.Moving.Irr
public import TernaryKernel.Moving.Reduce

/-! # Commuting pairs -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel CoreLib OrbitLib
open Classical
open scoped Matrix

variable {Z : Setup} {v : Place}

/-- The signs of the half-turn fixing the `i`-th basis vector. -/
def sg (i j : Fin 3) : Z.K := if j = i then 1 else -1

theorem sg_mul (i j : Fin 3) : sg (Z := Z) i j * sg i j = 1 := by
  unfold sg; split_ifs <;> simp

/-- The half-turn fixing the `i`-th basis vector. -/
def turn (i : Fin 3) : Z.G := mkSU (Matrix.diagonal (sg i))
  (by fin_cases i <;> simp [Matrix.det_diagonal, Fin.prod_univ_three, sg]) (by
    have : (Matrix.diagonal (sg (Z := Z) i)).map cjQ = Matrix.diagonal (sg i) := by
      rw [Matrix.diagonal_map (map_zero _)]; congr 1; funext j; unfold sg; split_ifs <;> simp
    rw [this, Matrix.diagonal_transpose, gram, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext j; rw [mul_right_comm, sg_mul, one_mul])

theorem loc_inj (v : Place) : Function.Injective (Z.loc v) := (Z.loc v).injective

namespace Tor

variable (T : Tor Z)

theorem not_mem_center (hv : v ≠ Z.p) {y : T.Lˣ} (hy : ¬ Sc Z.K (T.phi y)) :
    Z.toLoc v (T.el y) ∉ Subgroup.center (Z.Gv v) := by
  intro hc
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, i ≠ j ∧ T.ψ (T.phi y) i j ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, b, c, he⟩ := exists_q3_of_not_sc T.rank hy T.t
    have h0 : ∀ k, k ≠ 0 → T.ψ T.t k 0 = 0 := fun k hk ↦ by
      rw [he, map_q3]
      fin_cases k
      · exact absurd rfl hk
      · simp [q3, sq, Matrix.mul_apply, Fin.sum_univ_three, h 1 0, h 1 2, h 2 0]
      · simp [q3, sq, Matrix.mul_apply, Fin.sum_univ_three, h 2 0, h 2 1, h 1 0]
    set z := T.t - algebraMap Z.K T.L (T.ψ T.t 0 0)
    by_cases hz : z = 0
    · exact T.not_sc_t ⟨_, (sub_eq_zero.1 hz).symm⟩
    refine T.N_ne hz ((Matrix.exists_mulVec_eq_zero_iff (M := T.ψ z)).1 ⟨Pi.single 0 1,
      fun e ↦ one_ne_zero (α := Z.K) (by simpa using congrFun e 0), ?_⟩)
    ext k : 1
    rw [Matrix.mulVec_single_one]
    simp only [z, Matrix.col_apply, map_sub, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.sub_apply, Matrix.diagonal_apply, Pi.zero_apply]
    split_ifs with hk
    · subst hk; exact sub_self _
    · rw [h0 k hk, sub_zero]
  have h := Subgroup.mem_center_iff.1 hc (Z.toLoc v (turn i))
  rw [← map_mul, ← map_mul] at h
  have h' := congrArg Z.lval h
  rw [lval_toLoc hv, lval_toLoc hv] at h'
  have h'' := congrFun (congrFun (Matrix.map_injective (loc_inj v) h') i) j
  change (Matrix.diagonal (sg i) * T.ψ (T.phi y) : M3 Z.K) i j =
    (T.ψ (T.phi y) * Matrix.diagonal (sg i) : M3 Z.K) i j at h''
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, sg, hij.symm] at h''
  exact hne (by linear_combination h'' / 2)

/-- An element `y` with `phi y` nonscalar and deep at `v`. -/
theorem exists_deep (hv : v ≠ Z.p) (m : ℕ) :
    ∃ y : T.Lˣ, ¬ Sc Z.K (T.phi y) ∧ Z.toLoc v (T.el y) ∈ Ksub v Z m := by
  obtain ⟨m₁, h₁⟩ := ev_phi (Z := Z) (v := v) (Cn.id' (x₀ := 1)) (by simp) m
  obtain ⟨k, hk⟩ := (depG Z v).bd (T.ψ T.x)
  set a : ℚ := (v.prime : ℚ) ^ (m₁ + k)
  have ha : a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (prime_prime v).ne_zero)
  have hinj : Function.Injective fun i : ℕ ↦ (i : ℚ) * a :=
    (mul_left_injective₀ ha).comp Nat.cast_injective
  obtain ⟨i, hi⟩ := (T.finite_sc_phi.preimage hinj.injOn).infinite_compl.nonempty
  have hd : GD v m₁ (sc ((i : ℚ) * a) (T.ψ T.x)) := by
    have h2 := (gd_sc_iff (v := v) (k := (m₁ + k : ℕ)) (n := -k) (q := a) (by
      simp only [a]; rw [Rat.cast_pow, Rat.cast_natCast, ← zpow_natCast, valued_pow_prime])).2 hk
    rw [show ((m₁ + k : ℕ) : ℤ) + -(k : ℤ) = m₁ by push_cast; ring] at h2
    have h3 : KD v 0 ((i : ℚ) : Z.K) := by
      rw [Rat.cast_natCast, KD, map_natCast]; exact qdp_natCast i
    have h4 := GD.smul h3 h2
    rwa [zero_add, show ((i : ℚ) : Z.K) • sc a (T.ψ T.x) = _ from sc_sc _ _ _] at h4
  have e : T.ψ (1 + (((i : ℚ) * a : ℚ) : Z.K) • T.x) = 1 + sc ((i : ℚ) * a) (T.ψ T.x) := by
    rw [map_add, map_one, map_smul, sc]
  obtain ⟨hdet, hnear⟩ := h₁ (T.ψ (1 + (((i : ℚ) * a : ℚ) : Z.K) • T.x)) (by
    change GD v m₁ (_ - 1); rw [e, add_sub_cancel_left]; exact hd)
  have hy : (1 + (((i : ℚ) * a : ℚ) : Z.K) • T.x) ≠ 0 := fun h ↦ hdet (by rw [h, map_zero]; simp)
  refine ⟨Units.mk0 _ hy, hi, (mem_Ksub_toLoc hv).2 ?_⟩
  rwa [phiM_one, ← T.ψ_phi hy] at hnear

end Tor

/-- Approximation near a point of `Γ`. -/
def Apx (m₀ : ℕ) (R : Z.G → Prop) : Prop := ∀ (T : Finset Place) (g : ∀ v, Z.Gv v),
  (∀ v ∈ T, g v ∈ Ksub v Z (m₀.factorization v.prime)) → ∀ n : ℕ, ∃ t : Z.G,
    R t ∧ ∀ v ∈ T, (g v)⁻¹ * Z.toLoc v t ∈ Ksub v Z n

theorem apx_of_strong (hS : StrongApprox Z) : Apx (Z := Z) 1 fun _ ↦ True := by
  intro T g _ n
  obtain ⟨m, hm, hlev⟩ := exists_level T n
  obtain ⟨x, hx, -⟩ := hS T g m hm
  exact ⟨x, trivial, fun v hv ↦ Ksub_anti (hlev v hv) (hx v hv)⟩

/-- A torus generated by an element near `γ` at `v`. -/
theorem exists_tor_near {m₀ : ℕ} (hm₀ : m₀ ≠ 0) {R : Z.G → Prop} (hA : Apx m₀ R)
    {γ : Z.Gv v} (hγ : γ ∈ Ksub v Z (m₀.factorization v.prime)) (j : ℕ) :
    ∃ T : Tor Z, R T.g ∧ γ⁻¹ * Z.toLoc v T.g ∈ Ksub v Z j := by
  obtain ⟨w, hw, hw'⟩ := ((infinite_adm' Z).sdiff ((finite_dvd hm₀).insert v)).nonempty
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or] at hw'
  obtain ⟨g, hg, hirr⟩ := exists_irr hw
  obtain ⟨t, ht, hnear⟩ := hA {v, w} (Function.update (Function.update (fun _ ↦ 1) w g) v γ)
    (fun u hu ↦ by
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rwa [Function.update_self]
      · obtain rfl := Finset.mem_singleton.1 hu
        rw [Function.update_of_ne hw'.1, Function.update_self,
          Nat.factorization_eq_zero_of_not_dvd hw'.2]
        exact hg) (j + 2)
  have h1 := hnear v (by simp)
  have h2 := hnear w (by simp)
  rw [Function.update_self] at h1
  rw [Function.update_of_ne hw'.1, Function.update_self] at h2
  obtain ⟨T, rfl⟩ := exists_tor t (hirr t (Ksub_anti (Nat.le_add_left _ _) h2))
  exact ⟨T, ht, Ksub_anti (Nat.le_add_right _ _) h1⟩

/-- **Existence of commuting pairs.** -/
theorem pairs (hS : StrongApprox Z) {X : Completion Z} (hX : X.Api) {W : Set Place}
    {B : Finset Place} (hW : ∀ w ∉ B, Z.Adm w → w ∈ W) (hv : v ≠ Z.p) : Pairs X W v := by
  obtain ⟨T₀, -⟩ := exists_tor_near (v := v) one_ne_zero (apx_of_strong hS) (one_mem _) 0
  obtain ⟨ξ, hξ, hK⟩ := T₀.exists_deep hv 0
  refine ⟨_, hK, T₀.not_mem_center hv hξ, fun c hc R hR n hn ↦ ?_⟩
  obtain ⟨m₀, hm₀, happ⟩ := exists_gamma_approx hX hc hR
  obtain ⟨y, hy, hyK⟩ := T₀.exists_deep hv (m₀.factorization v.prime)
  obtain ⟨a, b, d, hP⟩ := exists_q3_of_not_sc T₀.rank hy (ξ : T₀.L)
  have hPγ : q3 a b d (mat (T₀.el y)) = T₀.ψ ξ := by rw [hP, map_q3]; rfl
  obtain ⟨m, hm⟩ := ev_phi (v := v) (x₀ := mat (T₀.el y)) (Cn.q3G a b d Cn.id')
    (by rw [hPγ]; exact T₀.N_ne ξ.ne_zero) (n.factorization v.prime)
  rw [hPγ, ← T₀.ψ_phi ξ.ne_zero] at hm
  have hA : Apx m₀ fun x ↦ c⁻¹ * X.ι x ∈ R := fun T g hg n ↦
    let ⟨t, ht⟩ := happ T g hg n; ⟨t, ht⟩
  obtain ⟨T, ht, hnear⟩ := exists_tor_near hm₀ hA hyK m
  obtain ⟨hdet, hα⟩ := hm (mat T.g) (gd_of_inv_mul hv (Ksub_anti (Nat.zero_le _) hyK) hnear)
  rw [← T.ψ_t, ← map_q3] at hdet hα
  have hα0 : q3 a b d T.t ≠ 0 := fun h ↦ hdet (by rw [h, map_zero]; simp)
  rw [← T.ψ_phi hα0] at hα
  obtain ⟨β, hβ, hβ'⟩ := Tor.exists_approx hW hv (Units.mk0 _ hα0) hn
  refine ⟨T.g, T.el β, ht, T.commute_el β, fun w hw ↦ ?_⟩
  by_cases hwv : w = v
  · subst hwv
    rw [X.comp_incl]
    have := mul_mem (inv_mul_of_gd hv (g := T.el (Units.mk0 _ hα0)) hK hα) hβ
    rwa [mul_assoc, mul_inv_cancel_left] at this
  · rw [X.comp_incl_ne v w hwv, inv_one, one_mul]; exact hβ' w hwv hw

end

end TorusLib.Mv
