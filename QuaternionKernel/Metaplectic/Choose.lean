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

public import QuaternionKernel.Metaplectic.Torus
public import QuaternionKernel.Approx.Weak

/-!
# Choosing a torus

By weak approximation there is a pure quaternion `r` such that `k(r)` splits at finitely
many given finite places, with `r` a unit of the local orders there, and, if required, at
one real place.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open QuaternionKernel QuaternionKernel.Group Inputs NumberField IsDedekindDomain
open QuaternionKernel.Algebra (emb pi norm_pi_lt norm_pi_pos exists_sqrt_of_near_one
  norm_four_le norm_emb_eq_one_iff qmap_smul)
open QuaternionKernel.Approx (weak_k exists_pos_le nv_nat_le nv_nat_lt_iff
  bil nrd_of_re bil_add_left bil_add_right bil_smul_left bil_smul_right bil_comm)


namespace Metaplectic

noncomputable section

open Classical

variable {Z : Setup}

/-- A unit of the local order with square `1` at a split place. -/
theorem exists_loc_one {v : Place Z.k} (M : MatModel Z v) :
    ∃ t : Z.Dv v, t.re = 0 ∧ t ∈ Z.Ocomp v ∧ nrd t = -1 := by
  refine ⟨M.φ.symm !![1, 0; 0, -1], ?_, (M.mem _).2 fun i j => ?_, ?_⟩
  · have := M.trace (M.φ.symm !![1, 0; 0, -1])
    rw [AlgEquiv.apply_symm_apply, Matrix.trace_fin_two_of] at this
    simpa [trd] using this.symm
  · rw [AlgEquiv.apply_symm_apply, QuaternionKernel.Algebra.vdeep_zero]
    fin_cases i <;> fin_cases j <;> simp
  · rw [← M.det, AlgEquiv.apply_symm_apply, Matrix.det_fin_two_of]; simp

/-- Elements close to a unit with square `1`. -/
theorem exists_close {v : Place Z.k} {t : Z.Dv v} (ht : t ∈ Z.Ocomp v) (h1 : nrd t = -1) :
    ∃ n, ∀ n', n ≤ n' → ∀ r : Z.D, Dp v n' (Z.loc v r - t) →
      v.valuation Z.k (nrd r) = 1 ∧ ∀ τ : Tor Z, τ.r = r → LocSq v τ.d ∧ v ∉ τ.bad := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (by norm_num : (4 : Kv v) ≠ 0))
    (norm_pi_lt v)
  refine ⟨n, fun n' hn' r h => ?_⟩
  have h' := dp_mono hn' h
  have hd : ‖emb v (-nrd r) - 1‖ < ‖(4 : Kv v)‖ := by
    have := (norm_nrd_sub_le ht h').trans_lt hn
    rw [h1, nrd_loc] at this
    rwa [map_neg, show -emb v (nrd r) - 1 = -(emb v (nrd r) - -1) by ring, norm_neg]
  have hu : v.valuation Z.k (nrd r) = 1 := by
    rw [← Valuation.map_neg]
    exact (norm_emb_eq_one_iff v _).1 (norm_one_of_sub (hd.trans_le norm_four_le))
  refine ⟨hu, ?_⟩
  rintro ⟨r, _, _⟩ rfl
  obtain ⟨z, hz⟩ := exists_sqrt_of_near_one hd
  refine ⟨⟨z, by rw [← sq, hz]; rfl⟩, fun hb => ?_⟩
  have hm : Z.loc v r ∈ Z.Ocomp v := by simpa using add_mem (dp_mem h') ht
  rcases (Set.Finite.mem_toFinset _).1 hb with hb | hb
  · exact hb hm
  · exact hb hu

theorem exists_dp_of_co (v : Place Z.k) (n : ℕ) :
    ∃ ε > 0, ∀ x : Z.Dv v, (∀ i, ‖co x i‖ ≤ ε) → Dp v n x := by
  obtain ⟨ρ, hρ, h⟩ := (isLat_of_isOrder Z.isOrder).nbhd v
  have hp : 0 < ‖uv v ^ n‖ * ρ := mul_pos (norm_pos_iff.2 (uv_pow_ne v n)) hρ
  exact ⟨_, hp, fun x hx => LocOrd.in_of_norm_le (P := locOrd Z.isOrder v) h (uv_pow_ne v n)
    ((pi_norm_le_iff_of_nonneg hp.le).2 hx)⟩

/-- Weak approximation for pure quaternions. -/
theorem exists_approx (V : Finset (Place Z.k)) (t : ∀ v, Z.Dv v) (ht : ∀ v ∈ V, (t v).re = 0)
    (n : ℕ) : ∃ r : Z.D, r.re = 0 ∧ ∀ v ∈ V, Dp v n (Z.loc v r - t v) := by
  choose ε hε hε' using fun v : Place Z.k => exists_dp_of_co v n
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le V ε fun v _ => hε v
  obtain ⟨y₁, h₁⟩ := weak_k V (fun v => (t v).imI) hδ
  obtain ⟨y₂, h₂⟩ := weak_k V (fun v => (t v).imJ) hδ
  obtain ⟨y₃, h₃⟩ := weak_k V (fun v => (t v).imK) hδ
  refine ⟨⟨0, y₁, y₂, y₃⟩, rfl, fun v hv => hε' v _ fun i => ?_⟩
  fin_cases i
  · change ‖emb v 0 - (t v).re‖ ≤ _
    rw [ht v hv, map_zero, sub_zero, norm_zero]; exact (hε v).le
  · exact (h₁ v hv).trans (hδ' v hv)
  · exact (h₂ v hv).trans (hδ' v hv)
  · exact (h₃ v hv).trans (hδ' v hv)

/-- A natural number that is small on `V`. -/
theorem exists_nat_dp (V : Finset (Place Z.k)) (e : Z.D) (n : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, ∀ v ∈ V, Dp v n (Z.loc v (((M * N : ℕ) : Z.k) • e)) := by
  obtain ⟨N₀, hN₀, hdvd⟩ : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ v ∈ V, (N₀ : 𝓞 Z.k) ∈ v.asIdeal :=
    ⟨∏ v ∈ V, resCard v, Finset.prod_pos fun v _ =>
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot), fun v hv => by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem resCard hv
      rw [hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.asIdeal)⟩
  obtain ⟨E, hE⟩ := exists_depth V (fun v E => ∀ c : Kv v, ‖c‖ ≤ ‖(N₀ : Kv v)‖ ^ E →
    Dp v n (c • Z.loc v e)) fun v hv => by
    obtain ⟨K, hK⟩ := exists_dp_smul (Z.loc v e) n
    have hlt : ‖(N₀ : Kv v)‖ < 1 := (nv_nat_lt_iff v N₀).2 (hdvd v hv)
    obtain ⟨E, hE⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pi_pos v) K) hlt
    exact ⟨E, fun E' h c hc => hK c (hc.trans
      ((pow_le_pow_of_le_one (norm_nonneg _) hlt.le h).trans hE.le))⟩
  refine ⟨N₀ ^ E, pow_pos hN₀ _, fun M v hv => ?_⟩
  change Dp v n (qmap (emb v) (_ • e))
  rw [qmap_smul, map_natCast]
  refine hE v hv E le_rfl _ ?_
  rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (nv_nat_le v M)

theorem exists_quad_pos {A : ℝ} (B C : ℝ) (hA : 0 < A) {N : ℕ} (hN : 0 < N) :
    ∃ M : ℕ, 0 < A * ((M * N : ℕ) : ℝ) ^ 2 + B * ((M * N : ℕ) : ℝ) + C := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 ((|B| + |C|) / A))
  refine ⟨M, ?_⟩
  have h1 : (M : ℝ) ≤ ((M * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right M hN
  generalize ((M * N : ℕ) : ℝ) = t at h1
  have h2 : 1 < t := (le_max_left _ _).trans_lt (hM.trans_le h1)
  have h3 : |B| + |C| < A * t := by
    rw [mul_comm]; exact (div_lt_iff₀ hA).1 ((le_max_right _ _).trans_lt (hM.trans_le h1))
  nlinarith [neg_abs_le B, neg_abs_le C, abs_nonneg C, abs_nonneg B]

/-- Moving `r` far along `e` makes `-nrd r` positive at a real embedding. -/
theorem exists_shift_pos (σ : Z.k →+* ℝ) (hσ : 0 < σ Z.a ∨ 0 < σ Z.b)
    (V : Finset (Place Z.k)) (n : ℕ) {r : Z.D} (hr : r.re = 0) :
    ∃ r' : Z.D, r'.re = 0 ∧ (∀ v ∈ V, Dp v n (Z.loc v r' - Z.loc v r)) ∧ 0 < σ (-nrd r') := by
  obtain ⟨e, he, hA⟩ : ∃ e : Z.D, e.re = 0 ∧ 0 < σ (bil e e) := by
    rcases hσ with h | h
    · exact ⟨⟨0, 1, 0, 0⟩, rfl, by simpa [bil] using h⟩
    · exact ⟨⟨0, 0, 1, 0⟩, rfl, by simpa [bil] using h⟩
  obtain ⟨N, hN, hN'⟩ := exists_nat_dp V e n
  obtain ⟨M, hM⟩ := exists_quad_pos (2 * σ (bil e r)) (σ (bil r r)) hA hN
  have hre : (r + ((M * N : ℕ) : Z.k) • e).re = 0 := by simp [hr, he]
  refine ⟨_, hre, fun v hv => by rw [map_add, add_sub_cancel_left]; exact hN' M v hv, ?_⟩
  rw [nrd_of_re hre, neg_neg]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, bil_comm r e, map_add,
    map_mul, map_natCast]
  linarith

/-- **Choice of a torus.** For a nonempty finite set `V` of split places there is a torus
split on `V`, through the local orders on `V`, and split at a given real embedding. -/
theorem exists_tor (hO : OrderApi Z) {V : Finset (Place Z.k)} (hV₀ : V.Nonempty)
    (hV : ∀ v ∈ V, ¬ Z.Ram v) (σ : Option (Z.k →+* ℝ))
    (hσ : ∀ f ∈ σ, 0 < f Z.a ∨ 0 < f Z.b) :
    ∃ τ : Tor Z, (∀ v ∈ V, LocSq v τ.d ∧ v ∉ τ.bad) ∧ ∀ f ∈ σ, 0 < f τ.d := by
  have : ∀ v : Place Z.k, ∃ t : Z.Dv v, v ∈ V → t.re = 0 ∧ t ∈ Z.Ocomp v ∧ nrd t = -1 :=
    fun v => by
      by_cases hv : v ∈ V
      · exact (exists_loc_one (hO.model v (hV v hv)).some).imp fun _ h _ => h
      · exact ⟨0, fun h => (hv h).elim⟩
  choose t ht using this
  obtain ⟨n, hn⟩ := exists_depth V (fun v n => ∀ r : Z.D, Dp v n (Z.loc v r - t v) →
    v.valuation Z.k (nrd r) = 1 ∧ ∀ τ : Tor Z, τ.r = r → LocSq v τ.d ∧ v ∉ τ.bad) fun v hv => exists_close (ht v hv).2.1 (ht v hv).2.2
  obtain ⟨r, hr, hr'⟩ := exists_approx V t (fun v hv => (ht v hv).1) n
  obtain ⟨r', hre, hcl, hpos⟩ : ∃ r' : Z.D, r'.re = 0 ∧
      (∀ v ∈ V, Dp v n (Z.loc v r' - t v)) ∧ ∀ f ∈ σ, 0 < f (-nrd r') := by
    cases σ with
    | none => exact ⟨r, hr, hr', by simp⟩
    | some f =>
      obtain ⟨r', h1, h2, h3⟩ := exists_shift_pos f (hσ f rfl) V n hr
      exact ⟨r', h1, fun v hv => by
        rw [← sub_add_sub_cancel _ (Z.loc v r)]; exact (h2 v hv).add (hr' v hv),
        by simpa using h3⟩
  obtain ⟨v₀, hv₀⟩ := hV₀
  have hne : nrd r' ≠ 0 := fun h => by
    simpa [h] using (hn v₀ hv₀ n le_rfl r' (hcl v₀ hv₀)).1
  exact ⟨⟨r', hre, hne⟩, fun v hv => (hn v hv n le_rfl r' (hcl v hv)).2 _ rfl, hpos⟩

end

end Metaplectic
