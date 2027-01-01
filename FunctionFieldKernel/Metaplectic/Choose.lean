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

public import FunctionFieldKernel.Metaplectic.Torus
public import FunctionFieldKernel.Approx.Weak

/-!
# Choosing a torus

By weak approximation there is a pure quaternion `r` such that `k(r)` splits at finitely
many given finite places, with `r` a unit of the local orders there.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open KernelCore KernelCore.Group Inputs IsDedekindDomain
open KernelCore.Algebra (emb pi norm_pi_lt exists_sqrt_of_near_one norm_four_le norm_emb_eq_one_iff)
open KernelCore.Approx (weak_k exists_pos_le)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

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
    simpa [trd, two_ne'] using this.symm
  · rw [AlgEquiv.apply_symm_apply, KernelCore.Algebra.vdeep_zero]
    fin_cases i <;> fin_cases j <;> simp
  · rw [← M.det, AlgEquiv.apply_symm_apply, Matrix.det_fin_two_of]; simp

/-- Elements close to a unit with square `1`. -/
theorem exists_close {v : Place Z.k} {t : Z.Dv v} (ht : t ∈ Z.Ocomp v) (h1 : nrd t = -1) :
    ∃ n, ∀ n', n ≤ n' → ∀ r : Z.D, Dp v n' (Z.loc v r - t) →
      v.valuation Z.k (nrd r) = 1 ∧ ∀ τ : Tor Z, τ.r = r → LocSq v τ.d ∧ v ∉ τ.bad := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (four_ne_zero' : (4 : Kv v) ≠ 0))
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

/-- **Choice of a torus.** For a nonempty finite set `V` of split places there is a torus
split on `V`, through the local orders on `V`. -/
theorem exists_tor (hO : OrderApi Z) {V : Finset (Place Z.k)} (hV₀ : V.Nonempty)
    (hV : ∀ v ∈ V, ¬ Z.Ram v) : ∃ τ : Tor Z, ∀ v ∈ V, LocSq v τ.d ∧ v ∉ τ.bad := by
  have : ∀ v : Place Z.k, ∃ t : Z.Dv v, v ∈ V → t.re = 0 ∧ t ∈ Z.Ocomp v ∧ nrd t = -1 :=
    fun v => by
      by_cases hv : v ∈ V
      · exact (exists_loc_one (hO.model v (hV v hv)).some).imp fun _ h _ => h
      · exact ⟨0, fun h => (hv h).elim⟩
  choose t ht using this
  obtain ⟨n, hn⟩ := exists_depth V (fun v n => ∀ r : Z.D, Dp v n (Z.loc v r - t v) →
    v.valuation Z.k (nrd r) = 1 ∧ ∀ τ : Tor Z, τ.r = r → LocSq v τ.d ∧ v ∉ τ.bad)
    fun v hv => exists_close (ht v hv).2.1 (ht v hv).2.2
  obtain ⟨r, hr, hr'⟩ := exists_approx V t (fun v hv => (ht v hv).1) n
  obtain ⟨v₀, hv₀⟩ := hV₀
  have hne : nrd r ≠ 0 := fun h => by
    simpa [h] using (hn v₀ hv₀ n le_rfl r (hr' v₀ hv₀)).1
  exact ⟨⟨r, hr, hne⟩, fun v hv => (hn v hv n le_rfl r (hr' v hv)).2 _ rfl⟩

end

end Metaplectic
