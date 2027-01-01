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

public import QuaternionKernel.Local.Adic
public import QuaternionKernel.Local.Open

/-!
# Topology of `SL₂(k_v)`

The congruence subgroups are compact and open and form a basis of neighbourhoods of `1`.
An open subgroup of `SL₂(k_v)` is compact or everything.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace QuaternionKernel.Local

open IsDedekindDomain NumberField Matrix Topology Filter

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

/-- `SL₂(k_v)`. -/
abbrev SLv : Type := G (v.adicCompletion k)

theorem continuous_mat : Continuous (mat (F := v.adicCompletion k)) := continuous_subtype_val

theorem isClosed_sm (n : ℤ) : IsClosed {x : v.adicCompletion k | Sm n x} := by
  simp only [sm_iff_norm]
  exact isClosed_le continuous_norm continuous_const

theorem isOpen_sm (n : ℤ) : IsOpen {x : v.adicCompletion k | Sm n x} := by
  refine Metric.isOpen_iff.2 fun x hx => ⟨_, zpow_pos (zero_lt_one.trans (one_lt_nm v)) (-n),
    fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact (sm_congr ((sm_iff_norm v).2 hy.le)).2 hx

theorem exists_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ n < ε :=
  exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_nm v))

theorem isCompact_sm_zero : IsCompact {x : v.adicCompletion k | Sm 0 x} := by
  refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_sm v 0)
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt v hε
  refine ⟨Set.range (rep (F := v.adicCompletion k) n), Set.finite_range _, fun x hx => ?_⟩
  refine Set.mem_iUnion₂.2 ⟨_, ⟨res n x, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact ((sm_iff_norm_nat v).1 ((res_eq_iff hx (sm_rep n _)).1 (res_rep n _).symm)).trans_lt hn

theorem isCompact_sm (n : ℤ) : IsCompact {x : v.adicCompletion k | Sm n x} := by
  have e : {x : v.adicCompletion k | Sm n x} =
      (· * π (v.adicCompletion k) ^ n) '' {x | Sm 0 x} := by
    ext x
    constructor
    · intro hx
      refine ⟨x * (π (v.adicCompletion k) ^ n)⁻¹, ?_, inv_mul_cancel_right₀
        (zpow_ne_zero _ π_ne_zero) _⟩
      change Sm 0 _
      rw [← sm_π_zpow_mul_iff (l := n), inv_mul_cancel_right₀ (zpow_ne_zero _ π_ne_zero),
        zero_add]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      exact (Sm.mul' hy (Sm.self n) (by omega))
  rw [e]
  exact (isCompact_sm_zero v).image (continuous_mul_const _)

theorem isClosed_msm (n : ℤ) : IsClosed {A : M2 (v.adicCompletion k) | MSm n A} := by
  simp only [MSm, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_sm v n).preimage (continuous_id.matrix_elem i j)

theorem isOpen_msm (n : ℤ) : IsOpen {A : M2 (v.adicCompletion k) | MSm n A} := by
  simp only [MSm, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_sm v n).preimage (continuous_id.matrix_elem i j)

theorem isOpen_cong (m : ℕ) : IsOpen (cong (v.adicCompletion k) m : Set (SLv v)) :=
  (isOpen_msm v m).preimage ((continuous_mat v).sub continuous_const)

theorem isClosed_cong (m : ℕ) : IsClosed (cong (v.adicCompletion k) m : Set (SLv v)) :=
  (isClosed_msm v m).preimage ((continuous_mat v).sub continuous_const)

theorem isCompact_msm (n : ℤ) : IsCompact {A : M2 (v.adicCompletion k) | MSm n A} := by
  have h := isCompact_sm v n
  have h2 : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 =>
      {x : v.adicCompletion k | Sm n x}) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => h
  have e : {A : M2 (v.adicCompletion k) | MSm n A} = (Set.univ.pi fun _ : Fin 2 =>
      Set.univ.pi fun _ : Fin 2 => {x : v.adicCompletion k | Sm n x}) := by
    ext A
    exact ⟨fun H i _ j _ => H i j, fun H i j => H i trivial j trivial⟩
  rw [e]; exact h2

theorem isCompact_bounded (n : ℤ) :
    IsCompact {g : SLv v | MSm n (mat g)} :=
  SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_msm v n)

theorem isCompact_cong (m : ℕ) : IsCompact (cong (v.adicCompletion k) m : Set (SLv v)) :=
  (isCompact_bounded v 0).of_isClosed_subset (isClosed_cong v m) fun _ => msm_of_mem_cong

/-- The subgroups `K(m)` form a basis of neighbourhoods of `1`. -/
theorem exists_cong_subset {U : Set (SLv v)} (hU : U ∈ 𝓝 (1 : G _)) :
    ∃ m : ℕ, (cong (v.adicCompletion k) m : Set (SLv v)) ⊆ U := by
  by_contra hne
  push Not at hne
  let t : ℕ → Set (SLv v) := fun m => (cong (v.adicCompletion k) m : Set (SLv v)) \ interior U
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun m => Set.sdiff_subset_sdiff_left (cong_anti (Nat.le_succ m)))
    (fun m => by
      obtain ⟨g, hg, hgU⟩ := Set.not_subset.1 (hne m)
      exact ⟨g, hg, fun h => hgU (interior_subset h)⟩)
    ((isCompact_cong v 0).diff isOpen_interior)
    (fun m => (isClosed_cong v m).sdiff isOpen_interior)
  rw [Set.mem_iInter] at hg
  have h1 : g = 1 := eq_one_of_forall_mem_cong fun m => (hg m).1
  exact (hg 0).2 (h1 ▸ mem_interior_iff_mem_nhds.2 hU)

/-- Every open subgroup contains some `K(m)`. -/
theorem exists_cong_le {H : Subgroup (SLv v)} (hH : IsOpen (H : Set (SLv v))) :
    ∃ m : ℕ, cong (v.adicCompletion k) m ≤ H :=
  exists_cong_subset v (hH.mem_nhds H.one_mem)

/-- An open subgroup of `SL₂(k_v)` is compact or everything. -/
theorem isCompact_or_eq_top {H : Subgroup (SLv v)}
    (hH : IsOpen (H : Set (SLv v))) : IsCompact (H : Set (SLv v)) ∨ H = ⊤ := by
  by_cases h : H = ⊤
  · exact Or.inr h
  obtain ⟨m, hm⟩ := exists_cong_le v hH
  obtain ⟨n, hn⟩ := bounded_of_ne_top hm h
  exact Or.inl ((isCompact_bounded v _).of_isClosed_subset (H.isClosed_of_isOpen hH) hn)

end QuaternionKernel.Local

end
