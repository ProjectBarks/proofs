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

public import FunctionFieldKernel.Witnesses.Instances
public import FunctionFieldKernel.StrongApprox.Core
public import FunctionFieldKernel.Algebra.Main
public import FunctionFieldKernel.Group.Main

/-!
# The witnesses

Congruence subgroups are infinite because they contain a power of an element that is
hyperbolic at a place of `S`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace WitnessProofs

open KernelCore

noncomputable section

/-- Strong approximation passes from `S₀` to a larger set `S`. -/
theorem approx_of_subset {Z : Setup} {S₀ : Finset (Place Z.k)} (hsub : S₀ ⊆ Z.S)
    (hs : StrongApprox (Z.withS S₀)) : StrongApprox Z := by
  classical
  intro T g l
  let up : Z.Out → (Z.withS S₀).Out := fun v => ⟨v.1, fun h => v.2 (hsub h)⟩
  let g' : ∀ v : (Z.withS S₀).Out, Z.Gv v.1 := fun v => if h : v.1 ∈ Z.S then 1 else g ⟨v.1, h⟩
  obtain ⟨x, hx, hx'⟩ := hs (T.image up) g' ⟨l.1, l.2.1, fun v hv => l.2.2 v (hsub hv)⟩
  refine ⟨x, fun v hv => ?_, fun v hv => hx' (up v) fun h => ?_⟩
  · have e : g' (up v) = g v := dite_eq_right v.2
    rw [← e]
    exact hx (up v) (Finset.mem_image_of_mem _ hv)
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
    have : w = v := Subtype.ext (congrArg (fun u : (Z.withS S₀).Out => u.1) e)
    exact hv (this ▸ hw)

theorem completionsExist (hA : Contract.Approx) : CompletionsExist := fun _ hZ =>
  let ⟨_, hsub, h0⟩ := KernelCore.Group.exists_reduced_subset hZ
  ⟨KernelCore.Group.build (approx_of_subset hsub (hA _ h0 (KernelCore.Algebra.orderApi _)))⟩

theorem properSubgroup : ProperSubgroup := fun Z _ =>
  let ⟨l, hl⟩ := (KernelCore.Algebra.orderApi Z).proper
  ⟨Z.cong l, KernelCore.Group.finiteIndex_cong l, hl⟩

section Inf

open KernelCore.Approx KernelCore.Approx.Ctx StrongApproximation StrongApproximation.Ctx
open KernelCore.Algebra (emb Splits)

theorem toLoc_rescG (Z : Setup) {n : Z.k} {X : Ctx Z.k} (ha : X.a = n ^ 2 * Z.a)
    (hb : X.b = n ^ 2 * Z.b) (v : Place Z.k) (x : X.G) :
    Z.toLoc v (rescG _ ha hb x) = rescG _ (map_scale _ ha) (map_scale _ hb) (X.toLoc v x) :=
  SL1.ext (by
    change (⟨_, emb v ((n : Z.k) * _), emb v ((n : Z.k) * _),
      emb v ((n : Z.k) ^ 2 * _)⟩ : Z.Dv v) = ⟨_, emb v n * emb v _,
      emb v n * emb v _, emb v n ^ 2 * emb v _⟩
    simp only [map_mul, map_pow]; rfl)

/-- An element of infinite order in `Γ`. -/
theorem exists_inf_order (Z : Setup) (hZ : Z.InScope Z.S) :
    ∃ g ∈ Z.Gamma, ∀ m, 0 < m → g ^ m ≠ 1 := by
  classical
  obtain ⟨n, X, ⟨hn, hi⟩, ha, hb⟩ := exists_ctx Z.toAlg
  obtain ⟨w, hw⟩ := hZ.2.1
  have hs : Splits (emb w Z.a) (emb w Z.b) :=
    not_not.1 (mt (KernelCore.Algebra.ram_iff Z.toAlg w).2 (hZ.2.2 w hw))
  obtain ⟨u, hu, hut, -⟩ := exists_hyp (X := X)
    (splits_scale (map_scale _ ha) (map_scale _ hb) hs) 0
  have hL := (KernelCore.Algebra.isOrder_iff.1 Z.isOrder).toIsLat
  set V := hL.finite_comp_ne.toFinset
  choose d hd using fun v : Place Z.k => exists_inK Z hi ha hb v 0
  choose M hM hMv using fun v : Place Z.k => exists_pow_mem_K (X := X) v (d v)
  set M₀ := ∏ v ∈ V, M v
  have hM₀ : 0 < M₀ := Finset.prod_pos fun v _ => hM v
  refine ⟨rescG _ ha hb (u ^ M₀), KernelCore.Group.mem_gamma_iff.2 fun v => ?_, fun m hm e => ?_⟩
  · have hu0 : X.toLoc v.1 u ∈ X.K v.1 0 := toLoc_mem_K_zero.2 (hu v.1 fun e => v.2 (e ▸ hw))
    rw [toLoc_rescG Z ha hb]
    by_cases hv : v.1 ∈ V
    · obtain ⟨e, he⟩ : M v.1 ∣ M₀ := Finset.dvd_prod_of_mem M hv
      refine hd v.1 _ ?_
      rw [he, pow_mul, map_pow, map_pow]
      exact pow_mem (hMv v.1 _ hu0) e
    · have he : Z.Ocomp v.1 = KernelCore.Algebra.std (Ov v.1) _ _ :=
        not_not.1 fun h => hv ((Set.Finite.mem_toFinset _).2 h)
      rw [inK_iff_deep, KernelCore.Algebra.deep_zero, he, KernelCore.Algebra.mem_std_ov]
      have := (pow_mem hu0 M₀).2
      rw [pow_zero, ← map_pow] at this
      change KernelCore.Algebra.Bd 1 (resc _ (map_scale _ ha) (map_scale _ hb) (X.loc v.1 _) - 1)
      rw [← map_one (resc _ (map_scale _ ha) (map_scale _ hb)), ← map_sub]
      exact bd_resc (hi v.1) _ _ this
  · have h1 := one_lt_pow_loc hut (Nat.mul_pos hM₀ hm)
    rw [← map_pow, ← pow_mul] at e
    have e' : trd (u ^ (M₀ * m)).val = trd (1 : Z.G).val := congrArg (fun g : Z.G => trd g.val) e
    rw [e', SL1.val_one] at h1
    exact h1.not_ge (by simpa [nv, trd, map_ofNat] using (nv_two w).le)

theorem infiniteCong : InfiniteCong := fun Z hZ l => by
  obtain ⟨g, hg, hinf⟩ := exists_inf_order Z hZ
  have := KernelCore.Group.finiteIndex_cong l
  obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := Z.cong l)) ⟨g, hg⟩
  refine Infinite.of_injective (fun j : ℕ => (⟨_, pow_mem hmem j⟩ : Z.cong l)) fun i j e => ?_
  have e' : g ^ (m * i) = g ^ (m * j) := by
    rw [pow_mul, pow_mul]; exact congrArg (fun x : Z.cong l => ((x : Z.Gamma) : Z.G)) e
  have key : ∀ i j, i < j → g ^ (m * i) ≠ g ^ (m * j) := fun i j hij e => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [add_assoc, mul_add, pow_add, left_eq_mul] at e
    exact hinf _ (Nat.mul_pos hm r.succ_pos) e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e' (key i j h)
  · exact h
  · exact absurd e'.symm (key j i h)

end Inf

theorem witness (hA : Contract.Approx) : Witness :=
  ⟨⟨fun k _ _ _ => KernelCore.Algebra.presentation k, KernelCore.Algebra.existsMaxOrder⟩,
    completionsExist hA, fun _ => KernelCore.Group.unique, properSubgroup, infiniteCong, instances⟩

end

end WitnessProofs
