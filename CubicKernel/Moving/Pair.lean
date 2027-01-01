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

public import CubicKernel.Base
public import CubicKernel.Moving.Comp
public import CubicKernel.Moving.Loc

@[expose] public section

/-! # Commuting global pairs near the kernel -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Mv

noncomputable section

open CubicKernel.Defs Filter Topology CubicKernel.Arith CubicKernel.Core.AM
open Classical

set_option linter.style.openClassical false

variable {Z : Setup}

/-- A global element commuting with `t` that meets local conditions on `V`. -/
theorem exists_comm (t : Z.G) {m : ℕ} (hm : m ≠ 0) (V : Finset Place) (α : ∀ w, Z.Gv w)
    (hα : ∀ w ∈ V, α w ∈ Ksub Z w 0) (r : ∀ w : Place, Kv w) (n : ℕ) {v : Place} (hv : v ∈ V)
    (h : ∀ w ∈ V, Near (α w) n m (r w) (Z.loc w (val t))) :
    ∃ g : Z.G, Commute t g ∧ ∀ w ∈ V, (α w)⁻¹ * Z.toLoc w g ∈ Ksub Z w n := by
  have h' : ∀ w : Place, ∃ l : ℕ, w ∈ V → ∀ s, (depL w).nb (r w) l s →
      nrdB (lin (m : Kv w) s (Z.loc w (val t))) ≠ 0 ∧
        Dp w n (nmB (lin (m : Kv w) s (Z.loc w (val t))) - Z.lval (α w)) := fun w ↦ by
    by_cases hw : w ∈ V
    · obtain ⟨l, hl⟩ := h w hw; exact ⟨l, fun _ ↦ hl⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose l hl using h'
  -- shift by an integer so that the targets are integral
  obtain ⟨k, hk⟩ := exists_common V (fun w k ↦ VDeep w (-k) (r w))
    (fun w a b hab h ↦ VDeep.mono h (neg_le_neg (Int.ofNat_le.2 hab))) fun w _ ↦ exists_vdeep _
  let d : ℕ := ∏ w ∈ V, w.prime ^ k
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (prime_prime w).ne_zero
  have hdk : ∀ w ∈ V, VDeep w k (d : Kv w) := fun w hw ↦
    (vdeep_natCast_iff _ _).2 (Finset.dvd_prod_of_mem (fun w : Place ↦ w.prime ^ k) hw)
  have hint : ∀ w ∈ V, VDeep w 0 ((d : Kv w) * r w) := fun w hw ↦ by
    simpa using VDeep.mul (hdk w hw) (hk w hw)
  obtain ⟨z, hz⟩ := exists_int_approx V (fun w ↦ (d : Kv w) * r w) hint
    fun w ↦ l w + d.factorization w.prime
  let q : ℚ := z / d
  have key : ∀ w ∈ V, nrdQ (lin (m : ℚ) q (val t)) ≠ 0 ∧
      Dp w n (Z.loc w (nmQ (lin (m : ℚ) q (val t))) - Z.lval (α w)) := fun w hw ↦ by
    have hq : VDeep w (l w) ((q : Kv w) - r w) := by
      rw [← vdeep_mul_of_eq (valued_natCast hd), mul_sub]
      have : (d : Kv w) * q = z := by
        simp only [q]; push_cast; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd)
      rw [this, add_comm, ← Nat.cast_add]
      simpa using VDeep.neg (hz w hw)
    obtain ⟨h1, h2⟩ := hl w hw _ hq
    rw [loc_nmQ, loc_lin, Rat.cast_natCast]
    refine ⟨fun h0 ↦ h1 ?_, h2⟩
    have := congrArg (fun a : ℚ ↦ (a : Kv w)) h0
    simpa [← nrdB_loc (v := w), loc_lin] using this
  refine ⟨mkG _ (nrdQ_nmQ (key v hv).1), Subtype.ext (Units.ext ?_), fun w hw ↦
    inv_mul_mem_Ksub (mem_Ksub0.1 (hα w hw)) (key w hw).2⟩
  exact (commute_nmQ (commute_lin (m : ℚ) q (val t))).eq

variable (X : Completion Z)

/-- Near every element of the kernel there is `t ∈ Γ` with a commuting `g ∈ G(ℚ)` that is
near a fixed noncentral `α` at `v` and near `1` at the other places of `V`. -/
theorem exists_pair (hX : X.Api) (V : Finset Place) {v : Place} (hv : ¬ Z.Ram v) (hvV : v ∈ V) :
    ∃ α : Z.Gv v, α ∈ Ksub Z v 0 ∧ (∃ b, α * b ≠ b * α) ∧
      ∀ c ∈ X.C, ∀ R : Subgroup X.E, IsOpen (R : Set X.E) → ∀ n : ℕ,
        ∃ t g : Z.G, c⁻¹ * X.ι t ∈ R ∧ Commute t g ∧
          ∀ w ∈ V, (X.comp w (X.incl v α))⁻¹ * Z.toLoc w g ∈ Ksub Z w n := by
  obtain ⟨α, hαK, hα, h, hhK, hstep⟩ := exists_loc hv
  refine ⟨α, hαK, hα, fun c hc R hR n ↦ ?_⟩
  obtain ⟨m, hm, hmR⟩ := exists_exponent hX hR
  obtain ⟨l, hl⟩ := hstep m hm n
  obtain ⟨t₀, ht₀⟩ := exists_gamma_near hX hc (R := R ⊓ Khat X (v.prime ^ l))
    (hR.inter (isOpen_Khat (pow_ne_zero _ (prime_prime v).ne_zero)))
  have ht₀l : Z.toLoc v t₀ ∈ Ksub Z v l := by
    have h1 := mem_Khat.1 ht₀.2 v
    rwa [map_mul, map_inv, MonoidHom.mem_ker.1 hc, inv_one, one_mul, X.θ_ι, fact_pow] at h1
  obtain ⟨y, hy1, hy2⟩ := strong (Z := Z) {v} (Function.update (fun _ ↦ 1) v h) l
  have hy : h⁻¹ * Z.toLoc v y ∈ Ksub Z v l := by
    have : (Function.update (fun _ ↦ 1) v h v)⁻¹ * Z.toLoc v y ∈ Ksub Z v l :=
      hy1 v (Finset.mem_singleton_self v)
    rwa [Function.update_self] at this
  have hyΓ : y ∈ arith Z.φ Z.maxO.1 ∅ := (mem_gamma' y).2 (mem_O_iff_dp.2 fun w ↦ by
    refine (mem_Ksub0 (g := Z.toLoc w y)).1 ?_
    by_cases hw : w = v
    · subst hw; simpa using mul_mem hhK (Ksub_anti (Nat.zero_le _) hy)
    · exact hy2 w (by simpa using hw))
  let t : Z.G := t₀ * y ^ m
  have htR : c⁻¹ * X.ι t ∈ R := by
    simpa [t, mul_assoc] using mul_mem ht₀.1 (hmR ⟨y, hyΓ⟩)
  obtain ⟨g, hg, hgV⟩ := exists_comm t hm V (fun w ↦ X.comp w (X.incl v α))
    (fun w _ ↦ by
      by_cases hw : w = v
      · subst hw; rwa [X.comp_incl]
      · rw [X.comp_incl_ne v w hw]; exact one_mem _)
    (fun w ↦ if w = v then 1 else 0) n hvV fun w _ ↦ by
      by_cases hw : w = v
      · subst hw
        simp only [ite_true, X.comp_incl]
        have := hl _ _ ht₀l hy
        rwa [← map_pow, ← map_mul] at this
      · simp only [hw, ite_false, X.comp_incl_ne v w hw]
        exact near_zero (Nat.cast_ne_zero.2 hm) n _
  exact ⟨t, g, htR, hg, hgV⟩

end

end CubicKernel.Core.Mv
