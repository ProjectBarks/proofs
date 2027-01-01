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

public import QuaternionKernel.Final.Witness
public import QuaternionKernel.Approx.Main

/-!
# Congruence subgroups are infinite
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain

namespace QuaternionKernel.Final.Inf

open QuaternionKernel.Group
open QuaternionKernel.Algebra (pi val_pi pi_ne_zero norm_pi_lt norm_pi_pos vdeep_nat)

noncomputable section

/-! ## Local elements -/

section Loc

variable {k : Type} [Field k] [NumberField k] {v : Place k}

theorem slCong_unip (n : ℕ) (x : Kv v) : SLCong n (upperUnip x) ↔ VDeep v n x := by
  constructor
  · intro h
    simpa [ent, upperUnip, Matrix.SpecialLinearGroup.transvection_coe] using h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j <;>
      simp [ent, upperUnip, Matrix.SpecialLinearGroup.transvection_coe] <;>
      first | exact h | simp [VDeep]

theorem deep_pow (n : ℕ) : VDeep v n (pi v ^ n) := vdeep_nat.2 le_rfl

theorem not_deep_succ (n : ℕ) : ¬ VDeep v (n + 1 : ℕ) (pi v ^ n) := fun h => by
  have h := vdeep_nat.1 h
  rw [pow_succ, norm_mul] at h
  have hp : 0 < ‖pi v ^ n‖ := norm_pos_iff.2 (pow_ne_zero _ (pi_ne_zero v))
  nlinarith [norm_pi_lt v]

theorem not_deep_inv : ¬ VDeep v (0 : ℕ) (pi v)⁻¹ := fun h => by
  have h := vdeep_nat.1 h
  rw [pow_zero, norm_one, norm_inv] at h
  exact absurd h (not_le.2 ((one_lt_inv₀ (norm_pi_pos v)).2 (norm_pi_lt v)))

end Loc

variable {Z : Setup}

/-- An element of `K_v(n)` outside `K_v(n+1)` at a split place. -/
theorem exists_shell {v : Place Z.k} (hv : ¬ Z.Ram v) (n : ℕ) :
    ∃ g : Z.Gv v, Z.InK v n g ∧ ¬ Z.InK v (n + 1) g := by
  obtain ⟨M⟩ := (QuaternionKernel.Algebra.orderApi Z).model v hv
  refine ⟨M.e.symm (upperUnip (pi v ^ n)), ?_, ?_⟩ <;>
    rw [← M.mem_K, MulEquiv.apply_symm_apply, slCong_unip]
  · exact deep_pow n
  · exact not_deep_succ n

/-- An element outside `K_v` at a split place. -/
theorem exists_out {v : Place Z.k} (hv : ¬ Z.Ram v) : ∃ g : Z.Gv v, ¬ Z.InK v 0 g := by
  obtain ⟨M⟩ := (QuaternionKernel.Algebra.orderApi Z).model v hv
  refine ⟨M.e.symm (upperUnip (pi v)⁻¹), ?_⟩
  rw [← M.mem_K, MulEquiv.apply_symm_apply, slCong_unip]
  exact not_deep_inv

/-! ## Global approximation -/

theorem approxOf (hZ : Z.InScope Z.S) : StrongApprox Z :=
  let ⟨_, hsub, h0⟩ := exists_reduced_subset hZ
  approx_of_subset hsub (QuaternionKernel.Approx.approx _ h0 (QuaternionKernel.Algebra.orderApi _))

/-- Approximate `g` at `v` modulo `l` and `1` at every other place dividing `l`. -/
theorem approx_one (hs : StrongApprox Z) (v : Z.Out) (g : Z.Gv v.1) (l : Z.Lev) :
    ∃ x : Z.G, Z.InKl v.1 l (g⁻¹ * Z.toLoc v.1 x) ∧
      ∀ w : Z.Out, w ≠ v → Z.InKl w.1 l (Z.toLoc w.1 x) := by
  classical
  let f : ∀ w : Z.Out, Z.Gv w.1 := Function.update (fun _ => 1) v g
  obtain ⟨x, hx, hx'⟩ := hs (insert v ((sys Z).supp l)) f l
  refine ⟨x, by simpa [f] using hx v (Finset.mem_insert_self _ _), fun w hw => ?_⟩
  by_cases hT : w ∈ (sys Z).supp l
  · simpa [f, hw] using hx w (Finset.mem_insert_of_mem hT)
  · have := hx' w (by simp [hw, hT])
    rw [← mem_K, (sys Z).supp_spec l w hT]
    exact mem_K_one.2 this

theorem expo_levMul (v : Place Z.k) (l m : Z.Lev) :
    expo v (levMul l m).1 = expo v l.1 + expo v m.1 := by
  rw [← ordI_eq v (levMul l m).2.1, ← ordI_eq v l.2.1, ← ordI_eq v m.2.1]
  exact ordI_mul v l.2.1 m.2.1

theorem expo_levPow {W : Set (Place Z.k)} {v : Place Z.k} (hv : v ∉ W) (n : ℕ) :
    expo v (levPow hv n).1 = n := by
  rw [← ordI_eq v (levPow hv n).2.1, ordI_levPow]

/-- Every congruence subgroup `Γ(l)` contains an element of exact depth `expo v l` at any
split place `v ∉ S`. -/
theorem exists_cong_shell (hs : StrongApprox Z) (v : Z.Out) (hv : ¬ Z.Ram v.1) (l : Z.Lev) :
    ∃ x : Z.Gamma, x ∈ Z.cong l ∧ ¬ Z.InK v.1 (expo v.1 l.1 + 1) (Z.toLoc v.1 x) := by
  set n := expo v.1 l.1 with hn
  obtain ⟨g, hg, hg'⟩ := exists_shell (Z := Z) hv n
  let m : Z.Lev := levMul l (levPow v.2 1)
  have hm : expo v.1 m.1 = n + 1 := by rw [expo_levMul, expo_levPow]
  obtain ⟨x, hx, hx'⟩ := approx_one hs v g m
  have hx1 : g⁻¹ * Z.toLoc v.1 x ∈ Kloc Z v.1 (n + 1) := by
    rw [mem_Kloc, ← hm]; exact hx
  have hle : ∀ w : Z.Out, expo w.1 l.1 ≤ expo w.1 m.1 := fun w => by
    rw [expo_levMul]; omega
  have hall : ∀ w : Z.Out, Z.InKl w.1 l (Z.toLoc w.1 x) := fun w => by
    by_cases hw : w = v
    · subst hw
      have := mul_mem (mem_Kloc.2 hg) (mem_Kloc.2 (inK_mono (Nat.le_succ n) (mem_Kloc.1 hx1)))
      rwa [mul_inv_cancel_left, mem_Kloc] at this
    · exact inK_mono (hle w) (hx' w hw)
  refine ⟨⟨x, mem_gamma_iff.2 fun w => inK_mono (Nat.zero_le _) (hall w)⟩,
    mem_cong_iff.2 hall, fun h => hg' ?_⟩
  have := mul_mem (mem_Kloc.2 h) (inv_mem hx1)
  rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left, mem_Kloc] at this

theorem exists_split_out (Z : Setup) : ∃ v : Z.Out, ¬ Z.Ram v.1 :=
  let ⟨v, h1, h2⟩ := exists_split Z.toAlg Z.S; ⟨⟨v, h1⟩, h2⟩

/-- No congruence subgroup is trivial. -/
theorem cong_ne_bot (hs : StrongApprox Z) (l : Z.Lev) : Z.cong l ≠ ⊥ := fun h => by
  obtain ⟨v, hv⟩ := exists_split_out Z
  obtain ⟨x, hx, hx'⟩ := exists_cong_shell hs v hv l
  rw [h, Subgroup.mem_bot] at hx
  subst hx
  exact hx' (by simpa using mem_Kloc.1 (one_mem (Kloc Z v.1 _)))

/-- Every congruence subgroup is infinite, hence so is `Γ`. -/
theorem cong_infinite (hs : StrongApprox Z) (l : Z.Lev) : Infinite (Z.cong l) := by
  obtain ⟨v, hv⟩ := exists_split_out Z
  let m : ℕ → Z.Lev := fun j => levMul l (levPow v.2 j)
  have hm : ∀ j, expo v.1 (m j).1 = expo v.1 l.1 + j := fun j => by
    rw [expo_levMul, expo_levPow]
  choose x hx hx' using fun j => exists_cong_shell hs v hv (m j)
  have key : ∀ i j, i < j → x i ≠ x j := fun i j hij e => hx' i (inK_mono (m := _) (n := expo v.1 (m j).1)
    (by rw [hm, hm]; omega) (e ▸ mem_cong_iff.1 (hx j) v))
  refine Infinite.of_injective (fun j => (⟨x j, cong_anti (dvd_mul_right _ _) (hx j)⟩ : Z.cong l))
    fun i j e => ?_
  have e' : x i = x j := congrArg Subtype.val e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e' (key i j h)
  · exact h
  · exact absurd e'.symm (key j i h)

theorem gamma_infinite (hs : StrongApprox Z) : Infinite Z.Gamma :=
  have := cong_infinite hs (levOne _)
  Infinite.of_injective _ (Subtype.val_injective (p := (· ∈ Z.cong (levOne _))))


end

end QuaternionKernel.Final.Inf

theorem QuaternionKernel.Final.infiniteCong : QuaternionKernel.InfiniteCong := fun _ hZ l =>
  QuaternionKernel.Final.Inf.cong_infinite (QuaternionKernel.Final.Inf.approxOf hZ) l

theorem QuaternionKernel.Final.witness' : QuaternionKernel.Witness :=
  QuaternionKernel.Final.witness QuaternionKernel.Approx.approx QuaternionKernel.Final.infiniteCong
