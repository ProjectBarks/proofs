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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Ext
public import FunctionFieldKernel.ClassField.NB

/-! The congruence group at a finite set of places in a cyclic extension. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]

/-- The elements integral at the places of `T`. -/
def intAt (T : Finset (Pl F L)) : Subring L where
  carrier := {x | ∀ w ∈ T, Deep w 0 x}
  mul_mem' ha hb w hw := by simpa using (ha w hw).mul (hb w hw)
  one_mem' w _ := by simpa using deep_ord (v := w) (1 : L)
  add_mem' ha hb w hw := (ha w hw).add (hb w hw)
  zero_mem' w _ := deep_zero
  neg_mem' ha w hw := (ha w hw).neg

theorem mem_intAt {T : Finset (Pl F L)} {x : L} : x ∈ intAt T ↔ ∀ w ∈ T, Deep w 0 x := Iff.rfl

theorem Deep.div {v : Pl F K} {a : ℤ} {x y : K} (h : Deep v (a + v.ord y) x) (hy : y ≠ 0) :
    Deep v a (x / y) := by
  have := h.mul (deep_ord (v := v) y⁻¹)
  rw [v.ord_inv, add_neg_cancel_right] at this
  rwa [div_eq_mul_inv]

theorem Deep.pow {v : Pl F K} {a : ℤ} {x : K} (h : Deep v a x) (n : ℕ) : Deep v (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using deep_ord (v := v) (1 : K)
  | succ n ih => rw [pow_succ]; exact (ih.mul h).mono (by push_cast; linarith)

theorem deep_of_le_ord {v : Pl F K} {a : ℤ} {x : K} (h : a ≤ v.ord x) : Deep v a x :=
  (deep_ord x).mono h

variable [FF F K] [FF F L] [IsGalois K L]

theorem smul_mem_up {S : Finset (Pl F K)} (σ : Gal(L/K)) {w : Pl F L} :
    σ • w ∈ up L S ↔ w ∈ up L S := by rw [mem_up, mem_up, dn_smul]

theorem deep_trace {S : Finset (Pl F K)} {w : Pl F L} (hw : w ∈ up L S) {x : L}
    (hx : ∀ w ∈ up L S, Deep w 0 x) : Deep w 0 (algebraMap K L (Algebra.trace K L x)) := by
  rw [trace_eq_sum_automorphisms]
  exact deep_sum _ fun σ _ => deep_gal.2 (hx _ ((smul_mem_up _).2 hw))

/-- A Galois-stable congruence group at `S` whose invariant classes descend to `K`. -/
theorem exists_nbGroup (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    {S : Finset (Pl F K)} (hS : S.Nonempty) (d : ℕ) : ∃ (A : Subgroup Lˣ) (e : ℕ),
      A ≤ A.comap (gal σ) ∧ A ≤ cong (up L S) (d * Module.finrank K L) ∧ cong (up L S) e ≤ A ∧
      ∀ x, gal σ x / x ∈ A → ∃ z : Kˣ, x / inc K L z ∈ A := by
  classical
  obtain ⟨θ, θ', h1, hexp⟩ := exists_normalBasis_trace_eq_one (K := K) (L := L)
  set B : ℕ := ∑ w ∈ up L S, ((w.ord θ).natAbs + (w.ord θ').natAbs) with hB
  have hBw : ∀ w ∈ up L S, -(B : ℤ) ≤ w.ord θ ∧ -(B : ℤ) ≤ w.ord θ' := fun w hw => by
    have : (w.ord θ).natAbs + (w.ord θ').natAbs ≤ B :=
      Finset.single_le_sum (f := fun w : Pl F L => (w.ord θ).natAbs + (w.ord θ').natAbs)
        (fun _ _ => Nat.zero_le _) hw
    omega
  set b : ℕ := B + d * Module.finrank K L + 1 with hb
  obtain ⟨c, hc⟩ := exists_ord_eq S fun _ => (b : ℤ)
  have hcw : ∀ w ∈ up L S, (b : ℤ) ≤ w.ord (algebraMap K L c) := fun w hw => by
    rw [ord_alg, hc _ (mem_up.1 hw)]
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast ram_pos w)
  have hc0 : algebraMap K L c ≠ 0 := by simp
  have hcd : ∀ w ∈ up L S, Deep w b (algebraMap K L c) := fun w hw => deep_of_le_ord (hcw w hw)
  have hst : ∀ (τ : Gal(L/K)), ∀ s ∈ intAt (up L S), τ s ∈ intAt (up L S) := fun τ s hs w hw =>
    deep_gal.2 (hs _ ((smul_mem_up _).2 hw))
  have hθ : ∀ w ∈ up L S, Deep w 0 (algebraMap K L c * θ) := fun w hw =>
    ((hcd w hw).mul (deep_ord θ)).mono (by have := hBw w hw; omega)
  have hθ' : ∀ w ∈ up L S, Deep w 0 (algebraMap K L c * θ') := fun w hw =>
    ((hcd w hw).mul (deep_ord θ')).mono (by have := hBw w hw; omega)
  have hone : ∀ s ∈ intAt (up L S), ∀ w ∈ up L S, Deep w 1 (1 + algebraMap K L c * s - 1) :=
    fun s hs w hw => by
      rw [add_sub_cancel_left]; exact ((hcd w hw).mul (hs w hw)).mono (by omega)
  have h : NBData (intAt (up L S)) (Algebra.traceForm K L θ') θ c :=
    { stab := hst
      c0 := c.ne_zero
      cS := fun w hw => (hcd w hw).mono (by omega)
      inv := fun s hs => by
        obtain ⟨v, hv⟩ := hS
        have hw₀ : abv L v ∈ up L S := mem_up.2 (by rwa [dn_abv])
        refine ⟨(1 + algebraMap K L c * s)⁻¹, fun w hw => ?_, mul_inv_cancel₀ fun h0 => ?_⟩
        · rw [deep_zero_iff, map_inv₀, val_eq_one_of_deep (hone s hs w hw) le_rfl, inv_one]
        · have := val_eq_one_of_deep (hone s hs _ hw₀) le_rfl
          rw [h0, map_zero] at this
          exact zero_ne_one this
      one := by simpa using h1
      exp := hexp
      cθ := hθ
      cε := fun s hs w hw => by
        rw [Algebra.traceForm_apply, ← map_mul, ← smul_eq_mul, ← map_smul, Algebra.smul_def,
          ← mul_assoc]
        exact deep_trace hw fun w hw => by simpa using (hθ' w hw).mul (hs w hw) }
  set e : ℕ := ∑ w ∈ up L S, 7 * (w.ord (algebraMap K L c)).toNat with he
  refine ⟨h.grp, e, fun x hx => h.map_mem_grp σ hx, fun x hx w hw => ?_, fun x hx => ?_,
    fun x hx => h.exists_div_mem_grp x
      (map_div_mem_of_generator σ hσ (fun x hx => h.map_mem_grp σ hx) x hx)⟩
  · obtain ⟨s, hs, hx⟩ := h.exists_of_mem_grp hx
    rw [hx, add_sub_cancel_left]
    refine (((hcd w hw).pow 5).mul (hs w hw)).mono ?_
    have : ((max (d * Module.finrank K L) 1 : ℕ) : ℤ) ≤ b := by
      exact_mod_cast max_le (by omega) (by omega)
    push_cast at this ⊢; omega
  · refine h.mem_grp_of (s := ((x : L) - 1) / algebraMap K L c ^ 7) (fun w hw => ?_) ?_
    · refine Deep.div ((hx w hw).mono ?_) (pow_ne_zero _ hc0)
      have : 7 * (w.ord (algebraMap K L c)).toNat ≤ e :=
        Finset.single_le_sum (f := fun w : Pl F L => 7 * (w.ord (algebraMap K L c)).toNat)
          (fun _ _ => Nat.zero_le _) hw
      have h2 := hcw w hw
      have h3 : (e : ℤ) ≤ (max e 1 : ℕ) := by exact_mod_cast le_max_left e 1
      rw [w.ord_pow]; push_cast at h3 ⊢; omega
    · field_simp; ring

end

end ClassField
