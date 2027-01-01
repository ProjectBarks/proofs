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
public import CubicKernel.AbelianQuotients.Cong

@[expose] public section

/-! # Elements with a dominant eigenvalue at a split place -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {v : Place}

variable (v) in
/-- The cubic `X³ - t X² + s X - n` has one dominant root. -/
def Dom (t s n : Kv v) : Prop :=
  ∃ k : ℤ, Valued.v t = exp (-k) ∧ VDeep v (k + k + 1) s ∧ VDeep v (k + (k + k) + 1) n

theorem Dom.ne {t s n : Kv v} (h : Dom v t s n) : t ≠ 0 := by
  obtain ⟨k, hk, -⟩ := h; rintro rfl; rw [map_zero] at hk; exact exp_ne_zero hk.symm

theorem Dom.root {t s n : Kv v} (h : Dom v t s n) : ∃ r : Kv v, r ^ 3 - t * r ^ 2 + s * r - n = 0 := by
  have ht := h.ne
  obtain ⟨k, hk, hs, hn⟩ := h
  have hs' : VDeep v 1 (s / t ^ 2) := (vdeep_mul_of_eq (c := t ^ 2) (k := k + k)
    (by rw [map_pow, hk, ← exp_nsmul]; congr 1; simp; ring)).1 (by rwa [mul_div_cancel₀ _ (pow_ne_zero _ ht)])
  have hn' : VDeep v 1 (n / t ^ 3) := (vdeep_mul_of_eq (c := t ^ 3) (k := k + (k + k))
    (by rw [map_pow, hk, ← exp_nsmul]; congr 1; simp; ring)).1 (by rwa [mul_div_cancel₀ _ (pow_ne_zero _ ht)])
  obtain ⟨r, hr, -⟩ := hensel_monic (a := 1) (r := 1) vdeep_one (vdeep0_of_one hs')
    (vdeep0_of_one hn') vdeep_one (by convert VDeep.sub hs' hn' using 1; ring)
    (by convert valued_eq_one_add (x := 1) (map_one _) hs' using 2; ring)
  refine ⟨t * r, ?_⟩
  field_simp at hr
  linear_combination hr

theorem not_dom_scalar (r : Kv v) : ¬ Dom v (3 * r) (3 * r ^ 2) (r ^ 3) := by
  rintro ⟨k, hk, hs, -⟩
  have h3 : VDeep v (k + k + 1) ((3 * r) * (3 * r)) := by
    convert VDeep.mul0 (vdeep_ofNat 3) hs using 1; ring
  rw [VDeep, map_mul, hk, ← exp_add, exp_le_exp] at h3
  omega

theorem Dom.smul {t s n c : Kv v} (hc : c ≠ 0) (h : Dom v t s n) :
    Dom v (c * t) (c ^ 2 * s) (c ^ 3 * n) := by
  obtain ⟨k, hk, hs, hn⟩ := h
  obtain ⟨l, hl⟩ := exists_valued_eq hc
  refine ⟨l + k, by rw [map_mul, hl, hk, ← exp_add]; congr 1; ring, ?_, ?_⟩
  · have := VDeep.mul (VDeep.mul (vdeep_of_valued hl) (vdeep_of_valued hl)) hs
    rw [← sq] at this
    exact VDeep.mono this (by omega)
  · have h1 := vdeep_of_valued hl
    have := VDeep.mul (VDeep.mul h1 (VDeep.mul h1 h1)) hn
    rw [← pow_three] at this
    exact VDeep.mono this (by omega)

theorem ev_valued {x₀ : Kv v} {k : ℤ} (hk : Valued.v x₀ = exp (-k)) :
    Ev ((depL v).nb x₀) fun x ↦ Valued.v x = exp (-k) :=
  ⟨(k + 1).toNat, fun _ hx ↦ valued_eq_of_near hk (VDeep.mono hx (by omega))⟩

theorem ev_vdeep {x₀ : Kv v} {k : ℤ} (hk : VDeep v k x₀) :
    Ev ((depL v).nb x₀) fun x ↦ VDeep v k x :=
  ⟨k.toNat, fun x hx ↦ by simpa using VDeep.add (VDeep.mono hx (Int.self_le_toNat k)) hk⟩

/-- `Dom` is an open condition. -/
def DomB (x : Z.Dv v) : Prop := Dom v (trdB x) (midB x) (nrdB x)

theorem ev_domB {A : Type} [AddCommGroup A] {δ : Dep A} {x₀ : A} {f : A → Z.Dv v}
    (hf : Cn δ (depB Z v) x₀ f) (h : DomB (f x₀)) : Ev (δ.nb x₀) fun x ↦ DomB (f x) := by
  obtain ⟨k, hk, hs, hn⟩ := h
  exact ((Ev.pre (f := fun x ↦ trdB (f x)) hf.trB (ev_valued hk)).and (δ.anti _)
    ((Ev.pre (f := fun x ↦ midB (f x)) hf.midB (ev_vdeep hs)).and (δ.anti _)
      (Ev.pre (f := fun x ↦ nrdB (f x)) hf.nrdB (ev_vdeep hn)))).mono fun _ h ↦ ⟨k, h⟩

theorem DomB.smul {x : Z.Dv v} {c : Kv v} (hc : c ≠ 0) (h : DomB x) : DomB (c • x) := by
  rw [DomB, map_smul, midB_smul, nrdB_smul]; exact Dom.smul hc h

/-! ### Rank one idempotents -/

section Mat
variable {K : Type} [Field K]

theorem exists_pair {A : M3 K} (hA : A ≠ 0) :
    ∃ u w : Fin 3 → K, w ⬝ᵥ u = 1 ∧ (A * Matrix.vecMulVec u w).trace ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h; exact hA (Matrix.ext h)
  have tr (w : Fin 3 → K) : (A * Matrix.vecMulVec (Pi.single j 1) w).trace = ∑ l, A l j * w l := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, Matrix.mulVec_single_one]; rfl
  by_cases hj : A j j = 0
  · have hne : i ≠ j := by rintro rfl; exact hij hj
    refine ⟨Pi.single j 1, Pi.single j 1 + Pi.single i 1, by simp [hne], ?_⟩
    rw [tr]; simpa [mul_add, Finset.sum_add_distrib, Pi.single_apply, hj] using hij
  · exact ⟨Pi.single j 1, Pi.single j 1, by simp, by rw [tr]; simpa [Pi.single_apply] using hj⟩

variable {u w : Fin 3 → K}

theorem mid_vecMulVec (u w : Fin 3 → K) :
    (Matrix.vecMulVec u w).trace ^ 2 - (Matrix.vecMulVec u w ^ 2).trace = 0 := by
  simp only [Matrix.trace_fin_three, sq, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.vecMulVec_apply]; ring

theorem det_idem (h : w ⬝ᵥ u = 1) (r : K) :
    (Matrix.vecMulVec u w + r • (1 - Matrix.vecMulVec u w)).det = r ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  simp [Matrix.det_fin_three, Matrix.vecMulVec_apply]
  linear_combination (r ^ 2 * (1 - r)) * h

end Mat

/-- A rank one idempotent of `D_v` seen by `A`. -/
theorem exists_idem (hv : ¬ Z.Ram v) {A : Z.Dv v} (hA : A ≠ 0) :
    ∃ P : Z.Dv v, P * P = P ∧ (∀ r : Kv v, nrdB (P + r • (1 - P)) = r ^ 2) ∧ DomB (A * P) := by
  obtain ⟨ψ⟩ := not_isEmpty_iff.1 hv
  obtain ⟨u, w, huw, ht⟩ := exists_pair (A := ψ A) (by simpa using hA)
  refine ⟨ψ.symm (Matrix.vecMulVec u w), ?_, fun r ↦ ?_, ?_⟩
  · rw [← map_mul, Matrix.vecMulVec_mul_vecMulVec, huw, one_smul]
  · rw [← det_algEquiv ψ]; simpa using det_idem huw r
  · have e : ψ (A * ψ.symm (Matrix.vecMulVec u w)) = ψ A * Matrix.vecMulVec u w := by simp
    rw [DomB, ← trace_algEquiv ψ, ← det_algEquiv ψ, midB, ← trace_algEquiv ψ,
      ← trace_algEquiv ψ, map_pow, e]
    obtain ⟨k, hk⟩ := exists_valued_eq ht
    rw [Matrix.mul_vecMulVec, mid_vecMulVec, Matrix.det_vecMulVec, mul_zero]
    rw [Matrix.mul_vecMulVec] at hk
    exact ⟨k, hk, vdeep_zero _, vdeep_zero _⟩

/-- At a split place some `e`-th power makes `A` have a dominant eigenvalue, stably. -/
theorem exists_dom {e : ℕ} (he : e ≠ 0) (hv : ¬ Z.Ram v) {A : Z.Dv v} (hA : A ≠ 0) :
    ∃ (g : Z.Gv v) (n : ℕ), ∀ x : Z.Gv v, g⁻¹ * x ∈ Ksub Z v n → DomB (A * Z.lval x ^ e) := by
  obtain ⟨P, hP, hn, hd⟩ := exists_idem hv hA
  let W (r : Kv v) : Z.Dv v := P + r • (1 - P)
  have hW (r s : Kv v) : W r * W s = W (r * s) := by
    simp only [W, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hP,
      one_mul, mul_one, mul_smul]
    module
  have hW1 : W 1 = 1 := by simp [W]
  have hpow (r : Kv v) (n : ℕ) : W r ^ n = W (r ^ n) := by
    induction n with
    | zero => simp [hW1]
    | succ n ih => rw [pow_succ, ih, hW, pow_succ]
  have hc : Cn (depL v) (depB Z v) 0 fun r ↦ A * W r :=
    (Cn.const A).mulB ((Cn.const P).add (Cn.id'.smulB (Cn.const _)))
  obtain ⟨m, hm⟩ := ev_domB hc (by simpa [W] using hd)
  -- `t = p^(m+1)`, `r = t^3`
  set t : Kv v := (v.prime : Kv v) ^ (m + 1) with htdef
  have ht : t ≠ 0 := pow_ne_zero _ prime_ne_zero'
  have hr : VDeep v m ((t ^ 3) ^ e) := by
    have h1 : VDeep v (m + 1 : ℕ) t := by
      rw [htdef, VDeep, map_pow, valued_prime, ← exp_nsmul]; simp
    rw [← pow_mul]
    obtain ⟨j, hj⟩ : ∃ j, 3 * e = j + 1 := ⟨3 * e - 1, by omega⟩
    rw [hj, pow_succ]
    exact VDeep.mono (VDeep.mul0 (VDeep.pow (VDeep.mono h1 (by omega)) j) h1) (by omega)
  have hdom : DomB (A * W ((t ^ 3) ^ e)) := hm _ (by simpa [Dep.nb, depL] using hr)
  -- `u = t⁻² • W (t^3)` has norm `t⁻⁶ t⁶ = 1`
  have hu : nrdB ((t ^ 2)⁻¹ • W (t ^ 3)) = 1 := by
    rw [nrdB_smul, hn]; field_simp
  refine ⟨mkGv _ hu, ?_⟩
  have h0 : DomB (A * ((t ^ 2)⁻¹ • W (t ^ 3)) ^ e) := by
    rw [_root_.smul_pow, hpow, mul_smul_comm]
    exact hdom.smul (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ ht)))
  set u := (t ^ 2)⁻¹ • W (t ^ 3)
  have hc2 : Cn (depB Z v) (depB Z v) 1 fun y ↦ A * (u * y) ^ e :=
    (Cn.const A).mulB (((Cn.const u).mulB Cn.id').powB e)
  obtain ⟨n, hn'⟩ := ev_domB hc2 (by simpa using h0)
  refine ⟨n, fun x hx ↦ ?_⟩
  have := hn' _ (mem_Ksub.1 hx)
  simp only [lval_mul] at this
  rwa [show u * (Z.lval (mkGv u hu)⁻¹ * Z.lval x) = Z.lval x by
    rw [← mul_assoc, show u * Z.lval (mkGv u hu)⁻¹ = 1 from lval_mul_inv (mkGv u hu), one_mul]]
    at this

end

end CubicKernel.Core.AM
