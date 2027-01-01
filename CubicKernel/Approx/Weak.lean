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
public import CubicKernel.Approx.Wang
public import CubicKernel.Approx.Reduce
public import CubicKernel.Group.SL3

@[expose] public section

/-! # Weak approximation for `SL₁(D)` -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## The system of local groups -/

theorem exists_conj_Ksub (g : Z.Gv v) (n : ℕ) :
    ∃ n', ∀ u ∈ Ksub Z v n', g⁻¹ * u * g ∈ Ksub Z v n := by
  obtain ⟨k, hk⟩ := exists_dp_linear' (LinearMap.mulLeftRight (Kv v) (Z.lval g⁻¹, Z.lval g))
  refine ⟨n + k, fun u hu ↦ ?_⟩
  have := hk _ _ (mem_Ksub.1 hu)
  rw [show ((n + k : ℕ) : ℤ) - k = n by push_cast; ring] at this
  rw [mem_Ksub]
  convert this using 1
  simp only [lval_mul, LinearMap.mulLeftRight_apply, mul_sub, sub_mul, mul_one, lval_inv_mul]

theorem finite_not_Ksub (x : Z.G) : {v : Place | Z.toLoc v x ∉ Ksub Z v 0}.Finite :=
  (finite_not_dp (val x)).subset fun v hv h ↦ hv (mem_Ksub0.2 h)

variable (Z) in
/-- `G(ℚ)` inside the product of the `G_v`. -/
def sys : Sys Place Z.G Z.Gv where
  f := Z.toLoc
  K := Ksub Z
  anti _ _ _ h := Ksub_anti h
  conj _ := exists_conj_Ksub
  ae := finite_not_Ksub

/-! ## Commutators -/

theorem nrdQ_inv {x : Z.D} (hx : x ≠ 0) : nrdQ x⁻¹ = (nrdQ x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hx, map_one])

theorem inv_eq_adj {x : Z.D} (hx : x ≠ 0) : x⁻¹ = (nrdQ x)⁻¹ • adj x := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_smul_comm, mul_adj, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀
    (nrdQ_eq_zero.not.2 hx)]

/-- The commutator `a b a⁻¹ b⁻¹` in `G(ℚ)`. -/
def cmG {a b : Z.D} (ha : a ≠ 0) (hb : b ≠ 0) : Z.G :=
  mkG (a * b * a⁻¹ * b⁻¹) (by
    have h1 := nrdQ_eq_zero.not.2 ha
    have h2 := nrdQ_eq_zero.not.2 hb
    simp only [map_mul, nrdQ_inv ha, nrdQ_inv hb]; field_simp)

/-- The commutator `a b a⁻¹ b⁻¹` in `G_v`. -/
def cmL (a b : (Z.Dv v)ˣ) : Z.Gv v :=
  mkGv (a * b * a⁻¹ * b⁻¹ : (Z.Dv v)ˣ).1 (by
    have h1 := (a.isUnit.map nrdB).ne_zero
    have h2 := (b.isUnit.map nrdB).ne_zero
    have e1 : nrdB (a⁻¹).1 = (nrdB a.1)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul]; simp)
    have e2 : nrdB (b⁻¹).1 = (nrdB b.1)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul]; simp)
    simp only [Units.val_mul, map_mul, e1, e2]; field_simp)

theorem valued_eq_of_near {x y : Kv v} {k : ℤ} (hx : Valued.v x = exp (-k))
    (h : VDeep v (k + 1) (y - x)) : Valued.v y = exp (-k) := by
  have : Valued.v (y - x) < Valued.v x := by
    rw [hx]; exact lt_of_le_of_lt h (exp_lt_exp.2 (by omega))
  rw [← add_sub_cancel x y, Valuation.map_add_eq_of_lt_left _ this, hx]

theorem dp_mul_near {n : ℤ} {a b a' b' : Z.Dv v} (ha : Dp v 0 a) (hb' : Dp v 0 b')
    (h1 : Dp v n (a' - a)) (h2 : Dp v n (b' - b)) : Dp v n (a' * b' - a * b) := by
  rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by noncomm_ring]
  exact (h1.mul0' hb').add (ha.mul0 h2)

theorem Dp.of_near {n : ℕ} {x y : Z.Dv v} (hx : Dp v 0 x) (h : Dp v n (y - x)) : Dp v 0 y := by
  simpa using (h.mono (Int.natCast_nonneg n)).add hx

/-- Continuity of the commutator at integral points. -/
theorem cm_cont (a b : (Z.Dv v)ˣ) (ha : Dp v 0 a.1) (hb : Dp v 0 b.1) (n : ℕ) :
    ∃ m : ℕ, ∀ (a' b' : Z.D), Dp v m (Z.loc v a' - a.1) →
      Dp v m (Z.loc v b' - b.1) → ∃ (ha' : a' ≠ 0) (hb' : b' ≠ 0),
        (cmL a b)⁻¹ * Z.toLoc v (cmG ha' hb') ∈ Ksub Z v n := by
  obtain ⟨c, hc⟩ := exists_coeffs_cont (Z := Z) (v := v)
  obtain ⟨k, hk⟩ := exists_valued_eq ((a * b).isUnit.map nrdB).ne_zero
  obtain ⟨l, hl⟩ := exists_dp (Z.lval (cmL a b)⁻¹)
  obtain ⟨l', hl'⟩ := exists_dp (Z.lval (cmL a b))
  set g := Z.lval (cmL a b) with hg
  have hk0 : 0 ≤ k := by
    have := (ha.mul' hb).coeffs.2
    rw [VDeep, show a.1 * b.1 = (a * b).1 from rfl, hk] at this
    simpa using this
  set M : ℕ := n + k.toNat + l + l' + c + 1 with hM
  refine ⟨M, fun a' b' h1 h2 ↦ ?_⟩
  set A := Z.loc v a'
  set B := Z.loc v b'
  have hA : Dp v 0 A := ha.of_near h1
  have hB : Dp v 0 B := hb.of_near h2
  have hN : VDeep v (M - c) (nrdB (B * A) - nrdB (a * b).1) := by
    have n1 := (hc M _ _ ha h1).2
    have n2 := (hc M _ _ hb h2).2
    rw [Units.val_mul, map_mul, map_mul, show nrdB B * nrdB A - nrdB a.1 * nrdB b.1 =
      (nrdB A - nrdB a.1) * nrdB B + nrdB a.1 * (nrdB B - nrdB b.1) by ring]
    exact VDeep.add (VDeep.mul0' n1 hB.coeffs.2) (VDeep.mul0 ha.coeffs.2 n2)
  have hN' := valued_eq_of_near hk (VDeep.mono hN (by omega))
  have hne : nrdB (B * A) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hN'; exact exp_ne_zero hN'.symm
  have ha' : a' ≠ 0 := fun h0 ↦ hne (by simp [A, h0, nrdB_zero])
  have hb' : b' ≠ 0 := fun h0 ↦ hne (by simp [B, h0, nrdB_zero])
  refine ⟨ha', hb', ?_⟩
  set g' := Z.loc v (val (cmG ha' hb')) with hg'
  have e : g * (b.1 * a.1) = a.1 * b.1 := by
    exact congrArg Units.val (show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group)
  have e' : g' * (B * A) = A * B := by
    simp only [hg', A, B, ← map_mul, cmG, val_mkG]
    congr 1; simp [mul_assoc, ha', hb']
  have d1 : Dp v (M - l') ((g' - g) * (B * A)) := by
    rw [sub_mul, e', show A * B - g * (B * A) = (A * B - a.1 * b.1) - g * (B * A - b.1 * a.1) by
      rw [mul_sub, e]; abel]
    refine ((dp_mul_near ha hB h1 h2).mono (by omega)).sub ?_
    exact (hl'.mul (dp_mul_near hb hA h2 h1)).mono (by omega)
  have d2 : Dp v (k + (n + l)) (nrdB (B * A) • (g' - g)) := by
    have := d1.mul0' (hB.mul' hA).adj
    rw [mul_assoc, mul_adjB, ← Algebra.commutes, ← Algebra.smul_def] at this
    exact this.mono (by omega)
  have d3 : Dp v (n + l) (g' - g) := fun i ↦
    (vdeep_mul_of_eq hN').1 (by simpa using d2 i)
  rw [mem_Ksub, lval_mul, ← lval_inv_mul (cmL a b), ← mul_sub]
  exact (hl.mul d3).mono (by omega)

/-- Scaling a unit into the local order does not change commutators. -/
theorem exists_scale (a : (Z.Dv v)ˣ) : ∃ a' : (Z.Dv v)ˣ, Dp v 0 a'.1 ∧
    (∀ b, cmL a' b = cmL a b) ∧ ∀ b, cmL b a' = cmL b a := by
  obtain ⟨k, hk⟩ := exists_dp a.1
  have h0 : (v.prime : Kv v) ^ k ≠ 0 := pow_ne_zero _ prime_ne_zero'
  let s : (Z.Dv v)ˣ := Units.map (algebraMap (Kv v) (Z.Dv v)).toMonoidHom (Units.mk0 _ h0)
  have hs : ∀ u : (Z.Dv v)ˣ, s * u = u * s := fun u ↦ Units.ext (Algebra.commutes _ _)
  refine ⟨s * a, ?_, fun b ↦ lval_inj ?_, fun b ↦ lval_inj ?_⟩
  · change Dp v 0 (algebraMap (Kv v) _ ((v.prime : Kv v) ^ k) * a.1)
    rw [← Algebra.smul_def]; simpa using (dp_pow_smul (m := k)).2 hk
  · have : s * a * b * (s * a)⁻¹ * b⁻¹ = a * b * a⁻¹ * b⁻¹ := by
      rw [mul_inv_rev, show s * a * b * (a⁻¹ * s⁻¹) = s * (a * b * a⁻¹) * s⁻¹ by group, hs,
        mul_inv_cancel_right]
    have hh := congrArg (fun u : (Z.Dv v)ˣ ↦ (u : Z.Dv v)) this
    exact hh
  · have : b * (s * a) * b⁻¹ * (s * a)⁻¹ = b * a * b⁻¹ * a⁻¹ := by
      rw [mul_inv_rev, ← mul_assoc b, ← hs b,
        show s * b * a * b⁻¹ * (a⁻¹ * s⁻¹) = s * (b * a * b⁻¹ * a⁻¹) * s⁻¹ by group, hs,
        mul_inv_cancel_right]
    have hh := congrArg (fun u : (Z.Dv v)ˣ ↦ (u : Z.Dv v)) this
    exact hh

/-! ## Weak approximation -/

open Classical in
/-- The closure of `G(ℚ)` in `∏_{v ∈ T} G_v`. -/
def wcl (Z : Setup) (T : Finset Place) : Subgroup (∀ v, Z.Gv v) where
  carrier := {x | ∀ n, ∃ r : Z.G, (sys Z).Close T n x r}
  one_mem' n := ⟨1, fun v _ ↦ by simp⟩
  mul_mem' {x y} hx hy n := by
    obtain ⟨n', hn'⟩ := Sys.exists_conj (X := sys Z) T y n
    obtain ⟨r, hrx⟩ := hx n'
    obtain ⟨s, hsy⟩ := hy n
    refine ⟨r * s, fun v hv ↦ ?_⟩
    have := mul_mem (hn' v hv _ (hrx v hv)) (hsy v hv)
    convert this using 1
    simp [mul_assoc]
  inv_mem' {x} hx n := by
    obtain ⟨n', hn'⟩ := Sys.exists_conj (X := sys Z) T x⁻¹ n
    obtain ⟨r, hrx⟩ := hx n'
    refine ⟨r⁻¹, fun v hv ↦ ?_⟩
    have := hn' v hv _ (inv_mem (hrx v hv))
    convert this using 1
    simp [mul_assoc]

theorem cmL_one : cmL (1 : (Z.Dv v)ˣ) 1 = 1 := lval_inj (by simp [cmL])

open Classical in
theorem cmL_mem_wcl (T : Finset Place) (v : Place) (a b : (Z.Dv v)ˣ) :
    Pi.mulSingle v (cmL a b) ∈ wcl Z T := by
  intro n
  obtain ⟨a', ha', ea, -⟩ := exists_scale a
  obtain ⟨b', hb', -, eb⟩ := exists_scale b
  let A : ∀ w, (Z.Dv w)ˣ := Pi.mulSingle v a'
  let B : ∀ w, (Z.Dv w)ˣ := Pi.mulSingle v b'
  have hA : ∀ w, Dp w 0 (A w).1 := fun w ↦ by
    by_cases h : w = v
    · subst h; simpa [A] using ha'
    · simpa [A, h] using dp_one
  have hB : ∀ w, Dp w 0 (B w).1 := fun w ↦ by
    by_cases h : w = v
    · subst h; simpa [B] using hb'
    · simpa [B, h] using dp_one
  have hE : ∀ w, (Pi.mulSingle v (cmL a b) : ∀ w, Z.Gv w) w = cmL (A w) (B w) := fun w ↦ by
    by_cases h : w = v
    · subst h; simp [A, B, ea, eb]
    · simp [A, B, h, cmL_one]
  choose m hm using fun w ↦ cm_cont (A w) (B w) (hA w) (hB w) n
  obtain ⟨x, -, hx⟩ := exists_approx (insert v T) (fun w ↦ (A w).1) (fun w _ ↦ hA w) m
  obtain ⟨y, -, hy⟩ := exists_approx (insert v T) (fun w ↦ (B w).1) (fun w _ ↦ hB w) m
  have sw : ∀ {w : Place} {k : ℤ} {p q : Z.Dv w}, Dp w k (p - q) → Dp w k (q - p) :=
    fun h ↦ by simpa using h.neg
  obtain ⟨hx0, hy0, -⟩ := hm v x y (sw (hx v (by simp))) (sw (hy v (by simp)))
  refine ⟨cmG hx0 hy0, fun w hw ↦ ?_⟩
  rw [hE]
  obtain ⟨_, _, h⟩ := hm w x y (sw (hx w (by simp [hw]))) (sw (hy w (by simp [hw])))
  exact h

/-- A subgroup of `G_v` containing all commutators of units is everything. -/
theorem eq_top_of_cmL (H : Subgroup (Z.Gv v)) (hH : ∀ a b, cmL a b ∈ H) : H = ⊤ := by
  by_cases hv : ¬ Z.Ram v
  · obtain ⟨ψ⟩ := not_isEmpty_iff.1 hv
    let f : SL3 (Kv v) →* Z.Gv v := (modelEquiv ψ).symm.toMonoidHom
    have : commutator (SL3 (Kv v)) ≤ H.comap f := Subgroup.commutator_le.2 fun p _ q _ ↦ by
      have := hH (f p).1 (f q).1
      have e : cmL (f p).1 (f q).1 = f (p * q * p⁻¹ * q⁻¹) := lval_inj (by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]; rfl)
      rwa [e] at this
    rw [CubicKernel.Layers.sl3_commutator_eq_top] at this
    refine eq_top_iff.2 fun g _ ↦ ?_
    simpa [f] using this (Subgroup.mem_top (modelEquiv ψ g))
  · refine eq_top_iff.2 fun g _ ↦ ?_
    obtain ⟨c, u, e⟩ := exists_comm_of_ram (not_not.1 hv) g.1 (nrdB_lval g)
    have := hH c⁻¹ u
    have e' : cmL c⁻¹ u = g := lval_inj (by
      change _ = (g : (Z.Dv v)ˣ).1
      rw [e]; simp [cmL])
    rwa [e'] at this

open Classical in
/-- **Weak approximation.** -/
theorem weak : (sys Z).Weak := by
  intro T g n
  have key : ∀ W : Finset Place, (fun v ↦ if v ∈ W then g v else 1) ∈ wcl Z T := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact one_mem (wcl Z T)
    | insert v W hvW ih =>
      have := eq_top_of_cmL ((wcl Z T).comap (MonoidHom.mulSingle Z.Gv v)) (cmL_mem_wcl T v)
      have hv : Pi.mulSingle v (g v) ∈ wcl Z T :=
        (this ▸ Subgroup.mem_top (g v) : g v ∈ (wcl Z T).comap (MonoidHom.mulSingle Z.Gv v))
      convert mul_mem hv ih using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvW]
      · simp [hw]
  obtain ⟨r, hr⟩ := key T n
  exact ⟨r, fun v hv ↦ by simpa [hv] using hr v hv⟩

end

end CubicKernel.Arith
