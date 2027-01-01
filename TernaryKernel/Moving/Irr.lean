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

public import TernaryKernel.Moving.Cont

/-! # Irreducibility of the characteristic polynomial from a local condition -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Mv

noncomputable section

open TernaryKernel CoreLib OrbitLib Polynomial WithZero
open scoped Matrix

variable {Z : Setup} {v : Place}

/-- Pairs of local integers congruent modulo `v ^ n`. -/
def cgR (v : Place) (n : ℕ) : Subring (Zv v × Zv v) where
  carrier := {p | VDeep v n ((p.1 : Kv v) - p.2)}
  mul_mem' {p q} hp hq := by
    change VDeep v n ((p.1 : Kv v) * q.1 - p.2 * q.2)
    rw [show (p.1 : Kv v) * q.1 - p.2 * q.2 = (p.1 - p.2) * q.1 + p.2 * (q.1 - q.2) by ring]
    exact VDeep.add (VDeep.mul0' hp (vdeep_coe _)) (VDeep.mul0 (vdeep_coe _) hq)
  one_mem' := by change VDeep v n ((1 : Kv v) - 1); rw [sub_self]; exact vdeep_zero _
  add_mem' {p q} hp hq := by
    change VDeep v n ((p.1 : Kv v) + q.1 - (p.2 + q.2))
    rw [add_sub_add_comm]; exact VDeep.add hp hq
  zero_mem' := by change VDeep v n ((0 : Kv v) - 0); rw [sub_self]; exact vdeep_zero _
  neg_mem' {p} hp := by
    change VDeep v n (-(p.1 : Kv v) - -p.2); rw [neg_sub_neg, vdeep_swap]; exact hp

/-- Congruent integral matrices have congruent determinants. -/
theorem det_cong {n : ℕ} {A B : M3 (Kv v)} (hA : MDp v 0 A) (hB : MDp v 0 B)
    (h : MDp v n (A - B)) : VDeep v n (A.det - B.det) := by
  let P : M3 (cgR v n) := Matrix.of fun i j ↦
    ⟨(⟨A i j, mem_Zv.2 (hA i j)⟩, ⟨B i j, mem_Zv.2 (hB i j)⟩), h i j⟩
  let f : cgR v n →+* Kv v :=
    ((v.adicCompletionIntegers ℚ).subtype.comp (RingHom.fst _ _)).comp (cgR v n).subtype
  let g : cgR v n →+* Kv v :=
    ((v.adicCompletionIntegers ℚ).subtype.comp (RingHom.snd _ _)).comp (cgR v n).subtype
  have h1 : A.det = f P.det := (f.map_det P).symm
  have h2 : B.det = g P.det := (g.map_det P).symm
  rw [h1, h2]; exact P.det.2

theorem vdeep_det {A : M3 (Kv v)} (hA : MDp v 0 A) : VDeep v 0 A.det := by
  let P : M3 (Zv v) := Matrix.of fun i j ↦ ⟨A i j, mem_Zv.2 (hA i j)⟩
  have : A.det = (v.adicCompletionIntegers ℚ).subtype P.det :=
    ((v.adicCompletionIntegers ℚ).subtype.map_det P).symm
  rw [this]; exact vdeep_coe _

/-- The companion matrix of `X³ - q X - q`. -/
def cmp {F : Type} [Field F] (q : F) : M3 F := !![0, 0, q; 1, 0, q; 0, 1, 0]

theorem det_one_add_cmp {F : Type} [Field F] (q : F) : (1 + cmp q).det = 1 := by
  simp [cmp, Matrix.det_fin_three]

theorem det_sub_cmp {F : Type} [Field F] (q μ : F) :
    (Matrix.scalar (Fin 3) μ - cmp q).det = μ ^ 3 - q * μ - q := by
  simp [cmp, Matrix.det_fin_three]; ring

theorem mdp_cmp {q : Kv v} (hq : VDeep v 0 q) : MDp v 0 (cmp q) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp [cmp] <;> first | exact hq | exact vdeep_one | exact vdeep_zero _

theorem mdp_scalar {μ : Kv v} (h : VDeep v 0 μ) : MDp v 0 (Matrix.scalar (Fin 3) μ) :=
  fun i j ↦ by
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs
    exacts [h, vdeep_zero _]

theorem vdeep_neg_iff {n : ℤ} {x : Kv v} : VDeep v n (-x) ↔ VDeep v n x := by
  rw [VDeep, VDeep, Valuation.map_neg]

theorem inv_smul_sub {F : Type} [Field F] {μ : F} (h : μ ≠ 0) (M : M3 F) :
    μ⁻¹ • (Matrix.scalar (Fin 3) μ - M) = 1 - μ⁻¹ • M := by
  rw [smul_sub]; congr 1
  ext i j
  simp only [Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs
  · exact inv_mul_cancel₀ h
  · exact mul_zero _

/-- No eigenvalue near the companion matrix. -/
theorem no_eig {M : M3 (Kv v)} (hM : MDp v 2 (M - cmp (v.prime : Kv v))) (μ : Kv v) :
    (Matrix.scalar (Fin 3) μ - M).det ≠ 0 := by
  intro h0
  set q : Kv v := (v.prime : Kv v)
  have hq : VDeep v 1 q := valued_prime.le
  have hC : MDp v 0 (cmp q) := mdp_cmp (vdeep_natCast _)
  have hM0 : MDp v 0 M := by simpa using (hM.mono (by norm_num)).add hC
  have hμ : VDeep v 0 μ := by
    by_contra hn
    rw [vdeep_zero_iff, not_le] at hn
    have hμ0 : μ ≠ 0 := fun e ↦ by rw [e, map_zero] at hn; exact not_lt_zero hn
    have hi : VDeep v 1 μ⁻¹ := by
      rw [vdeep_one_iff, map_inv₀]; exact inv_lt_one_of_one_lt₀ hn
    have h1 : MDp v 1 (μ⁻¹ • M) := fun i j ↦ VDeep.mul0' hi (hM0 i j)
    have h2 : MDp v (1 : ℕ) (1 - μ⁻¹ • M - 1) := by
      rw [sub_sub_cancel_left]; exact fun i j ↦ VDeep.neg (h1 i j)
    have h3 := det_cong (n := 1) (mdp_one.sub (h1.mono zero_le_one)) mdp_one h2
    rw [← inv_smul_sub hμ0, Matrix.det_smul, h0, mul_zero, Matrix.det_one, zero_sub] at h3
    exact not_vdeep_one (map_one _) (vdeep_neg_iff.1 h3)
  have h5 : MDp v (2 : ℕ) ((Matrix.scalar (Fin 3) μ - M) - (Matrix.scalar (Fin 3) μ - cmp q)) := by
    rw [sub_sub_sub_cancel_left]; exact fun i j ↦ vdeep_swap.1 (hM i j)
  have hd := det_cong (n := 2) ((mdp_scalar hμ).sub hM0) ((mdp_scalar hμ).sub hC) h5
  rw [h0, det_sub_cmp, zero_sub] at hd
  have hd : VDeep v 2 (μ ^ 3 - q * μ - q) := vdeep_neg_iff.1 hd
  have hμ1 : VDeep v 1 μ := by
    by_contra hn
    have h1 := valued_eq_one hμ hn
    refine not_vdeep_one (x := μ ^ 3) (by rw [map_pow, h1, one_pow]) ?_
    convert VDeep.add (VDeep.add (VDeep.mono hd (by norm_num)) (VDeep.mul0' hq hμ)) hq using 1
    ring
  have h3 : VDeep v 2 (μ ^ 3) := by
    rw [pow_succ, pow_two]; exact VDeep.mul0' (VDeep.mul hμ1 hμ1) hμ
  have h4 : VDeep v 2 q := by
    convert VDeep.sub (VDeep.sub h3 (VDeep.mul hq hμ1)) hd using 1; ring
  rw [VDeep, valued_prime, exp_le_exp] at h4
  omega

/-- At an admissible place there is an integral local element all of whose nearby global
elements have irreducible characteristic polynomial. -/
theorem exists_irr (hv : Z.Adm v) : ∃ g : Z.Gv v, g ∈ Ksub v Z 0 ∧ ∀ t : Z.G,
    g⁻¹ * Z.toLoc v t ∈ Ksub v Z 2 → Irreducible (mat t).charpoly := by
  obtain ⟨r, hr⟩ := hv.2
  let E := mkModel hr hv.1
  have hr1 := valued_root (good_facts hv.1).2.1 hr
  let A : SL3 (Kv v) := ⟨1 + cmp (v.prime : Kv v), det_one_add_cmp _⟩
  have hA : ((E.e (E.e.symm A) : SL3 (Kv v)) : M3 (Kv v)) = 1 + cmp (v.prime : Kv v) := by
    rw [MulEquiv.apply_symm_apply]
  have hK : E.e.symm A ∈ Ksub v Z 0 := (E.mem_K 0 _).1 fun i j ↦ by
    rw [hA, Matrix.add_apply, add_sub_cancel_left]; exact mdp_cmp (vdeep_natCast _) i j
  refine ⟨_, hK, fun t ht ↦ irreducible_of_degree_le_three_of_not_isRoot
    (by rw [Matrix.charpoly_natDegree_eq_dim]; simp) fun l hl ↦ ?_⟩
  let f : Z.K →+* Kv v := (evH r hr).comp (Z.loc v)
  have hB : ((E.e (Z.toLoc v t) : SL3 (Kv v)) : M3 (Kv v)) = (mat t).map f := by
    ext i j
    rw [E.e_eq, lval_toLoc hv.1.1]; rfl
  have hn : MDp v 2 ((mat t).map f - (1 + cmp (v.prime : Kv v))) := by
    have := (E.mem_K 2 _).2 ht
    rw [map_mul, map_inv] at this
    have h0 : MDp v 0 (1 + cmp (v.prime : Kv v)) := mdp_one.add (mdp_cmp (vdeep_natCast _))
    have h1 : MDp v (2 : ℕ) (((E.e (E.e.symm A))⁻¹ * E.e (Z.toLoc v t) : SL3 (Kv v)) - 1) := this
    have h2 := h0.mul0 h1
    rw [← hA, mul_sub, mul_one, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left, hA,
      hB] at h2
    exact h2
  rw [sub_add_eq_sub_sub] at hn
  refine no_eig hn (f l - 1) ?_
  have : (Matrix.scalar (Fin 3) (f l - 1) - ((mat t).map f - 1)) =
      (Matrix.scalar (Fin 3) l - mat t).map f := by
    rw [map_sub, map_one, sub_sub_sub_cancel_right, Matrix.map_sub _ (map_sub f)]
    congr 1
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> simp
  rw [this, det_map', ← Matrix.eval_charpoly, hl.eq_zero, map_zero]

end

end TorusLib.Mv
