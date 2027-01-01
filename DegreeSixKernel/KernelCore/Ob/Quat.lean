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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Ob.PlaceApi
public import DegreeSixKernel.CubicSupply.Ob.Mod
public import DegreeSixKernel.LayerExclusion.Ar.Emb
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! The quaternion model over a cubic subfield. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField DegreeSixKernel KernelCore KernelCore.Ord KernelCore.AM CubicSupply.Ob CubicSupply.Sup

noncomputable section
/-! ## Abstract quaternion identities -/

section Abs
variable {D : Type} [DivisionRing D]

/-- The relations of a quaternion model. -/
structure QR (s a a' j : D) : Prop where
  s0 : s ≠ 0
  j0 : j ≠ 0
  as : a * s = s * a
  as' : a' * s = s * a'
  js : j * s = -(s * j)
  ja : j * a = a' * j
  ja' : j * a' = a * j
  aa : a * a' = a' * a

namespace QR
variable {s a a' j : D} (Q : QR s a a' j)
include Q

theorem mul1 : (a + j) * (a' - j) = a * a' - j * j := by
  rw [add_mul, mul_sub, mul_sub, Q.ja']; abel

theorem mul2 : (a + j) * (a' + j) = a * a' + j * j + (a * j + a * j) := by
  rw [add_mul, mul_add, mul_add, Q.ja']; abel

theorem mul3 : (a - j) * (a' - j) = a * a' + j * j - (a * j + a * j) := by
  rw [sub_mul, mul_sub, mul_sub, Q.ja']; abel

theorem sw1 : s * (a' - j) = (a' + j) * s := by
  rw [mul_sub, add_mul, Q.js, Q.as']; abel

theorem sw2 : s * (a + j) = (a - j) * s := by
  rw [mul_add, sub_mul, Q.js, Q.as]; abel

theorem t_eq (h : (a + j) * (a' - j) = 1) :
    (a + j) * s * (a + j)⁻¹ * s⁻¹ = a * a' + j * j + (a * j + a * j) := by
  rw [inv_eq_of_mul_eq_one_right h, mul_assoc (a + j), Q.sw1, ← mul_assoc,
    mul_inv_cancel_right₀ Q.s0, Q.mul2]

theorem tinv_eq (h : (a + j) * (a' - j) = 1) :
    ((a + j) * s * (a + j)⁻¹ * s⁻¹)⁻¹ = a * a' + j * j - (a * j + a * j) := by
  have h' : (a + j)⁻¹ = a' - j := inv_eq_of_mul_eq_one_right h
  rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, h', ← mul_assoc, ← mul_assoc,
    Q.sw2, mul_assoc (a - j), mul_inv_cancel₀ Q.s0, mul_one, Q.mul3]

theorem nrd_one {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ν : D →* K)
    (hpos : ∀ x, x ≠ 0 → 0 < ν x) (ha0 : a ≠ 0) (h : (a + j) * (a' - j) = 1) : ν (a + j) = 1 := by
  have hs : ν s ≠ 0 := (hpos _ Q.s0).ne'
  have hj : ν j ≠ 0 := (hpos _ Q.j0).ne'
  have h1 : ν (a - j) = ν (a + j) := mul_right_cancel₀ hs (by
    rw [← map_mul, ← Q.sw2, map_mul, mul_comm])
  have h2 : ν a' = ν a := mul_right_cancel₀ hj (by rw [← map_mul, ← Q.ja, map_mul, mul_comm])
  have h3 : (a - j) * a' = a * (a' - j) := by rw [sub_mul, mul_sub, Q.ja']
  have h4 : ν (a' - j) = ν (a + j) := mul_left_cancel₀ (hpos a ha0).ne' (by
    rw [← map_mul, ← h3, map_mul, h1, h2, mul_comm])
  have h5 : ν (a + j) * ν (a + j) = 1 := by
    have := congrArg ν h
    rwa [map_mul, h4, map_one] at this
  have h6 : 0 < ν (a + j) := hpos _ fun h0 ↦ by rw [h0, zero_mul] at h; exact zero_ne_one h
  rcases mul_self_eq_one_iff.1 h5 with h7 | h7
  · exact h7
  · rw [h7] at h6; linarith

end QR
end Abs

/-! ## The subfield `L(√r)` -/

variable {Z : Setup} {I : Invol Z} {L : Type} [Field L] [NumberField L]

theorem not_sq_r (I : Invol Z) (h3 : Module.finrank ℚ L = 3) : ¬ IsSquare (I.r : L) := by
  rintro ⟨t, ht⟩
  have h := congrArg (Algebra.norm ℚ) ht
  rw [map_mul, ← map_intCast (algebraMap ℚ L), Algebra.norm_algebraMap, h3] at h
  have hr : (I.r : ℚ) < 0 := Int.cast_lt_zero.2 I.neg
  have : (I.r : ℚ) ^ 3 < 0 := Odd.pow_neg (by decide) hr
  nlinarith [mul_self_nonneg (Algebra.norm ℚ t)]

/-- The embedding of `L(√r)` in `D`. -/
def eH (ψ : L →ₐ[ℚ] Z.D) (cs : ∀ y, Commute (ψ y) I.s) : EE I L →+* Z.D where
  toFun z := ψ z.re + ψ z.im * I.s
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' z u := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, add_mul]; abel
  map_mul' z u := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_intCast,
      zero_mul, add_zero, mul_add, add_mul]
    have e1 : ψ z.im * I.s * ψ u.re = ψ z.im * ψ u.re * I.s := by
      rw [mul_assoc, ← (cs _).eq, mul_assoc]
    have e2 : ψ z.im * I.s * (ψ u.im * I.s) = (I.r : Z.D) * ψ z.im * ψ u.im := by
      rw [mul_assoc, ← mul_assoc I.s, ← (cs _).eq, mul_assoc _ I.s, I.sq,
        (Int.commute_cast (ψ u.im) I.r).eq, ← mul_assoc, (Int.commute_cast _ I.r).eq]
    rw [e1, e2]; simp only [mul_assoc]
    abel

/-- Conjugation of `L(√r)`. -/
def cH (r : ℤ) : QE r L →+* QE r L where
  toFun := cjq
  map_one' := cjq_one
  map_mul' := cjq_mul
  map_zero' := QuadraticAlgebra.ext rfl neg_zero
  map_add' := cjq_add

section E
variable (ψ : L →ₐ[ℚ] Z.D) (cs : ∀ y, Commute (ψ y) I.s)

theorem eH_apply (z : EE I L) : eH ψ cs z = ψ z.re + ψ z.im * I.s := rfl

theorem eH_of (x : L) : eH ψ cs (ofq x) = ψ x := by simp [eH_apply, ofq_re, ofq_im]

theorem eH_om : eH ψ cs omq = I.s := by simp [eH_apply, omq]

theorem eH_cs (z : EE I L) : Commute (eH ψ cs z) I.s :=
  (cs _).add_left ((cs _).mul_left (Commute.refl _))

theorem eH_c (z : EE I L) (y : L) : Commute (ψ y) (eH ψ cs z) := by
  rw [← eH_of ψ cs]; exact (Commute.all _ _).map _

theorem eH_norm (z : EE I L) : eH ψ cs z * eH ψ cs (cjq z) = ψ (nmq z) := by
  rw [← map_mul, mul_cjq, eH_of]

variable {ψ cs} {j : Z.D}

theorem j_eH (cj : ∀ y, Commute (ψ y) j) (hj : AntiS I j) (z : EE I L) :
    j * eH ψ cs z = eH ψ cs (cjq z) * j := by
  have hj : j * I.s = -(I.s * j) := hj
  simp only [eH_apply, cjq, map_neg, mul_add, add_mul, neg_mul]
  rw [← (cj _).eq, ← mul_assoc, ← (cj _).eq, mul_assoc, hj, mul_neg, mul_assoc]

theorem anti_eH (hj : AntiS I j) (z : EE I L) : AntiS I (eH ψ cs z * j) := by
  have hj : j * I.s = -(I.s * j) := hj
  rw [AntiS, mul_assoc, hj, mul_neg, ← mul_assoc, (eH_cs ψ cs z).eq, mul_assoc]

theorem sq_eH (cj : ∀ y, Commute (ψ y) j) (hj : AntiS I j) {β : L} (hb : j * j = ψ β)
    (z : EE I L) : eH ψ cs z * j * (eH ψ cs z * j) = ψ (nmq z * β) := by
  rw [← mul_assoc, mul_assoc (eH ψ cs z), j_eH cj hj, ← mul_assoc, eH_norm, mul_assoc, hb,
    map_mul]

theorem comm_eH (cj : ∀ y, Commute (ψ y) j) (z : EE I L) (y : L) :
    Commute (ψ y) (eH ψ cs z * j) := (eH_c ψ cs z y).mul_right (cj y)

/-- `z = z'` when `z` equals its conjugate. -/
theorem fixed_eH {z : EE I L} (h : eH ψ cs (cjq z) = eH ψ cs z) : eH ψ cs z = ψ z.re := by
  have h1 : ψ z.im * I.s + ψ z.im * I.s = 0 := by
    simp only [eH_apply, cjq, map_neg, neg_mul] at h
    rw [← sub_eq_zero.2 h.symm]; abel
  have h2 : ψ z.im = 0 := by
    have h3 : ψ (2 * z.im) * I.s = 0 := by rw [two_mul, map_add, add_mul, h1]
    exact (map_eq_zero ψ).2 ((mul_eq_zero.1 ((map_eq_zero ψ).1
      ((mul_eq_zero.1 h3).resolve_right (s_ne I)))).resolve_left two_ne_zero)
  rw [eH_apply, h2, zero_mul, add_zero]

/-- Facts about a maximal subfield given by a ring homomorphism. -/
theorem max_facts {E : Type} [Field E] [NumberField E] (h6 : Module.finrank ℚ E = 6)
    (f : E →+* Z.D) (c : E →+* E) :
    (∀ x, (∀ z, f z * x = x * f z) → ∃ z, f z = x) ∧
      ∃ j : Z.D, j ≠ 0 ∧ ∀ z, j * f z = f (c z) * j := by
  refine ⟨fun x hx ↦ Loc.mem_range_of_commute f.toRatAlgHom (by
    rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank, Z.six, h6]) hx, ?_⟩
  obtain ⟨u, hu⟩ := Loc.exists_conj_emb f.toRatAlgHom (f.comp c).toRatAlgHom
  refine ⟨u, u.ne_zero, fun z ↦ ?_⟩
  change _ = (f.comp c).toRatAlgHom z * _
  rw [hu, Units.inv_mul_cancel_right]; rfl

variable (ψ cs)

/-- The centralizer of `L(√r)` and an element inducing its conjugation. -/
theorem eH_facts (h3 : Module.finrank ℚ L = 3) :
    (∀ x, Commute x I.s → (∀ y, Commute (ψ y) x) → ∃ z, eH ψ cs z = x) ∧
      ∃ j : Z.D, j ≠ 0 ∧ AntiS I j ∧ ∀ y, Commute (ψ y) j := by
  have : Fact (¬ IsSquare (I.r : L)) := ⟨not_sq_r I h3⟩
  have : NumberField (QuadraticAlgebra L (I.r : L) 0) := NumberField.of_module_finite L _
  have h6 : Module.finrank ℚ (QuadraticAlgebra L (I.r : L) 0) = 6 := by
    rw [← Module.finrank_mul_finrank ℚ L (QuadraticAlgebra L (I.r : L) 0), h3,
      QuadraticAlgebra.finrank_eq_two]
  obtain ⟨H1, j, hj, key⟩ := max_facts (E := QuadraticAlgebra L (I.r : L) 0) h6 (eH ψ cs) (cH I.r)
  have key : ∀ z, j * eH ψ cs z = eH ψ cs (cjq z) * j := key
  refine ⟨fun x hx hc ↦ H1 x fun z ↦ ((hc _).add_left ((hc _).mul_left hx.symm)).eq,
    j, hj, ?_, fun y ↦ ?_⟩
  · have := key omq
    rw [eH_om, show cjq (omq : EE I L) = -omq from QuadraticAlgebra.ext neg_zero.symm rfl,
      map_neg, eH_om, neg_mul] at this
    exact this
  · have := key (ofq y)
    rw [cjq_ofq, eH_of] at this
    exact this.symm

/-- The square of `j` lies in `L`. -/
theorem exists_sq_j (cs : ∀ y, Commute (ψ y) I.s) (h3 : Module.finrank ℚ L = 3) (hj0 : j ≠ 0) (hj : AntiS I j)
    (cj : ∀ y, Commute (ψ y) j) : ∃ β : Lˣ, j * j = ψ β := by
  have hc : Commute (j * j) I.s := Anti.comm hj hj
  obtain ⟨z, hz⟩ := (eH_facts ψ cs h3).1 (j * j) hc fun y ↦ (cj y).mul_right (cj y)
  have h1 : eH ψ cs (cjq z) = eH ψ cs z := mul_right_cancel₀ hj0 (by
    rw [← j_eH cj hj, hz, mul_assoc])
  have h2 : j * j = ψ z.re := hz.symm.trans (fixed_eH h1)
  exact ⟨Units.mk0 _ fun h0 ↦ mul_ne_zero hj0 hj0 (by rw [h2]; simp [show z.re = 0 from h0]), h2⟩

theorem nmq_mk (x y : L) : nmq (⟨x, y⟩ : EE I L) = x ^ 2 - I.r * y ^ 2 := by
  simp only [nmq]; ring

/-- **The quaternion model.** -/
theorem exists_qmod (cs : ∀ y, Commute (ψ y) I.s) {f : Cub} {w : 𝓞 L} (F : Cf f L w) (hw : (w : L) ≠ 0)
    (hh : 1 + (w : L) ≠ 0) (hj : AntiS I j) (cj : ∀ y, Commute (ψ y) j) (hjj : j * j = ψ w)
    {A : EE I L} (hA : nmq A = 1 + (w : L)) :
    ∃ M : QMod I w, M.ψ = ψ ∧ M.a = eH ψ cs A ∧ M.j = j := by
  have hj0 : j ≠ 0 := fun h ↦ emb_ne ψ hw (by rw [← hjj, h, zero_mul])
  have hn : eH ψ cs A * eH ψ cs (cjq A) = ψ (1 + (w : L)) := by rw [eH_norm, hA]
  have Q : QR I.s (eH ψ cs A) (eH ψ cs (cjq A)) j :=
    ⟨s_ne I, hj0, (eH_cs ψ cs A).eq, (eH_cs ψ cs _).eq, hj, j_eH cj hj A,
      by rw [j_eH cj hj, cjq_cjq], ((Commute.all _ _).map (eH ψ cs)).eq⟩
  have h1 : (eH ψ cs A + j) * (eH ψ cs (cjq A) - j) = 1 := by
    rw [Q.mul1, hn, hjj, map_add, map_one, add_sub_cancel_right]
  have ha0 : eH ψ cs A ≠ 0 := fun h ↦ emb_ne ψ hh (by rw [← hn, h, zero_mul])
  let g := mkG _ (Q.nrd_one nrdQ (fun _ ↦ nrdQ_pos) ha0 h1)
  have hg : val g = eH ψ cs A + j := rfl
  have ht : I.tOf g = (eH ψ cs A + j) * I.s * (eH ψ cs A + j)⁻¹ * I.s⁻¹ := by
    rw [Invol.tOf, Ord.val_inv, hg]
  have cen : ∀ x, Commute x I.s → Commute x (ψ w) → ∃ z, eH ψ cs z = x := fun x h1 h2 ↦
    (eH_facts ψ cs F.deg).1 x h1 (F.comm ψ h2.symm)
  refine ⟨⟨ψ, eH ψ cs A, eH ψ cs (cjq A), j, g, cs, eH_c ψ cs A, cj, eH_cs ψ cs A, hj,
    j_eH cj hj A, hn, hjj, hg, ?_, ?_, fun x h1 h2 ↦ ?_, fun x h1 h2 h3 ↦ ?_⟩, rfl, rfl, rfl⟩
  · rw [Ord.val_inv, hg]; exact inv_eq_of_mul_eq_one_right h1
  · have e : 2 + (ψ (1 + (w : L)) + ψ w + (eH ψ cs A * j + eH ψ cs A * j)) +
        (ψ (1 + (w : L)) + ψ w - (eH ψ cs A * j + eH ψ cs A * j)) = ψ (4 * (1 + (w : L))) := by
      rw [show (4 : L) * (1 + w) = 2 + (1 + w + w) + (1 + w + w) by ring]
      simp only [map_add, map_ofNat]; abel
    rw [Invol.hOf, ht, Q.tinv_eq h1, Q.t_eq h1, hn, hjj, e, map_mul, map_ofNat,
      Algebra.smul_def, ← mul_assoc, show (4 : Z.D) = algebraMap ℚ Z.D 4 from (map_ofNat _ 4).symm,
      ← map_mul]
    norm_num
  · obtain ⟨z, rfl⟩ := cen x h1 h2
    exact ⟨_, _, rfl⟩
  · obtain ⟨z, rfl⟩ := cen x h1 h2
    exact ⟨_, fixed_eH (mul_right_cancel₀ hj0 (by rw [← j_eH cj hj, h3.eq]))⟩

end E

end

end KernelCore.Ob
end
