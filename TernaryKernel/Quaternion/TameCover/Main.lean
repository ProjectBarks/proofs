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

public import TernaryKernel.Quaternion.TameCover.Cocycle
public import TernaryKernel.Quaternion.TameCover.Recip
public import TernaryKernel.Quaternion.Inputs.Defs
public import TernaryKernel.Quaternion.Local.Adic

/-!
# Local covers of `G_v` at good places

Transport of the cocycle description of a tame cover of `SL₂(k_v)` along a matrix model of
`D_v`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace QTameCover

open Full.Local
open Full (Setup Kv Place Quat nrd trd MatModel VUnit VDeep resCard)
open QInputs (Cover LocData LocExt TameSym Good Bg telt IsConj)

/-! ### The symbol on all of `F` -/

section Sym

variable {F : Type} [Field F] [LField F] {n : ℕ}

open Classical in
/-- The unit of `F` given by `x`, or `1` if `x = 0`. -/
def toU (x : F) : Fˣ := if h : x = 0 then 1 else Units.mk0 x h

theorem coe_toU {x : F} (h : x ≠ 0) : (toU x : F) = x := by rw [toU, dite_eq_right h]; rfl

theorem toU_coe (x : Fˣ) : toU (x : F) = x := Units.ext (coe_toU x.ne_zero)

theorem toU_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : toU (x * y) = toU x * toU y :=
  Units.ext (by rw [Units.val_mul, coe_toU hx, coe_toU hy, coe_toU (mul_ne_zero hx hy)])

/-- A traceless matrix whose square is the scalar `d`. -/
theorem gen_of {J : M2 F} {d : F} (htr : J.trace = 0) (hsq : J * J = d • (1 : M2 F)) :
    Gen J d := by
  rw [Matrix.trace_fin_two] at htr
  have := congrFun (congrFun hsq 0) 0
  rw [mapp] at this
  refine ⟨by linear_combination htr, ?_⟩
  simp at this
  linear_combination this

/-- A matrix with nonzero trace whose square is a scalar is itself scalar. -/
theorem trace_eq_zero_of {J : M2 F} {d : F} (hsq : J * J = d • (1 : M2 F))
    (hns : ¬ IsSquare d) : J.trace = 0 := by
  have e00 := congrFun (congrFun hsq 0) 0
  have e01 := congrFun (congrFun hsq 0) 1
  have e10 := congrFun (congrFun hsq 1) 0
  have e11 := congrFun (congrFun hsq 1) 1
  simp [mapp] at e00 e01 e10 e11
  rw [Matrix.trace_fin_two]
  by_contra ht
  have h01 : J 0 1 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * J 0 1 = 0 by
    linear_combination e01)).resolve_left ht
  have h00 : J 0 0 = J 1 1 := sub_eq_zero.1 ((mul_eq_zero.1
    (show (J 0 0 + J 1 1) * (J 0 0 - J 1 1) = 0 by linear_combination e00 - e11)).resolve_left ht)
  exact hns ⟨J 0 0, by linear_combination -e00 + J 1 0 * h01⟩

theorem smul_one_eq (d : F) : algebraMap F (M2 F) d = d • (1 : M2 F) :=
  Algebra.algebraMap_eq_smul_one d

theorem eq_qe {J : M2 F} {d : F} (h : Gen J d) (x y : F) : x • (1 : M2 F) + y • J = qe J x y := by
  apply mext <;> simp [h.tr]; ring

end Sym

/-! ### Transport along a matrix model -/

variable {Z : Setup} {v : Place Z.k} {A : Type} [Group A] {q : ℕ}

theorem mem_K_iff (M : MatModel Z v) (g : Z.Gv v) : M.e g ∈ K (Kv v) ↔ Z.InK v 0 g :=
  M.mem_K 0 g

theorem mat_e (M : MatModel Z v) (g : Z.Gv v) : mat (M.e g) = M.φ g.val := M.e_eq g

theorem det_ne (M : MatModel Z v) {α : Z.Dv v} (h : nrd α ≠ 0) : (M.φ α).det ≠ 0 := by
  rwa [M.det]

theorem msm_of_mem (M : MatModel Z v) {α : Z.Dv v} (h : α ∈ Z.Ocomp v) : MSm 0 (M.φ α) :=
  (M.mem α).1 h

theorem cj_of_isConj (M : MatModel Z v) {α : Z.Dv v} (hα : nrd α ≠ 0) {g h : Z.Gv v}
    (hc : IsConj α g h) : cj (M.φ α) (M.e g) = M.e h := by
  rw [cj_eq_iff (det_ne M hα), mat_e, mat_e, ← map_mul, ← map_mul, hc]

theorem sq_of (M : MatModel Z v) {r : Z.Dv v} {d : Kv v}
    (h : r * r = algebraMap (Kv v) (Z.Dv v) d) : M.φ r * M.φ r = d • (1 : M2 (Kv v)) := by
  rw [← map_mul, h, AlgEquiv.commutes, smul_one_eq]

theorem φ_telt (M : MatModel Z v) {r : Z.Dv v} {d : Kv v} (h : Gen (M.φ r) d)
    (x : Kv v × Kv v) : M.φ (telt r x) = qe (M.φ r) x.1 x.2 := by
  rw [telt, map_add, AlgEquiv.commutes, map_smul, smul_one_eq, eq_qe h]

/-- The tame cover attached to a cover of `G_v`. -/
def cov (hq : q.Prime) (hg : Good q v) (M : MatModel Z v) (C : Cover (Z.Gv v) A q)
    (hσ : ∀ g, Z.InK v 0 g → ∃ e ∈ C.σ, C.θ e = C.j g) : Cov (Kv v) A C.E q where
  θ := C.θ
  j := C.j.comp M.e.symm.toMonoidHom
  j_inj := C.j_inj.comp M.e.symm.injective
  ι := C.ι
  ι_add := C.ι_add
  cen := C.cen
  ι_inj := C.ι_inj
  θ_ι := C.θ_ι
  ker := C.ker
  surj _ := C.surj _
  σ := C.σ
  σ_inj := C.σ_inj
  σ_surj g h := hσ (M.e.symm g) ((mem_K_iff M _).1 (by rwa [MulEquiv.apply_symm_apply]))
  prime := hq
  odd := (rc_ne_two_iff v).2 hg.1
  tame e := hg.2.1 (e ▸ rc_mem v)

variable {E : Type} [Group E] (D : Cov (Kv v) A E q)

/-- The Steinberg cocycle on all of `k_v`. -/
def sym (x y : Kv v) : ZMod q := D.c (toU x) (toU y)

theorem tameSym : TameSym v (sym D) where
  mul_left x x' y hx hx' _ := by rw [sym, toU_mul hx hx', D.T.mul_left D.odd]; rfl
  mul_right x y y' _ hy hy' := by rw [sym, toU_mul hy hy', D.T.mul_right D.odd]; rfl
  skew x y _ _ := D.T.skew D.odd _ _
  steinberg x y hx hy h := D.T.st_self D.odd (by
    rw [coe_toU hx, coe_toU hy]; linear_combination h)
  units x y hx hy := D.T.unit _ _ (by rwa [IsU, coe_toU (ne_zero_of_unit hx)])
    (by rwa [IsU, coe_toU (ne_zero_of_unit hy)])
  deep x y _ h := D.T.prin_right D.odd (by rwa [coe_toU (ne_zero_of_unit (unit_of_sm_sub_one h))]) _
  dvd h x y _ _ := D.T.eq_zero_of_not_dvd D.odd D.prime (by rwa [q_adic]) _ _

theorem tp_split' (M : MatModel Z v) {r : Z.Dv v} {s : Kv v} {x y : Kv v × Kv v} {g : Z.Gv v}
    (hr : r.re = 0) (hs : s ≠ 0) (hsq : r * r = algebraMap (Kv v) (Z.Dv v) (s * s))
    (hx : nrd (telt r x) ≠ 0) (hg : g.val = telt r y) :
    D.shift (M.φ (telt r x)) (M.e g) = sym D ((x.1 + x.2 * s) / (x.1 - x.2 * s)) (y.1 + y.2 * s) := by
  have hJ : Gen (M.φ r) (s * s) := gen_of (by rw [M.trace, trd, hr, mul_zero]) (sq_of M hsq)
  have hdet := det_ne M hx
  have hg' : mat (M.e g) = qe (M.φ r) y.1 y.2 := by rw [mat_e, hg, φ_telt M hJ]
  rw [φ_telt M hJ] at hdet ⊢
  rw [D.shift_eq_tp (hJ.cj_eq hdet hg')]
  rw [hJ.det, show x.1 ^ 2 - s * s * x.2 ^ 2 = (x.1 + x.2 * s) * (x.1 - x.2 * s) by ring]
    at hdet
  have hy : y.1 + y.2 * s ≠ 0 := fun h0 => by
    have := hJ.det y.1 y.2
    rw [← hg', (M.e g).2] at this
    exact one_ne_zero (this.trans (by linear_combination (y.1 - y.2 * s) * h0))
  have ha := left_ne_zero_of_mul hdet
  have hb := right_ne_zero_of_mul hdet
  rw [D.tp_split hJ (sq s) hs hg' (coe_toU ha) (coe_toU hb) (coe_toU hy), sym,
    show (x.1 + x.2 * s) / (x.1 - x.2 * s) = ((toU (x.1 + x.2 * s) / toU (x.1 - x.2 * s) :
      (Kv v)ˣ) : Kv v) by rw [Units.val_div_eq_div_val, coe_toU ha, coe_toU hb], toU_coe]

theorem tp_inert (M : MatModel Z v) {r : Z.Dv v} {d : Kv v} {x y : Kv v × Kv v} {g : Z.Gv v}
    (hr : r ∈ Z.Ocomp v) (hd : VUnit v d) (hns : ¬ IsSquare d)
    (hsq : r * r = algebraMap (Kv v) (Z.Dv v) d)
    (hx : nrd (telt r x) ≠ 0) (hg : g.val = telt r y) :
    D.shift (M.φ (telt r x)) (M.e g) = 0 := by
  have hJ : Gen (M.φ r) d := gen_of (trace_eq_zero_of (sq_of M hsq) hns) (sq_of M hsq)
  have hdet := det_ne M hx
  have hg' : mat (M.e g) = qe (M.φ r) y.1 y.2 := by rw [mat_e, hg, φ_telt M hJ]
  rw [φ_telt M hJ] at hdet ⊢
  rw [D.shift_eq_tp (hJ.cj_eq hdet hg')]
  exact D.tp_nonsplit hJ (msm_of_mem M hr) hd (fun ⟨z, hz⟩ => hns ⟨z, by rw [← hz, sq]⟩) hdet hg'

/-- The cocycle description of a cover of `G_v`. -/
def locData (hq : q.Prime) (hg : Good q v) (M : MatModel Z v) (C : Cover (Z.Gv v) A q)
    (hσ : ∀ g, Z.InK v 0 g → ∃ e ∈ C.σ, C.θ e = C.j g) : LocData Z v C where
  sec g := (cov hq hg M C hσ).sec (M.e g)
  sec_over g := ((cov hq hg M C hσ).over_sec (M.e g)).trans
    (congrArg C.j (M.e.symm_apply_apply g))
  sec_mem g h := (cov hq hg M C hσ).sec_mem ((mem_K_iff M g).2 h)
  coc g h := (cov hq hg M C hσ).coc (M.e g) (M.e h)
  coc_eq g h := by rw [map_mul]; exact (cov hq hg M C hσ).coc_eq _ _
  shift α g := (cov hq hg M C hσ).shift (M.φ α) (M.e g)
  shift_coc α g h g' h' hα h1 h2 := by
    rw [← cj_of_isConj M hα h1, ← cj_of_isConj M hα h2, map_mul]
    exact (cov hq hg M C hσ).shift_coc _ _ _
  shift_unit α g hα hu h := (cov hq hg M C hσ).shift_eq_zero
    (fun _ => cj_mem_K (msm_of_mem M hα) (by rwa [M.det])) ((mem_K_iff M g).2 h)
  sym := sym (cov hq hg M C hσ)
  tame := tameSym _
  split _ _ _ _ _ := tp_split' _ M
  inert _ _ _ _ _ := tp_inert _ M
  trivial h0 g h := (cov hq hg M C hσ).coc_eq_zero (fun a b => by
    simpa [sym, toU_coe] using h0 a b a.ne_zero b.ne_zero) _ _

/-- **Local covers of `G_v`** (Prasad–Rapinchuk 1996, 1.11–1.12 and §3). -/
theorem main (Z : Setup) (hB : Bg Z) : LocExt Z := fun _ hq v _ hv hg _ _ C hσ =>
  ⟨locData hq hg (hB.ord.model v hv).some C hσ⟩

/-- **Reciprocity on a quadratic torus** (Prasad–Rapinchuk 1996, Appendix B). -/
theorem recip (K : ∀ (F : Type) [Field F] [NumberField F], QInputs.KummerPair F) (k : Type)
    [Field k] [NumberField k] : QInputs.Recip k := ⟨torusRecip K, auxSink⟩

end QTameCover

end
