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

public import OddDegreeKernel.Metaplectic.Quot
public import OddDegreeKernel.Metaplectic.Deep
public import OddDegreeKernel.Orders.Model
import all OddDegreeKernel.Metaplectic.Deep
import all OddDegreeKernel.Orders.Model

/-! # Local covers of `G_v` at split places -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open Matrix Cov OddDegreeKernel Inputs LayerPart.Ord

section Gen

open SpecialLinearGroup

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

abbrev SLg (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] := SpecialLinearGroup n R
abbrev mat (g : SLg n K) : Matrix n n K := g.1
theorem sl_ext {g h : SLg n K} (H : mat g = mat h) : g = h := Subtype.ext H
@[simp] theorem mat_mul (g h : SLg n K) : mat (g * h) = mat g * mat h := rfl
abbrev tv {i j : n} (h : i ≠ j) (c : K) : SLg n K := transvection h c
theorem mat_tv {i j : n} (h : i ≠ j) (c : K) : mat (tv h c) = 1 + single i j c := rfl

theorem diag2n_eq {i j : n} (hij : i ≠ j) (a : K) (ha : a ≠ 0) :
    diag2n hij a ha = tv hij a * tv hij.symm (-a⁻¹) * tv hij a * tv hij (-1) *
      tv hij.symm 1 * tv hij (-1) := by
  apply sl_ext
  simp only [mat_mul, mat_tv]
  rw [show mat (diag2n hij a ha) = _ from diag2n_coe hij a ha]
  ext p q
  simp only [Matrix.mul_add, mul_one, Matrix.add_mul, one_mul, Matrix.single_mul_single_same,
    mul_neg, mul_inv_cancel₀ ha,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, neg_mul, inv_mul_cancel₀ ha,
    neg_neg, ne_eq, hij, not_false_eq_true,
    Matrix.single_mul_single_of_ne, Matrix.add_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j
  all_goals simp_all [Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]

theorem eq_top_of_tv_mem [Nontrivial n] {H : Subgroup (SLg n K)}
    (h : ∀ i j (hij : i ≠ j) (c : K), tv hij c ∈ H) : H = ⊤ :=
  eq_top_iff.2 fun g _ => diagonal_transvection_induction' (· ∈ H) g
    (fun i j hij c hc => by
      rw [diag2n_eq]
      repeat apply mul_mem
      all_goals exact h _ _ _ _) h fun _ _ => mul_mem

end Gen

variable {Z : Setup} {X : Completion Z} {q : ℕ}

theorem three_le' (Z : Setup) : 3 ≤ Z.n := le_trans (by norm_num) Z.five_le

/-- The matrix of an element of `G_v`. -/
def mm {v : Place} (M : MatModel Z v) : Z.Gv v →* Mat Z.n (Kv v) :=
  (SpecialLinearGroup.coeMonoidHom).comp M.e.toMonoidHom

theorem mm_apply {v : Place} (M : MatModel Z v) (g : Z.Gv v) : mm M g = (M.e g : Mat Z.n (Kv v)) :=
  rfl

theorem mm_symm {v : Place} (M : MatModel Z v) (g : SLn Z.n (Kv v)) :
    mm M (M.e.symm g) = (g : Mat Z.n (Kv v)) := by rw [mm_apply, MulEquiv.apply_symm_apply]

theorem mm_det {v : Place} (M : MatModel Z v) (g : Z.Gv v) : (mm M g).det = 1 := (M.e g).2

/-- `G_v` as a group of matrices. -/
def sys {v : Place} (M : MatModel Z v) : Sys (Z.Gv v) (Kv v) Z.n where
  m := mm M
  inj _ _ h := M.e.injective (Subtype.ext h)
  x i j t := if h : i = j then 1 else M.e.symm (SpecialLinearGroup.transvection h t)
  m_x i j t h := by rw [dif_neg h, mm_symm]; rfl
  three := three_le' Z

theorem sys_gen {v : Place} (M : MatModel Z v) : (sys M).Gen := fun K hK => by
  have : Nontrivial (Fin Z.n) := Fin.nontrivial_iff_two_le.2 (by have := Z.five_le; omega)
  have := eq_top_of_tv_mem (H := K.comap M.e.symm.toMonoidHom) fun i j h t => by
    have := hK i j t h
    simp only [sys, dif_neg h] at this
    exact this
  refine eq_top_iff.2 fun g _ => ?_
  have h : M.e g ∈ K.comap M.e.symm.toMonoidHom := this ▸ Subgroup.mem_top _
  simpa using h

theorem mi_of_inK {v : Place} (M : MatModel Z v) {g : Z.Gv v} (hg : Z.InK v 0 g) :
    MI (mm M g) := fun i j => by
  have := vd_add ((M.mem_K 0 g).2 hg i j) (mi_tm (i := i) (j := i) (vdeep_null (v := v) 0) i j)
  simpa [mm_apply] using this

theorem inK_x {v : Place} (M : MatModel Z v) {i j : Fin Z.n} (h : i ≠ j) {t : Kv v}
    (ht : VDeep v 0 t) : Z.InK v 0 ((sys M).x i j t) := (M.mem_K 0 _).1 fun a b => by
  rw [← mm_apply, show mm M = (sys M).m from rfl, (sys M).m_x _ _ _ h]
  simp only [tm, Matrix.add_apply, add_sub_cancel_left, single_apply]
  split_ifs
  exacts [ht, vdeep_null _]

theorem inK_x' {v : Place} (M : MatModel Z v) {k : ℕ} {i j : Fin Z.n} (h : i ≠ j) {t : Kv v}
    (ht : VDeep v k t) : (sys M).x i j t ∈ Ksub Z v k := (M.mem_K k _).1 fun a b => by
  rw [← mm_apply, show mm M = (sys M).m from rfl, (sys M).m_x _ _ _ h]
  simp only [tm, Matrix.add_apply, add_sub_cancel_left, single_apply]
  split_ifs
  exacts [ht, vdeep_null _]

/-- A fixed matrix model at a split place. -/
def mdl {v : Place} (hv : ¬ Z.Ram v) : MatModel Z v := (nonempty_model hv).some

theorem nofin_Gv (hI : Isotropic Z) {v : Place} (hv : ¬ Z.Ram v) (H : Subgroup (Z.Gv v))
    (hH : H.FiniteIndex) : H = ⊤ := hI v (fun h => hv (ram_of_an' h)) H hH

namespace PQ

variable (P : PQ X q)

/-- `K_v(ord_v lev)`. -/
def Kl (v : Place) : Subgroup (Z.Gv v) := Ksub Z v (P.lev.factorization v.prime)

theorem mem_Kn_iff {a : X.A} : a ∈ X.Kn P.lev ↔ ∀ v, X.comp v a ∈ P.Kl v := Iff.rfl

theorem incl_mem_Kn {v : Place} {g : Z.Gv v} (h : g ∈ P.Kl v) : X.incl v g ∈ X.Kn P.lev :=
  P.mem_Kn_iff.2 fun w => by
    by_cases hw : w = v
    · subst hw; rwa [X.comp_incl]
    · rw [X.comp_incl_ne v w hw]; exact one_mem _

theorem Kl_eq {v : Place} (h : ¬ v.prime ∣ P.lev) : P.Kl v = Ksub Z v 0 := by
  rw [Kl, Nat.factorization_eq_zero_of_not_dvd h]

/-- The local commutator pairing. -/
def lc (v : Place) (g h : Z.Gv v) : ZMod q := P.cov.cm (X.incl v g) (X.incl v h)

theorem lc_of_Kl {v : Place} {g h : Z.Gv v} (hg : g ∈ P.Kl v) (hh : h ∈ P.Kl v)
    (hc : Commute g h) : P.lc v g h = 0 :=
  P.cm_eq_zero_of_lev (P.incl_mem_Kn hg) (P.incl_mem_Kn hh) (hc.map _)

variable [NeZero q]

/-- The local cover. -/
abbrev st {v : Place} (hv : ¬ Z.Ram v) : St (Z.Gv v) (P.cov.pb (X.incl v)) (Kv v) Z.n q :=
  ⟨sys (mdl hv), P.cov.pull (X.incl v)⟩

/-- The local Steinberg symbol. -/
def sy {v : Place} (hv : ¬ Z.Ram v) : (Kv v)ˣ → (Kv v)ˣ → ZMod q := (P.st hv).sy

theorem sym {v : Place} (hv : ¬ Z.Ram v) : Sym (P.sy hv) := (P.st hv).sym

theorem lc_diag {v : Place} (hv : ¬ Z.Ram v) {g g' : Z.Gv v} {x y : Fin Z.n → (Kv v)ˣ}
    (hg : mm (mdl hv) g = diagonal fun i => (x i : Kv v)) (hx : ∏ l, x l = 1)
    (hg' : mm (mdl hv) g' = diagonal fun i => (y i : Kv v)) :
    P.lc v g g' = ∑ i, P.sy hv (x i) (y i) := by
  rw [lc, ← cm_pull (X.incl v) ((St.dgF_id (Z := P.st hv) hg).comm (St.dgF_id hg'))]
  exact St.cm_diag (Z := P.st hv) hg hx hg'

/-- The projection from the pulled back cover. -/
abbrev snd (v : Place) : P.cov.pb (X.incl v) →* P.Ext :=
  (MonoidHom.snd _ _).comp (P.cov.pb (X.incl v)).subtype

/-- A local splitting, agreeing with `σ` near `1` and over `K_v` at good places. -/
theorem exists_lsec {v : Place} (hv : ¬ Z.Ram v) (h0 : SymZ (P.sy hv)) :
    ∃ s : Z.Gv v →* P.Ext, (∀ g, P.cov.θ (s g) = X.incl v g) ∧
      (¬ v.prime ∣ P.lev → ∀ g ∈ Ksub Z v 0, s g ∈ P.σ) ∧
      ∃ n, ∀ g ∈ Ksub Z v n, s g ∈ P.σ := by
  obtain ⟨s, hs⟩ := St.exists_section_of_sy (Z := P.st hv) (sys_gen (mdl hv)) h0
  let S := (P.snd v).comp s
  have hS : ∀ g, P.cov.θ (S g) = X.incl v g := fun g => (pb_spec (s g)).trans (congrArg _ (hs g))
  let k := P.lev.factorization v.prime
  have hX : ∀ i j t, i ≠ j → VDeep v (k + q + 1 : ℕ) t → (P.st hv).S.x i j t ∈ P.σ.comap S := by
    intro i j t h ht
    have hq0 : (q : Kv v) ≠ 0 := Nat.cast_ne_zero.2 P.prime.ne_zero
    have ht' : VDeep v k (t / q) := by
      refine (vdeep_mul_of_eq (valued_natCast P.prime.ne_zero)).1 ?_
      rw [mul_div_cancel₀ _ hq0]
      refine vd_mono ht ?_
      have := Nat.factorization_lt v.prime P.prime.ne_zero
      omega
    obtain ⟨e, he, he'⟩ := P.exists_σ (P.incl_mem_Kn (v := v) (inK_x' (mdl hv) h ht'))
    change S _ ∈ P.σ
    rw [← mul_div_cancel₀ t hq0, ← (St.par (Z := P.st hv) h).pow, map_pow,
      pow_eq_pow ((hS _).trans he'.symm)]
    exact pow_mem he q
  refine ⟨S, hS, fun hl g hg => ?_, _, fun g hg =>
    St.mem_of_deep (Z := P.st hv) (K := P.σ.comap S) (k := (k + q + 1) + (k + q + 1))
      (by omega) (fun i j t h ht => hX i j t h (vd_mono ht (by omega))) le_rfl hX (mm_det (mdl hv))
      ((mdl hv).mem_K _ g |>.2 hg)⟩
  refine St.mem_of_GI (Z := P.st hv) (K := P.σ.comap S) (fun i j t h ht => ?_)
    (mm_det (mdl hv)) ⟨mi_of_inK _ hg, mi_of_inK _ (inv_mem hg)⟩
  obtain ⟨l, hl1, hl2⟩ := exists_third (three_le' Z) i j
  have cov : ∀ i j t, i ≠ j → VDeep v 0 t → ∃ e ∈ P.σ, P.cov.θ e = X.incl v ((P.st hv).S.x i j t) :=
    fun i j t h ht => P.exists_σ (P.incl_mem_Kn (v := v) (by rw [P.Kl_eq hl]; exact inK_x _ h ht))
  obtain ⟨e, he, he'⟩ := cov i l t hl1.symm ht
  obtain ⟨f, hf, hf'⟩ := cov l j 1 hl2 vdeep_one
  have e1 : (P.st hv).S.x i j t = (P.st hv).S.x i l t * (P.st hv).S.x l j 1 *
      ((P.st hv).S.x i l t)⁻¹ * ((P.st hv).S.x l j 1)⁻¹ := by
    have : (P.st hv).S.x i l t * (P.st hv).S.x l j 1 =
        (P.st hv).S.x i j t * ((P.st hv).S.x l j 1 * (P.st hv).S.x i l t) :=
      (P.st hv).S.inj (by
        simp only [map_mul, (P.st hv).S.m_x _ _ _ h, (P.st hv).S.m_x _ _ _ hl1.symm,
          (P.st hv).S.m_x _ _ _ hl2]
        rw [tm_chev hl1.symm hl2 h, mul_one])
    rw [this]; group
  change S _ ∈ P.σ
  rw [e1, map_mul, map_mul, map_mul, map_inv, map_inv,
    comm_congr ((hS _).trans he'.symm) ((hS _).trans hf'.symm)]
  exact mul_mem (mul_mem (mul_mem he hf) (inv_mem he)) (inv_mem hf)

end PQ

end CoverPart

end
