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
public import DegreeSixKernel.CountCover.Mt.Quot
public import DegreeSixKernel.CountCover.Mt.IntGen
public import DegreeSixKernel.KernelCore.Ord.Model
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Local covers of `G_v` at split places
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false

noncomputable section

namespace CountCover.Mt

open Matrix Cov DegreeSixKernel KernelCore KernelCore.Ord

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

theorem not_an {v : Place} (hv : ¬ Z.Ram v) : ¬ Z.An v := fun h => hv (ram_of_an' h)

/-! ### The local kernel -/

variable (X) in
/-- The local kernel `[θ⁻¹(G_v), θ⁻¹(G_v)] ∩ C`. -/
abbrev LK (v : Place) : Subgroup X.E := ⁅X.pre v, X.pre v⁆ ⊓ X.C

theorem mem_pre {v : Place} {e : X.E} {g : Z.Gv v} (h : X.θ e = X.incl v g) : e ∈ X.pre v :=
  ⟨g, h.symm⟩

theorem cmr_mem_LK {v : Place} {e f : X.E} {g h : Z.Gv v} (he : X.θ e = X.incl v g)
    (hf : X.θ f = X.incl v h) (hc : Commute g h) : cmr e f ∈ LK X v := by
  refine ⟨Subgroup.commutator_mem_commutator (mem_pre he) (mem_pre hf), ?_⟩
  change X.θ _ = 1
  rw [cmr, map_mul, map_mul, map_mul, map_inv, map_inv, he, hf, (hc.map (X.incl v)).eq]; group

namespace PQ

variable (P : PQ X q)

/-- The local commutator pairing. -/
def lc (v : Place) (g h : Z.Gv v) : ZMod q := P.cov.cm (X.incl v g) (X.incl v h)

theorem lc_eq {v : Place} {e f : X.E} {g h : Z.Gv v} (he : X.θ e = X.incl v g)
    (hf : X.θ f = X.incl v h) (hc : Commute g h) : P.lc v g h = P.χ (cmr e f) := by
  have := cm_eq_df (C := P.cov) (hc.map (X.incl v)) (e := P.pr e) (f := P.pr f) he hf
  rw [lc, this]
  symm
  refine (df_eq (C := P.cov) ?_).symm
  rw [mul_one, ← map_mul, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  exact P.pr_eq_emb (cmr_mem_LK he hf hc).2

theorem exists_lc_eq {v : Place} {g h : Z.Gv v} (hc : Commute g h) :
    ∃ c ∈ LK X v, P.lc v g h = P.χ c := by
  obtain ⟨e, he⟩ := X.surjective_θ (X.incl v g)
  obtain ⟨f, hf⟩ := X.surjective_θ (X.incl v h)
  exact ⟨_, cmr_mem_LK he hf hc, P.lc_eq he hf hc⟩

theorem lc_eq_zero {v : Place} (h0 : ∀ c ∈ LK X v, P.χ c = 0) {g h : Z.Gv v}
    (hc : Commute g h) : P.lc v g h = 0 :=
  let ⟨c, hc', e⟩ := P.exists_lc_eq hc; e.trans (h0 c hc')

/-- If commutators over `G_v` land in `S`, so does the local kernel. -/
theorem pr_mem_of_LK {v : Place} {S : Subgroup P.Ext}
    (hS : ∀ g : Z.Gv v, ∃ e ∈ S, P.cov.θ e = X.incl v g) {c : X.E} (hc : c ∈ LK X v) :
    P.pr c ∈ S := by
  have : ⁅X.pre v, X.pre v⁆ ≤ S.comap P.pr := Subgroup.commutator_le.2 fun e he f hf => by
    obtain ⟨g, hg⟩ := he
    obtain ⟨h, hh⟩ := hf
    obtain ⟨e', he', e1⟩ := hS g
    obtain ⟨f', hf', e2⟩ := hS h
    change P.pr (cmr e f) ∈ S
    rw [map_cmr, cmr, comm_congr (C := P.cov) (e' := e') (f' := f') (hg.symm.trans e1.symm)
      (hh.symm.trans e2.symm)]
    exact cmr_mem he' hf'
  exact this hc.1

variable [NeZero q]

/-- The local cover. -/
abbrev st {v : Place} (M : MatModel Z v) : St (Z.Gv v) (P.cov.pb (X.incl v)) (Kv v) Z.n q :=
  ⟨sys M, P.cov.pull (X.incl v)⟩

/-- The local Steinberg symbol. -/
def sy {v : Place} (M : MatModel Z v) : (Kv v)ˣ → (Kv v)ˣ → ZMod q := (P.st M).sy

theorem sym {v : Place} (M : MatModel Z v) : Sym (P.sy M) := (P.st M).sym

theorem lc_diag {v : Place} (M : MatModel Z v) {g g' : Z.Gv v} {x y : Fin Z.n → (Kv v)ˣ}
    (hg : mm M g = diagonal fun i => (x i : Kv v)) (hx : ∏ l, x l = 1)
    (hg' : mm M g' = diagonal fun i => (y i : Kv v)) :
    P.lc v g g' = ∑ i, P.sy M (x i) (y i) := by
  rw [lc, ← cm_pull (X.incl v) ((St.dgF_id (Z := P.st M) hg).comm (St.dgF_id hg'))]
  exact St.cm_diag (Z := P.st M) hg hx hg'

theorem exists_sy_eq {v : Place} (M : MatModel Z v) (s t : (Kv v)ˣ) :
    ∃ c ∈ LK X v, P.sy M s t = P.χ c := by
  have hc := (St.dgF_h (Z := P.st M) (φ := RingHom.id _) (P.st M).n02 s).comm
    (St.dgF_h (P.st M).n01 t)
  rw [sy, St.sy, St.cf, cm_pull _ hc]
  exact P.exists_lc_eq hc

theorem symZ_of_LK {v : Place} (M : MatModel Z v) (h0 : ∀ c ∈ LK X v, P.χ c = 0) :
    SymZ (P.sy M) := fun s t => let ⟨c, hc, e⟩ := P.exists_sy_eq M s t; e.trans (h0 c hc)

/-- The projection from the pulled back cover. -/
abbrev snd (v : Place) : P.cov.pb (X.incl v) →* P.Ext :=
  (MonoidHom.snd _ _).comp (P.cov.pb (X.incl v)).subtype

theorem mem_of_LK {v : Place} (M : MatModel Z v) {A : AddSubgroup (ZMod q)}
    (hA : ∀ s t, P.sy M s t ∈ A) {c : X.E} (hc : c ∈ LK X v) : P.χ c ∈ A := by
  obtain ⟨e, he, h⟩ := P.pr_mem_of_LK (S := (P.st M).Gen.map (P.snd v)) (fun g => by
    obtain ⟨e, he, h⟩ := St.exists_Gen (Z := P.st M) (sys_gen M) g
    exact ⟨_, ⟨e, he, rfl⟩, (pb_spec e).trans (congrArg _ h)⟩) hc
  have h' : e.1.2 = P.cov.ι (P.χ c) := h.trans (P.pr_eq_emb hc.2)
  have h1 : e.1.1 = 1 := by
    have := (pb_spec e).symm.trans ((congrArg P.cov.θ h').trans (P.cov.θ_ι _))
    rw [← X.comp_incl v e.1.1, this, map_one]
  have : e = (P.cov.pull (X.incl v)).ι (P.χ c) := Subtype.ext (Prod.ext h1 h')
  exact St.mem_of_Gen (Z := P.st M) hA (this ▸ he)

theorem LK_zero {v : Place} (M : MatModel Z v) (h0 : SymZ (P.sy M)) {c : X.E}
    (hc : c ∈ LK X v) : P.χ c = 0 :=
  P.mem_of_LK M (A := ⊥) h0 hc

/-! ### Levels -/

omit [NeZero q] in
/-- `K_v(ord_v lev)`. -/
def Kl (v : Place) : Subgroup (Z.Gv v) := Ksub Z v (ordN v P.lev)

omit [NeZero q] in
theorem Kl_eq {v : Place} (h : ¬ v.prime ∣ P.lev) : P.Kl v = Ksub Z v 0 := by
  rw [Kl, ordN, Nat.factorization_eq_zero_of_not_dvd h]

omit [NeZero q] in
theorem incl_mem_Kn {v : Place} {g : Z.Gv v} (h : g ∈ P.Kl v) : X.incl v g ∈ X.Kn P.lev :=
  fun w => by
    by_cases hw : w = v
    · subst hw; rwa [X.comp_incl]
    · rw [X.comp_incl_ne v w hw]; exact one_mem (Ksub Z w _)

omit [NeZero q] in
theorem lc_of_Kl {v : Place} {g h : Z.Gv v} (hg : g ∈ P.Kl v) (hh : h ∈ P.Kl v)
    (hc : Commute g h) : P.lc v g h = 0 :=
  P.cm_eq_zero_of_lev (P.incl_mem_Kn hg) (P.incl_mem_Kn hh) (hc.map _)

/-- A local splitting at a good place, agreeing with `σ` over `K_v`. -/
theorem exists_lsec {v : Place} (M : MatModel Z v) (hl : ¬ v.prime ∣ P.lev)
    (hq : ¬ v.prime ∣ q) (h0 : SymZ (P.sy M)) :
    ∃ s : Z.Gv v →* P.Ext, (∀ g, P.cov.θ (s g) = X.incl v g) ∧
      ∀ g ∈ Ksub Z v 0, s g ∈ P.σ := by
  obtain ⟨s, hs⟩ := St.exists_section_of_sy (Z := P.st M) (sys_gen M) h0
  have hX : ∀ i j t, i ≠ j → s ((sys M).x i j t) = (P.st M).X i j t := fun i j t h => by
    have := (St.par (Z := P.st M) h).pow (dv q t) q
    rw [n_mul_dv] at this
    rw [St.X, can_eq (e := s ((sys M).x i j (dv q t))) (hs _), ← map_pow, this]
  refine ⟨(P.snd v).comp s, fun g => (pb_spec (s g)).trans (congrArg _ (hs g)), fun g hg => ?_⟩
  refine St.mem_of_GI (Z := P.st M) (K := P.σ.comap ((P.snd v).comp s)) (fun i j t h ht => ?_)
    (mm_det M) ⟨mi_of_inK M hg, mi_of_inK M (inv_mem hg)⟩
  change P.snd v (s _) ∈ P.σ
  rw [hX i j t h]
  refine can_mem (S := P.σ.comap (P.snd v)) ?_
  have hd : VDeep v 0 (dv q t) := vd_mul0 (vdeep_inv (valued_natCast_of_not_dvd hq)) ht
  obtain ⟨e, he, h'⟩ := P.exists_σ (P.incl_mem_Kn (v := v) (g := (sys M).x i j (dv q t))
    (by rw [P.Kl_eq hl]; exact inK_x M h hd))
  exact ⟨⟨(_, e), h'.symm⟩, he, rfl⟩

end PQ

end CountCover.Mt

end
end
