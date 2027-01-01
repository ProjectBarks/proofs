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
public import DegreeSixKernel.CountCover.Mt.Dec
public import DegreeSixKernel.CountCover.Mt.Diff
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conjugation by a unit of D and the induced difference cover -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.all false

noncomputable section
namespace CountCover.Mt

open Matrix DegreeSixKernel KernelCore KernelCore.Ord
open Cov (cls clsHom same same_eq same_congr same_mul same_one θ_same ι_mul_cls cm_diff cm_pull
  cm_conj pb_spec Rep cls_congr cls_mul cls_eq_iff exists_cls)
open Classical

/-! ### Generic facts on difference covers -/

namespace Cov

variable {A E G E' : Type} [Group A] [Group E] [Group G] [Group E'] {n : ℕ}
  {C : Cov A E n} {τ : A →* A} {C' : Cov G E' n} {τ' : G →* G}

/-- A map of difference covers induced by a map of covers. -/
def dmap (φ : E' →* E) (hφ : ∀ e f, τ' (C'.θ e) = C'.θ f → τ (C.θ (φ e)) = C.θ (φ f))
    (hι : ∀ a, φ (C'.ι a) = C.ι a) : C'.Diff τ' →* C.Diff τ :=
  QuotientGroup.map (C'.diagK τ') (C.diagK τ)
    (((φ.prodMap φ).comp (C'.graph τ').subtype).codRestrict (C.graph τ) fun p => hφ _ _ p.2)
    (by
      rintro p ⟨a, ha⟩
      refine ⟨a, ?_⟩
      change (φ p.1.1, φ p.1.2) = _
      rw [ha, hι])

/-- `d` differs by `c` from the class of a pair `(e, e)`. -/
def Shf (d : C.Diff τ) (c : ZMod n) : Prop :=
  ∃ e, τ (C.θ e) = C.θ e ∧ d = (C.diff τ).ι c * same e

theorem shf_one : Shf (1 : C.Diff τ) 0 :=
  ⟨1, by rw [map_one, map_one], by rw [ι_zero, one_mul, same_one]⟩

theorem Shf.mul {d d' : C.Diff τ} {c c' : ZMod n} (h : Shf d c) (h' : Shf d' c') :
    Shf (d * d') (c + c') := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, rfl⟩ := h'
  exact ⟨e * f, by rw [map_mul, map_mul, he, hf], by
    rw [same_mul he hf, mul_assoc, (C.diff τ).mul_ι, ι_ι]⟩

theorem Shf.eq {d : C.Diff τ} {c c' : ZMod n} (h : Shf d c) (h' : Shf d c') : c = c' := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨f, hf, H⟩ := h'
  have : C.θ e = C.θ f := by
    have := congrArg (C.diff τ).θ H
    rwa [map_mul, map_mul, θ_ι, θ_ι, θ_same he, θ_same hf, one_mul, one_mul] at this
  rw [same_congr he this] at H
  exact (C.diff τ).ι_mul_inj H

variable (C τ) in
/-- The classes of pairs with both entries in `S`. -/
def dsub (S : Subgroup E) : Subgroup (C.Diff τ) where
  carrier := {d | ∃ e ∈ S, ∃ f ∈ S, Rep d e f}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, _, rfl⟩
  mul_mem' := fun ⟨e, he, f, hf, h⟩ ⟨e', he', f', hf', h'⟩ =>
    ⟨_, mul_mem he he', _, mul_mem hf hf', h.mul h'⟩
  inv_mem' := by
    rintro _ ⟨e, he, f, hf, H, rfl⟩
    exact ⟨_, inv_mem he, _, inv_mem hf, _, rfl⟩

theorem inj_dsub {S : Subgroup E} (hS : C.Inj S) : (C.diff τ).Inj (dsub C τ S) := by
  rintro a ⟨e, he, f, hf, H, h⟩
  obtain ⟨b, rfl, rfl⟩ := (cls_eq_iff _ _).1 h
  rw [mul_one] at he
  obtain rfl := hS b he
  rw [ι_zero, one_mul] at hf
  exact hS a hf

theorem shf_of_dsub {S : Subgroup E} (hS : C.Inj S) {d : C.Diff τ} (hd : d ∈ dsub C τ S)
    (hfix : τ ((C.diff τ).θ d) = (C.diff τ).θ d) : Shf d 0 := by
  obtain ⟨e, he, f, hf, H, rfl⟩ := hd
  obtain rfl : e = f := hS.eq he hf (hfix.symm.trans H)
  exact ⟨e, H, by rw [ι_zero, one_mul, same_eq H]⟩

/-- Two sections over a perfect group agree. -/
theorem sec_unique (hG : commutator G = ⊤) {s t : G →* E} (h : ∀ g, C.θ (s g) = C.θ (t g)) :
    s = t := by
  have : commutator G ≤ s.eqLocus t := Subgroup.commutator_le.2 fun a _ b _ => by
    change s (a * b * a⁻¹ * b⁻¹) = t (a * b * a⁻¹ * b⁻¹)
    simp only [map_mul, map_inv]
    exact comm_congr (h a) (h b)
  rw [hG] at this
  exact MonoidHom.ext fun g => this (Subgroup.mem_top g)

end Cov

/-- The shift computed in a cover mapping to `C`. -/
theorem St.shf_map {G E E' A F : Type} [Group G] [Group E] [Group E'] [Group A] [Field F]
    [CharZero F] {r n : ℕ} [NeZero n] {Z : St G E' F r n} {τ' : G →* G} {a : Fin r → Fˣ}
    (hT : Z.Tw τ' a) (hG : Z.S.Gen) (hP : commutator G = ⊤) {C : Cov A E n} {τ : A →* A}
    (j : G →* A) (φ : Z.C.Diff τ' →* C.Diff τ)
    (hφ : ∀ d, (C.diff τ).θ (φ d) = j ((Z.C.diff τ').θ d))
    (hφ' : ∀ d c, Cov.Shf d c → Cov.Shf (φ d) c)
    {t : G →* C.Diff τ} (ht : ∀ g, (C.diff τ).θ (t g) = j g)
    {g : G} {x : Fin r → Fˣ}
    (hg : Z.S.m g = diagonal fun i => (x i : F)) (hx : ∏ l, x l = 1) :
    Cov.Shf (t g) (∑ l, Z.sy (a l) (x l)) := by
  obtain ⟨s, hs⟩ := hT.exists_section hG
  have e : t = φ.comp s := Cov.sec_unique (C := C.diff τ) hP fun g => by
    rw [ht, MonoidHom.comp_apply, hφ, hs]
  obtain ⟨h1, h2⟩ := hT.sh hs (St.dgF_id hg) hx
  rw [e]
  exact hφ' _ _ ⟨_, St.fix_lf h1, h2⟩

open Cov (Shf shf_one dsub inj_dsub shf_of_dsub sec_unique dmap)

/-! ### Conjugation -/

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- Conjugation on a normal subgroup. -/
def cjOn {B R : Type} [Group B] [Monoid R] (f : B →* R) (a : B) : f.ker →* f.ker :=
  (MulAut.conjNormal (H := f.ker) a).toMonoidHom

/-- Conjugation by `α` on `G(ℚ)`. -/
def cjg (α : Z.Dˣ) : Z.G →* Z.G := cjOn ((nrd Z.φ).comp (Units.coeHom Z.D)) α

theorem val_cjg (α : Z.Dˣ) (g : Z.G) : val (cjg α g) = α * val g * ((α⁻¹ : Z.Dˣ) : Z.D) := rfl

theorem cjg_fix {α : Z.Dˣ} {g : Z.G} (h : Commute (α : Z.D) (val g)) : cjg α g = g :=
  Subtype.ext (Units.ext (show val _ = val g by rw [val_cjg, h.eq, mul_assoc, Units.mul_inv, mul_one]))

/-- Conjugation by `α` on `G_v`. -/
def cjv (α : Z.Dˣ) (v : Place) : Z.Gv v →* Z.Gv v :=
  cjOn ((nrdBase Z.φ (Kv v)).comp (Units.coeHom (Z.Dv v))) (Units.map (Z.loc v).toMonoidHom α)

theorem lval_cjv (α : Z.Dˣ) {v : Place} (g : Z.Gv v) :
    Z.lval (cjv α v g) = Z.loc v α * Z.lval g * Z.loc v ((α⁻¹ : Z.Dˣ) : Z.D) := rfl

theorem cjv_toLoc (α : Z.Dˣ) (v : Place) (g : Z.G) :
    cjv α v (Z.toLoc v g) = Z.toLoc v (cjg α g) :=
  lval_inj (by rw [lval_cjv, lval_toLoc, lval_toLoc, val_cjg, map_mul, map_mul])

/-- `α` is a unit of `O_v`. -/
def OU (α : Z.Dˣ) (v : Place) : Prop :=
  Dp v 0 (Z.loc v α) ∧ Dp v 0 (Z.loc v ((α⁻¹ : Z.Dˣ) : Z.D))

theorem finite_not_OU (α : Z.Dˣ) : {v | ¬ OU α v}.Finite :=
  ((finite_not_dp (Z := Z) (α : Z.D)).union (finite_not_dp ((α⁻¹ : Z.Dˣ) : Z.D))).subset
    fun _ h => not_and_or.1 h

theorem OU.cjv {α : Z.Dˣ} {v : Place} (h : OU α v) {n : ℕ} {g : Z.Gv v}
    (hg : g ∈ Ksub Z v n) : cjv α v g ∈ Ksub Z v n := by
  change Dp v n _
  rw [lval_cjv, show Z.loc v α * Z.lval g * Z.loc v ((α⁻¹ : Z.Dˣ) : Z.D) - 1 =
    Z.loc v α * (Z.lval g - 1) * Z.loc v ((α⁻¹ : Z.Dˣ) : Z.D) by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, Units.mul_inv, map_one]]
  exact (h.1.mul0 hg).mul0' h.2

theorem exists_cja (α : Z.Dˣ) (a : X.A) : ∃ b : X.A, ∀ v, X.comp v b = cjv α v (X.comp v a) :=
  (X.range _).2 ((((X.range _).1 ⟨a, fun _ => rfl⟩).union (finite_not_OU α)).subset
    fun v hv => by_contra fun h => hv (OU.cjv (n := 0) (not_not.1 fun h' => h (.inr h'))
      (not_not.1 fun h' => h (.inl h'))))

variable (X) in
/-- Conjugation by `α` on `G(𝔸_f)`. -/
def cja (α : Z.Dˣ) : X.A →* X.A :=
  MonoidHom.mk' (fun a => (exists_cja α a).choose) fun a b => X.ext _ _ fun v => by
    rw [map_mul, (exists_cja α _).choose_spec, (exists_cja α _).choose_spec,
      (exists_cja α _).choose_spec, map_mul, map_mul]

theorem comp_cja (α : Z.Dˣ) (v : Place) (a : X.A) :
    X.comp v (cja X α a) = cjv α v (X.comp v a) := (exists_cja α a).choose_spec v

theorem cja_incl (α : Z.Dˣ) (v : Place) (g : Z.Gv v) :
    cja X α (X.incl v g) = X.incl v (cjv α v g) := X.ext _ _ fun w => by
  rw [comp_cja]
  by_cases h : w = v
  · subst h; rw [X.comp_incl, X.comp_incl]
  · rw [X.comp_incl_ne v w h, X.comp_incl_ne v w h, map_one]

theorem cja_ι (α : Z.Dˣ) (g : Z.G) : cja X α (X.θ (X.ι g)) = X.θ (X.ι (cjg α g)) :=
  X.ext _ _ fun v => by rw [comp_cja, X.θ_ι, X.θ_ι, cjv_toLoc]

/-! ### Conjugated coordinates -/

/-- `G_v` in coordinates conjugated by `z`. -/
def csys {v : Place} (M : MatModel Z v) (z : Z.Gv v) : Sys (Z.Gv v) (Kv v) Z.n where
  m := (mm M).comp (MulAut.conj z⁻¹).toMonoidHom
  inj := (sys M).inj.comp (MulAut.conj z⁻¹).injective
  x i j t := z * (sys M).x i j t * z⁻¹
  m_x i j t h := by
    change mm M (z⁻¹ * (z * (sys M).x i j t * z⁻¹) * z⁻¹⁻¹) = _
    rw [show z⁻¹ * (z * (sys M).x i j t * z⁻¹) * z⁻¹⁻¹ = (sys M).x i j t by group]
    exact (sys M).m_x i j t h
  three := three_le' Z

theorem csys_m {v : Place} (M : MatModel Z v) (z g : Z.Gv v) :
    (csys M z).m g = mm M (z⁻¹ * g * z) := by
  change mm M (z⁻¹ * g * z⁻¹⁻¹) = _
  rw [inv_inv]

theorem csys_gen {v : Place} (M : MatModel Z v) (z : Z.Gv v) : (csys M z).Gen := fun K hK => by
  have := sys_gen M (K.comap (MulAut.conj z).toMonoidHom) hK
  refine eq_top_iff.2 fun g _ => ?_
  have h : z⁻¹ * g * z ∈ K.comap (MulAut.conj z).toMonoidHom := this ▸ Subgroup.mem_top _
  change z * (z⁻¹ * g * z) * z⁻¹ ∈ K at h
  rwa [show z * (z⁻¹ * g * z) * z⁻¹ = g by group] at h

theorem mm_mul {v : Place} (M : MatModel Z v) (g : Z.Gv v) (α : Z.Dˣ) :
    mm M (cjv α v g) * M.ψ (Z.loc v α) = M.ψ (Z.loc v α) * mm M g := by
  rw [mm_apply, mm_apply, M.e_eq, M.e_eq, ← map_mul, ← map_mul, lval_cjv, mul_assoc,
    ← map_mul (Z.loc v), Units.inv_mul, map_one, mul_one]

theorem mm_eq_of {v : Place} (M : MatModel Z v) {α : Z.Dˣ} {g h : Z.Gv v}
    (H : mm M h * M.ψ (Z.loc v α) = M.ψ (Z.loc v α) * mm M g) : cjv α v g = h := by
  refine (sys M).inj ?_
  change mm M _ = mm M _
  have h1 : M.ψ (Z.loc v α) * M.ψ (Z.loc v ((α⁻¹ : Z.Dˣ) : Z.D)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  rw [← mul_one (mm M _), ← h1, ← mul_assoc, mm_mul, ← H, mul_assoc, h1, mul_one]

/-- In coordinates where `α` is `diag a`, conjugation by `α` is diagonal. -/
theorem csys_cjv {v : Place} (M : MatModel Z v) {z : Z.Gv v} {α : Z.Dˣ} {a : Fin Z.n → Kv v}
    (ha : M.ψ (Z.loc v α) * mm M z = mm M z * diagonal a) (g : Z.Gv v) :
    (csys M z).m (cjv α v g) * diagonal a = diagonal a * (csys M z).m g := by
  rw [csys_m, csys_m]
  have h1 : mm M z * mm M z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : mm M z⁻¹ * mm M z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h3 : mm M z⁻¹ * M.ψ (Z.loc v α) = diagonal a * mm M z⁻¹ := by
    calc _ = mm M z⁻¹ * (M.ψ (Z.loc v α) * mm M z) * mm M z⁻¹ := by
          rw [mul_assoc, mul_assoc, h1, mul_one]
      _ = _ := by rw [ha, ← mul_assoc, h2, one_mul]
  simp only [map_mul]
  rw [mul_assoc, ← ha, mul_assoc, ← mul_assoc (mm M (cjv α v g)), mm_mul, ← mul_assoc,
    ← mul_assoc, h3]
  simp only [mul_assoc]

/-- Conjugation by `α` acts on diagonal elements as conjugation by an element of `G_v`. -/
theorem exists_inner {v : Place} (M : MatModel Z v) (α : Z.Dˣ) :
    ∃ k : Z.Gv v, ∀ (g : Z.Gv v) (b : Fin Z.n → Kv v), mm M g = diagonal b →
      cjv α v g = k * g * k⁻¹ := by
  set A := M.ψ (Z.loc v α) with hA
  have hdet : A.det ≠ 0 := by
    have : A.det * (M.ψ (Z.loc v ((α⁻¹ : Z.Dˣ) : Z.D))).det = 1 := by
      rw [← det_mul, hA, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, det_one]
    exact left_ne_zero_of_mul_eq_one this
  let i0 : Fin Z.n := ⟨0, by have := Z.five_le; omega⟩
  let d : Fin Z.n → Kv v := Function.update 1 i0 A.det⁻¹
  have hd : (A * diagonal d).det = 1 := by
    rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [hdet]
  let k : Z.Gv v := M.e.symm ⟨A * diagonal d, hd⟩
  have hk : mm M k = A * diagonal d := mm_symm M _
  refine ⟨k, fun g b hb => mm_eq_of M ?_⟩
  have h1 : mm M k⁻¹ * mm M k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : mm M k * mm M g = A * mm M g * diagonal d := by
    rw [hk, hb, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  have hu : IsUnit (diagonal d) := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [hdet]
  refine hu.mul_right_cancel ?_
  rw [← hA, mul_assoc, ← hk, ← map_mul, inv_mul_cancel_right, map_mul, h2]

namespace PQ

variable (P : PQ X q) (α : Z.Dˣ)

/-- The difference cover for conjugation by `α`. -/
abbrev dc : Cov X.A (P.cov.Diff (cja X α)) q := P.cov.diff (cja X α)

/-- The global splitting of the difference cover. -/
def dgl : Z.G →* P.cov.Diff (cja X α) :=
  clsHom P.gl (P.gl.comp (cjg α)) fun g => cja_ι α g

theorem θ_dgl (g : Z.G) : (P.dc α).θ (P.dgl α g) = X.θ (X.ι g) := rfl

theorem shf_dgl {g : Z.G} (h : cjg α g = g) : Shf (P.dgl α g) 0 := by
  have h' : cja X α (P.cov.θ (P.gl g)) = P.cov.θ (P.gl g) := (cja_ι α g).trans (by rw [h]; rfl)
  exact ⟨P.gl g, h', by
    rw [Cov.ι_zero, one_mul, same_eq h']
    exact cls_congr _ _ rfl (congrArg P.gl h)⟩

/-- A local splitting where the local kernel dies. -/
theorem exists_split (hL : LocalApi Z) {v : Place} (hv : ¬ Z.An v)
    (h0 : ∀ c ∈ LK X v, P.χ c = 0) :
    ∃ s : Z.Gv v →* P.Ext, ∀ g, P.cov.θ (s g) = X.incl v g := by
  let S := ⁅X.pre v, X.pre v⁆.map P.pr
  have hS : P.cov.Inj S := Cov.inj_of (by
    rintro _ ⟨c, hc, rfl⟩ h
    change P.pr c = 1
    rw [P.pr_eq_emb (c := c) h, h0 c ⟨hc, h⟩]
    exact P.cov.ι_zero)
  obtain ⟨s, hs⟩ := hS.exists_section (X.incl v) fun g => by
    have : commutator (Z.Gv v) ≤ (S.map P.cov.θ).comap (X.incl v) :=
      Subgroup.commutator_le.2 fun a _ b _ => by
        obtain ⟨e, he⟩ := X.surjective_θ (X.incl v a)
        obtain ⟨f, hf⟩ := X.surjective_θ (X.incl v b)
        refine ⟨P.pr (cmr e f), ⟨_, Subgroup.commutator_mem_commutator (mem_pre he)
          (mem_pre hf), rfl⟩, ?_⟩
        change X.θ (e * f * e⁻¹ * f⁻¹) = X.incl v (a * b * a⁻¹ * b⁻¹)
        simp only [map_mul, map_inv, he, hf]
    rw [hL.perfect v hv] at this
    exact this (Subgroup.mem_top g)
  exact ⟨s, fun g => (hs g).2⟩

/-- From a local splitting to one of the difference cover, with zero shifts. -/
theorem exists_dsec_of_split {v : Place} {s : Z.Gv v →* P.Ext}
    (hs : ∀ g, P.cov.θ (s g) = X.incl v g) :
    ∃ t : Z.Gv v →* P.cov.Diff (cja X α), (∀ g, (P.dc α).θ (t g) = X.incl v g) ∧
      ∀ g, cjv α v g = g → Shf (t g) 0 := by
  have h : ∀ g, cja X α (P.cov.θ (s g)) = P.cov.θ ((s.comp (cjv α v)) g) := fun g => by
    rw [MonoidHom.comp_apply, hs, hs, cja_incl]
  refine ⟨clsHom s (s.comp (cjv α v)) h, hs, fun g hg => ?_⟩
  have h' : cja X α (P.cov.θ (s g)) = P.cov.θ (s g) := by rw [h, MonoidHom.comp_apply, hg]
  exact ⟨s g, h', by
    rw [Cov.ι_zero, one_mul, same_eq h']
    exact cls_congr _ _ rfl (congrArg s hg)⟩

/-- A local section of the difference cover sends `K_v` into the classes of pairs in `σ`. -/
theorem dsec_mem [NeZero q] {v : Place} (M : MatModel Z v) (hl : ¬ v.prime ∣ P.lev)
    (hq : ¬ v.prime ∣ q) (hα : OU α v) {t : Z.Gv v →* P.cov.Diff (cja X α)}
    (ht : ∀ g, (P.dc α).θ (t g) = X.incl v g) {g : Z.Gv v} (hg : g ∈ Ksub Z v 0) :
    t g ∈ dsub P.cov (cja X α) P.σ := by
  refine St.mem_of_GI (Z := P.st M) (K := (dsub P.cov (cja X α) P.σ).comap t)
    (fun i j u h hu => ?_) (mm_det M) ⟨mi_of_inK M hg, mi_of_inK M (inv_mem hg)⟩
  change t _ ∈ dsub P.cov (cja X α) P.σ
  have hd : VDeep v 0 (Cov.dv q u) := vd_mul0 (vdeep_inv (valued_natCast_of_not_dvd hq)) hu
  have hK : (sys M).x i j (Cov.dv q u) ∈ Ksub Z v 0 := inK_x M h hd
  obtain ⟨e, he, e1⟩ := P.exists_σ (P.incl_mem_Kn (v := v) (by rw [P.Kl_eq hl]; exact hK))
  obtain ⟨f, hf, e2⟩ := P.exists_σ (P.incl_mem_Kn (v := v)
    (by rw [P.Kl_eq hl]; exact hα.cjv hK))
  have H : cja X α (P.cov.θ e) = P.cov.θ f := by rw [e1, e2, cja_incl]
  have hp := (St.par (Z := P.st M) h).pow (Cov.dv q u) q
  rw [Cov.n_mul_dv] at hp
  change t ((sys M).x i j u) ∈ _
  rw [← hp, map_pow, Cov.pow_eq_pow (C := P.dc α) (f := cls e f H) ((ht _).trans e1.symm)]
  exact pow_mem (show cls e f H ∈ dsub P.cov (cja X α) P.σ from ⟨e, he, f, hf, H, rfl⟩) q

variable [NeZero q]

/-- The local cover in conjugated coordinates. -/
abbrev cst {v : Place} (M : MatModel Z v) (z : Z.Gv v) :
    St (Z.Gv v) (P.cov.pb (X.incl v)) (Kv v) Z.n q := ⟨csys M z, P.cov.pull (X.incl v)⟩

theorem sy_cst {v : Place} (M : MatModel Z v) (z : Z.Gv v) : (P.cst M z).sy = P.sy M := by
  funext s t
  have hc := (St.dgF_h (Z := P.st M) (φ := RingHom.id _) (P.st M).n02 s).comm
    (St.dgF_h (P.st M).n01 t)
  have hc' := (St.dgF_h (Z := P.cst M z) (φ := RingHom.id _) (P.st M).n02 s).comm
    (St.dgF_h (P.st M).n01 t)
  have e : ∀ i j u, (P.cst M z).h i j u = z * (P.st M).h i j u * z⁻¹ := fun i j u => by
    simp only [St.h, csys]; group
  refine (cm_pull (C := P.cov) (X.incl v) hc').trans (Eq.trans ?_
    (cm_pull (C := P.cov) (X.incl v) hc).symm)
  rw [e, e]
  simp only [map_mul, map_inv]
  exact cm_conj (hc.map _) _

/-- The map from the local to the global difference cover. -/
def dloc (v : Place) : (P.cov.pull (X.incl v)).Diff (cjv α v) →* P.cov.Diff (cja X α) :=
  dmap (P.snd v) (fun e f h => by
    change cja X α (P.cov.θ e.1.2) = P.cov.θ f.1.2
    rw [pb_spec, pb_spec, cja_incl]; exact congrArg _ h) fun _ => rfl

theorem θ_dloc {v : Place} (d : (P.cov.pull (X.incl v)).Diff (cjv α v)) :
    (P.dc α).θ (P.dloc α v d) = X.incl v (((P.cov.pull (X.incl v)).diff (cjv α v)).θ d) := by
  obtain ⟨e, f, h, rfl⟩ := exists_cls d
  exact pb_spec e

theorem dloc_ι (v : Place) (c : ZMod q) :
    P.dloc α v (((P.cov.pull (X.incl v)).diff (cjv α v)).ι c) = (P.dc α).ι c := rfl

theorem shf_dloc {v : Place} {d : (P.cov.pull (X.incl v)).Diff (cjv α v)} {c : ZMod q}
    (h : Shf d c) : Shf (P.dloc α v d) c := by
  obtain ⟨e, he, rfl⟩ := h
  have h' : cja X α (P.cov.θ e.1.2) = P.cov.θ e.1.2 := by
    rw [pb_spec, cja_incl]; exact congrArg _ he
  exact ⟨e.1.2, h', by rw [map_mul, dloc_ι, same_eq he, same_eq h']; rfl⟩

/-- The difference cover splits at every split place. -/
theorem exists_dsec {v : Place} (M : MatModel Z v) :
    ∃ t : Z.Gv v →* P.cov.Diff (cja X α), ∀ g, (P.dc α).θ (t g) = X.incl v g := by
  obtain ⟨k, hk⟩ := exists_inner M α
  have key : ∀ i j u, i ≠ j → cjv α v ((P.st M).h i j u) = k * (P.st M).h i j u * k⁻¹ :=
    fun i j u h => hk _ _ ((St.dgG_h (Z := P.st M) h u).trans (mon_one _))
  obtain ⟨s, hs⟩ := ((P.st M).dst (cjv α v)).exists_section_of_sy (sys_gen M) fun s t => by
    have hc := (St.dgF_h (Z := P.st M) (φ := RingHom.id _) (P.st M).n02 s).comm
      (St.dgF_h (P.st M).n01 t)
    refine (cm_diff hc).trans ?_
    rw [key _ _ _ (P.st M).n02, key _ _ _ (P.st M).n01, cm_conj hc, sub_self]
  exact ⟨(P.dloc α v).comp s, fun g => (P.θ_dloc α _).trans (congrArg _ (hs g))⟩

/-- The shift on elements diagonal in the same coordinates as `α`. -/
theorem shf_diag (hL : LocalApi Z) {v : Place} (hv : ¬ Z.An v) (M : MatModel Z v)
    {z : Z.Gv v} {a : Fin Z.n → (Kv v)ˣ}
    (ha : M.ψ (Z.loc v α) * mm M z = mm M z * diagonal fun i => (a i : Kv v))
    {t : Z.Gv v →* P.cov.Diff (cja X α)} (ht : ∀ g, (P.dc α).θ (t g) = X.incl v g)
    {g : Z.Gv v} {x : Fin Z.n → (Kv v)ˣ}
    (hg : (csys M z).m g = diagonal fun i => (x i : Kv v)) (hx : ∏ l, x l = 1) :
    Shf (t g) (∑ l, P.sy M (a l) (x l)) := by
  have hu : IsUnit (diagonal fun i => (a i : Kv v)) := by
    rw [isUnit_iff_isUnit_det, det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun i _ => (a i).ne_zero)
  have hT : (P.cst M z).Tw (cjv α v) a := fun i j u h => (csys M z).inj (hu.mul_right_cancel (by
    rw [csys_cjv M ha, (csys M z).m_x _ _ _ h, (csys M z).m_x _ _ _ h, ← mon_one, mon_tm]; rfl))
  rw [← P.sy_cst M z]
  exact St.shf_map hT (csys_gen M z) (hL.perfect v hv) (X.incl v) (P.dloc α v) (P.θ_dloc α)
    (fun _ _ => P.shf_dloc α) ht hg hx

end PQ

end CountCover.Mt

end
end
