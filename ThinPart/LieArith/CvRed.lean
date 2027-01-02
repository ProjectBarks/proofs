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

public import ThinPart.LieArith.CvTr
public import ThinPart.Shared.Tor.Val

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Reduction of recognized pairs modulo a prime -/

open WeightModel.HW (Vld nn bk tm mdl ixOf cq dat du)
open Shared.Tor (Pm Dp Dm Dv Ig rc rc_prime nat_mem_iff ord_nat_eq_zero dp_iff dp_nat dp_intCast)
open Shared.Torus (ord)

/-! ### Descent along field embeddings -/

theorem idn_of_map {X : Dat} {R R' : Type} [CommRing R] [CommRing R'] (Q : Coef X R)
    (φ : R →+* R') (hφ : Function.Injective φ) {A : Mat X.n R} {B : Mat X.D R}
    (h : (Q.map φ).Idn (A.map φ) (B.map φ)) : Q.Idn A B := by
  simp only [Coef.Idn, funext (Q.f_map φ A), Coef.mp_map, Coef.ψ0, Coef.ψj, mnr_map, ← map_mul,
    ← map_prod, ← map_pow] at h
  exact ⟨hφ h.1, fun j => hφ (h.2 j)⟩

theorem isUnit_of_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') {m : ℕ} {A : Mat m F}
    (h : IsUnit (A.map f)) : IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h ⊢
  exact fun e => h (by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, e, map_zero])

/-! ### Constants over a ring -/

/-- The constants of the model over a ring. -/
structure Cst (S : RSys) (D : ℕ) (R : Type) where
  t : Fin D → Mat (nn S) R
  c : Bracket D R
  iv : ℕ → R

namespace Cst
variable {S : RSys} {D : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (K : Cst S D R)

def map (f : R →+* R') : Cst S D R' := ⟨fun l => (K.t l).map f, K.c.map f, f ∘ K.iv⟩

def τ (x : Vec D R) : Mat (nn S) R := ∑ l, x l • K.t l

def ex {m : ℕ} (A : Mat m R) : Mat m R := ∑ i ∈ range (m + 1), K.iv i • A ^ i

variable {h : S.r + S.m = D}

variable (h) in
def nv (a : Fin D → ℕ) : Vec D R := posV (dat S h) fun i => a i

/-- The equations over a ring. -/
structure Rec (hv : Vld h) (A : Mat (nn S) R) (B : Mat D R) : Prop where
  bd : ∀ p q, bk S p ≠ bk S q → A p q = 0
  act : ∀ i, A * K.τ (Pi.single i 1) = K.τ (B *ᵥ Pi.single i 1) * A
  idn : ∀ a, (hv.coef R).Idn (K.ex (K.τ (nv h a)) * A) (K.ex (ad K.c (nv h a)) * B)

variable {K} (f : R →+* R')

theorem mv (A : Mat D R) (x : Vec D R) : A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec _ _ i).symm

theorem τ_map (x : Vec D R) : (K.map f).τ (f ∘ x) = (K.τ x).map f := by
  ext i j; simp [τ, map, Matrix.sum_apply]

theorem ex_map {m : ℕ} (A : Mat m R) : (K.map f).ex (A.map f) = (K.ex A).map f := by
  ext i j
  simp only [ex, map, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum,
    smul_eq_mul, map_mul, Function.comp_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [← Matrix.map_pow]; rfl

theorem nv_map (a : Fin D → ℕ) : f ∘ (nv h a : Vec D R) = nv h a := funext fun i => by
  simp only [nv, posV, Function.comp_apply]; split_ifs <;> simp

theorem Rec.map {hv : Vld h} {A : Mat (nn S) R} {B : Mat D R} (r : K.Rec hv A B) :
    (K.map f).Rec hv (A.map f) (B.map f) where
  bd p q e := by rw [map_apply, r.bd p q e, map_zero]
  act i := by
    rw [← comp_single f, mv, τ_map, τ_map, ← Matrix.map_mul, ← Matrix.map_mul, r.act]
  idn a := by
    have := Coef.Idn.map _ f (r.idn a)
    rwa [hv.coef_map, Matrix.map_mul, Matrix.map_mul, ← ex_map, ← ex_map, ← τ_map, ← ad_map,
      nv_map] at this

theorem Rec.of_map (hf : Function.Injective f) {hv : Vld h} {A : Mat (nn S) R} {B : Mat D R}
    (r : (K.map f).Rec hv (A.map f) (B.map f)) : K.Rec hv A B where
  bd p q e := hf (by rw [map_zero]; exact r.bd p q e)
  act i := map_injective hf (by
    have := r.act i
    rwa [← comp_single f, mv, τ_map, τ_map, ← Matrix.map_mul, ← Matrix.map_mul] at this)
  idn a := idn_of_map _ f hf (by
    have := r.idn a
    rwa [← hv.coef_map f, ← nv_map f, τ_map, show (K.map f).c = K.c.map f from rfl, ad_map,
      ex_map, ex_map, ← Matrix.map_mul, ← Matrix.map_mul] at this)

variable (h) in
/-- The constants over a field. -/
def of (F : Type) [Field F] : Cst S D F :=
  ⟨fun l => tm h F (Pi.single l 1), cf h F, fun i => (i.factorial : F)⁻¹⟩

theorem τ_of {F : Type} [Field F] (x : Vec D F) : (of h F).τ x = tm h F x := by
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [τ, of, map_sum]

theorem rec_of_iff {F : Type} [Field F] {hv : Vld h} {A : Mat (nn S) F} {B : Mat D F} :
    Cv.Rec hv A B ↔ IsUnit A ∧ IsUnit B ∧ (of h F).Rec hv A B := by
  refine ⟨fun r => ⟨r.ua, r.ub, r.bd, fun i => ?_, fun a => ?_⟩, fun ⟨a, b, r⟩ =>
    ⟨a, b, r.bd, fun i => ?_, fun a => ?_⟩⟩
  · rw [τ_of, τ_of]; exact r.act i
  · rw [τ_of]; exact r.idn a
  · rw [← τ_of, ← τ_of]; exact r.act i
  · rw [← τ_of]; exact r.idn a

theorem of_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') : (of h F).map f = of h F' := by
  unfold map of
  congr 1
  · funext l; rw [tm_map, comp_single]
  · exact cf_map f
  · funext i; simp

end Cst

theorem Rec.of_map {S : RSys} {D : ℕ} {h : S.r + S.m = D} {hv : Vld h} {F F' : Type} [Field F]
    [Field F'] (f : F →+* F') {A : Mat (nn S) F} {B : Mat D F} (r : Rec hv (A.map f) (B.map f)) :
    Rec hv A B := by
  obtain ⟨a, b, r⟩ := Cst.rec_of_iff.1 r
  rw [← Cst.of_map f] at r
  exact Cst.rec_of_iff.2 ⟨isUnit_of_map f a, isUnit_of_map f b, r.of_map f f.injective⟩

/-! ### Local rings -/

section Loc
variable {L : Type} [Field L] [NumberField L] (w : Pm L)

/-- The local ring at `w`. -/
def Ow : Subring L where
  carrier := {x | Dp w 0 x}
  mul_mem' ha hb := Dp.mul' ha hb le_rfl
  one_mem' := Shared.Tor.dp_one w
  add_mem' := Dp.add
  zero_mem' := Shared.Tor.dp_zero w 0
  neg_mem' := Dp.neg

variable {w}

theorem mem_Ow {x : L} : x ∈ Ow w ↔ Dp w 0 x := Iff.rfl

/-- A reduction map at `w`. -/
structure Rd (w : Pm L) (E : Type) [Field E] where
  ρ : Ow w →+* E
  zero : ∀ x : Ow w, ρ x = 0 ↔ Dp w 1 x

/-- Lift of an integral matrix. -/
def lm {m : ℕ} {A : Mat m L} (hA : Dm w 0 A) : Mat m (Ow w) := Matrix.of fun i j => ⟨A i j, hA i j⟩

theorem lm_up {m : ℕ} {A : Mat m L} (hA : Dm w 0 A) : (lm hA).map (Ow w).subtype = A := rfl

theorem dm_up {m : ℕ} (A : Mat m (Ow w)) : Dm w 0 (A.map (Ow w).subtype) := fun i j => (A i j).2

theorem up_inj {m : ℕ} : Function.Injective fun A : Mat m (Ow w) => A.map (Ow w).subtype :=
  map_injective Subtype.val_injective

/-- Lift of an integral invertible matrix. -/
def lu {m : ℕ} {g : (Mat m L)ˣ} (hg : Ig w g) : (Mat m (Ow w))ˣ :=
  ⟨lm hg.1, lm hg.2, up_inj (by
    change (lm hg.1 * lm hg.2).map _ = (1 : Mat m (Ow w)).map _
    rw [Matrix.map_mul, lm_up, lm_up, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]),
    up_inj (by
    change (lm hg.2 * lm hg.1).map _ = (1 : Mat m (Ow w)).map _
    rw [Matrix.map_mul, lm_up, lm_up, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)])⟩

theorem mu_lu {m : ℕ} {g : (Mat m L)ˣ} (hg : Ig w g) :
    Units.map ((Ow w).subtype.mapMatrix (m := Fin m)).toMonoidHom (lu hg) = g := rfl

namespace Rd
variable {E : Type} [Field E] (r : Rd w E)

/-- Reduction of an integral matrix. -/
def m {m : ℕ} (A : Mat m L) : Mat m E :=
  open Classical in if hA : Dm w 0 A then (lm hA).map r.ρ else 0

theorem m_up {m : ℕ} (A : Mat m (Ow w)) : r.m (A.map (Ow w).subtype) = A.map r.ρ :=
  dif_pos (dm_up A)

theorem m_eq {m : ℕ} {A : Mat m L} (hA : Dm w 0 A) : r.m A = (lm hA).map r.ρ := dif_pos hA

theorem m_mul {m : ℕ} {A B : Mat m L} (hA : Dm w 0 A) (hB : Dm w 0 B) :
    r.m (A * B) = r.m A * r.m B := by
  rw [← lm_up hA, ← lm_up hB, ← Matrix.map_mul, m_up, m_up, m_up, Matrix.map_mul]

theorem m_one {m : ℕ} : r.m (1 : Mat m L) = 1 := by
  rw [← Matrix.map_one (Ow w).subtype (map_zero _) (map_one _), m_up,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem m_eq_iff {m : ℕ} {A B : Mat m L} (hA : Dm w 0 A) (hB : Dm w 0 B) :
    r.m A = r.m B ↔ Dm w 1 (A - B) := by
  rw [r.m_eq hA, r.m_eq hB, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← sub_eq_zero, map_apply, map_apply, ← map_sub, r.zero]; rfl

/-- Reduction of an integral invertible matrix. -/
def u {m : ℕ} {g : (Mat m L)ˣ} (hg : Ig w g) : (Mat m E)ˣ :=
  Units.map (r.ρ.mapMatrix (m := Fin m)).toMonoidHom (lu hg)

theorem coe_u {m : ℕ} {g : (Mat m L)ˣ} (hg : Ig w g) : (r.u hg : Mat m E) = r.m g :=
  (r.m_eq hg.1).symm

theorem m_cju {m : ℕ} {g : (Mat m L)ˣ} (hg : Ig w g) {A : Mat m L} (hA : Dm w 0 A) :
    r.m (cju g A) = cju (r.u hg) (r.m A) := by
  rw [cju, r.m_mul (hg.1.mul' hA le_rfl) hg.2, r.m_mul hg.1 hA, r.m_eq hg.1, r.m_eq hg.2]; rfl

end Rd

theorem dm_cju {m : ℕ} {g : (Mat m L)ˣ} (hg : Ig w g) {A : Mat m L} (hA : Dm w 0 A) :
    Dm w 0 (cju g A) := (hg.1.mul' hA le_rfl).mul' hg.2 le_rfl

/-! ### Rationals in the local ring -/

theorem dp_inv_nat {n : ℕ} (hn : ¬ rc w ∣ n) : Dp w 0 (n : L)⁻¹ := by
  have h0 : (n : L) ≠ 0 := Nat.cast_ne_zero.2 fun e => hn (e ▸ dvd_zero _)
  rw [dp_iff (inv_ne_zero h0), Shared.Tor.ord_inv h0, ord_nat_eq_zero hn]; simp

theorem dp_rat {q : ℚ} (hq : ¬ rc w ∣ q.den) : Dp w 0 (q : L) := by
  rw [Rat.cast_def, div_eq_mul_inv]; exact (dp_intCast w _).mul' (dp_inv_nat hq) le_rfl

variable {E : Type} [Field E] (r : Rd w E)

theorem Rd.inv_nat {n : ℕ} (hn : ¬ rc w ∣ n) (x : Ow w) (hx : (x : L) = (n : L)⁻¹) :
    r.ρ x = (n : E)⁻¹ := by
  have h0 : (n : L) ≠ 0 := Nat.cast_ne_zero.2 fun e => hn (e ▸ dvd_zero _)
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_natCast r.ρ, ← map_mul, ← map_one r.ρ]
  congr 1
  exact Subtype.ext (by push_cast; rw [hx, inv_mul_cancel₀ h0])

theorem Rd.rat {q : ℚ} (hq : ¬ rc w ∣ q.den) (x : Ow w) (hx : (x : L) = q) : r.ρ x = q := by
  have : x = q.num * ⟨_, dp_inv_nat hq⟩ := Subtype.ext (by
    rw [hx, Rat.cast_def, div_eq_mul_inv]; push_cast; rfl)
  rw [this, map_mul, map_intCast, r.inv_nat hq _ rfl, Rat.cast_def, div_eq_mul_inv]

end Loc

/-! ### The constants in the local ring -/

section Cst
variable {S : RSys} {D : ℕ} (h : S.r + S.m = D)

/-- A common multiple of the denominators of the constants. -/
def den : ℕ := (max D (nn S)).factorial *
  ((∏ l, ∏ i, ∏ j, (tm h ℚ (Pi.single l 1) i j).den) *
  (∏ l, ∏ i, ∏ j, (du S ((ixOf S h).symm l) i j).den) * ∏ i, ∏ j, ∏ l, (cq h i j l).den)

theorem den_pos : 0 < den h := by
  unfold den
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (Nat.mul_pos
    (prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _)
    (prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _))
    (prod_pos fun _ _ => prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _))

theorem dvd_prod3 {a b c : ℕ} (f : Fin a → Fin b → Fin c → ℕ) (i : Fin a) (j : Fin b) (l : Fin c) :
    f i j l ∣ ∏ i, ∏ j, ∏ l, f i j l :=
  (dvd_prod_of_mem (f i j) (mem_univ l)).trans ((dvd_prod_of_mem (fun j => ∏ l, f i j l)
    (mem_univ j)).trans (dvd_prod_of_mem (fun i => ∏ j, ∏ l, f i j l) (mem_univ i)))

variable {h} {L : Type} [Field L] [NumberField L] {w : Pm L}

theorem den_t (hw : ¬ rc w ∣ den h) (l : Fin D) (i j : Fin (nn S)) :
    ¬ rc w ∣ (tm h ℚ (Pi.single l 1) i j).den := fun e => hw
  (e.trans ((dvd_prod3 (fun l i j => (tm h ℚ (Pi.single l 1) i j).den) l i j).trans
    ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _)))))

theorem den_du (hw : ¬ rc w ∣ den h) (l : Fin D) (i j : Fin (nn S)) :
    ¬ rc w ∣ (du S ((ixOf S h).symm l) i j).den := fun e => hw
  (e.trans ((dvd_prod3 (fun l i j => (du S ((ixOf S h).symm l) i j).den) l i j).trans
    ((dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _)))))

theorem den_c (hw : ¬ rc w ∣ den h) (i j l : Fin D) : ¬ rc w ∣ (cq h i j l).den := fun e => hw
  (e.trans ((dvd_prod3 (fun i j l => (cq h i j l).den) i j l).trans
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))))

theorem den_fac (hw : ¬ rc w ∣ den h) {i : ℕ} (hi : i ≤ max D (nn S)) : ¬ rc w ∣ i.factorial :=
  fun e => hw ((e.trans (Nat.factorial_dvd_factorial hi)).trans (dvd_mul_right _ _))

theorem tm_single_q (l : Fin D) : tm h L (Pi.single l 1) = (tm h ℚ (Pi.single l 1)).map Rat.cast := by
  rw [WeightModel.HW.tm_single', WeightModel.HW.tm_single']; ext i j; simp [WeightModel.HW.mq]

/-- The constants in the local ring. -/
def cstO (hw : ¬ rc w ∣ den h) : Cst S D (Ow w) where
  t l := Matrix.of fun i j => ⟨_, dp_rat (den_t hw l i j)⟩
  c i j l := ⟨_, dp_rat (den_c hw i j l)⟩
  iv i := open Classical in if hi : i ≤ max D (nn S) then ⟨_, dp_inv_nat (den_fac hw hi)⟩ else 0

theorem ex_congr {R : Type} [CommRing R] {K K' : Cst S D R} {m : ℕ} (hm : m ≤ max D (nn S))
    (e : ∀ i ≤ max D (nn S), K.iv i = K'.iv i) (A : Mat m R) : K.ex A = K'.ex A :=
  sum_congr rfl fun i hi => by rw [e i (by have := mem_range.1 hi; omega)]

theorem Cst.Rec.congr {R : Type} [CommRing R] {K K' : Cst S D R} {hv : Vld h}
    {A : Mat (nn S) R} {B : Mat D R} (ht : K.t = K'.t) (hc : K.c = K'.c)
    (e : ∀ i ≤ max D (nn S), K.iv i = K'.iv i) (r : K.Rec hv A B) : K'.Rec hv A B := by
  have eτ : K.τ = K'.τ := by funext x; rw [Cst.τ, Cst.τ, ht]
  refine ⟨r.bd, fun i => eτ ▸ r.act i, fun a => ?_⟩
  have := r.idn a
  rwa [ex_congr (le_max_right _ _) e, ex_congr (le_max_left _ _) e, eτ, hc] at this

theorem cstO_up (hw : ¬ rc w ∣ den h) : ((cstO hw).map (Ow w).subtype).t = (Cst.of h L).t ∧
    ((cstO hw).map (Ow w).subtype).c = (Cst.of h L).c ∧
    ∀ i ≤ max D (nn S), ((cstO hw).map (Ow w).subtype).iv i = (Cst.of h L).iv i := by
  refine ⟨funext fun l => (tm_single_q l).symm, rfl, fun i hi => ?_⟩
  simp only [Cst.map, cstO, dif_pos hi, Cst.of, Function.comp_apply]; rfl

theorem cstO_rd {E : Type} [Field E] (r : Rd w E) (hw : ¬ rc w ∣ den h) :
    ((cstO hw).map r.ρ).t = (Cst.of h E).t ∧ ((cstO hw).map r.ρ).c = (Cst.of h E).c ∧
    ∀ i ≤ max D (nn S), ((cstO hw).map r.ρ).iv i = (Cst.of h E).iv i := by
  refine ⟨funext fun l => ?_, ?_, fun i hi => ?_⟩
  · change _ = tm h E _
    rw [WeightModel.HW.tm_single']
    ext i j
    refine (r.rat (den_t hw l i j) _ rfl).trans ?_
    rw [WeightModel.HW.tm_single']; simp [WeightModel.HW.mq]
  · funext i j l; exact r.rat (den_c hw i j l) _ rfl
  · simp only [Cst.map, cstO, dif_pos hi, Cst.of, Function.comp_apply]
    exact r.inv_nat (den_fac hw hi) _ rfl

/-- **Reduction of recognized pairs.** -/
theorem Rec.red {E : Type} [Field E] (r : Rd w E) (hw : ¬ rc w ∣ den h) {hv : Vld h}
    {A : (Mat (nn S) L)ˣ} {B : (Mat D L)ˣ} (hA : Ig w A) (hB : Ig w B)
    (hr : Rec hv (A : Mat (nn S) L) (B : Mat D L)) : Rec hv (r.m A) (r.m B) := by
  obtain ⟨-, -, hr⟩ := Cst.rec_of_iff.1 hr
  obtain ⟨t1, c1, e1⟩ := cstO_up hw
  obtain ⟨t2, c2, e2⟩ := cstO_rd r hw
  have := ((Cst.Rec.of_map (K := cstO hw) (Ow w).subtype Subtype.val_injective (A := lm hA.1)
    (B := lm hB.1) (hr.congr t1.symm c1.symm fun i hi => (e1 i hi).symm)).map r.ρ).congr t2 c2 e2
  rw [r.m_eq hA.1, r.m_eq hB.1]
  exact Cst.rec_of_iff.2 ⟨(r.u hA).isUnit, (r.u hB).isUnit, this⟩

theorem dm_tm (hw : ¬ rc w ∣ den h) {x : Vec D L} (hx : Dv w 0 x) : Dm w 0 (tm h L x) := by
  rw [← Cst.τ_of]
  obtain ⟨t1, -⟩ := cstO_up hw
  rw [show (Cst.of h L).τ x = ((cstO hw).map (Ow w).subtype).τ x by rw [Cst.τ, Cst.τ, t1],
    show x = (Ow w).subtype ∘ fun i => (⟨x i, hx i⟩ : Ow w) from rfl, Cst.τ_map]
  exact dm_up _

theorem dv_of_tm (hv : Vld h) (hw : ¬ rc w ∣ den h) {x : Vec D L} (hx : Dm w 0 (tm h L x)) :
    Dv w 0 x := fun l => by
  obtain ⟨a, rfl⟩ := (ixOf S h).surjective l
  rw [← WeightModel.HW.tr_du_tm h hv.tg x a]
  refine Dm.trace (Dm.mul' (fun i j => dp_rat (q := du S a i j) ?_) hx le_rfl)
  simpa using den_du hw (ixOf S h a) i j

end Cst

end

end LieArith.Cv
