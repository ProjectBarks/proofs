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

public import ThinPart.LevelTheory.LatPow
public import ThinPart.LevelTheory.TorWall
public import ThinPart.LieArith.IntTrace

@[expose] public section

set_option linter.all false

/-!
# Reduction of a Lie lattice modulo a prime

The residue field of a place, the reduction of integral scalars, vectors and matrices, and
the translation of the local conditions of `Shared.Core` into statements about the
reduced bracket.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Finset Matrix ThinPart Place
open LieArith (hgram map_hgram regTest lproj)
open scoped Classical

noncomputable section

/-! ### The residue field -/

section Res
variable {F : Type} [Field F] (P : Place F)

/-- The maximal ideal. -/
def maxI : Ideal P.O where
  carrier := {a | P.Ds 1 a}
  zero_mem' := Ds.zero 1
  add_mem' := Ds.add
  smul_mem' c a ha := (Ds.mul (ds_zero_iff.2 c.2) ha).mono (by omega)

variable {P}

theorem mem_maxI {a : P.O} : a ∈ maxI P ↔ P.Ds 1 a := Iff.rfl

theorem isUnit_of_notMem {a : P.O} (h : a ∉ maxI P) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := fun e => h (by rw [mem_maxI, e]; exact Ds.zero 1)
  obtain ⟨i, u, hu, hu', hu0, e⟩ := P.factor a a.2 h0
  rcases i with _ | i
  · rw [pow_zero, mul_one] at e
    rw [← e] at hu'
    exact IsUnit.of_mul_eq_one ⟨_, hu'⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  · refine absurd ?_ h
    rw [mem_maxI, e, ← zpow_natCast]
    exact (Ds.mul (ds_zero_iff.2 hu) (ds_zpow _)).mono (by omega)

theorem ds_one_iff {a : F} : P.Ds 1 a ↔ a * P.π⁻¹ ∈ P.O := by simp [Ds, mul_comm]

instance : (maxI P).IsMaximal := Ideal.isMaximal_iff.2
  ⟨fun h => P.R_inj ⟨0, by have := P.two_le; omega⟩ ⟨1, P.two_le⟩ (by simp) (ds_one_iff.1 (by
    simpa using (ds_zero_iff.2 (sub_mem (P.R_mem ⟨0, by have := P.two_le; omega⟩)
        (P.R_mem ⟨1, P.two_le⟩))).mul (show P.Ds 1 1 from h))),
   fun J a _ ha hJ => by
    obtain ⟨u, rfl⟩ := isUnit_of_notMem ha
    exact J.eq_top_of_isUnit_mem hJ u.isUnit ▸ Submodule.mem_top⟩

variable (P) in
/-- The residue field. -/
abbrev Res : Type := P.O ⧸ maxI P

instance : Field (Res P) := Ideal.Quotient.field _

variable (P) in
/-- Reduction of scalars. -/
abbrev rq : P.O →+* Res P := Ideal.Quotient.mk _

theorem rq_eq {a b : P.O} : rq P a = rq P b ↔ P.Ds 1 ((a : F) - b) := Ideal.Quotient.eq

theorem rq_zero {a : P.O} : rq P a = 0 ↔ P.Ds 1 a := Ideal.Quotient.eq_zero_iff_mem

variable (P) in
/-- The enumeration of the residue field. -/
def resE : Fin P.q ≃ Res P := Equiv.ofBijective (fun r => rq P ⟨P.R r, P.R_mem r⟩)
  ⟨fun r r' h => by_contra fun hne => P.R_inj r r' hne (ds_one_iff.1 (rq_eq.1 h)), fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨r, hr⟩ := P.R_surj a a.2
    exact ⟨r, (rq_eq.2 (ds_one_iff.2 hr)).symm⟩⟩

instance : Fintype (Res P) := Fintype.ofEquiv _ (resE P)

theorem card_res : Fintype.card (Res P) = P.q := by rw [← Fintype.card_congr (resE P)]; simp

/-! ### Reduction as a total function -/

variable (P) in
/-- Reduction of an integral scalar. -/
def rs (a : F) : Res P := if h : a ∈ P.O then rq P ⟨a, h⟩ else 0

theorem rs_coe (a : P.O) : rs P a = rq P a := dite_eq_left a.2

theorem rs_zero_iff {a : F} (ha : P.Ds 0 a) : rs P a = 0 ↔ P.Ds 1 a :=
  (Iff.of_eq (congrArg (· = 0) (rs_coe ⟨a, ds_zero_iff.1 ha⟩))).trans rq_zero

variable {D : ℕ}

variable (P) in
/-- Reduction of an integral vector. -/
def rv (x : Vec D F) : Vec D (Res P) := fun i => rs P (x i)

variable (P) in
/-- Reduction of an integral matrix. -/
def rm (M : Mat D F) : Mat D (Res P) := M.map (rs P)

/-- Lift of an integral vector. -/
def lv {x : Vec D F} (h : P.Dv 0 x) : Vec D P.O := fun i => ⟨x i, ds_zero_iff.1 (h i)⟩

theorem up_lv {x : Vec D F} (h : P.Dv 0 x) : P.O.subtype ∘ lv h = x := rfl
theorem dv_up (x : Vec D P.O) : P.Dv 0 (P.O.subtype ∘ x) := fun i => ds_zero_iff.2 (x i).2
theorem rv_up (x : Vec D P.O) : rv P (P.O.subtype ∘ x) = rq P ∘ x := funext fun i => rs_coe (x i)
theorem rm_up (M : Mat D P.O) : rm P (P.O.subtype.mapMatrix M) = (rq P).mapMatrix M :=
  Matrix.ext fun i j => rs_coe (M i j)

theorem up_inj : Function.Injective (P.O.subtype.mapMatrix (m := Fin D)) :=
  map_injective Subtype.val_injective

theorem upv_inj : Function.Injective fun x : Vec D P.O => P.O.subtype ∘ x :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

variable {M N : Mat D F} {x y : Vec D F}

theorem rm_mul (hM : P.Dm 0 M) (hN : P.Dm 0 N) : rm P (M * N) = rm P M * rm P N := by
  change rm P (P.O.subtype.mapMatrix hM.lift * P.O.subtype.mapMatrix hN.lift) =
    rm P (P.O.subtype.mapMatrix hM.lift) * rm P (P.O.subtype.mapMatrix hN.lift)
  rw [← map_mul, rm_up, rm_up, rm_up, map_mul]

theorem rm_one : rm P (1 : Mat D F) = 1 := by
  rw [← map_one (P.O.subtype.mapMatrix (m := Fin D)), rm_up, map_one]

theorem rm_pow (hM : P.Dm 0 M) (k : ℕ) : rm P (M ^ k) = rm P M ^ k := by
  change rm P (P.O.subtype.mapMatrix hM.lift ^ k) = rm P (P.O.subtype.mapMatrix hM.lift) ^ k
  rw [← map_pow, rm_up, rm_up, map_pow]

theorem dm_pow (hM : P.Dm 0 M) (k : ℕ) : P.Dm 0 (M ^ k) := by
  change P.Dm 0 (P.O.subtype.mapMatrix hM.lift ^ k)
  rw [← map_pow]; exact dm_map _

theorem rm_eq_iff (hM : P.Dm 0 M) (hN : P.Dm 0 N) : rm P M = rm P N ↔ P.Dm 1 (M - N) := by
  change rm P (P.O.subtype.mapMatrix hM.lift) = rm P (P.O.subtype.mapMatrix hN.lift) ↔ _
  rw [rm_up, rm_up, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => rq_eq

theorem rv_eq_iff (hx : P.Dv 0 x) (hy : P.Dv 0 y) : rv P x = rv P y ↔ P.Dv 1 (x - y) := by
  rw [← up_lv hx, ← up_lv hy, rv_up, rv_up, funext_iff]
  exact forall_congr' fun i => rq_eq

theorem rv_zero_iff (hx : P.Dv 0 x) : rv P x = 0 ↔ P.Dv 1 x :=
  funext_iff.trans (forall_congr' fun i => rs_zero_iff (hx i))

theorem comp_mulVec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Mat D R)
    (x : Vec D R) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec _ _ i

theorem rv_mulVec (hM : P.Dm 0 M) (hx : P.Dv 0 x) : rv P (M *ᵥ x) = rm P M *ᵥ rv P x := by
  change rv P (P.O.subtype.mapMatrix hM.lift *ᵥ (P.O.subtype ∘ lv hx)) =
    rm P (P.O.subtype.mapMatrix hM.lift) *ᵥ rv P (P.O.subtype ∘ lv hx)
  rw [RingHom.mapMatrix_apply, ← comp_mulVec, ← RingHom.mapMatrix_apply, rv_up, rv_up, rm_up,
    comp_mulVec]; rfl

theorem exists_rv (z : Vec D (Res P)) : ∃ x : Vec D F, P.Dv 0 x ∧ rv P x = z :=
  ⟨P.O.subtype ∘ fun i => (z i).out, dv_up _, by rw [rv_up]; exact funext fun i => Quotient.out_eq _⟩

theorem exists_rm (Z : Mat D (Res P)) : ∃ M : Mat D F, P.Dm 0 M ∧ rm P M = Z :=
  ⟨P.O.subtype.mapMatrix (Z.map Quotient.out), dm_map _, by
    rw [rm_up]; exact Matrix.ext fun i j => Quotient.out_eq _⟩

/-! ### Brackets over the local ring -/

/-- The reduction of the regularity test. -/
def rproj {R : Type} [CommRing R] (c : Bracket D R) (M : Mat D R) : Vec D R :=
  fun i => (M * ad c ((killingMat c)⁻¹ *ᵥ Pi.single i 1)).trace

def rtest {R : Type} [CommRing R] (c : Bracket D R) (m : ℕ) (g : Mat D R) : R :=
  hgram (m + 1) (ad c (rproj c g)) * hgram (m + 1) g

theorem map_rtest {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : Bracket D R}
    (hc : IsUnit (killingMat c).det) (m : ℕ) (g : Mat D R) :
    f (rtest c m g) = rtest (c.map f) m (g.map f) := by
  have hinv : ((killingMat c).map f)⁻¹ = ((killingMat c)⁻¹).map f :=
    inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ hc]; simp)
  have : f ∘ rproj c g = rproj (c.map f) (g.map f) := funext fun i => by
    simp only [rproj, Function.comp_apply, LieArith.killingMat_map, hinv,
      ← LieArith.comp_single f, ← comp_mulVec, LieArith.ad_map, ← Matrix.map_mul]
    exact AddMonoidHom.map_trace f _
  rw [rtest, rtest, map_mul, map_hgram, map_hgram, ← this, LieArith.ad_map]

/-- An integral bracket over the local ring. -/
def lb {c : Bracket D F} (h : ∀ i j l, c i j l ∈ P.O) : Bracket D P.O :=
  fun i j l => ⟨c i j l, h i j l⟩

variable (P) in
/-- The reduction of an integral bracket. -/
def rb (c : Bracket D F) : Bracket D (Res P) := c.map (rs P)

variable {c : Bracket D F}

theorem up_lb (h : ∀ i j l, c i j l ∈ P.O) : (lb h).map P.O.subtype = c := rfl

theorem rb_eq (h : ∀ i j l, c i j l ∈ P.O) : rb P c = (lb h).map (rq P) := by
  ext i j l; exact rs_coe (lb h i j l)

theorem dv_br (h : ∀ i j l, c i j l ∈ P.O) (hx : P.Dv 0 x) (hy : P.Dv 0 y) :
    P.Dv 0 (br c x y) := by
  rw [← up_lb h, ← up_lv hx, ← up_lv hy, LieArith.br_map]; exact dv_up _

theorem rv_br (h : ∀ i j l, c i j l ∈ P.O) (hx : P.Dv 0 x) (hy : P.Dv 0 y) :
    rv P (br c x y) = br (rb P c) (rv P x) (rv P y) := by
  rw [rb_eq h, ← up_lv hx, ← up_lv hy, rv_up, rv_up, LieArith.br_map, ← rv_up, ← LieArith.br_map]
  rfl

theorem up_killingMat (h : ∀ i j l, c i j l ∈ P.O) :
    (killingMat (lb h)).map P.O.subtype = killingMat c := (LieArith.killingMat_map _).symm

theorem rm_killingMat (h : ∀ i j l, c i j l ∈ P.O) :
    rm P (killingMat c) = killingMat (rb P c) := by
  rw [rb_eq h, LieArith.killingMat_map, ← up_killingMat h]
  exact rm_up _

theorem isSemisimple_lb (hc : IsSemisimple c) (h : ∀ i j l, c i j l ∈ P.O)
    (hd : IsUnit (killingMat (rb P c)).det) : IsSemisimple (lb h) where
  alt x := upv_inj (by
    change P.O.subtype ∘ _ = P.O.subtype ∘ _
    rw [← LieArith.br_map, up_lb, hc.alt]; exact funext fun _ => (map_zero _).symm)
  jacobi x y z := upv_inj (by
    change P.O.subtype ∘ _ = P.O.subtype ∘ _
    rw [show P.O.subtype ∘ (br (lb h) (br (lb h) x y) z + br (lb h) y (br (lb h) x z)) =
      P.O.subtype ∘ br (lb h) (br (lb h) x y) z + P.O.subtype ∘ br (lb h) y (br (lb h) x z)
      from rfl]
    simp only [← LieArith.br_map, up_lb]
    exact hc.jacobi _ _ _)
  nondeg := isUnit_of_notMem fun h0 => hd.ne_zero (by
    rw [rb_eq h, LieArith.killingMat_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact rq_zero.2 h0)

theorem isSemisimple_rb (hc : IsSemisimple c) (h : ∀ i j l, c i j l ∈ P.O)
    (hd : IsUnit (killingMat (rb P c)).det) : IsSemisimple (rb P c) :=
  rb_eq h ▸ LieArith.isSemisimple_map _ (isSemisimple_lb hc h hd)

theorem noMore_rb (h : ∀ i j l, c i j l ∈ P.O) {m : ℕ} (hm : NoMoreP c m) :
    NoMoreP (rb P c) m :=
  rb_eq h ▸ (NoMoreP.of_map P.O.subtype Subtype.val_injective (c := lb h) hm).map _

theorem regTest_rb (hc : IsSemisimple c) (h : ∀ i j l, c i j l ∈ P.O)
    (hd : IsUnit (killingMat (rb P c)).det) (m : ℕ) (hM : P.Dm 0 M)
    (h0 : ¬ P.Ds 1 (regTest c m M)) : regTest (rb P c) m (rm P M) ≠ 0 := by
  have hu := (isSemisimple_lb hc h hd).nondeg
  have e1 : P.O.subtype (rtest (lb h) m hM.lift) = regTest c m M := map_rtest P.O.subtype hu m hM.lift
  have e2 : rq P (rtest (lb h) m hM.lift) = regTest (rb P c) m (rm P M) := by
    rw [map_rtest (rq P) hu m hM.lift, ← rb_eq h, show rm P M = _ from rm_up hM.lift]; rfl
  rw [← e2, Ne, rq_zero]; exact fun h' => h0 (e1 ▸ h')

end Res

/-! ### Change of basis -/

section Reb
variable {F : Type} [Field F] {D : ℕ} {c : Bracket D F}

/-- Conjugation by `B⁻¹`. -/
def cjm (B : (Mat D F)ˣ) : Mat D F ≃+* Mat D F where
  toFun M := ((B⁻¹ : (Mat D F)ˣ) : Mat D F) * M * B
  invFun M := (B : Mat D F) * M * ((B⁻¹ : (Mat D F)ˣ) : Mat D F)
  left_inv M := by simp [mul_assoc]
  right_inv M := by simp [mul_assoc]
  map_mul' M N := by simp [mul_assoc]
  map_add' M N := by simp [mul_add, add_mul]

theorem trace_cjm (B : (Mat D F)ˣ) (M : Mat D F) : (cjm B M).trace = M.trace :=
  trace_units_conj' B M

theorem hgram_cjm (B : (Mat D F)ˣ) (k : ℕ) (M : Mat D F) : hgram k (cjm B M) = hgram k M := by
  simp only [hgram, ← map_pow, trace_cjm]

theorem ad_reb (B : (Mat D F)ˣ) (x : Vec D F) :
    ad (Ad.rebase c B) x = cjm B (ad c ((B : Mat D F) *ᵥ x)) := Ad.ad_rebase B x

theorem cjm_mulVec (B : (Mat D F)ˣ) (M : Mat D F) (x : Vec D F) :
    cjm B M *ᵥ x = ((B⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ M *ᵥ (B : Mat D F) *ᵥ x := by
  rw [mulVec_mulVec, mulVec_mulVec]; rfl

theorem regTest_reb (hc : IsSemisimple c) (B : (Mat D F)ˣ) (m : ℕ) (g : Mat D F) :
    regTest (Ad.rebase c B) m (cjm B g) = regTest c m g := by
  have : lproj (Ad.rebase c B) (cjm B g) = ((B⁻¹ : (Mat D F)ˣ) : Mat D F) *ᵥ lproj c g :=
    Ad.kil_ext (Ad.isSemisimple_rebase hc B) fun z => by
      rw [Ad.kil_proj (Ad.isSemisimple_rebase hc B), Ad.killing_rebase, Ad.mulVec_inv_mulVec,
        Ad.kil_proj hc, ad_reb, ← map_mul, trace_cjm]
  rw [regTest, regTest, this, ad_reb, Ad.mulVec_inv_mulVec, hgram_cjm, hgram_cjm]

theorem NoMore.reb [Infinite F] (B : (Mat D F)ˣ) {m : ℕ} (h : NoMoreP c m) :
    NoMoreP (Ad.rebase c B) m :=
  NoMore.poly fun k hk x => by rw [ad_reb, hgram_cjm]; exact h.noMore k hk _

end Reb

end

end LevelTheory.Loc
