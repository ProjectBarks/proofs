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
public import DegreeSixKernel.CountCover.Mt.Cv.Bruhat
public import DegreeSixKernel.CountCover.Mt.Cv.Frame
public import DegreeSixKernel.CountCover.Mt.Cv.Sym
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The Steinberg symbol of a cover over a field

For an embedding `φ : F →+* D` of a field, the symbol `c` restricted to `F` is a
bimultiplicative Steinberg symbol, and the commutator pairing on diagonal matrices with
entries in `F` is `∑ i, c (a i) (b i)`. When `D` itself is a field and `c` vanishes, the
cover splits.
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

open Matrix Cov

section Aux

variable {F D : Type} [Field F] [DivisionRing D] {r : ℕ}

/-- The image of a unit. -/
def um (φ : F →+* D) : Fˣ →* Dˣ := Units.map (φ : F →* D)

@[simp] theorem coe_um (φ : F →+* D) (u : Fˣ) : (um φ u : D) = φ u := rfl

theorem um_neg (φ : F →+* D) (u : Fˣ) : um φ (-u) = -um φ u := Units.ext (by simp)

theorem um_comm (φ : F →+* D) (u v : Fˣ) : um φ u * um φ v = um φ v * um φ u := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem cmr_um (φ : F →+* D) (u v : Fˣ) : cmr (um φ u) (um φ v) = 1 := by
  rw [cmr, um_comm φ u v]; group

theorem ha_map (φ : F →+* D) (i j : Fin r) (u : Fˣ) :
    ha i j (um φ u) = fun l => um φ (ha i j u l) := by
  funext l; unfold ha; split_ifs <;> simp

theorem prod_ha {i j : Fin r} (h : i ≠ j) (u : Fˣ) : ∏ l, ha i j u l = 1 := by
  rw [Finset.prod_eq_mul i j h (fun l _ hl => ha_other hl.1 hl.2 u) (by simp) (by simp),
    ha_left, ha_right h, mul_inv_cancel]

theorem ha_eq {i j : Fin r} (h : i ≠ j) (u : Fˣ) :
    ha i j u = Pi.mulSingle i u * Pi.mulSingle j u⁻¹ := by
  funext l
  by_cases hi : l = i
  · subst hi; simp [h]
  · by_cases hj : l = j
    · subst hj; simp [ha_right h, hi]
    · simp [ha_other hi hj, hi, hj]

/-- A homomorphism out of `Fˣ` into `ZMod n` from a multiplicative function. -/
def zhom {A : Type} [Group A] {n : ℕ} (f : A → ZMod n) (h : ∀ a b, f (a * b) = f a + f b) :
    A →* Multiplicative (ZMod n) := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a)) h

end Aux

namespace St

variable {G E D : Type} [Group G] [Group E] [DivisionRing D] {r n : ℕ} [CharZero D] [NeZero n]
variable (Z : St G E D r n)

/-- The diagonal element `h_ij(u)` of `G`. -/
def h (i j : Fin r) (u : Dˣ) : G :=
  Z.S.x i j u * Z.S.x j i (-(u : D)⁻¹) * Z.S.x i j u *
    (Z.S.x i j ((-1 : Dˣ) : D) * Z.S.x j i (-((-1 : Dˣ) : D)⁻¹) * Z.S.x i j ((-1 : Dˣ) : D))

/-- `g` is the diagonal matrix with entries `a`. -/
def DgG (g : G) (a : Fin r → Dˣ) : Prop := Z.S.m g = mon 1 a

variable {Z} {i j k : Fin r} {g g' : G} {a b : Fin r → Dˣ}

theorem θ_H (hij : i ≠ j) (u : Dˣ) : Z.C.θ (Z.H i j u) = Z.h i j u := by
  simp only [H, W, h, map_mul, θ_X hij, θ_X hij.symm]

theorem dgG_h (hij : i ≠ j) (u : Dˣ) : Z.DgG (Z.h i j u) (ha i j u) := by
  rw [← θ_H hij]; exact dg_H hij u

theorem DgG.mul (hg : Z.DgG g a) (hg' : Z.DgG g' b) : Z.DgG (g * g') fun l => a l * b l := by
  rw [DgG, map_mul, hg, hg', mon_mul, mul_one]; rfl

theorem DgG.inv (hg : Z.DgG g a) : Z.DgG g⁻¹ fun l => (a l)⁻¹ := by
  have := Dg.inv' (Z := Z) (e := Z.C.lf g) (a := a) (by rw [Dg, Mon, M, θ_lf]; exact hg)
  rwa [Dg, Mon, M, map_inv, θ_lf] at this

variable (Z) in
theorem dgG_one : Z.DgG 1 fun _ => 1 := by rw [DgG, map_one, mon_one]; simp

theorem DgG.eq (hg : Z.DgG g a) (hg' : Z.DgG g' a) : g = g' := Z.S.inj (hg.trans hg'.symm)

theorem DgG.comm (hg : Z.DgG g a) (hg' : Z.DgG g' b) (hab : ∀ l, a l * b l = b l * a l) :
    Commute g g' :=
  (hg.mul hg').eq (by rw [show (fun l => a l * b l) = fun l => b l * a l from funext hab]; exact hg'.mul hg)

theorem cmr_eq_ι {e f : E} (hc : Commute (Z.C.θ e) (Z.C.θ f)) :
    cmr e f = Z.C.ι (Z.C.cm (Z.C.θ e) (Z.C.θ f)) := by
  rw [cmr, cm_spec hc rfl rfl]; group

section Sub

variable {F : Type} [Field F] (φ : F →+* D)

/-- `g` is the diagonal matrix with entries in `F`. -/
abbrev DgF (Z : St G E D r n) (g : G) (a : Fin r → Fˣ) : Prop := Z.DgG g fun l => um φ (a l)

variable {φ} {x y : Fin r → Fˣ}

theorem DgF.comm (hg : Z.DgF φ g x) (hg' : Z.DgF φ g' y) : Commute g g' :=
  DgG.comm hg hg' fun _ => um_comm _ _ _

theorem DgF.mul (hg : Z.DgF φ g x) (hg' : Z.DgF φ g' y) : Z.DgF φ (g * g') (x * y) := by
  have := DgG.mul hg hg'
  simp only [← map_mul] at this; exact this

theorem DgF.inv (hg : Z.DgF φ g x) : Z.DgF φ g⁻¹ x⁻¹ := by
  have := DgG.inv hg
  simp only [← map_inv] at this; exact this

theorem dgF_one : Z.DgF φ 1 1 := by
  rw [DgF]; simp only [Pi.one_apply, map_one]; exact Z.dgG_one

theorem dgF_h (hij : i ≠ j) (u : Fˣ) : Z.DgF φ (Z.h i j (um φ u)) (ha i j u) := by
  rw [DgF, ← ha_map]; exact dgG_h hij _

theorem h_mul (hij : i ≠ j) (u v : Fˣ) : Z.h i j (um φ (u * v)) = Z.h i j (um φ u) * Z.h i j (um φ v) := by
  refine (dgF_h hij _).eq ?_
  convert (dgF_h (Z := Z) (φ := φ) hij u).mul (dgF_h hij v) using 1
  rw [ha_eq hij, ha_eq hij, ha_eq hij, mul_inv, Pi.mulSingle_mul, Pi.mulSingle_mul, mul_mul_mul_comm]

variable (Z φ)

/-- The symbol on `F`, equal to the cocycle of `H i0 i2`. -/
def cf (s t : Fˣ) : ZMod n := Z.C.cm (Z.h Z.i0 Z.i2 (um φ s)) (Z.h Z.i0 Z.i1 (um φ t))

variable {Z φ}

theorem c_um (y x : Fˣ) : Z.c (um φ y) (um φ x) = Z.C.ι (-Z.cf φ x y) := by
  have hc := (dgF_h (Z := Z) (φ := φ) Z.n01 y).comm (dgF_h Z.n02 x)
  rw [c, cmr_eq_ι (by rwa [θ_H Z.n01, θ_H Z.n02]), θ_H Z.n01, θ_H Z.n02, cf, cm_swap hc, neg_neg]

theorem H_mul_um (s t : Fˣ) :
    Z.H Z.i0 Z.i2 (um φ s) * Z.H Z.i0 Z.i2 (um φ t) =
      Z.C.ι (Z.cf φ s t) * Z.H Z.i0 Z.i2 (um φ (s * t)) := by
  rw [H_mul_H, ← c_eq, c_um, ← Z.C.ι_neg, neg_neg, mul_comm s t, map_mul]

theorem wd_um (hij : i ≠ j) (u : Fˣ) :
    Wd (fun t => Z.X i j (φ t)) (fun t => Z.X j i (φ t)) u = Z.W i j (um φ u) := by
  simp [Wd, W]

theorem hd_um (hij : i ≠ j) (u : Fˣ) :
    Hd (fun t => Z.X i j (φ t)) (fun t => Z.X j i (φ t)) u = Z.H i j (um φ u) := by
  rw [Hd, wd_um hij, wd_um hij, um_neg, map_one]; rfl

variable (Z φ) in
/-- The Steinberg frame in the plane `(i0, i2)`. -/
def frm : Frame F E n where
  ι := Z.C.ι
  ι_add := Z.C.ι_add
  cen := Z.C.cen
  X t := Z.X Z.i0 Z.i2 (φ t)
  Y t := Z.X Z.i2 Z.i0 (φ t)
  X_add s t := by rw [map_add, X_add Z.n02]
  Y_add s t := by rw [map_add, X_add Z.n02.symm]
  WX s u := by
    rw [wd_um Z.n02]
    refine (mon_W Z.n02 _).X' Z.n02 (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) ?_
    simp only [wa, Z.n02, if_true, if_false, Units.val_neg, Units.val_inv_eq_inv_val, coe_um]
    rw [← map_mul, ← map_inv₀, ← map_neg, ← map_mul]
    congr 1; field_simp
  WY s u := by
    rw [wd_um Z.n02]
    refine (mon_W Z.n02 _).X' Z.n02.symm (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _) ?_
    simp only [wa, Z.n02, if_true, if_false, Units.val_neg, Units.val_inv_eq_inv_val, coe_um]
    rw [← map_mul, ← map_inv₀, ← map_neg, ← map_mul]
    congr 1; field_simp
  c := Z.cf φ
  hc s t := by simp only [hd_um Z.n02]; exact H_mul_um s t

variable (Z φ) in
theorem symF : Sym (Z.cf φ) where
  mul_left s s' t := by
    rw [cf, h_mul Z.n02, cm_mul_left ((dgF_h Z.n02 s).comm (dgF_h Z.n01 t))
      ((dgF_h Z.n02 s').comm (dgF_h Z.n01 t))]; rfl
  mul_right s t t' := by
    rw [cf, h_mul Z.n01, cm_mul_right ((dgF_h Z.n02 s).comm (dgF_h Z.n01 t))
      ((dgF_h Z.n02 s).comm (dgF_h Z.n01 t'))]; rfl
  neg s := by
    have h1 : Z.cf φ s (-(s * 1)) = Z.cf φ s 1 := (Z.frm φ).c_neg_mul Z.C.ι_inj s 1
    rwa [mul_one, show Z.cf φ s 1 = 0 from (Z.frm φ).c_one_right Z.C.ι_inj s] at h1
  st s t hst := by
    have h1 : Z.cf φ s (t * 1) = Z.cf φ s 1 := (Z.frm φ).c_steinberg Z.C.ι_inj hst 1
    rwa [mul_one, show Z.cf φ s 1 = 0 from (Z.frm φ).c_one_right Z.C.ι_inj s] at h1

/-! ### The pairing on the diagonal torus -/

variable (Z φ) in
/-- The pairing `∑ i, c (x i) (y i)`. -/
def pr (x y : Fin r → Fˣ) : ZMod n := ∑ i, Z.cf φ (x i) (y i)

theorem pr_mul_left (x x' y : Fin r → Fˣ) : Z.pr φ (x * x') y = Z.pr φ x y + Z.pr φ x' y := by
  simp [pr, (Z.symF φ).mul_left, Finset.sum_add_distrib]

theorem pr_mul_right (x y y' : Fin r → Fˣ) : Z.pr φ x (y * y') = Z.pr φ x y + Z.pr φ x y' := by
  simp [pr, (Z.symF φ).mul_right, Finset.sum_add_distrib]

theorem pr_one_left (y : Fin r → Fˣ) : Z.pr φ 1 y = 0 := by simp [pr, (Z.symF φ).one_left]
theorem pr_one_right (x : Fin r → Fˣ) : Z.pr φ x 1 = 0 := by simp [pr, (Z.symF φ).one_right]

theorem pr_swap (x y : Fin r → Fˣ) : Z.pr φ y x = -Z.pr φ x y := by
  rw [pr, pr, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (Z.symF φ).skew _ _

theorem pr_inv_left (x y : Fin r → Fˣ) : Z.pr φ x⁻¹ y = -Z.pr φ x y := by
  simp [pr, (Z.symF φ).inv_left]

theorem pr_ha_left (hij : i ≠ j) (u : Fˣ) (y : Fin r → Fˣ) :
    Z.pr φ (ha i j u) y = Z.cf φ u (y i) - Z.cf φ u (y j) := by
  rw [pr, Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij
    (fun l _ hl => by rw [ha_other hl.1 hl.2, (Z.symF φ).one_left]),
    ha_left, ha_right hij, (Z.symF φ).inv_left, sub_eq_add_neg]

theorem pr_ha_right (hij : i ≠ j) (x : Fin r → Fˣ) (u : Fˣ) :
    Z.pr φ x (ha i j u) = Z.cf φ (x i) u - Z.cf φ (x j) u := by
  rw [pr_swap, pr_ha_left hij, (Z.symF φ).skew (x i), (Z.symF φ).skew (x j)]; ring

/-- The defect of `H i0 j` on `F`. -/
theorem dft_um (hj : Z.i0 ≠ j) (y x : Fˣ) :
    Z.dft Z.i0 j (um φ y) (um φ x) = Z.C.ι (Z.cf φ y x) := by
  have h1 : ∀ y x : Fˣ, Z.dft Z.i0 Z.i1 (um φ y) (um φ x) = Z.C.ι (Z.cf φ y x) := fun y x => by
    have := c_um (Z := Z) (φ := φ) x y
    rw [c, cmr_H_H' Z.n01 Z.n02 Z.n12] at this
    rw [← _root_.inv_inj, this, ← Z.C.ι_neg]
  by_cases hj1 : j = Z.i1
  · rw [hj1, h1]
  rw [← cmr_H_H Z.n01 hj (Ne.symm hj1), cmr_H_H' Z.n01 hj (Ne.symm hj1), h1, ← Z.C.ι_neg,
    ← (Z.symF φ).skew]

/-- The pairing of `h i0 j u` with a diagonal element. -/
theorem cm_h_left (hj : Z.i0 ≠ j) (u : Fˣ) (hg : Z.DgF φ g' y) :
    Z.C.cm (Z.h Z.i0 j (um φ u)) g' = Z.pr φ (ha Z.i0 j u) y := by
  have hc := (dgF_h hj u).comm hg
  have hd : Z.Dg (Z.C.lf g') fun l => um φ (y l) := by rw [Dg, Mon, M, θ_lf]; exact hg
  have e := cmr_eq_ι (Z := Z) (e := Z.H Z.i0 j (um φ u)) (f := Z.C.lf g')
    (by rwa [θ_H hj, θ_lf])
  rw [θ_H hj, θ_lf, cmr_eq' (g := Z.H Z.i0 j (um φ (y Z.i0 / y j * u)) * (Z.H Z.i0 j (um φ (y Z.i0 / y j)))⁻¹) (Mon.H' hd hj rfl rfl (v := um φ (y Z.i0 / y j * u))
    (w := um φ (y Z.i0 / y j)) (by simp [div_eq_mul_inv, mul_right_comm]) (by simp [div_eq_mul_inv]))] at e
  have e2 : Z.H Z.i0 j (um φ u) * (Z.H Z.i0 j (um φ (y Z.i0 / y j * u)) *
      (Z.H Z.i0 j (um φ (y Z.i0 / y j)))⁻¹)⁻¹ = (Z.dft Z.i0 j (um φ (y Z.i0 / y j)) (um φ u))⁻¹ := by
    rw [dft, map_mul]; group
  rw [e2, dft_um hj, ← Z.C.ι_neg] at e
  rw [← Z.C.ι_inj e, pr_ha_left hj, ← (Z.symF φ).skew, (Z.symF φ).div_right]

/-- Induction on diagonal elements with entries in `F` and product one. -/
theorem dgF_ind (P : G → (Fin r → Fˣ) → Prop) (h1 : P 1 1)
    (hm : ∀ g x g' x', Z.DgF φ g x → Z.DgF φ g' x' → P g x → P g' x' → P (g * g') (x * x'))
    (hh : ∀ j u, Z.i0 ≠ j → P (Z.h Z.i0 j (um φ u)) (ha Z.i0 j u))
    (hg : Z.DgF φ g x) (hx : ∏ l, x l = 1) : P g x := by
  have key : ∀ S : Finset (Fin r), Z.i0 ∉ S → ∃ g' y, Z.DgF φ g' y ∧ P g' y ∧ (∏ l, y l) = 1 ∧
      ∀ l, l ≠ Z.i0 → y l = if l ∈ S then x l else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, 1, dgF_one, h1, by simp, by simp⟩
    | insert j S hjS ih =>
      intro hS
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨g', y, hy, hP, hy1, hy'⟩ := ih hS.2
      refine ⟨_, _, hy.mul (dgF_h hS.1 (x j)⁻¹), hm _ _ _ _ hy (dgF_h hS.1 _) hP (hh j _ hS.1),
        by simp [Finset.prod_mul_distrib, hy1, prod_ha hS.1], fun l hl => ?_⟩
      rw [Pi.mul_apply, hy' l hl]
      by_cases hlj : l = j
      · subst hlj; simp [hjS, ha_right hS.1]
      · simp [hlj, ha_other hl hlj]
  obtain ⟨g', y, hy, hP, hy1, hy'⟩ := key (Finset.univ.erase Z.i0) (by simp)
  have he : ∀ l, l ≠ Z.i0 → y l = x l := fun l hl => by rw [hy' l hl]; simp [hl]
  obtain rfl : y = x := funext fun l => by
    by_cases hl : l = Z.i0
    · subst hl
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Z.i0)] at hy1 hx
      rw [Finset.prod_congr rfl fun l hl => he l (Finset.ne_of_mem_erase hl)] at hy1
      exact mul_right_cancel (hy1.trans hx.symm)
    · exact he l hl
  rwa [DgG.eq hg hy]

/-- The commutator pairing on the diagonal torus over `F`. -/
theorem cm_dgF (hg : Z.DgF φ g x) (hx : ∏ l, x l = 1) (hg' : Z.DgF φ g' y) :
    Z.C.cm g g' = Z.pr φ x y := by
  refine dgF_ind (fun g x => Z.C.cm g g' = Z.pr φ x y) (by simp [pr_one_left])
    (fun g x g2 x2 h1 h2 e1 e2 => by
      rw [cm_mul_left (h1.comm hg') (h2.comm hg'), pr_mul_left, e1, e2]) (fun j u hj => ?_) hg hx
  exact cm_h_left hj u hg'

end Sub

end St

namespace St

variable {G E F : Type} [Group G] [Group E] [Field F] {r n : ℕ} [CharZero F] [NeZero n]
variable (Z : St G E F r n)

/-- The symbol of a cover over a field. -/
def sy : Fˣ → Fˣ → ZMod n := Z.cf (RingHom.id F)

theorem sym : Sym Z.sy := Z.symF _

variable {Z}

theorem dgF_id {g : G} {x : Fin r → Fˣ} (hg : Z.S.m g = diagonal fun i => (x i : F)) :
    Z.DgF (RingHom.id F) g x := by rw [DgF, DgG, hg, mon_one]; rfl

/-- The commutator pairing on the diagonal torus. -/
theorem cm_diag {g g' : G} {x y : Fin r → Fˣ} (hg : Z.S.m g = diagonal fun i => (x i : F))
    (hx : ∏ l, x l = 1) (hg' : Z.S.m g' = diagonal fun i => (y i : F)) :
    Z.C.cm g g' = ∑ i, Z.sy (x i) (y i) := cm_dgF (dgF_id hg) hx (dgF_id hg')

theorem exists_diag (x : Fin r → Fˣ) (hx : ∏ l, x l = 1) :
    ∃ g, Z.S.m g = diagonal fun i => (x i : F) := by
  have key : ∀ S : Finset (Fin r), Z.i0 ∉ S → ∃ g y, Z.DgF (RingHom.id F) g y ∧ (∏ l, y l) = 1 ∧
      ∀ l, l ≠ Z.i0 → y l = if l ∈ S then x l else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, 1, dgF_one, by simp, by simp⟩
    | insert j S hjS ih =>
      intro hS
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨g, y, hy, hy1, hy'⟩ := ih hS.2
      refine ⟨_, _, hy.mul (dgF_h hS.1 (x j)⁻¹),
        by simp [Finset.prod_mul_distrib, hy1, prod_ha hS.1], fun l hl => ?_⟩
      rw [Pi.mul_apply, hy' l hl]
      by_cases hlj : l = j
      · subst hlj; simp [hjS, ha_right hS.1]
      · simp [hlj, ha_other hl hlj]
  obtain ⟨g, y, hy, hy1, hy'⟩ := key (Finset.univ.erase Z.i0) (by simp)
  have he : ∀ l, l ≠ Z.i0 → y l = x l := fun l hl => by rw [hy' l hl]; simp [hl]
  obtain rfl : y = x := funext fun l => by
    by_cases hl : l = Z.i0
    · subst hl
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Z.i0)] at hy1 hx
      rw [Finset.prod_congr rfl fun l hl => he l (Finset.ne_of_mem_erase hl)] at hy1
      exact mul_right_cancel (hy1.trans hx.symm)
    · exact he l hl
  exact ⟨g, hy.trans (mon_one _)⟩

/-- If the symbol vanishes, the cover splits. -/
theorem exists_section_of_sy (hG : Z.S.Gen) (h0 : ∀ s t, Z.sy s t = 0) :
    ∃ s : G →* E, ∀ g, Z.C.θ (s g) = g := by
  refine exists_section hG fun e he _ => Subgroup.mem_bot.1 ((Subgroup.closure_le _).2 ?_ he)
  rintro _ ⟨y, x, rfl⟩
  have := c_um (Z := Z) (φ := RingHom.id F) y x
  rw [show Z.cf (RingHom.id F) x y = 0 from h0 x y, neg_zero, Z.C.ι_zero] at this
  exact this

/-- The kernel of the group generated by canonical lifts lies in the group generated by
the values of the symbol. -/
theorem mem_of_Gen {A : AddSubgroup (ZMod n)} (hA : ∀ s t, Z.sy s t ∈ A) {a : ZMod n}
    (ha : Z.C.ι a ∈ Z.Gen) : a ∈ A := by
  let ιh : Multiplicative (ZMod n) →* E := MonoidHom.mk' (fun a => Z.C.ι a.toAdd) Z.C.ι_add
  obtain ⟨b, hb, hb'⟩ : Z.C.ι a ∈ (AddSubgroup.toSubgroup' A).map ιh := by
    refine (Subgroup.closure_le _).2 ?_ (mem_U_of_Gen ha (Z.C.θ_ι a))
    rintro _ ⟨y, x, rfl⟩
    exact ⟨Multiplicative.ofAdd _, A.neg_mem (hA x y), (c_um (Z := Z) (φ := RingHom.id F) y x).symm⟩
  rwa [← Z.C.ι_inj hb']

end St

end CountCover.Mt

end
end
