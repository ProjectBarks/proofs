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
public import CubicKernel.Group.SL3
public import CubicKernel.Metaplectic.Cov
public import CubicKernel.Metaplectic.Bruhat
public import CubicKernel.Metaplectic.Sym

@[expose] public section

/-!
# The commutator pairing of a central extension of `SL₃(F)`

The canonical lifts of the transvections in the planes `(0, 1)` and `(1, 2)` form two
Steinberg frames. Conjugating one frame by the torus of the other identifies the Steinberg
cocycle with the commutator pairing between the two tori. Hence the cocycle `c` is
bimultiplicative and `[diag x, diag y] = ∑ᵢ c(xᵢ, yᵢ)`
.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace CubicKernel.Layers.NC

open Matrix

variable {F : Type} [Field F]

theorem n01 : (0 : Fin 3) ≠ 1 := by decide
theorem n02 : (0 : Fin 3) ≠ 2 := by decide
theorem n12 : (1 : Fin 3) ≠ 2 := by decide

/-- The transvection `x₀₁`. -/
abbrev x01 : F → SL3 F := tv n01
/-- The transvection `x₁₀`. -/
abbrev x10 : F → SL3 F := tv n01.symm
/-- The transvection `x₁₂`. -/
abbrev x12 : F → SL3 F := tv n12
/-- The transvection `x₂₁`. -/
abbrev x21 : F → SL3 F := tv n12.symm
/-- The transvection `x₀₂`. -/
abbrev x02 : F → SL3 F := tv n02
/-- The transvection `x₂₀`. -/
abbrev x20 : F → SL3 F := tv n02.symm

/-! ### Diagonal elements -/

/-- `diag(a, b, (a b)⁻¹)`. -/
def d3 (a b : Fˣ) : SL3 F := dg ![(a : F), b, ((a * b)⁻¹ : Fˣ)] (by
  simp only [Matrix.cons_val]; rw [← Units.val_mul, ← Units.val_mul]; simp)

theorem mat_d3 (a b : Fˣ) : mat (d3 a b) = diagonal ![(a : F), b, ((a * b)⁻¹ : Fˣ)] := rfl

theorem d3_mul (a b a' b' : Fˣ) : d3 (a * a') (b * b') = d3 a b * d3 a' b' := by
  apply sl_ext
  rw [mat_mul, mat_d3, mat_d3, mat_d3, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [mul_comm, mul_left_comm, mul_assoc]

@[simp] theorem d3_one : d3 (1 : Fˣ) 1 = 1 := by
  apply sl_ext
  rw [mat_d3, mat_one, ← diagonal_one]
  congr 1; ext i; fin_cases i <;> simp

theorem d3_inv (a b : Fˣ) : (d3 a b)⁻¹ = d3 a⁻¹ b⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← d3_mul]; simp)

theorem d3_commute (a b a' b' : Fˣ) : Commute (d3 a b) (d3 a' b') := by
  change _ * _ = _ * _
  rw [← d3_mul, ← d3_mul, mul_comm a, mul_comm b]

theorem d3_inj {a b a' b' : Fˣ} (h : d3 a b = d3 a' b') : a = a' ∧ b = b' :=
  ⟨Units.ext (congrArg (fun g => mat g 0 0) h), Units.ext (congrArg (fun g => mat g 1 1) h)⟩

/-- `d3` as a homomorphism. -/
def d3Hom : Fˣ × Fˣ →* SL3 F := MonoidHom.mk' (fun p => d3 p.1 p.2) fun _ _ => d3_mul _ _ _ _

/-- The entries of `d3 a b`. -/
def ent (a b : Fˣ) : Fin 3 → Fˣ := ![a, b, (a * b)⁻¹]

theorem mat_d3' (a b : Fˣ) : mat (d3 a b) = diagonal fun i => (ent a b i : F) := by
  rw [mat_d3]; congr 1; ext i; fin_cases i <;> rfl

theorem d3_mul_tv (a b : Fˣ) {i j : Fin 3} (h : i ≠ j) {r : F}
    (hr : (ent a b i : F) = r * ent a b j) (t : F) : d3 a b * tv h t = tv h (r * t) * d3 a b := by
  have e : ∀ i, (![(a : F), b, ((a * b)⁻¹ : Fˣ)] : Fin 3 → F) i = ent a b i := fun i => by
    fin_cases i <;> rfl
  exact dg_mul_tv _ _ h (by rw [e, e, hr]; ring)

theorem exists_d3 {g : SL3 F} {d : Fin 3 → F} (h : mat g = diagonal d) :
    ∃ a b : Fˣ, g = d3 a b ∧ d = fun i => (ent a b i : F) := by
  have hd : d 0 * d 1 * d 2 = 1 := by
    have := det_mat g
    rwa [h, det_diagonal, Fin.prod_univ_three] at this
  have h0 : d 0 ≠ 0 := fun e => by simp [e] at hd
  have h1 : d 1 ≠ 0 := fun e => by simp [e] at hd
  have e : d = fun i => (ent (Units.mk0 _ h0) (Units.mk0 _ h1) i : F) := by
    ext i; fin_cases i
    · rfl
    · rfl
    · simpa [ent] using eq_inv_of_mul_eq_one_right hd
  exact ⟨_, _, sl_ext (by rw [h, mat_d3', ← e]), e⟩

/-! ### Weyl elements -/

theorem Wd_tv {i j : Fin 3} (h : i ≠ j) (t : Fˣ) : Wd (tv h) (tv h.symm) t = wl h (t : F) := rfl

theorem wl_mul_tv {i j : Fin 3} (h : i ≠ j) (s : Fˣ) (t : F) :
    wl h (s : F) * tv h t = tv h.symm (-((s : F) ^ 2)⁻¹ * t) * wl h (s : F) := by
  apply sl_ext
  ext r c
  rw [mat_mul, mat_mul, mat_wl_mul h s.ne_zero, tv_mul_apply]
  simp only [mat_wl h s.ne_zero, tv_apply]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;> simp_all <;> field_simp

theorem wl_mul_tv' {i j : Fin 3} (h : i ≠ j) (s : Fˣ) (t : F) :
    wl h (s : F) * tv h.symm t = tv h (-(s : F) ^ 2 * t) * wl h (s : F) := by
  apply sl_ext
  ext r c
  rw [mat_mul, mat_mul, mat_wl_mul h s.ne_zero, tv_mul_apply]
  simp only [mat_wl h s.ne_zero, tv_apply]
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;> simp_all <;> field_simp

theorem Hd_tv {i j : Fin 3} (h : i ≠ j) (t : Fˣ) :
    mat (Hd (tv h) (tv h.symm) t) =
      diagonal fun k => if k = i then (t : F) else if k = j then (t : F)⁻¹ else 1 := by
  rw [Hd, Wd_tv, Wd_tv, Units.val_neg, Units.val_one, ← diag2n_eq_wl h t.ne_zero]
  rfl

/-- `diag(s, s⁻¹, 1)`. -/
def h1 (s : Fˣ) : SL3 F := d3 s s⁻¹
/-- `diag(1, t, t⁻¹)`. -/
def h2 (t : Fˣ) : SL3 F := d3 1 t

theorem Hd1 (s : Fˣ) : Hd x01 x10 s = h1 s := by
  apply sl_ext; rw [Hd_tv, h1, mat_d3]; congr 1; ext i; fin_cases i <;> simp

theorem Hd2 (s : Fˣ) : Hd x12 x21 s = h2 s := by
  apply sl_ext; rw [Hd_tv, h2, mat_d3]; congr 1; ext i; fin_cases i <;> simp

theorem h1_mul (s t : Fˣ) : h1 (s * t) = h1 s * h1 t := by rw [h1, h1, h1, ← d3_mul, mul_inv]
theorem h2_mul (s t : Fˣ) : h2 (s * t) = h2 s * h2 t := by rw [h2, h2, h2, ← d3_mul, mul_one]
theorem d3_eq (a b : Fˣ) : d3 a b = h1 a * h2 (a * b) := by rw [h1, h2, ← d3_mul]; simp

theorem h2_x01 (t : Fˣ) (u : F) : h2 t * x01 u = x01 ((t⁻¹ : Fˣ) * u) * h2 t :=
  d3_mul_tv _ _ _ (by simp [ent]) u
theorem h2_x10 (t : Fˣ) (u : F) : h2 t * x10 u = x10 ((t : F) * u) * h2 t :=
  d3_mul_tv _ _ _ (by simp [ent]) u
theorem h1_x12 (t : Fˣ) (u : F) : h1 t * x12 u = x12 ((t⁻¹ : Fˣ) * u) * h1 t :=
  d3_mul_tv _ _ _ (by simp [ent]) u
theorem h1_x21 (t : Fˣ) (u : F) : h1 t * x21 u = x21 ((t : F) * u) * h1 t :=
  d3_mul_tv _ _ _ (by simp [ent]) u

theorem commute_h (s t : Fˣ) : Commute (h1 s) (h2 t) := d3_commute _ _ _ _
theorem commute_h11 (s t : Fˣ) : Commute (h1 s) (h1 t) := d3_commute _ _ _ _
theorem commute_h22 (s t : Fˣ) : Commute (h2 s) (h2 t) := d3_commute _ _ _ _

/-! ### Frames in a cover -/

variable {A E : Type} [Group A] [Group E] {n : ℕ} [CharZero F] [NeZero n]

namespace Cov

variable (C : Cov A E n) (j : SL3 F →* A)

/-- The canonical lift of a transvection. -/
def X {i k : Fin 3} (h : i ≠ k) : F → E := C.can fun t => j (tv h t)

theorem par_tv {i k : Fin 3} (h : i ≠ k) : Par fun t : F => j (tv h t) := fun s t => by
  simp only [tv_add, map_mul]

variable {C j}

theorem θ_X {i k : Fin 3} (h : i ≠ k) (t : F) : C.θ (C.X j h t) = j (tv h t) :=
  θ_can (par_tv j h) t

theorem X_add {i k : Fin 3} (h : i ≠ k) (s t : F) : C.X j h (s + t) = C.X j h s * C.X j h t :=
  par_can (par_tv j h) s t

theorem X_conj {i k i' k' : Fin 3} (h : i ≠ k) (h' : i' ≠ k') {e : E} {g : SL3 F}
    (he : C.θ e = j g) (r : F) (hg : ∀ t, g * tv h t = tv h' (r * t) * g) (t : F) :
    e * C.X j h t = C.X j h' (r * t) * e :=
  can_conj r (fun t => by rw [he, ← map_mul, hg, map_mul]) t

theorem X_commute {i k i' k' : Fin 3} (h : i ≠ k) (h' : i' ≠ k') (h1 : k ≠ i') (h2 : k' ≠ i)
    (s t : F) : Commute (C.X j h s) (C.X j h' t) :=
  can_comm (par_tv j h) s fun r => by rw [θ_X]; exact (tv_commute h h' h1 h2 r t).map j

theorem X_chev {i k l : Fin 3} (h : i ≠ k) (h' : k ≠ l) (h'' : i ≠ l) (s t : F) :
    C.X j h s * C.X j h' t = C.X j h'' (s * t) * (C.X j h' t * C.X j h s) :=
  can_chev (par_tv j h) (par_tv j h') (par_tv j h'')
    (fun s t => by simp only [← map_mul, tv_comm h h' h''])
    (fun r s => (tv_commute h'' h h''.symm h.symm r s).map j)
    (fun r t => (tv_commute h'' h' h'.symm h''.symm r t).map j) s t

theorem θ_Wd {i k : Fin 3} (h : i ≠ k) (t : Fˣ) :
    C.θ (Wd (C.X j h) (C.X j h.symm) t) = j (wl h (t : F)) := by
  simp only [Wd, wl, map_mul, θ_X]

theorem θ_Hd {i k : Fin 3} (h : i ≠ k) (t : Fˣ) :
    C.θ (Hd (C.X j h) (C.X j h.symm) t) = j (Hd (tv h) (tv h.symm) t) := by
  simp only [Hd, map_mul, θ_Wd, Wd_tv]

variable (C j) in
/-- The frame of canonical lifts in the plane `(i, k)`. -/
def frm {i k : Fin 3} (h : i ≠ k) : Frame F E n where
  ι := C.ι
  ι_add := C.ι_add
  cen := C.cen
  X := C.X j h
  Y := C.X j h.symm
  X_add := X_add h
  Y_add := X_add h.symm
  WX s t := by
    rw [show -t / (s : F) ^ 2 = -((s : F) ^ 2)⁻¹ * t by ring]
    exact X_conj h h.symm (θ_Wd h s) _ (wl_mul_tv h s) t
  WY s t := by
    rw [show -t * (s : F) ^ 2 = -(s : F) ^ 2 * t by ring]
    exact X_conj h.symm h (θ_Wd h s) _ (wl_mul_tv' h s) t
  c s t := C.df (Hd (C.X j h) (C.X j h.symm) s * Hd (C.X j h) (C.X j h.symm) t)
    (Hd (C.X j h) (C.X j h.symm) (s * t))
  hc s t := df_spec (by
    rw [map_mul, θ_Hd, θ_Hd, θ_Hd, ← map_mul]
    congr 1
    apply sl_ext
    rw [mat_mul, Hd_tv, Hd_tv, Hd_tv, diagonal_mul_diagonal]
    congr 1; ext l; split_ifs <;> simp [mul_comm])

variable (C j) in
/-- The frame in the plane `(0, 1)`. -/
abbrev f1 : Frame F E n := C.frm j n01

variable (C j) in
/-- The frame in the plane `(1, 2)`. -/
abbrev f2 : Frame F E n := C.frm j n12

theorem θ_H1 (s : Fˣ) : C.θ ((C.f1 j).H s) = j (h1 s) := (θ_Hd n01 s).trans (by rw [Hd1])
theorem θ_H2 (s : Fˣ) : C.θ ((C.f2 j).H s) = j (h2 s) := (θ_Hd n12 s).trans (by rw [Hd2])

/-- Conjugating a frame by an element scaling its root groups. -/
theorem twist {i k : Fin 3} (h : i ≠ k) {e : E} {g : SL3 F} (he : C.θ e = j g) (r : Fˣ)
    (hX : ∀ u, g * tv h u = tv h ((r : F) * u) * g)
    (hY : ∀ u, g * tv h.symm u = tv h.symm ((r : F)⁻¹ * u) * g) (t : Fˣ) :
    e * (C.frm j h).H t = C.ι (-(C.frm j h).c t r) * ((C.frm j h).H t * e) := by
  rw [← mul_assoc, show C.ι _ * _ = _ from ((C.frm j h).Hd_twist r t).symm]
  have e1 := X_conj h h he r hX
  have e2 : ∀ u, e * C.X j h.symm u = C.X j h.symm (u / r) * e := fun u => by
    rw [X_conj h.symm h.symm he _ hY, div_eq_inv_mul]
  change e * Hd (C.X j h) (C.X j h.symm) t =
    Hd (fun u => C.X j h (r * u)) (fun u => C.X j h.symm (u / r)) t * e
  simp only [Hd, Wd, mul_assoc]
  rw [← mul_assoc e, e1, mul_assoc, ← mul_assoc e, e2, mul_assoc, ← mul_assoc e, e1, mul_assoc,
    ← mul_assoc e, e1, mul_assoc, ← mul_assoc e, e2, mul_assoc, e1]

/-! ### The pairing -/

variable (C j) in
/-- The commutator pairing on `SL₃(F)`. -/
def pm (g g' : SL3 F) : ZMod n := C.cm (j g) (j g')

variable (C j) in
/-- The Steinberg symbol of the cover. -/
def sy (s t : Fˣ) : ZMod n := C.pm j (h2 t) (h1 s)

theorem pm_mul_left {a b c : SL3 F} (h : Commute a c) (h' : Commute b c) :
    C.pm j (a * b) c = C.pm j a c + C.pm j b c := by
  rw [pm, map_mul]; exact cm_mul_left (h.map j) (h'.map j)

theorem pm_mul_right {a b c : SL3 F} (h : Commute a b) (h' : Commute a c) :
    C.pm j a (b * c) = C.pm j a b + C.pm j a c := by
  rw [pm, map_mul]; exact cm_mul_right (h.map j) (h'.map j)

theorem pm_swap {a b : SL3 F} (h : Commute a b) : C.pm j b a = -C.pm j a b := cm_swap (h.map j)

theorem sy_mul_left (s s' t : Fˣ) : C.sy j (s * s') t = C.sy j s t + C.sy j s' t := by
  rw [sy, h1_mul]; exact pm_mul_right (commute_h _ _).symm (commute_h _ _).symm

theorem sy_mul_right (s t t' : Fˣ) : C.sy j s (t * t') = C.sy j s t + C.sy j s t' := by
  rw [sy, h2_mul]; exact pm_mul_left (commute_h _ _).symm (commute_h _ _).symm

theorem sy_inv_right (s t : Fˣ) : C.sy j s t⁻¹ = -C.sy j s t := by
  have := sy_mul_right (C := C) (j := j) s t⁻¹ t
  rw [inv_mul_cancel, sy, h2, d3_one, pm, map_one, cm_one_left] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem sy_inv_left (s t : Fˣ) : C.sy j s⁻¹ t = -C.sy j s t := by
  have := sy_mul_left (C := C) (j := j) s⁻¹ s t
  rw [inv_mul_cancel, sy, h1, inv_one, d3_one, pm, map_one, cm_one_right] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem c1_eq (s t : Fˣ) : (C.f1 j).c s t = C.sy j s t := by
  have h := twist n01 (θ_H2 (C := C) (j := j) t⁻¹) t (fun u => by rw [h2_x01, inv_inv])
    (fun u => by rw [h2_x10, Units.val_inv_eq_inv_val]) s
  have h' : C.sy j s t⁻¹ = -(C.f1 j).c s t :=
    cm_eq ((commute_h s t⁻¹).symm.map j) (θ_H2 t⁻¹) (θ_H1 s) h
  rw [sy_inv_right] at h'
  exact (neg_injective h').symm

theorem c2_eq (t s : Fˣ) : (C.f2 j).c t s = -C.sy j s t := by
  have h := twist n12 (θ_H1 (C := C) (j := j) s⁻¹) s (fun u => by rw [h1_x12, inv_inv])
    (fun u => by rw [h1_x21, Units.val_inv_eq_inv_val]) t
  have h' : C.pm j (h1 s⁻¹) (h2 t) = -(C.f2 j).c t s :=
    cm_eq ((commute_h s⁻¹ t).map j) (θ_H1 s⁻¹) (θ_H2 t) h
  rw [pm_swap (commute_h s⁻¹ t).symm] at h'
  exact (neg_injective h').symm.trans (sy_inv_left s t)

theorem sym : Sym (C.sy j) where
  mul_left := sy_mul_left
  mul_right := sy_mul_right
  neg s := by
    have := (C.f1 j).c_neg_mul C.ι_inj s 1
    rwa [(C.f1 j).c_one_right C.ι_inj, mul_one, c1_eq] at this
  st s t h := by
    have := (C.f1 j).c_steinberg C.ι_inj h 1
    rwa [(C.f1 j).c_one_right C.ι_inj, mul_one, c1_eq] at this

theorem pm_same {i k : Fin 3} (h : i ≠ k) (s t : Fˣ)
    (hc : Commute (Hd (tv h) (tv h.symm) s) (Hd (tv h) (tv h.symm) t)) :
    C.pm j (Hd (tv h) (tv h.symm) s) (Hd (tv h) (tv h.symm) t) =
      (C.frm j h).c s t - (C.frm j h).c t s :=
  cm_eq (hc.map j) (θ_Hd h s) (θ_Hd h t) (by
    change (C.frm j h).H s * (C.frm j h).H t = (C.frm j h).ι _ * ((C.frm j h).H t * (C.frm j h).H s)
    rw [Frame.H_mul, Frame.H_mul, mul_comm t s, Frame.ι_ι, sub_add_cancel])

theorem pm_h11 (s t : Fˣ) : C.pm j (h1 s) (h1 t) = 2 * C.sy j s t := by
  rw [← Hd1, ← Hd1, pm_same n01 _ _ (by rw [Hd1, Hd1]; exact commute_h11 _ _), c1_eq, c1_eq,
    sym.skew s t]; ring

theorem pm_h22 (s t : Fˣ) : C.pm j (h2 s) (h2 t) = 2 * C.sy j s t := by
  rw [← Hd2, ← Hd2, pm_same n12 _ _ (by rw [Hd2, Hd2]; exact commute_h22 _ _), c2_eq, c2_eq,
    sym.skew s t]; ring

/-- The commutator pairing on the diagonal torus. -/
theorem pm_d3 (a b a' b' : Fˣ) :
    C.pm j (d3 a b) (d3 a' b') = ∑ i, C.sy j (ent a b i) (ent a' b' i) := by
  have S := sym (C := C) (j := j)
  rw [d3_eq a b, d3_eq a' b',
    pm_mul_left ((commute_h11 a a').mul_right (commute_h a (a' * b')))
      ((commute_h a' (a * b)).symm.mul_right (commute_h22 (a * b) (a' * b'))),
    pm_mul_right (commute_h11 _ _) (commute_h _ _),
    pm_mul_right (commute_h _ _).symm (commute_h22 _ _), pm_h11, pm_h22,
    pm_swap (commute_h a (a' * b')).symm]
  change _ + -C.sy j _ _ + (C.sy j _ _ + _) = _
  simp only [Fin.sum_univ_three, ent, Matrix.cons_val, S.mul_left, S.mul_right, S.inv_left,
    S.inv_right, S.skew a a', S.skew b a']
  ring

end Cov

end CubicKernel.Layers.NC

end
