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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Central extensions by `ZMod n`

A `Cov A E n` is a central extension `θ : E →* A` with kernel `ZMod n`. We collect the
calculus of its commutator pairing `cm` and the canonical lifts of one-parameter subgroups.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false

noncomputable section

namespace CountCover.Mt

variable {A E : Type} [Group A] [Group E] {n : ℕ}

variable (A E n) in
/-- A central extension of `A` by `ZMod n`. -/
structure Cov where
  θ : E →* A
  ι : ZMod n → E
  ι_add : ∀ a b, ι (a + b) = ι a * ι b
  cen : ∀ a e, e * ι a = ι a * e
  ι_inj : Function.Injective ι
  θ_ι : ∀ a, θ (ι a) = 1
  ker : ∀ e, θ e = 1 → ∃ a, ι a = e
  surj : Function.Surjective θ

namespace Cov

variable (C : Cov A E n)

@[simp] theorem ι_zero : C.ι 0 = 1 := by
  have := C.ι_add 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

theorem ι_neg (a : ZMod n) : C.ι (-a) = (C.ι a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← C.ι_add, neg_add_cancel, ι_zero])

theorem ι_ι (a b : ZMod n) (e : E) : C.ι a * (C.ι b * e) = C.ι (a + b) * e := by
  rw [C.ι_add, mul_assoc]

theorem mul_ι (a : ZMod n) (e f : E) : e * (C.ι a * f) = C.ι a * (e * f) := by
  rw [← mul_assoc, C.cen, mul_assoc]

theorem ι_nsmul (a : ZMod n) (k : ℕ) : C.ι (k * a) = C.ι a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← ih, ← C.ι_add]; congr 1; push_cast; ring

theorem ι_pow_n (a : ZMod n) : C.ι a ^ n = 1 := by rw [← ι_nsmul]; simp

theorem commute_ι (a : ZMod n) (e : E) : Commute (C.ι a) e := (C.cen a e).symm

theorem ι_mul_inj {a b : ZMod n} {e : E} (h : C.ι a * e = C.ι b * e) : a = b :=
  C.ι_inj (mul_right_cancel h)

theorem ι_mul_symm {a : ZMod n} {e f : E} (h : e = C.ι a * f) : f = C.ι (-a) * e := by
  rw [h, ι_ι, neg_add_cancel, ι_zero, one_mul]

theorem exists_ι {e f : E} (h : C.θ e = C.θ f) : ∃ a, e = C.ι a * f := by
  obtain ⟨a, ha⟩ := C.ker (e * f⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

open Classical in
/-- The `a` with `e = ι a * f`. -/
def df (e f : E) : ZMod n := if h : ∃ a, e = C.ι a * f then h.choose else 0

variable {C}

theorem df_spec {e f : E} (h : C.θ e = C.θ f) : e = C.ι (C.df e f) * f := by
  have h' := C.exists_ι h
  rw [df, dite_eq_left h']; exact h'.choose_spec

theorem df_eq {e f : E} {a : ZMod n} (h : e = C.ι a * f) : C.df e f = a := by
  have h' : ∃ a, e = C.ι a * f := ⟨a, h⟩
  rw [df, dite_eq_left h']
  exact C.ι_mul_inj (h'.choose_spec.symm.trans h)

variable (C)

attribute [simp] θ_ι

theorem df_self (f : E) : C.df f f = 0 := df_eq (by simp)

/-- A chosen lift. -/
def lf (x : A) : E := (C.surj x).choose

theorem θ_lf (x : A) : C.θ (C.lf x) = x := (C.surj x).choose_spec

attribute [simp] θ_lf

/-! ### The commutator pairing -/

/-- The commutator of lifts of `x` and `y`, meaningful when they commute. -/
def cm (x y : A) : ZMod n := C.df (C.lf x * C.lf y) (C.lf y * C.lf x)

theorem cm_aux {a b c : ZMod n} {e f : E} (h : e * f = C.ι c * (f * e)) :
    C.ι a * e * (C.ι b * f) = C.ι c * (C.ι b * f * (C.ι a * e)) := by
  rw [mul_assoc, mul_ι, ι_ι, h, mul_ι, ι_ι, mul_assoc, C.mul_ι a f, ι_ι, ι_ι]
  congr 2; ring

variable {C}

theorem cm_spec {x y : A} {e f : E} (hxy : Commute x y) (he : C.θ e = x) (hf : C.θ f = y) :
    e * f = C.ι (C.cm x y) * (f * e) := by
  obtain ⟨a, rfl⟩ := C.exists_ι (he.trans (C.θ_lf x).symm)
  obtain ⟨b, rfl⟩ := C.exists_ι (hf.trans (C.θ_lf y).symm)
  exact C.cm_aux (df_spec (by rw [map_mul, map_mul, θ_lf, θ_lf]; exact hxy.eq))

theorem cm_eq {x y : A} {e f : E} {a : ZMod n} (hxy : Commute x y) (he : C.θ e = x)
    (hf : C.θ f = y) (h : e * f = C.ι a * (f * e)) : C.cm x y = a :=
  C.ι_mul_inj ((cm_spec hxy he hf).symm.trans h)

theorem cm_of_commute {e f : E} (h : Commute e f) : C.cm (C.θ e) (C.θ f) = 0 :=
  cm_eq (h.map C.θ) rfl rfl (by rw [C.ι_zero, one_mul, h.eq])

theorem commute_of_cm {x y : A} {e f : E} (hxy : Commute x y) (he : C.θ e = x)
    (hf : C.θ f = y) (h : C.cm x y = 0) : Commute e f := by
  have := cm_spec hxy he hf
  rwa [h, C.ι_zero, one_mul] at this

/-- The value of `cm` read off a commutator. -/
theorem cm_eq_df {x y : A} {e f : E} (hxy : Commute x y) (he : C.θ e = x) (hf : C.θ f = y) :
    C.cm x y = C.df (e * f * e⁻¹ * f⁻¹) 1 :=
  (df_eq (by rw [cm_spec hxy he hf]; group)).symm

variable (C) in
theorem chain_left {a b : ZMod n} {e e' f : E} (h : e * f = C.ι a * (f * e))
    (h' : e' * f = C.ι b * (f * e')) : e * e' * f = C.ι (a + b) * (f * (e * e')) := by
  rw [mul_assoc, h', mul_ι, ← mul_assoc e, h, mul_assoc, ι_ι, mul_assoc, add_comm]

theorem cm_mul_left {x x' y : A} (h : Commute x y) (h' : Commute x' y) :
    C.cm (x * x') y = C.cm x y + C.cm x' y :=
  cm_eq (h.mul_left h') (e := C.lf x * C.lf x') (by simp) (C.θ_lf y)
    (C.chain_left (cm_spec h (C.θ_lf x) (C.θ_lf y)) (cm_spec h' (C.θ_lf x') (C.θ_lf y)))

theorem cm_swap {x y : A} (h : Commute x y) : C.cm y x = -C.cm x y :=
  cm_eq h.symm (C.θ_lf y) (C.θ_lf x) (C.ι_mul_symm (cm_spec h (C.θ_lf x) (C.θ_lf y)))

theorem cm_mul_right {x y y' : A} (h : Commute x y) (h' : Commute x y') :
    C.cm x (y * y') = C.cm x y + C.cm x y' := by
  rw [cm_swap (h.mul_right h').symm, cm_mul_left h.symm h'.symm, cm_swap h, cm_swap h', neg_add,
    neg_neg, neg_neg]

variable (C) in
@[simp] theorem cm_one_left (y : A) : C.cm 1 y = 0 := by
  simpa using cm_of_commute (C := C) (Commute.one_left (C.lf y))

variable (C) in
@[simp] theorem cm_one_right (x : A) : C.cm x 1 = 0 := by
  rw [cm_swap (Commute.one_left x), cm_one_left, neg_zero]

variable (C) in
@[simp] theorem cm_self (x : A) : C.cm x x = 0 := by
  simpa using cm_of_commute (C := C) (Commute.refl (C.lf x))

theorem cm_inv_left {x y : A} (h : Commute x y) : C.cm x⁻¹ y = -C.cm x y := by
  have := cm_mul_left (C := C) h.inv_left h
  rw [inv_mul_cancel, cm_one_left] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem cm_pow_left {x y : A} (h : Commute x y) (k : ℕ) : C.cm (x ^ k) y = k * C.cm x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, cm_mul_left (h.pow_left k) h, ih]; push_cast; ring

theorem cm_pow_right {x y : A} (h : Commute x y) (k : ℕ) : C.cm x (y ^ k) = k * C.cm x y := by
  rw [cm_swap (h.pow_right k).symm, cm_pow_left h.symm, cm_swap h]; ring

theorem cm_conj {x y : A} (h : Commute x y) (z : A) : C.cm (z * x * z⁻¹) (z * y * z⁻¹) = C.cm x y := by
  have h' : Commute (z * x * z⁻¹) (z * y * z⁻¹) := by
    simpa using h.map (MulAut.conj z).toMonoidHom
  refine cm_eq h' (e := C.lf z * C.lf x * (C.lf z)⁻¹) (f := C.lf z * C.lf y * (C.lf z)⁻¹)
    (by simp) (by simp) ?_
  have e1 : ∀ e f g : E, g * e * g⁻¹ * (g * f * g⁻¹) = g * (e * f) * g⁻¹ := fun _ _ _ => by group
  rw [e1, e1, cm_spec h (C.θ_lf x) (C.θ_lf y), mul_ι, mul_assoc]

/-- Lifts of elements of a group without finite quotients commute with lifts of its
centralizer. -/
theorem cm_eq_zero_of_nofin [NeZero n] {G : Type} [Group G]
    (hG : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤) (j : G →* A) {y : A}
    (hy : ∀ g, Commute (j g) y) (g : G) : C.cm (j g) y = 0 := by
  let φ : G →* Multiplicative (ZMod n) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (C.cm (j g) y))
      fun g h => by rw [map_mul, cm_mul_left (hy g) (hy h)]; rfl
  exact (show g ∈ φ.ker from hG φ.ker inferInstance ▸ Subgroup.mem_top g)

/-! ### Subgroups meeting the kernel trivially -/

variable (C) in
/-- `S` meets the kernel trivially. -/
def Inj (S : Subgroup E) : Prop := ∀ a, C.ι a ∈ S → a = 0

theorem Inj.eq {S : Subgroup E} (hS : C.Inj S) {e f : E} (he : e ∈ S) (hf : f ∈ S)
    (h : C.θ e = C.θ f) : e = f := by
  obtain ⟨a, rfl⟩ := C.exists_ι h
  rw [hS a ((mul_mem_cancel_right hf).1 he), C.ι_zero, one_mul]

theorem Inj.cm_eq_zero {S : Subgroup E} (hS : C.Inj S) {e f : E} (he : e ∈ S) (hf : f ∈ S)
    (h : Commute (C.θ e) (C.θ f)) : C.cm (C.θ e) (C.θ f) = 0 :=
  cm_of_commute (hS.eq (mul_mem he hf) (mul_mem hf he) (by rw [map_mul, map_mul, h.eq]))

theorem inj_of {S : Subgroup E} (h : ∀ e ∈ S, C.θ e = 1 → e = 1) : C.Inj S := fun a ha =>
  C.ι_inj ((h _ ha (C.θ_ι a)).trans C.ι_zero.symm)

/-- A section over the image of `j` from a subgroup meeting the kernel trivially. -/
theorem Inj.exists_section {S : Subgroup E} (hS : C.Inj S) {G : Type} [Group G] (j : G →* A)
    (hj : ∀ g, ∃ e ∈ S, C.θ e = j g) : ∃ s : G →* E, ∀ g, s g ∈ S ∧ C.θ (s g) = j g := by
  choose s hs hs' using hj
  exact ⟨MonoidHom.mk' s fun g h => hS.eq (hs _) (mul_mem (hs g) (hs h)) (by simp [hs']),
    fun g => ⟨hs g, hs' g⟩⟩

/-! ### Powers -/

theorem pow_eq_pow {e f : E} (h : C.θ e = C.θ f) : e ^ n = f ^ n := by
  obtain ⟨a, rfl⟩ := C.exists_ι h
  rw [(C.commute_ι a f).mul_pow, C.ι_pow_n, one_mul]

/-- Commutators do not depend on the choice of lifts. -/
theorem comm_congr {e e' f f' : E} (he : C.θ e = C.θ e') (hf : C.θ f = C.θ f') :
    e * f * e⁻¹ * f⁻¹ = e' * f' * e'⁻¹ * f'⁻¹ := by
  obtain ⟨a, rfl⟩ := C.exists_ι he
  obtain ⟨b, rfl⟩ := C.exists_ι hf
  have k : ∀ (a : ZMod n) (x y : E), C.ι a * x * y * (C.ι a * x)⁻¹ = x * y * x⁻¹ :=
    fun a x y => by
      rw [show C.ι a * x * y * (C.ι a * x)⁻¹ = C.ι a * (x * y * x⁻¹) * (C.ι a)⁻¹ by group,
        ← C.cen, mul_inv_cancel_right]
  rw [k, mul_assoc e', mul_assoc e', k]; simp only [mul_assoc]

/-! ### Pullback -/

variable (C) in
/-- The pullback of `C` along `j`. -/
def pb {G : Type} [Group G] (j : G →* A) : Subgroup (G × E) :=
  MonoidHom.eqLocus (j.comp (MonoidHom.fst G E)) (C.θ.comp (MonoidHom.snd G E))

variable (C) in
/-- The pulled back cover. -/
def pull {G : Type} [Group G] (j : G →* A) : Cov G (C.pb j) n where
  θ := (MonoidHom.fst G E).comp (C.pb j).subtype
  ι a := ⟨(1, C.ι a), by change j 1 = C.θ (C.ι a); simp⟩
  ι_add a b := Subtype.ext (Prod.ext (mul_one _).symm (C.ι_add a b))
  cen a e := Subtype.ext (Prod.ext (by simp) (C.cen a e.1.2))
  ι_inj a b h := C.ι_inj (congrArg (fun e : C.pb j => e.1.2) h)
  θ_ι _ := rfl
  ker e h := by
    have h1 : e.1.1 = 1 := h
    have h2 : j e.1.1 = C.θ e.1.2 := e.2
    obtain ⟨a, ha⟩ := C.ker e.1.2 (by rw [← h2, h1, map_one])
    exact ⟨a, Subtype.ext (Prod.ext h1.symm ha)⟩
  surj g := ⟨⟨(g, C.lf (j g)), (C.θ_lf _).symm⟩, rfl⟩

theorem pb_spec {G : Type} [Group G] {j : G →* A} (e : C.pb j) : C.θ e.1.2 = j e.1.1 :=
  e.2.symm

theorem cm_pull {G : Type} [Group G] (j : G →* A) {x y : G} (h : Commute x y) :
    (C.pull j).cm x y = C.cm (j x) (j y) := by
  have hx : C.θ ((C.pull j).lf x).1.2 = j x := (pb_spec _).trans (congrArg j ((C.pull j).θ_lf x))
  have hy : C.θ ((C.pull j).lf y).1.2 = j y := (pb_spec _).trans (congrArg j ((C.pull j).θ_lf y))
  exact (cm_eq (h.map j) hx hy (congrArg (fun e : C.pb j => e.1.2)
    (cm_spec h ((C.pull j).θ_lf x) ((C.pull j).θ_lf y)))).symm

/-! ### Canonical lifts of one-parameter subgroups -/

section Can

variable {F : Type} [DivisionRing F] [CharZero F] [NeZero n]

/-- An additive one-parameter subgroup. -/
def Par (u : F → A) : Prop := ∀ s t, u (s + t) = u s * u t

variable {u v w : F → A}

omit [CharZero F] in
theorem Par.zero (hu : Par u) : u 0 = 1 := by
  have := hu 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

omit [CharZero F] in
theorem Par.pow (hu : Par u) (t : F) (k : ℕ) : u t ^ k = u (k * t) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hu.zero]
  | succ k ih => rw [pow_succ, ih, ← hu]; congr 1; push_cast; rw [add_mul, one_mul]

omit [CharZero F] in
theorem Par.comm (hu : Par u) (s t : F) : Commute (u s) (u t) := by
  change u s * u t = u t * u s
  rw [← hu, ← hu, add_comm]

omit [CharZero F] in
theorem Par.neg (hu : Par u) (t : F) : u (-t) = (u t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← hu, neg_add_cancel, hu.zero])

theorem n_ne : (n : F) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)

variable (n) in
/-- Division by `n`. -/
def dv (t : F) : F := (n : F)⁻¹ * t

theorem n_mul_dv (t : F) : (n : F) * dv n t = t := mul_inv_cancel_left₀ n_ne t

omit [CharZero F] [NeZero n] in
theorem dv_add (s t : F) : dv n (s + t) = dv n s + dv n t := mul_add _ _ _

omit [CharZero F] [NeZero n] in
theorem dv_mul (s t : F) : dv n s * t = dv n (s * t) := mul_assoc _ _ _

omit [CharZero F] [NeZero n] in
theorem mul_dv (s t : F) : s * dv n t = dv n (s * t) := by
  rw [dv, dv, ← mul_assoc, ← mul_assoc, ((Nat.cast_commute n s).inv_left₀).eq]

variable (C) in
/-- The canonical lift of `u t`. -/
def can (u : F → A) (t : F) : E := C.lf (u (dv n t)) ^ n

theorem can_eq {t : F} {e : E} (he : C.θ e = u (dv n t)) : C.can u t = e ^ n :=
  pow_eq_pow ((C.θ_lf _).trans he.symm)

theorem θ_can (hu : Par u) (t : F) : C.θ (C.can u t) = u t := by
  rw [can, map_pow, θ_lf, hu.pow, n_mul_dv]

theorem can_comm (hu : Par u) (t : F) {f : E} (hc : ∀ s, Commute (u s) (C.θ f)) :
    Commute (C.can u t) f :=
  commute_of_cm (hc t) (θ_can hu t) rfl (by
    rw [← n_mul_dv (n := n) t, ← hu.pow, cm_pow_left (hc _)]; simp)

theorem par_can (hu : Par u) : Par (C.can u) := fun s t => by
  have hc : Commute (C.can u (dv n s)) (C.can u (dv n t)) :=
    can_comm hu _ fun r => by rw [θ_can hu]; exact hu.comm _ _
  rw [can_eq (θ_can hu (dv n s)), can_eq (θ_can hu (dv n t)), ← hc.mul_pow]
  exact can_eq (by rw [dv_add, hu, map_mul, θ_can hu, θ_can hu])

theorem can_conj (φ : F → F) (hφ : ∀ t, φ (dv n t) = dv n (φ t)) {e : E}
    (h : ∀ t, C.θ e * u t = v (φ t) * C.θ e) (t : F) :
    e * C.can u t = C.can v (φ t) * e := by
  have h1 : C.θ (e * C.lf (u (dv n t)) * e⁻¹) = v (dv n (φ t)) := by
    rw [map_mul, map_mul, map_inv, θ_lf, h, mul_inv_cancel_right, hφ]
  rw [can_eq h1, conj_pow, inv_mul_cancel_right]; rfl

/-- Canonical lifts lie in every subgroup over a neighbourhood containing the relevant
roots. -/
theorem can_mem {S : Subgroup E} {t : F} (h : ∃ e ∈ S, C.θ e = u (dv n t)) : C.can u t ∈ S := by
  obtain ⟨e, he, he'⟩ := h
  rw [can_eq he']; exact pow_mem he n

/-- The commutator relation for canonical lifts. -/
theorem can_chev (hu : Par u) (hv : Par v) (hw : Par w)
    (h : ∀ s t, u s * v t = w (s * t) * (v t * u s))
    (hwu : ∀ r s, Commute (w r) (u s)) (hwv : ∀ r t, Commute (w r) (v t)) (s t : F) :
    C.can u s * C.can v t = C.can w (s * t) * (C.can v t * C.can u s) := by
  set a := C.can u (dv n s)
  set b := C.can v t
  set c := C.can w (dv n s * t)
  have hca : Commute c a := can_comm hw _ fun r => by rw [θ_can hu]; exact hwu _ _
  have hcb : Commute c b := can_comm hw _ fun r => by rw [θ_can hv]; exact hwv _ _
  obtain ⟨z, hz⟩ := C.exists_ι (e := a * b) (f := c * (b * a)) (by
    simp only [a, b, c, map_mul, θ_can hu, θ_can hv, θ_can hw]; exact h _ _)
  have key : ∀ k : ℕ, a ^ k * b = (C.ι z * c) ^ k * (b * a ^ k) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc' : Commute (C.ι z * c) a := (C.commute_ι z a).mul_left hca
      calc a ^ (k + 1) * b = a ^ k * (C.ι z * c) * (b * a) := by
            rw [pow_succ, mul_assoc, hz]; simp only [mul_assoc]
        _ = C.ι z * c * (a ^ k * b) * a := by rw [← (hc'.pow_right k).eq]; simp only [mul_assoc]
        _ = _ := by rw [ih, pow_succ' _ k, pow_succ]; simp only [mul_assoc]
  have h1 : C.can u s = a ^ n := can_eq (θ_can hu _)
  have h2 : C.can w (s * t) = c ^ n := can_eq (by rw [θ_can hw, dv_mul])
  rw [h1, h2, key, (C.commute_ι z c).mul_pow, C.ι_pow_n, one_mul]

end Can

end Cov

end CountCover.Mt

end
end
