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

public import FunctionFieldKernel.Orbits.Count
public import FunctionFieldKernel.Defs.Ext
public import FunctionFieldKernel.Defs.InfNorm

/-!
# Right ideals attached to the ideal classes of a quadratic field `L ⊆ D`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

noncomputable section

open scoped nonZeroDivisors

section Scal

variable {K D : Type} [Field K] [FFld K] [Ring D] [Algebra K D]

variable (D) in
/-- The image of an integer of `K` in `D`. -/
def sc (r : OInt K) : D := algebraMap K D (r : K)

theorem sc_mul (r t : OInt K) : sc D (r * t) = sc D r * sc D t := by simp [sc]
theorem sc_one : sc D (1 : OInt K) = 1 := by simp [sc]
theorem sc_comm (r : OInt K) (z : D) : sc D r * z = z * sc D r := _root_.Algebra.commutes _ _

/-- Nonzero integers of `K` prime to `b`. -/
def adm (b : OInt K) : Submonoid (OInt K) where
  carrier := {r | r ≠ 0 ∧ IsCoprime r b}
  one_mem' := ⟨one_ne_zero, isCoprime_one_left⟩
  mul_mem' h h' := ⟨mul_ne_zero h.1 h'.1, h.2.mul_left h'.2⟩

variable [RatF K] [Fintype (Fq K)] [DecidableEq (Fq K)]

theorem Ord.fin_sc (A : Ord (Fq K) D) (hO : ∀ r : OInt K, sc D r ∈ A.O) {r : OInt K}
    (hr : r ≠ 0) : (lmul (sc D r) A.O).relIndex A.O ≠ 0 := by
  refine A.fin_lmul (hO r) fun h => ?_
  have : Nontrivial D := ⟨⟨1, 0, unit_ne_zero A 1⟩⟩
  have hr' : (r : K) ≠ 0 := OInt.coe_ne_zero_iff.2 hr
  have : (1 : D) = 0 := by
    rw [← map_one (algebraMap K D), ← mul_inv_cancel₀ hr', map_mul]
    change sc D r * _ = 0; rw [h, zero_mul]
  exact one_ne_zero this

end Scal

section Ext

/-- `OInt L` is the integral closure of `OInt K` in `L`. -/
class Ext (K L : Type) [Field K] [FFld K] [Field L] [FFld L] [_root_.Algebra K L] : Prop where
  compat : Compat K L

section ExtI

variable {K L : Type} [Field K] [FFld K] [Field L] [FFld L] [_root_.Algebra K L] [Ext K L]

theorem exists_int (r : OInt K) : ∃ y : OInt L, (y : L) = algebraMap K L r :=
  (Ext.compat (K := K) _).1 (isIntegral_algebraMap (R := OInt K) (x := r))

/-- Lifting a ring homomorphism along an injection. -/
def liftHom {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (j : A →+* C) (i : B →+* C)
    (hi : Function.Injective i) (h : ∀ a, ∃ b, i b = j a) : A →+* B where
  toFun a := (h a).choose
  map_one' := hi (by rw [(h 1).choose_spec, map_one j, map_one])
  map_mul' x y := hi (by
    rw [(h _).choose_spec, map_mul j, map_mul i, (h x).choose_spec, (h y).choose_spec])
  map_zero' := hi (by rw [(h 0).choose_spec, map_zero j, map_zero])
  map_add' x y := hi (by
    rw [(h _).choose_spec, map_add j, map_add i, (h x).choose_spec, (h y).choose_spec])

variable (K L) in
/-- The inclusion `O_K → O_L`. -/
def up : OInt K →+* OInt L :=
  liftHom ((algebraMap K L).comp (algebraMap (OInt K) K)) (algebraMap (OInt L) L)
    OInt.coe_injective exists_int

theorem coe_up (r : OInt K) : ((up K L r : OInt L) : L) = algebraMap K L r :=
  (exists_int (L := L) r).choose_spec

instance algUp : _root_.Algebra (OInt K) (OInt L) := (up K L).toAlgebra

theorem algebraMap_up (r : OInt K) : algebraMap (OInt K) (OInt L) r = up K L r := rfl

instance towUp : IsScalarTower (OInt K) (OInt L) L :=
  IsScalarTower.of_algebraMap_eq fun r => (coe_up r).symm

instance intUp : _root_.Algebra.IsIntegral (OInt K) (OInt L) :=
  ⟨fun y => (isIntegral_algebraMap_iff (A := OInt L) (B := L)).1
    ((Ext.compat (K := K) _).2 ⟨y, rfl⟩)⟩

theorem up_ne_zero {r : OInt K} (hr : r ≠ 0) : algebraMap (OInt K) (OInt L) r ≠ 0 := by
  rw [← OInt.coe_ne_zero_iff (k := L), algebraMap_up, show algebraMap (OInt L) L (up K L r) = _ from coe_up r]; simpa using hr

end ExtI

variable {K L D : Type} [Field K] [FFld K] [RatF K] [Fintype (Fq K)] [DecidableEq (Fq K)]
  [Field L] [FFld L] [_root_.Algebra K L] [Ext K L] [Ring D] [_root_.Algebra K D]

/-- The right ideal `r ψ(a) O`. -/
def extI (ψ : L →+* D) (O : AddSubgroup D) (r : D) (a : Ideal (OInt L)) : AddSubgroup D :=
  AddSubgroup.closure {z | ∃ x ∈ a, ∃ o ∈ O, r * (ψ (x : L) * o) = z}

variable {ψ : L →+* D} {O : AddSubgroup D} {r : D} {a b : Ideal (OInt L)}

theorem mem_extI {x : OInt L} (hx : x ∈ a) {o : D} (ho : o ∈ O) : r * (ψ (x : L) * o) ∈ extI ψ O r a :=
  AddSubgroup.subset_closure ⟨x, hx, o, ho, rfl⟩

theorem extI_le {J : AddSubgroup D} (h : ∀ x ∈ a, ∀ o ∈ O, r * (ψ (x : L) * o) ∈ J) :
    extI ψ O r a ≤ J :=
  (AddSubgroup.closure_le _).2 (by rintro _ ⟨x, hx, o, ho, rfl⟩; exact h x hx o ho)

theorem extI_mono (h : a ≤ b) : extI ψ O r a ≤ extI ψ O r b :=
  extI_le fun _ hx _ ho => mem_extI (h hx) ho

theorem lmul_extI_le {c : L} {J : AddSubgroup D}
    (h : ∀ x ∈ a, ∀ o ∈ O, r * (ψ (c * x) * o) ∈ J) (hr : ∀ z, r * z = z * r) :
    lmul (ψ c) (extI ψ O r a) ≤ J := by
  have : extI ψ O r a ≤ J.comap (AddMonoidHom.mulLeft (ψ c)) := extI_le fun x hx o ho => by
    show ψ c * (r * (ψ x * o)) ∈ J
    rw [← mul_assoc, ← hr, mul_assoc, ← mul_assoc (ψ c), ← map_mul]
    exact h x hx o ho
  exact lmul_le.2 fun y hy => this hy

theorem extI_span_mul (t : OInt L) (a : Ideal (OInt L)) (hr : ∀ z, r * z = z * r) :
    extI ψ O r (Ideal.span {t} * a) = lmul (ψ t) (extI ψ O r a) := by
  refine le_antisymm (extI_le fun x hx o ho => ?_) (lmul_extI_le (fun x hx o ho => ?_) hr)
  · obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
    refine mem_lmul.2 ⟨_, mem_extI hy ho, ?_⟩
    rw [← mul_assoc, ← hr, mul_assoc, ← mul_assoc (ψ t), ← map_mul]; simp
  · simpa using mem_extI (ψ := ψ) (r := r) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hx) ho

theorem extI_left (t : OInt L) (hr : ∀ z, r * z = z * r) :
    lmul (ψ t) (extI ψ O r a) ≤ extI ψ O r a :=
  lmul_extI_le (fun x hx o ho => by simpa using mem_extI (ψ := ψ) (r := r) (a.mul_mem_left t hx) ho) hr

theorem extI_right (A : Ord (Fq K) D) {x y : D} (hx : x ∈ extI ψ A.O r a) (hy : y ∈ A.O) :
    x * y ∈ extI ψ A.O r a := by
  have : extI ψ A.O r a ≤ (extI ψ A.O r a).comap (AddMonoidHom.mulRight y) :=
    extI_le fun x hx o ho => by
      show r * (ψ x * o) * y ∈ extI ψ A.O r a
      rw [mul_assoc, mul_assoc]; exact mem_extI hx (A.mul_mem _ ho _ hy)
  exact this hx

theorem Ord.nontrivial (A : Ord (Fq K) D) : Nontrivial D :=
  ⟨⟨1, 0, unit_ne_zero A 1⟩⟩

/-- The scalars of `A` are those of `O_K`. -/
def Scal (K : Type) [Field K] [FFld K] [RatF K] [_root_.Algebra K D] (A : Ord (Fq K) D) : Prop :=
  ∀ r : OInt K, A.σ (toPoly r) = sc D r

/-- An element of `L` stabilizing a nonzero sublattice of `O` that meets `ψ(L)` is integral. -/
theorem isIntegral_of_stab (A : Ord (Fq K) D) (hA : Scal K A)
    (hψ : ∀ r : K, ψ (algebraMap K L r) = algebraMap K D r) {I : AddSubgroup D} (hI : I ≤ A.O)
    (hIs : ∀ r : OInt K, ∀ y ∈ I, sc D r * y ∈ I) {z : L} (hz : z ≠ 0)
    (hzI : ψ z ∈ I) {x : L} (hx : lmul (ψ x) I ≤ I) : IsIntegral (OInt K) x := by
  have := A.nontrivial
  have hsm : ∀ (r : OInt K) (l : L), ψ (r • l) = sc D r * ψ l := fun r l => by
    rw [_root_.Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (OInt K) K L, hψ]; rfl
  let N : Submodule (OInt K) L :=
    { carrier := {l | ψ l ∈ I}
      add_mem' := fun {a b} ha hb => by
        change ψ (a + b) ∈ I; rw [map_add]; exact I.add_mem ha hb
      zero_mem' := by change ψ 0 ∈ I; rw [map_zero]; exact I.zero_mem
      smul_mem' := fun r l hl => by change ψ (r • l) ∈ I; rw [hsm]; exact hIs r _ hl }
  let f : N → (Fin A.n → Polynomial (Fq K)) := fun n => A.e.symm ⟨ψ n, hI n.2⟩
  have hf : ∀ n, A.ι (f n) = ψ n := fun n => A.ι_e _
  let M : Submodule (Polynomial (Fq K)) (Fin A.n → Polynomial (Fq K)) :=
    { carrier := Set.range f
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, A.ι_injective (by rw [map_add, hf, hf, hf]; simp)⟩
      zero_mem' := ⟨0, A.ι_injective (by rw [hf]; simp)⟩
      smul_mem' := by
        rintro r _ ⟨a, rfl⟩
        refine ⟨(ofPoly r : OInt K) • a, A.ι_injective ?_⟩
        rw [hf, A.ι_smul, hf, Submodule.coe_smul, hsm, ← hA, toPoly_ofPoly] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian M
  have hpre : ∀ c ∈ S, ∃ n, f n = c := fun c hc => (hS ▸ Submodule.subset_span hc : c ∈ M)
  choose! g hg using hpre
  classical
  have hfin : N.FG := by
    refine ⟨S.image fun c => (g c : L), le_antisymm ?_ fun l hl => ?_⟩
    · rw [Submodule.span_le]
      intro l hl
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hl
      exact (g c).2
    · have key : ∀ c ∈ Submodule.span (Polynomial (Fq K)) (S : Set (Fin A.n → Polynomial (Fq K))),
          ∃ m ∈ Submodule.span (OInt K) ((S.image fun c => (g c : L) : Finset L) : Set L),
            ψ m = A.ι c := by
        intro c hc
        induction hc using Submodule.span_induction with
        | mem c hc => exact ⟨g c, Submodule.subset_span (Finset.mem_image_of_mem _ hc), by
            rw [← hf, hg c hc]⟩
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add c d _ _ h h' =>
          obtain ⟨m, hm, e⟩ := h; obtain ⟨m', hm', e'⟩ := h'
          exact ⟨m + m', add_mem hm hm', by rw [map_add, map_add, e, e']⟩
        | smul r c _ h =>
          obtain ⟨m, hm, e⟩ := h
          exact ⟨(ofPoly r : OInt K) • m, Submodule.smul_mem _ _ hm, by
            rw [hsm, A.ι_smul, e, ← hA, toPoly_ofPoly]⟩
      obtain ⟨m, hm, e⟩ := key (f ⟨l, hl⟩) (hS ▸ ⟨_, rfl⟩)
      have : m = l := ψ.injective (e.trans (hf _)); rwa [← this]
  refine isIntegral_of_smul_mem_submodule N ?_ hfin x fun n hn => ?_
  · rintro h
    have : z ∈ N := hzI
    rw [h] at this
    exact hz this
  · show ψ (x * n) ∈ I
    rw [map_mul]; exact hx (mul_mem_lmul hn)

/-- An ideal of `OInt L` is recovered from its extension. -/
theorem le_of_extI_le (A : Ord (Fq K) D) (hA : Scal K A)
    (hψ : ∀ r : K, ψ (algebraMap K L r) = algebraMap K D r) (h1 : extI ψ A.O r ⊤ ≤ A.O) (hr : ∀ z, r * z = z * r)
    {z : L} (hz : z ≠ 0) (hzr : ψ z = r) (hb : b ≠ ⊥)
    (h : extI ψ A.O r a ≤ extI ψ A.O r b) : a ≤ b := by
  let b' : (Ideal (OInt L))⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  obtain ⟨c, hc⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 b')⁻¹
  obtain ⟨t, ht, hbt⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := b') (J := c)).1 (by rw [hc, inv_inv])
  change b * c = _ at hbt
  have hc0 : (c : Ideal (OInt L)) ≠ 0 := nonZeroDivisors.coe_ne_zero c
  have ht' : (t : L) ≠ 0 := OInt.coe_ne_zero_iff.2 ht
  have hrI : ψ z ∈ extI ψ A.O r ⊤ := by
    simpa [hzr] using mem_extI (ψ := ψ) (r := r) (a := ⊤) (x := 1) Submodule.mem_top A.one_mem
  have hle : a * c ≤ b * c := by
    rw [hbt, Ideal.mul_le]
    intro y hy w hw
    -- `ψ (y w) I₁ ⊆ ψ t I₁`
    have h2 : lmul (ψ ((y * w : OInt L) : L)) (extI ψ A.O r ⊤) ≤ lmul (ψ t) (extI ψ A.O r ⊤) := by
      rw [← extI_span_mul t ⊤ hr, Ideal.mul_top, ← hbt]
      have h3 : lmul (ψ (y : L)) (extI ψ A.O r ⊤) ≤ extI ψ A.O r b :=
        (lmul_extI_le (fun x _ o ho => by
          simpa using mem_extI (ψ := ψ) (r := r) (a.mul_mem_right x hy) ho) hr).trans h
      have h4 : lmul (ψ (w : L)) (extI ψ A.O r b) ≤ extI ψ A.O r (b * c) :=
        lmul_extI_le (fun x hx o ho => by
          rw [mul_comm (w : L)]; simpa using mem_extI (ψ := ψ) (r := r) (Ideal.mul_mem_mul hx hw) ho) hr
      have : ψ ((y * w : OInt L) : L) = ψ w * ψ y := by rw [← map_mul, mul_comm]; simp
      rw [this, ← lmul_lmul]
      exact (lmul_mono _ h3).trans h4
    have h5 : lmul (ψ (((y * w : OInt L) : L) / t)) (extI ψ A.O r ⊤) ≤ extI ψ A.O r ⊤ := by
      have := lmul_mono (ψ (t : L)⁻¹) h2
      rwa [lmul_lmul, lmul_lmul, ← map_mul, ← map_mul, inv_mul_cancel₀ ht', map_one, lmul_one,
        ← div_eq_inv_mul] at this
    have hint := isIntegral_of_stab A hA hψ h1 (fun r y hy => by
      rw [show sc D r = ψ ((up K L r : OInt L) : L) by rw [coe_up, hψ]; rfl]
      exact extI_left _ hr (mul_mem_lmul hy)) hz hrI h5
    obtain ⟨v, hv⟩ := (Ext.compat (K := K) _).1 hint
    refine Ideal.mem_span_singleton.2 ⟨v, OInt.ext ?_⟩
    rw [OInt.coe_eq_algebraMap (t * v), map_mul, ← OInt.coe_eq_algebraMap v, hv, mul_div_cancel₀ _ ht']
  rw [← Ideal.dvd_iff_le] at hle ⊢
  exact (mul_dvd_mul_iff_right hc0).1 hle

/-- Extensions in the same `L`-class come from ideals in the same class. -/
theorem mk0_eq_of_extI (A : Ord (Fq K) D) (hA : Scal K A)
    (hψ : ∀ r : K, ψ (algebraMap K L r) = algebraMap K D r) (h1 : extI ψ A.O r ⊤ ≤ A.O) (hr : ∀ z, r * z = z * r)
    {z : L} (hz : z ≠ 0) (hzr : ψ z = r) {a b : (Ideal (OInt L))⁰} {c : L}
    (h : extI ψ A.O r a = lmul (ψ c) (extI ψ A.O r b)) : ClassGroup.mk0 a = ClassGroup.mk0 b := by
  have := A.nontrivial
  obtain ⟨u, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := OInt L) c
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  have hw' : algebraMap (OInt L) L w ≠ 0 := by simpa using hw0
  have ha0 : (a : Ideal (OInt L)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero a
  have hb0 : (b : Ideal (OInt L)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero b
  have h2 : extI ψ A.O r (Ideal.span {w} * a) = extI ψ A.O r (Ideal.span {u} * b) := by
    rw [extI_span_mul _ _ hr, extI_span_mul _ _ hr, h, lmul_lmul, ← map_mul]
    congr 2
    exact mul_div_cancel₀ _ hw'
  have hne : Ideal.span {w} * (a : Ideal (OInt L)) ≠ ⊥ :=
    mul_ne_zero (by simpa using hw0) ha0
  have hle := le_of_extI_le A hA hψ h1 hr hz hzr hne h2.ge
  have hne' : Ideal.span {u} * (b : Ideal (OInt L)) ≠ ⊥ := by
    intro h0
    have : extI ψ A.O r (Ideal.span {w} * a) ≤ ⊥ := h2 ▸ extI_le fun x hx o _ => by
      rw [h0, Ideal.mem_bot] at hx; simp [hx]
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have := this (mem_extI hy A.one_mem)
    rw [AddSubgroup.mem_bot, mul_one, ← hzr, ← map_mul] at this
    exact mul_ne_zero hz (OInt.coe_ne_zero_iff.2 hy0) ((map_eq_zero ψ).1 this)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hne'
  exact (ClassGroup.mk0_eq_mk0_iff).2
    ⟨w, u, hw0, hu0, le_antisymm (le_of_extI_le A hA hψ h1 hr hz hzr hne' h2.le) hle⟩

end Ext

end

end OrbitCount
