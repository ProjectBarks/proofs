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
public import CubicKernel.Orbits.Count

@[expose] public section

/-!
# Right ideals attached to the ideal classes of a number field `L ⊆ D`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CubicKernel.Layers.OR

open NumberField
open scoped nonZeroDivisors

section Scal

variable {K D : Type} [Field K] [NumberField K] [Ring D] [Algebra K D]

variable (D) in
/-- The image of an integer of `K` in `D`. -/
def sc (r : 𝓞 K) : D := algebraMap K D (r : K)

theorem sc_mul (r t : 𝓞 K) : sc D (r * t) = sc D r * sc D t := by simp [sc]
theorem sc_one : sc D (1 : 𝓞 K) = 1 := by simp [sc]
theorem sc_comm (r : 𝓞 K) (z : D) : sc D r * z = z * sc D r := _root_.Algebra.commutes _ _

/-- Nonzero integers of `K` prime to `b`. -/
def adm (b : 𝓞 K) : Submonoid (𝓞 K) where
  carrier := {r | r ≠ 0 ∧ IsCoprime r b}
  one_mem' := ⟨one_ne_zero, isCoprime_one_left⟩
  mul_mem' h h' := ⟨mul_ne_zero h.1 h'.1, h.2.mul_left h'.2⟩

/-- A nonzero integer multiple of `O` has finite index in `O`. -/
theorem Ord.fin_nsmul (A : Ord D) {N : ℕ} (hN : N ≠ 0) :
    (lmul (N : D) A.O).relIndex A.O ≠ 0 := by
  have : lmul (N : D) A.O = (nsmulAddMonoidHom (α := Fin A.n → ℤ) N).range.map A.ι := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨A.e.symm ⟨y, hy⟩, rfl⟩, by
        show A.ι (N • _) = (N : D) * y
        rw [map_nsmul, A.ι_e, nsmul_eq_mul]⟩
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨_, A.ι_mem d, by show (N : D) * _ = A.ι (N • d); rw [map_nsmul, nsmul_eq_mul]⟩
  rw [this, ← A.range_ι, A.relIndex_map, AddSubgroup.relIndex_top_right,
    AddSubgroup.index_range_nsmul]
  exact pow_ne_zero _ hN

theorem Ord.fin_sc (A : Ord D) (hO : ∀ r : 𝓞 K, sc D r ∈ A.O) {r : 𝓞 K} (hr : r ≠ 0) :
    (lmul (sc D r) A.O).relIndex A.O ≠ 0 := by
  have hN : Ideal.absNorm (Ideal.span {r}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {r}))
  have hle : lmul ((Ideal.absNorm (Ideal.span {r}) : ℕ) : D) A.O ≤ lmul (sc D r) A.O := by
    have : ((Ideal.absNorm (Ideal.span {r}) : ℕ) : D) = sc D r * sc D t := by
      rw [← sc_mul, ← ht]; simp [sc]
    rw [this, ← lmul_lmul]
    exact lmul_mono _ (lmul_le.2 fun y hy => A.mul_mem _ (hO t) y hy)
  exact fun h => A.fin_nsmul hN (AddSubgroup.relIndex_eq_zero_of_le_left hle h)

end Scal

section Ext

variable {L D : Type} [Field L] [NumberField L] [Ring D]

/-- The right ideal `r ψ(a) O`. -/
def extI (ψ : L →+* D) (O : AddSubgroup D) (r : D) (a : Ideal (𝓞 L)) : AddSubgroup D :=
  AddSubgroup.closure {z | ∃ x ∈ a, ∃ o ∈ O, r * (ψ (x : L) * o) = z}

variable {ψ : L →+* D} {O : AddSubgroup D} {r : D} {a b : Ideal (𝓞 L)}

theorem mem_extI {x : 𝓞 L} (hx : x ∈ a) {o : D} (ho : o ∈ O) : r * (ψ (x : L) * o) ∈ extI ψ O r a :=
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

theorem extI_span_mul (t : 𝓞 L) (a : Ideal (𝓞 L)) (hr : ∀ z, r * z = z * r) :
    extI ψ O r (Ideal.span {t} * a) = lmul (ψ t) (extI ψ O r a) := by
  refine le_antisymm (extI_le fun x hx o ho => ?_) (lmul_extI_le (fun x hx o ho => ?_) hr)
  · obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hx
    refine mem_lmul.2 ⟨_, mem_extI hy ho, ?_⟩
    rw [← mul_assoc, ← hr, mul_assoc, ← mul_assoc (ψ t), ← map_mul]; simp
  · simpa using mem_extI (ψ := ψ) (r := r) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hx) ho

theorem extI_left (t : 𝓞 L) (hr : ∀ z, r * z = z * r) :
    lmul (ψ t) (extI ψ O r a) ≤ extI ψ O r a :=
  lmul_extI_le (fun x hx o ho => by simpa using mem_extI (ψ := ψ) (r := r) (a.mul_mem_left t hx) ho) hr

theorem extI_right (A : Ord D) {x y : D} (hx : x ∈ extI ψ A.O r a) (hy : y ∈ A.O) :
    x * y ∈ extI ψ A.O r a := by
  have : extI ψ A.O r a ≤ (extI ψ A.O r a).comap (AddMonoidHom.mulRight y) :=
    extI_le fun x hx o ho => by
      show r * (ψ x * o) * y ∈ extI ψ A.O r a
      rw [mul_assoc, mul_assoc]; exact mem_extI hx (A.mul_mem _ ho _ hy)
  exact this hx

theorem Ord.nontrivial (A : Ord D) : Nontrivial D :=
  ⟨⟨1, 0, unit_ne_zero A 1⟩⟩

/-- An element of `L` stabilizing a nonzero sublattice of `O` that meets `ψ(L)` is integral. -/
theorem isIntegral_of_stab (A : Ord D) {I : AddSubgroup D} (hI : I ≤ A.O) {z : L} (hz : z ≠ 0)
    (hzI : ψ z ∈ I) {x : L} (hx : lmul (ψ x) I ≤ I) : IsIntegral ℤ x := by
  have := A.nontrivial
  let N : Submodule ℤ L := (I.comap ψ.toAddMonoidHom).toIntSubmodule
  have : Module.Finite ℤ A.O := Module.Finite.equiv A.e.toIntLinearEquiv
  let f : N →ₗ[ℤ] A.O :=
    (AddMonoidHom.mk' (fun n : N => (⟨ψ n, hI n.2⟩ : A.O)) fun _ _ => Subtype.ext (map_add ψ _ _)).toIntLinearMap
  have hfin : Module.Finite ℤ N :=
    Module.Finite.of_injective f fun m n h => Subtype.ext (ψ.injective (congrArg Subtype.val h))
  refine isIntegral_of_smul_mem_submodule N ?_ (Module.Finite.iff_fg.1 hfin) x fun n hn => ?_
  · rintro h
    have : z ∈ N := hzI
    rw [h] at this
    exact hz this
  · show ψ (x * n) ∈ I
    rw [map_mul]; exact hx (mul_mem_lmul hn)

/-- An ideal of `𝓞 L` is recovered from its extension. -/
theorem le_of_extI_le (A : Ord D) (h1 : extI ψ A.O r ⊤ ≤ A.O) (hr : ∀ z, r * z = z * r)
    {z : L} (hz : z ≠ 0) (hzr : ψ z = r) (hb : b ≠ ⊥)
    (h : extI ψ A.O r a ≤ extI ψ A.O r b) : a ≤ b := by
  let b' : (Ideal (𝓞 L))⁰ := ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩
  obtain ⟨c, hc⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 b')⁻¹
  obtain ⟨t, ht, hbt⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := b') (J := c)).1 (by rw [hc, inv_inv])
  change b * c = _ at hbt
  have hc0 : (c : Ideal (𝓞 L)) ≠ 0 := nonZeroDivisors.coe_ne_zero c
  have ht' : (t : L) ≠ 0 := by exact_mod_cast ht
  have hrI : ψ z ∈ extI ψ A.O r ⊤ := by
    simpa [hzr] using mem_extI (ψ := ψ) (r := r) (a := ⊤) (x := 1) Submodule.mem_top A.one_mem
  have hle : a * c ≤ b * c := by
    rw [hbt, Ideal.mul_le]
    intro y hy w hw
    -- `ψ (y w) I₁ ⊆ ψ t I₁`
    have h2 : lmul (ψ ((y * w : 𝓞 L) : L)) (extI ψ A.O r ⊤) ≤ lmul (ψ t) (extI ψ A.O r ⊤) := by
      rw [← extI_span_mul t ⊤ hr, Ideal.mul_top, ← hbt]
      have h3 : lmul (ψ (y : L)) (extI ψ A.O r ⊤) ≤ extI ψ A.O r b :=
        (lmul_extI_le (fun x _ o ho => by
          simpa using mem_extI (ψ := ψ) (r := r) (a.mul_mem_right x hy) ho) hr).trans h
      have h4 : lmul (ψ (w : L)) (extI ψ A.O r b) ≤ extI ψ A.O r (b * c) :=
        lmul_extI_le (fun x hx o ho => by
          rw [mul_comm (w : L)]; simpa using mem_extI (ψ := ψ) (r := r) (Ideal.mul_mem_mul hx hw) ho) hr
      have : ψ ((y * w : 𝓞 L) : L) = ψ w * ψ y := by rw [← map_mul, mul_comm]; simp
      rw [this, ← lmul_lmul]
      exact (lmul_mono _ h3).trans h4
    have h5 : lmul (ψ (((y * w : 𝓞 L) : L) / t)) (extI ψ A.O r ⊤) ≤ extI ψ A.O r ⊤ := by
      have := lmul_mono (ψ (t : L)⁻¹) h2
      rwa [lmul_lmul, lmul_lmul, ← map_mul, ← map_mul, inv_mul_cancel₀ ht', map_one, lmul_one,
        ← div_eq_inv_mul] at this
    have hint := isIntegral_of_stab A h1 hz hrI h5
    refine Ideal.mem_span_singleton.2 ⟨⟨_, hint⟩, RingOfIntegers.ext ?_⟩
    show ((y * w : 𝓞 L) : L) = (t : L) * (((y * w : 𝓞 L) : L) / t)
    rw [mul_div_cancel₀ _ ht']
  rw [← Ideal.dvd_iff_le] at hle ⊢
  exact (mul_dvd_mul_iff_right hc0).1 hle

/-- Extensions in the same `L`-class come from ideals in the same class. -/
theorem mk0_eq_of_extI (A : Ord D) (h1 : extI ψ A.O r ⊤ ≤ A.O) (hr : ∀ z, r * z = z * r)
    {z : L} (hz : z ≠ 0) (hzr : ψ z = r) {a b : (Ideal (𝓞 L))⁰} {c : L}
    (h : extI ψ A.O r a = lmul (ψ c) (extI ψ A.O r b)) : ClassGroup.mk0 a = ClassGroup.mk0 b := by
  have := A.nontrivial
  obtain ⟨u, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) c
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  have hw' : algebraMap (𝓞 L) L w ≠ 0 := by simpa using hw0
  have ha0 : (a : Ideal (𝓞 L)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero a
  have hb0 : (b : Ideal (𝓞 L)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero b
  have h2 : extI ψ A.O r (Ideal.span {w} * a) = extI ψ A.O r (Ideal.span {u} * b) := by
    rw [extI_span_mul _ _ hr, extI_span_mul _ _ hr, h, lmul_lmul, ← map_mul]
    congr 2
    exact mul_div_cancel₀ _ hw'
  have hne : Ideal.span {w} * (a : Ideal (𝓞 L)) ≠ ⊥ :=
    mul_ne_zero (by simpa using hw0) ha0
  have hle := le_of_extI_le A h1 hr hz hzr hne h2.ge
  have hne' : Ideal.span {u} * (b : Ideal (𝓞 L)) ≠ ⊥ := by
    intro h0
    have : extI ψ A.O r (Ideal.span {w} * a) ≤ ⊥ := h2 ▸ extI_le fun x hx o _ => by
      rw [h0, Ideal.mem_bot] at hx; simp [hx]
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have := this (mem_extI hy A.one_mem)
    rw [AddSubgroup.mem_bot, mul_one, ← hzr, ← map_mul] at this
    exact mul_ne_zero hz (by exact_mod_cast hy0) ((map_eq_zero ψ).1 this)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hne'
  exact (ClassGroup.mk0_eq_mk0_iff).2
    ⟨w, u, hw0, hu0, le_antisymm (le_of_extI_le A h1 hr hz hzr hne' h2.le) hle⟩

end Ext

end CubicKernel.Layers.OR
