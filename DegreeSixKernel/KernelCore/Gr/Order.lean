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
public import DegreeSixKernel.KernelCore.Gr.Adeles
public import DegreeSixKernel.KernelCore.Gr.Completion
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Orders and their congruence subgroups
-/

set_option autoImplicit false

namespace KernelCore.Gr

open DegreeSixKernel Module

noncomputable section

variable {D : Type} [DivisionRing D] [Algebra ℚ D] {O : Submodule ℤ D} {S : Finset Place}

/-! ## The localized order -/

theorem inOS_of_mem {x : D} (hx : x ∈ O) : InOS O S x := ⟨1, suppIn_one S, by simpa using hx⟩

theorem inOS_mul (hO : IsOrder O) {x y : D} (hx : InOS O S x) (hy : InOS O S y) :
    InOS O S (x * y) := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  refine ⟨m * n, suppIn_mul hm hn, ?_⟩
  have := hO.mul_mem _ hx _ hy
  rwa [smul_mul_smul_comm, ← Nat.cast_mul] at this

theorem zsmul_mem_of_dvd {m n : ℕ} {x : D} (h : m ∣ n) (hx : (m : ℤ) • x ∈ O) :
    (n : ℤ) • x ∈ O := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, mul_comm, mul_smul]; exact O.smul_mem _ hx

theorem inOS_add {x y : D} (hx : InOS O S x) (hy : InOS O S y) : InOS O S (x + y) := by
  obtain ⟨m, hm, hx⟩ := hx
  obtain ⟨n, hn, hy⟩ := hy
  exact ⟨m * n, suppIn_mul hm hn, by
    rw [smul_add]
    exact add_mem (zsmul_mem_of_dvd (dvd_mul_right m n) hx)
      (zsmul_mem_of_dvd (dvd_mul_left n m) hy)⟩

theorem inOS_neg {x : D} (hx : InOS O S x) : InOS O S (-x) := by
  obtain ⟨m, hm, hx⟩ := hx
  exact ⟨m, hm, by rw [smul_neg]; exact neg_mem hx⟩

theorem inOS_sub {x y : D} (hx : InOS O S x) (hy : InOS O S y) : InOS O S (x - y) := by
  rw [sub_eq_add_neg]; exact inOS_add hx (inOS_neg hy)

theorem inOS_empty {x : D} : InOS O ∅ x ↔ x ∈ O :=
  ⟨fun ⟨m, hm, hx⟩ => by rwa [suppIn_empty_iff.1 hm, Nat.cast_one, one_smul] at hx, inOS_of_mem⟩

theorem inOS_mono {S' : Finset Place} (h : S ⊆ S') {x : D} (hx : InOS O S x) : InOS O S' x :=
  let ⟨m, hm, hx⟩ := hx; ⟨m, ⟨hm.1, fun v hv => h (hm.2 v hv)⟩, hx⟩

theorem arith_mono {dg : ℕ} {φ : Splitting D dg} (hO : IsOrder O) {S' : Finset Place} (h : S ⊆ S') :
    arith φ hO S ≤ arith φ hO S' := fun _ hg => ⟨inOS_mono h hg.1, inOS_mono h hg.2⟩

/-! ## A basis of an order -/

/-- A `ℤ`-basis of `O`, viewed as a `ℚ`-basis of `D`. -/
structure Frame (O : Submodule ℤ D) where
  n : ℕ
  b : Basis (Fin n) ℚ D
  mem_iff : ∀ x : D, x ∈ O ↔ ∀ i, ∃ z : ℤ, (z : ℚ) = b.repr x i

theorem nonempty_frame (hO : IsOrder O) : Nonempty (Frame O) := by
  have : O.IsFullLattice ℚ :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hO.fg, span_eq_top := hO.span }
  have := Submodule.IsLattice.free ℚ O
  have := Submodule.IsLattice.finite ℚ O
  let b := finBasis ℤ O
  refine ⟨⟨_, b.extendOfIsFullLattice ℚ, fun x => ⟨fun hx i => ⟨b.repr ⟨x, hx⟩ i, ?_⟩,
    fun h => ?_⟩⟩⟩
  · have e : ∑ i, (b.repr ⟨x, hx⟩ i : ℚ) • b.extendOfIsFullLattice ℚ i = x := by
      conv_rhs => rw [show x = O.subtype ⟨x, hx⟩ from rfl, ← b.sum_repr ⟨x, hx⟩]
      simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul, Basis.extendOfIsFullLattice_apply,
        Submodule.subtype_apply]
    have := congrFun ((b.extendOfIsFullLattice ℚ).repr_sum_self
      fun i => (b.repr ⟨x, hx⟩ i : ℚ)) i
    rw [e] at this
    exact this.symm
  · choose z hz using h
    rw [← (b.extendOfIsFullLattice ℚ).sum_repr x]
    refine sum_mem fun i _ => ?_
    rw [← hz, Int.cast_smul_eq_zsmul, Basis.extendOfIsFullLattice_apply]
    exact O.smul_mem _ (b i).2

/-- A fixed basis of `O`. -/
def frame (hO : IsOrder O) : Frame O := (nonempty_frame hO).some

namespace Frame

variable (F : Frame O)

theorem b_mem (i : Fin F.n) : F.b i ∈ O :=
  (F.mem_iff _).2 fun j => ⟨if i = j then 1 else 0, by simp [Finsupp.single_apply]⟩

theorem exists_int_of_den {q : ℚ} {m : ℕ} (h : q.den ∣ m) : ∃ z : ℤ, (z : ℚ) = m * q := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  push_cast
  rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]

theorem zsmul_mem_iff (m : ℕ) (x : D) :
    (m : ℤ) • x ∈ O ↔ ∀ i, (F.b.repr x i).den ∣ m := by
  rw [F.mem_iff]
  refine forall_congr' fun i => ?_
  rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast]
  refine ⟨fun ⟨z, hz⟩ => ?_, exists_int_of_den⟩
  rcases eq_or_ne m 0 with rfl | hm
  · exact dvd_zero _
  have : F.b.repr x i = Rat.divInt z m := by
    rw [Rat.divInt_eq_div, hz]; push_cast; field_simp
  rw [this]; exact_mod_cast Rat.den_dvd z m

theorem inOS_iff (x : D) : InOS O S x ↔ ∀ i, SuppIn S (F.b.repr x i).den := by
  refine ⟨fun ⟨m, hm, hx⟩ i => suppIn_of_dvd hm ((F.zsmul_mem_iff m x).1 hx i), fun h => ?_⟩
  exact ⟨_, suppIn_prod _ _ fun i _ => h i,
    (F.zsmul_mem_iff _ x).2 fun i => Finset.dvd_prod_of_mem (fun i => (F.b.repr x i).den)
      (Finset.mem_univ i)⟩

theorem exists_zsmul_mem (F : Frame O) (x : D) : ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • x ∈ O :=
  ⟨(∏ i, (F.b.repr x i).den), Finset.prod_ne_zero_iff.2 fun i _ => (F.b.repr x i).den_nz,
    (F.zsmul_mem_iff _ x).2 fun i => Finset.dvd_prod_of_mem (fun i => (F.b.repr x i).den)
      (Finset.mem_univ i)⟩

end Frame

/-! ## Congruence subgroups -/

/-- `x ∈ n O_S`. -/
def InNOS (O : Submodule ℤ D) (S : Finset Place) (n : ℕ) (x : D) : Prop :=
  ∃ y, InOS O S y ∧ x = (n : ℤ) • y

theorem InNOS.zero (n : ℕ) : InNOS O S n 0 :=
  ⟨0, inOS_of_mem O.zero_mem, by simp⟩

theorem InNOS.add {n : ℕ} {x y : D} (hx : InNOS O S n x) (hy : InNOS O S n y) :
    InNOS O S n (x + y) := by
  obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨x + y, inOS_add hx hy, (smul_add _ _ _).symm⟩

theorem InNOS.neg {n : ℕ} {x : D} (hx : InNOS O S n x) : InNOS O S n (-x) := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨-x, inOS_neg hx, (smul_neg _ _).symm⟩

theorem InNOS.mul_left (hO : IsOrder O) {n : ℕ} {x y : D} (hx : InOS O S x)
    (hy : InNOS O S n y) : InNOS O S n (x * y) := by
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨x * y, inOS_mul hO hx hy, mul_smul_comm _ _ _⟩

theorem InNOS.mul_right (hO : IsOrder O) {n : ℕ} {x y : D} (hx : InNOS O S n x)
    (hy : InOS O S y) : InNOS O S n (x * y) := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨x * y, inOS_mul hO hx hy, smul_mul_assoc _ _ _⟩

theorem InNOS.of_dvd {m n : ℕ} {x : D} (h : m ∣ n) (hx : InNOS O S n x) : InNOS O S m x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨x, ⟨l, hl, hx⟩, rfl⟩ := hx
  refine ⟨(k : ℤ) • x, ⟨l, hl, ?_⟩, by rw [Nat.cast_mul, mul_smul]⟩
  rw [smul_comm]; exact O.smul_mem _ hx

theorem InNOS.inOS {n : ℕ} {x : D} (hx : InNOS O S n x) : InOS O S x := by
  obtain ⟨y, hy, e⟩ := hx.of_dvd (one_dvd n)
  rwa [e, Nat.cast_one, one_smul]

theorem inNOS_one {x : D} : InNOS O S 1 x ↔ InOS O S x :=
  ⟨InNOS.inOS, fun h => ⟨x, h, by simp⟩⟩

@[simp] theorem val_one' {dg : ℕ} {φ : Splitting D dg} : val (1 : G φ) = 1 := rfl
@[simp] theorem val_mul' {dg : ℕ} {φ : Splitting D dg} (g h : G φ) : val (g * h) = val g * val h := rfl
@[simp] theorem val_mul_inv {dg : ℕ} {φ : Splitting D dg} (g : G φ) : val g * val g⁻¹ = 1 :=
  (g : Dˣ).mul_inv
@[simp] theorem val_inv_mul {dg : ℕ} {φ : Splitting D dg} (g : G φ) : val g⁻¹ * val g = 1 :=
  (g : Dˣ).inv_mul

theorem mem_arith {dg : ℕ} {φ : Splitting D dg} {hO : IsOrder O} {g : G φ} :
    g ∈ arith φ hO S ↔ InOS O S (val g) ∧ InOS O S (val g⁻¹) := Iff.rfl

/-- The principal congruence subgroup of level `n` in `Γ_S`. -/
def cong {dg : ℕ} (φ : Splitting D dg) (hO : IsOrder O) (S : Finset Place) (n : ℕ) : Subgroup (arith φ hO S) where
  carrier := {g | InNOS O S n (val (g : G φ) - 1)}
  one_mem' := by simpa using InNOS.zero (O := O) (S := S) n
  mul_mem' {g h} hg hh := by
    have := (InNOS.mul_right hO hg h.2.1).add hh
    change InNOS O S n (val (g : G φ) * val (h : G φ) - 1)
    rwa [sub_mul, one_mul, sub_add_sub_cancel] at this
  inv_mem' {g} hg := by
    have := (InNOS.mul_left hO g.2.2 hg).neg
    change InNOS O S n (val (g : G φ)⁻¹ - 1)
    rwa [mul_sub, val_inv_mul, mul_one, neg_sub] at this

variable {dg : ℕ} {φ : Splitting D dg} {hO : IsOrder O}

theorem mem_cong {n : ℕ} {g : arith φ hO S} :
    g ∈ cong φ hO S n ↔ InNOS O S n (val (g : G φ) - 1) := Iff.rfl

theorem cong_le_of_dvd {m n : ℕ} (h : m ∣ n) : cong φ hO S n ≤ cong φ hO S m :=
  fun _ hg => InNOS.of_dvd h hg

end

end KernelCore.Gr
end
