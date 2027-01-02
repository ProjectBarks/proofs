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

public import HomologyGrowth.Shared.LSys
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice

@[expose] public section

/-!
# Duality of `ℤ`-lattices for a rational symmetric form
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField Module
open ReductionTheory (IsI isI_int isI_zero isI_sum)

namespace Shared

noncomputable section

theorem isI_iff {q : ℚ} : IsI q ↔ q ∈ (1 : Submodule ℤ ℚ) := by
  rw [Submodule.mem_one]; rfl

theorem isI_den (q : ℚ) : IsI (q.den * q) := ⟨q.num, by rw [Rat.den_mul_eq_num]⟩

theorem IsI.nat_mul {q : ℚ} (h : IsI q) (n : ℕ) : IsI (n * q) :=
  ReductionTheory.IsI.mul ⟨n, by simp⟩ h

theorem exists_common_nat {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)
    (hmono : ∀ i n k, P i n → P i (k * n)) (h : ∀ i ∈ s, ∃ n, n ≠ 0 ∧ P i n) :
    ∃ n, n ≠ 0 ∧ ∀ i ∈ s, P i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s _ ih =>
    obtain ⟨n, hn, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨m, hm, ha⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨n * m, mul_ne_zero hn hm, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ ha
    · rw [mul_comm]; exact hmono _ _ _ (hs i hi)

theorem IsI.nat_mul_mono {q : ℚ} {n : ℕ} (k : ℕ) (h : IsI (n * q)) : IsI ((k * n : ℕ) * q) := by
  rw [Nat.cast_mul, mul_assoc]; exact IsI.nat_mul h k

section Q

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A symmetric biadditive rational form as a bilinear form. -/
def mkB (b : V → V → ℚ) (hadd : ∀ x x' y, b (x + x') y = b x y + b x' y)
    (hcomm : ∀ x y, b x y = b y x) : LinearMap.BilinForm ℚ V :=
  have hs : ∀ (c : ℚ) x y, b (c • x) y = c • b x y := fun c x y =>
    map_rat_smul (AddMonoidHom.mk' (fun x => b x y) fun x x' => hadd x x' y) c x
  LinearMap.mk₂ ℚ b hadd hs (fun x y y' => by rw [hcomm, hadd, hcomm y, hcomm y'])
    (fun c x y => by rw [hcomm, hs, hcomm])

variable (b : LinearMap.BilinForm ℚ V)

theorem mem_zd {A : Submodule ℤ V} {x : V} : x ∈ b.dualSubmodule A ↔ ∀ y ∈ A, IsI (b x y) :=
  forall₂_congr fun _ _ => isI_iff.symm

theorem full_of_nsmul {A : Submodule ℤ V} (hA : A.FG) (h : ∀ x, ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ A) :
    A.IsFullLattice ℚ :=
  { Submodule.IsLattice.of_fg ℚ hA with
    span_eq_top := eq_top_iff.2 fun x _ => by
      obtain ⟨n, hn, hx⟩ := h x
      have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
      rw [← Nat.cast_smul_eq_nsmul ℚ] at hx
      exact (Submodule.smul_mem_iff _ this).1 (Submodule.subset_span hx) }

theorem exists_nsmul_full (A : Submodule ℤ V) [A.IsFullLattice ℚ] {B : Submodule ℤ V} (hB : B.FG) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ B, n • x ∈ A := by
  obtain ⟨r, hr, h⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem ℚ A
    Submodule.IsFullLattice.span_eq_top hB
  refine ⟨r.natAbs, Int.natAbs_ne_zero.2 hr, fun x hx => ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq r with e | e
  · rw [← e]; exact h x hx
  · rw [show (r.natAbs : ℤ) = -r by omega, neg_smul]; exact A.neg_mem (h x hx)

variable {b} (hc : ∀ x y, b x y = b y x) (hb : b.Nondegenerate)
include hc hb

theorem zd_zd (A : Submodule ℤ V) [A.IsFullLattice ℚ] : b.dualSubmodule (b.dualSubmodule A) = A := by
  have := Submodule.IsLattice.free ℚ A
  have e : b.flip = b := LinearMap.ext₂ fun x y => hc y x
  have := b.dualSubmodule_dualSubmodule_flip hb A
  rwa [e] at this

omit hc in
theorem full_zd (A : Submodule ℤ V) [A.IsFullLattice ℚ] : (b.dualSubmodule A).IsFullLattice ℚ := by
  have := Submodule.IsLattice.free ℚ A
  have := Submodule.IsLattice.finite ℚ A
  classical
  rw [← (Module.Free.chooseBasis ℤ A).span_range_extendOfIsFullLattice (K := ℚ),
    b.dualSubmodule_span_of_basis hb]
  exact Submodule.isFullLattice_span (Set.finite_range _) (Basis.span_eq _)

theorem zd_inf (A B : Submodule ℤ V) [A.IsFullLattice ℚ] [B.IsFullLattice ℚ] :
    b.dualSubmodule (A ⊓ B) = b.dualSubmodule A ⊔ b.dualSubmodule B := by
  have := full_zd hb A
  have := full_zd hb B
  have e : b.dualSubmodule (b.dualSubmodule A ⊔ b.dualSubmodule B) = A ⊓ B := by
    conv_rhs => rw [← zd_zd hc hb A, ← zd_zd hc hb B]
    refine le_antisymm (le_inf (b.dualSubmodule_anti le_sup_left) (b.dualSubmodule_anti le_sup_right)) ?_
    rintro x ⟨h1, h2⟩ y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]; exact add_mem (h1 u hu) (h2 v hv)
  rw [← e, zd_zd hc hb]

end Q

section F

variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem full_z {o : Submodule (𝓞 F) V} (hfg : o.FG) (hsp : Submodule.span F (o : Set V) = ⊤) :
    (o.restrictScalars ℤ).IsFullLattice ℚ :=
  full_of_nsmul (hfg.restrictScalars (R := ℤ)) (exists_nsmul_mem hsp)

/-- A multiple of a rational form that is integral on a lattice. -/
theorem exists_scale (b : LinearMap.BilinForm ℚ V) {o : Submodule ℤ V} (ho : o.FG) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ x ∈ o, ∀ y ∈ o, IsI (c * b x y) := by
  classical
  obtain ⟨s, rfl⟩ := ho
  obtain ⟨c, hc, h⟩ := exists_common_nat (s ×ˢ s) (fun q n => IsI (n * b q.1 q.2))
    (fun _ _ k => IsI.nat_mul_mono k) fun q _ => ⟨_, (b q.1 q.2).den_ne_zero, isI_den _⟩
  refine ⟨c, hc, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
    | zero => simpa using isI_zero
    | add y y' _ _ h1 h2 => rw [map_add, mul_add]; exact h1.add h2
    | smul k y _ h1 => rw [map_zsmul, zsmul_eq_mul, mul_left_comm]; simpa using h1.zsmul k
  | zero => intro y _; simpa using isI_zero
  | add x x' _ _ h1 h2 => intro y hy; rw [map_add, LinearMap.add_apply, mul_add]; exact (h1 y hy).add (h2 y hy)
  | smul k x _ h1 =>
    intro y hy; rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, mul_left_comm]
    simpa using (h1 y hy).zsmul k

theorem nondeg_of_symm {b : LinearMap.BilinForm ℚ V} (hc : ∀ x y, b x y = b y x)
    (h : ∀ x, (∀ y, b x y = 0) → x = 0) : b.Nondegenerate :=
  ⟨h, fun y hy => h y fun x => (hc y x).trans (hy x)⟩

/-- Construction of a system of lattices with duality for intersections. -/
theorem exists_lsys (b : LinearMap.BilinForm ℚ V) (hc : ∀ x y, b x y = b y x)
    (hnd : ∀ x, (∀ y, b x y = 0) → x = 0) (hsm : ∀ (a : F) x y, b (a • x) y = b x (a • y))
    {o : Submodule (𝓞 F) V} (hfg : o.FG) (hsp : Submodule.span F (o : Set V) = ⊤)
    {π : 𝓞 F} (hπ : π ≠ 0) (op : Set (V →+ V)) (hop : ∀ f ∈ op, ∀ (a : F) x, f (a • x) = a • f x)
    (hop' : ∀ f ∈ op, ∀ x ∈ o, f x ∈ o) :
    ∃ (D : LSys F V) (c : ℕ), D.o = o ∧ D.π = π ∧ D.op = op ∧ c ≠ 0 ∧ D.N ≠ 0 ∧
      (∀ x y, D.b x y = c * b x y) ∧
      ∀ A B, D.Cm A → D.Cm B → D.d (A ⊓ B) = D.d A ⊔ D.d B := by
  have := full_z hfg hsp
  obtain ⟨c, hc0, hint⟩ := exists_scale b (hfg.restrictScalars (R := ℤ))
  let b' : LinearMap.BilinForm ℚ V := (c : ℚ) • b
  have hb' : ∀ x y, b' x y = c * b x y := fun _ _ => rfl
  have hc' : ∀ x y, b' x y = b' y x := fun x y => by rw [hb', hb', hc]
  have hc0' : (c : ℚ) ≠ 0 := by exact_mod_cast hc0
  have hnd' := nondeg_of_symm hc' fun x hx => hnd x fun y =>
    (mul_eq_zero.1 ((hb' x y).symm.trans (hx y))).resolve_left hc0'
  have := full_zd hnd' (o.restrictScalars ℤ)
  obtain ⟨N, hN, hidx⟩ := exists_nsmul_full (o.restrictScalars ℤ)
    (Submodule.IsLattice.fg ℚ (b'.dualSubmodule (o.restrictScalars ℤ)))
  let D : LSys F V :=
    { o := o, fg := hfg, b := fun x y => b' x y, b_add := fun _ _ _ => by simp
      b_comm := hc', b_smul := fun a x y => by rw [hb', hb', hsm], π := π, π0 := hπ, N := N
      int := hint, idx := fun x hx => hidx x ((mem_zd b').2 hx), op := op, op_smul := hop
      op_o := hop' }
  have hd : ∀ A, (D.d A).restrictScalars ℤ = b'.dualSubmodule (A.restrictScalars ℤ) := fun A => by
    ext x; exact (mem_zd b' (A := A.restrictScalars ℤ) (x := x)).symm
  have hfull : ∀ A, D.Cm A → (A.restrictScalars ℤ).IsFullLattice ℚ := fun A hA => by
    obtain ⟨M, hM, h1, h2⟩ := hA.nat
    exact Submodule.IsFullLattice.of_nsmul_mem_of_nsmul_mem (N := o.restrictScalars ℤ) hM h1 h2
  refine ⟨D, c, rfl, rfl, rfl, hc0, hN, hb', fun A B hA hB => ?_⟩
  have := hfull A hA
  have := hfull B hB
  apply Submodule.restrictScalars_injective ℤ
  rw [hd, Submodule.restrictScalars_inf, zd_inf hc' hnd', ← hd, ← hd]
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]

end F

end

end Shared
