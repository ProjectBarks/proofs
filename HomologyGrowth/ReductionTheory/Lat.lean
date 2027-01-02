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

public import HomologyGrowth.ReductionTheory.Quad

@[expose] public section

/-!
# Lattices in `ℚⁿ` and clamping
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


namespace ReductionTheory

open Matrix Module

noncomputable section

abbrev VQ (n : ℕ) := Fin n → ℚ
abbrev MQ (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev GQ (n : ℕ) := GL (Fin n) ℚ
abbrev Lat (n : ℕ) := Submodule ℤ (VQ n)

variable {n : ℕ}

/-! ### Casts -/

def zq (z : Fin n → ℤ) : VQ n := fun i => z i
def qr (x : VQ n) : VR n := fun i => x i
def mr (M : MQ n) : MR n := (Rat.castHom ℝ).mapMatrix M
def mz (M : Matrix (Fin n) (Fin n) ℤ) : MQ n := (Int.castRingHom ℚ).mapMatrix M

@[simp] theorem mr_mul (M N : MQ n) : mr (M * N) = mr M * mr N := map_mul _ _ _
@[simp] theorem mr_one : mr (1 : MQ n) = 1 := map_one _
@[simp] theorem mr_t (M : MQ n) : mr Mᵀ = (mr M)ᵀ := rfl
@[simp] theorem mr_apply (M : MQ n) (i j : Fin n) : mr M i j = M i j := rfl
@[simp] theorem mz_mul (M N : Matrix (Fin n) (Fin n) ℤ) : mz (M * N) = mz M * mz N :=
  map_mul _ _ _
@[simp] theorem mz_one : mz (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := map_one _
@[simp] theorem mz_apply (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : mz M i j = M i j := rfl
@[simp] theorem qr_apply (x : VQ n) (i : Fin n) : qr x i = x i := rfl
@[simp] theorem zq_apply (x : Fin n → ℤ) (i : Fin n) : zq x i = x i := rfl
@[simp] theorem qr_zq (z : Fin n → ℤ) : qr (zq z) = zr z := by ext i; simp [zr]

theorem qr_mulVec (M : MQ n) (x : VQ n) : qr (M *ᵥ x) = mr M *ᵥ qr x := by
  ext i; simp [mulVec, dotProduct]

theorem zq_mulVec (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : zq (M *ᵥ x) = mz M *ᵥ zq x := by
  ext i; simp [mulVec, dotProduct]

theorem bil_mr (M : MQ n) (x y : VQ n) : bil (mr M) (qr x) (qr y) = bil M x y := by
  rw [bil, ← qr_mulVec]; simp [bil, dotProduct]

theorem det_mr (M : MQ n) : (mr M).det = M.det := ((Rat.castHom ℝ).map_det M).symm
theorem det_mz (M : Matrix (Fin n) (Fin n) ℤ) : (mz M).det = M.det :=
  ((Int.castRingHom ℚ).map_det M).symm

theorem bil_mul' (M P Q : MQ n) (x y : VQ n) : bil (Pᵀ * M * Q) x y = bil M (P *ᵥ x) (Q *ᵥ y) := by
  simp only [bil, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose]

theorem bil_single' (M : MQ n) (i j : Fin n) : bil M (Pi.single i 1) (Pi.single j 1) = M i j := by
  simp [bil]

theorem ext_bil {M N : MQ n} (h : ∀ x y, bil M x y = bil N x y) : M = N := by
  ext i j; rw [← bil_single' M, ← bil_single' N, h]

theorem ext_mulVec {M N : MQ n} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  toLin'.injective (LinearMap.ext h)

theorem bil_comm {M : MQ n} (h : Mᵀ = M) (x y : VQ n) : bil M x y = bil M y x := by
  rw [bil, bil, dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

/-! ### Invertible matrices -/

/-- The matrix of `g`. -/
abbrev gm (g : GQ n) : MQ n := g.val
/-- The inverse matrix of `g`. -/
abbrev gi (g : GQ n) : MQ n := g.inv

@[simp] theorem gm_gi (g : GQ n) : gm g * gi g = 1 := g.val_inv
@[simp] theorem gi_gm (g : GQ n) : gi g * gm g = 1 := g.inv_val
@[simp] theorem gm_gi_v (g : GQ n) (x : VQ n) : gm g *ᵥ gi g *ᵥ x = x := by
  rw [mulVec_mulVec, gm_gi, one_mulVec]
@[simp] theorem gi_gm_v (g : GQ n) (x : VQ n) : gi g *ᵥ gm g *ᵥ x = x := by
  rw [mulVec_mulVec, gi_gm, one_mulVec]
@[simp] theorem gm_mul (g h : GQ n) : gm (g * h) = gm g * gm h := rfl
@[simp] theorem gm_one : gm (1 : GQ n) = 1 := rfl
@[simp] theorem gm_inv (g : GQ n) : gm g⁻¹ = gi g := rfl
@[simp] theorem gi_inv (g : GQ n) : gi g⁻¹ = gm g := rfl
@[simp] theorem gi_mul (g h : GQ n) : gi (g * h) = gi h * gi g := rfl
@[simp] theorem gi_one : gi (1 : GQ n) = 1 := rfl

def mkG (A B : MQ n) (h : A * B = 1) : GQ n := ⟨A, B, h, mul_eq_one_comm.1 h⟩

theorem det_gm (g : GQ n) : (gm g).det ≠ 0 := fun h => by
  have := congrArg det (gm_gi g); rw [det_mul, h, zero_mul, det_one] at this; exact zero_ne_one this

def ofDet (A : MQ n) (h : A.det ≠ 0) : GQ n :=
  mkG A A⁻¹ (mul_nonsing_inv A (isUnit_iff_ne_zero.2 h))

@[simp] theorem gm_ofDet (A : MQ n) (h : A.det ≠ 0) : gm (ofDet A h) = A := rfl

/-- The real frame of `g`. -/
def fr (g : GQ n) : Fr n := ⟨mr (gm g), mr (gi g), by rw [← mr_mul, gm_gi, mr_one],
  by rw [← mr_mul, gi_gm, mr_one]⟩

/-! ### Integral vectors -/

/-- `q` is an integer. -/
def IsI (q : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = q

theorem isI_int (z : ℤ) : IsI z := ⟨z, rfl⟩
theorem isI_zero : IsI 0 := ⟨0, by simp⟩
theorem isI_one : IsI 1 := ⟨1, by simp⟩
theorem IsI.add {a b : ℚ} : IsI a → IsI b → IsI (a + b) :=
  fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by simp [hx, hy]⟩
theorem IsI.neg {a : ℚ} : IsI a → IsI (-a) := fun ⟨x, hx⟩ => ⟨-x, by simp [hx]⟩
theorem IsI.sub {a b : ℚ} (ha : IsI a) (hb : IsI b) : IsI (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg
theorem IsI.mul {a b : ℚ} : IsI a → IsI b → IsI (a * b) :=
  fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x * y, by simp [hx, hy]⟩
theorem IsI.zsmul {a : ℚ} (k : ℤ) (ha : IsI a) : IsI (k • a) := by
  rw [zsmul_eq_mul]; exact (isI_int k).mul ha
theorem isI_sum {ι : Type} (s : Finset ι) {f : ι → ℚ} (h : ∀ i ∈ s, IsI (f i)) :
    IsI (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsI (fun _ _ => IsI.add) isI_zero h

/-- The standard lattice `ℤⁿ`. -/
def L0 : Lat n where
  carrier := {x | ∀ i, IsI (x i)}
  add_mem' ha hb i := (ha i).add (hb i)
  zero_mem' _ := isI_zero
  smul_mem' k _ ha i := (ha i).zsmul k

theorem mem_L0 {x : VQ n} : x ∈ L0 ↔ ∀ i, IsI (x i) := Iff.rfl

theorem zq_mem (z : Fin n → ℤ) : zq z ∈ L0 := fun i => isI_int _

theorem exists_zq {x : VQ n} (h : x ∈ L0) : ∃ z, zq z = x := by
  choose z hz using mem_L0.1 h; exact ⟨z, funext hz⟩

theorem single_mem (i : Fin n) : (Pi.single i 1 : VQ n) ∈ L0 := fun j => by
  by_cases h : j = i
  · subst h; simpa using isI_one
  · simpa [h] using isI_zero

theorem eq_sum_single (x : VQ n) : x = ∑ i, x i • (Pi.single i 1 : VQ n) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

theorem L0_le {L : Lat n} (h : ∀ i, (Pi.single i 1 : VQ n) ∈ L) : L0 ≤ L := by
  intro x hx
  rw [eq_sum_single x]
  refine L.sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hx i
  rw [← hz, Int.cast_smul_eq_zsmul]; exact L.smul_mem z (h i)

theorem exists_mz {M : MQ n} (h : ∀ i j, IsI (M i j)) : ∃ Z, mz Z = M := by
  choose Z hZ using h; exact ⟨Matrix.of Z, Matrix.ext hZ⟩

theorem col_eq (M : MQ n) (j : Fin n) : M *ᵥ Pi.single j 1 = fun i => M i j := by
  ext i; simp

theorem isI_of_maps {M : MQ n} (h : ∀ x ∈ L0, M *ᵥ x ∈ L0) (i j : Fin n) : IsI (M i j) := by
  have := h _ (single_mem j) i; rwa [col_eq] at this

theorem maps_of_isI {M : MQ n} (h : ∀ i j, IsI (M i j)) {x : VQ n} (hx : x ∈ L0) :
    M *ᵥ x ∈ L0 := fun i => show IsI (∑ j, M i j * x j) from isI_sum _ fun j _ => (h i j).mul (hx j)

theorem isI_dot {x y : VQ n} (hx : x ∈ L0) (hy : y ∈ L0) : IsI (x ⬝ᵥ y) :=
  isI_sum _ fun i _ => (hx i).mul (hy i)

theorem mem_L0_of_dot {x : VQ n} (h : ∀ y ∈ L0, IsI (x ⬝ᵥ y)) : x ∈ L0 := fun i => by
  simpa using h _ (single_mem i)

theorem isI_det {M : MQ n} (h : ∀ i j, IsI (M i j)) : IsI M.det := by
  obtain ⟨Z, rfl⟩ := exists_mz h; exact ⟨Z.det, (det_mz Z).symm⟩

/-- `det M • M⁻¹` is integral for integral `M`. -/
theorem isI_adj {M N : MQ n} (h : ∀ i j, IsI (M i j)) (hN : M * N = 1) (i j : Fin n) :
    IsI (M.det * N i j) := by
  obtain ⟨Z, rfl⟩ := exists_mz h
  have e : mz Z.adjugate * mz Z = (mz Z).det • (1 : MQ n) := by
    have : mz Z.adjugate = (mz Z).adjugate := (Int.castRingHom ℚ).map_adjugate Z
    rw [this, adjugate_mul]
  have : mz Z.adjugate = (mz Z).det • N := by
    rw [← mul_one (mz Z.adjugate), ← hN, ← mul_assoc, e, Matrix.smul_mul, one_mul]
  exact ⟨Z.adjugate i j, congrFun (congrFun this i) j⟩

/-! ### Images of lattices -/

def lin (M : MQ n) : VQ n →ₗ[ℤ] VQ n := (toLin' M).restrictScalars ℤ

/-- The image `g L`. -/
def im (g : GQ n) (L : Lat n) : Lat n := L.comap (lin (gi g))

@[simp] theorem mem_im {g : GQ n} {L : Lat n} {x : VQ n} : x ∈ im g L ↔ gi g *ᵥ x ∈ L := Iff.rfl

theorem im_mul (g h : GQ n) (L : Lat n) : im (g * h) L = im g (im h L) := by
  ext x; simp [mulVec_mulVec]

@[simp] theorem im_one (L : Lat n) : im 1 L = L := by ext x; simp

theorem im_le {g : GQ n} {L L' : Lat n} (h : L ≤ L') : im g L ≤ im g L' := fun _ hx => h hx

theorem im_sup (g : GQ n) (L L' : Lat n) : im g (L ⊔ L') = im g L ⊔ im g L' := by
  ext x
  simp only [mem_im, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨gm g *ᵥ a, by simpa using ha, gm g *ᵥ b, by simpa using hb, by
      rw [← mulVec_add, e, gm_gi_v]⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, ha, _, hb, (mulVec_add _ _ _).symm⟩

theorem im_inf (g : GQ n) (L L' : Lat n) : im g (L ⊓ L') = im g L ⊓ im g L' := rfl

theorem im_comm {g h : GQ n} (e : gm g * gm h = gm h * gm g) (L : Lat n) :
    im g (im h L) = im h (im g L) := by
  rw [← im_mul, ← im_mul, show g * h = h * g from Units.ext e]

theorem im_im_inv (g : GQ n) (L : Lat n) : im g (im g⁻¹ L) = L := by rw [← im_mul]; simp
theorem im_inv_im (g : GQ n) (L : Lat n) : im g⁻¹ (im g L) = L := by rw [← im_mul]; simp

/-- Every lattice sandwiched between two images of `L0` has a basis. -/
theorem exists_basis {L : Lat n} (g h : GQ n) (hg : im g L0 ≤ L) (hh : L ≤ im h L0) :
    ∃ P : GQ n, im P L0 = L := by
  have h0 : (L0 : Lat n).FG := by
    have : (L0 : Lat n) = Submodule.span ℤ (Set.range fun i => (Pi.single i 1 : VQ n)) :=
      le_antisymm (L0_le fun i => Submodule.subset_span ⟨i, rfl⟩)
        (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact single_mem i))
    rw [this]; exact Submodule.fg_span (Set.finite_range _)
  have hmap : ∀ g : GQ n, im g L0 = L0.map (lin (gm g)) := fun g => by
    ext x; exact ⟨fun hx => ⟨_, hx, gm_gi_v g x⟩, by rintro ⟨y, hy, rfl⟩; simpa [lin] using hy⟩
  have hfg : L.FG := (hmap h ▸ h0.map _ : (im h L0).FG).of_le hh
  have : Submodule.IsFullLattice ℚ L :=
    { Submodule.IsLattice.of_fg ℚ hfg with
      span_eq_top := by
        rw [eq_top_iff]
        intro x _
        have : x = gm g *ᵥ gi g *ᵥ x := (gm_gi_v g x).symm
        rw [this, eq_sum_single (gi g *ᵥ x), mulVec_sum]
        refine sum_mem fun i _ => ?_
        rw [mulVec_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span (hg ?_))
        rw [mem_im, gi_gm_v]; exact single_mem i }

  have := Submodule.IsLattice.free ℚ L
  have := Submodule.IsLattice.finite ℚ L
  let b := Module.finBasisOfFinrankEq ℤ L (n := n) (by
    rw [Submodule.IsFullLattice.finrank_eq ℚ L]; simp)
  let b' := b.extendOfIsFullLattice ℚ
  let e : VQ n ≃ₗ[ℚ] VQ n := b'.equivFun.symm
  let P : GQ n := mkG (LinearMap.toMatrix' e.toLinearMap) (LinearMap.toMatrix' e.symm.toLinearMap)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  refine ⟨P, ?_⟩
  have hP : ∀ x, gm P *ᵥ x = ∑ i, x i • (b i : VQ n) := fun x => by
    change LinearMap.toMatrix' _ *ᵥ x = _
    rw [LinearMap.toMatrix'_mulVec]
    simp [e, b', Basis.equivFun_symm_apply]
  ext x
  rw [hmap, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change gm P *ᵥ y ∈ L
    rw [hP]
    refine L.sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := hy i
    rw [← hz, Int.cast_smul_eq_zsmul]; exact L.smul_mem z (b i).2
  · intro hx
    refine ⟨zq (b.repr ⟨x, hx⟩), zq_mem _, ?_⟩
    change gm P *ᵥ _ = x
    rw [hP]
    have := congrArg L.subtype (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    simp only [zq_apply, Int.cast_smul_eq_zsmul]
    exact this


end

end ReductionTheory
