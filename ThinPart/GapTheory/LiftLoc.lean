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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Local bases of lattices and normalizers of their endomorphism rings

`InPow`, `AgreeAt` and `EndAt` have the same shape as the notions of the same names in
`ThinPart.Shared.Core` and `ThinPart.Shared.Approx`. A lattice `M` in `E ^ n` has a basis at every
prime `v`. A matrix normalizing `End M` at `v` is a scalar multiple of an automorphism of `M`
at `v`, and an automorphism of determinant one acting trivially by conjugation modulo `v` is
a root of unity modulo `v`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lift

open NumberField IsDedekindDomain Finset Matrix Module
open scoped Pointwise

noncomputable section

abbrev Mt (n : ℕ) (K : Type) : Type := Matrix (Fin n) (Fin n) K

abbrev Pl (E : Type) [Field E] [NumberField E] : Type := HeightOneSpectrum (𝓞 E)

/-- Conjugation. -/
def cj {K : Type} [Field K] {n : ℕ} (u : (Mt n K)ˣ) (X : Mt n K) : Mt n K :=
  u * X * (u⁻¹ : (Mt n K)ˣ)

section Cj

variable {K : Type} [Field K] {n : ℕ} (u w : (Mt n K)ˣ) (X Y : Mt n K)

theorem cj_mul : cj (u * w) X = cj u (cj w X) := by simp [cj, mul_assoc]

theorem cj_one : cj (1 : (Mt n K)ˣ) X = X := by simp [cj]

theorem cj_inv_cj : cj u⁻¹ (cj u X) = X := by rw [← cj_mul, inv_mul_cancel, cj_one]

theorem cj_cj_inv : cj u (cj u⁻¹ X) = X := by rw [← cj_mul, mul_inv_cancel, cj_one]

theorem cj_add : cj u (X + Y) = cj u X + cj u Y := by simp [cj, mul_add, add_mul]

theorem cj_smul (c : K) : cj u (c • X) = c • cj u X := by simp [cj]

theorem cj_prod : cj u (X * Y) = cj u X * cj u Y := by simp [cj, mul_assoc]

theorem cj_unit : cj u 1 = 1 := by simp [cj]

theorem mul_single_mul (A B : Mt n K) (a b c d : Fin n) :
    (A * Matrix.single b c (1 : K) * B : Mt n K) a d = A a b * B c d := by
  simp [Matrix.mul_apply, single_apply, ite_and]

end Cj

variable {E : Type} [Field E] [NumberField E]

/-! ### Localization -/

/-- A full lattice. -/
def IsLat {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) : Prop :=
  L.FG ∧ Submodule.span E (L : Set (Fin n → E)) = ⊤

/-- `y` lies in `v ^ j L` after localization at `v`. -/
def InPow {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (v : Pl E) (j : ℕ) (y : Fin n → E) : Prop :=
  ∃ d : 𝓞 E, d ∉ v.asIdeal ∧ d • y ∈ (v.asIdeal ^ j) • L

/-- `a` and `b` agree on `L / v ^ j L`. -/
def AgreeAt {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (v : Pl E) (j : ℕ) (a b : Mt n E) : Prop :=
  ∀ y ∈ L, InPow L v j ((a - b) *ᵥ y)

/-- `X` preserves `L` at `v`. -/
def Pres {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (v : Pl E) (X : Mt n E) : Prop :=
  ∀ y ∈ L, InPow L v 0 (X *ᵥ y)

/-- At `v` the module `A` is the endomorphism ring of `L`. -/
def EndAt {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (A : Submodule (𝓞 E) (Mt n E)) (v : Pl E) :
    Prop := ∀ X : Mt n E, (∃ d : 𝓞 E, d ∉ v.asIdeal ∧ d • X ∈ A) ↔ ∀ y ∈ L, InPow L v 0 (X *ᵥ y)

/-- The valuation at `v`. -/
abbrev val (v : Pl E) : Valuation E (WithZero (Multiplicative ℤ)) := v.valuation E

section Loc

variable {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]

/-- `x` lies in the localization of `L` at `v`. -/
def Loc (v : Pl E) (L : Submodule (𝓞 E) V) (x : V) : Prop :=
  ∃ d : 𝓞 E, d ∉ v.asIdeal ∧ d • x ∈ L

theorem osm' (d : 𝓞 E) (x : V) : d • x = (d : E) • x := (algebraMap_smul E d x).symm

variable {v : Pl E} {L : Submodule (𝓞 E) V} {x y : V}

theorem val_eq_one {d : 𝓞 E} (hd : d ∉ v.asIdeal) : val v (d : E) = 1 :=
  (v.valuation_eq_one_iff_notMem (K := E)).2 hd

theorem ne_zero_of_notMem {d : 𝓞 E} (hd : d ∉ v.asIdeal) : (d : E) ≠ 0 := fun h => by
  have := val_eq_one hd; rw [h, map_zero] at this; exact zero_ne_one this

theorem Loc.of_mem (h : x ∈ L) : Loc v L x := ⟨1, v.asIdeal.primeCompl.one_mem, by rwa [one_smul]⟩

theorem Loc.zero : Loc v L 0 := Loc.of_mem L.zero_mem

theorem Loc.add (hx : Loc v L x) (hy : Loc v L y) : Loc v L (x + y) := by
  obtain ⟨d, hd, hx⟩ := hx
  obtain ⟨e, he, hy⟩ := hy
  refine ⟨d * e, v.asIdeal.primeCompl.mul_mem hd he, ?_⟩
  rw [smul_add, mul_comm d e, mul_smul]
  refine add_mem (L.smul_mem _ hx) ?_
  rw [mul_comm e d, mul_smul]; exact L.smul_mem _ hy

theorem Loc.osm (c : 𝓞 E) (hx : Loc v L x) : Loc v L (c • x) :=
  let ⟨d, hd, hx⟩ := hx; ⟨d, hd, by rw [smul_comm]; exact L.smul_mem _ hx⟩

theorem Loc.of_osm {c : 𝓞 E} (hc : c ∉ v.asIdeal) (hx : Loc v L (c • x)) : Loc v L x :=
  let ⟨d, hd, hx⟩ := hx; ⟨d * c, v.asIdeal.primeCompl.mul_mem hd hc, by rwa [mul_smul]⟩

theorem Loc.sum {ι : Type*} (s : Finset ι) {f : ι → V} (h : ∀ i ∈ s, Loc v L (f i)) :
    Loc v L (∑ i ∈ s, f i) :=
  sum_induction f (Loc v L) (fun _ _ => Loc.add) Loc.zero h

theorem exists_frac {c : E} (hc : val v c ≤ 1) :
    ∃ r d : 𝓞 E, d ∉ v.asIdeal ∧ (d : E) * c = r :=
  let ⟨r, d, h⟩ := v.exists_primeCompl_mul_eq_of_integer c hc
  ⟨r, d, d.2, (mul_comm _ _).trans h⟩

theorem Loc.smul {c : E} (hc : val v c ≤ 1) (hx : Loc v L x) : Loc v L (c • x) := by
  obtain ⟨r, d, hd, h⟩ := exists_frac hc
  exact Loc.of_osm hd (by rw [osm', smul_smul, h, ← osm']; exact hx.osm r)

theorem Loc.map {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
    {N : Submodule (𝓞 E) W} (f : V →ₗ[E] W) (hf : ∀ x ∈ L, Loc v N (f x)) (hx : Loc v L x) :
    Loc v N (f x) := by
  obtain ⟨d, hd, hx⟩ := hx
  exact Loc.of_osm hd (by rw [← f.map_smul_of_tower]; exact hf _ hx)

end Loc

theorem inPow_zero {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} {v : Pl E} {y : Fin n → E} :
    InPow L v 0 y ↔ Loc v L y := by
  rw [InPow, pow_zero, Ideal.one_eq_top, Submodule.top_smul]; rfl

theorem inPow_one {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} {v : Pl E} {y : Fin n → E} :
    InPow L v 1 y ↔ Loc v (v.asIdeal • L) y := by
  rw [InPow, pow_one]; rfl

/-! ### Integral matrices -/

section Int

variable {n : ℕ} (v : Pl E)

/-- Integral vector. -/
def IV (y : Fin n → E) : Prop := ∀ i, val v (y i) ≤ 1

/-- Integral matrix. -/
def IM (X : Mt n E) : Prop := ∀ i j, val v (X i j) ≤ 1

variable {v} {X Y : Mt n E} {y z : Fin n → E} {c d : E}

theorem val_mul_le (hc : val v c ≤ 1) (hd : val v d ≤ 1) : val v (c * d) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hc hd

theorem IV.single (j : Fin n) : IV v (Pi.single j 1) := fun i => by
  by_cases h : i = j <;> simp [h]

theorem IM.mulVec (hX : IM v X) (hy : IV v y) : IV v (X *ᵥ y) := fun i =>
  show val v (∑ j, X i j * y j) ≤ 1 from (val v).map_sum_le fun j _ => val_mul_le (hX i j) (hy j)

theorem IM.mul (hX : IM v X) (hY : IM v Y) : IM v (X * Y) := fun i j =>
  show val v (∑ l, X i l * Y l j) ≤ 1 from
    (val v).map_sum_le fun l _ => val_mul_le (hX i l) (hY l j)

theorem IM.of_mulVec (h : ∀ j, IV v (X *ᵥ Pi.single j 1)) : IM v X := fun i j => by
  simpa using h j i

theorem IM.one : IM v (1 : Mt n E) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp

theorem IM.eu (a b : Fin n) : IM v (Matrix.single a b (1 : E)) := fun i j => by
  rw [Matrix.single_apply]; split_ifs <;> simp

theorem IM.smul (hc : val v c ≤ 1) (hX : IM v X) : IM v (c • X) := fun i j => val_mul_le hc (hX i j)

/-- The valuation ring. -/
abbrev Ov (v : Pl E) : Type := (val v).valuationSubring

/-- The residue field. -/
abbrev Kv (v : Pl E) : Type := IsLocalRing.ResidueField (Ov v)

/-- An integral matrix over the valuation ring. -/
def IM.lift (h : IM v X) : Mt n (Ov v) := Matrix.of fun i j => ⟨X i j, h i j⟩

theorem IM.map_lift (h : IM v X) : h.lift.map (val v).valuationSubring.subtype = X := rfl

theorem IM.coe_det (h : IM v X) : ((h.lift.det : Ov v) : E) = X.det :=
  (val v).valuationSubring.subtype.map_det h.lift

theorem IM.det (h : IM v X) : val v X.det ≤ 1 := h.coe_det ▸ h.lift.det.2

/-- A matrix with mutually inverse integral multiple. -/
theorem exists_val_det (hn : 0 < n) (hXY : X * Y = 1)
    (h : ∀ a b c d, val v (X a b * Y c d) ≤ 1) : ∃ c : E, c ≠ 0 ∧ val v X.det = val v c ^ n := by
  let a0 : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨a0⟩
  obtain ⟨⟨a, b⟩, -, hm⟩ := exists_max_image univ (fun p : Fin n × Fin n => val v (X p.1 p.2))
    univ_nonempty
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ val v (X a0 j * Y j a0) := by
    by_contra! H
    have : val v (∑ j, X a0 j * Y j a0) < 1 := (val v).map_sum_lt one_ne_zero fun j _ => H j
    rw [← Matrix.mul_apply, hXY, one_apply_eq, map_one] at this
    exact lt_irrefl _ this
  have hj' : 1 ≤ val v (X a b * Y j a0) := by
    rw [map_mul] at hj ⊢; exact hj.trans (mul_le_mul_left (hm (a0, j) (mem_univ _)) _)
  have hc : X a b ≠ 0 := fun e => by rw [e, zero_mul, map_zero] at hj'; simp at hj'
  have hc0 : 0 < val v (X a b) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h1 : IM v ((X a b)⁻¹ • X) := fun i l => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hc0, mul_one]
    exact hm (i, l) (mem_univ _)
  have h2 : IM v (X a b • Y) := fun i l => by
    refine le_trans ?_ (h a0 j i l)
    rw [Matrix.smul_apply, smul_eq_mul]
    calc val v (X a b * Y i l) ≤ val v (X a b * Y i l) * val v (X a0 j * Y j a0) :=
          le_mul_of_one_le_right' hj
      _ = val v (X a b * Y j a0) * val v (X a0 j * Y i l) := by
          rw [← map_mul, ← map_mul]; congr 1; ring
      _ ≤ _ := mul_le_of_le_one_left' (h _ _ _ _)
  have h3 : val v ((X a b)⁻¹ • X).det * val v (X a b • Y).det = 1 := by
    rw [← map_mul, ← det_mul, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, hXY, det_one,
      map_one]
  have h4 : val v ((X a b)⁻¹ • X).det = 1 :=
    le_antisymm h1.det (h3 ▸ mul_le_of_le_one_right' h2.det)
  refine ⟨X a b, hc, ?_⟩
  rw [det_smul, Fintype.card_fin, map_mul, map_pow, map_inv₀, inv_pow] at h4
  exact ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hc0.ne')).1 h4).trans (mul_one _)

end Int

section Red

variable {n : ℕ} {v : Pl E}

open scoped Classical in
/-- Reduction modulo `v` (zero off the valuation ring). -/
def rd (v : Pl E) (x : E) : Kv v :=
  if h : val v x ≤ 1 then IsLocalRing.residue (Ov v) ⟨x, h⟩ else 0

theorem rd_coe (x : Ov v) : rd v (x : E) = IsLocalRing.residue (Ov v) x := dif_pos x.2

theorem rd_eq_zero {c : E} (hc : val v c ≤ 1) : rd v c = 0 ↔ val v c < 1 := by
  rw [show rd v c = _ from rd_coe ⟨c, hc⟩, IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff E (val v)

theorem rd_sub {c d : E} (hc : val v c ≤ 1) (hd : val v d ≤ 1) : rd v (c - d) = rd v c - rd v d := by
  rw [rd, rd, rd, dif_pos hc, dif_pos hd, dif_pos ((val v).map_sub_le hc hd), ← map_sub]; rfl

theorem rd_eq_iff {c d : E} (hc : val v c ≤ 1) (hd : val v d ≤ 1) :
    rd v c = rd v d ↔ val v (c - d) < 1 := by
  rw [← sub_eq_zero, ← rd_sub hc hd, rd_eq_zero ((val v).map_sub_le hc hd)]

theorem rd_one : rd v 1 = 1 := by simpa using rd_coe (1 : Ov v)

theorem rd_zero : rd v 0 = 0 := (rd_eq_zero (by simp)).2 (by simp)

theorem rd_pow {c : E} (hc : val v c ≤ 1) (m : ℕ) : rd v (c ^ m) = rd v c ^ m := by
  rw [show rd v c = _ from rd_coe ⟨c, hc⟩, ← map_pow, ← rd_coe]; simp

theorem rd_map (Z : Mt n (Ov v)) :
    (Z.map (val v).valuationSubring.subtype).map (rd v) = Z.map (IsLocalRing.residue _) := by
  ext i j; exact rd_coe _

variable {X Y : Mt n E}

theorem IM.rd_mul (hX : IM v X) (hY : IM v Y) :
    (X * Y).map (rd v) = X.map (rd v) * Y.map (rd v) := by
  have : (hX.lift * hY.lift).map (val v).valuationSubring.subtype = X * Y := Matrix.map_mul
  rw [← this, rd_map, Matrix.map_mul, ← rd_map, ← rd_map]; rfl

theorem IM.rd_det (hX : IM v X) : rd v X.det = (X.map (rd v)).det := by
  have : (X.map (rd v)) = hX.lift.map (IsLocalRing.residue _) := rd_map hX.lift
  rw [← hX.coe_det, rd_coe, this]
  exact (IsLocalRing.residue (Ov v)).map_det _

theorem IM.rd_eq_iff (hX : IM v X) (hY : IM v Y) :
    X.map (rd v) = Y.map (rd v) ↔ ∀ i j, val v ((X - Y) i j) < 1 := by
  rw [← Matrix.ext_iff]; exact forall₂_congr fun i j => Lift.rd_eq_iff (hX i j) (hY i j)

theorem IM.of_close (hY : IM v Y) (h : ∀ i j, val v ((X - Y) i j) < 1) : IM v X := fun i j => by
  rw [← sub_add_cancel (X i j) (Y i j)]; exact (val v).map_add_le (h i j).le (hY i j)

theorem rd_smul_one (c : E) : (c • (1 : Mt n E)).map (rd v) = rd v c • 1 := by
  ext i j; by_cases e : i = j <;> simp [one_apply, e, rd_zero]

theorem rd_single (b c : Fin n) : (Matrix.single b c (1 : E)).map (rd v) = Matrix.single b c 1 := by
  ext i j; simp only [map_apply, Matrix.single_apply]; split_ifs
  · exact rd_one
  · exact rd_zero

/-- An integral matrix of determinant one commuting with all matrix units modulo `v` is a
root of unity modulo `v`. -/
theorem exists_scalar (hn : 0 < n) (hX : IM v X) (hd : X.det = 1)
    (h : ∀ b c, (X * Matrix.single b c (1 : E)).map (rd v) =
      (Matrix.single b c (1 : E) * X).map (rd v)) :
    ∃ ζ : rootsOfUnity n (Kv v), X.map (rd v) = ((ζ : (Kv v)ˣ) : Kv v) • (1 : Mt n (Kv v)) := by
  let a0 : Fin n := ⟨0, hn⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hc : ∀ b c, X.map (rd v) * Matrix.single b c 1 = Matrix.single b c 1 * X.map (rd v) :=
    fun b c => by
      have := h b c
      rwa [hX.rd_mul (IM.eu b c), (IM.eu b c).rd_mul hX, rd_single] at this
  have e : X.map (rd v) = X.map (rd v) a0 a0 • (1 : Mt n (Kv v)) := by
    ext i j
    have := congrFun (congrFun (hc j a0) i) a0
    rw [mul_single_apply_same, mul_one] at this
    rw [this, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [single_mul_apply_of_ne _ _ _ _ _ hij]; simp [one_apply_ne hij]
  have hp : X.map (rd v) a0 a0 ^ n = 1 := by
    have := congrArg det e
    rwa [det_smul, det_one, mul_one, Fintype.card_fin, ← hX.rd_det, hd, rd_one, eq_comm] at this
  exact ⟨rootsOfUnity.mkOfPowEq _ hp, e⟩

end Red

/-! ### Local bases -/

section LB

variable {n : ℕ} {M : Submodule (𝓞 E) (Fin n → E)} {v : Pl E}

theorem mulVec_eq_sum (B : Mt n E) (y : Fin n → E) :
    B *ᵥ y = ∑ j, y j • B *ᵥ Pi.single j 1 := by
  simp_rw [← mulVec_smul, ← mulVec_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

/-- A basis of `M` at `v`: the columns of `B` lie in `M` and `C = B⁻¹`. -/
structure LB (M : Submodule (𝓞 E) (Fin n → E)) (v : Pl E) where
  B : Mt n E
  C : Mt n E
  bc : B * C = 1
  cb : C * B = 1
  col : ∀ j, B *ᵥ Pi.single j 1 ∈ M
  int : ∀ y ∈ M, IV v (C *ᵥ y)

/-- The matrix with columns `f j`. -/
def cols {s : Finset (Fin n → E)} (f : Fin n → s) : Mt n E := Matrix.of fun l m => (f m).1 l

theorem cols_col {s : Finset (Fin n → E)} (f : Fin n → s) (j : Fin n) :
    cols f *ᵥ Pi.single j 1 = (f j).1 := by rw [mulVec_single_one]; rfl

theorem exists_det_ne_zero {s : Finset (Fin n → E)}
    (hs : Submodule.span E (s : Set (Fin n → E)) = ⊤) : ∃ f : Fin n → s, (cols f).det ≠ 0 := by
  classical
  obtain ⟨t, ht, hsp, hli⟩ := exists_linearIndependent E (s : Set (Fin n → E))
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, hs])
  have : Finite t := Module.Finite.finite_basis b
  have := Fintype.ofFinite t
  let e : t ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun])
  refine ⟨fun m => ⟨e.symm m, ht (e.symm m).2⟩, ?_⟩
  have : cols (s := s) (fun m => ⟨e.symm m, ht (e.symm m).2⟩) =
      (Pi.basisFun E (Fin n)).toMatrix (b.reindex e) := by
    ext l m; simp [cols, b, Module.Basis.toMatrix_apply]
  rw [this]
  exact ((Pi.basisFun E (Fin n)).isUnit_det (b.reindex e)).ne_zero

/-- Every lattice has a basis at every prime. -/
theorem nonempty_LB (hM : IsLat M) (v : Pl E) : Nonempty (LB M v) := by
  classical
  obtain ⟨⟨s, rfl⟩, hs⟩ := hM
  rw [Submodule.span_span_of_tower] at hs
  obtain ⟨f₀, hf₀⟩ := exists_det_ne_zero hs
  obtain ⟨f, -, hm⟩ := exists_max_image univ (fun f : Fin n → s => val v (cols f).det)
    ⟨f₀, mem_univ _⟩
  have hpos : 0 < val v (cols f).det :=
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hf₀)).trans_le (hm f₀ (mem_univ _))
  have hu : IsUnit (cols f).det := ((Valuation.ne_zero_iff _).1 hpos.ne').isUnit
  refine ⟨⟨cols f, (cols f)⁻¹, mul_nonsing_inv _ hu, nonsing_inv_mul _ hu,
    fun j => by rw [cols_col]; exact Submodule.subset_span (f j).2, fun y hy => ?_⟩⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    intro j
    have hc : (cols f).det * ((cols f)⁻¹ *ᵥ x) j = (cols (Function.update f j ⟨x, hx⟩)).det := by
      have e : cols (Function.update f j ⟨x, hx⟩) = (cols f).updateCol j x := by
        ext l m
        by_cases hm : m = j
        · subst hm; simp [cols]
        · simp [cols, hm]
      rw [e, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ hu]; rfl
    have := hm (Function.update f j ⟨x, hx⟩) (mem_univ _)
    rwa [← hc, map_mul, mul_le_iff_le_one_right hpos] at this
  | zero => intro j; simp
  | add x y _ _ hx hy => intro j; rw [mulVec_add]; exact (val v).map_add_le (hx j) (hy j)
  | smul c x _ hx =>
    intro j; rw [osm', mulVec_smul]; exact val_mul_le (v.valuation_le_one c) (hx j)

namespace LB

variable (T : LB M v) {X Y : Mt n E} {y : Fin n → E}

theorem bc' (y : Fin n → E) : T.B *ᵥ T.C *ᵥ y = y := by rw [mulVec_mulVec, T.bc, one_mulVec]

theorem cb' (y : Fin n → E) : T.C *ᵥ T.B *ᵥ y = y := by rw [mulVec_mulVec, T.cb, one_mulVec]

theorem loc_iff : Loc v M y ↔ IV v (T.C *ᵥ y) := by
  constructor
  · rintro ⟨d, hd, h⟩ i
    have := T.int _ h i
    rwa [osm', mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, val_eq_one hd, one_mul] at this
  · intro h
    rw [← T.bc' y, mulVec_eq_sum]
    exact Loc.sum _ fun j _ => (Loc.of_mem (T.col j)).smul (h j)

/-- Coordinates of a matrix. -/
def co (X : Mt n E) : Mt n E := T.C * X * T.B

/-- The matrix with given coordinates. -/
def un (X : Mt n E) : Mt n E := T.B * X * T.C

theorem co_un (X : Mt n E) : T.co (T.un X) = X := by
  simp only [co, un, ← mul_assoc, T.cb, one_mul]; rw [mul_assoc, T.cb, mul_one]

theorem co_mul (X Y : Mt n E) : T.co (X * Y) = T.co X * T.co Y := by
  simp only [co, mul_assoc]; rw [← mul_assoc T.B, T.bc, one_mul]

theorem co_one : T.co 1 = 1 := by rw [co, mul_one, T.cb]

theorem co_sub (X Y : Mt n E) : T.co (X - Y) = T.co X - T.co Y := by simp [co, mul_sub, sub_mul]

theorem co_smul (c : E) (X : Mt n E) : T.co (c • X) = c • T.co X := by simp [co]

theorem co_det (X : Mt n E) : (T.co X).det = X.det := by
  rw [co, det_mul_comm, ← mul_assoc, T.bc, one_mul]

theorem co_mulVec (X : Mt n E) (y : Fin n → E) : T.co X *ᵥ T.C *ᵥ y = T.C *ᵥ X *ᵥ y := by
  rw [co, mulVec_mulVec, mul_assoc, T.bc, mul_one, mulVec_mulVec]

theorem im_iff {N : Submodule (𝓞 E) (Fin n → E)} {c : E}
    (hN : ∀ y, Loc v N y ↔ IV v (c • T.C *ᵥ y)) :
    (∀ y ∈ M, Loc v N (X *ᵥ y)) ↔ IM v (c • T.co X) := by
  constructor
  · refine fun h => IM.of_mulVec fun j => ?_
    have := (hN _).1 (h _ (T.col j))
    rwa [smul_mulVec, co, ← mulVec_mulVec, ← mulVec_mulVec]
  · intro h y hy
    rw [hN, ← co_mulVec, ← smul_mulVec]
    exact h.mulVec (T.int y hy)

theorem pres_iff : Pres M v X ↔ IM v (T.co X) := by
  have := T.im_iff (N := M) (c := 1) (X := X) fun y => by rw [one_smul, T.loc_iff]
  rw [one_smul] at this
  rw [← this]; exact forall₂_congr fun y _ => inPow_zero

end LB

/-- A uniformizer. -/
theorem exists_unif (v : Pl E) : ∃ π : 𝓞 E, π ∈ v.asIdeal ∧
    ∀ c : E, val v ((π : E)⁻¹ * c) ≤ 1 ↔ val v c < 1 := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer' E
  change val v (π : E) = _ at hπ
  refine ⟨π, (v.valuation_lt_one_iff_mem (K := E) π).1 (by
    change val v _ < 1; rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega), fun c => ?_⟩
  rw [map_mul, map_inv₀, hπ, inv_mul_le_iff₀ WithZero.exp_pos, mul_one]
  rcases eq_or_ne (val v c) 0 with h | h
  · simp [h]
  · rw [← WithZero.exp_log h, WithZero.exp_le_exp, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega

namespace LB

variable (T : LB M v) {X Y : Mt n E}

theorem agree_iff : AgreeAt M v 1 X Y ↔ ∀ i j, val v ((T.co X - T.co Y) i j) < 1 := by
  obtain ⟨π, hπ, h⟩ := exists_unif v
  have hπ0 : (π : E) ≠ 0 := fun e => by
    have := (h 1).1 (by rw [e]; simp); simp at this
  have key : ∀ y, Loc v (v.asIdeal • M) y ↔ IV v ((π : E)⁻¹ • T.C *ᵥ y) := fun y => by
    rw [← mulVec_smul, ← T.loc_iff]
    constructor
    · rintro ⟨d, hd, hy⟩
      refine Loc.of_osm hd ?_
      rw [smul_comm]
      refine Submodule.smul_induction_on hy (fun r hr x hx => ?_) fun x y hx hy => ?_
      · rw [osm', smul_smul]
        exact (Loc.of_mem hx).smul ((h _).2 ((v.valuation_lt_one_iff_mem r).2 hr))
      · rw [smul_add]; exact hx.add hy
    · rintro ⟨d, hd, hy⟩
      refine ⟨d, hd, ?_⟩
      have := Submodule.smul_mem_smul hπ hy
      rwa [smul_comm, osm' π, smul_smul, mul_inv_cancel₀ hπ0, one_smul] at this
  have := T.im_iff (X := X - Y) key
  rw [AgreeAt]; simp only [inPow_one]; rw [this, co_sub]
  exact forall₂_congr fun i j => h _

/-- **Normalizers.** The determinant of a matrix normalizing `End M` at `v` has valuation
divisible by `n`. -/
theorem exists_val_det (T : LB M v) (hn : 0 < n) (hXY : X * Y = 1)
    (h : ∀ Z, Pres M v Z → Pres M v (X * Z * Y)) : ∃ c : E, c ≠ 0 ∧ val v X.det = val v c ^ n := by
  rw [← T.co_det]
  refine Lift.exists_val_det hn (Y := T.co Y) (by rw [← co_mul, hXY, co_one]) fun a b c d => ?_
  have := T.pres_iff.1 (h (T.un (Matrix.single b c (1 : E)))
    (T.pres_iff.2 (by rw [co_un]; exact IM.eu b c)))
  rw [co_mul, co_mul, co_un] at this
  exact mul_single_mul (T.co X) (T.co Y) a b c d ▸ this a d

end LB

end LB

/-! ### Elements acting trivially by conjugation modulo `v` -/

section Scal

variable {n : ℕ} {M : Submodule (𝓞 E) (Fin n → E)} {v : Pl E}

/-- `g` is an automorphism of `M` at `v` acting trivially by conjugation on `End M / v End M`. -/
def TrivAt (M : Submodule (𝓞 E) (Fin n → E)) (v : Pl E) (g : (Mt n E)ˣ) : Prop :=
  Pres M v g ∧ ∀ X, Pres M v X → AgreeAt M v 1 (cj g X) X

theorem LB.exists_zeta (T : LB M v) (hn : 0 < n) {g : (Mt n E)ˣ} (hd : (g : Mt n E).det = 1)
    (hg : TrivAt M v g) : ∃ ζ : rootsOfUnity n (Kv v),
      (T.co g).map (rd v) = ((ζ : (Kv v)ˣ) : Kv v) • (1 : Mt n (Kv v)) := by
  have hX := T.pres_iff.1 hg.1
  refine exists_scalar hn hX ((T.co_det _).trans hd) fun b c => ?_
  set Z := T.un (Matrix.single b c (1 : E))
  have hZ : IM v (T.co Z) := by rw [T.co_un]; exact IM.eu b c
  have h1 := T.agree_iff.1 (hg.2 Z (T.pres_iff.2 hZ))
  have h2 := hZ.of_close h1
  have e : cj g Z * g = g * Z := by simp [cj, mul_assoc]
  rw [← T.co_un (Matrix.single b c (1 : E)), hX.rd_mul hZ, hZ.rd_mul hX,
    ← (h2.rd_eq_iff hZ).2 h1, ← h2.rd_mul hX, ← T.co_mul, e, T.co_mul, hX.rd_mul hZ,
    (h2.rd_eq_iff hZ).2 h1]

/-- **Scalars modulo `v`.** An element of determinant one preserving `M` at `v` and acting
trivially by conjugation modulo `v` is congruent modulo `v` to an `n`-th root of unity. -/
theorem exists_scalar_of_trivAt (hM : IsLat M) (hn : 0 < n) {g : (Mt n E)ˣ}
    (hd : (g : Mt n E).det = 1) (hg : TrivAt M v g) :
    ∃ c : E, val v c = 1 ∧ val v (c ^ n - 1) < 1 ∧ AgreeAt M v 1 g (c • 1) := by
  obtain ⟨T⟩ := nonempty_LB hM v
  have hX := T.pres_iff.1 hg.1
  obtain ⟨ζ, hζ⟩ := T.exists_zeta hn hd hg
  let a0 : Fin n := ⟨0, hn⟩
  have hc := hX a0 a0
  have hc' : rd v (T.co g a0 a0) = ((ζ : (Kv v)ˣ) : Kv v) := by
    simpa using congrFun (congrFun hζ a0) a0
  refine ⟨T.co g a0 a0, le_antisymm hc (not_lt.1 fun h => (ζ : (Kv v)ˣ).ne_zero ?_), ?_, ?_⟩
  · rw [← hc']; exact (rd_eq_zero hc).2 h
  · rw [← rd_eq_iff (by rw [map_pow]; exact pow_le_one₀ zero_le hc) (by simp), rd_pow hc, hc',
      rd_one, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2]; rfl
  · rw [T.agree_iff, T.co_smul, T.co_one, ← hX.rd_eq_iff (IM.smul hc IM.one),
      rd_smul_one, hc', hζ]

/-- **Counting classes modulo `v`.** If every element of `Y` has determinant one on each block,
preserves `M i` at `v` and acts trivially by conjugation modulo `v`, and `H` contains the
elements congruent to `1` modulo `v` on every block, then `H` has index at most `∏ i, n i`. -/
theorem index_le_of_trivAt {ι : Type} [Fintype ι] {n : ι → ℕ}
    {M : ∀ i, Submodule (𝓞 E) (Fin (n i) → E)} (hM : ∀ i, IsLat (M i)) (hn : ∀ i, 0 < n i)
    {Y : Type*} [Group Y] (ρ : ∀ i, Y →* (Mt (n i) E)ˣ)
    (hd : ∀ i y, (ρ i y : Mt (n i) E).det = 1) (hg : ∀ i y, TrivAt (M i) v (ρ i y))
    (H : Subgroup Y) (hH : ∀ y, (∀ i, AgreeAt (M i) v 1 (ρ i y) 1) → y ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i, n i := by
  have T := fun i => (nonempty_LB (hM i) v).some
  choose ζ hζ using fun y i => (T i).exists_zeta (hn i) (hd i y) (hg i y)
  have : ∀ i, NeZero (n i) := fun i => ⟨(hn i).ne'⟩
  have key : ∀ y y', ζ y = ζ y' → y⁻¹ * y' ∈ H := fun y y' e => hH _ fun i => by
    have hX := fun y => (T i).pres_iff.1 (hg i y).1
    have e1 : ((T i).co (ρ i y)).map (rd v) = ((T i).co (ρ i y')).map (rd v) := by
      rw [hζ, hζ, e]
    have e2 : ∀ y y', ((T i).co (ρ i (y * y'))).map (rd v) =
        ((T i).co (ρ i y)).map (rd v) * ((T i).co (ρ i y')).map (rd v) := fun y y' => by
      rw [← (hX y).rd_mul (hX y'), ← LB.co_mul, map_mul, Units.val_mul]
    rw [(T i).agree_iff, (T i).co_one, ← (hX _).rd_eq_iff IM.one, e2, ← e1, ← e2,
      inv_mul_cancel, map_one, Units.val_one, (T i).co_one]
  have hinj : Function.Injective fun q : Y ⧸ H => ζ q.out := fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']; exact QuotientGroup.eq.2 (key _ _ e)
  have := Finite.of_injective _ hinj
  rw [Subgroup.index_eq_card]
  refine ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ hinj).trans ?_⟩
  rw [Nat.card_pi]
  exact prod_le_prod' fun i _ => card_rootsOfUnity _ _

end Scal

end

end GapTheory.Lift
