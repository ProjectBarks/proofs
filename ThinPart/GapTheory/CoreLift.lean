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

public import ThinPart.GapTheory.CoreSel
public import ThinPart.GapTheory.LiftLoc

@[expose] public section

set_option linter.all false

/-!
# The quantitative lifting index

Let `E` be a number field, `F` an extension, and let a group `Y` act on finitely many blocks
`F ^ n i` by matrices of determinant one normalizing modules `A i` of matrices over `E` which
coincide with `End (M i)` at every prime not dividing `a`. The elements of `Y` with entries
in `E` have index whose logarithm is at most `C * Sel.size a`, and a fixed power of every
element is rational. Also: counting by Galois cocycles, and blocks of one large matrix.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lift

open NumberField IsDedekindDomain Finset Matrix Module Real
open GapTheory.Sel

noncomputable section

/-! ### Rational matrices -/

section Rat

variable {E F : Type} [Field E] [Field F] [Algebra E F] {n : ℕ}

/-- Extension of scalars. -/
abbrev up (X : Mt n E) : Mt n F := X.map (algebraMap E F)

/-- The entries of `X` lie in `E`. -/
def Rat (E : Type) [Field E] [Algebra E F] (X : Mt n F) : Prop := ∃ Z : Mt n E, up Z = X

theorem rat_iff {X : Mt n F} : Rat E X ↔ ∀ i j, X i j ∈ (algebraMap E F).range :=
  ⟨fun ⟨Z, h⟩ i j => ⟨Z i j, h ▸ rfl⟩, fun h =>
    ⟨Matrix.of fun i j => (h i j).choose, Matrix.ext fun i j => (h i j).choose_spec⟩⟩

theorem up_inj : Function.Injective (up : Mt n E → Mt n F) :=
  Matrix.map_injective (algebraMap E F).injective

theorem up_mul (X Y : Mt n E) : (up (X * Y) : Mt n F) = up X * up Y := Matrix.map_mul

theorem up_one : (up (1 : Mt n E) : Mt n F) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem up_smul (c : E) (X : Mt n E) : (up (c • X) : Mt n F) = algebraMap E F c • up X := by
  ext i j; simp

theorem up_det (X : Mt n E) : (up X : Mt n F).det = algebraMap E F X.det :=
  ((algebraMap E F).map_det X).symm

theorem Rat.mul {X Y : Mt n F} (hX : Rat E X) (hY : Rat E Y) : Rat E (X * Y) :=
  let ⟨X, hX⟩ := hX; let ⟨Y, hY⟩ := hY; ⟨X * Y, by rw [up_mul, hX, hY]⟩

theorem Rat.pow {X : Mt n F} (hX : Rat E X) (m : ℕ) : Rat E (X ^ m) :=
  let ⟨X, hX⟩ := hX; ⟨X ^ m, by rw [← hX]; exact Matrix.map_pow _ _ _⟩

theorem Rat.inv {u : (Mt n F)ˣ} (h : Rat E (u : Mt n F)) : Rat E ((u⁻¹ : (Mt n F)ˣ) : Mt n F) := by
  obtain ⟨Z, hZ⟩ := h
  refine ⟨Z⁻¹, ?_⟩
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  rw [← hZ, ← up_mul, mul_nonsing_inv, up_one]
  have := ((isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  rw [← hZ, up_det] at this
  exact ((map_ne_zero _).1 this).isUnit

theorem Rat.smul {X : Mt n F} (c : E) (h : Rat E X) : Rat E (algebraMap E F c • X) :=
  let ⟨X, hX⟩ := h; ⟨c • X, by rw [up_smul, hX]⟩

/-- `u` conjugates every rational matrix to a rational matrix. -/
def ProjRat (E : Type) [Field E] [Algebra E F] (u : (Mt n F)ˣ) : Prop := ∀ X : Mt n E, Rat E (cj u (up X))

theorem exists_smul_up (hn : 0 < n) {u : (Mt n F)ˣ} (hu : ProjRat E u) :
    ∃ (z : F) (h h' : Mt n E), z ≠ 0 ∧ (u : Mt n F) = z • up h ∧
      ((u⁻¹ : (Mt n F)ˣ) : Mt n F) = z⁻¹ • up h' ∧ h * h' = 1 := by
  set U : Mt n F := u.1
  set V : Mt n F := (u⁻¹).1
  have hUV : U * V = 1 := u.mul_inv
  have hp : ∀ a b c d, U a b * V c d ∈ (algebraMap E F).range := fun a b c d => by
    have := rat_iff.1 (hu (Matrix.single b c 1)) a d
    rwa [up, Matrix.map_single, map_one, cj, mul_single_mul] at this
  let a0 : Fin n := ⟨0, hn⟩
  obtain ⟨b0, hb0⟩ : ∃ b, U a0 b * V b a0 ≠ 0 := by
    by_contra! H
    have : (U * V) a0 a0 = 0 := show ∑ b, U a0 b * V b a0 = 0 from sum_eq_zero fun b _ => H b
    rw [hUV, one_apply_eq] at this; exact one_ne_zero this
  obtain ⟨hz, hw⟩ := mul_ne_zero_iff.1 hb0
  obtain ⟨h, hh⟩ : Rat E ((U a0 b0)⁻¹ • U) := rat_iff.2 fun a b => by
    have := (algebraMap E F).fieldRange.div_mem (hp a b b0 a0) (hp a0 b0 b0 a0)
    rwa [mul_div_mul_right _ _ hw, div_eq_inv_mul] at this
  obtain ⟨h', hh'⟩ : Rat E (U a0 b0 • V) := rat_iff.2 fun c d => hp a0 b0 c d
  refine ⟨U a0 b0, h, h', hz, by rw [hh, smul_inv_smul₀ hz], by rw [hh', inv_smul_smul₀ hz],
    up_inj (F := F) ?_⟩
  rw [up_mul, hh, hh', smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul, hUV, up_one]

theorem cj_eq_of_smul {u : (Mt n F)ˣ} {z : F} {h h' : Mt n E} (hz : z ≠ 0)
    (h1 : (u : Mt n F) = z • up h) (h2 : ((u⁻¹ : (Mt n F)ˣ) : Mt n F) = z⁻¹ • up h') (X : Mt n E) :
    cj u (up X) = up (h * X * h') := by
  rw [cj, h1, h2, up_mul, up_mul, smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul]

theorem pow_eq_of_smul {u : Mt n F} {z : F} {h : Mt n E} (hd : u.det = 1) (h1 : u = z • up h) :
    algebraMap E F h.det⁻¹ = z ^ n ∧ h.det ≠ 0 := by
  rw [h1, det_smul, up_det, Fintype.card_fin] at hd
  refine ⟨by rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_left hd).symm, fun e => ?_⟩
  rw [e, map_zero, mul_zero] at hd; exact zero_ne_one hd

/-- The `n`-th power of a projectively rational matrix of determinant one is rational. -/
theorem ProjRat.pow (hn : 0 < n) {u : (Mt n F)ˣ} (hd : (u : Mt n F).det = 1) (hu : ProjRat E u) :
    Rat E ((u : Mt n F) ^ n) := by
  obtain ⟨z, h, -, -, h1, -⟩ := exists_smul_up hn hu
  refine ⟨h.det⁻¹ • h ^ n, ?_⟩
  rw [up_smul, (pow_eq_of_smul hd h1).1, h1, smul_pow]
  congr 1; exact Matrix.map_pow _ _ _

end Rat

/-! ### Orders -/

variable {E F : Type} [Field E] [NumberField E] [Field F] [Algebra E F]

section Ord

variable {n : ℕ} {M : Submodule (𝓞 E) (Fin n → E)} {A : Submodule (𝓞 E) (Mt n E)} {v : Pl E}
  {u : (Mt n F)ˣ}

/-- `u` conjugates `A` into `A`. -/
def Norm (A : Submodule (𝓞 E) (Mt n E)) (u : (Mt n F)ˣ) : Prop :=
  ∀ X ∈ A, ∃ X' ∈ A, cj u (up X) = up X'

theorem am_eq (r : 𝓞 E) : algebraMap (𝓞 E) (Mt n E) r = (r : E) • (1 : Mt n E) := by
  rw [Algebra.algebraMap_eq_smul_one]; exact (algebraMap_smul E r _).symm

/-- Normalizing a set of generators suffices. -/
theorem Norm.of_adjoin {s : Set (Mt n E)}
    (h : ∀ X ∈ s, ∃ X' ∈ Algebra.adjoin (𝓞 E) s, cj u (up X) = up X') :
    Norm (Algebra.adjoin (𝓞 E) s).toSubmodule u := fun X hX => by
  change ∃ X' ∈ Algebra.adjoin (𝓞 E) s, _
  induction hX using Algebra.adjoin_induction with
  | mem X hX => exact h X hX
  | algebraMap r =>
    refine ⟨_, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [am_eq, up_smul, up_one, cj_smul, cj_unit]
  | add X Y _ _ hX hY =>
    obtain ⟨X', h1, e1⟩ := hX; obtain ⟨Y', h2, e2⟩ := hY
    exact ⟨_, add_mem h1 h2, by
      rw [up, up, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), cj_add, e1, e2]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨X', h1, e1⟩ := hX; obtain ⟨Y', h2, e2⟩ := hY
    exact ⟨_, mul_mem h1 h2, by rw [up_mul, up_mul, cj_prod, e1, e2]⟩

theorem Norm.loc (hu : Norm A u) {X : Mt n E} (hX : Loc v A X) :
    ∃ X', Loc v A X' ∧ cj u (up X) = up X' := by
  obtain ⟨d, hd, hX⟩ := hX
  obtain ⟨X', h1, e⟩ := hu _ hX
  have hd0 := ne_zero_of_notMem hd
  refine ⟨(d : E)⁻¹ • X', ⟨d, hd, by rwa [osm', smul_inv_smul₀ hd0]⟩, ?_⟩
  rw [osm', up_smul, cj_smul] at e
  rw [up_smul, ← e, map_inv₀, inv_smul_smul₀ ((map_ne_zero _).2 hd0)]

/-- Some prime does not divide `a`. -/
theorem exists_good {a : 𝓞 E} (ha : a ≠ 0) : ∃ v : Pl E, a ∉ v.asIdeal := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (nrmA a + 1)
  have hN : ((nrmA a : ℕ) : 𝓞 E) ∈ Ideal.span {a} := Ideal.absNorm_mem _
  have hne : (p : 𝓞 E) ∈ nonunits (𝓞 E) := fun e => by
    have := congrArg Ideal.absNorm (Ideal.span_singleton_eq_top.2 e)
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, RingOfIntegers.rank] at this
    exact hp.one_lt.ne' (Nat.pow_eq_one.1 this |>.resolve_right finrank_pos.ne')
  obtain ⟨P, hP, hpP⟩ := exists_max_ideal_of_mem_nonunits hne
  refine ⟨⟨P, hP.isPrime, fun e => hp.ne_zero ?_⟩, fun h => hP.ne_top ?_⟩
  · rw [e, Ideal.mem_bot] at hpP; exact_mod_cast hpP
  · have hc : IsCoprime (p : 𝓞 E) (nrmA a) := Nat.isCoprime_iff_coprime.2
      ((hp.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (nrmA_pos ha) hle)) |>.map
        (Int.castRingHom (𝓞 E)) |> fun h => by simpa using h
    have hN' : ((nrmA a : ℕ) : 𝓞 E) ∈ P := (Ideal.span_singleton_le_iff_mem _).2 h hN
    obtain ⟨x, y, e⟩ := hc
    exact (Ideal.eq_top_iff_one _).2 (e ▸ add_mem (P.mul_mem_left x hpP) (P.mul_mem_left y hN'))

/-- Every matrix has a nonzero multiple preserving `M` at `v`. -/
theorem LB.exists_pres (T : LB M v) (X : Mt n E) : ∃ c : E, c ≠ 0 ∧ Pres M v (c • X) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 E))
    fun p : Fin n × Fin n => T.co X p.1 p.2
  refine ⟨(d : 𝓞 E), RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.coe_ne_zero d),
    T.pres_iff.2 fun i j => ?_⟩
  obtain ⟨r, hr⟩ := hd (i, j)
  rw [T.co_smul, Matrix.smul_apply, ← osm', ← hr]
  exact v.valuation_le_one r

/-- An element normalizing a module which is `End M` at one prime is projectively rational. -/
theorem Norm.projRat (hM : IsLat M) (hA : EndAt M A v) (hu : Norm A u) : ProjRat E u := fun X => by
  obtain ⟨T⟩ := nonempty_LB hM v
  obtain ⟨c, hc, h⟩ := T.exists_pres X
  obtain ⟨X', -, e⟩ := hu.loc ((hA _).2 h)
  rw [up_smul, cj_smul] at e
  have := Rat.smul c⁻¹ ⟨X', e.symm⟩
  rwa [map_inv₀, inv_smul_smul₀ ((map_ne_zero _).2 hc)] at this

/-- A global comparison with loss `a` gives `EndAt` off `a`. -/
theorem EndAt.of_loss {a : 𝓞 E} (hM : IsLat M)
    (h1 : ∀ X ∈ A, ∀ y ∈ M, a • (X *ᵥ y) ∈ M)
    (h2 : ∀ X : Mt n E, (∀ y ∈ M, X *ᵥ y ∈ M) → a • X ∈ A) (ha : a ∉ v.asIdeal) :
    EndAt M A v := fun X => by
  constructor
  · rintro ⟨d, hd, hX⟩ y hy
    refine ⟨a * d, v.asIdeal.primeCompl.mul_mem ha hd, ?_⟩
    have := h1 _ hX y hy
    rw [osm' d, smul_mulVec, ← osm'] at this
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul, mul_smul]; exact this
  · intro h
    obtain ⟨s, rfl⟩ := hM.1
    choose d hd hd' using fun y : s => inPow_zero.1 (h y (Submodule.subset_span y.2))
    classical
    let e : 𝓞 E := ∏ y, d y
    have he : e ∉ v.asIdeal := prod_mem (S := v.asIdeal.primeCompl) fun y _ => hd y
    refine ⟨a * e, v.asIdeal.primeCompl.mul_mem ha he, ?_⟩
    rw [mul_smul]
    refine h2 _ fun y hy => ?_
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf⟩ := dvd_prod_of_mem d (mem_univ (⟨x, hx⟩ : s))
      rw [osm', smul_mulVec, ← osm', show e = f * d ⟨x, hx⟩ by rw [mul_comm]; exact hf, mul_smul]
      exact Submodule.smul_mem _ _ (hd' ⟨x, hx⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
    | smul c x _ hx => rw [osm' c, mulVec_smul, ← osm']; exact Submodule.smul_mem _ _ hx

end Ord

/-! ### Roots of Selmer elements -/

section Root

variable {n : ℕ} {a : 𝓞 E}

variable (E) in
/-- `z` is an `n`-th root of an element of `E` whose valuations off `a` are divisible by `n`. -/
def Root (n : ℕ) (a : 𝓞 E) (z : F) : Prop := ∃ x : Eˣ, algebraMap E F x = z ^ n ∧ Off n a x

/-- The quantitative form of `LieArith.ProjInt`: products of entries of `X` and of its inverse
`Y` lie in `E` and are integral at every prime off `a`. -/
def ProjOff (E : Type) [Field E] [NumberField E] [Algebra E F] (a : 𝓞 E) (X Y : Mt n F) : Prop :=
  X * Y = 1 ∧ X.det = 1 ∧ ∀ i j k l, ∃ c : E, algebraMap E F c = X i j * Y k l ∧
    ∀ v : Pl E, a ∉ v.asIdeal → val v c ≤ 1

theorem ProjOff.of_projInt {d : ℕ} {X Y : Mt n F} (h : LieArith.ProjInt E d X Y) :
    ProjOff E (d : 𝓞 E) X Y := ⟨h.1, h.2.1, fun i j k l =>
  let ⟨⟨c, hc⟩, hd⟩ := h.2.2 i j k l
  ⟨c, hc, fun v hv => LieArith.val_le_one_of_den (LieArith.den_algebraMap_iff.1 (hc ▸ hd)) v hv⟩⟩

theorem Root.of_kumRoot {d : ℕ} (hn : 0 < n) {z : F} (h : LieArith.KumRoot E n d z) :
    Root E n (d : 𝓞 E) z :=
  let ⟨x, hx, hk⟩ := exists_kum_of_root h; ⟨x, hx, Off.of_kum hn hk⟩

/-- Representatives of the roots up to factors in `E`. -/
theorem exists_root_reps' (hn : 0 < n) (ha : a ≠ 0) : ∃ S : Finset F, S.card ≤ n * bnd n a ∧
    ∀ z : F, Root E n a z → ∃ w ∈ S, ∃ b : E, z = algebraMap E F b * w := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have := finite_grp hn ha
  have := Fintype.ofFinite (grp n a)
  have := Fintype.ofFinite (rootsOfUnity n F)
  have key : ∀ z : F, ∃ c : grp n a, Root E n a z →
      ∃ x : Eˣ, algebraMap E F x = z ^ n ∧ cls n x = c := fun z => by
    by_cases h : Root E n a z
    · obtain ⟨x, hx, hk⟩ := id h
      exact ⟨⟨_, off_iff.1 hk⟩, fun _ => ⟨x, hx, rfl⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose c hc using key
  let w : grp n a → F := fun g => Classical.epsilon fun w => Root E n a w ∧ c w = g
  refine ⟨univ.image fun p : grp n a × rootsOfUnity n F => ((p.2 : Fˣ) : F) * w p.1,
    card_image_le.trans ?_, fun z hz => ?_⟩
  · rw [card_univ, Fintype.card_prod, mul_comm, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul (card_rootsOfUnity F n) (card_le_bnd hn ha)
  · obtain ⟨hw, e⟩ : Root E n a (w (c z)) ∧ c (w (c z)) = c z :=
      Classical.epsilon_spec (p := fun w => Root E n a w ∧ c w = c z) ⟨z, hz, rfl⟩
    obtain ⟨x, hx, ex⟩ := hc z hz
    obtain ⟨y, hy, ey⟩ := hc _ hw
    have hw0 : w (c z) ≠ 0 := fun h0 => by
      rw [h0, zero_pow hn.ne'] at hy; exact y.ne_zero ((map_eq_zero _).1 hy)
    obtain ⟨b, ζ, eb⟩ := exists_ratio hn hw0 hx hy (by rw [ex, ey, e])
    exact ⟨_, mem_image_of_mem _ (mem_univ (c z, ζ)), b, eb.trans (mul_assoc _ _ _)⟩

/-- A projectively rational matrix of determinant one normalizing `End M` off `a` is a root
times a rational matrix. -/
theorem exists_root {M : Submodule (𝓞 E) (Fin n → E)} (hM : IsLat M) (hn : 0 < n)
    {u : (Mt n F)ˣ} (hd : (u : Mt n F).det = 1) (hu : ProjRat E u)
    (hloc : ∀ v : Pl E, a ∉ v.asIdeal → ∀ X, Pres M v X → ∃ X', Pres M v X' ∧ cj u (up X) = up X') :
    ∃ (z : F) (h : Mt n E), Root E n a z ∧ (u : Mt n F) = z • up h := by
  obtain ⟨z, h, h', hz, h1, h2, h3⟩ := exists_smul_up hn hu
  obtain ⟨e, h0⟩ := pow_eq_of_smul hd h1
  refine ⟨z, h, ⟨(Units.mk0 _ h0)⁻¹, e, Off.inv (Off.of_val fun v hv => ?_)⟩, h1⟩
  obtain ⟨T⟩ := nonempty_LB hM v
  obtain ⟨c, hc, ec⟩ := T.exists_val_det hn h3 fun X hX => by
    obtain ⟨X', hX', e'⟩ := hloc v hv X hX
    rwa [up_inj ((cj_eq_of_smul hz h1 h2 X).symm.trans e')]
  exact ⟨Units.mk0 c hc, ec⟩

/-- The same for `ProjOff`. -/
theorem ProjOff.exists_root (hn : 0 < n) {X Y : Mt n F} (hP : ProjOff E a X Y) :
    ∃ (z : F) (h : Mt n E), Root E n a z ∧ X = z • up h := by
  let u : (Mt n F)ˣ := ⟨X, Y, hP.1, mul_eq_one_comm.1 hP.1⟩
  have hu : ProjRat E u := fun Z => rat_iff.2 fun i l => by
    have : cj u (up Z) i l = ∑ k, ∑ j, X i j * Y k l * algebraMap E F (Z j k) := by
      change (X * up Z * Y : Mt n F) i l = _
      simp only [Matrix.mul_apply, sum_mul, map_apply]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    rw [this]
    exact sum_mem fun k _ => sum_mem fun j _ => mul_mem
      (let ⟨c, hc, _⟩ := hP.2.2 i j k l; ⟨c, hc⟩) ⟨_, rfl⟩
  obtain ⟨z, h, h', hz, h1, h2, h3⟩ := exists_smul_up hn hu
  obtain ⟨e, h0⟩ := pow_eq_of_smul (u := X) hP.2.1 h1
  refine ⟨z, h, ⟨(Units.mk0 _ h0)⁻¹, e, Off.inv (Off.of_val fun v hv => ?_)⟩, h1⟩
  obtain ⟨c, hc, ec⟩ := exists_val_det (v := v) hn h3 fun i j k l => by
    obtain ⟨c, hc, hle⟩ := hP.2.2 i j k l
    have e1 : (up h : Mt n F) i j * (up h' : Mt n F) k l = X i j * Y k l := by
      change _ = (u : Mt n F) i j * ((u⁻¹ : (Mt n F)ˣ) : Mt n F) k l
      rw [h1, h2, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_mul_mul_comm, mul_inv_cancel₀ hz, one_mul]
    rw [show h i j * h' k l = c from (algebraMap E F).injective (by rw [map_mul, hc]; exact e1)]
    exact hle v hv
  exact ⟨Units.mk0 c hc, ec⟩

end Root

/-! ### The index -/

section Idx

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {Y : Type*} [Group Y]

variable (E) in
/-- The elements of `Y` with entries in `E` on every block. -/
def ratSub (ρ : ∀ i, Y →* (Mt (n i) F)ˣ) : Subgroup Y where
  carrier := {y | ∀ i, Rat E (ρ i y : Mt (n i) F)}
  one_mem' i := ⟨1, by rw [map_one, up_one]; rfl⟩
  mul_mem' hx hy i := by rw [map_mul, Units.val_mul]; exact (hx i).mul (hy i)
  inv_mem' hx i := by rw [map_inv]; exact (hx i).inv

theorem mem_ratSub {ρ : ∀ i, Y →* (Mt (n i) F)ˣ} {y : Y} :
    y ∈ ratSub E ρ ↔ ∀ i, Rat E (ρ i y : Mt (n i) F) := Iff.rfl

/-- **Index from roots.** -/
theorem index_le_of_root {a : 𝓞 E} (ha : a ≠ 0) (hn : ∀ i, 0 < n i)
    (ρ : ∀ i, Y →* (Mt (n i) F)ˣ)
    (h : ∀ i y, ∃ (z : F) (h : Mt (n i) E), Root E (n i) a z ∧ (ρ i y : Mt (n i) F) = z • up h)
    (H : Subgroup Y) (hH : ratSub E ρ ≤ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i, n i * bnd (n i) a := by
  choose S hS hS' using fun i => exists_root_reps' (F := F) (hn i) ha
  choose z h hz e using h
  choose w hw b eb using fun i y => hS' i (z i y) (hz i y)
  obtain ⟨h0, h1⟩ := index_le_of_label H (Q := ∀ i, S i) (fun y i => ⟨w i y, hw i y⟩)
    fun y y' eq => hH fun i => by
      have eq' : w i y = w i y' := congrArg Subtype.val (congrFun eq i)
      have hb : algebraMap E F (b i y) ≠ 0 := fun h0 => by
        obtain ⟨x, hx, -⟩ := hz i y
        rw [eb i y, h0, zero_mul, zero_pow (hn i).ne'] at hx
        exact x.ne_zero ((map_eq_zero _).1 hx)
      have : (ρ i y' : Mt (n i) F) = (ρ i y : Mt (n i) F) *
          up ((b i y' / b i y) • ((h i y)⁻¹ * h i y')) := by
        have hi : h i y * (h i y)⁻¹ = 1 := by
          refine mul_nonsing_inv _ (IsUnit.mk0 _ fun h0 => ?_)
          have := ((isUnit_iff_isUnit_det _).1 (ρ i y).isUnit).ne_zero
          rw [e, det_smul, up_det, h0, map_zero, mul_zero] at this; exact this rfl
        rw [e i y, e i y', up_smul, up_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← up_mul,
          hi, up_one, one_mul, smul_smul, eb i y, eb i y', eq', map_div₀]
        congr 1; field_simp
      rw [map_mul, map_inv, Units.val_mul, this, Units.inv_mul_cancel_left]
      exact ⟨_, rfl⟩
  rw [Nat.card_pi] at h1
  exact ⟨h0, h1.trans (prod_le_prod' fun i _ => by simpa using hS i)⟩

theorem one_le_size (a : 𝓞 E) : 1 ≤ size a := by
  have hd : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
  have hD : (1 : ℝ) ≤ |(discr E : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero E)
  have := log_natCast_nonneg (nrmA a)
  have := log_nonneg hD
  unfold size; linarith

/-- Logarithmic form of the bound, uniform in the number and sizes of the blocks. -/
theorem exists_log_le (R N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E]
    (ι : Type) [Fintype ι] (n : ι → ℕ) (a : 𝓞 E) (m : ℕ), Fintype.card ι ≤ R →
    (∀ i, 0 < n i ∧ n i ≤ N) → a ≠ 0 → m ≠ 0 → m ≤ ∏ i, n i * bnd (n i) a →
    log m ≤ C * size a := by
  obtain ⟨C, hC, h⟩ := exists_log_bnd_le N
  refine ⟨R * (N + C), by positivity, fun E _ _ ι _ n a m hR hn ha hm0 hm => ?_⟩
  have hs := one_le_size a
  have hpos : ∀ i, 0 < n i * bnd (n i) a := fun i => Nat.mul_pos (hn i).1 (bnd_pos (hn i).1 ha)
  refine (log_le_log (by positivity) (Nat.cast_le.2 hm)).trans ?_
  rw [Nat.cast_prod, log_prod fun i _ => by exact_mod_cast (hpos i).ne', mul_assoc]
  refine (sum_le_card_nsmul _ _ ((N + C) * size a) fun i _ => ?_).trans ?_
  · have h1 : (1 : ℝ) ≤ n i := by exact_mod_cast (hn i).1
    have h2 : (n i : ℝ) ≤ N := by exact_mod_cast (hn i).2
    have h3 : (0 : ℝ) < bnd (n i) a := by exact_mod_cast bnd_pos (hn i).1 ha
    rw [Nat.cast_mul, log_mul (by linarith) h3.ne', add_mul]
    exact add_le_add ((log_le_self (by linarith)).trans
      (h2.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hs))) (h E _ a (hn i).1 (hn i).2 ha)
  · rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (by positivity)

/-- **Uniform exponent.** -/
theorem pow_mem_ratSub {N : ℕ} (hn : ∀ i, 0 < n i ∧ n i ≤ N) (ρ : ∀ i, Y →* (Mt (n i) F)ˣ)
    (hd : ∀ i y, (ρ i y : Mt (n i) F).det = 1) (hu : ∀ i y, ProjRat E (ρ i y)) (y : Y) :
    y ^ N.factorial ∈ ratSub E ρ := fun i => by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (hn i).1 (hn i).2
  rw [map_pow, Units.val_pow_eq_pow_val, hk, pow_mul]
  exact ((hu i y).pow (hn i).1 (hd i y)).pow k

/-- **The lifting index**, explicit form. `H` is any subgroup containing the rational
elements, for instance `ratSub E ρ` itself. -/
theorem index_le_of_norm {a : 𝓞 E} (ha : a ≠ 0) (hn : ∀ i, 0 < n i)
    {M : ∀ i, Submodule (𝓞 E) (Fin (n i) → E)} {A : ∀ i, Submodule (𝓞 E) (Mt (n i) E)}
    (hM : ∀ i, IsLat (M i)) (hA : ∀ i, ∀ v : Pl E, a ∉ v.asIdeal → EndAt (M i) (A i) v)
    (ρ : ∀ i, Y →* (Mt (n i) F)ˣ) (hd : ∀ i y, (ρ i y : Mt (n i) F).det = 1)
    (hu : ∀ i y, Norm (A i) (ρ i y)) (H : Subgroup Y) (hH : ratSub E ρ ≤ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i, n i * bnd (n i) a := by
  obtain ⟨v, hv⟩ := exists_good ha
  refine index_le_of_root ha hn ρ (fun i y => exists_root (hM i) (hn i) (hd i y)
    ((hu i y).projRat (hM i) (hA i v hv)) fun w hw X hX => ?_) H hH
  obtain ⟨X', hX', e⟩ := (hu i y).loc ((hA i w hw X).2 hX)
  exact ⟨X', (hA i w hw X').1 hX', e⟩

/-- **The quantitative lifting index.** For at most `R` blocks of sizes in `[1, N]`, the
rational elements of a group of block matrices of determinant one normalizing orders that are
`End (M i)` off `a` have index with logarithm at most `C * Sel.size a`, and `e`-th powers are
rational. -/
theorem exists_lift_bound (R N : ℕ) : ∃ (e : ℕ) (C : ℝ), 0 < e ∧ 0 ≤ C ∧
    ∀ (E F : Type) [Field E] [NumberField E] [Field F] [Algebra E F]
      (ι : Type) [Fintype ι] (n : ι → ℕ) (a : 𝓞 E)
      (M : ∀ i, Submodule (𝓞 E) (Fin (n i) → E)) (A : ∀ i, Submodule (𝓞 E) (Mt (n i) E))
      (Y : Type) [Group Y] (ρ : ∀ i, Y →* (Mt (n i) F)ˣ) (H : Subgroup Y),
      Fintype.card ι ≤ R → (∀ i, 0 < n i ∧ n i ≤ N) → a ≠ 0 → (∀ i, IsLat (M i)) →
      (∀ i, ∀ v : Pl E, a ∉ v.asIdeal → EndAt (M i) (A i) v) →
      (∀ i y, (ρ i y : Mt (n i) F).det = 1) → (∀ i y, Norm (A i) (ρ i y)) → ratSub E ρ ≤ H →
      H.index ≠ 0 ∧ log H.index ≤ C * size a ∧ ∀ y : Y, y ^ e ∈ ratSub E ρ := by
  obtain ⟨C, hC, h⟩ := exists_log_le R N
  refine ⟨N.factorial, C, N.factorial_pos, hC,
    fun E F _ _ _ _ ι _ n a M A Y _ ρ H hR hn ha hM hA hd hu hH => ?_⟩
  obtain ⟨h0, h1⟩ := index_le_of_norm ha (fun i => (hn i).1) hM hA ρ hd hu H hH
  obtain ⟨v, hv⟩ := exists_good ha
  exact ⟨h0, h E ι n a _ hR hn ha h0 h1, pow_mem_ratSub hn ρ hd fun i y =>
    (hu i y).projRat (hM i) (hA i v hv)⟩

end Idx

end

end GapTheory.Lift
