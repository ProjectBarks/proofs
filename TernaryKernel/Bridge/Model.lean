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

public import TernaryKernel.Bridge.Chg
public import TernaryKernel.Layers.GroupApi
public import TernaryKernel.Witness.Quad

/-!
# A setup attached to a definite hermitian form over an imaginary quadratic field
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel NumberField
open CoreLib (QA cjQ mapQ gram SUq halfTurn SplitsQ PInt MInt Setup map_gram mapSU)

noncomputable section

/-! ## Quadratic algebras -/

section QA

variable {R : Type} [CommRing R] {δ : ℕ}

theorem cj_re (x : QA R δ) : (cjQ x).re = x.re := rfl
theorem cj_im (x : QA R δ) : (cjQ x).im = -x.im := rfl
theorem mq_re {S : Type} [CommRing S] (f : R →+* S) (x : QA R δ) : (mapQ f x).re = f x.re := rfl
theorem mq_im {S : Type} [CommRing S] (f : R →+* S) (x : QA R δ) : (mapQ f x).im = f x.im := rfl

theorem cj_cj (x : QA R δ) : cjQ (cjQ x) = x := QuadraticAlgebra.ext rfl (neg_neg _)

theorem mq_cj {S : Type} [CommRing S] (f : R →+* S) (x : QA R δ) :
    mapQ f (cjQ x) = cjQ (mapQ f x) := QuadraticAlgebra.ext rfl (map_neg f _)

theorem re_mul' (x y : QA R δ) : (x * y).re = x.re * y.re - δ * (x.im * y.im) := by
  rw [QuadraticAlgebra.re_mul]; ring

theorem im_mul' (x y : QA R δ) : (x * y).im = x.re * y.im + x.im * y.re := by
  rw [QuadraticAlgebra.im_mul]; ring

/-- Evaluation at a square root of `-δ`. -/
def evH {S : Type} [CommRing S] (f : R →+* S) (r : S) (hr : r * r = -(δ : S)) :
    QA R δ →+* S where
  toFun x := f x.re + f x.im * r
  map_one' := by
    change f 1 + f 0 * r = 1; simp
  map_mul' x y := by
    simp only [re_mul', im_mul', map_add, map_sub, map_mul, map_natCast]
    linear_combination (-(f x.im * f y.im)) * hr
  map_zero' := by
    change f 0 + f 0 * r = 0; simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring

end QA

/-! ## Building a setup -/

section Mk

variable {δ b₁ b₂ : ℕ} {p : Place}

theorem pint_iff (q : ℚ) :
    PInt p.prime q ↔ ∀ w : Place, w ≠ p → algebraMap ℚ (Kv w) q ∈ Ov w := by
  have hp := prime_prime p
  have inj : ∀ w : Place, w.prime = p.prime → w = p := fun w h =>
    Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  simp only [rat_mem_Ov_iff]
  constructor
  · rintro ⟨k, a, h⟩ w hw hd
    have : q = Rat.divInt a ((p.prime ^ k : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div, ← h]; push_cast
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))]
    rw [this] at hd
    have h2 : w.prime ∣ p.prime ^ k := hd.trans (Int.ofNat_dvd.1 (Rat.den_dvd a _))
    exact hw (inj w ((Nat.prime_dvd_prime_iff_eq (prime_prime w) hp).1
      ((prime_prime w).dvd_of_dvd_pow h2)))
  · intro h
    have e := Nat.eq_prime_pow_of_unique_prime_dvd (p := p.prime) q.den_nz fun {d} hd hdv => by
      have := h (Rat.HeightOneSpectrum.primesEquiv.symm ⟨d, hd⟩)
      have ed : Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨d, hd⟩ : Place) = d :=
        congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)
      rw [ed] at this
      rw [← ed, not_not.1 (mt this (not_not.2 hdv))]
    refine ⟨q.den.primeFactorsList.length, q.num, ?_⟩
    rw [← Nat.cast_pow, ← e, Rat.den_mul_eq_num]

theorem mint_iff (A : Mat (QA ℚ δ)) : MInt p.prime A ↔ ∀ w : Place, w ≠ p →
    ∀ i j, (A.map (mapQ (algebraMap ℚ (Kv w))) i j).re ∈ Ov w ∧
      (A.map (mapQ (algebraMap ℚ (Kv w))) i j).im ∈ Ov w := by
  simp only [MInt, pint_iff (p := p)]
  exact ⟨fun h w hw i j => ⟨(h i j).1 w hw, (h i j).2 w hw⟩,
    fun h i j => ⟨fun w hw => (h w hw i j).1, fun w hw => (h w hw i j).2⟩⟩

/-- The subring `ℤ_v[√-δ]`. -/
def Oq (v : Place) (δ : ℕ) : Subring (QA (Kv v) δ) where
  carrier := {x | x.re ∈ Ov v ∧ x.im ∈ Ov v}
  mul_mem' {x y} hx hy := by
    refine ⟨?_, ?_⟩
    · rw [re_mul']
      exact sub_mem (mul_mem hx.1 hy.1) (mul_mem (natCast_mem _ _) (mul_mem hx.2 hy.2))
    · rw [im_mul']; exact add_mem (mul_mem hx.1 hy.2) (mul_mem hx.2 hy.1)
  one_mem' := ⟨one_mem _, zero_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem _⟩
  neg_mem' hx := ⟨neg_mem hx.1, neg_mem hx.2⟩

theorem mint_mul {A B : Mat (QA ℚ δ)} (hA : MInt p.prime A) (hB : MInt p.prime B) :
    MInt p.prime (A * B) := (mint_iff _).2 fun w hw i j => by
  rw [Matrix.map_mul, Matrix.mul_apply]
  exact (Oq w δ).sum_mem fun k _ =>
    (Oq w δ).mul_mem ((mint_iff _).1 hA w hw i k) ((mint_iff _).1 hB w hw k j)

theorem mint_one : MInt p.prime (1 : Mat (QA ℚ δ)) := (mint_iff _).2 fun w _ i j => by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
  split_ifs
  exacts [(Oq w δ).one_mem, (Oq w δ).zero_mem]

variable (δ b₁ b₂ p) in
/-- The stabilizer of `ℤ[1/p][√-δ]³`. -/
def gamOf : Subgroup (SUq ℚ δ b₁ b₂) where
  carrier := {g | MInt p.prime (mm g) ∧ MInt p.prime (mm g⁻¹)}
  one_mem' := by
    change MInt _ (mm (1 : SUq ℚ δ b₁ b₂)) ∧ MInt _ (mm (1 : SUq ℚ δ b₁ b₂)⁻¹)
    rw [inv_one]; exact ⟨mint_one, mint_one⟩
  mul_mem' {g h} hg hh := ⟨mint_mul hg.1 hh.1, by
    rw [_root_.mul_inv_rev]; exact mint_mul hh.2 hg.2⟩
  inv_mem' hg := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩

theorem halfTurn_sq {R : Type} [CommRing R] : (halfTurn : Mat R) * halfTurn = 1 := by
  rw [halfTurn, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; fin_cases i <;> simp

theorem map_halfTurn {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (halfTurn : Mat R).map f = halfTurn := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [halfTurn]

variable (δ b₁ b₂) in
/-- The half-turn. -/
def ht : SUq ℚ δ b₁ b₂ := ⟨⟨halfTurn, by simp [halfTurn, Fin.prod_univ_three]⟩, by
  change (halfTurn : Mat (QA ℚ δ)).transpose * gram b₁ b₂ * halfTurn.map cjQ = gram b₁ b₂
  rw [map_halfTurn, halfTurn, gram, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> simp⟩

theorem ht_inv : (ht δ b₁ b₂)⁻¹ = ht δ b₁ b₂ :=
  inv_eq_of_mul_eq_one_right (mm_ext halfTurn_sq)

theorem mint_ht : MInt p.prime (mm (ht δ b₁ b₂)) := (mint_iff _).2 fun w _ i j => by
  change (halfTurn : Mat (QA ℚ δ)).map _ i j ∈ Oq w δ
  rw [map_halfTurn, halfTurn, Matrix.diagonal_apply]
  split_ifs
  · fin_cases i
    · exact one_mem _
    · exact neg_mem (one_mem _)
    · exact neg_mem (one_mem _)
  · exact zero_mem _

/-- A setup with the given parameters. -/
abbrev mkSetup (δ b₁ b₂ : ℕ) (p : Place) (pos : 0 < δ ∧ 0 < b₁ ∧ 0 < b₂) (hs : SplitsQ δ p) :
    Setup where
  δ := δ
  b₁ := b₁
  b₂ := b₂
  p := p
  pos := pos
  splits := hs
  Gam := gamOf δ b₁ b₂ p
  mem_Gam _ := Iff.rfl
  c := ⟨ht δ b₁ b₂, mint_ht, by rw [ht_inv]; exact mint_ht⟩
  c_eq := rfl

end Mk

/-! ## The field -/

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K} {J : Mat K}

/-- The identification of `K` with `ℚ(√-δ)`. -/
def qEquiv {δ : ℕ} (hδ : 0 < δ) (ω : K) (hω : ω ^ 2 = -(δ : K)) (hσ : σ ω = -ω)
    (hgen : ∀ x : K, ∃ a b : ℚ, x = a + b * ω) : K ≃+* QA ℚ δ :=
  (RingEquiv.ofBijective (evH (δ := δ) (Rat.castHom K) ω (by rw [← sq, hω])) ⟨by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change ((x.re : ℚ) : K) + (x.im : K) * ω = 0 at hx
    have hx' := congrArg σ hx
    rw [map_add, map_mul, map_ratCast, map_ratCast, hσ, map_zero] at hx'
    have hω0 : ω ≠ 0 := by
      rintro rfl
      have : (δ : K) = 0 := by linear_combination hω
      exact hδ.ne' (by exact_mod_cast this)
    have h1 : ((x.re : ℚ) : K) = 0 := by linear_combination hx / 2 + hx' / 2
    have h2 : ((x.im : ℚ) : K) * ω = 0 := by linear_combination hx - h1
    exact QuadraticAlgebra.ext (by exact_mod_cast h1)
      (by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hω0),
    fun x => let ⟨a, b, h⟩ := hgen x; ⟨⟨a, b⟩, h.symm⟩⟩).symm

theorem qEquiv_symm {δ : ℕ} (hδ : 0 < δ) (ω : K) (hω : ω ^ 2 = -(δ : K)) (hσ : σ ω = -ω)
    (hgen : ∀ x : K, ∃ a b : ℚ, x = a + b * ω) (x : QA ℚ δ) :
    (qEquiv hδ ω hω hσ hgen).symm x = (x.re : K) + (x.im : K) * ω := rfl

theorem splitsQ_of {δ : ℕ} (φ : K ≃+* QA ℚ δ) {v : Place} (h : Splits K v) : SplitsQ δ v := by
  obtain ⟨f⟩ := h
  refine ⟨(f.comp φ.symm.toRingHom) ⟨0, 1⟩, ?_⟩
  rw [← map_mul, ← map_natCast (f.comp φ.symm.toRingHom), ← map_neg]
  congr 1
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [re_mul']; change _ = -(δ : ℚ); ring
  · rw [im_mul']; change _ = -(0 : ℚ); ring

theorem splits_of {δ : ℕ} (φ : K ≃+* QA ℚ δ) {v : Place} (h : SplitsQ δ v) : Splits K v :=
  let ⟨r, hr⟩ := h
  ⟨(evH (algebraMap ℚ (Kv v)) r hr).comp φ.toRingHom⟩

/-- A setup modelling `SU(K³, J)`. -/
structure Model (σ : K ≃ₐ[ℚ] K) (J : Mat K) (p : Place) where
  Z : Setup
  hp : Z.p = p
  c : Chg (σ : K →+* K) J ℚ Z.δ Z.b₁ Z.b₂

theorem nonempty_model (hK : IsImagQuad K) (hσ : IsConj σ) (hJ : IsDefinite σ J) {p : Place}
    (hp : Splits K p) : Nonempty (Model σ J p) := by
  obtain ⟨δ, ω, hδ, hω, hσω, hgen⟩ := OrbitLib.exists_gen hK hσ
  obtain ⟨B, r, b₁, b₂, hr, h1, h2, hB, hform⟩ :=
    OrbitLib.exists_diag hJ (OrbitLib.conj_conj hK hσ)
  let φ := qEquiv hδ ω hω hσω hgen
  have hcj : ∀ x, φ ((σ : K →+* K) x) = cjQ (φ x) := fun x => by
    obtain ⟨y, rfl⟩ := φ.symm.surjective x
    rw [RingEquiv.apply_symm_apply, ← φ.symm.injective.eq_iff, RingEquiv.symm_apply_apply,
      qEquiv_symm, qEquiv_symm, cj_re, cj_im]
    change σ _ = _
    rw [map_add, map_mul, map_ratCast, map_ratCast, hσω]; push_cast; ring
  refine ⟨⟨mkSetup δ b₁ b₂ p ⟨hδ, h1, h2⟩ (splitsQ_of φ hp), rfl,
    { φ := φ, φ_cj := hcj, B := B.map φ, Bi := B⁻¹.map φ, r := φ r
      B_Bi := ?_, Bi_B := ?_, r_unit := ?_, form := ?_ }⟩⟩
  · rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hB, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hB, Matrix.map_one _ (map_zero _) (map_one _)]
  · exact (IsUnit.mk0 (r : K) (by exact_mod_cast hr)).map φ
  · have e : (B.map φ).map cjQ = (B.map (σ : K →+* K)).map φ :=
      Matrix.ext fun i j => (hcj _).symm
    rw [e, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hform]
    change _ = φ r • (gram b₁ b₂ : Mat (QA ℚ δ))
    rw [← map_gram φ.toRingHom]
    exact Matrix.ext fun i j => map_mul φ _ _

end

end LayerLib.Br
