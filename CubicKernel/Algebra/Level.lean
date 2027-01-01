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
public import CubicKernel.Algebra.Coeff

@[expose] public section

/-! # Integrality of local coefficients and congruence subgroups -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Characteristic polynomials -/

theorem hasChar_iff {x : Z.D} {a b c : ℚ} :
    Z.HasChar x a b c ↔ a = -trd x ∧ b = mid x ∧ c = -nrdQ x := by
  rw [Setup.HasChar, charpoly_rep, cubPoly_eq]
  simp only [eq_ratCast]
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := cubic_inj h
    refine ⟨?_, ?_, ?_⟩
    · exact Rat.cast_injective (α := AlgebraicClosure ℚ) (by push_cast; rw [h1, neg_neg])
    · exact Rat.cast_injective (α := AlgebraicClosure ℚ) h2.symm
    · exact Rat.cast_injective (α := AlgebraicClosure ℚ) (by push_cast; rw [h3, neg_neg])
  · rintro ⟨rfl, rfl, rfl⟩; simp

theorem hasChar (x : Z.D) : Z.HasChar x (-trd x) (mid x) (-nrdQ x) :=
  hasChar_iff.2 ⟨rfl, rfl, rfl⟩

theorem charpoly_of_hasChar {K : Type} [Field K] [Algebra ℚ K] (φ : Z.D →ₐ[ℚ] M3 K)
    {x : Z.D} {a b c : ℚ} (h : Z.HasChar x a b c) : (φ x).charpoly = cubPoly (a : K) (b : K) (c : K) := by
  obtain ⟨rfl, rfl, rfl⟩ := hasChar_iff.1 h
  rw [charpoly_rep, cubPoly_eq]; simp

theorem cub_ratCast {A : Type} [DivisionRing A] [Algebra ℚ A] (a b c : ℚ) (x : A) :
    cub (a : A) (b : A) (c : A) x = aeval x (cubic (-a) b (-c)) := by
  rw [aeval_cubic]; simp [cub, Algebra.smul_def, sub_eq_add_neg]

theorem cayley' {x : Z.D} {a b c : ℚ} (h : Z.HasChar x a b c) : cub (a : Z.D) b c x = 0 := by
  obtain ⟨rfl, rfl, rfl⟩ := hasChar_iff.1 h
  rw [cub_ratCast, neg_neg, neg_neg]; exact aeval_chi x

theorem char_of_root' {x : Z.D} {a b c : ℚ} (hx : NonRat x) (h : cub (a : Z.D) b c x = 0) :
    Z.HasChar x a b c := by
  rw [cub_ratCast] at h
  obtain ⟨h1, h2, h3⟩ := cubic_inj (eq_chi hx (cubic_monic ..) (cubic_natDegree ..) h)
  exact hasChar_iff.2 ⟨by rw [← h1, neg_neg], h2, by rw [← h3, neg_neg]⟩

theorem coeffs_int {x : Z.D} (hx : x ∈ Z.O) :
    ∃ a b c : ℤ, (a : ℚ) = trd x ∧ (b : ℚ) = mid x ∧ (c : ℚ) = nrdQ x :=
  exists_chi_int (isIntegral_of_mem (ord Z) hx)

theorem int_smul_mem {q : ℚ} {z : ℤ} (hz : (z : ℚ) = q) {x : Z.D} (hx : x ∈ Z.O) : q • x ∈ Z.O := by
  rw [← hz, Int.cast_smul_eq_zsmul]; exact Z.O.smul_mem _ hx

theorem pow_mem_O {x : Z.D} (hx : x ∈ Z.O) (n : ℕ) : x ^ n ∈ Z.O := (toSubalg (ord Z)).pow_mem hx n

theorem adj_mem {x : Z.D} (hx : x ∈ Z.O) : adj x ∈ Z.O := by
  obtain ⟨a, b, -, ha, hb, -⟩ := coeffs_int hx
  exact Z.O.add_mem (Z.O.sub_mem (pow_mem_O hx 2) (int_smul_mem ha hx))
    (int_smul_mem hb (ord Z).one_mem)

/-! ## Local coefficients -/

@[simp] theorem trdB_loc (x : Z.D) : trdB (Z.loc v x) = trd x := by
  rw [loc_apply, trdB_tmul]; simp
@[simp] theorem midB_loc (x : Z.D) : midB (Z.loc v x) = mid x := by
  rw [loc_apply, midB_tmul]; simp
@[simp] theorem nrdB_loc (x : Z.D) : nrdB (Z.loc v x) = nrdQ x := by
  rw [loc_apply, nrdB_tmul]; simp

theorem Dp.trd {n : ℤ} {x : Z.Dv v} (hx : Dp v n x) : VDeep v n (trdB x) := by
  rw [← sum_co x, map_sum]
  refine vdeep_sum _ fun i _ ↦ ?_
  obtain ⟨a, -, -, ha, -⟩ := coeffs_int (ob_mem (Z := Z) i)
  rw [map_smul, trdB_loc, ← ha, Rat.cast_intCast]
  exact VDeep.mul0' (hx i) (vdeep_intCast a)

theorem exists_sixth : ∃ k : ℕ, VDeep v (-k) (algebraMap ℚ (Kv v) 6⁻¹) ∧
    VDeep v (-k) (algebraMap ℚ (Kv v) 2⁻¹) := by
  obtain ⟨k, hk⟩ := exists_vdeep_all ![algebraMap ℚ (Kv v) 6⁻¹, algebraMap ℚ (Kv v) 2⁻¹]
  exact ⟨k, hk 0, hk 1⟩

/-- The coefficients are continuous at `0` and bounded on bounded sets. -/
theorem exists_coeffs_bd : ∃ k : ℕ, ∀ (n : ℤ) (x : Z.Dv v), Dp v n x →
    VDeep v (2 * n - k) (midB x) ∧ VDeep v (3 * n - k) (nrdB x) := by
  obtain ⟨k, h6, h2⟩ := exists_sixth (v := v)
  refine ⟨k, fun n x hx ↦ ⟨?_, ?_⟩⟩
  · have a : VDeep v (2 * n) (trdB x ^ 2) := by
      rw [sq, two_mul]; exact VDeep.mul hx.trd hx.trd
    have b : VDeep v (2 * n) (trdB (x ^ 2)) := by
      rw [sq, two_mul]; exact (hx.mul hx).trd
    rw [show 2 * n - k = -k + 2 * n by ring]
    exact VDeep.mul h2 (VDeep.sub a b)
  · have t2 : VDeep v (n + n) (trdB (x ^ 2)) := by rw [sq]; exact (hx.mul hx).trd
    have a : VDeep v (3 * n) (trdB x ^ 3) := by
      rw [pow_three, show 3 * n = n + (n + n) by ring]
      exact VDeep.mul hx.trd (VDeep.mul hx.trd hx.trd)
    have b : VDeep v (3 * n) (3 * trdB x * trdB (x ^ 2)) := by
      rw [show 3 * n = n + (n + n) by ring]
      exact VDeep.mul (VDeep.mul0 (vdeep_ofNat 3) hx.trd) t2
    have c : VDeep v (3 * n) (2 * trdB (x ^ 3)) := by
      rw [pow_three, show 3 * n = n + (n + n) by ring]
      exact VDeep.mul0 (vdeep_ofNat 2) (hx.mul (hx.mul hx)).trd
    rw [show 3 * n - k = -k + 3 * n by ring]
    exact VDeep.mul h6 (VDeep.add (VDeep.sub a b) c)

/-- The coefficients are uniformly continuous on `O ⊗ ℤ_v`. -/
theorem exists_coeffs_cont : ∃ k : ℕ, ∀ (n : ℕ) (x y : Z.Dv v), Dp v 0 x → Dp v n (y - x) →
    VDeep v (n - k) (midB y - midB x) ∧ VDeep v (n - k) (nrdB y - nrdB x) := by
  obtain ⟨k, h6, h2⟩ := exists_sixth (v := v)
  refine ⟨k, fun n x y hx hd ↦ ?_⟩
  have hy : Dp v 0 y := by simpa using (hd.mono (Int.natCast_nonneg n)).add hx
  have mulc : ∀ {a b a' b' : Z.Dv v}, Dp v 0 a → Dp v 0 b' → Dp v n (a' - a) → Dp v n (b' - b) →
      Dp v n (a' * b' - a * b) := fun {a b a' b'} ha hb' h1 h2 ↦ by
    rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by noncomm_ring]
    exact (h1.mul0' hb').add (ha.mul0 h2)
  have mulv : ∀ {a b a' b' : Kv v}, VDeep v 0 a → VDeep v 0 b' → VDeep v n (a' - a) →
      VDeep v n (b' - b) → VDeep v n (a' * b' - a * b) := fun {a b a' b'} ha hb' h1 h2 ↦ by
    rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by ring]
    exact VDeep.add (VDeep.mul0' h1 hb') (VDeep.mul0 ha h2)
  have t1 : VDeep v n (trdB y - trdB x) := by rw [← map_sub]; exact hd.trd
  have d2 : Dp v n (y * y - x * x) := mulc hx hy hd hd
  have t2 : VDeep v n (trdB (y ^ 2) - trdB (x ^ 2)) := by
    rw [← map_sub, sq, sq]; exact d2.trd
  have t3 : VDeep v n (trdB (y ^ 3) - trdB (x ^ 3)) := by
    rw [← map_sub, pow_three, pow_three]; exact (mulc hx (hy.mul' hy) hd d2).trd
  have s2 : VDeep v n (trdB y * trdB y - trdB x * trdB x) := mulv hx.trd hy.trd t1 t1
  constructor
  · rw [midB, midB, ← mul_sub, show (n : ℤ) - k = -k + n by ring]
    refine VDeep.mul h2 ?_
    convert VDeep.sub s2 t2 using 1; ring
  · rw [nrdB_apply, nrdB_apply, ← mul_sub, show (n : ℤ) - k = -k + n by ring]
    refine VDeep.mul h6 ?_
    have s3 := mulv hx.trd (VDeep.mul' hy.trd hy.trd) t1 s2
    have s4 := mulv hx.trd (hy.pow 2).trd t1 t2
    convert VDeep.add (VDeep.sub s3 (VDeep.mul0 (vdeep_ofNat 3) s4))
      (VDeep.mul0 (vdeep_ofNat 2) t3) using 1; ring

theorem Dp.coeffs {x : Z.Dv v} (hx : Dp v 0 x) : VDeep v 0 (midB x) ∧ VDeep v 0 (nrdB x) := by
  obtain ⟨k, hk⟩ := exists_coeffs_cont (Z := Z) (v := v)
  obtain ⟨y, hy, hd⟩ := exists_near hx k
  obtain ⟨h1, h2⟩ := hk k _ _ (dp_loc hy) hd
  obtain ⟨-, b, c, -, hb, hc⟩ := coeffs_int hy
  rw [sub_self, midB_loc, ← hb, Rat.cast_intCast] at h1
  rw [sub_self, nrdB_loc, ← hc, Rat.cast_intCast] at h2
  exact ⟨by simpa using VDeep.add h1 (vdeep_intCast b),
    by simpa using VDeep.add h2 (vdeep_intCast c)⟩

theorem Dp.adj {x : Z.Dv v} (hx : Dp v 0 x) : Dp v 0 (adjB x) :=
  ((hx.pow 2).sub (hx.smul0 hx.trd)).add (Dp.smul0' hx.coeffs.1 dp_one)

/-! ## Local groups -/

@[simp] theorem lval_mul (g h : Z.Gv v) : Z.lval (g * h) = Z.lval g * Z.lval h := rfl
@[simp] theorem lval_one : Z.lval (1 : Z.Gv v) = 1 := rfl
@[simp] theorem lval_toLoc (g : Z.G) : Z.lval (Z.toLoc v g) = Z.loc v (val g) := rfl
theorem lval_mul_inv (g : Z.Gv v) : Z.lval g * Z.lval g⁻¹ = 1 := by rw [← lval_mul]; simp
theorem lval_inv_mul (g : Z.Gv v) : Z.lval g⁻¹ * Z.lval g = 1 := by rw [← lval_mul]; simp
theorem nrdB_lval (g : Z.Gv v) : nrdB (Z.lval g) = 1 := (nrdBase_eq_one_iff _ _).1 g.2
theorem nrdQ_val (g : Z.G) : nrdQ (val g) = 1 := (mem_G_iff _ _).1 g.2

theorem lval_inv (g : Z.Gv v) : Z.lval g⁻¹ = adjB (Z.lval g) := by
  rw [← one_mul (adjB _), ← lval_inv_mul g, mul_assoc, mul_adjB, nrdB_lval, map_one, mul_one]

theorem lval_inj : Function.Injective (Z.lval (v := v)) := fun _ _ h ↦ Subtype.ext (Units.ext h)

/-- The element of `G_v` with underlying element `x`. -/
def mkGv (x : Z.Dv v) (h : nrdB x = 1) : Z.Gv v :=
  ⟨⟨x, adjB x, by rw [mul_adjB, h, map_one], by rw [adjB_mul, h, map_one]⟩,
    (nrdBase_eq_one_iff _ _).2 h⟩

@[simp] theorem lval_mkGv (x : Z.Dv v) (h : nrdB x = 1) : Z.lval (mkGv x h) = x := rfl

/-- The element of `G(ℚ)` with underlying element `x`. -/
def mkG (x : Z.D) (h : nrdQ x = 1) : Z.G :=
  ⟨Units.mk0 x (by rintro rfl; simp at h), (mem_G_iff _ _).2 h⟩

@[simp] theorem val_mkG (x : Z.D) (h : nrdQ x = 1) : val (mkG x h) = x := rfl
@[simp] theorem val_mul (g h : Z.G) : val (g * h) = val g * val h := rfl
@[simp] theorem val_one : val (1 : Z.G) = 1 := rfl
@[simp] theorem val_inv (g : Z.G) : val g⁻¹ = (val g)⁻¹ := Units.val_inv_eq_inv_val _

theorem dp_inv {g : Z.Gv v} (h : Dp v 0 (Z.lval g)) : Dp v 0 (Z.lval g⁻¹) := by
  rw [lval_inv]; exact h.adj

theorem dp_of_inK {n : ℕ} {g : Z.Gv v} (h : Dp v n (Z.lval g - 1)) : Dp v 0 (Z.lval g) := by
  simpa using (h.mono (Int.natCast_nonneg n)).add dp_one

theorem dp_sub_one_inv {n : ℕ} {g : Z.Gv v} (h : Dp v n (Z.lval g - 1)) :
    Dp v n (Z.lval g⁻¹ - 1) := by
  rw [show Z.lval g⁻¹ - 1 = Z.lval g⁻¹ * (1 - Z.lval g) by rw [mul_sub, mul_one, lval_inv_mul]]
  exact (dp_inv (dp_of_inK h)).mul0 (by simpa using h.neg)

theorem dp_sub_one_mul {n : ℕ} {g h : Z.Gv v} (hg : Dp v n (Z.lval g - 1))
    (hh : Dp v n (Z.lval h - 1)) : Dp v n (Z.lval (g * h) - 1) := by
  rw [lval_mul, show Z.lval g * Z.lval h - 1 = Z.lval g * (Z.lval h - 1) + (Z.lval g - 1) by
    noncomm_ring]
  exact ((dp_of_inK hg).mul0 hh).add hg

variable (Z v) in
/-- `K_v(n)` as a subgroup. -/
def Ksub (n : ℕ) : Subgroup (Z.Gv v) where
  carrier := {g | Dp v n (Z.lval g - 1)}
  one_mem' := by simpa using dp_zero (Z := Z) (v := v) n
  mul_mem' := dp_sub_one_mul
  inv_mem' := dp_sub_one_inv

theorem mem_Ksub {n : ℕ} {g : Z.Gv v} : g ∈ Ksub Z v n ↔ Dp v n (Z.lval g - 1) := Iff.rfl

theorem mem_Ksub0 {g : Z.Gv v} : g ∈ Ksub Z v 0 ↔ Dp v 0 (Z.lval g) :=
  ⟨dp_of_inK, fun h ↦ h.sub dp_one⟩

theorem Ksub_anti {m n : ℕ} (h : m ≤ n) : Ksub Z v n ≤ Ksub Z v m :=
  fun _ hg ↦ Dp.mono hg (Int.ofNat_le.2 h)

theorem conj_mem_Ksub {n : ℕ} {c g : Z.Gv v} (hc : c ∈ Ksub Z v 0) (hg : g ∈ Ksub Z v n) :
    c * g * c⁻¹ ∈ Ksub Z v n := by
  rw [mem_Ksub, lval_mul, lval_mul, show Z.lval c * Z.lval g * Z.lval c⁻¹ - 1 =
    Z.lval c * (Z.lval g - 1) * Z.lval c⁻¹ by rw [mul_sub, sub_mul, mul_one, lval_mul_inv]]
  exact ((mem_Ksub0.1 hc).mul0 hg).mul0' (dp_inv (mem_Ksub0.1 hc))

theorem inv_mul_mem_Ksub {n : ℕ} {c g : Z.Gv v} (hc : Dp v 0 (Z.lval c))
    (h : Dp v n (Z.lval g - Z.lval c)) : c⁻¹ * g ∈ Ksub Z v n := by
  rw [mem_Ksub, lval_mul, ← lval_inv_mul c, ← mul_sub]
  exact (dp_inv hc).mul0 h

/-! ## Finiteness of quotients -/

/-- Finitely many elements of `O` meet every class modulo `n`. -/
theorem exists_reps {n : ℕ} (hn : n ≠ 0) : ∃ T : Finset Z.D, ∀ y ∈ Z.O, ∃ t ∈ T, Z.InNO n (y - t) := by
  classical
  have : NeZero n := ⟨hn⟩
  refine ⟨Finset.univ.image fun f : Fin 9 → ZMod n ↦ ∑ i, ((f i).val : ℤ) • ob Z i,
    fun y hy ↦ ?_⟩
  choose z hz using mem_O_iff.1 hy
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun i ↦ (z i : ZMod n)),
    inNO_iff_repr.2 fun i ↦ ?_⟩
  obtain ⟨w, hw⟩ : (n : ℤ) ∣ z i - ((z i : ZMod n).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  refine ⟨w, ?_⟩
  rw [map_sub, Finsupp.sub_apply, ← hz]
  simp only [← Int.cast_smul_eq_zsmul ℚ, Basis.repr_sum_self]
  exact_mod_cast hw.symm

theorem exists_index (n : ℕ) : ∃ T : Finset (Z.Gv v), ∀ g ∈ Ksub Z v 0, ∃ c ∈ T,
    c⁻¹ * g ∈ Ksub Z v n := by
  classical
  obtain ⟨T, hT⟩ := exists_reps (Z := Z) (pow_ne_zero n (prime_prime v).ne_zero)
  let P : Z.D → Z.Gv v → Prop := fun t g ↦ g ∈ Ksub Z v 0 ∧ Dp v n (Z.lval g - Z.loc v t)
  refine ⟨T.image fun t ↦ if h : ∃ g, P t g then h.choose else 1, fun g hg ↦ ?_⟩
  obtain ⟨y, hy, hd⟩ := exists_near (mem_Ksub0.1 hg) n
  obtain ⟨t, ht, w, hw, he⟩ := hT y hy
  have hP : ∃ g, P t g := ⟨g, hg, by
    rw [← sub_add_sub_cancel _ (Z.loc v y), ← map_sub, he, loc_zsmul]
    refine hd.add (Dp.smul0' ?_ (dp_loc hw))
    rw [Int.cast_natCast]; exact (vdeep_natCast_iff _ _).2 dvd_rfl⟩
  refine ⟨hP.choose, Finset.mem_image.2 ⟨t, ht, dite_eq_left hP⟩, ?_⟩
  obtain ⟨hc, hc'⟩ := hP.choose_spec
  have hg' : Dp v n (Z.lval g - Z.loc v t) := by
    rw [← sub_add_sub_cancel _ (Z.loc v y), ← map_sub, he, loc_zsmul]
    refine hd.add (Dp.smul0' ?_ (dp_loc hw))
    rw [Int.cast_natCast]; exact (vdeep_natCast_iff _ _).2 dvd_rfl
  exact inv_mul_mem_Ksub (mem_Ksub0.1 hc) (by simpa using hg'.sub hc')

/-! ## Global groups -/

theorem mem_gamma' (g : Z.G) : g ∈ arith Z.φ Z.maxO.1 ∅ ↔ val g ∈ Z.O := by
  have key : ∀ x : Z.D, InOS Z.O ∅ x ↔ x ∈ Z.O := fun x ↦ by
    constructor
    · rintro ⟨m, ⟨hm, hs⟩, hx⟩
      obtain rfl : m = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hd ↦
        absurd (hs (placeOf p hp) (by simpa using hd)) (by simp)
      simpa using hx
    · exact fun hx ↦ ⟨1, ⟨one_ne_zero, fun v hv ↦
        absurd (Nat.dvd_one.1 hv) (prime_prime v).ne_one⟩, by simpa using hx⟩
  change InOS Z.O ∅ (val g) ∧ InOS Z.O ∅ (val g⁻¹) ↔ _
  rw [key, key, val_inv]
  exact ⟨And.left, fun h ↦ ⟨h, inv_mem_of_nrdQ (ord Z) h (nrdQ_val g)⟩⟩

theorem elt_mem (g : Z.Gamma) : Z.elt g ∈ Z.O := (mem_gamma' _).1 g.2

theorem inNO_iff_Ksub {n : ℕ} (hn : n ≠ 0) (g : Z.G) :
    Z.InNO n (val g - 1) ↔ ∀ v, Z.toLoc v g ∈ Ksub Z v (n.factorization v.prime) := by
  simp [inNO_iff' hn, mem_Ksub]

variable (Z) in
/-- `Γ(n)`. -/
def congSub (n : ℕ) : Subgroup Z.Gamma :=
  (⨅ v : Place, (Ksub Z v (n.factorization v.prime)).comap (Z.toLoc v)).subgroupOf _

theorem mem_congSub {n : ℕ} (hn : n ≠ 0) {g : Z.Gamma} :
    g ∈ congSub Z n ↔ Z.InNO n (Z.elt g - 1) := by
  simp [congSub, inNO_iff_Ksub hn, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]

theorem toLoc_mem_Ksub0 (g : Z.Gamma) : Z.toLoc v g ∈ Ksub Z v 0 :=
  mem_Ksub0.2 (dp_loc (elt_mem g))

theorem congSub_normal {n : ℕ} (hn : n ≠ 0) : (congSub Z n).Normal := ⟨fun g hg c ↦ by
  rw [mem_congSub hn, inNO_iff_Ksub hn] at *
  intro v
  simpa using conj_mem_Ksub (toLoc_mem_Ksub0 c) (hg v)⟩

theorem congSub_finiteIndex {n : ℕ} (hn : n ≠ 0) : (congSub Z n).FiniteIndex := by
  classical
  obtain ⟨T, hT⟩ := exists_reps (Z := Z) hn
  choose t ht ht' using fun g : Z.Gamma ↦ hT _ (elt_mem g)
  let f : Z.Gamma → T := fun g ↦ ⟨t g, ht g⟩
  let s : T → Z.Gamma := fun a ↦ if h : ∃ g, f g = a then h.choose else 1
  have : Finite (Z.Gamma ⧸ congSub Z n) := by
    refine Finite.of_surjective (fun a : T ↦ (QuotientGroup.mk (s a) : Z.Gamma ⧸ congSub Z n))
      fun q ↦ ?_
    induction q using QuotientGroup.induction_on with | H g => ?_
    have h : ∃ g', f g' = f g := ⟨g, rfl⟩
    refine ⟨f g, QuotientGroup.eq.2 ?_⟩
    have hs : f (s (f g)) = f g := by simp only [s, dite_eq_left h]; exact h.choose_spec
    have he : t (s (f g)) = t g := congrArg Subtype.val hs
    rw [mem_congSub hn]
    change Z.InNO n (val ((s (f g) : Z.G)⁻¹ * (g : Z.G)) - 1)
    rw [inNO_iff_Ksub hn]
    intro v
    rw [map_mul, map_inv]
    refine inv_mul_mem_Ksub (dp_loc (elt_mem _)) ?_
    have := ((inNO_iff' hn _).1 (ht' g) v).sub ((inNO_iff' hn _).1 (ht' (s (f g))) v)
    rw [he] at this
    simpa using this
  exact Subgroup.finiteIndex_of_finite_quotient

end

end CubicKernel.Arith
