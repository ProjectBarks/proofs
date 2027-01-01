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

public import OddDegreeKernel.Example.Cyclic

/-!
# Existence of a central division algebra of degree five over `ℚ`

The cyclic algebra attached to the real subfield of `ℚ(ζ₁₁)`, cut out by
`x⁵ + x⁴ - 4x³ - 3x² + 3x + 1`, and the parameter `2`, which is inert in that field.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace LayerPart.Ex.Example

open Polynomial AdjoinRoot

/-- The minimal polynomial of `2 cos (2π/11)`. -/
def f {R : Type*} [CommRing R] (x : R) : R := x ^ 5 + x ^ 4 - 4 * x ^ 3 - 3 * x ^ 2 + 3 * x + 1

theorem map_f {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x : R) : g (f x) = f (g x) := by
  simp [f, map_ofNat]

theorem f_sq {R : Type*} [CommRing R] {θ : R} (h : f θ = 0) : f (θ ^ 2 - 2) = 0 := by
  unfold f at *
  linear_combination (θ ^ 5 - θ ^ 4 - 4 * θ ^ 3 + 3 * θ ^ 2 + 3 * θ - 1) * h

theorem five_sq {R : Type*} [CommRing R] (s : R →+* R) {θ : R} (h : f θ = 0)
    (hs : s θ = θ ^ 2 - 2) : s^[5] θ = θ := by
  unfold f at h
  have h2 : s (θ ^ 2 - 2) = θ ^ 4 - 4 * θ ^ 2 + 2 := by
    simp only [map_sub, map_pow, map_ofNat, hs]; ring
  have h3 : s (θ ^ 4 - 4 * θ ^ 2 + 2) = θ ^ 3 - 3 * θ := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hs]
    linear_combination (θ ^ 3 - θ ^ 2 - 3 * θ + 2) * h
  have h4 : s (θ ^ 3 - 3 * θ) = -θ ^ 4 - θ ^ 3 + 3 * θ ^ 2 + 2 * θ - 1 := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, hs]
    linear_combination (θ - 1) * h
  have h5 : s (-θ ^ 4 - θ ^ 3 + 3 * θ ^ 2 + 2 * θ - 1) = θ := by
    simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, hs]
    linear_combination (-θ ^ 3 + θ ^ 2 + 2 * θ - 1) * h
  show s (s (s (s (s θ)))) = θ
  rw [hs, h2, h3, h4, h5]

/-- The polynomial. -/
def P : ℤ[X] := f X

theorem P_monic : P.Monic := by unfold P f; monicity!

theorem P_deg : P.natDegree = 5 := by unfold P f; compute_degree!

theorem eval₂_P {R : Type*} [CommRing R] (g : ℤ →+* R) (x : R) : P.eval₂ g x = f x := by
  rw [← coe_eval₂RingHom, P, map_f, coe_eval₂RingHom, eval₂_X]

theorem map_P {R : Type*} [CommRing R] (g : ℤ →+* R) : P.map g = f X := by
  rw [← coe_mapRingHom, P, map_f, coe_mapRingHom, map_X]

theorem eval_P {R : Type*} [CommRing R] (g : ℤ →+* R) (x : R) : (P.map g).eval x = f x := by
  rw [eval_map, eval₂_P]

theorem irr_two : Irreducible (P.map (Int.castRingHom (ZMod 2))) := by
  set p := P.map (Int.castRingHom (ZMod 2)) with hp
  have hm : p.Monic := P_monic.map _
  have hd : p.natDegree = 5 := by rw [hp, P_monic.natDegree_map, P_deg]
  have hroot : ∀ x : ZMod 2, ¬ p.IsRoot x := by
    intro x hx
    rw [IsRoot, hp, eval_P] at hx
    revert x; unfold f; decide
  rw [hm.irreducible_iff_lt_natDegree_lt (fun h => by simp [h] at hd), hd]
  intro q hq hqd hdvd
  have hq' : q.natDegree = 1 ∨ q.natDegree = 2 := by simp at hqd; omega
  rcases hq' with h1 | h2
  · rw [hq.eq_X_add_C h1, ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot] at hdvd
    exact hroot _ hdvd
  have hc : q.coeff 2 = 1 := by have := hq.coeff_natDegree; rwa [h2] at this
  have hqe : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
    simp [Finset.sum_range_succ, hc]; ring
  have key : ∀ a b : ZMod 2, (a = 1 ∧ b = 1) ∨ ∃ x : ZMod 2, x ^ 2 + a * x + b = 0 := by decide
  rcases key (q.coeff 1) (q.coeff 0) with ⟨ha, hb⟩ | ⟨x, hx⟩
  · rw [hqe, ha, hb] at hdvd
    have h1 : q ∣ 1 := by
      rw [hqe, ha, hb]
      have : (1 : (ZMod 2)[X]) = p - (X ^ 3 + X) * (X ^ 2 + C 1 * X + C 1) := by
        have two : (2 : (ZMod 2)[X]) = 0 := by
          rw [← C_ofNat, show (2 : ZMod 2) = 0 from rfl, C_0]
        rw [hp, map_P, f, C_1]
        linear_combination (3 * X ^ 3 + 2 * X ^ 2 - X) * two
      rw [this]; exact dvd_sub hdvd (dvd_mul_left _ _)
    exact not_isUnit_of_natDegree_pos q (by omega) (isUnit_of_dvd_one h1)
  · apply hroot x
    refine eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ?_
    rw [hqe]; simpa using hx

instance : Fact (Irreducible (P.map (Int.castRingHom (ZMod 2)))) := ⟨irr_two⟩

instance : Fact (Irreducible (P.map (algebraMap ℤ ℚ))) :=
  ⟨(P_monic.irreducible_iff_irreducible_map_fraction_map).1
    (P_monic.irreducible_of_irreducible_map _ _ irr_two)⟩

/-- The order `ℤ[θ]`. -/
abbrev W := AdjoinRoot P
/-- The field `ℚ(θ)`. -/
abbrev L := AdjoinRoot (P.map (algebraMap ℤ ℚ))
/-- The residue field. -/
abbrev F := AdjoinRoot (P.map (Int.castRingHom (ZMod 2)))

def ι : W →+* L := AdjoinRoot.map _ P _ dvd_rfl
def red : W →+* F := AdjoinRoot.map _ P _ dvd_rfl

theorem map_mk' {R : Type*} [CommRing R] (g : ℤ →+* R) (q : ℤ[X]) :
    AdjoinRoot.map g P (P.map g) dvd_rfl (mk P q) = mk _ (q.map g) := by
  rw [AdjoinRoot.map, lift_mk, ← eval₂_map, ← aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]

theorem f_W : f (root P) = 0 := by rw [← eval₂_P (of P), eval₂_root]

theorem f_L : f (root (P.map (algebraMap ℤ ℚ))) = 0 := by
  have := congrArg ι f_W
  rwa [map_f, map_zero, ι, map_root] at this

def sW : W →+* W := lift (of P) (root P ^ 2 - 2) (by rw [eval₂_P]; exact f_sq f_W)

def sL : L →ₐ[ℚ] L := liftAlgHom _ (Algebra.ofId ℚ L) (root _ ^ 2 - 2) (by
  rw [eval₂_map, eval₂_P]; exact f_sq f_L)

theorem sW_root : sW (root P) = root P ^ 2 - 2 := lift_root _
theorem sL_root : sL (root _) = root _ ^ 2 - 2 := liftAlgHom_root _ _ _ _

/-- Iterating a ring endomorphism. -/
def pw {R : Type*} [CommRing R] (s : R →+* R) : ℕ → R →+* R
  | 0 => RingHom.id R
  | n + 1 => s.comp (pw s n)

theorem pw_apply {R : Type*} [CommRing R] (s : R →+* R) (n : ℕ) (x : R) : pw s n x = s^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pw, RingHom.comp_apply, ih, Function.iterate_succ_apply']

theorem oW (w : W) : sW^[5] w = w := by
  have : pw sW 5 = RingHom.id W := ringHom_ext (RingHom.ext_int _ _) (by
    rw [pw_apply]; exact five_sq sW f_W sW_root)
  rw [← pw_apply, this, RingHom.id_apply]

theorem oL (x : L) : sL^[5] x = x := by
  have : pw sL.toRingHom 5 = RingHom.id L := ringHom_ext (RingHom.ext_rat _ _) (by
    rw [pw_apply]; exact five_sq sL.toRingHom f_L sL_root)
  exact (pw_apply sL.toRingHom 5 x).symm.trans (by rw [this, RingHom.id_apply])

theorem hι (w : W) : ι (sW w) = sL (ι w) := by
  have : ι.comp sW = sL.toRingHom.comp ι := ringHom_ext (RingHom.ext_int _ _) (by
    show ι (sW (root P)) = sL (ι (root P))
    rw [sW_root, ι, map_root, sL_root]; simp [map_ofNat])
  exact congr($this w)

/-- The reduced representative. -/
def rep : W →ₗ[ℤ] ℤ[X] := modByMonicHom P_monic

theorem mk_rep (w : W) : mk P (rep w) = w := mk_leftInverse P_monic w

theorem rep_mk (q : ℤ[X]) : rep (mk P q) = q %ₘ P := rfl

theorem dvd_of_map {R : Type*} [CommRing R] (g : ℤ →+* R) {w : W}
    (h : AdjoinRoot.map g P (P.map g) dvd_rfl (w) = 0) : (rep w).map g = 0 := by
  rw [← mk_rep w, map_mk', mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (P_monic.map g),
    ← map_modByMonic g P_monic, ← rep_mk, mk_rep] at h
  exact h

theorem ι_inj : Function.Injective ι := by
  refine (injective_iff_map_eq_zero ι).2 fun w h => ?_
  have := dvd_of_map _ h
  rw [Polynomial.map_eq_zero_iff (algebraMap ℤ ℚ).injective_int] at this
  rw [← mk_rep w, this, map_zero]

theorem ker (w : W) (h : red w = 0) : ∃ v, w = 2 * v := by
  have := dvd_of_map _ h
  obtain ⟨q, hq⟩ : C (2 : ℤ) ∣ rep w := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    have := congrArg (fun q => q.coeff i) this
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using this
  exact ⟨mk P q, by rw [← mk_rep w, hq, map_mul, map_ofNat, map_ofNat]⟩

theorem two_F : red 2 = 0 := by
  rw [map_ofNat, ← map_ofNat (of (P.map (Int.castRingHom (ZMod 2)))) 2,
    show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem rep_two (v : W) : rep (2 * v) = C 2 * rep v := by
  rw [show (2 : W) * v = (2 : ℤ) • v by rw [zsmul_eq_mul]; rfl, map_smul, smul_eq_C_mul]

theorem descend (n : ℕ) : ∀ (w : Fin 5 → W) (r : Fin 5) (i : ℕ), (rep (w r)).coeff i ≠ 0 →
    ((rep (w r)).coeff i).natAbs = n →
    ∃ (c : ℚ) (v : Fin 5 → W), (∀ t, ι (v t) = c * ι (w t)) ∧ ∃ t, red (v t) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w r i hi hn
  by_cases h : ∃ t, red (w t) ≠ 0
  · exact ⟨1, w, by simp, h⟩
  push Not at h
  choose v hv using fun t => ker _ (h t)
  rw [hv r, rep_two, coeff_C_mul] at hi hn
  obtain ⟨c, u, hu, hu'⟩ := ih _ (by rw [Int.natAbs_mul] at hn; simp at hn; omega) v r i
    (right_ne_zero_of_mul hi) rfl
  refine ⟨c / 2, u, fun t => ?_, hu'⟩
  rw [hu, hv t, map_mul, map_ofNat]; push_cast; ring

theorem clear_den (x : L) : ∃ (b : ℤ) (w : W), b ≠ 0 ∧ ι w = b * x := by
  induction x using AdjoinRoot.induction_on with | ih q =>
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  refine ⟨b, mk P (IsLocalization.integerNormalization (nonZeroDivisors ℤ) q), nonZeroDivisors.ne_zero hb, ?_⟩
  rw [ι, map_mk', hq, zsmul_eq_mul, map_mul, map_intCast]

theorem prim (x : Fin 5 → L) (hx : x ≠ 0) : ∃ (c : ℚ) (w : Fin 5 → W),
    (∀ r, ι (w r) = c * x r) ∧ ∃ r, red (w r) ≠ 0 := by
  choose b w hb hw using fun r => clear_den (x r)
  set B : ℤ := ∏ r, b r with hB
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => hb r
  choose d hd using fun r => (Finset.dvd_prod_of_mem b (Finset.mem_univ r) : b r ∣ B)
  let u : Fin 5 → W := fun r => d r * w r
  have hu : ∀ r, ι (u r) = B * x r := fun r => by
    have : B = b r * d r := hd r
    simp only [u, map_mul, map_intCast, hw, this]; push_cast; ring
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hx
  have : rep (u r) ≠ 0 := fun h0 => by
    have : u r = 0 := by rw [← mk_rep (u r), h0, map_zero]
    have := hu r
    rw [‹u r = 0›, map_zero] at this
    exact mul_ne_zero (Int.cast_ne_zero.2 hB0) hr this.symm
  obtain ⟨i, hi⟩ : ∃ i, (rep (u r)).coeff i ≠ 0 := by
    by_contra h; push Not at h; exact this (AddMonoidAlgebra.ext (Finsupp.ext h))
  obtain ⟨c, v, hv, hv'⟩ := descend _ u r i hi rfl
  exact ⟨c * B, v, fun t => by rw [hv, hu]; push_cast; ring, hv'⟩

theorem sL_ne : sL (root _) ≠ root _ := by
  rw [sL_root]
  intro h
  have : P.map (algebraMap ℤ ℚ) ∣ X ^ 2 - 2 - X := by
    rw [← mk_eq_zero]; simp only [map_sub, map_pow, map_ofNat, mk_X, h, sub_self]
  have := natDegree_le_of_dvd this (fun h0 => by
    have := congrArg (eval 0) h0; simp at this)
  rw [P_monic.natDegree_map, P_deg] at this
  have h2 : (X ^ 2 - 2 - X : ℚ[X]).natDegree ≤ 2 := by compute_degree
  omega

end LayerPart.Ex.Example

namespace LayerPart.Ex

open Example in
/-- There is a central division algebra of degree five over `ℚ`. -/
theorem exists_quintic_division_algebra : ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 25 :=
  Cyclic.exists_division sL oL sW red ι
    (by rw [(AdjoinRoot.powerBasis' (P_monic.map _)).finrank, AdjoinRoot.powerBasis'_dim,
      P_monic.natDegree_map, P_deg]) sL_ne ker two_F oW hι ι_inj prim

/-- The existence clause of the headline statement. -/
theorem exists_example : ∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Odd n ∧ 5 ≤ n ∧ Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = n ^ 2 := by
  obtain ⟨D, _, _, hc, hd⟩ := exists_quintic_division_algebra
  exact ⟨5, D, inferInstance, inferInstance, by decide, le_rfl, hc, hd⟩

end LayerPart.Ex
end
