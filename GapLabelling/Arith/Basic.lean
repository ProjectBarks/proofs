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

public import GapLabelling.Shared.Basic

@[expose] public section

section
/-!
# Arithmetic of `ℤ[s, r]` and its real embedding
-/

noncomputable section

namespace GapLabelling.Arith

open GapLabelling.Shared

/-! ### The root `s` -/

lemma sR_cube : sR ^ 3 = sR + 1 := by
  apply Classical.epsilon_spec (p := fun x : ℝ => x ^ 3 = x + 1)
  have hc : ContinuousOn (fun t : ℝ => t ^ 3 - t - 1) (Set.Icc 1 2) := by fun_prop
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  exact ⟨t, by simp only at ht; linarith⟩

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-! ### `emb` is a ring homomorphism -/

@[simp] lemma emb_zero : emb 0 = 0 := by simp [emb]

@[simp] lemma emb_one : emb oone = 1 := by simp [emb, oone]

@[simp] lemma emb_add (x y : Ord) : emb (x + y) = emb x + emb y := by
  simp only [emb, Pi.add_apply, Int.cast_add]; ring

@[simp] lemma emb_neg (x : Ord) : emb (-x) = -emb x := by
  simp only [emb, Pi.neg_apply, Int.cast_neg]; ring

@[simp] lemma emb_sub (x y : Ord) : emb (x - y) = emb x - emb y := by
  simp only [emb, Pi.sub_apply, Int.cast_sub]; ring

@[simp] lemma emb_smul (n : ℤ) (x : Ord) : emb (n • x) = n * emb x := by
  simp only [emb, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

/-- `emb` as an additive map. -/
def embHom : Ord →+ ℝ where
  toFun := emb
  map_zero' := emb_zero
  map_add' := emb_add

@[simp] lemma embHom_apply (x : Ord) : embHom x = emb x := rfl

@[simp] lemma emb_mul (x y : Ord) : emb (omul x y) = emb x * emb y := by
  simp only [emb, omul, cmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  push_cast
  set t := sR
  set r := Real.sqrt 2
  have h3 : t ^ 3 = t + 1 := sR_cube
  have h2 : r ^ 2 = 2 := sqrt2_sq
  linear_combination
    (-((x 1 : ℝ) * y 2 + x 2 * y 1 + x 2 * y 2 * t)
      - r * ((x 1 : ℝ) * y 5 + x 2 * y 4 + x 2 * y 5 * t + x 4 * y 2 + x 5 * y 1 + x 5 * y 2 * t)
      - 2 * ((x 4 : ℝ) * y 5 + x 5 * y 4 + x 5 * y 5 * t)) * h3
    - ((x 3 : ℝ) + x 4 * t + x 5 * t ^ 2) * ((y 3 : ℝ) + y 4 * t + y 5 * t ^ 2) * h2

/-! ### The cubic subring -/

/-- The norm form of `ℤ[s]`. -/
def cnorm (x y z : ℤ) : ℤ :=
  x ^ 3 + 2 * x ^ 2 * z - x * y ^ 2 - 3 * x * y * z + x * z ^ 2 + y ^ 3 - y * z ^ 2 + z ^ 3

/-- `x + y s + z s²` in `ℝ`. -/
def cemb (x y z : ℤ) : ℝ := x + y * sR + z * sR ^ 2

lemma emb_eq (x : Ord) : emb x = cemb (x 0) (x 1) (x 2) + Real.sqrt 2 * cemb (x 3) (x 4) (x 5) :=
  rfl

lemma cemb_mul_adj (x y z : ℤ) :
    cemb x y z * cemb (x ^ 2 + 2 * x * z - y ^ 2 - y * z + z ^ 2) (-x * y + z ^ 2)
      (-x * z + y ^ 2 - z ^ 2) = cnorm x y z := by
  simp only [cemb, cnorm]; push_cast
  linear_combination ((y : ℝ) * (-x * z + y ^ 2 - z ^ 2) + z * (-x * y + z ^ 2)
    + z * (-x * z + y ^ 2 - z ^ 2) * sR) * sR_cube

lemma cnorm_mod_two : ∀ x y z : ZMod 2,
    x ^ 3 + 2 * x ^ 2 * z - x * y ^ 2 - 3 * x * y * z + x * z ^ 2 + y ^ 3 - y * z ^ 2 + z ^ 3 = 0 →
      x = 0 ∧ y = 0 ∧ z = 0 := by decide

lemma two_dvd_of_cnorm {x y z : ℤ} (h : (2 : ℤ) ∣ cnorm x y z) : 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ w : ℤ, ((w : ZMod 2) = 0) ↔ 2 ∣ w := fun w => by
    exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd w 2
  rw [← key] at h
  simp only [cnorm] at h
  push_cast at h
  simpa only [← key] using cnorm_mod_two _ _ _ h

lemma cnorm_double (x y z : ℤ) : cnorm (2 * x) (2 * y) (2 * z) = 8 * cnorm x y z := by
  unfold cnorm; ring

lemma cnorm_eq_zero_aux (n : ℕ) : ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ n →
    cnorm x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  induction n with
  | zero => intro x y z h _; omega
  | succ n ih =>
    intro x y z hn h
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ :=
      two_dvd_of_cnorm (x := x) (y := y) (z := z) (by rw [h]; exact dvd_zero _)
    rw [cnorm_double] at h
    have := ih x y z (by omega) (by omega)
    omega

lemma cnorm_eq_zero {x y z : ℤ} (h : cnorm x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  cnorm_eq_zero_aux _ x y z le_rfl h

lemma cemb_eq_zero {x y z : ℤ} (h : cemb x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have := cemb_mul_adj x y z
  rw [h, zero_mul, eq_comm] at this
  exact cnorm_eq_zero (by exact_mod_cast this)

lemma sq_ne_eight_sq {m n : ℤ} (hn : n ≠ 0) : m ^ 2 ≠ 8 * n ^ 2 := by
  intro h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h' : (m : ℝ) ^ 2 = 8 * (n : ℝ) ^ 2 := by exact_mod_cast h
  have : ((m : ℝ) / (2 * n) - √2) * ((m : ℝ) / (2 * n) + √2) = 0 := by
    field_simp
    linear_combination h' - 4 * (n : ℝ) ^ 2 * sqrt2_sq
  rcases mul_eq_zero.mp this with h4 | h4
  · exact irrational_sqrt_two.ne_rational m (2 * n) (by push_cast; linarith)
  · exact irrational_sqrt_two.ne_rational (-m) (2 * n) (by push_cast; rw [neg_div]; linarith)

lemma cemb_sq (x y z : ℤ) :
    cemb (x * x + 2 * y * z) (2 * x * y + 2 * y * z + z * z) (2 * x * z + y * y + z * z) =
      cemb x y z ^ 2 := by
  simp only [cemb]; push_cast
  linear_combination (-(2 * (y : ℝ) * z + z * z * sR)) * sR_cube

lemma cnorm_sq (x y z : ℤ) :
    cnorm (x * x + 2 * y * z) (2 * x * y + 2 * y * z + z * z) (2 * x * z + y * y + z * z) =
      cnorm x y z ^ 2 := by
  unfold cnorm; ring

lemma cemb_indep {a b c d e f : ℤ} (h : cemb a b c + Real.sqrt 2 * cemb d e f = 0) :
    (a = 0 ∧ b = 0 ∧ c = 0) ∧ (d = 0 ∧ e = 0 ∧ f = 0) := by
  have hA : cemb a b c = -(Real.sqrt 2 * cemb d e f) := by linarith
  have hsq : cemb (a * a + 2 * b * c - 2 * (d * d + 2 * e * f))
      (2 * a * b + 2 * b * c + c * c - 2 * (2 * d * e + 2 * e * f + f * f))
      (2 * a * c + b * b + c * c - 2 * (2 * d * f + e * e + f * f)) = 0 := by
    have : cemb a b c ^ 2 - 2 * cemb d e f ^ 2 = 0 := by
      rw [hA]; linear_combination cemb d e f ^ 2 * sqrt2_sq
    rw [← cemb_sq, ← cemb_sq] at this
    rw [← this]; simp only [cemb]; push_cast; ring
  obtain ⟨h0, h1, h2⟩ := cemb_eq_zero hsq
  have hN : cnorm a b c ^ 2 = 8 * cnorm d e f ^ 2 := by
    rw [← cnorm_sq, ← cnorm_sq, ← cnorm_double, sub_eq_zero.mp h0, sub_eq_zero.mp h1,
      sub_eq_zero.mp h2]
  by_cases hb : cnorm d e f = 0
  · rw [hb] at hN
    exact ⟨cnorm_eq_zero (by simpa using hN), cnorm_eq_zero hb⟩
  · exact absurd hN (sq_ne_eight_sq hb)

/-! ### Injectivity -/

lemma ext6 {x y : Ord} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3)
    (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y := by
  funext i; fin_cases i <;> assumption

lemma emb_eq_zero {x : Ord} (h : emb x = 0) : x = 0 := by
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩ := cemb_indep ((emb_eq x).symm.trans h)
  exact ext6 h0 h1 h2 h3 h4 h5

lemma emb_injective : Function.Injective emb :=
  (injective_iff_map_eq_zero embHom).mpr fun _ => emb_eq_zero

@[simp] lemma emb_inj {x y : Ord} : emb x = emb y ↔ x = y := emb_injective.eq_iff

@[simp] lemma emb_eq_zero_iff {x : Ord} : emb x = 0 ↔ x = 0 := by
  rw [← emb_zero, emb_inj]

lemma proj_injective : Function.Injective proj := fun _ _ h =>
  Prod.ext (emb_injective (congrArg Prod.fst h)) (emb_injective (congrArg Prod.snd h))

@[simp] lemma proj_add (g h : Lam) : proj (g + h) = proj g + proj h := by simp [proj]
@[simp] lemma proj_sub (g h : Lam) : proj (g - h) = proj g - proj h := by simp [proj]
@[simp] lemma proj_neg (g : Lam) : proj (-g) = -proj g := by simp [proj]
@[simp] lemma proj_zero : proj 0 = 0 := by simp [proj]

/-! ### Ring laws, through the embedding -/

lemma omul_comm (x y : Ord) : omul x y = omul y x := emb_injective (by simp [mul_comm])
lemma omul_assoc (x y z : Ord) : omul (omul x y) z = omul x (omul y z) :=
  emb_injective (by simp [mul_assoc])
@[simp] lemma omul_one (x : Ord) : omul x oone = x := emb_injective (by simp)
@[simp] lemma one_omul (x : Ord) : omul oone x = x := emb_injective (by simp)
@[simp] lemma omul_zero (x : Ord) : omul x 0 = 0 := emb_injective (by simp)
@[simp] lemma zero_omul (x : Ord) : omul 0 x = 0 := emb_injective (by simp)
lemma omul_add (x y z : Ord) : omul x (y + z) = omul x y + omul x z :=
  emb_injective (by simp [mul_add])
lemma add_omul (x y z : Ord) : omul (x + y) z = omul x z + omul y z :=
  emb_injective (by simp [add_mul])
lemma omul_sub (x y z : Ord) : omul x (y - z) = omul x y - omul x z :=
  emb_injective (by simp [mul_sub])
lemma sub_omul (x y z : Ord) : omul (x - y) z = omul x z - omul y z :=
  emb_injective (by simp [sub_mul])
@[simp] lemma omul_neg (x y : Ord) : omul x (-y) = -omul x y := emb_injective (by simp)
@[simp] lemma neg_omul (x y : Ord) : omul (-x) y = -omul x y := emb_injective (by simp)

@[simp] lemma emb_odet (g h : Lam) :
    emb (odet g h) = emb g.1 * emb h.2 - emb g.2 * emb h.1 := by simp [odet]

/-! ### Density -/

lemma emb_int (n : ℤ) : emb ![n, 0, 0, 0, 0, 0] = n := by simp [emb]

/-- `ℤ + ℤ√2` lies in the image of `emb`. -/
lemma emb_zsqrt (m n : ℤ) : emb ![m, 0, 0, n, 0, 0] = m + n * Real.sqrt 2 := by
  simp [emb]; ring

lemma dense_zsqrt : Dense (AddSubgroup.closure {(1 : ℝ), Real.sqrt 2} : Set ℝ) := by
  rw [dense_addSubgroupClosure_pair_iff, one_div]
  exact irrational_sqrt_two.inv

lemma dense_emb : Dense (Set.range emb) := by
  refine dense_zsqrt.mono ?_
  have : AddSubgroup.closure {(1 : ℝ), Real.sqrt 2} ≤ embHom.range := by
    rw [AddSubgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨oone, emb_one⟩
    · exact ⟨![0, 0, 0, 1, 0, 0], by simp [emb]⟩
  exact this

lemma dense_proj : DenseRange proj :=
  DenseRange.prodMap (f := emb) (g := emb) dense_emb dense_emb

/-! ### The nine families -/

@[simp] lemma nrm_castSucc (i : Fin 8) : nrm i.castSucc = (-slope i, oone) := by
  simp [nrm]

@[simp] lemma nrm_last : nrm 8 = (oone, 0) := rfl

@[simp] lemma dir_castSucc (i : Fin 8) : dir i.castSucc = (oone, slope i) := by
  simp [dir]

@[simp] lemma dir_last : dir 8 = (0, oone) := rfl

lemma ellR_castSucc (i : Fin 8) (p : Pl) : ellR i.castSucc p = p.2 - emb (slope i) * p.1 := by
  simp [ellR]; ring

lemma ellR_last (p : Pl) : ellR 8 p = p.1 := by simp [ellR]

@[simp] lemma ellR_proj (i : Fin 9) (g : Lam) : ellR i (proj g) = emb (ell i g) := by
  simp [ellR, proj, ell]

lemma ellR_add (i : Fin 9) (p q : Pl) : ellR i (p + q) = ellR i p + ellR i q := by
  simp [ellR]; ring

lemma ellR_sub (i : Fin 9) (p q : Pl) : ellR i (p - q) = ellR i p - ellR i q := by
  simp [ellR]; ring

lemma continuous_ellR (i : Fin 9) : Continuous (ellR i) := by
  unfold ellR; fun_prop

lemma ell_add (i : Fin 9) (g h : Lam) : ell i (g + h) = ell i g + ell i h :=
  emb_injective (by simp [← ellR_proj, ellR_add])

lemma ell_sub (i : Fin 9) (g h : Lam) : ell i (g - h) = ell i g - ell i h :=
  emb_injective (by simp [← ellR_proj, ellR_sub])

@[simp] lemma ell_stab (i : Fin 9) (a : Ord) : ell i (stab i a) = 0 := by
  apply emb_injective
  rw [← ellR_proj]
  induction i using Fin.lastCases with
  | last => simp [ellR, proj, stab, show Fin.last 8 = (8 : Fin 9) from rfl]
  | cast i => rw [ellR_castSucc]; simp [proj, stab]; ring

/-- `side` transforms correctly under translation. -/
lemma side_add_proj (o : Off) (l : Line) (g : Lam) (p : Pl) :
    side o (l.1, l.2 + ell l.1 g) (p + proj g) = side o l p := by
  simp [side, ellR_add]; ring

end GapLabelling.Arith
end
end
