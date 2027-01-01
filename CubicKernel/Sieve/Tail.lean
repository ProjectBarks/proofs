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
public import CubicKernel.Sieve.Emb
public import CubicKernel.Sieve.Roots
public import CubicKernel.Zeta.Geom

@[expose] public section

/-! # Schmidt's bound for the number of cubic fields -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NNReal

variable {L : Type} [Field L] [NumberField L]

/-- Minkowski: a generator with one conjugate below `1` and the others below `2 B`. -/
theorem Emb.exists_small (E : Emb L) {B : ℕ} (hB : 1 ≤ B) (hD : |(discr L : ℝ)| ≤ (B : ℝ) ^ 4) :
    ∃ θ : 𝓞 L, θ ≠ 0 ∧ |E.v 0 θ| < 1 ∧ ∀ i, |E.v i θ| < 4 * B := by
  classical
  let g : InfinitePlace L → ℝ≥0 := fun w => if w = E.pl 0 then 1 else 4 * B
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hmult : ∀ i, mult (E.pl i) = 1 := fun i =>
    IsReal.mult_eq_one (isReal_mk_iff.2 (isReal_cplx _))
  have hvol : minkowskiBound L ↑1 < MeasureTheory.volume (convexBodyLT L g) := by
    rw [convexBodyLT_volume]
    have hprod : ∏ w, g w ^ mult w = (4 * B) * (4 * B) := by
      rw [← Fintype.prod_bijective E.pl ⟨E.pl_inj, E.pl_surj⟩ (fun i => g (E.pl i) ^ mult (E.pl i))
        _ fun _ => rfl, Fin.prod_univ_three]
      have n1 : E.pl 1 ≠ E.pl 0 := E.pl_inj.ne (by decide)
      have n2 : E.pl 2 ≠ E.pl 0 := E.pl_inj.ne (by decide)
      simp [hmult, g, n1, n2]
    rw [hprod]
    have hle : (minkowskiBound L ↑1).toReal ≤ 8 * (B : ℝ) ^ 2 := by
      simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank, E.deg]
      rw [Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
      have h1 : Real.sqrt |(discr L : ℝ)| ≤ (B : ℝ) ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, ENNReal.toReal_one,
        one_mul]
      calc _ ≤ 1 * (B : ℝ) ^ 2 * 2 ^ 3 := by gcongr
        _ = _ := by ring
    rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top L _).ne, ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
      (hle.trans_lt ?_)
    have h8 : (1 : ℝ) ≤ convexBodyLTFactor L := by exact_mod_cast one_le_convexBodyLTFactor L
    push_cast
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by positivity) h8)
    nlinarith
  obtain ⟨θ, h0, hθ⟩ := exists_ne_zero_mem_ringOfIntegers_lt L hvol
  have hb : ∀ i, |E.v i θ| < g (E.pl i) := fun i => by rw [← E.pl_apply]; exact hθ _
  refine ⟨θ, h0, by simpa [g] using hb 0, fun i => ?_⟩
  refine (hb i).trans_le ?_
  simp only [g]; split_ifs
  · push_cast; linarith
  · simp

/-- The box of keys. -/
def keys (B : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(12 * B : ℤ)) (12 * B) ×ˢ Icc (-(24 * B ^ 2 : ℤ)) (24 * B ^ 2) ×ˢ
    Icc (-(16 * B ^ 2 : ℤ)) (16 * B ^ 2)

theorem card_keys (B : ℕ) (hB : 1 ≤ B) : (keys B).card ≤ 25 * 49 * 33 * B ^ 5 := by
  simp only [keys, card_product, Int.card_Icc]
  have e1 : (12 * (B : ℤ) + 1 - -(12 * B)).toNat = 24 * B + 1 := by omega
  have e2 : (24 * (B : ℤ) ^ 2 + 1 - -(24 * B ^ 2)).toNat = 48 * B ^ 2 + 1 := by
    rw [show (24 * (B : ℤ) ^ 2 + 1 - -(24 * B ^ 2)) = ((48 * B ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl
  have e3 : (16 * (B : ℤ) ^ 2 + 1 - -(16 * B ^ 2)).toNat = 32 * B ^ 2 + 1 := by
    rw [show (16 * (B : ℤ) ^ 2 + 1 - -(16 * B ^ 2)) = ((32 * B ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl
  rw [e1, e2, e3]
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  calc _ ≤ (25 * B) * ((49 * B ^ 2) * (33 * B ^ 2)) := by gcongr <;> omega
    _ = _ := by ring

theorem mem_Icc_of_abs {n m : ℤ} (h : |(n : ℝ)| ≤ m) : n ∈ Icc (-m) m :=
  mem_Icc.2 (abs_le.1 (by exact_mod_cast h))

/-- Schmidt: a generator whose cubic has small coefficients. -/
theorem Emb.exists_key (E : Emb L) {B : ℕ} (hB : 1 ≤ B) (hD : |(discr L : ℝ)| ≤ (B : ℝ) ^ 4) :
    ∃ κ ∈ keys B, ∃ θ : 𝓞 L, NoRoot κ.1 κ.2.1 κ.2.2 ∧ cub (κ.1 : 𝓞 L) κ.2.1 κ.2.2 θ = 0 := by
  obtain ⟨θ, h0, hθ0, hθ⟩ := E.exists_small hB hD
  obtain ⟨a, b, c, hno, hr⟩ := exists_gen E.deg θ fun n hn => by
    subst hn
    rw [map_intCast] at hθ0
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hθ0)
    exact h0 (by rw [this]; simp)
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno (cub_coe hr)
  simp only [Emb.tr, Emb.md, Emb.nm] at ha hb hc
  simp only [Emb.v_apply] at hθ0 hθ
  have h1 := (hθ 1).le
  have h2 := (hθ 2).le
  have h0' := hθ0.le
  generalize E.σ 0 θ = x at *
  generalize E.σ 1 θ = y at *
  generalize E.σ 2 θ = z at *
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have mxy : |x * y| ≤ 1 * (4 * B) := by rw [abs_mul]; gcongr
  have mxz : |x * z| ≤ 1 * (4 * B) := by rw [abs_mul]; gcongr
  have myz : |y * z| ≤ (4 * B) * (4 * B) := by rw [abs_mul]; gcongr
  have mxyz : |x * y * z| ≤ 1 * (4 * B) * (4 * B) := by rw [abs_mul]; gcongr
  refine ⟨(a, b, c), ?_, θ, hno, hr⟩
  simp only [keys, mem_product]
  refine ⟨mem_Icc_of_abs ?_, mem_Icc_of_abs ?_, mem_Icc_of_abs ?_⟩
  · change |(a : ℝ)| ≤ _
    rw [ha, abs_neg]; push_cast
    rw [abs_le] at *; refine ⟨by linarith, by linarith⟩
  · change |(b : ℝ)| ≤ _
    rw [hb]; push_cast
    rw [abs_le] at *; refine ⟨by nlinarith, by nlinarith⟩
  · change |(c : ℝ)| ≤ _
    rw [hc, abs_neg]; push_cast; linarith

/-! ### Packing in one field -/

/-- A real number in the range of the roots. -/
def InR (X x : ℝ) : Prop := (-4 * X < x ∧ x < 0) ∨ (0 < x ∧ x * X ^ 2 < 1)

def scl (X x : ℝ) : ℝ := if x < 0 then x / X + 4 else x * X ^ 2 + 6

theorem scl_mem {X x : ℝ} (hX : 0 < X) (h : InR X x) : 0 ≤ scl X x ∧ scl X x < 8 := by
  unfold scl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h2]
    have : -4 < x / X := (lt_div_iff₀ hX).2 h1
    have : x / X < 0 := div_neg_of_neg_of_pos h2 hX
    constructor <;> linarith
  · rw [if_neg h1.not_gt]
    have : 0 < x * X ^ 2 := by positivity
    constructor <;> linarith

/-- The mesh at `x`. -/
def mesh (X x : ℝ) : ℝ := if x < 0 then X else (X ^ 2)⁻¹

theorem close_of_scl {X x y : ℝ} (hX : 0 < X) (hx : InR X x) (hy : InR X y)
    (h : |scl X x - scl X y| < 1) : |x - y| < mesh X x := by
  rw [abs_lt] at h
  unfold scl at h; unfold mesh
  rcases hx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hy with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · simp only [a2, b2, ↓reduceIte] at h ⊢
    have : |(x - y) / X| < 1 := by rw [sub_div, abs_lt]; constructor <;> linarith
    rwa [abs_div, abs_of_pos hX, div_lt_one hX] at this
  · rw [if_pos a2, if_neg b1.not_gt] at h
    have : x / X < 0 := div_neg_of_neg_of_pos a2 hX
    have : 0 < y * X ^ 2 := by positivity
    linarith
  · rw [if_neg a1.not_gt, if_pos b2] at h
    have : y / X < 0 := div_neg_of_neg_of_pos b2 hX
    have : 0 < x * X ^ 2 := by positivity
    linarith
  · simp only [a1.not_gt, b1.not_gt, ↓reduceIte] at h ⊢
    have : |x - y| * X ^ 2 < 1 := by
      rw [← abs_of_pos (pow_pos hX 2), ← abs_mul, sub_mul, abs_lt]; constructor <;> linarith
    rw [← one_div, lt_div_iff₀ (by positivity)]; exact this

theorem mesh_pos {X : ℝ} (hX : 0 < X) (x : ℝ) : 0 < mesh X x := by
  unfold mesh; split_ifs <;> positivity

theorem mesh_le {X : ℝ} (hX : 1 ≤ X) (x : ℝ) : mesh X x ≤ X := by
  unfold mesh; split_ifs
  · exact le_rfl
  · exact (inv_le_one_of_one_le₀ (one_le_pow₀ hX)).trans hX

theorem mesh_prod {X x y z : ℝ} (hX : 1 ≤ X) (hx : InR X x) (hy : InR X y) (hz : InR X z)
    (h : x * y * z = 1) : mesh X x * mesh X y * mesh X z ≤ 1 := by
  have hX0 : 0 < X := by linarith
  have e : X * X * (X ^ 2)⁻¹ = 1 := by field_simp
  have pos : ∀ w, 0 < w → mesh X w = (X ^ 2)⁻¹ := fun w hw => if_neg hw.not_gt
  have mm : ∀ v w, mesh X v * mesh X w ≤ X * X := fun v w =>
    mul_le_mul (mesh_le hX v) (mesh_le hX w) (mesh_pos hX0 w).le hX0.le
  have hi : (0 : ℝ) ≤ (X ^ 2)⁻¹ := by positivity
  rw [← e]
  rcases hx with ⟨-, hx⟩ | ⟨hx, -⟩
  · rcases hy with ⟨-, hy⟩ | ⟨hy, -⟩
    · rcases hz with ⟨-, hz⟩ | ⟨hz, -⟩
      · have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx hy) hz; linarith
      · rw [pos z hz]; exact mul_le_mul_of_nonneg_right (mm x y) hi
    · rw [pos y hy, mul_right_comm]; exact mul_le_mul_of_nonneg_right (mm x z) hi
  · rw [pos x hx, mul_assoc, mul_comm]; exact mul_le_mul_of_nonneg_right (mm y z) hi

/-- `t` is a root of `f = x³ + b x² + c x - 1` in the region. -/
def IsT (X : ℝ) (bc : ℤ × ℤ) (t : 𝓞 L) : Prop :=
  InRegion X bc.1 bc.2 ∧ NoRoot bc.1 bc.2 (-1) ∧ cub (bc.1 : 𝓞 L) bc.2 (-1 : ℤ) t = 0

theorem Loc.inR {X r₁ r₂ r₃ x : ℝ} (hX : 100 ≤ X) (h : Loc X r₁ r₂ r₃)
    (hx : x = r₁ ∨ x = r₂ ∨ x = r₃) : InR X x := by
  obtain ⟨a1, a2, b1, b2, c1, c2⟩ := h
  rcases hx with rfl | rfl | rfl
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨c1, c2⟩

theorem IsT.inR {X : ℝ} (hX : 100 ≤ X) {bc : ℤ × ℤ} {t : 𝓞 L} (h : IsT X bc t) (E : Emb L)
    (i : Fin 3) : InR X (E.v i t) := by
  obtain ⟨r₁, r₂, r₃, hl, hb, hc, hd⟩ := exists_loc hX h.1
  have := map_cub_int (E.v i) h.2.2
  rw [Int.cast_neg, Int.cast_one, hb, hc, hd] at this
  exact hl.inR hX (root_cases this)

theorem IsT.coeffs {X : ℝ} {bc : ℤ × ℤ} {t : 𝓞 L} (h : IsT X bc t) (E : Emb L) :
    (bc.1 : ℝ) = -E.tr t ∧ (bc.2 : ℝ) = E.md t ∧ ((-1 : ℤ) : ℝ) = -E.nm t :=
  E.coeffs h.2.1 (cub_coe h.2.2)

/-- One field carries boundedly many members. -/
theorem card_le_of_field {X : ℝ} (hX : 100 ≤ X) (E : Emb L) (T : Finset (ℤ × ℤ))
    (hT : ∀ bc ∈ T, ∃ t : 𝓞 L, IsT X bc t) : T.card ≤ 8 ^ 3 := by
  classical
  choose! t ht using hT
  have hX0 : 0 < X := by linarith
  have := Zeta.card_le_grid T (fun bc i => scl X (E.v i (t bc))) 8
    (fun bc hbc i => by simpa using scl_mem hX0 ((ht bc hbc).inR hX E i)) ?_
  · simpa using this
  intro bc hbc bc' hbc' hcl
  have A := ht bc hbc
  have A' := ht bc' hbc'
  obtain ⟨a1, a2, a3⟩ := A.coeffs E
  obtain ⟨b1, b2, -⟩ := A'.coeffs E
  have hn : E.v 0 (t bc) * E.v 1 (t bc) * E.v 2 (t bc) = 1 := by
    change E.nm (t bc) = 1; push_cast at a3; linarith
  have hm := mesh_prod (by linarith) (A.inR hX E 0) (A.inR hX E 1) (A.inR hX E 2) hn
  have d := fun i => close_of_scl hX0 (A.inR hX E i) (A'.inR hX E i) (hcl i)
  have heq : t bc = t bc' := sub_eq_zero.1 (E.eq_zero_of_nm_lt (x := t bc - t bc') (by
    change |E.v 0 (t bc - t bc') * E.v 1 (t bc - t bc') * E.v 2 (t bc - t bc')| < 1
    simp only [map_sub, abs_mul]
    refine lt_of_lt_of_le ?_ hm
    have p := fun i => mesh_pos hX0 (E.v i (t bc))
    have p0 := p 0; have p1 := p 1; have p2 := p 2
    exact mul_lt_mul'' (mul_lt_mul'' (d 0) (d 1) (abs_nonneg _) (abs_nonneg _)) (d 2)
      (by positivity) (abs_nonneg _)))
  rw [heq] at a1 a2
  exact Prod.ext (by exact_mod_cast a1.trans b1.symm) (by exact_mod_cast a2.trans b2.symm)

/-- `(bc)` comes from a field of discriminant at most `B⁴`. -/
def Small (X : ℝ) (B : ℕ) (bc : ℤ × ℤ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Emb L) (t : 𝓞 L),
    IsT X bc t ∧ |(discr L : ℝ)| ≤ (B : ℝ) ^ 4

/-- `(bc)` comes from a field generated by a root of the cubic `κ`. -/
def Keyed (X : ℝ) (κ : ℤ × ℤ × ℤ) (bc : ℤ × ℤ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Emb L) (t θ : 𝓞 L),
    IsT X bc t ∧ NoRoot κ.1 κ.2.1 κ.2.2 ∧ cub (κ.1 : 𝓞 L) κ.2.1 κ.2.2 θ = 0

theorem Small.keyed {X : ℝ} {B : ℕ} (hB : 1 ≤ B) {bc : ℤ × ℤ} (h : Small X B bc) :
    ∃ κ ∈ keys B, Keyed X κ bc := by
  obtain ⟨L, _, _, E, t, ht, hD⟩ := h
  obtain ⟨κ, hκ, θ, hno, hθ⟩ := E.exists_key hB hD
  exact ⟨κ, hκ, L, _, _, E, t, θ, ht, hno, hθ⟩

/-- The tail bound. -/
theorem card_small_le {X : ℝ} (hX : 100 ≤ X) {B : ℕ} (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ bc ∈ T, Small X B bc) : T.card ≤ 8 ^ 3 * (25 * 49 * 33 * B ^ 5) := by
  classical
  choose! κ hκ hk using fun bc h => (hT bc h).keyed hB
  have hsub : T.image κ ⊆ keys B := fun k hk' => by
    obtain ⟨bc, hbc, rfl⟩ := mem_image.1 hk'; exact hκ bc hbc
  refine (card_le_mul_card_image (f := κ) T (8 ^ 3) fun k hk' => ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_keys B hB)))
  obtain ⟨bc₀, h₀, rfl⟩ := mem_image.1 hk'
  obtain ⟨L, _, _, E, -, θ₀, -, -, hθ₀⟩ := hk bc₀ h₀
  refine card_le_of_field hX E _ fun bc hbc => ?_
  obtain ⟨hbc, e⟩ := mem_filter.1 hbc
  obtain ⟨L', _, _, E', t, θ, ht, hno, hθ⟩ := e ▸ hk bc hbc
  obtain ⟨φ, -⟩ := exists_hom E'.deg hno (cub_coe hθ) (cub_coe hθ₀)
  exact ⟨RingOfIntegers.mapRingHom φ.toRingHom t, ht.1, ht.2.1, map_cub_int _ ht.2.2⟩

end

end CubicKernel.Arith.Sv
