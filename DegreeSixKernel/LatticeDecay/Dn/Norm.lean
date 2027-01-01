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
public import DegreeSixKernel.LatticeDecay.Dn.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Comparison of local depth with the order, and the reduced norm. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Polynomial DegreeSixKernel KernelCore Module

section Coord

variable {Z : Setup} {v : (ZPl Z)} {m : ℕ} {x : Z.D}

variable (Z) in
/-- A basis of `D`. -/
abbrev bas : Basis (Fin (finrank ℚ Z.D)) ℚ Z.D := finBasis ℚ Z.D

variable (Z) in
/-- A denominator comparing `O` with the lattice spanned by the basis. -/
theorem exists_cmp : ∃ M : ℕ, M ≠ 0 ∧ (∀ i, (M : ℚ) • bas Z i ∈ Z.O) ∧
    ∀ y ∈ Z.O, ∀ i, ∃ a : 𝓞 ℚ, (M : ℚ) * (bas Z).repr y i = a := by
  obtain ⟨M₁, h₁, hb⟩ := exists_den_fintype' (bas Z)
  obtain ⟨S, hS⟩ := Z.maxO.1.fg
  obtain ⟨M₂, h₂, hc⟩ := exists_nat_den_fintype fun p : S × Fin (finrank ℚ Z.D) =>
    (bas Z).repr p.1 p.2
  refine ⟨M₁ * M₂, mul_ne_zero h₁ h₂, fun i => ?_, fun y hy i => ?_⟩
  · rw [Nat.cast_mul, mul_comm, mul_smul]; exact nat_smul_mem _ (hb i)
  have hy' : y ∈ Submodule.span ℤ (S : Set Z.D) := hS ▸ hy
  clear hy
  suffices ∃ a : 𝓞 ℚ, (M₂ : ℚ) * (bas Z).repr y i = a by
    obtain ⟨a, ha⟩ := this
    exact ⟨M₁ * a, by rw [Nat.cast_mul, mul_assoc, ha]; push_cast; rfl⟩
  induction hy' using Submodule.span_induction with
  | mem y hy => exact hc (⟨y, hy⟩, i)
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy; obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, Finsupp.add_apply, mul_add, ha, hb]; push_cast; rfl⟩
  | smul c y _ hy =>
    obtain ⟨a, ha⟩ := hy
    exact ⟨c * a, by rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul, mul_left_comm, ha]; push_cast; rfl⟩

theorem dp_coord {M : ℕ} (hM : ∀ y ∈ Z.O, ∀ i, ∃ a : 𝓞 ℚ, (M : ℚ) * (bas Z).repr y i = a)
    (hx : Nr v m x) (i : Fin (finrank ℚ Z.D)) : Dp v m ((M : ℚ) * (bas Z).repr x i) := by
  let f : Z.Dv v → Kv v := fun y => algebraMap ℚ (Kv v) M * ((bas Z).baseChange (Kv v)).repr y i
  have hf : ∀ y : Z.D, f (Z.loc v y) = algebraMap ℚ (Kv v) (M * (bas Z).repr y i) := fun y => by
    change _ * ((bas Z).baseChange (Kv v)).repr (1 ⊗ₜ y) i = _
    rw [Basis.baseChange_repr_tmul, map_mul, ← Algebra.algebraMap_eq_smul_one]
  rw [← vdeep_k, ← hf]
  refine inOv_ind (P := fun y => VDeep v m (f y)) hx (fun r hr y hy => ?_) ?_ ?_ ?_
  · obtain ⟨a, ha⟩ := hM y hy i
    have : f (r • Z.loc v y) = r * f (Z.loc v y) := by simp only [f, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [this, hf, ha, vdeep_iff, map_mul, valued_k]
    exact (mul_le_of_le_one_right' (vl_int_le v a)).trans hr
  · simp [f, VDeep]
  · intro y z hy hz
    simp only [f, map_add, Finsupp.add_apply, mul_add]; exact Valuation.map_add_le _ hy hz
  · intro y hy
    simp only [f, map_neg, Finsupp.neg_apply, mul_neg, VDeep, Valuation.map_neg]; exact hy

/-- Separation. -/
theorem exists_not_nr (v : (ZPl Z)) (hx : x ≠ 0) : ∃ m, ¬ Nr v m x := by
  obtain ⟨M, hM, -, hc⟩ := exists_cmp Z
  obtain ⟨i, hi⟩ : ∃ i, (bas Z).repr x i ≠ 0 := by
    by_contra h; push Not at h; exact hx ((bas Z).repr.map_eq_zero_iff.1 (Finsupp.ext h))
  obtain ⟨m, hm⟩ := exists_not_dp v (mul_ne_zero (Nat.cast_ne_zero.2 hM) hi)
  exact ⟨m, fun h => hm (dp_coord hc h i)⟩

/-- Locally integral elements are integral up to a fixed factor and a denominator prime
to `v`. -/
theorem exists_extract (Z : Setup) : ∃ M : ℕ, M ≠ 0 ∧ ∀ (v : (ZPl Z)) (x : Z.D), Nr v 0 x →
    ∃ d : 𝓞 ℚ, d ∉ v.asIdeal ∧ ((d : ℚ) * M) • x ∈ Z.O := by
  obtain ⟨M, hM, hb, hc⟩ := exists_cmp Z
  refine ⟨M * M, mul_ne_zero hM hM, fun v x hx => ?_⟩
  obtain ⟨d, hd, h⟩ := exists_den_fintype _ fun i => dp_zero_iff.1 (dp_coord hc hx i)
  refine ⟨d, hd, ?_⟩
  rw [← (bas Z).sum_repr x, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨a, ha⟩ := h i
  rw [smul_smul, show (d : ℚ) * ((M * M : ℕ) : ℚ) * (bas Z).repr x i =
    (d * (M * (bas Z).repr x i)) * M by push_cast; ring, ha, mul_smul]
  exact int_smul_mem a (hb i)

end Coord

/-! ### The reduced norm -/

section Norm

variable {Z : Setup} (hO : OrderApi Z)

theorem hasChar_unique {x : Z.D} {f g : ℚ[X]} (hf : Z.HasChar x f) (hg : Z.HasChar x g) :
    f = g := Polynomial.map_injective _ (algebraMap ℚ _).injective (hf.symm.trans hg)

/-- The reduced characteristic polynomial. -/
def ch (x : Z.D) : ℚ[X] := (hO.char x).choose

theorem hasChar_ch (x : Z.D) : Z.HasChar x (ch hO x) := (hO.char x).choose_spec

theorem ch_eq {x : Z.D} {f : ℚ[X]} (hf : Z.HasChar x f) : ch hO x = f :=
  hasChar_unique (hasChar_ch hO x) hf

theorem ch_map (x : Z.D) : (ch hO x).map (algebraMap ℚ _) = (Z.φ x).charpoly :=
  (hasChar_ch hO x).symm

theorem ch_monic (x : Z.D) : (ch hO x).Monic :=
  monic_of_injective (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    (ch_map hO x ▸ Matrix.charpoly_monic _)

theorem ch_natDegree (x : Z.D) : (ch hO x).natDegree = Z.n := by
  rw [← natDegree_map (algebraMap ℚ (AlgebraicClosure ℚ)), ch_map, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- The reduced norm. -/
def nr (x : Z.D) : ℚ := (-1) ^ Z.n * (ch hO x).coeff 0

theorem nr_map (x : Z.D) : algebraMap ℚ (AlgebraicClosure ℚ) (nr hO x) = (Z.φ x).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← ch_map hO, nr,
    coeff_map, map_mul, map_pow, map_neg, map_one]

theorem nr_eq_iff {x : Z.D} {a : ℚ} :
    nr hO x = a ↔ (Z.φ x).det = algebraMap ℚ (AlgebraicClosure ℚ) a := by
  rw [← nr_map hO, (algebraMap ℚ _).injective.eq_iff]

theorem nr_mul (x y : Z.D) : nr hO (x * y) = nr hO x * nr hO y := by
  rw [nr_eq_iff, map_mul, map_mul, Matrix.det_mul, nr_map, nr_map]
theorem nr_one : nr hO 1 = 1 := by rw [nr_eq_iff, map_one, map_one, Matrix.det_one]
theorem nr_pow (x : Z.D) (j : ℕ) : nr hO (x ^ j) = nr hO x ^ j := by
  rw [nr_eq_iff, map_pow, map_pow, Matrix.det_pow, nr_map]
theorem nr_smul (a : ℚ) (x : Z.D) : nr hO (a • x) = a ^ Z.n * nr hO x := by
  rw [Algebra.smul_def, nr_mul]
  congr 1
  rw [nr_eq_iff, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]; simp
theorem nr_val (g : Z.G) : nr hO (val g) = 1 := by rw [nr_eq_iff, map_one]; exact g.2
theorem nr_inv (x : Z.D) : nr hO x⁻¹ = (nr hO x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : nr hO 0 = 0 := by
      rw [nr_eq_iff, map_zero, map_zero]
      have : Nonempty (Fin Z.n) := ⟨⟨0, by have := Z.five_le; omega⟩⟩
      exact Matrix.det_zero
    rw [inv_zero, this, inv_zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← nr_mul, inv_mul_cancel₀ hx, nr_one])
theorem nr_ne_zero {x : Z.D} (hx : x ≠ 0) : nr hO x ≠ 0 := fun h => by
  have := nr_mul hO x x⁻¹; rw [mul_inv_cancel₀ hx, nr_one, h, zero_mul] at this
  exact one_ne_zero this

/-- The element `x^n / nr x` of `G(k)`. -/
def nrm1 (x : Z.D) (hx : x ≠ 0) : Z.G :=
  ⟨Units.mk0 ((nr hO x)⁻¹ • x ^ Z.n) (smul_ne_zero (inv_ne_zero (nr_ne_zero hO hx))
    (pow_ne_zero _ hx)), by
    change (Z.φ ((nr hO x)⁻¹ • x ^ Z.n)).det = 1
    rw [← nr_map hO, nr_smul, nr_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (nr_ne_zero hO hx)),
      map_one]⟩

theorem val_nrm1 (x : Z.D) (hx : x ≠ 0) : val (nrm1 hO x hx) = (nr hO x)⁻¹ • x ^ Z.n := rfl

theorem val_pow (g : Z.G) (j : ℕ) : val (g ^ j) = val g ^ j := rfl
theorem val_mul (g h : Z.G) : val (g * h) = val g * val h := rfl
theorem val_inv (g : Z.G) : val g⁻¹ = (val g)⁻¹ := Units.val_inv_eq_inv_val _
theorem val_one : val (1 : Z.G) = 1 := rfl
theorem G_ext {g h : Z.G} (e : val g = val h) : g = h := Subtype.ext (Units.ext e)

theorem nrm1_val (g : Z.G) (h : val g ≠ 0) : nrm1 hO (val g) h = g ^ Z.n :=
  G_ext (by rw [val_nrm1, nr_val, inv_one, one_smul, val_pow])

theorem nrm1_mul {x y : Z.D} (hx : x ≠ 0) (hy : y ≠ 0) (h : Commute x y) :
    nrm1 hO (x * y) (mul_ne_zero hx hy) = nrm1 hO x hx * nrm1 hO y hy :=
  G_ext (by rw [val_mul, val_nrm1, val_nrm1, val_nrm1, nr_mul, mul_inv, h.mul_pow,
    smul_mul_smul_comm])

theorem nrm1_pow {x : Z.D} (hx : x ≠ 0) (j : ℕ) :
    nrm1 hO (x ^ j) (pow_ne_zero _ hx) = nrm1 hO x hx ^ j :=
  G_ext (by rw [val_pow, val_nrm1, val_nrm1, nr_pow, _root_.smul_pow, inv_pow, ← pow_mul, ← pow_mul,
    mul_comm j])

theorem commute_nrm1 {x y : Z.D} (hx : x ≠ 0) (h : Commute x y) : Commute (val (nrm1 hO x hx)) y :=
  (h.pow_left _).smul_left _

/-- `nr (1 + c x)` in terms of the characteristic polynomial of `x`. -/
theorem nr_one_add_smul {c : ℚ} (hc : c ≠ 0) (x : Z.D) :
    nr hO (1 + c • x) = ∑ i ∈ Finset.range (Z.n + 1), (ch hO x).coeff i * (-c) ^ (Z.n - i) := by
  rw [nr_eq_iff]
  set A := Z.φ x
  set b := algebraMap ℚ (AlgebraicClosure ℚ) (-c)
  have hb : b ≠ 0 := (_root_.map_ne_zero _).2 (neg_ne_zero.2 hc)
  have e : Z.φ (1 + c • x) = b • (Matrix.scalar (Fin Z.n) b⁻¹ - A) := by
    rw [smul_sub, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_smul,
      mul_inv_cancel₀ hb, one_smul, map_add, map_one, Algebra.smul_def, map_mul, AlgHom.commutes,
      ← Algebra.smul_def, sub_eq_add_neg, ← neg_smul]
    simp only [b, A, map_neg, neg_neg]
    rw [algebraMap_smul]
  rw [e, Matrix.det_smul, ← Matrix.eval_charpoly, ← ch_map hO, eval_map, eval₂_eq_eval_map,
    eval_eq_sum_range' (n := Z.n + 1) (by rw [natDegree_map, ch_natDegree]; omega),
    Fintype.card_fin, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ Z.n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [coeff_map, map_mul, map_pow, mul_left_comm, inv_pow, ← pow_sub₀ _ hb hi']

theorem exists_int_ch {x : Z.D} (hx : x ∈ Z.O) :
    ∃ f : (𝓞 ℚ)[X], (HasIC Z) x f ∧ ch hO x = intP f := by
  obtain ⟨f, hf⟩ := char_ic hO x hx
  exact ⟨f, hf, ch_eq hO hf.2.2⟩

theorem coeff_intP (f : (𝓞 ℚ)[X]) (i : ℕ) : (intP f).coeff i = (f.coeff i : ℚ) := coeff_map _ _

/-- A uniformizer in `O_k`. -/
def unif (v : (ZPl Z)) : ℚ := ((v.valuation_exists_uniformizer' ℚ).choose : 𝓞 ℚ)

theorem val_unif (v : (ZPl Z)) (j : ℕ) : v.valuation ℚ (unif v ^ j) = WithZero.exp (-(j : ℤ)) := by
  rw [map_pow, unif, (v.valuation_exists_uniformizer' ℚ).choose_spec, ← WithZero.exp_nsmul]
  simp

theorem unif_ne_zero (v : (ZPl Z)) (j : ℕ) : unif v ^ j ≠ 0 := fun h => by
  have := val_unif v j; rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

theorem ordv_unif (v : (ZPl Z)) (j : ℕ) : ordv v (unif v ^ j) = j := by
  rw [ordv, val_unif, WithZero.log_exp]; simp

theorem Nr.of_smul' {v : (ZPl Z)} {m : ℕ} {a : ℚ} {x : Z.D} (ha : a ≠ 0)
    (h1 : v.valuation ℚ a ≤ 1) (h : Nr v (m + ordv v a) (a • x)) : Nr v m x := by
  have : Z.loc v x = algebraMap ℚ (Kv v) a⁻¹ • Z.loc v (a • x) := by
    rw [← loc_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  unfold Nr; rw [this]
  refine inOv_ind (P := fun y => Z.InOv v m (algebraMap ℚ (Kv v) a⁻¹ • y)) h
    (fun s hs b hb => ?_) (by rw [smul_zero]; exact inOv_zero)
    (fun _ _ => by rw [smul_add]; exact inOv_add) (fun _ => by rw [smul_neg]; exact inOv_neg)
  rw [smul_smul]; refine inOv_gen ?_ hb
  rw [vdeep_iff, map_mul, valued_k, map_inv₀, vl_eq_ordv v ha h1,
    inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
  exact hs.trans (WithZero.exp_le_exp.2 (by omega))

theorem dp_unif (v : (ZPl Z)) (j : ℕ) : Dp v j (unif v ^ j) := (val_unif v j).le

theorem inK_toLoc {v : (ZPl Z)} {m : ℕ} {g : Z.G} : Z.InK v m (Z.toLoc v g) ↔ Nr v m (val g - 1) := by
  unfold Nr Setup.InK; rw [map_sub, map_one]; rfl

theorem inK_toLoc_sub (hO : OrderApi Z) {v : (ZPl Z)} {m : ℕ} {g h : Z.G}
    (hg : Z.InK v 0 (Z.toLoc v g)) (H : Nr v m (val h - val g)) :
    Z.InK v m ((Z.toLoc v g)⁻¹ * Z.toLoc v h) :=
  inK_of_sub hO hg (by unfold Nr at H; rw [map_sub] at H; exact H)

theorem sub_of_inK_toLoc {v : (ZPl Z)} {m : ℕ} {g h : Z.G}
    (hg : Z.InK v 0 (Z.toLoc v g)) (H : Z.InK v m ((Z.toLoc v g)⁻¹ * Z.toLoc v h)) :
    Nr v m (val h - val g) := by unfold Nr; rw [map_sub]; exact sub_of_inK hg H

/-- Continuity of the reduced norm at `1`. -/
theorem exists_nr_near (v : (ZPl Z)) : ∃ c : ℕ, ∀ m x, Nr v (m + c) x → Dp v m (nr hO (1 + x) - 1) := by
  obtain ⟨M, hM, hE⟩ := exists_extract Z
  refine ⟨ordN v M, fun m x hx => ?_⟩
  set a := unif v ^ m
  have ha' : a ≠ 0 := unif_ne_zero v m
  have hM' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hx' : Nr v 0 ((a * M)⁻¹ • x) := by
    refine Nr.of_smul hM (Nr.of_smul' ha' (dp_unif v m).le_one ?_)
    rw [smul_smul, smul_smul, show a * M * (a * M)⁻¹ = 1 by field_simp, one_smul, ordv_unif,
      zero_add, add_comm]
    exact hx
  obtain ⟨d, hd, hy⟩ := hE v _ hx'
  have hd1 : v.valuation ℚ (d : ℚ) = 1 := (v.valuation_eq_one_iff_notMem (K := ℚ)).2 hd
  have hd0 : (d : ℚ) ≠ 0 := fun h => by rw [h, map_zero] at hd1; exact zero_ne_one hd1
  set y := ((d : ℚ) * M) • (a * M)⁻¹ • x
  set c : ℚ := a * (d : ℚ)⁻¹
  have hxy : x = c • y := by
    simp only [y, c, smul_smul]
    rw [show a * (d : ℚ)⁻¹ * (d * M * (a * M)⁻¹) = 1 by field_simp, one_smul]
  have hc : Dp v m (-c) := Dp.neg (((dp_unif v m)).mul_le
    (by rw [map_inv₀, hd1, inv_one]))
  obtain ⟨f, ⟨hf, hfn, -⟩, hch⟩ := exists_int_ch hO hy
  rw [hxy, nr_one_add_smul hO (mul_ne_zero ha' (inv_ne_zero hd0)), Finset.sum_range_succ,
    Nat.sub_self, pow_zero, mul_one, ← ch_natDegree hO y, (ch_monic hO y).coeff_natDegree,
    add_sub_cancel_right, ch_natDegree, hch]
  exact Dp.sum fun i hi => (hc.pow' (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))).le_mul
    (by rw [coeff_intP]; exact vl_int_le v _)

/-- Continuity of `x ↦ x^n / nr x` at `1`. -/
theorem exists_nrm1_near (v : (ZPl Z)) (m : ℕ) : ∃ m', ∀ x (hx : x ≠ 0), Nr v m' (x - 1) →
    Z.InK v m (Z.toLoc v (nrm1 hO x hx)) := by
  obtain ⟨c, hc⟩ := exists_nr_near hO v
  refine ⟨m + 1 + c, fun x hx h => ?_⟩
  have h1 := hc (m + 1) _ h
  rw [add_sub_cancel] at h1
  have h2 := (h1.inv_sub_one (Nat.le_add_left _ _)).mono (Nat.le_succ m)
  rw [inK_toLoc, val_nrm1]
  rw [Algebra.smul_def]
  refine Nr.mul_sub_one ?_ ((h.mono (by omega)).pow_sub_one _)
  rw [← map_one (algebraMap ℚ Z.D), ← map_sub]; exact Nr.alg h2

end Norm

end LatticeDecay.Dn
end
end
