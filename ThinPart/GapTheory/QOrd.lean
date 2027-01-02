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

public import ThinPart.GapTheory.QLat
public import ThinPart.Quaternion.Algebra.Split
public import ThinPart.Quaternion.Lattice.Arch

@[expose] public section

set_option linter.all false

/-!
# The standard order, the shell of norms and the interface for the supply of labels
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord ofCoord coord_add coord_sub coord_smul coord_ofCoord
  ofCoord_coord forall_coord ext_coord gram_ne_zero qinv mul_qinv qinv_mul nrd_qinv nrd_smul
  mul_star_self star_mul_self' sc_mul mul_sc star_smul' sc_smul)
open GapTheory.QF.Lattice (lmat lmat_mulVec det_lmat_sq)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-! ### Scalars -/

theorem intN (n : ℕ) : IsIntegral ℤ (n : K) := isIntegral_natCast n

theorem intOfNat (n : ℕ) [n.AtLeastTwo] : IsIntegral ℤ (OfNat.ofNat n : K) :=
  isIntegral_natCast n

theorem hsOfNat (n : ℕ) [n.AtLeastTwo] : hs (OfNat.ofNat n : K) = n := hs_natCast n

theorem nrmOfNat (n : ℕ) [n.AtLeastTwo] : nrm (OfNat.ofNat n : K) = (n : ℝ) ^ finrank ℚ K :=
  nrm_natCast n

theorem hs_pow (x : K) (n : ℕ) : hs (x ^ n) ≤ hs x ^ n := by
  refine hs_le_iff.2 fun w => ?_
  rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg w x) (le_hs w x) n

theorem hs_one : hs (1 : K) = 1 := by simpa using hs_natCast (K := K) 1

theorem w_nat (w : InfinitePlace K) (n : ℕ) : w (n : K) = n := by simp

/-- A denominator. -/
theorem exists_den1 (x : K) : ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : K) * x) := by
  obtain ⟨n, hn, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 hn, ?_⟩
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq n with e | e
  · rwa [e, Int.cast_natCast] at h
  · rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at h
    simpa using h.neg

theorem exists_denF {ι : Type} [Fintype ι] (f : ι → K) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, IsIntegral ℤ ((n : K) * f i) := by
  choose n hn h using fun i => exists_den1 (f i)
  refine ⟨∏ i, n i, prod_pos fun i _ => hn i, fun i => ?_⟩
  obtain ⟨m, hm⟩ := dvd_prod_of_mem n (mem_univ i)
  rw [hm, Nat.cast_mul, mul_right_comm]
  exact (h i).mul (intN m)

/-! ### One-dimensional counting -/

/-- The one-dimensional lattice matrix. -/
def m1 (s : K) : Matrix Unit Unit K := fun _ _ => s

theorem m1_det (s : K) : (m1 s).det = s := by
  rw [det_unique]; rfl

theorem m1_mulVec (s : K) (v : Unit → K) : (m1 s *ᵥ v) () = s * v () := by
  simp [m1, mulVec, dotProduct]

theorem sz1 (v : Unit → K) : sz v = hs (v ()) :=
  le_antisymm ((sz_le_iff (hs_nonneg _)).2 fun _ => le_rfl) (hs_le_sz v ())

theorem cnt1 (r : ℝ) : cnt K Unit r = u1 K * r ^ finrank ℚ K := by simp [cnt]

theorem cnt4 (r : ℝ) : cnt K (Fin 4) r = (u1 K * r ^ finrank ℚ K) ^ 4 := by simp [cnt]

/-- Many integers `t` with `s t` near `c`. -/
theorem cover1 {s : K} (hs0 : s ≠ 0) {R : ℝ} (hR : 0 ≤ R) (c : K) :
    ∃ F : Finset K, (∀ t ∈ F, IsIntegral ℤ t ∧ hs (s * t - c) ≤ R + cell K Unit * hs s) ∧
      u1 K * R ^ finrank ℚ K ≤ F.card * nrm s := by
  obtain ⟨F, hF, hc⟩ := cover (L := m1 s) (by rwa [m1_det]) (hs_nonneg s) hR
    (fun _ _ => le_rfl) fun _ => c
  refine ⟨F.image (· ()), fun t ht => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 ht
    have := (hF v hv).2
    rw [sz1, Pi.sub_apply, m1_mulVec] at this
    exact ⟨(hF v hv).1 (), this⟩
  · rw [card_image_of_injective _ fun v w h => funext fun _ => h]
    rwa [cnt1, m1_det] at hc

/-- Few points of a coset of `s 𝓞 K` in a ball. -/
theorem pack1 {s : K} (hs0 : s ≠ 0) {R : ℝ} (hR : 0 ≤ R) (F : Finset K)
    (hF : ∀ p ∈ F, hs p ≤ R) (hd : ∀ p ∈ F, ∀ q ∈ F, IsIntegral ℤ ((p - q) / s)) :
    F.card * nrm s ≤ u1 K * (R + cell K Unit * hs s) ^ finrank ℚ K := by
  have hL : (m1 s).det ≠ 0 := by rwa [m1_det]
  have := pack hL (hs_nonneg s) hR (fun _ _ => le_rfl) (F.image fun p _ => p)
    (fun p hp => by obtain ⟨p, hp', rfl⟩ := mem_image.1 hp; rw [sz1]; exact hF p hp')
    fun p hp q hq _ => by
      obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
      have : (m1 s)⁻¹ *ᵥ ((fun _ => p) - fun _ => q) = fun _ => (p - q) / s := by
        rw [← inv_mulVec hL fun _ => (p - q) / s]
        congr 1; funext u; rw [m1_mulVec]; simp; field_simp
      rw [this]; exact hd p hp' q hq'
  rwa [card_image_of_injective _ fun p q h => congrFun h (), cnt1, m1_det] at this

/-- Finitely many integers of bounded house. -/
theorem finite_hs (R : ℝ) : {t : K | IsIntegral ℤ t ∧ hs t ≤ R}.Finite := by
  refine ((finite_ball (L := m1 (1 : K)) (by rw [m1_det]; exact one_ne_zero) 0 R).image
    (· ())).subset fun t ht => ⟨fun _ => t, ⟨fun _ => ht.1, ?_⟩, rfl⟩
  rw [sub_zero, sz1, m1_mulVec, one_mul]; exact ht.2

/-- Residue classes of integral vectors. -/
theorem card_le_of_res {κ α : Type} [Fintype κ] {m : K} (hm : IsIntegral ℤ m) (hm0 : m ≠ 0)
    (F : Finset α) (f : α → κ → K) (hf : ∀ x ∈ F, IntV (f x))
    (h : ∀ x ∈ F, ∀ y ∈ F, IntV (m⁻¹ • (f x - f y)) → x = y) :
    (F.card : ℝ) ≤ nrm m ^ Fintype.card κ := by
  let m' : 𝓞 K := ⟨m, hm⟩
  let I : Ideal (𝓞 K) := Ideal.span {m'}
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) = nrm m := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    have := Algebra.coe_norm_int m'
    change _ = |((Algebra.norm ℚ (algebraMap (𝓞 K) K m') : ℚ) : ℝ)|
    rw [← this]; simp
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact fun e => hm0 (congrArg Subtype.val e)
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  let g : F → κ → 𝓞 K ⧸ I := fun x i => Ideal.Quotient.mk I ⟨f x i, hf x x.2 i⟩
  have hg : Function.Injective g := fun x y e => Subtype.ext <| h x x.2 y y.2 fun i => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrFun e i))
    have hc' : f x i - f y i = m * (c : K) := congrArg Subtype.val hc
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc', inv_mul_cancel_left₀ hm0]
    exact c.2
  have h1 := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := F), Fintype.card_coe,
    Nat.card_eq_fintype_card (α := κ)] at h1
  rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact_mod_cast h1

/-! ### The standard order -/

/-- Membership in the standard order. -/
def OQ (x : Q K a b) : Prop := IntV (coord x)

theorem oq_qmap {a' b' : 𝓞 K} (y : Q (𝓞 K) a' b') : OQ (qmap (algebraMap (𝓞 K) K) y) :=
  forall_coord.2 ⟨y.re.2, y.imI.2, y.imJ.2, y.imK.2⟩

theorem OQ.mul (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) {x y : Q K a b} (hx : OQ x)
    (hy : OQ y) : OQ (x * y) := by
  let a' : 𝓞 K := ⟨a, ha⟩
  let b' : 𝓞 K := ⟨b, hb⟩
  let x' : Q (𝓞 K) a' b' := ⟨⟨_, hx 0⟩, ⟨_, hx 1⟩, ⟨_, hx 2⟩, ⟨_, hx 3⟩⟩
  let y' : Q (𝓞 K) a' b' := ⟨⟨_, hy 0⟩, ⟨_, hy 1⟩, ⟨_, hy 2⟩, ⟨_, hy 3⟩⟩
  have := oq_qmap (x' * y')
  rwa [map_mul] at this

theorem OQ.star {x : Q K a b} (hx : OQ x) : OQ (star x) := by
  obtain ⟨x0, x1, x2, x3⟩ := forall_coord.1 hx
  exact forall_coord.2 ⟨by simpa using x0, by simpa using x1.neg, by simpa using x2.neg,
    by simpa using x3.neg⟩

theorem OQ.add {x y : Q K a b} (hx : OQ x) (hy : OQ y) : OQ (x + y) := fun i => by
  rw [coord_add]; exact (hx i).add (hy i)

theorem OQ.sub {x y : Q K a b} (hx : OQ x) (hy : OQ y) : OQ (x - y) := fun i => by
  rw [coord_sub]; exact (hx i).sub (hy i)

theorem OQ.smul {c : K} (hc : IsIntegral ℤ c) {x : Q K a b} (hx : OQ x) : OQ (c • x) :=
  fun i => by rw [coord_smul]; exact hc.mul (hx i)

theorem oq_one : OQ (1 : Q K a b) :=
  forall_coord.2 ⟨isIntegral_one, isIntegral_zero, isIntegral_zero, isIntegral_zero⟩

theorem OQ.nrd (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) {x : Q K a b} (hx : OQ x) :
    IsIntegral ℤ (nrd x) := by
  obtain ⟨x0, x1, x2, x3⟩ := forall_coord.1 hx
  exact (((x0.pow 2).sub (ha.mul (x1.pow 2))).sub (hb.mul (x2.pow 2))).add
    ((ha.mul hb).mul (x3.pow 2))

theorem coord_smul' (c : K) (x : Q K a b) : coord (c • x) = c • coord x :=
  funext fun i => coord_smul c x i

theorem coord_sub' (x y : Q K a b) : coord (x - y) = coord x - coord y :=
  funext fun i => coord_sub x y i

theorem coord_inj : Function.Injective (coord : Q K a b → Fin 4 → K) :=
  fun _ _ h => ext_coord (congrFun h)

/-! ### Gauge coordinates -/

/-- The gauge coordinates of `x` at scale `s`. -/
def gv (s : K) (x : Q K a b) : Fin 4 → K := fun i => QF.Algebra.gram a b i * coord x i / s

/-- The matrix of `gv s`. -/
def gm (a b s : K) : Matrix (Fin 4) (Fin 4) K := diagonal fun i => QF.Algebra.gram a b i / s

theorem gm_mulVec (s : K) (x : Q K a b) : gm a b s *ᵥ coord x = gv s x := by
  funext i; rw [gm, mulVec_diagonal, gv]; ring

theorem gm_det (a b s : K) : (gm a b s).det = -(16 * a ^ 2 * b ^ 2) / s ^ 4 := by
  rw [gm, det_diagonal, Fin.prod_univ_four]
  simp [QF.Algebra.gram]; ring

theorem gv_sub (s : K) (x y : Q K a b) : gv s (x - y) = gv s x - gv s y := by
  funext i; simp only [gv, coord_sub, Pi.sub_apply]; ring

theorem gv_smul (s c : K) (x : Q K a b) : gv s (c • x) = c • gv s x := by
  funext i; simp only [gv, coord_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem gv_mul_smul {c : K} (hc : c ≠ 0) (s : K) (x : Q K a b) : gv (c * s) (c • x) = gv s x := by
  funext i; simp only [gv, coord_smul]; field_simp

theorem gv_inj (ha : a ≠ 0) (hb : b ≠ 0) {s : K} (hs0 : s ≠ 0) :
    Function.Injective (gv (a := a) (b := b) s) := fun x y h => ext_coord fun i => by
  have := congrFun h i
  simp only [gv] at this
  exact mul_left_cancel₀ (gram_ne_zero ha hb i) ((div_left_inj' hs0).1 this)

/-- The right ideal `x̄ O` in gauge coordinates. -/
def qlat (l : K) (x : Q K a b) : Matrix (Fin 4) (Fin 4) K := gm a b (l * nrd x) * lmat (star x)

theorem qlat_mulVec (l : K) (x z : Q K a b) :
    qlat l x *ᵥ coord z = gv (l * nrd x) (star x * z) := by
  rw [qlat, ← mulVec_mulVec, lmat_mulVec, gm_mulVec]

theorem nrm_det_lmat (ha : a ≠ 0) (hb : b ≠ 0) (x : Q K a b) :
    nrm (lmat x).det = nrm (nrd x) ^ 2 := by
  have := congrArg nrm (det_lmat_sq (Ne.isUnit ha) (Ne.isUnit hb) x)
  rw [nrm_pow, nrm_pow] at this
  exact (pow_left_inj₀ (nrm_nonneg _) (pow_nonneg (nrm_nonneg _) 2) two_ne_zero).1
    (by rw [this]; ring)

theorem nrm_det_gm (a b s : K) :
    nrm (gm a b s).det = nrm (16 * a ^ 2 * b ^ 2) / nrm s ^ 4 := by
  rw [gm_det, nrm_div, nrm_neg, nrm_pow]

theorem nrm_det_qlat (ha : a ≠ 0) (hb : b ≠ 0) (l : K) {x : Q K a b} (hx : nrd x ≠ 0) :
    nrm (qlat l x).det = nrm (16 * a ^ 2 * b ^ 2) / (nrm l ^ 4 * nrm (nrd x) ^ 2) := by
  have := (nrm_pos hx).ne'
  rw [qlat, det_mul, nrm_mul, nrm_det_gm, nrm_det_lmat ha hb, nrd_star, nrm_mul l]
  field_simp

theorem ne_zero_of_nrm_pos {x : K} (h : 0 < nrm x) : x ≠ 0 := by
  rintro rfl; simp [nrm] at h

theorem det_qlat_ne (ha : a ≠ 0) (hb : b ≠ 0) {l : K} (hl : l ≠ 0) {x : Q K a b}
    (hx : nrd x ≠ 0) : (qlat l x).det ≠ 0 := by
  refine ne_zero_of_nrm_pos ?_
  rw [nrm_det_qlat ha hb l hx]
  have := nrm_pos hl; have := nrm_pos hx
  have := nrm_pos (show (16 * a ^ 2 * b ^ 2 : K) ≠ 0 by simp [ha, hb])
  positivity

/-! ### The shell -/

/-- `ν / l²` is within `T²/4` of `T²` at every place. -/
def Shell (l : K) (T : ℕ) (ν : K) : Prop := hs (ν / l ^ 2 - (T : K) ^ 2) ≤ (T : ℝ) ^ 2 / 4

theorem w_sub_le (w : InfinitePlace K) (x y : K) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]; exact norm_sub_le _ _

theorem w_add_le (w : InfinitePlace K) (x y : K) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]; exact norm_add_le _ _

theorem le_w_add (w : InfinitePlace K) (x y : K) : w x - w y ≤ w (x - y) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]; exact norm_sub_norm_le _ _

theorem Shell.bounds {l ν : K} {T : ℕ} (h : Shell l T ν) (w : InfinitePlace K) :
    3 / 4 * (T : ℝ) ^ 2 ≤ w (ν / l ^ 2) ∧ w (ν / l ^ 2) ≤ 5 / 4 * (T : ℝ) ^ 2 := by
  have h1 := (le_hs w _).trans h
  have h2 := le_w_add w ((T : K) ^ 2) (ν / l ^ 2)
  have h3 := le_w_add w (ν / l ^ 2) ((T : K) ^ 2)
  have e : w ((T : K) ^ 2 - ν / l ^ 2) = w (ν / l ^ 2 - (T : K) ^ 2) := by
    rw [← neg_sub, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
      map_neg, norm_neg]
  have e2 : w ((T : K) ^ 2) = (T : ℝ) ^ 2 := by simp
  rw [e, e2] at h2; rw [e2] at h3
  constructor <;> linarith

theorem Shell.ne {l ν : K} {T : ℕ} (hT : 0 < T) (h : Shell l T ν) : ν ≠ 0 := by
  rintro rfl
  have h1 := (h.bounds (Classical.arbitrary _)).1
  have : (0 : ℝ) < T := by exact_mod_cast hT
  rw [zero_div, map_zero] at h1
  nlinarith

theorem Shell.nrm_bounds {l ν : K} {T : ℕ} (hl : l ≠ 0) (h : Shell l T ν) :
    (3 / 4 * (T : ℝ) ^ 2) ^ finrank ℚ K * nrm l ^ 2 ≤ nrm ν ∧
      nrm ν ≤ (5 / 4 * (T : ℝ) ^ 2) ^ finrank ℚ K * nrm l ^ 2 := by
  have hl2 : 0 < nrm l ^ 2 := pow_pos (nrm_pos hl) 2
  have h1 := le_nrm (x := ν / l ^ 2) (by positivity) fun w => (h.bounds w).1
  have h2 := (nrm_le_hs (ν / l ^ 2)).trans (pow_le_pow_left₀ (hs_nonneg _)
    (hs_le_iff.2 fun w => (h.bounds w).2) _)
  rw [nrm_div, nrm_pow] at h1 h2
  exact ⟨(le_div_iff₀ hl2).1 h1, (div_le_iff₀ hl2).1 h2⟩

theorem Shell.ratio {l ν μ : K} {T : ℕ} (hl : l ≠ 0) (hT : 0 < T) (h : Shell l T ν)
    (h' : Shell l T μ) (w : InfinitePlace K) : w (μ / ν) ≤ 2 := by
  have e : μ / ν = (μ / l ^ 2) / (ν / l ^ 2) := by field_simp
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 := (h.bounds w).1
  have h2 := (h'.bounds w).2
  rw [e, map_div₀, div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
  nlinarith

/-! ### The supply -/

variable (K) in
/-- The allowed length of the generators of a sublattice. -/
def kap : ℝ := 1 / (1 + cell K (Fin 4))

theorem kap_pos : 0 < kap K := by have := cell_nonneg (K := K) (κ := Fin 4); unfold kap; positivity

theorem cell_mul_kap_le : cell K (Fin 4) * kap K ≤ 1 := by
  have := cell_nonneg (K := K) (κ := Fin 4)
  rw [kap, mul_one_div, div_le_one (by positivity)]; linarith

/-- `L (𝓞 K)⁴` contains four independent short vectors. -/
def Red (L : Matrix (Fin 4) (Fin 4) K) : Prop :=
  ∃ Z, IntM Z ∧ Z.det ≠ 0 ∧ ∀ j, sz ((L * Z)ᵀ j) ≤ kap K

/-- An admissible label. -/
def Lab (l : K) (T : ℕ) (x : Q K a b) : Prop := OQ x ∧ Shell l T (nrd x) ∧ Red (qlat l x)

/-- Distinct left cosets. -/
def Sep (F : Finset (Q K a b)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ g : Q K a b, OQ g → nrd g = 1 → y = g * x → x = y

variable (K) in
/-- The scale `X = T^(2d)`. -/
def scX (T : ℕ) : ℝ := ((T : ℝ) ^ 2) ^ finrank ℚ K

variable (a b) in
/-- For all large `T` there are about `u1 X²` labels. -/
def Supply (l : K) (E : ℝ) : Prop :=
  ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ F : Finset (Q K a b),
    u1 K * scX K T ^ 2 ≤ E * F.card ∧ (∀ x ∈ F, Lab l T x) ∧ Sep F

theorem Supply.mono {l : K} {E E' : ℝ} (h : Supply a b l E) (hE : E ≤ E') : Supply a b l E' := by
  obtain ⟨T₀, h⟩ := h
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨F, h1, h2⟩ := h T hT
  exact ⟨F, h1.trans (by gcongr), h2⟩

end

end GapTheory
