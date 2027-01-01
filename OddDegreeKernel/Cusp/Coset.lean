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

public import OddDegreeKernel.Cusp.Arith

/-! Counting lattice points in a box subject to a congruence modulo the image of an integral
matrix `G`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix

/-- Counting by fibers. -/
lemma card_le_fiber {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (w : β → ℝ)
    (h : ∀ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ≤ w b) :
    (S.card : ℝ) ≤ ∑ b ∈ S.image f, w b := by
  rw [card_eq_sum_card_image f S, Nat.cast_sum]
  exact sum_le_sum h

lemma card_le_fiber' {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) (w : ℝ)
    (h : ∀ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ≤ w) :
    (S.card : ℝ) ≤ (S.image f).card * w :=
  (card_le_fiber S f (fun _ => w) h).trans_eq (by simp)

/-- The number of integers in `[-b, b]`. -/
lemma card_int_le {b : ℝ} (hb : 0 ≤ b) (S : Finset ℤ) (hS : ∀ x ∈ S, |(x : ℝ)| ≤ b) :
    (S.card : ℝ) ≤ 2 * b + 1 := by
  have hm : 0 ≤ ⌊b⌋ := Int.floor_nonneg.2 hb
  have : S ⊆ Icc (-⌊b⌋) ⌊b⌋ := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hS x hx)
    refine mem_Icc.2 ⟨?_, Int.le_floor.2 h2⟩
    have : -x ≤ ⌊b⌋ := Int.le_floor.2 (by push_cast; linarith)
    omega
  have h3 : ((Icc (-⌊b⌋) ⌊b⌋).card : ℤ) = 2 * ⌊b⌋ + 1 := by
    rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  have h4 : ((Icc (-⌊b⌋) ⌊b⌋).card : ℝ) = 2 * ⌊b⌋ + 1 := by exact_mod_cast h3
  have h5 : (S.card : ℝ) ≤ (Icc (-⌊b⌋) ⌊b⌋).card := by exact_mod_cast card_le_card this
  linarith [Int.floor_le b]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The number of integral vectors in a box. -/
lemma card_box_le (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset (ι → ℤ))
    (hS : ∀ x ∈ S, ∀ i, |(x i : ℝ)| ≤ b i) : (S.card : ℝ) ≤ ∏ i, (2 * b i + 1) := by
  let T : ι → Finset ℤ := fun i => S.image fun x => x i
  have h1 : S.card ≤ (Fintype.piFinset T).card :=
    card_le_card fun x hx => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hx
  rw [Fintype.card_piFinset] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => card_int_le (hb i) _ fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  exact hS x hx i

/-! ### The lattice `G ℤ^ι` -/

/-- `|det G|`. -/
def dd (G : Matrix ι ι ℤ) : ℕ := G.det.natAbs

/-- `|det G| • G⁻¹`. -/
def adj (G : Matrix ι ι ℤ) : Matrix ι ι ℤ := G.det.sign • G.adjugate

variable {G : Matrix ι ι ℤ}

lemma dd_pos (hG : G.det ≠ 0) : 0 < dd G := Int.natAbs_pos.2 hG

lemma mul_adj (G : Matrix ι ι ℤ) : G * adj G = (dd G : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [adj, Matrix.mul_smul, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]; rfl

lemma adj_mul (G : Matrix ι ι ℤ) : adj G * G = (dd G : ℤ) • (1 : Matrix ι ι ℤ) := by
  rw [adj, Matrix.smul_mul, adjugate_mul, smul_smul, Int.sign_mul_self_eq_natAbs]; rfl

lemma mulVec_adj (G : Matrix ι ι ℤ) (v : ι → ℤ) : G *ᵥ adj G *ᵥ v = (dd G : ℤ) • v := by
  rw [mulVec_mulVec, mul_adj, smul_mulVec, one_mulVec]

lemma adj_mulVec (G : Matrix ι ι ℤ) (v : ι → ℤ) : adj G *ᵥ G *ᵥ v = (dd G : ℤ) • v := by
  rw [mulVec_mulVec, adj_mul, smul_mulVec, one_mulVec]

lemma adj_symm (hs : G.IsSymm) : (adj G).IsSymm := by
  unfold IsSymm adj; rw [transpose_smul, adjugate_transpose, hs.eq]

/-- Radius of a fundamental domain of `G ℤ^ι` in coordinate `i`. -/
def rad (G : Matrix ι ι ℤ) (i : ι) : ℤ := ∑ j, |G i j| - 1

lemma one_le_rowSum (hG : G.det ≠ 0) (i : ι) : 1 ≤ ∑ j, |G i j| := by
  by_contra h
  refine hG (det_eq_zero_of_row_eq_zero i fun j => ?_)
  have := single_le_sum (f := fun j => |G i j|) (fun j _ => abs_nonneg _) (mem_univ j)
  exact abs_nonpos_iff.1 (by omega)

lemma rad_nonneg (hG : G.det ≠ 0) (i : ι) : (0 : ℝ) ≤ rad G i := by
  have := one_le_rowSum hG i
  exact_mod_cast (show 0 ≤ rad G i by unfold rad; omega)

lemma exists_red (hG : G.det ≠ 0) (v : ι → ℤ) : ∃ u, ∀ i, |(v + G *ᵥ u) i| ≤ rad G i := by
  set D : ℤ := (dd G : ℤ)
  have hD : 0 < D := by simp only [D]; exact_mod_cast dd_pos hG
  let u : ι → ℤ := fun j => -((adj G *ᵥ v) j / D)
  refine ⟨u, fun i => ?_⟩
  set r := v + G *ᵥ u
  have hr : ∀ j, 0 ≤ (adj G *ᵥ r) j ∧ (adj G *ᵥ r) j ≤ D - 1 := by
    intro j
    simp only [r, mulVec_add, adj_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    have h1 := Int.emod_nonneg ((adj G *ᵥ v) j) hD.ne'
    have h2 := Int.emod_lt_of_pos ((adj G *ᵥ v) j) hD
    have h3 := Int.mul_ediv_add_emod ((adj G *ᵥ v) j) D
    constructor <;> linarith
  have hri : D * r i = ∑ j, G i j * (adj G *ᵥ r) j := by
    have := congrFun (mulVec_adj G r) i
    rw [Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hR := one_le_rowSum hG i
  have hle : D * |r i| ≤ (∑ j, |G i j|) * (D - 1) := by
    rw [← abs_of_pos hD, ← abs_mul, hri, abs_of_pos hD, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hr j).1]
    exact mul_le_mul_of_nonneg_left (hr j).2 (abs_nonneg _)
  have : |r i| < ∑ j, |G i j| := by
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hD.le
    linarith
  unfold rad; omega

/-- The size of the enlarged box. -/
noncomputable def boxSize (G : Matrix ι ι ℤ) (b : ι → ℝ) : ℝ := ∏ i, (2 * (b i + rad G i) + 1)

lemma boxSize_nonneg (hG : G.det ≠ 0) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) : 0 ≤ boxSize G b :=
  prod_nonneg fun i _ => by have := hb i; have := rad_nonneg hG i; positivity

/-- Double counting along a family of shifts. -/
lemma card_shift_le (hG : G.det ≠ 0) (P : (ι → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ x v, P x → P (x + G *ᵥ v)) (m : ℕ) (s : ℕ → ι → ℤ) {β : ℝ}
    (hs : ∀ y, (((range m).filter fun t => P (y + s t)).card : ℝ) ≤ β)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset (ι → ℤ))
    (hS : ∀ x ∈ S, P x ∧ ∀ i, |(x i : ℝ)| ≤ b i) :
    (S.card : ℝ) * m ≤ β * boxSize G b := by
  choose u hu using fun t => exists_red hG (s t)
  let r : ℕ → ι → ℤ := fun t => s t + G *ᵥ u t
  let f : (ι → ℤ) × ℕ → ι → ℤ := fun xt => xt.1 - r xt.2
  have hβ : 0 ≤ β := le_trans (by positivity) (hs 0)
  have h1 := card_le_fiber' (S ×ˢ range m) f β fun y _ => by
    refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn Prod.snd ?_ ?_)) (hs y)
    · rintro ⟨x, t⟩ hxt
      obtain ⟨hm, rfl⟩ := mem_filter.1 (mem_coe.1 hxt)
      obtain ⟨hx, ht⟩ := mem_product.1 hm
      refine mem_filter.2 ⟨ht, ?_⟩
      have : f (x, t) + s t = x + G *ᵥ (-u t) := by
        simp only [f, r, mulVec_neg]; abel
      rw [this]; exact hP _ _ (hS x hx).1
    · rintro ⟨x, t⟩ hxt ⟨x', t'⟩ hxt' (h : t = t')
      subst h
      have e : x - r t = x' - r t := (mem_filter.1 (mem_coe.1 hxt)).2.trans
        (mem_filter.1 (mem_coe.1 hxt')).2.symm
      rw [sub_left_inj.1 e]
  have h2 := card_box_le (fun i => b i + rad G i) (fun i => add_nonneg (hb i) (rad_nonneg hG i))
    ((S ×ˢ range m).image f) fun y hy i => by
      obtain ⟨⟨x, t⟩, hxt, rfl⟩ := mem_image.1 hy
      have h3 := (hS x (mem_product.1 hxt).1).2 i
      have h4 : |((r t i : ℤ) : ℝ)| ≤ rad G i := by exact_mod_cast hu t i
      simp only [f, Pi.sub_apply, Int.cast_sub]
      exact (abs_sub _ _).trans (add_le_add h3 h4)
  rw [card_product, card_range, Nat.cast_mul] at h1
  rw [mul_comm β]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hβ)

/-! ### A linear congruence -/

/-- Bézout for a finite family of integers. -/
lemma bezout (v : ι → ℤ) (D : ℕ) (hD : 0 < D) : ∃ (g : ℕ) (a : ℤ) (u : ι → ℤ),
    0 < g ∧ g ∣ D ∧ (∀ i, (g : ℤ) ∣ v i) ∧ a * D + u ⬝ᵥ v = g := by
  obtain ⟨w, hw⟩ := Finset.gcd_eq_sum_mul (univ : Finset (Option ι)) fun o => o.elim (D : ℤ) v
  set g := (univ : Finset (Option ι)).gcd fun o => o.elim (D : ℤ) v
  have hgD : g ∣ D := Finset.gcd_dvd (mem_univ none)
  have hg0 : 0 ≤ g := by
    have := Finset.normalize_gcd (s := (univ : Finset (Option ι))) (f := fun o => o.elim (D : ℤ) v)
    change normalize g = g at this
    rw [← this, ← Int.abs_eq_normalize]; exact abs_nonneg _
  have e : ((g.natAbs : ℕ) : ℤ) = g := Int.natAbs_of_nonneg hg0
  refine ⟨g.natAbs, w none, fun i => w (some i), ?_, ?_, fun i => ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun h => ?_
    rw [Int.natAbs_eq_zero.1 h, zero_dvd_iff] at hgD; omega
  · rwa [← Int.natCast_dvd_natCast, e]
  · rw [e]; exact Finset.gcd_dvd (f := fun o => o.elim (D : ℤ) v) (mem_univ (some i))
  · rw [e, hw, Fintype.sum_option]
    simp only [Option.elim, dotProduct, mul_comm]

/-- The greatest common divisor of `|det G|` and the entries of `adj G *ᵥ x`. -/
noncomputable def gg (G : Matrix ι ι ℤ) (x : ι → ℤ) : ℕ :=
  Nat.gcd (dd G) (univ.gcd fun i => ((adj G *ᵥ x) i).natAbs)

/-- The order of `G⁻¹ x` modulo `ℤ^ι`. -/
noncomputable def den (G : Matrix ι ι ℤ) (x : ι → ℤ) : ℕ := dd G / gg G x

/-- `den G x • G⁻¹ x`. -/
noncomputable def num (G : Matrix ι ι ℤ) (x : ι → ℤ) : ι → ℤ := fun i => (adj G *ᵥ x) i / gg G x

lemma gg_pos (hG : G.det ≠ 0) (x : ι → ℤ) : 0 < gg G x := Nat.gcd_pos_of_pos_left _ (dd_pos hG)

lemma den_mul_gg (G : Matrix ι ι ℤ) (x : ι → ℤ) : den G x * gg G x = dd G :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

lemma den_pos (hG : G.det ≠ 0) (x : ι → ℤ) : 0 < den G x :=
  Nat.div_pos (Nat.le_of_dvd (dd_pos hG) (Nat.gcd_dvd_left _ _)) (gg_pos hG x)

lemma den_le (G : Matrix ι ι ℤ) (x : ι → ℤ) : den G x ≤ dd G := Nat.div_le_self _ _

lemma gg_smul_num (G : Matrix ι ι ℤ) (x : ι → ℤ) : (gg G x : ℤ) • num G x = adj G *ᵥ x := by
  ext i
  refine Int.mul_ediv_cancel' (Int.natCast_dvd.2 ((Nat.gcd_dvd_right _ _).trans ?_))
  exact Finset.gcd_dvd (f := fun i => ((adj G *ᵥ x) i).natAbs) (mem_univ i)

lemma mulVec_num (hG : G.det ≠ 0) (x : ι → ℤ) : G *ᵥ num G x = (den G x : ℤ) • x := by
  have h := mulVec_adj G x
  rw [← gg_smul_num, mulVec_smul, ← den_mul_gg G x] at h
  ext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  push_cast at this
  have hg : (gg G x : ℤ) ≠ 0 := by exact_mod_cast (gg_pos hG x).ne'
  exact mul_left_cancel₀ hg (by rw [this]; ring)

lemma exists_dir (hG : G.det ≠ 0) (x : ι → ℤ) :
    ∃ (u : ι → ℤ) (a : ℤ), num G x ⬝ᵥ u = 1 + den G x * a := by
  obtain ⟨g, a, u, hg, hgD, hgv, h⟩ := bezout (adj G *ᵥ x) (dd G) (dd_pos hG)
  have hle : gg G x = g := by
    apply Nat.dvd_antisymm
    · rw [← Int.natCast_dvd_natCast, ← h]
      refine dvd_add (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)) _) ?_
      rw [← gg_smul_num, dotProduct_smul]; exact dvd_mul_right _ _
    · exact Nat.dvd_gcd hgD (Finset.dvd_gcd fun i _ => Int.natCast_dvd.1 (hgv i))
  subst hle
  refine ⟨u, -a, ?_⟩
  rw [← gg_smul_num, dotProduct_smul, smul_eq_mul, dotProduct_comm] at h
  have e : ((dd G : ℕ) : ℤ) = den G x * gg G x := by rw [← den_mul_gg G x]; push_cast; rfl
  rw [e] at h
  have hg' : (gg G x : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  exact mul_left_cancel₀ hg' (by linear_combination h)

/-- Vectors in a box on which `G⁻¹ x` takes a fixed value modulo `1`. -/
lemma card_lin_le (hG : G.det ≠ 0) (hsym : G.IsSymm) (x : ι → ℤ) (c : ℤ) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (S : Finset (ι → ℤ))
    (hS : ∀ y ∈ S, (den G x : ℤ) ∣ num G x ⬝ᵥ y - c ∧ ∀ i, |(y i : ℝ)| ≤ b i) :
    (S.card : ℝ) * den G x ≤ boxSize G b := by
  obtain ⟨u, a, hu⟩ := exists_dir hG x
  have hq := den_pos hG x
  have := card_shift_le hG (fun y => (den G x : ℤ) ∣ num G x ⬝ᵥ y - c) ?_ (den G x)
    (fun t => (t : ℤ) • u) (β := 1) ?_ b hb S hS
  · simpa using this
  · rintro y v ⟨k, hk⟩
    refine ⟨k + x ⬝ᵥ v, ?_⟩
    have : num G x ⬝ᵥ G *ᵥ v = den G x * (x ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsym.eq, mulVec_num hG, smul_dotProduct,
        smul_eq_mul]
    simp only [dotProduct_add, this]; linear_combination hk
  · intro y
    rw [Nat.cast_le_one, card_le_one]
    intro t ht t' ht'
    simp only [mem_filter, mem_range, dotProduct_add, dotProduct_smul, hu, smul_eq_mul] at ht ht'
    obtain ⟨ht, k, hk⟩ := ht
    obtain ⟨ht', k', hk'⟩ := ht'
    have : (den G x : ℤ) ∣ (t : ℤ) - t' := ⟨k - k' - (t - t') * a, by linear_combination hk - hk'⟩
    have := Int.eq_zero_of_abs_lt_dvd this (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
    omega

/-! ### A quadratic congruence -/

/-- The integral form `|det G| xᵀ G⁻¹ y`. -/
def qf (G : Matrix ι ι ℤ) (x y : ι → ℤ) : ℤ := x ⬝ᵥ adj G *ᵥ y

lemma qf_add_left (G : Matrix ι ι ℤ) (x y z : ι → ℤ) : qf G (x + y) z = qf G x z + qf G y z :=
  add_dotProduct _ _ _

lemma qf_add_right (G : Matrix ι ι ℤ) (x y z : ι → ℤ) : qf G x (y + z) = qf G x y + qf G x z := by
  rw [qf, mulVec_add, dotProduct_add]; rfl

lemma qf_smul_left (G : Matrix ι ι ℤ) (a : ℤ) (x y : ι → ℤ) : qf G (a • x) y = a * qf G x y :=
  smul_dotProduct _ _ _

lemma qf_smul_right (G : Matrix ι ι ℤ) (a : ℤ) (x y : ι → ℤ) : qf G x (a • y) = a * qf G x y := by
  rw [qf, mulVec_smul, dotProduct_smul]; rfl

lemma qf_comm (hs : G.IsSymm) (x y : ι → ℤ) : qf G x y = qf G y x := by
  rw [qf, qf, dotProduct_mulVec, ← mulVec_transpose, (adj_symm hs).eq, dotProduct_comm]

lemma qf_expand (hs : G.IsSymm) (x y : ι → ℤ) :
    qf G (x + y) (x + y) = qf G x x + 2 * qf G x y + qf G y y := by
  rw [qf_add_left, qf_add_right, qf_add_right, qf_comm hs y x]; ring

lemma dvd_qf_right {M : ℤ} {v : ι → ℤ} (hv : ∀ i, M ∣ v i) (x : ι → ℤ) : M ∣ qf G x v :=
  dvd_sum fun i _ => (dvd_sum fun j _ => (hv j).mul_left _).mul_left _

lemma dvd_qf_add (hs : G.IsSymm) {M c : ℤ} {v : ι → ℤ} (hv : ∀ i, M ∣ v i) (x : ι → ℤ) :
    M ∣ qf G (x + v) (x + v) - c ↔ M ∣ qf G x x - c := by
  rw [qf_expand hs, show qf G x x + 2 * qf G x v + qf G v v - c =
    qf G x x - c + (2 * qf G x v + qf G v v) by ring]
  exact dvd_add_left (dvd_add ((dvd_qf_right hv x).mul_left _) (dvd_qf_right hv v))

lemma dvd_qf_lat (hs : G.IsSymm) {M c : ℤ} (hM : M ∣ dd G) {x : ι → ℤ} (v : ι → ℤ)
    (h : M ∣ qf G x x - c) : M ∣ qf G (x + G *ᵥ v) (x + G *ᵥ v) - c := by
  have : ∀ y, M ∣ qf G y (G *ᵥ v) := fun y => by
    rw [qf, adj_mulVec, dotProduct_smul]; exact hM.mul_right _
  rw [qf_expand hs, show qf G x x + 2 * qf G x (G *ᵥ v) + qf G (G *ᵥ v) (G *ᵥ v) - c =
    qf G x x - c + (2 * qf G x (G *ᵥ v) + qf G (G *ᵥ v) (G *ᵥ v)) by ring]
  exact dvd_add h (dvd_add ((this x).mul_left _) (this _))

/-- A quadratic congruence modulo `p` has at most `2m/p` solutions below `m`. -/
lemma card_root_le {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) {A : ℤ} (hA : ¬ (p : ℤ) ∣ A) (B C : ℤ)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t < m ∧ (p : ℤ) ∣ A * t ^ 2 + B * t + C) :
    T.card * p ≤ 2 * m := by
  obtain ⟨m', rfl⟩ := hpm
  have hp0 := hp.pos
  have key : ∀ t ∈ T, ∀ s ∈ T, (p : ℤ) ∣ (t : ℤ) - s ∨ (p : ℤ) ∣ A * (t + s) + B := by
    intro t ht s hs
    refine Int.Prime.dvd_mul' hp ?_
    convert dvd_sub (hT t ht).2 (hT s hs).2 using 1; ring
  have hmod : ∀ t s : ℕ, (p : ℤ) ∣ (t : ℤ) - s → t % p = s % p := fun t s h =>
    Int.natCast_inj.1 (by
      push_cast; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h))
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have hsame : ∀ t ∈ T, ∀ u ∈ T, t % p ≠ s % p → u % p ≠ s % p → t % p = u % p := by
    intro t ht u hu h1 h2
    have k1 := (key t ht s hs).resolve_left fun h => h1 (hmod _ _ h)
    have k2 := (key u hu s hs).resolve_left fun h => h2 (hmod _ _ h)
    have : (p : ℤ) ∣ A * ((t : ℤ) - u) := by convert dvd_sub k1 k2 using 1; ring
    exact hmod _ _ ((Int.Prime.dvd_mul' hp this).resolve_left hA)
  have : T.card ≤ ((univ : Finset Bool) ×ˢ range m').card := by
    refine card_le_card_of_injOn (fun t => (decide (t % p = s % p), t / p)) ?_ ?_
    · intro t ht
      exact mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.div_lt_of_lt_mul (hT t ht).1)⟩
    · intro t ht u hu h
      simp only [Prod.mk.injEq, decide_eq_decide] at h
      have : t % p = u % p := by
        by_cases h1 : t % p = s % p
        · rw [h1, h.1.1 h1]
        · exact hsame t ht u hu h1 (mt h.1.2 h1)
      rw [← Nat.div_add_mod t p, ← Nat.div_add_mod u p, this, h.2]
  simp only [card_product, card_univ, Fintype.card_bool, card_range] at this
  calc T.card * p ≤ 2 * m' * p := Nat.mul_le_mul_right _ this
    _ = _ := by ring

lemma dvd_qf_of_sq (hs : G.IsSymm) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {f : ℕ}
    (h : ∀ w, (p : ℤ) ^ f ∣ qf G w w) (x y : ι → ℤ) : (p : ℤ) ^ f ∣ qf G x y := by
  have h2 : (p : ℤ) ^ f ∣ 2 * qf G x y := by
    convert dvd_sub (dvd_sub (h (x + y)) (h x)) (h y) using 1; rw [qf_expand hs]; ring
  have hc : IsCoprime ((p : ℤ) ^ f) 2 := by
    refine IsCoprime.pow_left ?_
    exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  exact hc.dvd_of_dvd_mul_left h2

lemma exists_not_dvd (hG : G.det ≠ 0) (hs : G.IsSymm) {p E D1 : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD1 : ¬ p ∣ D1) (hD : dd G = p ^ (E + 1) * D1) :
    ∃ w, ¬ (p : ℤ) ^ (E + 1) ∣ qf G w w := by
    by_contra hne
    push Not at hne
    have hall : ∀ i j, (p : ℤ) ^ (E + 1) ∣ adj G i j := fun i j => by
      simpa [qf] using dvd_qf_of_sq hs hp hp2 hne (Pi.single i 1) (Pi.single j 1)
    choose N hN using hall
    have hN' : adj G = (p : ℤ) ^ (E + 1) • (of N : Matrix ι ι ℤ) := by ext i j; exact hN i j
    have h1 : G * of N = (D1 : ℤ) • (1 : Matrix ι ι ℤ) := by
      have := mul_adj G
      rw [hN', Matrix.mul_smul, hD] at this
      push_cast at this
      rw [mul_smul] at this
      exact smul_right_injective _ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) this
    have h2 := congrArg det h1
    rw [det_mul, det_smul, det_one, mul_one] at h2
    have hne' : Nonempty ι := by
      by_contra hι
      rw [not_nonempty_iff] at hι
      have : dd G = 1 := by simp [dd]
      rw [hD] at this
      have := Nat.eq_one_of_mul_eq_one_right this
      have := (Nat.pow_eq_one.1 this).resolve_right (by omega)
      exact hp.one_lt.ne' this
    have h3 : (p : ℤ) ∣ (D1 : ℤ) ^ Fintype.card ι := by
      rw [← h2]
      refine Dvd.dvd.mul_right (Int.natCast_dvd.2 ?_) _
      change p ∣ dd G
      rw [hD]; exact (dvd_pow_self p (by omega)).mul_right _
    exact hD1 (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (by exact_mod_cast h3)))

/-- A direction in which the form has maximal `p`-power denominator. -/
lemma exists_qdir (hG : G.det ≠ 0) (hs : G.IsSymm) {p E D1 : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD1 : ¬ p ∣ D1) (hD : dd G = p ^ (E + 1) * D1) :
    ∃ (f : ℕ) (w : ι → ℤ), f ≤ E ∧ (∀ y, (p : ℤ) ^ f ∣ qf G w y) ∧
      ¬ (p : ℤ) ^ (f + 1) ∣ qf G w w := by
  classical
  have hex : ∃ f, ∃ w, ¬ (p : ℤ) ^ (f + 1) ∣ qf G w w := ⟨E, exists_not_dvd hG hs hp hp2 hD1 hD⟩
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, w, Nat.find_min' hex (exists_not_dvd hG hs hp hp2 hD1 hD),
    dvd_qf_of_sq hs hp hp2 (fun v => ?_) w, hw⟩
  rcases hf : Nat.find hex with _ | f
  · simp
  · by_contra hv
    exact Nat.find_min hex (show f < Nat.find hex by omega) ⟨v, hv⟩

/-- A system of shifts adapted to the modulus `M`. -/
def Shifts (G : Matrix ι ι ℤ) (c : ℤ) (M R m : ℕ) (s : ℕ → ι → ℤ) (β : ℝ) : Prop :=
  0 < m ∧ (∀ t i, (R : ℤ) ∣ s t i) ∧
    ∀ y, (((range m).filter fun t => (M : ℤ) ∣ qf G (y + s t) (y + s t) - c).card : ℝ) ≤ β * m

lemma shifts_prime (hG : G.det ≠ 0) (hs : G.IsSymm) (c : ℤ) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpD : p ∣ dd G) :
    ∃ (E D1 m : ℕ) (s : ℕ → ι → ℤ), ¬ p ∣ D1 ∧ dd G = p ^ E * D1 ∧
      Shifts G c (p ^ E) D1 m s (2 / p) := by
  obtain ⟨_ | E, D1, hD1, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd (dd_pos hG).ne' p hp.ne_one
  · rw [hD] at hpD; simp at hpD; exact absurd hpD hD1
  obtain ⟨f, w, hf, hfw, hw⟩ := exists_qdir hG hs hp hp2 hD1 hD
  obtain ⟨A, hA⟩ := hfw w
  have hA' : ¬ (p : ℤ) ∣ D1 * D1 * A := by
    have : ¬ (p : ℤ) ∣ D1 := by rwa [Int.natCast_dvd_natCast]
    intro h
    rcases Int.Prime.dvd_mul' hp h with h | h
    · rcases Int.Prime.dvd_mul' hp h with h | h <;> exact this h
    · exact hw (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ h)
  have hpf : (p : ℤ) * p ^ f ∣ ((p ^ (E + 1) : ℕ) : ℤ) := by
    push_cast; rw [← pow_succ']; exact pow_dvd_pow _ (by omega)
  let sh : ℕ → ι → ℤ := fun t => (((t * D1 : ℕ) : ℤ)) • w
  refine ⟨E + 1, D1, p ^ (E + 1 - f), sh, hD1, hD,
    pow_pos hp.pos _, fun t i => (Int.natCast_dvd_natCast.2 (dvd_mul_left D1 t)).mul_right _, fun y => ?_⟩
  obtain ⟨B, hB⟩ := hfw y
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  norm_cast
  refine card_root_le hp (dvd_pow_self p (by omega)) hA' (2 * D1 * B)
    ((qf G y y - c) / p ^ f) _ fun t ht => ?_
  obtain ⟨ht, h⟩ := mem_filter.1 ht
  refine ⟨mem_range.1 ht, ?_⟩
  replace h := hpf.trans h
  simp only [sh, Nat.cast_mul, qf_expand hs, qf_smul_left, qf_smul_right, hA, ← qf_comm hs w y, hB] at h
  have hf0 : (p : ℤ) ^ f ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have e : qf G y y + 2 * (t * D1 * (p ^ f * B)) + t * D1 * (t * D1 * (p ^ f * A)) - c =
      qf G y y - c + p ^ f * (D1 * D1 * A * t ^ 2 + 2 * D1 * B * t) := by ring
  rw [e] at h
  obtain ⟨C, hC⟩ : (p : ℤ) ^ f ∣ qf G y y - c :=
    (dvd_add_left (dvd_mul_right _ _)).1 ((dvd_mul_left _ _).trans h)
  rw [hC, Int.mul_ediv_cancel_left _ hf0]; rw [hC, ← mul_add, mul_comm (p : ℤ)] at h
  convert (mul_dvd_mul_iff_left hf0).1 h using 1; ring

lemma Shifts.mul (hs : G.IsSymm) {c : ℤ} {M Q R m m' : ℕ} {s s' : ℕ → ι → ℤ} {β β' : ℝ}
    (h : Shifts G c M (Q * R) m s β) (h' : Shifts G c Q (M * R) m' s' β') :
    Shifts G c (M * Q) R (m * m') (fun t => s (t % m) + s' (t / m)) (β * β') := by
  obtain ⟨hm, hsR, hc⟩ := h
  obtain ⟨hm', hsR', hc'⟩ := h'
  push_cast at hsR hsR'
  refine ⟨Nat.mul_pos hm hm', fun t i => dvd_add ((dvd_mul_left _ _).trans (hsR _ i))
    ((dvd_mul_left _ _).trans (hsR' _ i)), fun y => ?_⟩
  have h1 := hc y
  have h2 := hc' y
  rw [show β * β' * ((m * m' : ℕ) : ℝ) = β * m * (β' * m') by push_cast; ring]
  refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1))
  rw [← Nat.cast_mul, ← card_product]
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun t => (t % m, t / m)) ?_ ?_)
  · intro t ht
    obtain ⟨ht, hd⟩ := mem_filter.1 (mem_coe.1 ht)
    push_cast at hd
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hm), ?_⟩,
      mem_filter.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (mem_range.1 ht)), ?_⟩⟩
    · rw [← add_assoc] at hd
      exact (dvd_qf_add hs (fun i => (dvd_mul_right _ _).trans (hsR' _ i)) _).1
        ((dvd_mul_right _ _).trans hd)
    · rw [add_comm (s _), ← add_assoc] at hd
      exact (dvd_qf_add hs (fun i => (dvd_mul_right _ _).trans (hsR _ i)) _).1
        ((dvd_mul_left _ _).trans hd)
  · intro t _ u _ e
    simp only [Prod.mk.injEq] at e
    rw [← Nat.div_add_mod t m, ← Nat.div_add_mod u m, e.1, e.2]

lemma shifts_all (hG : G.det ≠ 0) (hs : G.IsSymm) (c : ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ dd G) :
    ∃ (M R m : ℕ) (s : ℕ → ι → ℤ), dd G = M * R ∧ (∀ q, q.Prime → q ∣ M → q ∈ P) ∧
      Shifts G c M R m s (∏ p ∈ P, 2 / (p : ℝ)) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨1, dd G, 1, fun _ => 0, by simp, fun q hq h => absurd (Nat.dvd_one.1 h) hq.ne_one,
      one_pos, fun _ _ => dvd_zero _, fun y => ?_⟩
    simp
  | insert p P hp ih =>
    obtain ⟨M, R, m, s, hD, hM, h⟩ := ih fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨hpp, hp2, hpD⟩ := hP p (mem_insert_self _ _)
    obtain ⟨E, D1, m', s', hD1, hD', h'⟩ := shifts_prime hG hs c hpp hp2 hpD
    obtain ⟨R', rfl⟩ : M ∣ D1 :=
      Nat.Coprime.dvd_of_dvd_mul_left
        (Nat.Coprime.pow_right _ ((hpp.coprime_iff_not_dvd.2 fun h => hp (hM p hpp h)).symm))
        ⟨R, by rw [← hD', hD]⟩
    obtain rfl : R = p ^ E * R' := by
      have hM0 : 0 < M := Nat.pos_of_ne_zero fun h0 => by
        have := dd_pos hG; rw [hD, h0] at this; simp at this
      exact Nat.eq_of_mul_eq_mul_left hM0 (by rw [← hD, hD']; ring)
    refine ⟨M * p ^ E, R', m * m', fun t => s (t % m) + s' (t / m), by rw [hD]; ring,
      fun q hq hqM => ?_, ?_⟩
    · rcases hq.dvd_mul.1 hqM with h1 | h1
      · exact mem_insert_of_mem (hM q hq h1)
      · rw [(Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow h1)]
        exact mem_insert_self _ _
    · rw [prod_insert hp, mul_comm (2 / (p : ℝ))]; exact h.mul hs h'

/-- Vectors in a box on which the form `xᵀ G⁻¹ x` takes a fixed value modulo `1`. -/
lemma card_quad_le (hG : G.det ≠ 0) (hs : G.IsSymm) (c : ℤ) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (S : Finset (ι → ℤ))
    (hS : ∀ x ∈ S, (dd G : ℤ) ∣ qf G x x - c ∧ ∀ i, |(x i : ℝ)| ≤ b i) :
    (S.card : ℝ) ≤ wt (dd G) * boxSize G b := by
  obtain ⟨M, R, m, s, hD, -, hm, -, hc⟩ := shifts_all hG hs c ((dd G).primeFactors.erase 2)
    fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp), ne_of_mem_erase hp,
      Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp)⟩
  have hwt : wt (dd G) = ∏ p ∈ (dd G).primeFactors.erase 2, 2 / (p : ℝ) := by
    unfold wt
    rw [← prod_erase _ (a := 2) (by simp [wloc])]
    exact prod_congr rfl fun p hp => ite_eq_right (ne_of_mem_erase hp)
  have hM : (M : ℤ) ∣ dd G := Int.natCast_dvd_natCast.2 ⟨R, hD⟩
  rw [hwt]
  have := card_shift_le hG (fun x => (M : ℤ) ∣ qf G x x - c) (fun x v => dvd_qf_lat hs hM v)
    m s hc b hb S fun x hx => ⟨hM.trans (hS x hx).1, (hS x hx).2⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine le_of_mul_le_mul_right ?_ hm'
  exact this.trans_eq (by ring)

end CountPart.Cusp
