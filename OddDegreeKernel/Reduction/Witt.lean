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

public import OddDegreeKernel.Reduction.Peel
import all OddDegreeKernel.Reduction.Peel

/-! Witt transitivity on hyperbolic pairs, in matrix form. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

section Field

variable {K : Type} [Field K] [CharZero K]

/-- The standard basis vector. -/
def eb (i : Fin n) : Fin n → K := Pi.single i 1

lemma bf_eb (A : Mat n K) (i j : Fin n) : bf A (eb i) (eb j) = A i j := bf_single A i j

lemma bf_eb_right (A : Mat n K) (x : Fin n → K) (j : Fin n) : bf A x (eb j) = ∑ i, x i * A i j := by
  simp [bf, eb, dotProduct]

lemma bf_eb_left (A : Mat n K) (x : Fin n → K) (i : Fin n) : bf A (eb i) x = ∑ j, A i j * x j := by
  simp [bf, eb]; rfl

lemma gram_mulVec (A g : Mat n K) (z : Fin n → Fin n → K) :
    gram A (fun i => g *ᵥ z i) = gram (pb g A) z := by
  ext i j; simp [gram, bf_pb]

lemma mulVec_cols (z : Fin n → Fin n → K) (x : Fin n → K) : cols z *ᵥ x = ∑ j, x j • z j := by
  ext i; simp [cols, mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma cols_mulVec_eb (z : Fin n → Fin n → K) (i : Fin n) : cols z *ᵥ eb i = z i := by
  ext k; simp [cols, eb]

lemma cols_eb : cols (eb : Fin n → Fin n → K) = 1 := by
  ext i j; simp [cols, eb, Matrix.one_apply, Pi.single_apply]

/-- Reflection in `u`. -/
def refl (A : Mat n K) (u : Fin n → K) : Mat n K :=
  1 - (2 / bf A u u) • vecMulVec u (A *ᵥ u)

lemma refl_mulVec (A : Mat n K) (u x : Fin n → K) :
    refl A u *ᵥ x = x - (2 / bf A u u * bf A x u) • u := by
  rw [refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul, dotProduct_comm]
  rfl

lemma bf_refl {A : Mat n K} (hA : Aᵀ = A) {u : Fin n → K} (hu : bf A u u ≠ 0) (x y : Fin n → K) :
    bf A (refl A u *ᵥ x) (refl A u *ᵥ y) = bf A x y := by
  rw [refl_mulVec, refl_mulVec]
  simp only [bf_sub_left, bf_sub_right, bf_smul_left, bf_smul_right, bf_comm hA u y]
  field_simp; ring

lemma pb_eq_of_bf {A B g : Mat n K} (h : ∀ x y, bf A (g *ᵥ x) (g *ᵥ y) = bf B x y) :
    pb g A = B := by
  ext i j; rw [← bf_single (pb g A), ← bf_single B, bf_pb, h]

/-- An isometry of `A` carrying `a` to `b` and fixing everything orthogonal to both. -/
def Moves (A : Mat n K) (a b : Fin n → K) : Prop :=
  ∃ g : Mat n K, pb g A = A ∧ g *ᵥ a = b ∧ ∀ x, bf A x a = 0 → bf A x b = 0 → g *ᵥ x = x

lemma Moves.trans {A : Mat n K} {a b c : Fin n → K} (h1 : Moves A a b) (h2 : Moves A b c)
    (hb : ∀ x, bf A x a = 0 → bf A x c = 0 → bf A x b = 0) : Moves A a c := by
  obtain ⟨g, hg, rfl, hgx⟩ := h1
  obtain ⟨k, hk, rfl, hkx⟩ := h2
  refine ⟨k * g, by rw [← pb_pb, hk, hg], by rw [mulVec_mulVec], fun x h1 h2 => ?_⟩
  rw [← mulVec_mulVec, hgx x h1 (hb x h1 h2), hkx x (hb x h1 h2) h2]

lemma moves_refl {A : Mat n K} (hA : Aᵀ = A) {u a b : Fin n → K} (hu : bf A u u ≠ 0)
    (hab : a - (2 / bf A u u * bf A a u) • u = b)
    (hx : ∀ x, bf A x a = 0 → bf A x b = 0 → bf A x u = 0) : Moves A a b :=
  ⟨refl A u, pb_eq_of_bf (bf_refl hA hu), by rw [refl_mulVec, hab], fun x h1 h2 => by
    rw [refl_mulVec, hx x h1 h2]; simp⟩

lemma moves_of_eq {A : Mat n K} (hA : Aᵀ = A) {a b : Fin n → K} (ha : bf A a a ≠ 0)
    (hab : bf A a a = bf A b b) : Moves A a b := by
  have hba := bf_comm hA b a
  have hm : bf A (a - b) (a - b) = 2 * bf A a a - 2 * bf A a b := by
    simp only [bf_sub_left, bf_sub_right, hba, ← hab]; ring
  have hp : bf A (a + b) (a + b) = 2 * bf A a a + 2 * bf A a b := by
    simp only [bf_add_left, bf_add_right, hba, ← hab]; ring
  by_cases h : bf A (a - b) (a - b) = 0
  · have hp0 : bf A (a + b) (a + b) ≠ 0 := by
      intro h'; apply ha
      have : (4 : K) * bf A a a = 0 := by linear_combination h + h' - hm - hp
      simpa using this
    refine (moves_refl hA (b := -b) hp0 ?_ ?_).trans
      (moves_refl hA (u := b) (hab ▸ ha) ?_ ?_) ?_
    · rw [show 2 / bf A (a + b) (a + b) * bf A a (a + b) = 1 by
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq hp0, hp, bf_add_right]; ring]
      simp
    · intro x h1 h2
      rw [bf_neg_right, neg_eq_zero] at h2
      rw [bf_add_right, h1, h2, add_zero]
    · have hb : bf A b b ≠ 0 := hab ▸ ha
      rw [bf_neg_left, show 2 / bf A b b * -bf A b b = -2 by field_simp]
      ext i; simp; ring
    · intro x _ h2; exact h2
    · intro x _ h2; rw [bf_neg_right, h2, neg_zero]
  · refine moves_refl hA h ?_ ?_
    · rw [show 2 / bf A (a - b) (a - b) * bf A a (a - b) = 1 by
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq h, hm, bf_sub_right]; ring]
      simp
    · intro x h1 h2
      rw [bf_sub_right, h1, h2, sub_zero]

/-- `v, w` is a hyperbolic pair. -/
def HPair (A : Mat n K) (v w : Fin n → K) : Prop :=
  bf A v v = 0 ∧ bf A w w = 0 ∧ bf A v w = 1

lemma HPair.norms {A : Mat n K} (hA : Aᵀ = A) {v w : Fin n → K} (h : HPair A v w) :
    bf A (v + w) (v + w) = 2 ∧ bf A (v - w) (v - w) = -2 ∧ bf A (v + w) (v - w) = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : bf A w v = 1 := (bf_comm hA _ _).trans h3
  simp only [bf_add_left, bf_add_right, bf_sub_left, bf_sub_right, h1, h2, h3, h4]
  norm_num

lemma eq_of_add_sub {v w e f : Fin n → K} (h1 : v + w = e + f) (h2 : v - w = e - f) :
    v = e ∧ w = f := by
  constructor <;> ext i <;> have a := congrFun h1 i <;> have b := congrFun h2 i <;>
    simp only [Pi.add_apply, Pi.sub_apply] at a b
  · linear_combination (a + b) / 2
  · linear_combination (a - b) / 2

lemma moves_pair {A : Mat n K} (hA : Aᵀ = A) {v w e f : Fin n → K} (h : HPair A v w)
    (h' : HPair A e f) : ∃ g : Mat n K, pb g A = A ∧ g *ᵥ v = e ∧ g *ᵥ w = f ∧
      ∀ x, bf A x v = 0 → bf A x w = 0 → bf A x e = 0 → bf A x f = 0 → g *ᵥ x = x := by
  obtain ⟨a1, a2, a3⟩ := h.norms hA
  obtain ⟨b1, b2, -⟩ := h'.norms hA
  obtain ⟨g, hg, hgv, hgx⟩ := moves_of_eq hA (a := v + w) (b := e + f) (by rw [a1]; norm_num)
    (a1.trans b1.symm)
  have iso : ∀ x y, bf A (g *ᵥ x) (g *ᵥ y) = bf A x y := fun x y => by rw [← bf_pb, hg]
  obtain ⟨k, hk, hkv, hkx⟩ := moves_of_eq hA (a := g *ᵥ (v - w)) (b := e - f)
    (by rw [iso, a2]; norm_num) (by rw [iso, a2, b2])
  have hfix : k *ᵥ (e + f) = e + f := hkx _ (by rw [← hgv, iso, a3]) (h'.norms hA).2.2
  obtain ⟨r1, r2⟩ := eq_of_add_sub (v := (k * g) *ᵥ v) (w := (k * g) *ᵥ w) (e := e) (f := f)
    (by rw [← mulVec_add, ← mulVec_mulVec, hgv, hfix])
    (by rw [← mulVec_sub, ← mulVec_mulVec, hkv])
  refine ⟨k * g, by rw [← pb_pb, hk, hg], r1, r2, fun x h1 h2 h3 h4 => ?_⟩
  have g1 := hgx x (by rw [bf_add_right, h1, h2, add_zero]) (by rw [bf_add_right, h3, h4, add_zero])
  rw [← mulVec_mulVec, g1]
  refine hkx x ?_ (by rw [bf_sub_right, h3, h4, sub_zero])
  rw [← g1, iso, bf_sub_right, h1, h2, sub_zero]

/-- The standard form over `K`. -/
def anu (n ν : ℕ) (K : Type) [CommRing K] : Mat n K := castM K (Anu n ν)

lemma anu_outer {ν : ℕ} {i : Fin n} (hi : Outer ν i) (j : Fin n) :
    anu n ν K i j = if j = i.rev then 1 else 0 := by
  have : (i.1 + j.1 + 1 = n) ↔ j = i.rev := by rw [Fin.ext_iff, Fin.val_rev]; have := i.2; omega
  simp only [anu, castM_apply, Anu, of_apply, this]
  rw [if_pos (show i.1 < ν ∨ n ≤ i.1 + ν from hi)]
  split_ifs <;> simp

lemma anu_mid {ν : ℕ} {i : Fin n} (hi : ¬ Outer ν i) (j : Fin n) :
    anu n ν K i j = if i = j then (-1) ^ ν else 0 := by
  simp only [anu, castM_apply, Anu, of_apply]
  rw [if_neg (show ¬ (i.1 < ν ∨ n ≤ i.1 + ν) from hi)]
  split_ifs <;> simp

lemma anu_symm (ν : ℕ) : (anu n ν K)ᵀ = anu n ν K := by
  ext i j
  rw [transpose_apply]
  by_cases hi : Outer ν i
  · rw [anu_outer hi]
    by_cases hj : Outer ν j
    · rw [anu_outer hj]
      have : i = j.rev ↔ j = i.rev := ⟨fun h => by rw [h, Fin.rev_rev], fun h => by
        rw [h, Fin.rev_rev]⟩
      simp only [this]
    · rw [anu_mid hj, if_neg (show ¬ j = i.rev from fun e => hj (e ▸ outer_rev.2 hi)),
        if_neg (show ¬ j = i from fun e => hj (e ▸ hi))]
  · rw [anu_mid hi]
    by_cases hj : Outer ν j
    · rw [anu_outer hj, if_neg (show ¬ i = j.rev from fun e => hi (e ▸ outer_rev.2 hj)),
        if_neg (show ¬ i = j from fun e => hi (e ▸ hj))]
    · rw [anu_mid hj]; simp only [eq_comm]

lemma bf_anu_outer {ν : ℕ} {i : Fin n} (hi : Outer ν i) (x : Fin n → K) :
    bf (anu n ν K) x (eb i) = x i.rev := by
  rw [bf_comm (anu_symm ν), bf_eb_left]; simp [anu_outer hi]

lemma bf_anu_mid {ν : ℕ} {x : Fin n → K} (hx : ∀ i, Outer ν i → x i = 0) :
    bf (anu n ν K) x x = (-1) ^ ν * ∑ i, x i * x i := by
  rw [mul_sum]
  simp only [bf, dotProduct, mulVec]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : Outer ν i
  · simp [hx i hi]
  · simp [anu_mid hi]; ring

lemma hpair_anu {ν : ℕ} (hν : 2 * ν ≤ n) {i : Fin n} (hi : i.1 < ν) :
    HPair (anu n ν K) (eb i) (eb i.rev) := by
  have ho : Outer ν i := Or.inl hi
  have hne : i ≠ i.rev := by rw [Ne, Fin.ext_iff, Fin.val_rev]; omega
  refine ⟨?_, ?_, ?_⟩ <;> rw [bf_eb]
  · rw [anu_outer ho, if_neg hne]
  · rw [anu_outer (outer_rev.2 ho), Fin.rev_rev, if_neg hne.symm]
  · rw [anu_outer ho, if_pos rfl]

end Field

lemma split_ne_zero {K : Type} [CommRing K] {A : Mat n K} {s : ℕ} {z : Fin n → Fin n → K}
    (hs : Split A s z) (hG : (gram A z).det ≠ 0) {i : Fin n} (hi : Outer s i) :
    bf A (z i) (z i.rev) ≠ 0 := fun h => hG <| det_eq_zero_of_row_eq_zero i fun j => by
  by_cases hj : j = i.rev
  · exact hj ▸ h
  · exact hs i j hi hj

lemma outer_mono {s t : ℕ} (hst : s ≤ t) {i : Fin n} (h : Outer s i) : Outer t i := by
  unfold Outer at *; omega

lemma outer_ne_rev {s : ℕ} (hs : 2 * s ≤ n) {i : Fin n} (hi : Outer s i) : i ≠ i.rev := by
  unfold Outer at hi; rw [Ne, Fin.ext_iff, Fin.val_rev]; have := i.2; omega

/-- A nonzero isotropic vector orthogonal to the first `k` standard pairs forces `k < ν`. -/
lemma lt_of_isotropic {ν k : ℕ} (hk : k ≤ ν) {v : Fin n → ℚ} (hv : v ≠ 0)
    (h0 : bf (anu n ν ℚ) v v = 0)
    (horth : ∀ i, Outer k i → bf (anu n ν ℚ) (eb i) v = 0) : k < ν := by
  refine lt_of_le_of_ne hk fun e => hv ?_
  subst e
  rw [bf_anu_mid fun i hi => by
    have := horth i.rev (outer_rev.2 hi)
    rwa [bf_comm (anu_symm k), bf_anu_outer (outer_rev.2 hi), Fin.rev_rev] at this] at h0
  have h1 : ∑ i, v i * v i = 0 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (by norm_num))
  rw [sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)] at h1
  ext i; exact mul_self_eq_zero.1 (h1 i (mem_univ i))

/-- Align the first `k` pairs of `z` with the standard ones. -/
lemma align {ν s : ℕ} (hν : 2 * ν ≤ n) (hs : 2 * s ≤ n) {z : Fin n → Fin n → ℚ}
    (hsp : Split (anu n ν ℚ) s z) (hG : (gram (anu n ν ℚ) z).det ≠ 0) (k : ℕ) (hk : k ≤ s) :
    k ≤ ν ∧ ∃ g : Mat n ℚ, pb g (anu n ν ℚ) = anu n ν ℚ ∧
      ∀ i : Fin n, i.1 < k → g *ᵥ z i = eb i ∧
        g *ᵥ z i.rev = bf (anu n ν ℚ) (z i) (z i.rev) • eb i.rev := by
  induction k with
  | zero => exact ⟨Nat.zero_le _, 1, pb_one _, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨hkν, g, hg, hgz⟩ := ih (by omega)
    set N := anu n ν ℚ with hN
    have hA : Nᵀ = N := anu_symm ν
    have iso : ∀ x y, bf N (g *ᵥ x) (g *ᵥ y) = bf N x y := fun x y => by rw [← bf_pb, hg]
    let lo : Fin n := ⟨k, by omega⟩
    have hlo : Outer s lo := Or.inl hk
    have hhi : Outer s lo.rev := outer_rev.2 hlo
    have nlo : ¬ Outer k lo := by show ¬ (k < k ∨ n ≤ k + k); omega
    have nhi : ¬ Outer k lo.rev := by rwa [outer_rev]
    have hne := outer_ne_rev hs hlo
    set m := bf N (z lo) (z lo.rev) with hm
    have hm0 : m ≠ 0 := split_ne_zero hsp hG hlo
    -- orthogonality of earlier standard vectors to later ones
    have orth : ∀ i j, Outer k i → ¬ Outer k j → bf N (eb i) (g *ᵥ z j) = 0 := fun i j hi hj => by
      have z0 : bf N (z i) (z j) = 0 := hsp i j (outer_mono (by omega) hi)
        fun e => hj (e ▸ outer_rev.2 hi)
      rw [← iso] at z0
      by_cases hi' : i.1 < k
      · rwa [(hgz i hi').1] at z0
      · have : i.rev.1 < k := by unfold Outer at hi; rw [Fin.val_rev]; have := i.2; omega
        have := (hgz _ this).2
        rw [Fin.rev_rev] at this
        rw [this, bf_smul_left] at z0
        have := split_ne_zero hsp hG (outer_mono (show k ≤ s by omega) (outer_rev.2 hi))
        rw [Fin.rev_rev] at this
        exact (mul_eq_zero.1 z0).resolve_left this
    have hp : HPair N (g *ᵥ z lo) (m⁻¹ • g *ᵥ z lo.rev) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp only [bf_smul_left, bf_smul_right, iso]
      · exact hsp _ _ hlo hne
      · rw [hsp _ _ hhi (by rw [Fin.rev_rev]; exact hne.symm)]; simp
      · exact inv_mul_cancel₀ hm0
    have hlt : k < ν := lt_of_isotropic hkν (v := g *ᵥ z lo) (fun e => by
      have := hp.2.2; rw [e] at this; simp [bf] at this) hp.1 fun i hi => orth i lo hi nlo
    have hstd : ∀ i j, Outer k i → ¬ Outer k j → Outer ν j → bf N (eb i) (eb j) = 0 :=
      fun i j hi hj _ => by
        rw [bf_eb, hN, anu_outer (outer_mono hkν hi)]
        exact if_neg fun (e : j = i.rev) => hj (e ▸ outer_rev.2 hi)
    obtain ⟨g', hg', g1, g2, gfix⟩ := moves_pair hA hp (hpair_anu hν (i := lo) hlt)
    have fix : ∀ i, Outer k i → g' *ᵥ eb i = eb i := fun i hi =>
      gfix _ (orth i lo hi nlo) (by rw [bf_smul_right, orth i _ hi nhi, mul_zero])
        (hstd i lo hi nlo (Or.inl hlt)) (hstd i _ hi nhi (outer_rev.2 (Or.inl hlt)))
    refine ⟨hlt, g' * g, by rw [← pb_pb, hg', hg], fun i hi => ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [(hgz i hi).1, (hgz i hi).2, mulVec_smul, fix i (Or.inl hi),
        fix _ (outer_rev.2 (Or.inl hi))]
      exact ⟨rfl, rfl⟩
    · obtain rfl : i = lo := Fin.ext hi
      refine ⟨g1, ?_⟩
      rw [← g2, ← mulVec_smul, smul_smul, ← hm, mul_inv_cancel₀ hm0, one_smul]

/-- `Q` is diagonal on the first `s` pairs and preserves the middle block. -/
def Blocky {K : Type} [Zero K] (s : ℕ) (Q : Mat n K) : Prop :=
  ∀ i j, i ≠ j → (Outer s i ∨ Outer s j) → Q i j = 0

lemma Blocky.inv {s : ℕ} {Q : Mat n ℚ} (hQ : Blocky s Q) (hd : IsUnit Q.det) : Blocky s Q⁻¹ := by
  have key : ∀ i j, Outer s i → (Q * Q⁻¹) i j = Q i i * Q⁻¹ i j := fun i j hi => by
    rw [Matrix.mul_apply, sum_eq_single i (fun k _ hk => by rw [hQ i k hk.symm (Or.inl hi),
      zero_mul]) (by simp)]
  have key' : ∀ i j, Outer s j → (Q⁻¹ * Q) i j = Q⁻¹ i j * Q j j := fun i j hj => by
    rw [Matrix.mul_apply, sum_eq_single j (fun k _ hk => by rw [hQ k j hk (Or.inr hj),
      mul_zero]) (by simp)]
  intro i j hij ho
  rcases ho with hi | hj
  · have h1 := key i i hi
    have h2 := key i j hi
    rw [mul_nonsing_inv _ hd] at h1 h2
    rw [one_apply_eq] at h1
    rw [one_apply_ne hij] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left fun e => by simp [e] at h1
  · have h1 := key' j j hj
    have h2 := key' i j hj
    rw [nonsing_inv_mul _ hd] at h1 h2
    rw [one_apply_eq] at h1
    rw [one_apply_ne hij] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right fun e => by simp [e] at h1

/-- A split form congruent to `A_ν` is congruent to it by a block diagonal matrix. -/
theorem exists_blocky {ν s : ℕ} (hν : 2 * ν ≤ n) (hs : 2 * s ≤ n) {G P : Mat n ℚ}
    (hP : pb P (anu n ν ℚ) = G) (hsp : Split G s eb) (hG : G.det ≠ 0) :
    s ≤ ν ∧ ∃ Q : Mat n ℚ, Blocky s Q ∧ pb Q G = anu n ν ℚ := by
  set z : Fin n → Fin n → ℚ := fun i => P *ᵥ eb i with hz
  have hzg : gram (anu n ν ℚ) z = G := by
    rw [hz, gram_mulVec, hP, gram_eq, cols_eb, pb_one]
  have hzb : ∀ i j, bf (anu n ν ℚ) (z i) (z j) = bf G (eb i) (eb j) := fun i j => by
    rw [hz, ← bf_pb, hP]
  have hsp' : Split (anu n ν ℚ) s z := fun i j hi hj => by rw [hzb]; exact hsp i j hi hj
  obtain ⟨hsν, g, hg, hgz⟩ := align hν hs hsp' (hzg ▸ hG) s le_rfl
  refine ⟨hsν, ?_⟩
  set R := g * P with hR
  have hRG : pb R (anu n ν ℚ) = G := by rw [hR, ← pb_pb, hg, hP]
  have hcol : ∀ j, R *ᵥ eb j = g *ᵥ z j := fun j => by rw [hR, ← mulVec_mulVec]
  have hent : ∀ i j, R i j = (g *ᵥ z j) i := fun i j => by rw [← hcol]; simp [eb]
  have hout : ∀ j, Outer s j → ∃ t : ℚ, g *ᵥ z j = t • eb j := fun j hj => by
    by_cases hj' : j.1 < s
    · exact ⟨1, by rw [(hgz j hj').1, one_smul]⟩
    · have : j.rev.1 < s := by unfold Outer at hj; rw [Fin.val_rev]; have := j.2; omega
      have := (hgz _ this).2
      rw [Fin.rev_rev] at this
      exact ⟨_, this⟩
  have hB : Blocky s R := fun i j hij ho => by
    rw [hent]
    by_cases hj : Outer s j
    · obtain ⟨t, ht⟩ := hout j hj
      simp [ht, eb, hij]
    · have hi := ho.resolve_right hj
      obtain ⟨t, ht⟩ := hout i.rev (outer_rev.2 hi)
      have h0 : bf (anu n ν ℚ) (g *ᵥ z i.rev) (g *ᵥ z j) = 0 := by
        rw [← bf_pb, hg]
        exact hsp' _ _ (outer_rev.2 hi) (by rw [Fin.rev_rev]; exact hij.symm)
      have ht0 : t ≠ 0 := fun e => by
        have := split_ne_zero hsp' (hzg ▸ hG) (outer_rev.2 hi)
        rw [← hg, bf_pb, ht, e] at this
        simp [bf] at this
      rw [ht, bf_smul_left, bf_comm (anu_symm ν), bf_anu_outer (outer_mono hsν (outer_rev.2 hi)),
        Fin.rev_rev] at h0
      exact (mul_eq_zero.1 h0).resolve_left ht0
  have hd : IsUnit R.det := by
    rw [isUnit_iff_ne_zero]; intro e; apply hG; rw [← hRG, det_pb, e]; simp
  refine ⟨R⁻¹, hB.inv hd, ?_⟩
  rw [← hRG, pb_pb, mul_nonsing_inv _ hd, pb_one]

end
end Inputs.BB
