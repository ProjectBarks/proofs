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

public import FunctionFieldKernel.Defs.Setting
public import FunctionFieldKernel.Algebra.Place
public import FunctionFieldKernel.Algebra.Integral
public import FunctionFieldKernel.Approx.Span
public import FunctionFieldKernel.Approx.Reduce

/-!
# The standard order and its local congruence subgroups
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Approx

open IsDedekindDomain
open KernelCore.Algebra (Q sc coord ofCoord coord_add coord_sub coord_neg coord_smul coord_zero
  coord_ofCoord ofCoord_coord coord_qmap ext_coord forall_coord Bd bd_iff bd_zero bd_smul_iff
  exists_bd mulC nadd_le nsub_le nadd_le_of nsub_le_of nmul_le emb qemb pi norm_int_le
  norm_int_lt_iff norm_int_eq_one finite_norm_gt_one finite_norm_ne_one finite_mem
  exists_int_of_norm_le exists_int_near norm_pi_lt norm_pi_pos pi_ne_zero
  norm_int_le_pi_pow_iff qinv Splits)

/-! ### Local bounds -/

section Local

variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}

theorem mulC_eq (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : mulC a b = 1 := by
  refine le_antisymm (max_le le_rfl (max_le ha (max_le hb ?_))) (le_max_left _ _)
  simpa using nmul_le ha hb

theorem bd_mul (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {C D : ℝ} {x y : Q F a b} (hx : Bd C x)
    (hy : Bd D y) : Bd (C * D) (x * y) := by
  simpa [mulC_eq ha hb] using hx.mul hy

theorem bd_mul1 (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {x y : Q F a b} (hx : Bd 1 x) (hy : Bd 1 y) :
    Bd 1 (x * y) := by simpa using bd_mul ha hb hx hy

theorem bd_nrd (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {C : ℝ} {x : Q F a b} (hx : Bd C x) :
    ‖nrd x‖ ≤ C * C := by
  have := hx.nrd
  rw [mulC_eq ha hb, one_mul] at this
  exact this

theorem bd_star {C : ℝ} {x : Q F a b} (hx : Bd C x) : Bd C (star x) := by
  rw [bd_iff] at *; simpa using hx

theorem bd_one : Bd 1 (1 : Q F a b) := by simp [bd_iff]

theorem bd_pure {C : ℝ} {x : Q F a b} (hx : Bd C x) : Bd C (pure x) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hx 0)
  rw [bd_iff] at *; simp [hC, hx]

theorem bd_sc {C : ℝ} {r : F} (h : ‖r‖ ≤ C) : Bd C (sc r : Q F a b) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  simp [bd_iff, h, hC]

theorem bd_smul_iff' {C : ℝ} {c : F} {x : Q F a b} (hc : c ≠ 0) :
    Bd C (c • x) ↔ Bd (C / ‖c‖) x := by
  have := bd_smul_iff (C := C / ‖c‖) (x := x) hc
  rwa [mul_div_cancel₀ _ (norm_ne_zero_iff.2 hc)] at this

theorem bd_re {C : ℝ} {x : Q F a b} (hx : Bd C x) : ‖x.re‖ ≤ C := hx 0

theorem val_pow {R : Type} [CommRing R] {a b : R} (g : SL1 a b) (n : ℕ) :
    (g ^ n).val = g.val ^ n := by

  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, SL1.val_mul, ih]

/-- The congruence subgroup `{g | g ∈ O, g - 1 ∈ t O}` for the standard order. -/
def cong (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (t : ℝ) (ht : 0 ≤ t) : Subgroup (SL1 a b) where
  carrier := {g | Bd 1 g.val ∧ Bd t (g.val - 1)}
  one_mem' := ⟨bd_one, by simpa using bd_zero ht⟩
  mul_mem' {g h} hg hh := by
    refine ⟨bd_mul1 ha hb hg.1 hh.1, ?_⟩
    rw [SL1.val_mul, show g.val * h.val - 1 = g.val * (h.val - 1) + (g.val - 1) by
      rw [mul_sub, mul_one]; abel]
    exact Bd.add (by simpa using bd_mul ha hb hg.1 hh.2) hg.2
  inv_mem' {g} hg := by
    refine ⟨bd_star hg.1, ?_⟩
    have := bd_star hg.2
    rwa [star_sub, star_one] at this

variable {ha : ‖a‖ ≤ 1} {hb : ‖b‖ ≤ 1} {t : ℝ} {ht : 0 ≤ t}

theorem mem_cong {g : SL1 a b} : g ∈ cong ha hb t ht ↔ Bd 1 g.val ∧ Bd t (g.val - 1) := Iff.rfl

theorem mem_cong_of_le (ht1 : t ≤ 1) {g : SL1 a b} (h : Bd t (g.val - 1)) :
    g ∈ cong ha hb t ht :=
  ⟨by simpa using (h.mono ht1).add bd_one, h⟩

theorem cong_mono {s : ℝ} {hs : 0 ≤ s} (h : s ≤ t) : cong ha hb s hs ≤ cong ha hb t ht :=
  fun _ hg => ⟨hg.1, hg.2.mono h⟩

theorem inv_mul_mem_cong {g h : SL1 a b} (hg : Bd 1 g.val) (hh : Bd 1 h.val) :
    g⁻¹ * h ∈ cong ha hb t ht ↔ Bd t (h.val - g.val) := by
  have e : (g⁻¹ * h).val - 1 = star g.val * (h.val - g.val) := by
    rw [mul_sub, ← SL1.val_inv, ← SL1.val_mul, ← SL1.val_mul, inv_mul_cancel, SL1.val_one]
  have e' : h.val - g.val = g.val * ((g⁻¹ * h).val - 1) := by
    rw [mul_sub, mul_one, ← SL1.val_mul, mul_inv_cancel_left]
  constructor
  · intro H; rw [e']; simpa using bd_mul ha hb hg H.2
  · intro H
    refine ⟨bd_mul1 ha hb (bd_star hg) hh, ?_⟩
    rw [e]; simpa using bd_mul ha hb (bd_star hg) H

end Local

/-! ### Global preliminaries -/

variable {k : Type} [Field k] [FFld k]

/-- The absolute value at `v` of a global element. -/
abbrev nv (v : Place k) (x : k) : ℝ := ‖emb v x‖

/-- Integrality in `k`. -/
def Itg (x : k) : Prop := ∀ v : Place k, nv v x ≤ 1

theorem itg_coe (x : OInt k) : Itg (x : k) := fun v => norm_int_le v x

theorem Itg.exists {x : k} (h : Itg x) : ∃ y : OInt k, (y : k) = x := exists_int_of_norm_le h

theorem nv_nat_le (v : Place k) (n : ℕ) : ‖(n : Kv v)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one _ n

theorem nv_natCast (v : Place k) (n : ℕ) : nv v n = ‖(n : Kv v)‖ := by simp [nv]

theorem itg_nat (n : ℕ) : Itg (n : k) := fun v => by rw [nv_natCast]; exact nv_nat_le v n

theorem nv_mul (v : Place k) (x y : k) : nv v (x * y) = nv v x * nv v y := by simp [nv]

theorem Itg.mul {x y : k} (hx : Itg x) (hy : Itg y) : Itg (x * y) := fun v => by
  rw [nv_mul]; exact KernelCore.Algebra.mle1 (hx v) (hy v)

theorem nv_pos (v : Place k) {x : k} (hx : x ≠ 0) : 0 < nv v x :=
  norm_pos_iff.2 ((map_ne_zero _).2 hx)

theorem nv_nat_lt_iff (v : Place k) (n : ℕ) : ‖(n : Kv v)‖ < 1 ↔ (n : OInt k) ∈ v.asIdeal := by
  rw [← norm_int_lt_iff]; simp

theorem nv_nat_eq_one {v : Place k} {n : ℕ} (h : (n : OInt k) ∉ v.asIdeal) : ‖(n : Kv v)‖ = 1 :=
  le_antisymm (nv_nat_le v n) (not_lt.1 (mt (nv_nat_lt_iff v n).1 h))

theorem itg_one : Itg (1 : k) := fun v => by simp [nv]

theorem Itg.prod {ι : Type} (s : Finset ι) {f : ι → k} (h : ∀ i ∈ s, Itg (f i)) :
    Itg (∏ i ∈ s, f i) :=
  Finset.prod_induction f Itg (fun _ _ => Itg.mul) itg_one h

theorem nv_prod (v : Place k) {ι : Type} (s : Finset ι) (f : ι → k) :
    nv v (∏ i ∈ s, f i) = ∏ i ∈ s, nv v (f i) := by simp [nv, norm_prod]

theorem nv_prod_le [DecidableEq (Place k)] {s : Finset (Place k)} {f : Place k → k}
    (h : ∀ i ∈ s, Itg (f i)) {w : Place k} (hw : w ∈ s) (v : Place k) :
    nv v (∏ i ∈ s, f i) ≤ nv v (f w) := by
  rw [← Finset.mul_prod_erase s f hw, nv_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Itg.prod _ (fun i hi => h i (Finset.mem_of_mem_erase hi)) v)

theorem nv_two (v : Place k) : ‖(2 : Kv v)‖ = 1 := by
  rw [← KernelCore.Algebra.emb_two]
  exact norm_int_eq_one fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h two_unit_OInt)

/-- A global uniformizer at `v`. -/
abbrev uf (v : Place k) : k := (KernelCore.Algebra.unif v : k)

theorem uf_ne (v : Place k) : uf v ≠ 0 := fun h => pi_ne_zero v (by simp [pi, h])

/-- Every element has an integral denominator. -/
theorem exists_den (x : k) : ∃ n : k, n ≠ 0 ∧ Itg n ∧ Itg (n * x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OInt k) x
  have hb0 : (b : k) ≠ 0 := KernelCore.Algebra.int_ne_zero (nonZeroDivisors.ne_zero hb)
  refine ⟨b, hb0, itg_coe b, ?_⟩
  rw [mul_div_cancel₀ _ hb0]; exact itg_coe a

/-- A common integral denominator. -/
theorem exists_den_fin {ι : Type} (s : Finset ι) (f : ι → k) :
    ∃ n : k, n ≠ 0 ∧ Itg n ∧ ∀ i ∈ s, Itg (n * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, itg_one, by simp⟩
  | insert i s _ ih =>
    obtain ⟨n, hn, hin, h⟩ := ih
    obtain ⟨m, hm, him, h'⟩ := exists_den (f i)
    refine ⟨n * m, mul_ne_zero hn hm, hin.mul him, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [mul_assoc]; exact hin.mul h'
    · rw [mul_comm n, mul_assoc]; exact him.mul (h j hj)

theorem pow_pi_anti (v : Place k) : Antitone fun n : ℕ => ‖pi v‖ ^ n :=
  pow_right_anti₀ (norm_nonneg _) (norm_pi_lt v).le

theorem exists_pow_pi_le (v : Place k) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ‖pi v‖ ^ n ≤ ε :=
  (exists_pow_lt_of_lt_one hε (norm_pi_lt v)).imp fun _ h => h.le

/-- Simultaneous approximation of local integers by a global integer. -/
theorem crt (V : Finset (Place k)) (x : ∀ v, Kv v) (hx : ∀ v ∈ V, ‖x v‖ ≤ 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ y : OInt k, ∀ v ∈ V, ‖emb v y - x v‖ ≤ ε := by
  classical
  obtain ⟨n, hn⟩ := exists_common V (fun v n => ‖pi v‖ ^ n ≤ ε)
    (fun v _ _ h h' => (pow_pi_anti v h).trans h') fun v _ => exists_pow_pi_le v hε
  have : ∀ v : V, ∃ y : OInt k, ‖emb v.1 y - x v‖ ≤ ε := fun v => exists_int_near (hx v v.2) hε
  choose y hy using this
  obtain ⟨r, hr⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := V) (fun v => v.asIdeal)
    (fun _ => n) (fun v _ => v.prime) (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) y
  refine ⟨r, fun v hv => ?_⟩
  have h1 := (norm_int_le_pi_pow_iff.2 (hr v hv)).trans (hn v hv)
  simp only [map_sub] at h1
  rw [← sub_add_sub_cancel _ (emb v (y ⟨v, hv⟩))]
  exact nadd_le_of h1 (hy ⟨v, hv⟩)

/-- An integral element clearing the denominators of finitely many local elements. -/
theorem exists_clear (V : Finset (Place k)) (x : ∀ v, Kv v) :
    ∃ n : k, n ≠ 0 ∧ Itg n ∧ ∀ v ∈ V, ‖emb v n * x v‖ ≤ 1 := by
  classical
  have key : ∀ v : Place k, ∃ e : ℕ, nv v (uf v ^ e) * ‖x v‖ ≤ 1 := fun v => by
    obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖x v‖ + 1) by positivity)
      (norm_pi_lt v)
    refine ⟨e, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at he
    simp only [nv, map_pow, norm_pow]
    nlinarith [pow_nonneg (norm_nonneg (pi v)) e]
  choose e he using key
  have hi : ∀ v ∈ V, Itg (uf v ^ e v) := fun v _ w => by
    simp only [nv, map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_int_le w _)
  refine ⟨∏ v ∈ V, uf v ^ e v, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (uf_ne v),
    Itg.prod V hi, fun v hv => ?_⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (nv_prod_le hi hv v) (norm_nonneg _)).trans (he v)

/-- Weak approximation for `k`. -/
theorem weak_k (V : Finset (Place k)) (x : ∀ v, Kv v) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : k, ∀ v ∈ V, ‖emb v y - x v‖ ≤ ε := by
  obtain ⟨n, hn, -, h⟩ := exists_clear V x
  have hpos : ∀ v : Place k, 0 < ‖emb v n‖ := fun v => nv_pos v hn
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, ∀ v ∈ V, δ ≤ ‖emb v n‖ * ε := by
    rcases V.eq_empty_or_nonempty with rfl | hV
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨w, -, hw⟩ := V.exists_min_image (fun v => ‖emb v n‖ * ε) hV
    exact ⟨_, mul_pos (hpos w) hε, hw⟩
  obtain ⟨y, hy⟩ := crt V (fun v => emb v n * x v) h hδ
  refine ⟨y / n, fun v hv => ?_⟩
  have hn0 : emb v n ≠ 0 := (map_ne_zero _).2 hn
  have : emb v (y / n) - x v = (emb v y - emb v n * x v) / emb v n := by
    rw [map_div₀]; field_simp
  rw [this, norm_div, div_le_iff₀' (hpos v)]
  exact (hy v hv).trans (hδv v hv)

end KernelCore.Approx

end
