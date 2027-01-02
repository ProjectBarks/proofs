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

public import SuperApproximation.Calculus.Series
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# A word computing sums in exponential coordinates

For every finite set of letters and every order `n` there are a word `w` and an integer
`D > 0` such that `log w(exp(x₁ t), …, exp(x_s t)) ≡ D (x₁ + ⋯ + x_s) t` modulo `t^n`,
in every associative `ℚ`-algebra. This is the formal content of
[He–de Saxcé, arXiv:2103.06679v1, Lemma 3.6]. The word is built by cancelling one degree at a
time: `w ↦ w^(2^n) · w(g²)⁻¹`.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Ser

noncomputable section

namespace Ser
variable {A : Type*} [Ring A] {K : ℕ}

theorem mono_zsmul (n : ℕ) (r : ℤ) (x : A) : (mono n (r • x) : Ser K A) = r • mono n x := by
  ext m hm
  rw [cf_zsmul, cf_mono, cf_mono]
  split_ifs <;> simp

theorem mono_add (n : ℕ) (x y : A) : (mono n (x + y) : Ser K A) = mono n x + mono n y := by
  ext m hm
  rw [cf_add, cf_mono, cf_mono, cf_mono]
  split_ifs <;> simp

theorem mono_sum {ι : Type*} (n : ℕ) (s : Finset ι) (x : ι → A) :
    (mono n (∑ i ∈ s, x i) : Ser K A) = ∑ i ∈ s, mono n (x i) := by
  ext m hm
  rw [cf_sum]
  simp only [cf_mono]
  split_ifs <;> simp

theorem scale_mono (r : ℤ) (n : ℕ) (x : A) : scale r (mono n x : Ser K A) = r ^ n • mono n x := by
  rw [← mono_zsmul]
  ext m hm
  rw [cf_scale, cf_mono, cf_mono]
  split_ifs with h
  · rw [h.1]
  · simp

theorem ord_succ_sub_mono {n : ℕ} {u : Ser K A} (h : Ord n u) :
    Ord (n + 1) (u - mono n (cf n u)) := fun m hm => by
  rw [cf_sub, cf_mono]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
  · simp [h m hm, hm.ne]
  · by_cases hK : m < K
    · simp [hK]
    · simp [hK, cf_of_le (not_lt.1 hK)]

/-- Combinations of two elements commuting below degree `m` commute there. -/
theorem ord_comm_comb {m : ℕ} {a b : Ser K A} (h : Ord m (a * b - b * a)) (p q r s : ℤ) :
    Ord m ((p • a + q • b) * (r • a + s • b) - (r • a + s • b) * (p • a + q • b)) := by
  have key : ∀ {R : Type _} [Ring R] {a b : R}, Commute a b →
      Commute (p • a + q • b) (r • a + s • b) := fun {R _ a b} h =>
    ((((Commute.refl a).smul_left p).smul_right r).add_right ((h.smul_left p).smul_right s)).add_left
      ((((h.symm.smul_left q).smul_right r)).add_right (((Commute.refl b).smul_left q).smul_right s))
  rcases le_total m K with hm | hm
  · rw [← cut_eq_iff hm]
    simp only [map_mul, map_add, map_zsmul]
    have hc : Commute (cut hm a) (cut hm b) := by
      have := (cut_eq_iff hm).2 h
      rwa [map_mul, map_mul] at this
    exact key hc
  · rw [(key (sub_eq_zero.1 (h.mono' hm).eq_zero)).eq, sub_self]
    exact Ord.zero m

theorem ord_comm_sub {m : ℕ} {u u' v v' : Ser K A} (h : Ord m (u - u')) (h' : Ord m (v - v'))
    (hc : Ord m (u' * v' - v' * u')) : Ord m (u * v - v * u) := by
  have := ((ord_sub_mul h h').add hc).sub (ord_sub_mul h' h)
  convert this using 1
  abel

section
variable [Algebra ℚ A]

/-- Below degree `m`, logarithms add when the arguments commute there. -/
theorem ord_lg_mul_sub {m : ℕ} {u v : Ser K A} (hc : Ord m (u * v - v * u)) (hu : Ord 1 u)
    (hv : Ord 1 v) : Ord m (lg (ex u * ex v) - (u + v)) := by
  have := ord_lg_sub (ord_ex_mul_ex_sub hc hu hv)
    (ord_mul_sub_one (ord_ex hu hu) (ord_ex hv hv)) (ord_ex (hu.add hv) (hu.add hv))
  rwa [lg_ex (hu.add hv)] at this

/-- The inverse of a unit congruent to `1` is congruent to `1`. -/
theorem ord_inv_sub_one {g : (Ser K A)ˣ} (h : Ord 1 ((g : Ser K A) - 1)) :
    Ord 1 (((g⁻¹ : (Ser K A)ˣ) : Ser K A) - 1) := by
  have h1 := ord_lg h h
  have e : g = exU _ h1 := Units.ext (ex_lg h).symm
  rw [e]
  exact ord_ex h1.neg h1.neg

/-- Every value of a word on units congruent to `1` is congruent to `1`. -/
theorem ord_word_sub_one {ι : Type*} (w : FreeGroup ι) (g : ι → (Ser K A)ˣ)
    (hg : ∀ i, Ord 1 ((g i : Ser K A) - 1)) :
    Ord 1 ((FreeGroup.lift g w : Ser K A) - 1) := by
  induction w using FreeGroup.induction_on with
  | one => simpa using Ord.zero 1
  | of i => rw [FreeGroup.lift_apply_of]; exact hg i
  | inv_of i ih => rw [map_inv]; exact ord_inv_sub_one ih
  | mul x y hx hy => rw [map_mul, Units.val_mul]; exact ord_mul_sub_one hx hy

end

end Ser

/-- The exponential of `x t` as a unit. -/
def genU (K : ℕ) {A : Type*} [Ring A] [Algebra ℚ A] (x : A) : (Ser K A)ˣ :=
  exU (mono 1 x) (ord_mono x)

/-- The logarithm of the value of a word on the exponentials of the `x i t`. -/
def wordLog (K : ℕ) {A ι : Type*} [Ring A] [Algebra ℚ A] (w : FreeGroup ι) (x : ι → A) :
    Ser K A :=
  lg (FreeGroup.lift (fun i => genU K (x i)) w : Ser K A)

section
variable {A ι : Type*} [Ring A] [Algebra ℚ A] {K : ℕ}

theorem ord_word (w : FreeGroup ι) (x : ι → A) :
    Ord 1 ((FreeGroup.lift (fun i => genU K (x i)) w : Ser K A) - 1) :=
  ord_word_sub_one w _ fun i => ord_ex (ord_mono (x i)) (ord_mono (x i))

theorem ord_wordLog (w : FreeGroup ι) (x : ι → A) : Ord 1 (wordLog K w x) :=
  ord_lg (ord_word w x) (ord_word w x)

theorem ex_wordLog (w : FreeGroup ι) (x : ι → A) :
    ex (wordLog K w x) = (FreeGroup.lift (fun i => genU K (x i)) w : Ser K A) :=
  ex_lg (ord_word w x)

theorem wordLog_zpow (w : FreeGroup ι) (x : ι → A) (r : ℤ) :
    wordLog K (w ^ r) x = r • wordLog K w x := by
  have e : FreeGroup.lift (fun i => genU K (x i)) w = exU _ (ord_wordLog w x) :=
    Units.ext (ex_wordLog w x).symm
  rw [wordLog, map_zpow, e, ← ex_zsmul, lg_ex ((ord_wordLog w x).zsmul r)]

/-- Squaring every letter. -/
def sqWord (w : FreeGroup ι) : FreeGroup ι := FreeGroup.lift (fun i => FreeGroup.of i ^ 2) w

theorem wordLog_sqWord (w : FreeGroup ι) (x : ι → A) :
    wordLog K (sqWord w) x = scale 2 (wordLog K w x) := by
  have e : (FreeGroup.lift (fun i => genU K (x i))).comp
      (FreeGroup.lift fun i => FreeGroup.of i ^ 2) =
      (Units.map (scale 2 : Ser K A →+* Ser K A).toMonoidHom).comp
        (FreeGroup.lift fun i => genU K (x i)) := by
    refine FreeGroup.ext_hom _ _ fun i => Units.ext ?_
    simp only [MonoidHom.comp_apply, map_pow, FreeGroup.lift_apply_of, Units.val_pow_eq_pow_val,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    change ex (mono 1 (x i)) ^ 2 = scale 2 (ex (mono 1 (x i)))
    rw [map_ex _ (ord_mono _), scale_mono, ← ex_nsmul (ord_mono _), pow_one]
    norm_cast
  rw [wordLog, wordLog, map_lg _ (ord_word w x), sqWord, ← MonoidHom.comp_apply, e]
  rfl

theorem wordLog_mul_sub {m : ℕ} (w w' : FreeGroup ι) (x : ι → A)
    (hc : Ord m (wordLog K w x * wordLog K w' x - wordLog K w' x * wordLog K w x)) :
    Ord m (wordLog K (w * w') x - (wordLog K w x + wordLog K w' x)) := by
  have := ord_lg_mul_sub hc (ord_wordLog w x) (ord_wordLog w' x)
  rwa [ex_wordLog, ex_wordLog, ← Units.val_mul, ← map_mul] at this

end

/-- `w` computes `D` times the sum of its arguments below degree `n`. -/
def IsSumWord.{u} {ι : Type} [Fintype ι] (n : ℕ) (w : FreeGroup ι) (D : ℕ) : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra ℚ A] (K : ℕ) (x : ι → A),
    Ord n (wordLog K w x - (D : ℤ) • mono 1 (∑ i, x i))

theorem ord_comm_two {A : Type*} [Ring A] {K m : ℕ} (u v : Ser K A) (hu : Ord 1 u)
    (hv : Ord 1 v) (hm : m ≤ 2) : Ord m (u * v - v * u) :=
  ((hu.mul hv).sub (hv.mul hu)).mono' hm

theorem isSumWord_two.{u} {ι : Type} [Fintype ι] (s : Finset ι) :
    ∃ w : FreeGroup ι, ∀ (A : Type u) [Ring A] [Algebra ℚ A] (K : ℕ) (x : ι → A),
      Ord 2 (wordLog K w x - mono 1 (∑ i ∈ s, x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun A _ _ K x => ?_⟩
    have : (mono 1 (0 : A) : Ser K A) = 0 := by ext; simp
    simpa [wordLog, lg, this] using Ord.zero 2
  | insert i s hi ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨FreeGroup.of i * w, fun A _ _ K x => ?_⟩
    have h1 : wordLog K (FreeGroup.of i) x = mono 1 (x i) := by
      rw [wordLog, FreeGroup.lift_apply_of]; exact lg_ex (ord_mono _)
    have := (wordLog_mul_sub (FreeGroup.of i) w x
      (ord_comm_two _ _ (ord_wordLog _ x) (ord_wordLog _ x) le_rfl)).add (hw A K x)
    rw [h1] at this
    rw [sum_insert hi, mono_add]
    convert this using 1
    abel

theorem IsSumWord.step.{u} {ι : Type} [Fintype ι] {n D : ℕ} {w : FreeGroup ι} (hn : 2 ≤ n)
    (h : IsSumWord.{u} n w D) : IsSumWord.{u} (n + 1) (w ^ (2 ^ n : ℤ) * (sqWord w)⁻¹) ((2 ^ n - 2) * D) := by
  intro A _ _ K x
  set a : Ser K A := (D : ℤ) • mono 1 (∑ i, x i) with ha
  set z := wordLog K w x
  have hz : Ord n (z - a) := h A K x
  set b : Ser K A := mono n (cf n (z - a))
  have hb : Ord (n + 1) (z - (a + b)) := by
    have := ord_succ_sub_mono hz
    rwa [sub_sub] at this
  have hao : Ord 1 a := (ord_mono _).zsmul _
  have hbo : Ord n b := ord_mono _
  have hsa : scale 2 a = (2 : ℤ) • a := by rw [ha, map_zsmul, scale_mono, pow_one, smul_comm]
  have hsb : scale 2 b = (2 ^ n : ℤ) • b := scale_mono _ _ _
  set u := wordLog K (w ^ (2 ^ n : ℤ)) x
  set v := wordLog K (sqWord w)⁻¹ x
  have hu : u = (2 ^ n : ℤ) • z := wordLog_zpow _ _ _
  have hv : v = -scale 2 z := by
    have := wordLog_zpow (K := K) (sqWord w) x (-1)
    rw [_root_.zpow_neg_one, neg_one_zsmul, wordLog_sqWord] at this
    exact this
  have hu' : Ord (n + 1) (u - ((2 ^ n : ℤ) • a + (2 ^ n : ℤ) • b)) := by
    rw [hu, ← smul_add, ← smul_sub]; exact hb.zsmul _
  have hv' : Ord (n + 1) (v - -((2 : ℤ) • a + (2 ^ n : ℤ) • b)) := by
    rw [hv, ← hsa, ← hsb, ← map_add, neg_sub_neg, ← map_sub, ← neg_sub, map_neg]
    exact (hb.scale' 2).neg
  have hab : Ord (n + 1) (a * b - b * a) :=
    ((hao.mul hbo).sub ((hbo.mul hao).mono' (by omega))).mono' (by omega)
  have hc : Ord (n + 1) (u * v - v * u) := by
    refine ord_comm_sub hu' hv' ?_
    simpa only [neg_smul, neg_add] using ord_comm_comb hab (2 ^ n) (2 ^ n) (-2) (-(2 ^ n))
  have hD : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := (((wordLog_mul_sub _ _ x hc).add hu').add hv')
  rw [Nat.cast_mul, Nat.cast_sub hD, mul_smul, ← ha]
  convert this using 1
  push_cast
  rw [sub_smul]
  abel

/-- **Formal exact-sum word.** -/
theorem exists_isSumWord.{u} (ι : Type) [Fintype ι] (n : ℕ) :
    ∃ (w : FreeGroup ι) (D : ℕ), 0 < D ∧ IsSumWord.{u} n w D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 2 with hn | hn
    · obtain ⟨w, hw⟩ := isSumWord_two.{u} (univ : Finset ι)
      exact ⟨w, 1, one_pos, fun A _ _ K x => by simpa using (hw A K x).mono' hn⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨w, D, hD, h⟩ := ih m (by omega)
      refine ⟨_, _, Nat.mul_pos (Nat.sub_pos_of_lt ?_) hD, h.step (by omega)⟩
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)

end

end Calculus
