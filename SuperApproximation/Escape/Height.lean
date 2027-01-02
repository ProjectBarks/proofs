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

public import SuperApproximation.Escape.Hyperplane

/-!
# Heights and reductions of orbit points

`Small D B x`: `D x` is an integer of absolute value at most `B`. Orbit points after `n`
steps have exponentially bounded height. `Faithful lam`: the form `lam` over `ZMod m` has
trivial annihilator.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset Module Matrix
open Shared (act actSub DvdS Primitive)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Divisibility in `ℤ[1/q₀]` -/

section Red
variable {q₀ m : ℕ}

theorem dvdS_iff (hm : m.Coprime q₀) (hm0 : 0 < m) (x : sint q₀) :
    DvdS q₀ m x ↔ sintMod hm x = 0 := by
  have : NeZero m := ⟨hm0.ne'⟩
  constructor
  · rintro ⟨y, hy, e⟩
    have : x = (m : sint q₀) * ⟨y, hy⟩ := Subtype.ext (by simpa using e)
    rw [this, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    have h' := (ratMod_eq_iff (coprime_den x.2 hm) 0).1 h
    rw [zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    obtain ⟨z, hz⟩ := h'
    refine ⟨z / (x : ℚ).den, inSInt_of_dvd (n := z) x.2 (x : ℚ).den_ne_zero
      (by field_simp), ?_⟩
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    have : ((x : ℚ).num : ℚ) = m * z := by exact_mod_cast hz
    rw [num_eq] at this
    field_simp
    linarith

/-- The form `lam` has trivial annihilator. -/
def Faithful {r : ℕ} (lam : Fin r → ZMod m) : Prop :=
  ∀ t : ZMod m, (∀ i, t * lam i = 0) → t = 0

theorem faithful_of_primitive {r : ℕ} (hm0 : 0 < m) {l : Fin r → ℤ} (hl : Primitive m l) :
    Faithful fun i => (l i : ZMod m) := by
  have : NeZero m := ⟨hm0.ne'⟩
  intro t ht
  rw [← ZMod.natCast_zmod_val t, ZMod.natCast_eq_zero_iff]
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  obtain ⟨i, hi⟩ := hl p hp ((dvd_pow_self p hk0.ne').trans hk)
  have h1 : (m : ℤ) ∣ (t.val : ℤ) * l i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using ht i
  have h2 : m ∣ t.val * (l i).natAbs := by
    have := Int.natAbs_dvd_natAbs.2 h1; rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
  have h3 : (p ^ k).Coprime (l i).natAbs :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h =>
      hi (Int.ofNat_dvd_left.2 h))
  exact h3.dvd_of_dvd_mul_right (hk.trans h2)

theorem Faithful.vecMul {r : ℕ} {lam : Fin r → ZMod m} (h : Faithful lam)
    {R R' : Matrix (Fin r) (Fin r) (ZMod m)} (hR : R * R' = 1) : Faithful (lam ᵥ* R) := by
  intro t ht
  refine h t fun i => ?_
  have e : t • (lam ᵥ* R) = 0 := funext ht
  have e2 : t • lam = 0 := by
    rw [← smul_vecMul] at e
    rw [← vecMul_one (t • lam), ← hR, ← vecMul_vecMul, e, zero_vecMul]
  exact congrFun e2 i

theorem Faithful.det_eq_zero {r : ℕ} {lam : Fin r → ZMod m} (h : Faithful lam)
    {A : Matrix (Fin r) (Fin r) (ZMod m)} (hA : ∀ i, lam ⬝ᵥ A i = 0) : A.det = 0 := by
  have e : A *ᵥ lam = 0 := funext fun i => (dotProduct_comm _ _).trans (hA i)
  have e2 : A.det • lam = 0 := by
    rw [← one_mulVec (A.det • lam), mulVec_smul, ← smul_mulVec, ← adjugate_mul, ← mulVec_mulVec,
      e, mulVec_zero]
  exact h _ fun i => congrFun e2 i

end Red

/-! ### Heights -/

/-- `D x` is an integer of absolute value at most `B`. -/
def Small (D : ℕ) (B : ℝ) (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = D * x ∧ |(z : ℝ)| ≤ B

theorem Small.mono {D : ℕ} {B B' : ℝ} {x : ℚ} (h : Small D B x) (hB : B ≤ B') : Small D B' x :=
  let ⟨z, hz, h'⟩ := h; ⟨z, hz, h'.trans hB⟩

theorem Small.mul {D E : ℕ} {B C : ℝ} {x y : ℚ} (h : Small D B x) (h' : Small E C y) :
    Small (D * E) (B * C) (x * y) := by
  obtain ⟨z, hz, hB⟩ := h
  obtain ⟨w, hw, hC⟩ := h'
  refine ⟨z * w, by push_cast; rw [hz, hw]; ring, ?_⟩
  push_cast; rw [abs_mul]
  exact mul_le_mul hB hC (abs_nonneg _) ((abs_nonneg _).trans hB)

theorem Small.sum {ι : Type*} (s : Finset ι) {D : ℕ} {B : ℝ} {x : ι → ℚ}
    (h : ∀ i ∈ s, Small D B (x i)) : Small D (#s * B) (∑ i ∈ s, x i) := by
  choose! z hz hB using h
  refine ⟨∑ i ∈ s, z i, by push_cast; rw [mul_sum]; exact sum_congr rfl hz, ?_⟩
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hB).trans ?_)
  simp

theorem exists_small {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {ι : Type*} [Finite ι] (x : ι → ℚ)
    (hx : ∀ i, InSInt q₀ (x i)) : ∃ K : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ i, Small (q₀ ^ K) B (x i) := by
  have := Fintype.ofFinite ι
  choose k hk using hx
  set K := ∑ i, k i
  have hD : ∀ i, ∃ z : ℤ, (z : ℚ) = (q₀ ^ K : ℕ) * x i := fun i => by
    obtain ⟨e, he⟩ := (hk i).trans (pow_dvd_pow q₀
      (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)))
    refine ⟨(x i).num * e, ?_⟩
    rw [show q₀ ^ K = (x i).den * e from he]
    push_cast; rw [num_eq]; ring
  choose z hz using hD
  refine ⟨K, 1 + ∑ i, |(z i : ℝ)|, le_add_of_nonneg_right (by positivity), fun i =>
    ⟨z i, hz i, ?_⟩⟩
  have := single_le_sum (f := fun i => |(z i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
  linarith

/-- Orbit points after `n` steps have exponentially bounded height. -/
theorem exists_height {q₀ r : ℕ} (hq₀ : 1 ≤ q₀) {Γ : Type*} [Group Γ] (Ω : Finset Γ)
    (ρ : Γ →* GL (Fin r) ℚ) (hρ : ∀ g, InGL q₀ (ρ g)) (v : Fin r → ℚ)
    (hv : ∀ i, InSInt q₀ (v i)) :
    ∃ K : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ n, ∀ g ∈ walkSupp Ω n, ∀ i,
      Small ((q₀ ^ K) ^ (n + 1)) (B ^ (n + 1)) (act (ρ g) v i) := by
  obtain ⟨K, B, hB, hS⟩ := exists_small hq₀
    (Sum.elim v fun t : Ω × Fin r × Fin r => (ρ t.1 : Matrix (Fin r) (Fin r) ℚ) t.2.1 t.2.2)
    (by rintro (i | ⟨s, i, j⟩); exacts [hv i, (hρ s i j).1])
  set B' := (r + 1) * B with hB'
  have hB1 : B ≤ B' := le_mul_of_one_le_left (by linarith) (by simp)
  refine ⟨K, B', hB.trans hB1, fun n => ?_⟩
  induction n with
  | zero =>
    intro g hg i
    obtain ⟨w, rfl⟩ := mem_walkSupp_iff.1 hg
    have : wprod w = 1 := by simp [wprod]
    rw [this, map_one, act_one, zero_add, pow_one, pow_one]
    exact (hS (.inl i)).mono hB1
  | succ n ih =>
    intro g hg i
    obtain ⟨w, rfl⟩ := mem_walkSupp_iff.1 hg
    rw [← Fin.cons_self_tail w, wprod_cons, map_mul, act_mul]
    have := Small.sum univ fun j _ =>
      (hS (.inr (w 0, i, j))).mul (ih _ (mem_walkSupp (Fin.tail w)) j)
    rw [pow_succ' (q₀ ^ K), pow_succ' B']
    refine this.mono ?_
    rw [card_univ, Fintype.card_fin]
    have : 0 ≤ B * B' ^ (n + 1) := by positivity
    rw [hB'] at *
    nlinarith

/-- `r` vectors of small height that vanish on a faithful form modulo a large `m` are
linearly dependent. -/
theorem det_eq_zero_of_small {q₀ m r D : ℕ} (hm : m.Coprime q₀) (hD : 0 < D) {B : ℝ}
    (hB : (r.factorial : ℝ) * B ^ r < m) {lam : Fin r → ZMod m} (hlam : Faithful lam)
    (A : Fin r → Fin r → sint q₀) (hA : ∀ i j, Small D B (A i j))
    (h0 : ∀ i, lam ⬝ᵥ (fun j => sintMod hm (A i j)) = 0) :
    (Matrix.of fun i j => (A i j : ℚ)).det = 0 := by
  choose Z hZ hZB using hA
  let Z' : Matrix (Fin r) (Fin r) ℤ := Matrix.of Z
  have h1 : ((Z'.det : ℤ) : ZMod m) = 0 := by
    have e : (Int.castRingHom (ZMod m)).mapMatrix Z' =
        (D : ZMod m) • (sintMod hm).mapMatrix (Matrix.of A) := by
      ext i j
      have : ((Z i j : ℤ) : sint q₀) = (D : sint q₀) * A i j := Subtype.ext (by simpa using hZ i j)
      simpa [Z'] using congrArg (sintMod hm) this
    have := hlam.det_eq_zero (A := (sintMod hm).mapMatrix (Matrix.of A)) h0
    change Int.castRingHom (ZMod m) Z'.det = 0
    rw [RingHom.map_det, e, det_smul, this, mul_zero]
  have h2 : Z'.det = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1) ?_
    have h3 := det_le (A := (Int.castRingHom ℝ).mapMatrix Z') (abv := AbsoluteValue.abs) hZB
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← RingHom.map_det] at h3
    change |((Z'.det : ℤ) : ℝ)| ≤ _ at h3
    rw [← Int.cast_abs] at h3
    have h4 : ((|Z'.det| : ℤ) : ℝ) < m := h3.trans_lt hB
    exact_mod_cast h4
  have h5 : (Int.castRingHom ℚ).mapMatrix Z' = (D : ℚ) • Matrix.of fun i j => (A i j : ℚ) := by
    ext i j; simpa [Z'] using hZ i j
  have h6 : ((Z'.det : ℤ) : ℚ) = 0 := by rw [h2]; simp
  change Int.castRingHom ℚ Z'.det = 0 at h6
  rw [RingHom.map_det, h5, det_smul] at h6
  exact (mul_eq_zero.1 h6).resolve_left (pow_ne_zero _ (by exact_mod_cast hD.ne'))

end

end Expansion
