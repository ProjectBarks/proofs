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

public import Mathlib

/-!
# A norm-one `S`-unit of infinite order

Let `F` be a field with a subring `O` in which `p` is not a unit and whose elements are
approximated by integers modulo powers of `p`. If `-D` is a square in `O`, there are integers
`x, y` with `x² + D y² = pⁿ` such that `(x + s y)/(x - s y)` has infinite order.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace OrbitLib

/-- A subring behaving like `ℤ_p` inside a field. -/
structure PRing (F : Type*) [Field F] (p : ℕ) where
  O : Subring F
  prime : p.Prime
  dvd : ∀ (n : ℕ) (z : ℤ), (∃ t ∈ O, (z : F) = (p : F) ^ n * t) → (p : ℤ) ^ n ∣ z
  approx : ∀ n : ℕ, ∀ t ∈ O, ∃ (r : ℤ) (u : F), u ∈ O ∧ t = r + (p : F) ^ n * u

namespace PRing

variable {F : Type*} [Field F] {p : ℕ} (R : PRing F p)

/-- `t ∈ pⁿ O`. -/
def Deep (n : ℕ) (t : F) : Prop := ∃ u ∈ R.O, t = (p : F) ^ n * u

variable {R}

theorem Deep.add {n : ℕ} {t t' : F} (h : R.Deep n t) (h' : R.Deep n t') : R.Deep n (t + t') := by
  obtain ⟨u, hu, rfl⟩ := h; obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u + u', add_mem hu hu', by ring⟩

theorem Deep.mul_right {n : ℕ} {t t' : F} (h : R.Deep n t) (h' : t' ∈ R.O) :
    R.Deep n (t * t') := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u * t', mul_mem hu h', by ring⟩

theorem Deep.mul {n n' : ℕ} {t t' : F} (h : R.Deep n t) (h' : R.Deep n' t') :
    R.Deep (n + n') (t * t') := by
  obtain ⟨u, hu, rfl⟩ := h; obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u * u', mul_mem hu hu', by ring⟩

theorem Deep.pow {n : ℕ} {t : F} (h : R.Deep n t) (e : ℕ) : R.Deep (n * e) (t ^ e) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u ^ e, pow_mem hu e, by ring⟩

theorem Deep.mono {n n' : ℕ} {t : F} (hle : n' ≤ n) (h : R.Deep n t) : R.Deep n' t := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨p ^ k * u, mul_mem (pow_mem (natCast_mem _ _) _) hu, by ring⟩

theorem deep_of_dvd {n : ℕ} {z : ℤ} (h : (p : ℤ) ^ n ∣ z) : R.Deep n z := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w, intCast_mem _ _, by push_cast; ring⟩

/-- Thue's lemma. -/
theorem exists_short (Q B : ℕ) (hQ : 0 < Q) (hB : Q < (B + 1) ^ 2) (r : ℤ) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 ≤ B ^ 2 ∧ y ^ 2 ≤ B ^ 2 ∧ (Q : ℤ) ∣ x + r * y := by
  have : NeZero Q := ⟨hQ.ne'⟩
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun ab : Fin (B + 1) × Fin (B + 1) => (((ab.1 : ℕ) : ZMod Q) + (r : ZMod Q) * (ab.2 : ℕ)))
    (by simpa [sq] using hB)
  have sqle : ∀ c c' : Fin (B + 1), (((c : ℕ) : ℤ) - (c' : ℕ)) ^ 2 ≤ (B : ℤ) ^ 2 := by
    intro c c'
    have h1 : (c : ℕ) ≤ B := Nat.lt_succ_iff.1 c.2
    have h2 : (c' : ℕ) ≤ B := Nat.lt_succ_iff.1 c'.2
    apply sq_le_sq' <;> omega
  refine ⟨(a : ℕ) - (a' : ℕ), (b : ℕ) - (b' : ℕ), ?_, sqle a a', sqle b b', ?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only at he
    linear_combination he

variable {D : ℕ} {s : F}

/-- `x + s y`. -/
def ev (s : F) (x y : ℤ) : F := x + s * y

theorem ev_mem (hs : s ∈ R.O) (x y : ℤ) : ev s x y ∈ R.O :=
  add_mem (intCast_mem _ _) (mul_mem hs (intCast_mem _ _))

theorem ev_mul_conj (hs2 : s ^ 2 = -(D : F)) (x y : ℤ) :
    ev s x y * ev s x (-y) = ((x ^ 2 + D * y ^ 2 : ℤ) : F) := by
  unfold ev; push_cast; linear_combination (-(y : F) ^ 2) * hs2

theorem ev_mul (hs2 : s ^ 2 = -(D : F)) (x y x' y' : ℤ) :
    ev s x y * ev s x' y' = ev s (x * x' - D * y * y') (x * y' + y * x') := by
  unfold ev; push_cast; linear_combination ((y : F) * y') * hs2

/-- A short vector of the lattice of elements deep at `s`. -/
theorem exists_cand (hD : 0 < D) (hs : s ∈ R.O) (hs2 : s ^ 2 = -(D : F)) (k : ℕ) :
    ∃ (x y : ℤ) (m : ℕ), 0 < m ∧ m ≤ D + 1 ∧ x ^ 2 + D * y ^ 2 = m * (p : ℤ) ^ (2 * k) ∧
      R.Deep (2 * k) (ev s x y) := by
  have hp := R.prime.pos
  obtain ⟨r, u, hu, hr⟩ := R.approx (2 * k) s hs
  have hQ : 0 < p ^ (2 * k) := pow_pos hp _
  have hB : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by ring
  obtain ⟨x, y, hne, hx, hy, hd⟩ := exists_short (p ^ (2 * k)) (p ^ k) hQ (by rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) two_ne_zero) r
  push_cast at hx hy hd
  rw [hB] at hx hy
  have hdeep : R.Deep (2 * k) (ev s x y) := by
    have := (deep_of_dvd (R := R) hd).add
      ((Deep.mul_right (⟨u, hu, rfl⟩ : R.Deep (2 * k) _) (intCast_mem R.O y)))
    convert this using 1
    unfold ev; rw [hr]; push_cast; ring
  have hN : (p : ℤ) ^ (2 * k) ∣ x ^ 2 + D * y ^ 2 := by
    apply R.dvd
    rw [← ev_mul_conj hs2]
    exact hdeep.mul_right (ev_mem hs _ _)
  have hQz : (0 : ℤ) < (p : ℤ) ^ (2 * k) := by positivity
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hpos : 0 < x ^ 2 + D * y ^ 2 := by
    rcases hne with h | h <;> positivity
  have hle : x ^ 2 + D * y ^ 2 ≤ (D + 1) * (p : ℤ) ^ (2 * k) := by nlinarith
  obtain ⟨m, hm⟩ := hN
  rw [hm] at hpos hle
  have m0 : 0 < m := by
    by_contra! h; nlinarith
  have m1 : m ≤ D + 1 := by nlinarith
  lift m to ℕ using m0.le
  exact ⟨x, y, m, by exact_mod_cast m0, by exact_mod_cast m1, by rw [hm, mul_comm], hdeep⟩

/-- An element `x + s y` of `ℤ[s]` whose norm is a power of `p` and which is strictly deeper
than its conjugate. -/
theorem exists_sUnit [CharZero F] (hD : 0 < D) (hs : s ∈ R.O) (hs2 : s ^ 2 = -(D : F)) :
    ∃ (x y : ℤ) (n : ℕ), x ^ 2 + D * y ^ 2 = (p : ℤ) ^ n ∧
      ∀ e : ℕ, 0 < e → ev s x y ^ e ≠ ev s x (-y) ^ e := by
  have hp := R.prime
  set T := 2 * (D + 1) + 1 with hT
  set M := (D + 1).factorial with hM
  have hM0 : 0 < M := Nat.factorial_pos _
  have : NeZero M := ⟨hM0.ne'⟩
  choose x y m hm0 hm1 hN hdeep using fun i : ℕ => exists_cand hD hs hs2 (T * i)
  let key : Fin ((D + 2) * M ^ 2 + 1) → Fin (D + 2) × ZMod M × ZMod M := fun i =>
    (⟨m i, by have := hm1 i; omega⟩, (x i : ZMod M), (y i : ZMod M))
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt key
    (by simp [Fintype.card_prod, sq])
  have main : ∀ i j : ℕ, i < j → m i = m j → (M : ℤ) ∣ x j - x i → (M : ℤ) ∣ y j - y i →
      ∃ (x y : ℤ) (n : ℕ), x ^ 2 + D * y ^ 2 = (p : ℤ) ^ n ∧
        ∀ e : ℕ, 0 < e → ev s x y ^ e ≠ ev s x (-y) ^ e := by
    intro i j hij hm hx hy
    have hmM : (m i : ℤ) ∣ M := by exact_mod_cast Nat.dvd_factorial (hm0 i) (hm1 i)
    obtain ⟨a, ha⟩ := hmM.trans hx
    obtain ⟨b, hb⟩ := hmM.trans hy
    have hNi := hN i
    have hNj := hN j
    rw [← hm] at hNj
    set X := (p : ℤ) ^ (2 * (T * i)) + a * x i + D * b * y i
    set Y := b * x i - a * y i
    have hX : (m i : ℤ) * X = x j * x i - D * y j * -y i := by
      simp only [X]; linear_combination (-x i) * ha - D * y i * hb - hNi
    have hY : (m i : ℤ) * Y = x j * -y i + y j * x i := by
      simp only [Y]; linear_combination y i * ha - x i * hb
    have hmz : (m i : ℤ) ≠ 0 := by exact_mod_cast (hm0 i).ne'
    have e1 : (m i : F) * ev s X Y = ev s (x j) (y j) * ev s (x i) (-y i) := by
      rw [ev_mul hs2, ← hX, ← hY]; unfold ev; push_cast; ring
    have e2 : (m i : F) * ev s X (-Y) = ev s (x j) (-y j) * ev s (x i) (y i) := by
      rw [ev_mul hs2, show x j * x i - D * -y j * y i = m i * X by rw [hX]; ring,
        show x j * y i + -y j * x i = m i * -Y by rw [mul_neg, hY]; ring]
      unfold ev; push_cast; ring
    refine ⟨X, Y, 2 * (T * i) + 2 * (T * j), ?_, fun e he heq => ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hmz)
      linear_combination ((m i : ℤ) * X + (x j * x i - D * y j * -y i)) * hX +
        D * ((m i : ℤ) * Y + (x j * -y i + y j * x i)) * hY +
        (x j ^ 2 + D * y j ^ 2) * hNi + (m i * (p : ℤ) ^ (2 * (T * i))) * hNj
    · have c1 := ev_mul_conj hs2 (x i) (y i)
      have c2 := ev_mul_conj hs2 (x j) (y j)
      rw [hNi] at c1; rw [hNj] at c2
      push_cast at c1 c2
      have hpF : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hmF : (m i : F) ≠ 0 := by exact_mod_cast (hm0 i).ne'
      obtain ⟨L, hL⟩ : ∃ L, 2 * (T * j) = 2 * (T * i) + L :=
        ⟨2 * (T * j) - 2 * (T * i), by have := Nat.mul_le_mul_left T hij.le; omega⟩
      have hLT : 2 * T ≤ L := by have := Nat.mul_le_mul_left T (Nat.succ_le_of_lt hij); nlinarith
      have hβ : ev s X (-Y) ≠ 0 := by
        intro h
        rw [h, mul_zero] at e2
        rcases mul_eq_zero.1 e2.symm with h0 | h0
        · rw [h0, mul_zero] at c2; exact mul_ne_zero hmF (pow_ne_zero _ hpF) c2.symm
        · rw [h0, zero_mul] at c1; exact mul_ne_zero hmF (pow_ne_zero _ hpF) c1.symm
      obtain ⟨u, hu, hu'⟩ := hdeep j
      -- `(m²) ev β = p^L u² ᾱ² ev β̄`
      have key : (m i : F) ^ 2 * ev s X Y =
          (p : F) ^ L * (u ^ 2 * ev s (x i) (-y i) ^ 2) * ev s X (-Y) := by
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hmF (pow_ne_zero (2 * (T * i)) hpF))
          (pow_ne_zero (2 * (T * j)) hpF))
        have hu2 : (p : F) ^ L * u ^ 2 * ((p : F) ^ (2 * (T * i)) * (p : F) ^ (2 * (T * j))) =
            ev s (x j) (y j) ^ 2 := by rw [hu', hL]; ring
        linear_combination (m i * m i * (p : F) ^ (2 * (T * i)) * (p : F) ^ (2 * (T * j))) * e1 -
          (m i * ev s (x j) (y j) * ev s (x i) (-y i) * (p : F) ^ (2 * (T * i))) * c2 -
          (ev s (x j) (y j) ^ 2 * ev s (x j) (-y j) * ev s (x i) (-y i)) * c1 -
          (ev s (x j) (y j) ^ 2 * ev s (x i) (-y i) ^ 2) * e2 -
          (m i * ev s (x i) (-y i) ^ 2 * ev s X (-Y)) * hu2
      have hd : R.Deep L ((p : F) ^ L * (u ^ 2 * ev s (x i) (-y i) ^ 2)) :=
        ⟨_, mul_mem (pow_mem hu 2) (pow_mem (ev_mem hs _ _) 2), rfl⟩
      have k2 := congrArg (· ^ e) key
      simp only [mul_pow _ (ev s X Y), mul_pow _ (ev s X (-Y)), heq] at k2
      have hdv : p ^ (L * e) ∣ (m i ^ 2) ^ e := by
        have := R.dvd (L * e) (((m i ^ 2) ^ e : ℕ) : ℤ)
          (by push_cast; rw [mul_right_cancel₀ (pow_ne_zero e hβ) k2]; exact hd.pow e)
        exact_mod_cast this
      have h1 := Nat.le_of_dvd (pow_pos (pow_pos (hm0 i) 2) e) hdv
      have h2 : m i ^ 2 < p ^ L := by
        calc m i ^ 2 ≤ (D + 1) ^ 2 := Nat.pow_le_pow_left (hm1 i) 2
          _ < 2 ^ (2 * T) := by
            rw [mul_comm, pow_mul]
            exact Nat.pow_lt_pow_left (lt_trans (by omega) Nat.lt_two_pow_self) two_ne_zero
          _ ≤ p ^ (2 * T) := Nat.pow_le_pow_left hp.two_le _
          _ ≤ p ^ L := Nat.pow_le_pow_right hp.pos hLT
      rw [pow_mul] at h1
      exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left h2 he.ne'))
  simp only [key, Prod.mk.injEq, Fin.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  obtain ⟨hm, hx, hy⟩ := he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact main i j h hm hx hy
  · exact main j i h hm.symm (dvd_sub_comm.1 hx) (dvd_sub_comm.1 hy)

end PRing

end OrbitLib
