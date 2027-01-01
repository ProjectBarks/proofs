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

public import FunctionFieldKernel.Clean.Scale

/-!
# Estimates on the scale `t ^ (d * n)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CleanPairs

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

/-- The scale. -/
def sc (d t n : ℕ) : ℕ := t ^ (d * n)

section
variable {d t : ℕ}

lemma sc_cast (d t n : ℕ) : ((sc d t n : ℕ) : ℝ) = ((t : ℝ) ^ n) ^ d := by
  rw [sc, Nat.cast_pow, ← pow_mul, mul_comm]

lemma sc_log (d t n : ℕ) : log (sc d t n) = n * (d * log t) := by
  rw [sc, Nat.cast_pow, log_pow]; push_cast; ring

lemma sc_log_div (ht : 5 ≤ t) (d y k : ℕ) :
    log ((sc d t (y + k) : ℝ) / sc d t y) = k * (d * log t) := by
  rw [log_div (by unfold sc; positivity) (by unfold sc; positivity), sc_log, sc_log]
  push_cast; ring

lemma sc_le (ht : 5 ≤ t) {m n : ℕ} (h : m ≤ n) : sc d t m ≤ sc d t n :=
  Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ h)

lemma sc_five (hd : 1 ≤ d) (ht : 5 ≤ t) {n : ℕ} (hn : 1 ≤ n) : 5 ≤ sc d t n :=
  ht.trans (Nat.le_self_pow (Nat.mul_pos hd hn).ne' t)

lemma sc_mul (d t m n : ℕ) : sc d t m * sc d t n = sc d t (m + n) := by
  rw [sc, sc, sc, ← pow_add, mul_add]

lemma one_le_l (hd : 1 ≤ d) (ht : 5 ≤ t) : 1 ≤ (d : ℝ) * log t :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (one_le_log ht)

lemma t_pos (ht : 5 ≤ t) : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)

lemma one_le_t (ht : 5 ≤ t) : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)

lemma tpow_le (ht : 5 ≤ t) {m n : ℕ} (h : m + 1 ≤ n) : (t : ℝ) ^ m ≤ (t : ℝ) ^ n / t := by
  rw [le_div_iff₀ (t_pos ht), ← pow_succ]; exact pow_le_pow_right₀ (one_le_t ht) h

/-- `t^m ≤ X / t` when `m < d N`. -/
lemma tpow_le_X (ht : 5 ≤ t) {m N : ℕ} {X : ℝ} (h : m < d * N) (hX : (sc d t N : ℝ) ≤ X) :
    (t : ℝ) ^ m ≤ X / t :=
  (tpow_le ht h).trans (div_le_div_of_nonneg_right (by simpa [sc] using hX) (t_pos ht).le)

lemma sc_pow (d t n κ : ℕ) : (sc d t n : ℝ) ^ κ = (t : ℝ) ^ (d * (n * κ)) := by
  rw [sc, Nat.cast_pow, ← pow_mul, mul_assoc]

lemma iroot_sc (hd : 1 ≤ d) (t n : ℕ) : iroot d (sc d t n) = 1 / (t : ℝ) ^ n := by
  rw [sc_cast, iroot_pow hd (by positivity)]

/-- Arithmetic of Lemma 9(b),(c). -/
lemma win_arith {ℓ a k P Q θ C R T : ℝ} (hl : 1 ≤ ℓ) (ha : 1 ≤ a) (hk : 0 ≤ k) (hθ : 0 ≤ θ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hP : 0 ≤ P) (hQ : 0 < Q) (hr : P / Q ≤ 1 / T) :
    (k * ℓ + 1) * (C * θ / (a * ℓ) + R * P * (1 / Q)) ≤
      (k + 1) * C / a * θ + (k + 1) * R * (ℓ / T) := by
  have hl0 : 0 < ℓ := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : k * ℓ + 1 ≤ (k + 1) * ℓ := by linarith
  have h2 : R * P * (1 / Q) ≤ R * (1 / T) := by
    rw [mul_assoc, mul_one_div]; exact mul_le_mul_of_nonneg_left hr hR
  calc _ ≤ (k + 1) * ℓ * (C * θ / (a * ℓ) + R * (1 / T)) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = _ := by field_simp

lemma win_scale (hd : 1 ≤ d) (ht : 5 ≤ t) {κ a y k : ℕ} (ha : 1 ≤ a) (hay : d * (a * κ) < y)
    {θ C R : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    (log ((sc d t (y + k) : ℝ) / sc d t y) + 1) *
      (C * θ / log (sc d t a) + R * (sc d t a : ℝ) ^ κ * iroot d (sc d t y)) ≤
      (k + 1) * C / a * θ + (k + 1) * R * (d * log t / t) := by
  rw [sc_log_div ht, sc_log, sc_pow, iroot_sc hd]
  refine win_arith (one_le_l hd ht) (by exact_mod_cast ha) (by positivity) hθ hC hR
    (by positivity) (by have := t_pos ht; positivity) ?_
  rw [div_le_iff₀ (by have := t_pos ht; positivity), one_div_mul_eq_div]
  exact tpow_le ht hay
end

variable {I α G : Type} [CommMonoid I] [AddCommGroup G] {K : Consts} {R : Arith I}
  {D : Det I G} {Φ : Family I α} {V : ℕ → ℝ} {t : ℕ}

lemma Sums.a_scale (S : Sums K R) (ht : 5 ≤ t) {g n : ℕ} (hg : 1 ≤ g) (hgn : g ≤ n)
    (F : Finset I) (hF : ∀ m ∈ F, R.Rough (sc K.d t g) m ∧ R.N m < sc K.d t n) :
    R.rsum F ≤ K.C * ((n : ℝ) / g) ^ K.e := by
  have h := S.a _ _ F (sc_five K.d_pos ht hg) (sc_le ht hgn) hF
  have hl : (K.d : ℝ) * log t ≠ 0 := by have := one_le_l K.d_pos ht; positivity
  rwa [sc_log, sc_log, mul_div_mul_right _ _ hl] at h

lemma Sums.b_scale (S : Sums K R) (ht : 5 ≤ t) {a g y k : ℕ} (ha : 1 ≤ a) (hag : a ≤ g)
    (hgy : g ≤ y) (hay : K.d * (a * K.κ) < y) (F : Finset I)
    (hF : ∀ m ∈ F, R.Rough (sc K.d t g) m ∧ sc K.d t y ≤ R.N m ∧ R.N m < sc K.d t (y + k)) :
    R.rsum F ≤ (k + 1) * K.C / a * 1 + (k + 1) * K.C * (K.d * log t / t) := by
  have h := S.b _ _ _ _ F (sc_five K.d_pos ht ha) (sc_le ht hag) (sc_le ht hgy)
    (sc_le ht (Nat.le_add_right y k)) hF
  refine h.trans (le_trans (le_of_eq ?_) (win_scale K.d_pos ht ha hay zero_le_one K.C_pos.le
    K.C_pos.le))
  rw [mul_one]

lemma ClsSums.scale {θ E : ℝ} (S : ClsSums K R D θ E) (ht : 5 ≤ t) {a g k : ℕ} (ha : 1 ≤ a)
    (hag : a ≤ g) (hay : K.d * (a * K.κ) < g) (hθ : 0 ≤ θ) (hE : 0 ≤ E) (x : G) (F : Finset I)
    (hF : ∀ m ∈ F, R.Rough (sc K.d t g) m ∧ D.ok m ∧ m ≠ 1 ∧ D.cls m = x ∧
      R.N m < sc K.d t (g + k)) :
    R.rsum F ≤ (k + 1) * K.C / a * θ + (k + 1) * E * (K.d * log t / t) :=
  (S _ _ _ x F (sc_five K.d_pos ht ha) (sc_le ht hag) (sc_le ht (Nat.le_add_right g k)) hF).trans
    (win_scale K.d_pos ht ha hay hθ K.C_pos.le hE)

lemma Sifted.dens_scale (S : Sifted K R D Φ V) (ht : 5 ≤ t) {g : ℕ} (hg : 1 ≤ g) :
    K.c / ((g : ℝ) * K.d) ^ K.e / log t ^ K.e ≤ V (sc K.d t g) := by
  have h := S.dens _ (sc_five K.d_pos ht hg)
  rwa [sc_log, ← mul_assoc, mul_pow, ← div_div] at h

lemma Sifted.ratio_scale (S : Sifted K R D Φ V) (ht : 5 ≤ t) {b g : ℕ} (hb : 1 ≤ b)
    (hbg : b ≤ g) : V (sc K.d t b) ≤ ((g : ℝ) / b) ^ K.e / K.c * V (sc K.d t g) := by
  have h := S.ratio _ _ (sc_five K.d_pos ht hb) (sc_le ht hbg)
  have hl : (K.d : ℝ) * log t ≠ 0 := by have := one_le_l K.d_pos ht; positivity
  have hc := K.c_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hg' : (0 : ℝ) < g := by exact_mod_cast hb.trans hbg
  rw [sc_log, sc_log, mul_div_mul_right _ _ hl] at h
  calc V (sc K.d t b) = ((g : ℝ) / b) ^ K.e / K.c *
        (K.c * ((b : ℝ) / g) ^ K.e * V (sc K.d t b)) := by
        rw [div_pow, div_pow]; field_simp
    _ ≤ _ := by gcongr

lemma Sifted.V_nonneg (S : Sifted K R D Φ V) {w : ℕ} (hw : 5 ≤ w) : 0 ≤ V w := by
  have := one_le_log hw
  have := K.c_pos
  exact le_trans (by positivity) (S.dens w hw)

lemma root_ge {t n : ℕ} {X : ℝ} (hX : (sc K.d t n : ℝ) ≤ X) :
    ((t : ℝ) ^ n) ^ K.d ≤ X := by rwa [← sc_cast]

/-- The error in the lower bound. -/
lemma err_scale (ht : 5 ≤ t) {g N : ℕ} (hg : K.d * (g * K.κ) < N) {X : ℝ} (hX : (sc K.d t N : ℝ) ≤ X) :
    K.err X (sc K.d t g) ≤ 2 * K.Ce * (X / t) := by
  have ht0 := t_pos ht
  have hCe := K.Ce_nonneg
  have h1 : bd K.d X ≤ X / (t : ℝ) ^ N := bd_le_div K.d_pos (by positivity) (root_ge hX)
  have h2 : (t : ℝ) ^ (K.d * (g * K.κ)) ≤ X / t := tpow_le_X ht (hg.trans_le (Nat.le_mul_of_pos_left _ K.d_pos)) hX
  have h3 : (t : ℝ) ^ (K.d * (g * K.κ)) ≤ (t : ℝ) ^ N / t :=
    tpow_le ht hg
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  unfold Consts.err
  rw [sc_pow, mul_assoc, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCe
  have h4 : X / (t : ℝ) ^ N * (t : ℝ) ^ (K.d * (g * K.κ)) ≤ X / t :=
    calc _ ≤ X / (t : ℝ) ^ N * ((t : ℝ) ^ N / t) := by gcongr
      _ = _ := by field_simp
  have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (t : ℝ) ^ (K.d * (g * K.κ)))
  linarith

/-- The error on subcosets of norm below `sc d t n`, with `n + k = N`. -/
lemma sub_err_scale (ht : 5 ≤ t) {b n k : ℕ} (hb : K.d * (b * K.κ) < k) {X m : ℝ}
    (hX : (sc K.d t (n + k) : ℝ) ≤ X) (hm : 0 < m) (hmn : m ≤ sc K.d t n) :
    K.err (X / m) (sc K.d t b) ≤
      K.Ce * (X / t) * (1 / m) + K.Ce * (X / t) / sc K.d t n := by
  have ht0 := t_pos ht
  have hCe := K.Ce_nonneg
  set P : ℝ := (t : ℝ) ^ (K.d * (b * K.κ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPk : P ≤ (t : ℝ) ^ k / t := tpow_le ht hb
  have hsplit : (sc K.d t (n + k) : ℝ) = sc K.d t n * ((t : ℝ) ^ k) ^ K.d := by
    rw [← sc_mul, Nat.cast_mul, sc_cast K.d t k]
  have h1 : bd K.d (X / m) ≤ X * (1 / (t : ℝ) ^ k) * (1 / m) := by
    refine bd_sub_le K.d_pos hm (by positivity) (hmn.trans ?_)
    rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), ← hsplit]; exact hX
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have h2 : X * (1 / (t : ℝ) ^ k) * P ≤ X / t :=
    calc _ ≤ X * (1 / (t : ℝ) ^ k) * ((t : ℝ) ^ k / t) := by gcongr
      _ = _ := by field_simp
  have h3 : P ≤ X / t / sc K.d t n := by
    rw [le_div_iff₀ (hm.trans_le hmn), le_div_iff₀ ht0]
    rw [le_div_iff₀ ht0] at hPk
    calc P * sc K.d t n * t = sc K.d t n * (P * t) := by ring
      _ ≤ sc K.d t n * ((t : ℝ) ^ k) ^ K.d := by
        gcongr; exact hPk.trans (le_self_pow₀ (one_le_pow₀ (one_le_t ht)) (by have := K.d_pos; omega))
      _ ≤ X := hsplit ▸ hX
  unfold Consts.err
  rw [sc_pow, ← hP]
  calc K.Ce * (bd K.d (X / m) + 1) * P
      ≤ K.Ce * (X * (1 / (t : ℝ) ^ k) * (1 / m) + 1) * P := by gcongr
    _ = K.Ce * (X * (1 / (t : ℝ) ^ k) * P) * (1 / m) + K.Ce * P := by ring
    _ ≤ K.Ce * (X / t) * (1 / m) + K.Ce * (X / t / sc K.d t n) := by gcongr
    _ = _ := by ring

lemma Sifted.sub_scale (S : Sifted K R D Φ V) (ht : 5 ≤ t) {b g n k : ℕ} (hb : 1 ≤ b)
    (hbg : b ≤ g) (hk : K.d * (b * K.κ) < k) (hX : (sc K.d t (n + k) : ℝ) ≤ Φ.X) :
    Φ.SubBound R D (sc K.d t g) (sc K.d t n)
      (2 * (((g : ℝ) / b) ^ K.e / K.c) * (Φ.X * V (sc K.d t g)) + K.Ce * (Φ.X / t))
      (K.Ce * (Φ.X / t) / sc K.d t n) := by
  intro x y hx hy ox oy hxy
  refine (S.upper _ _ x y (sc_five K.d_pos ht hb) (sc_le ht hbg) hx hy ox oy).trans ?_
  have hX0 : 0 ≤ Φ.X := le_trans (by positivity) hX
  have h1 := sub_err_scale ht hk hX (R.N_real_pos _) (Nat.cast_le.2 hxy.le)
  have h2 : 2 * V (sc K.d t b) * Φ.X ≤ 2 * (((g : ℝ) / b) ^ K.e / K.c) * (Φ.X * V (sc K.d t g)) :=
    calc _ ≤ 2 * (((g : ℝ) / b) ^ K.e / K.c * V (sc K.d t g)) * Φ.X := by
          gcongr; exact S.ratio_scale ht hb hbg
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_right h2
    (by positivity : (0 : ℝ) ≤ 1 / (R.N (x * y) : ℝ))
  linarith

lemma Sifted.sq_scale (S : Sifted K R D Φ V) (ht : 5 ≤ t) {g n N : ℕ} (hg : 1 ≤ g)
    (hn : n < N) (hX : (sc K.d t N : ℝ) ≤ Φ.X) {q : I}
    (hq : q ∈ Family.window R D (sc K.d t g) (sc K.d t g) (sc K.d t n)) :
    (#(Φ.sub R (sc K.d t g) (q * q) 1) : ℝ) + #(Φ.sub R (sc K.d t g) 1 (q * q)) ≤
      2 * K.Ce * (Φ.X / t) * (1 / (R.N q : ℝ)) + 2 * K.Ce * (Φ.X / t) / sc K.d t n := by
  obtain ⟨⟨-, hr, ho⟩, hq⟩ := Family.mem_window.1 hq
  refine (S.sq _ q hr ho).trans ?_
  have ht0 := t_pos ht
  have hCe := K.Ce_nonneg
  have hX0 : 0 ≤ Φ.X := le_trans (by positivity) hX
  have hq1 : (1 : ℝ) ≤ R.N q := by exact_mod_cast R.N_pos q
  have hqt : (t : ℝ) ≤ R.N q := by
    exact_mod_cast (Nat.le_self_pow (Nat.mul_pos K.d_pos hg).ne' t).trans hq
  have hN : 1 ≤ N := by omega
  have h1 : bd K.d (Φ.X / ((R.N q : ℝ) * R.N q)) ≤ Φ.X / t * (1 / (R.N q : ℝ)) + 1 :=
    bd_sq_le K.d_pos (lt_of_lt_of_le (by unfold sc; positivity) hX) hq1 ht0
      ((pow_le_pow_left₀ ht0.le (le_self_pow₀ (one_le_t ht) (by omega)) _).trans (root_ge hX))
  have h2 : Φ.X / ((R.N q : ℝ) * R.N q) ≤ Φ.X / t * (1 / (R.N q : ℝ)) := by
    rw [div_mul_div_comm, mul_one]; gcongr
  have h3 : (1 : ℝ) ≤ Φ.X / t / sc K.d t n := by
    rw [one_le_div (by unfold sc; positivity)]
    simpa [sc] using tpow_le_X ht (Nat.mul_lt_mul_of_pos_left hn K.d_pos) hX
  calc _ ≤ K.Ce * (Φ.X / t * (1 / (R.N q : ℝ)) + (Φ.X / t * (1 / (R.N q : ℝ)) +
        Φ.X / t / sc K.d t n) + Φ.X / t / sc K.d t n) := by gcongr; linarith
    _ = _ := by ring

end

end CleanPairs
