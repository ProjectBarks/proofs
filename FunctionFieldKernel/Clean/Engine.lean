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

public import FunctionFieldKernel.Clean.Est

/-!
# Choice of parameters and the asymptotic count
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

/-- Exponents of the parameters on the scale `sc d t n`. -/
structure Layout (Q : ℕ) where
  a : ℕ
  g : ℕ
  lo : ℕ
  k₁ : ℕ
  k₂ : ℕ
  p₁ : ℕ
  p₂ : ℕ
  B : ℕ
  a_pos : 1 ≤ a
  a_le : a ≤ g
  aQ_lt : Q * a < g
  g_le : g ≤ lo
  k₁_pos : 1 ≤ k₁
  k₂_pos : 1 ≤ k₂
  p₁_gt : Q * a < p₁
  p₂_gt : Q < p₂
  same : lo + k₁ + p₁ = g + k₂ + p₂
  gQ_lt : Q * g < g + k₂ + p₂
  lo_le : lo + lo + B ≤ g + k₂ + (g + k₂)
  hi_gt : B < lo + k₁ + (lo + k₁)
  N_lt : g + k₂ + p₂ + 2 ≤ B
  hi_le : lo + k₁ ≤ g + k₂

/-- The layout for given `r`, `u`. -/
def mkLayout (Q a r u : ℕ) (ha : 1 ≤ a) (hQ : 1 ≤ Q) (hr : Q + 2 ≤ r)
    (hu : 2 * (Q * a) + r + Q * (2 * (Q * a)) + 1 ≤ u) : Layout Q :=
  have h1 : a ≤ Q * a := Nat.le_mul_of_pos_left a hQ
  { a := a
    g := 2 * (Q * a)
    lo := u - r
    k₁ := 2 * r + 1
    k₂ := 2 * u - 2 * (Q * a)
    p₁ := u + Q - r
    p₂ := Q + 1
    B := 2 * (u + r)
    a_pos := ha
    a_le := by omega
    aQ_lt := by omega
    g_le := by omega
    k₁_pos := by omega
    k₂_pos := by omega
    p₁_gt := by omega
    p₂_gt := by omega
    same := by omega
    gQ_lt := by omega
    lo_le := by omega
    hi_gt := by omega
    N_lt := by omega
    hi_le := by omega }

def layout (Q a : ℕ) (hQ : 1 ≤ Q) (ha : 1 ≤ a) : Layout Q :=
  mkLayout Q a (Q + 2) (2 * (Q * a) + (Q + 2) + Q * (2 * (Q * a)) + 1) ha hQ le_rfl le_rfl

/-- The exponent `Q = d κ`. -/
abbrev Consts.Q (K : Consts) : ℕ := K.d * K.κ

lemma Consts.Q_pos (K : Consts) : 1 ≤ K.Q := Nat.mul_pos K.d_pos K.κ_pos

lemma Consts.Q_mul (K : Consts) (a : ℕ) : K.d * (a * K.κ) = K.Q * a := by
  unfold Consts.Q; ring

/-- Combining the estimates. -/
lemma combine {W E Ce ρ₁ ρ₂ S Cc A e₁ e₂ e₃ good : ℝ} (hW : 0 ≤ W) (hE : 0 ≤ E) (hCe : 0 ≤ Ce)
    (hρ₁ : 1 ≤ ρ₁) (hρ₂ : 1 ≤ ρ₂) (hS : 0 ≤ S) (hCc : 0 ≤ Cc * (A + 1))
    (he₁ : e₁ = E) (he₂ : e₂ = E) (he₃ : e₃ = E)
    (k₁ : 2 * ρ₁ * S ≤ 1 / 8) (k₂ : 2 * ρ₂ * (Cc * (A + 1)) ≤ 1 / 8)
    (k₃ : Ce * (5 + 4 * A + A * A) * E ≤ W / 8)
    (h : W / 2 - 2 * Ce * E - (2 * Ce * E + 2 * Ce * e₁) * A
      - (2 * ρ₁ * W + Ce * E + Ce * e₂) * S - (2 * ρ₂ * W + Ce * E) * (Cc * (A + 1))
      - Ce * e₃ * (A * A) ≤ good) : W / 8 ≤ good := by
  subst he₁ he₂ he₃
  have hCE : 0 ≤ Ce * e₃ := by positivity
  have c1 : Cc * (A + 1) ≤ 1 := by nlinarith
  have s1 : S ≤ 1 := by nlinarith
  have f1 : 2 * ρ₁ * S * W ≤ 1 / 8 * W := by gcongr
  have f2 : 2 * ρ₂ * (Cc * (A + 1)) * W ≤ 1 / 8 * W := by gcongr
  have f3 : Ce * e₃ * S ≤ Ce * e₃ * 1 := by gcongr
  have f4 : Ce * e₃ * (Cc * (A + 1)) ≤ Ce * e₃ * 1 := by gcongr
  linarith

lemma ratio_ge_one (K : Consts) (hc : K.c ≤ 1) {b g : ℕ} (hb : 1 ≤ b) (hbg : b ≤ g) :
    1 ≤ ((g : ℝ) / b) ^ K.e / K.c := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ K.c_pos, one_mul]
  exact hc.trans (one_le_pow₀ ((one_le_div hb').2 (by exact_mod_cast hbg)))

/-- `E = X / t` is negligible. -/
lemma small_err {c₀ K₀ ℓ t X V : ℝ} {e : ℕ} (hc₀ : 0 < c₀) (hl : 0 < ℓ) (ht : 0 < t)
    (hX : 0 ≤ X) (hV : c₀ / ℓ ^ e ≤ V) (h : 8 * K₀ / c₀ * ℓ ^ e ≤ t) : K₀ * (X / t) ≤ X * V / 8 := by
  have hle : 0 < ℓ ^ e := by positivity
  have h1 : 8 * K₀ * ℓ ^ e ≤ t * c₀ := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ hc₀] at h
  have h2 : K₀ / t ≤ c₀ / ℓ ^ e / 8 := by
    rw [div_div, div_le_div_iff₀ ht (by positivity)]; linarith
  calc K₀ * (X / t) = X * (K₀ / t) := by ring
    _ ≤ X * (V / 8) := mul_le_mul_of_nonneg_left (by linarith) hX
    _ = _ := by ring

namespace Layout

variable {K : Consts} (L : Layout K.Q)

def N : ℕ := L.g + L.k₂ + L.p₂
def A : ℝ := K.C * (((L.g + L.k₂ : ℕ) : ℝ) / L.g) ^ K.e
def ρ₁ : ℝ := ((L.g : ℝ) / L.a) ^ K.e / K.c
def ρ₂ : ℝ := ((L.g : ℝ) / (1 : ℕ)) ^ K.e / K.c
def β₁ : ℝ := 2 * L.ρ₁ * ((L.k₁ + 1) * K.C / L.a)
def β₂ : ℝ := 2 * L.ρ₂ * (L.A + 1) * ((L.k₂ + 1) * K.C / L.a)
def E₁ (E : ℝ) : ℝ :=
  (2 * L.ρ₁ * ((L.k₁ + 1) * K.C) + 2 * L.ρ₂ * (L.A + 1) * ((L.k₂ + 1) * E)) * K.d
def E₂ : ℝ := K.Ce * (5 + 4 * L.A + L.A * L.A)
def c₀ : ℝ := K.c / ((L.g : ℝ) * K.d) ^ K.e

lemma g_pos {Q : ℕ} (L : Layout Q) : 1 ≤ L.g := L.a_pos.trans L.a_le
lemma A_pos : 0 ≤ L.A := by
  have := K.C_pos; have : (0 : ℝ) < L.g := by exact_mod_cast L.g_pos
  unfold A; positivity
lemma ρ₁_pos : 0 < L.ρ₁ := by
  have := K.c_pos; have : (0 : ℝ) < L.g := by exact_mod_cast L.g_pos
  have : (0 : ℝ) < L.a := by exact_mod_cast L.a_pos
  unfold ρ₁; positivity
lemma ρ₂_pos : 0 < L.ρ₂ := by
  have := K.c_pos; have : (0 : ℝ) < L.g := by exact_mod_cast L.g_pos
  unfold ρ₂; positivity
lemma β₂_pos : 0 < L.β₂ := by
  have := K.C_pos; have := L.A_pos; have := L.ρ₂_pos
  have : (0 : ℝ) < L.a := by exact_mod_cast L.a_pos
  unfold β₂; positivity
lemma c₀_pos : 0 < L.c₀ := by
  have := K.c_pos; have : (0 : ℝ) < L.g := by exact_mod_cast L.g_pos
  have : (0 : ℝ) < K.d := by exact_mod_cast K.d_pos
  unfold c₀; positivity

variable {I α G : Type} [CommMonoid I] [AddCommGroup G] {R : Arith I}
  {D : Det I G} {Φ : Family I α} {V : ℕ → ℝ} {t : ℕ}

/-- The count at one scale. -/
lemma count (hc : K.c ≤ 1) (S : Sums K R) {θ E : ℝ} (hθ : 0 ≤ θ) (hE : 0 ≤ E)
    (SC : ClsSums K R D θ E) (hβ₁ : L.β₁ ≤ 1 / 16) (hβ₂ : L.β₂ * θ ≤ 1 / 16) (ht : 5 ≤ t)
    (hX : (sc K.d t L.N : ℝ) ≤ Φ.X) (H : Φ.Hyp R D (sc K.d t L.B)) (h1 : D.ok 1)
    (Sf : Sifted K R D Φ V) (hb1 : 16 * L.E₁ E * log t ^ 1 ≤ t)
    (hb2 : 8 * L.E₂ / L.c₀ * log t ^ K.e ≤ t) :
    L.c₀ / 8 * Φ.X / log Φ.X ^ K.e ≤ #(Φ.good R D) := by
  have hl := one_le_log ht
  have ht0 := t_pos ht
  have hCe := K.Ce_nonneg
  have hC := K.C_pos
  have hA := L.A_pos
  have hρ₁ := L.ρ₁_pos
  have hρ₂ := L.ρ₂_pos
  have hc₀ := L.c₀_pos
  have hX0 : 0 ≤ Φ.X := le_trans (by positivity) hX
  have hg5 := sc_five K.d_pos ht L.g_pos
  have hV0 := Sf.V_nonneg hg5
  have hW : 0 ≤ Φ.X * V (sc K.d t L.g) := by positivity
  have hEt : 0 ≤ Φ.X / t := by positivity
  have haQ : K.d * (L.a * K.κ) < L.g := K.Q_mul _ ▸ L.aQ_lt
  have hN : L.N ≠ 0 := by have := L.gQ_lt; unfold N; omega
  -- lower bound
  have hL : Φ.X * V (sc K.d t L.g) / 2 - 2 * K.Ce * (Φ.X / t) ≤ #(Φ.U R (sc K.d t L.g)) := by
    have := err_scale ht (g := L.g) (K.Q_mul _ ▸ L.gQ_lt) hX
    linarith [Sf.lower _ hg5]
  -- natural inequalities
  have hlo : sc K.d t L.lo * sc K.d t L.lo * sc K.d t L.B ≤
      sc K.d t (L.g + L.k₂) * sc K.d t (L.g + L.k₂) := by
    rw [sc_mul, sc_mul, sc_mul]; exact sc_le ht L.lo_le
  have hhi : sc K.d t L.B < sc K.d t (L.lo + L.k₁) * sc K.d t (L.lo + L.k₁) := by
    rw [sc_mul]; exact Nat.pow_lt_pow_right (by omega) (Nat.mul_lt_mul_of_pos_left L.hi_gt K.d_pos)
  have hhiN : L.lo + L.k₁ < L.N := by have := L.same; have := L.p₁_gt; unfold N; omega
  have hB : 0 < sc K.d t L.B := by unfold sc; positivity
  -- subcosets
  have hS₁ := Sf.sub_scale (n := L.lo + L.k₁) (k := L.p₁) ht L.a_pos L.a_le
    (K.Q_mul _ ▸ L.p₁_gt) (L.same ▸ hX)
  have hS₂ := Sf.sub_scale (b := 1) (n := L.g + L.k₂) (k := L.p₂) ht le_rfl L.g_pos
    (by rw [one_mul]; exact L.p₂_gt) hX
  -- sums
  have hA₀ := S.a_scale ht L.g_pos (Nat.le_add_right L.g L.k₂)
    (Family.window R D (sc K.d t L.g) (sc K.d t L.g) (sc K.d t (L.lo + L.k₁))) fun m hm =>
      ⟨(Family.mem_window.1 hm).1.2.1, (Family.mem_window.1 hm).1.1.trans_le (sc_le ht L.hi_le)⟩
  have hA₁ := S.a_scale ht L.g_pos (Nat.le_add_right L.g L.k₂)
    (Family.roughSet R D (sc K.d t L.g) (sc K.d t (L.g + L.k₂))) fun m hm =>
      ⟨(Family.mem_roughSet.1 hm).2.1, (Family.mem_roughSet.1 hm).1⟩
  have hS := S.b_scale (k := L.k₁) ht L.a_pos L.a_le L.g_le (haQ.trans_le L.g_le)
    (Family.window R D (sc K.d t L.g) (sc K.d t L.lo) (sc K.d t (L.lo + L.k₁))) fun m hm =>
      ⟨(Family.mem_window.1 hm).1.2.1, (Family.mem_window.1 hm).2, (Family.mem_window.1 hm).1.1⟩
  set Cc : ℝ := (L.k₂ + 1) * K.C / L.a * θ + (L.k₂ + 1) * E * (K.d * log t / t) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  have hcount := H.count (M₀ := 2 * K.Ce * (Φ.X / t))
    (Q₀ := 2 * K.Ce * (Φ.X / t) / sc K.d t (L.lo + L.k₁)) hL hlo hhi hB h1 (by positivity)
    (by positivity) (by positivity) (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hρ₂.le) hW)
      (by positivity)) (by positivity) hCc0
    (fun q hq => Sf.sq_scale ht L.g_pos hhiN hX hq) hS₁ hS₂ hA₀ hA₁
    (fun x => SC.scale ht L.a_pos L.a_le haQ hθ hE x _ fun m hm => by
      obtain ⟨h2, h3, h4⟩ := mem_filter.1 hm
      obtain ⟨h5, h6, h7⟩ := Family.mem_roughSet.1 h2
      exact ⟨h6, h7, h3, h4, h5⟩)
  -- smallness
  have hsmall : L.E₁ E * (log t / t) ≤ 1 / 16 := by
    rw [mul_div_assoc', div_le_iff₀ ht0]; linarith
  have e1 : 0 ≤ 2 * L.ρ₁ * ((L.k₁ + 1) * K.C) * (K.d * log t / t) := by positivity
  have e2 : 0 ≤ 2 * L.ρ₂ * (L.A + 1) * ((L.k₂ + 1) * E) * (K.d * log t / t) := by positivity
  have hsplit : L.E₁ E * (log t / t) = 2 * L.ρ₁ * ((L.k₁ + 1) * K.C) * (K.d * log t / t) +
      2 * L.ρ₂ * (L.A + 1) * ((L.k₂ + 1) * E) * (K.d * log t / t) := by unfold E₁; ring
  have hS0 := R.rsum_nonneg
    (Family.window R D (sc K.d t L.g) (sc K.d t L.lo) (sc K.d t (L.lo + L.k₁)))
  have k₁ := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2 * L.ρ₁)
  have k₁' : 2 * L.ρ₁ * R.rsum
      (Family.window R D (sc K.d t L.g) (sc K.d t L.lo) (sc K.d t (L.lo + L.k₁))) ≤ 1 / 8 := by
    unfold β₁ at hβ₁; linarith
  have k₂' : 2 * L.ρ₂ * (Cc * (L.A + 1)) ≤ 1 / 8 := by
    have : 2 * L.ρ₂ * (Cc * (L.A + 1)) =
        L.β₂ * θ + 2 * L.ρ₂ * (L.A + 1) * ((L.k₂ + 1) * E) * (K.d * log t / t) := by
      rw [hCc]; unfold β₂; ring
    linarith
  have k₃ := small_err hc₀ (by linarith) ht0 hX0 (Sf.dens_scale ht L.g_pos) hb2
  have p1 : (sc K.d t (L.lo + L.k₁) : ℝ) ≠ 0 := by unfold sc; positivity
  have p2 : (sc K.d t (L.g + L.k₂) : ℝ) ≠ 0 := by unfold sc; positivity
  have hfin := combine (ρ₁ := L.ρ₁) (ρ₂ := L.ρ₂) (A := L.A) (Cc := Cc) (Ce := K.Ce)
    (e₁ := Φ.X / t) (e₂ := Φ.X / t) (e₃ := Φ.X / t) hW hEt hCe
    (ratio_ge_one K hc L.a_pos L.a_le) (ratio_ge_one K hc le_rfl L.g_pos) hS0 (by positivity)
    rfl rfl rfl k₁' k₂' k₃ (le_trans (le_of_eq ?_) hcount)
  · refine le_trans ?_ hfin
    have hlog : log t ≤ log Φ.X := log_le_log ht0 (le_trans (by
      exact_mod_cast Nat.le_self_pow (Nat.mul_ne_zero (by have := K.d_pos; omega) hN) t) hX)
    calc L.c₀ / 8 * Φ.X / log Φ.X ^ K.e ≤ L.c₀ / 8 * Φ.X / log t ^ K.e := by gcongr
      _ = Φ.X * (L.c₀ / log t ^ K.e) / 8 := by ring
      _ ≤ _ := by gcongr; exact Sf.dens_scale ht L.g_pos
  · unfold ρ₁ ρ₂ A; field_simp

end Layout

lemma exists_layout (K : Consts) : ∃ L : Layout K.Q, L.β₁ ≤ 1 / 16 := by
  set M : ℝ := 2 * (((2 * K.Q : ℕ) : ℝ) ^ K.e / K.c) *
    ((((2 * (K.Q + 2) + 1 : ℕ) : ℝ) + 1) * K.C) with hM
  have := K.c_pos
  have := K.C_pos
  obtain ⟨a, ha⟩ := exists_nat_ge (16 * M + 1)
  have hM0 : 0 ≤ M := by positivity
  have ha' : (1 : ℝ) ≤ a := by linarith
  have ha1 : 1 ≤ a := by exact_mod_cast ha'
  refine ⟨layout K.Q a K.Q_pos ha1, ?_⟩
  have : (layout K.Q a K.Q_pos ha1 : Layout K.Q).β₁ = M / a := by
    simp only [Layout.β₁, Layout.ρ₁, layout, mkLayout, hM]
    rw [show 2 * (K.Q * a) = 2 * K.Q * a by ring]
    generalize 2 * K.Q = q
    push_cast; field_simp
  rw [this, div_le_iff₀ (by linarith)]
  linarith

/-- `X^(1+η) ≤ sc d t (N+2)` for `η = 1/(N+1)`. -/
lemma le_sc_of_le_rpow {d t N n : ℕ} {X : ℝ} (ht : 1 ≤ t) (hX0 : 0 ≤ X)
    (hX : X ≤ sc d t (N + 1)) (hn : (n : ℝ) ≤ X ^ (1 + 1 / ((N : ℝ) + 1))) :
    n ≤ sc d t (N + 2) := by
  have h1 : X ^ (1 + 1 / ((N : ℝ) + 1)) ≤ sc d t (N + 2) := by
    refine (rpow_le_rpow hX0 hX (by positivity)).trans (le_of_eq ?_)
    rw [sc, sc, Nat.cast_pow, Nat.cast_pow, ← rpow_natCast, ← rpow_mul (by positivity),
      ← rpow_natCast]
    congr 1; push_cast; field_simp; ring
  exact_mod_cast hn.trans h1

lemma exists_sc {d N t₀ : ℕ} {X : ℝ} (hd : 1 ≤ d) (hN : N ≠ 0)
    (ht₀ : 2 ^ (d * N) ≤ t₀) (hX : (sc d t₀ N : ℝ) ≤ X) :
    ∃ t, t₀ ≤ t ∧ (sc d t N : ℝ) ≤ X ∧ X ≤ sc d t (N + 1) := by
  have hN' : 0 < d * N := Nat.mul_pos hd (Nat.pos_of_ne_zero hN)
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  obtain ⟨t, ht, h1, h2⟩ := exists_base (t₀ := t₀) hN' (Nat.le_floor hX)
  refine ⟨t, ht, (Nat.le_floor_iff hX0).1 h1, (Nat.lt_floor_add_one X).le.trans ?_⟩
  have h3 : t ^ (d * N + 1) ≤ sc d t (N + 1) :=
    Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_le_two_pow (ht₀.trans ht))
      (by rw [mul_add]; omega)
  exact_mod_cast (Nat.succ_le_of_lt h2).trans ((succ_pow_le (ht₀.trans ht)).trans h3)

lemma Family.Hyp.mono {I α G : Type} [CommMonoid I] [AddCommGroup G] {R : Arith I}
    {D : Det I G} {Φ : Family I α} {B B' : ℕ} (H : Φ.Hyp R D B) (hB : B ≤ B') : Φ.Hyp R D B' :=
  { H with z_le := fun u hu => (H.z_le u hu).trans hB
           h_le := fun u hu => (H.h_le u hu).trans hB }

/-- **Proposition 10** for an abstract arithmetic, detector and family. -/
theorem engine {I : Type} [CommMonoid I] {R : Arith I} (K : Consts) (hc : K.c ≤ 1)
    (S : Sums K R) :
    ∃ θ c₉ η : ℝ, 0 < θ ∧ 0 < c₉ ∧ 0 < η ∧
      ∀ {G : Type} [AddCommGroup G] (D : Det I G) (E : ℝ), D.ok 1 → 0 ≤ E →
        ClsSums K R D θ E →
      ∃ X₀ : ℝ, ∀ {α : Type} (Φ : Family I α) (V : ℕ → ℝ), X₀ ≤ Φ.X →
        (∀ B : ℕ, (∀ n : ℕ, (n : ℝ) ≤ Φ.X ^ (1 + η) → n ≤ B) → Φ.Hyp R D B) →
        Sifted K R D Φ V → c₉ * Φ.X / log Φ.X ^ K.e ≤ #(Φ.good R D) := by
  obtain ⟨L, hβ₁⟩ := exists_layout K
  have hβ₂ := L.β₂_pos
  have hc₀ := L.c₀_pos
  have hN : L.N ≠ 0 := by have := L.gQ_lt; unfold Layout.N; omega
  refine ⟨1 / 16 / L.β₂, L.c₀ / 8, 1 / ((L.N : ℝ) + 1), by positivity, by positivity,
    by positivity, fun {G} _ D E h1 hE SC => ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 5).and
    ((eventually_ge_atTop (2 ^ (K.d * L.N))).and
      ((eventually_log_pow_le (16 * L.E₁ E) 1).and
        (eventually_log_pow_le (8 * L.E₂ / L.c₀) K.e))))
  refine ⟨sc K.d t₀ L.N, fun Φ V hX H Sf => ?_⟩
  obtain ⟨t, ht, h2, h3⟩ := exists_sc K.d_pos hN (ht₀ t₀ le_rfl).2.1 hX
  obtain ⟨h5, -, hb1, hb2⟩ := ht₀ t ht
  exact L.count hc S (by positivity) hE SC hβ₁ (by rw [mul_div_cancel₀ _ hβ₂.ne']) h5 h2
    ((H _ fun n hn => le_sc_of_le_rpow (by omega) (le_trans (by positivity) h2) h3 hn).mono
      (sc_le h5 L.N_lt)) h1 Sf hb1 hb2

end

end CleanPairs
