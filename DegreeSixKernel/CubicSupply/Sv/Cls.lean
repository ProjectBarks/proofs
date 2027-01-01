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
public import DegreeSixKernel.CubicSupply.Sv.Def
public import DegreeSixKernel.CubicSupply.Pr.Count
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A fixed residue class of cubics and deficiency counts at one prime

A member is given by naturals `(a, n, m)` with `A = a`, `C = -Dw n`, `1 + A + B + C = Dh m`. -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sv

open Finset CubicSupply.Box CubicSupply.Pr

/-- A residue class of `(A, B, C)` modulo `Dw qw = Dh qh`, in the coordinates
`A`, `n = -C / Dw`, `m = (1 + A + B + C) / Dh`. -/
structure Cls where
  Dw : ℕ
  qw : ℕ
  Dh : ℕ
  qh : ℕ
  a0 : ℕ
  n0 : ℕ
  m0 : ℕ
  pos : 0 < Dw * qw
  eq : Dh * qh = Dw * qw
  supp : ∀ p, p.Prime → p ∣ Dw * qw → p ∣ qw ∧ p ∣ qh
  copn : n0.Coprime qw
  copm : m0.Coprime qh

namespace Cls

variable (F : Cls)

/-- The modulus `Mf`. -/
def M : ℕ := F.Dw * F.qw

theorem Dw_pos : 0 < F.Dw := Nat.pos_of_mul_pos_right F.pos
theorem qw_pos : 0 < F.qw := Nat.pos_of_mul_pos_left F.pos
theorem Dh_pos : 0 < F.Dh := Nat.pos_of_mul_pos_right (F.eq ▸ F.pos)
theorem qh_pos : 0 < F.qh := Nat.pos_of_mul_pos_left (F.eq ▸ F.pos)

def cC (n : ℕ) : ℤ := -((F.Dw * n : ℕ) : ℤ)
def cB (a n m : ℕ) : ℤ := ((F.Dh * m : ℕ) : ℤ) - 1 - a - F.cC n

/-- The coefficients `(A, B, C)`. -/
def coef (t : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ := (t.1, F.cB t.1 t.2.1 t.2.2, F.cC t.2.1)

theorem nh (a n m : ℕ) : 1 + (a : ℤ) + F.cB a n m + F.cC n = ((F.Dh * m : ℕ) : ℤ) := by
  unfold cB; ring

theorem coef_inj : Function.Injective F.coef := by
  rintro ⟨a, n, m⟩ ⟨a', n', m'⟩ h
  simp only [coef, Prod.mk.injEq, Nat.cast_inj] at h
  obtain ⟨rfl, h1, h2⟩ := h
  have h3 := F.nh a n m
  rw [h1, h2, F.nh] at h3
  have hn : n = n' := by
    simp only [cC, neg_inj, Nat.cast_inj] at h2
    exact Nat.eq_of_mul_eq_mul_left F.Dw_pos h2
  have hm : m' = m := Nat.eq_of_mul_eq_mul_left F.Dh_pos (by exact_mod_cast h3)
  rw [hn, hm]

/-- Membership in the class, with `n` and `m` prime. -/
def Mem (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≡ F.a0 [MOD F.M] ∧ t.2.1.Prime ∧ t.2.1 ≡ F.n0 [MOD F.qw] ∧
    t.2.2.Prime ∧ t.2.2 ≡ F.m0 [MOD F.qh]

/-- The class of `(A, B, C)` modulo `M` is that of `(a0, n0, m0)`. -/
theorem Mem.congr {t : ℕ × ℕ × ℕ} (h : F.Mem t) :
    (F.M : ℤ) ∣ (t.1 : ℤ) - F.a0 ∧ (F.M : ℤ) ∣ F.cB t.1 t.2.1 t.2.2 - F.cB F.a0 F.n0 F.m0 ∧
      (F.M : ℤ) ∣ F.cC t.2.1 - F.cC F.n0 := by
  obtain ⟨h1, -, h2, -, h3⟩ := h
  have d1 : (F.M : ℤ) ∣ (t.1 : ℤ) - F.a0 := Nat.modEq_iff_dvd.1 h1.symm
  have d2 : (F.M : ℤ) ∣ F.cC t.2.1 - F.cC F.n0 := by
    have := mul_dvd_mul_left (F.Dw : ℤ) (Nat.modEq_iff_dvd.1 h2)
    convert this using 1 <;> simp only [M, cC] <;> push_cast <;> ring
  have d3 : (F.M : ℤ) ∣ ((F.Dh * t.2.2 : ℕ) : ℤ) - ((F.Dh * F.m0 : ℕ) : ℤ) := by
    have := mul_dvd_mul_left (F.Dh : ℤ) (Nat.modEq_iff_dvd.1 h3.symm)
    rw [M, ← F.eq]
    convert this using 1 <;> push_cast <;> ring
  refine ⟨d1, ?_, d2⟩
  convert dvd_sub (dvd_sub d3 d1) d2 using 1; unfold cB; ring

variable {F} {p : ℕ}

theorem not_dvd_out (hp : p.Prime) (hout : ¬ p ∣ F.M) :
    ¬ (p : ℤ) ∣ F.Dw ∧ ¬ (p : ℤ) ∣ F.Dh ∧ ¬ p ∣ F.qh ∧ ¬ (p : ℤ) ∣ F.M := by
  have e : F.Dh * F.qh = F.M := F.eq
  refine ⟨fun h => hout ((Int.natCast_dvd_natCast.1 h).mul_right _), fun h => hout ?_,
    fun h => hout (e ▸ h.mul_left _), fun h => hout (Int.natCast_dvd_natCast.1 h)⟩
  exact e ▸ (Int.natCast_dvd_natCast.1 h).mul_right _

theorem not_sq_dvd (hp : p.Prime) (hout : ¬ p ∣ F.M) {n : ℕ} (hn : n.Prime) :
    ¬ (p : ℤ) ^ 2 ∣ F.cC n := by
  intro h
  rw [cC, dvd_neg] at h
  have h : p ^ 2 ∣ F.Dw * n := by exact_mod_cast h
  have hc : (p ^ 2).Coprime F.Dw :=
    (hp.coprime_iff_not_dvd.2 fun h => (not_dvd_out hp hout).1 (by exact_mod_cast h)).pow_left 2
  have h := hc.dvd_of_dvd_mul_left h
  have := (Nat.prime_dvd_prime_iff_eq hp hn).1 ((dvd_pow_self p two_ne_zero).trans h)
  subst this
  have := Nat.le_of_dvd hp.pos h
  have := hp.two_le
  nlinarith

/-- Deficiency in internal coordinates. -/
def D (F : Cls) (p : ℕ) (t : ℕ × ℕ × ℕ) (r : ℤ) : Prop :=
  DefAt p t.1 (F.cB t.1 t.2.1 t.2.2) (F.cC t.2.1) r

theorem dvd_m (hp : p.Prime) (hout : ¬ p ∣ F.M) {a n m m' : ℕ} {r r' : ℤ}
    (h : F.D p (a, n, m) r) (h' : F.D p (a, n, m') r') (hn : ¬ (p : ℤ) ∣ r')
    (hr : (p : ℤ) ∣ r' - r) : ((p ^ 2 : ℕ) : ℤ) ∣ (m' : ℤ) - m := by
  have := h.dvd_B hp h' hn hr
  have h2 : (p : ℤ) ^ 2 ∣ ((m' : ℤ) - m) * F.Dh := by
    convert this using 1; simp only [cB]; push_cast; ring
  push_cast
  exact (coprime_sq hp (not_dvd_out hp hout).2.1).dvd_of_dvd_mul_right h2

theorem dvd_n (hp : p.Prime) (hout : ¬ p ∣ F.M) {a n n' m m' : ℕ} {r r' : ℤ}
    (h : F.D p (a, n, m) r) (h' : F.D p (a, n', m') r') (hr : (p : ℤ) ∣ r' - r) :
    (p : ℤ) ∣ (n' : ℤ) - n := by
  have := h.dvd_C h' hr
  have h2 : (p : ℤ) ∣ ((n' : ℤ) - n) * F.Dw := by
    rw [← dvd_neg]; convert this using 1; simp only [cC]; push_cast; ring
  exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2
    (not_dvd_out hp hout).1).dvd_of_dvd_mul_right h2

end Cls

/-- Counting by fibres over a finset. -/
theorem card_le_fibres {α β : Type*} [DecidableEq β] (T : Finset α) (S : Finset β) (f : α → β)
    (hf : ∀ t ∈ T, f t ∈ S) (b : ℝ) (h : ∀ x ∈ S, (#(T.filter fun t => f t = x) : ℝ) ≤ b) :
    (#T : ℝ) ≤ #S * b := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := S) fun t ht => mem_coe.2 (hf t ht)]
  push_cast
  refine (sum_le_sum h).trans ?_
  simp

theorem cast_div_le' (J m : ℕ) : (((J / m + 1 : ℕ)) : ℝ) ≤ (J : ℝ) / m + 1 := by
  push_cast; gcongr; exact Nat.cast_div_le

/-- One fibre: `y` in one class modulo `p`, `z` in one class modulo `p²` for each `y`. -/
theorem card_fibre {p : ℕ} (hp : 0 < p) (U : Finset (ℕ × ℕ × ℕ)) (x : ℕ)
    (hx : ∀ t ∈ U, t.1 = x) {lo hi : ℕ} (hy : ∀ t ∈ U, lo < t.2.1 ∧ t.2.1 ≤ hi)
    (hyc : ∀ t ∈ U, ∀ t' ∈ U, (p : ℤ) ∣ (t.2.1 : ℤ) - t'.2.1)
    (hzc : ∀ t ∈ U, ∀ t' ∈ U, t.2.1 = t'.2.1 → ((p ^ 2 : ℕ) : ℤ) ∣ (t.2.2 : ℤ) - t'.2.2)
    (b : ℝ) (hb : 0 ≤ b)
    (hz : ∀ y, ∀ W : Finset ℕ, (∀ z ∈ W, (x, y, z) ∈ U) →
      (∀ z ∈ W, ∀ z' ∈ W, ((p ^ 2 : ℕ) : ℤ) ∣ (z : ℤ) - z') → (#W : ℝ) ≤ b) :
    (#U : ℝ) ≤ (((hi - lo : ℕ) : ℝ) / p + 1) * b := by
  have hY : ((#(U.image fun t => t.2.1) : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) / p + 1 := by
    have : #(U.image fun t => t.2.1) ≤ (hi - lo) / p + 1 := by
      refine card_class_le hp _ ?_ ?_
      · intro y hy'
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy'
        exact hy t ht
      · intro y hy' y' hy''
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hy'
        obtain ⟨t', ht', rfl⟩ := mem_image.1 hy''
        exact hyc t ht t' ht'
    exact (Nat.cast_le.2 this).trans (cast_div_le' _ _)
  have key : (#U : ℝ) ≤ #(U.image fun t => t.2.1) * b := by
   refine card_le_fibres U _ (fun t : ℕ × ℕ × ℕ => t.2.1)
    (fun t ht => mem_image_of_mem (fun t : ℕ × ℕ × ℕ => t.2.1) ht) b ?_
   intro y _
   have hV : ∀ t ∈ U.filter fun t => t.2.1 = y, t ∈ U ∧ t.2.1 = y := fun t ht => mem_filter.1 ht
   have e : ∀ t ∈ U.filter fun t => t.2.1 = y, (x, y, t.2.2) = t := fun t ht =>
     Prod.ext (hx t (hV t ht).1).symm (Prod.ext (hV t ht).2.symm rfl)
   have hc : #(U.filter fun t => t.2.1 = y) ≤ #((U.filter fun t => t.2.1 = y).image fun t => t.2.2) := by
     rw [card_image_of_injOn]
     intro t ht t' ht' h
     have h : t.2.2 = t'.2.2 := h
     rw [← e t ht, ← e t' ht', h]
   refine le_trans (Nat.cast_le.2 hc) (hz y _ ?_ ?_)
   · intro z hz'
     obtain ⟨t, ht, rfl⟩ := mem_image.1 hz'
     rw [e t ht]; exact (hV t ht).1
   · intro z hz' z' hz''
     obtain ⟨t, ht, rfl⟩ := mem_image.1 hz'
     obtain ⟨t', ht', rfl⟩ := mem_image.1 hz''
     exact hzc t (hV t ht).1 t' (hV t' ht').1 ((hV t ht).2.trans (hV t' ht').2.symm)
  exact key.trans (mul_le_mul_of_nonneg_right hY hb)

/-- Three-level count of triples `(x, y, z)` with a label `f t ∈ ZMod p`: for fixed `x` and
label, `y` lies in one class modulo `p`; for fixed `x`, `y` and label, `z` lies in one class
modulo `p²`, and `b` bounds the size of such a set of `z`. -/
theorem card_three {p : ℕ} (hp : 0 < p) (T : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ZMod p)
    (X : Finset ℕ) (hX : ∀ t ∈ T, t.1 ∈ X) {lo hi : ℕ} (hy : ∀ t ∈ T, lo < t.2.1 ∧ t.2.1 ≤ hi)
    (hyc : ∀ t ∈ T, ∀ t' ∈ T, t.1 = t'.1 → f t = f t' → (p : ℤ) ∣ (t.2.1 : ℤ) - t'.2.1)
    (hzc : ∀ t ∈ T, ∀ t' ∈ T, t.1 = t'.1 → t.2.1 = t'.2.1 → f t = f t' →
      ((p ^ 2 : ℕ) : ℤ) ∣ (t.2.2 : ℤ) - t'.2.2)
    (b : ℝ) (hb : 0 ≤ b)
    (hz : ∀ x y, ∀ U : Finset ℕ, (∀ z ∈ U, (x, y, z) ∈ T) →
      (∀ z ∈ U, ∀ z' ∈ U, ((p ^ 2 : ℕ) : ℤ) ∣ (z : ℤ) - z') → (#U : ℝ) ≤ b) :
    (#T : ℝ) ≤ #X * (p * ((((hi - lo : ℕ) : ℝ) / p + 1) * b)) := by
  have : NeZero p := ⟨hp.ne'⟩
  refine card_le_fibres T X Prod.fst hX _ fun x _ => ?_
  have key := card_le_fibres (T.filter fun t => t.1 = x) univ f (fun _ _ => mem_univ _)
    ((((hi - lo : ℕ) : ℝ) / p + 1) * b) fun l _ => by
      have hU : ∀ t ∈ (T.filter fun t => t.1 = x).filter fun t => f t = l,
          t ∈ T ∧ t.1 = x ∧ f t = l := fun t ht => by
        simp only [mem_filter] at ht; exact ⟨ht.1.1, ht.1.2, ht.2⟩
      refine card_fibre hp _ x (fun t ht => (hU t ht).2.1) (fun t ht => hy t (hU t ht).1)
        (fun t ht t' ht' => ?_) (fun t ht t' ht' => ?_) b hb
        fun y W hW => hz x y W fun z hz => (hU _ (hW z hz)).1
      · obtain ⟨a1, a2, a3⟩ := hU t ht
        obtain ⟨b1, b2, b3⟩ := hU t' ht'
        exact hyc t a1 t' b1 (a2.trans b2.symm) (a3.trans b3.symm)
      · obtain ⟨a1, a2, a3⟩ := hU t ht
        obtain ⟨b1, b2, b3⟩ := hU t' ht'
        exact fun h => hzc t a1 t' b1 (a2.trans b2.symm) h (a3.trans b3.symm)
  rwa [card_univ, ZMod.card] at key

namespace Cls

variable {F : Cls} {p : ℕ}

/-- Counting deficient triples through `a`, the root, `n` and `m`, ignoring primality. -/
theorem card_mid_one (hp : p.Prime) (hout : ¬ p ∣ F.M) (T : Finset (ℕ × ℕ × ℕ))
    (r : ℕ × ℕ × ℕ → ℤ) (hT : ∀ t ∈ T, F.D p t (r t) ∧ t.2.1.Prime) (X : Finset ℕ)
    (hX : ∀ t ∈ T, t.1 ∈ X) {lo hi lo' hi' : ℕ} (hn : ∀ t ∈ T, lo < t.2.1 ∧ t.2.1 ≤ hi)
    (hm : ∀ t ∈ T, lo' < t.2.2 ∧ t.2.2 ≤ hi') :
    (#T : ℝ) ≤ #X * (p * ((((hi - lo : ℕ) : ℝ) / p + 1) *
      (((hi' - lo' : ℕ) : ℝ) / (p : ℝ) ^ 2 + 1))) := by
  refine card_three hp.pos T (fun t => r t) X hX hn ?_ ?_ _ (by positivity) fun x y U hU hc => ?_
  · rintro ⟨a, n, m⟩ ht ⟨a', n', m'⟩ ht' rfl hf
    exact dvd_n hp hout (hT _ ht').1 (hT _ ht).1 (zmod_eq.1 hf.symm)
  · rintro ⟨a, n, m⟩ ht ⟨a', n', m'⟩ ht' rfl rfl hf
    exact dvd_m hp hout (hT _ ht').1 (hT _ ht).1
      ((hT _ ht).1.not_dvd (not_sq_dvd hp hout (hT _ ht).2)) (zmod_eq.1 hf.symm)
  · have := (Nat.cast_le (α := ℝ)).2 (card_class_le (pow_pos hp.pos 2) U
      (fun z hz => hm _ (hU z hz)) hc)
    refine this.trans ((cast_div_le' _ _).trans (le_of_eq ?_))
    push_cast; rfl

/-- Counting deficient triples through `n`, the root, the index `i` of `a = a₁ + M i`, and `m`. -/
theorem card_small_one (hp : p.Prime) (hout : ¬ p ∣ F.M) (a₁ : ℕ) (T : Finset (ℕ × ℕ × ℕ))
    (r : ℕ × ℕ × ℕ → ℤ) (hT : ∀ t ∈ T, F.D p (a₁ + F.M * t.1, t.2) (r t) ∧ t.2.1.Prime)
    (N : Finset ℕ) (hN : ∀ t ∈ T, t.2.1 ∈ N) {lo hi : ℕ} (ha : ∀ t ∈ T, lo < t.1 ∧ t.1 ≤ hi)
    (b : ℝ) (hb : 0 ≤ b)
    (hm : ∀ U : Finset ℕ, (∀ m ∈ U, ∃ t ∈ T, t.2.2 = m) →
      (∀ m ∈ U, ∀ m' ∈ U, ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) - m') → (#U : ℝ) ≤ b) :
    (#T : ℝ) ≤ #N * (p * ((((hi - lo : ℕ) : ℝ) / p + 1) * b)) := by
  let s : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.2.1, t.1, t.2.2)
  have hs : ∀ t, s (s t) = t := fun _ => rfl
  have hmem : ∀ t ∈ T.image s, s t ∈ T := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht; exact hu
  rw [← card_image_of_injective T (Function.LeftInverse.injective hs)]
  refine card_three hp.pos _ (fun t => r (s t)) N ?_ (fun t ht => ha _ (hmem t ht)) ?_ ?_ b hb
    fun x y U hU hc => hm U (fun z hz => ⟨_, hmem _ (hU z hz), rfl⟩) hc
  · intro t ht; exact hN _ (hmem t ht)
  · rintro ⟨n, a, m⟩ ht ⟨n', a', m'⟩ ht' rfl hf
    have h1 := hT _ (hmem _ ht)
    have h2 := hT _ (hmem _ ht')
    have h3 := h2.1.dvd_A hp h1.1 (h2.1.not_dvd (not_sq_dvd hp hout h2.2)) (zmod_eq.1 hf.symm)
    have h4 : (p : ℤ) ∣ ((a : ℤ) - a') * F.M := by
      convert h3 using 1; simp only [s]; push_cast; ring
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2
      (not_dvd_out hp hout).2.2.2).dvd_of_dvd_mul_right h4
  · rintro ⟨n, a, m⟩ ht ⟨n', a', m'⟩ ht' rfl rfl hf
    have h1 := hT _ (hmem _ ht)
    have h2 := hT _ (hmem _ ht')
    exact dvd_m hp hout h2.1 h1.1 (h1.1.not_dvd (not_sq_dvd hp hout h1.2)) (zmod_eq.1 hf.symm)

/-- Primes of the class of `m0` in one class modulo `p²`. -/
theorem card_m_le {L₀ : ℕ}
    (hup : ∀ q a lo hi : ℕ, 0 < q → L₀ ≤ hi - lo → q ^ 2 ≤ hi - lo →
      ∀ T : Finset ℕ, (∀ n ∈ T, lo < n ∧ n ≤ hi ∧ n.Prime ∧ n ≡ a [MOD q]) →
        (#T : ℝ) ≤ 64 * ((hi : ℝ) - lo + q) / (q.totient * Real.log ((hi : ℝ) - lo)))
    (hp : p.Prime) (hout : ¬ p ∣ F.M) {lo hi : ℕ} (hL : L₀ ≤ hi - lo)
    (hq : (p ^ 2 * F.qh) ^ 2 ≤ hi - lo) (U : Finset ℕ) (hU : U ⊆ primesAP F.qh F.m0 lo hi)
    (hc : ∀ m ∈ U, ∀ m' ∈ U, ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) - m') :
    (#U : ℝ) ≤ 64 * ((hi : ℝ) - lo + (p ^ 2 * F.qh : ℕ)) /
      ((p ^ (2 - 1) * (p - 1) * F.qh.totient : ℕ) * Real.log ((hi : ℝ) - lo)) := by
  have hcop : (p ^ 2).Coprime F.qh :=
    (hp.coprime_iff_not_dvd.2 (not_dvd_out hp hout).2.2.1).pow_left 2
  have hle : lo ≤ hi := by
    have := pow_pos (Nat.mul_pos (pow_pos hp.pos 2) F.qh_pos) 2
    omega
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · have : (0 : ℝ) ≤ (hi : ℝ) - lo := sub_nonneg.2 (by exact_mod_cast hle)
    have : 0 ≤ Real.log ((hi : ℝ) - lo) := by rw [← Nat.cast_sub hle]; exact Real.log_natCast_nonneg _
    simp only [card_empty, Nat.cast_zero]
    positivity
  have := hup (p ^ 2 * F.qh) u lo hi (Nat.mul_pos (pow_pos hp.pos 2) F.qh_pos) hL hq U
    fun m hm => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_primesAP.1 (hU hm)
      refine ⟨h1, h2, h3, (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨?_, ?_⟩⟩
      · exact Nat.modEq_iff_dvd.2 (hc u hu m hm)
      · exact h4.trans (mem_primesAP.1 (hU hu)).2.2.symm
  rwa [Nat.totient_mul hcop, Nat.totient_prime_pow hp two_pos] at this

end Cls

end CubicSupply.Sv
end
