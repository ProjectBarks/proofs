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

public import FunctionFieldKernel.Poly.Mertens

/-!
# Sums of reciprocal norms over rough polynomials (Lemma 9)
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- All prime factors have degree at least `D`. -/
def Rgh (D : ℕ) (a : Mon F) : Prop := ∀ p : Mon F, p.IsP → p ∣ a → D ≤ p.deg

lemma rgh_iff {w : ℕ} {a : Mon F} : (arith F).Rough w a ↔ Rgh (lvl F w) a := rough_iff

lemma cop_of_rgh {D : ℕ} {a b : Mon F} (ha : Rgh D a) (hb : b.deg < D) :
    IsCoprime (a : F[X]) b :=
  cop_of fun p hp h1 h2 => absurd ((ha p hp h1).trans (deg_le (dvd_iff.2 h2))) (not_le.2 hb)

/-- Lemma 9(a) in degrees. -/
lemma sumA_deg {D E : ℕ} (S : Finset (Mon F)) (hS : ∀ a ∈ S, Rgh D a ∧ a.deg < E) :
    (∑ a ∈ S, rn a) * D ≤ (E + D : ℕ) := by
  rw [← sum_rn_lt (F := F) D, ← sum_rn_lt (F := F) (E + D), sum_mul_sum, ← sum_product']
  have hinj : Set.InjOn (fun x : Mon F × Mon F => x.1 * x.2) (↑(S ×ˢ lt (F := F) D) : Set (Mon F × Mon F)) := by
    rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h
    rw [mem_coe, mem_product] at h1 h2
    simp only at h h1 h2
    have k : ∀ {a b c d : Mon F}, Rgh D a → d.deg < D → a * b = c * d → (a : F[X]) ∣ c :=
      fun ha hd h => (cop_of_rgh ha hd).dvd_of_dvd_mul_right
        ⟨_, (congrArg Subtype.val h).symm⟩
    obtain rfl : a = c := ext' (eq_of_monic_of_associated a.monic c.monic (associated_of_dvd_dvd
      (k (hS a h1.1).1 (mem_lt.1 h2.2) h) (k (hS c h2.1).1 (mem_lt.1 h1.2) h.symm)))
    obtain rfl : b = d := ext' (mul_left_cancel₀ a.ne (congrArg Subtype.val h))
    rfl
  calc _ = ∑ x ∈ (S ×ˢ lt D).image fun x : Mon F × Mon F => x.1 * x.2, rn x := by
        rw [sum_image hinj]; simp only [rn_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.1 hx
        rw [mem_product] at h
        rw [mem_lt, deg_mul]
        exact Nat.add_lt_add (hS a h.1).2 (mem_lt.1 h.2)) fun a _ _ => (rn_pos a).le

lemma sumA {w Y : ℕ} (hw : 5 ≤ w) (hwY : w ≤ Y) (S : Finset (Mon F))
    (hS : ∀ a ∈ S, (arith F).Rough w a ∧ a.N < Y) :
    (arith F).rsum S ≤ 2 * (1 + log (qq F)) ^ 12 * (log Y / log w) ^ 12 := by
  have hL := log_qq_pos (F := F)
  have lw := one_le_log hw
  have lY : log w ≤ log Y := log_le_log (by positivity) (by exact_mod_cast hwY)
  have hD : 1 ≤ lvl F w := lvl_pos (by omega)
  have hD' : (0 : ℝ) < lvl F w := by exact_mod_cast hD
  have hDE : (lvl F w : ℝ) ≤ lvl F Y := by exact_mod_cast lvl_mono hwY
  have h := sumA_deg (E := lvl F Y) S fun a ha => ⟨rgh_iff.1 (hS a ha).1, N_lt_iff.1 (hS a ha).2⟩
  push_cast at h
  have r := lvl_ratio (F := F) hw hwY
  rw [max_eq_right hDE] at r
  have lY0 : 0 < log Y := by linarith
  have hE0 : (0 : ℝ) < lvl F Y := by linarith
  have r' : (lvl F Y : ℝ) / lvl F w ≤ (1 + log (qq F)) * (log Y / log w) := by
    rw [div_div, div_le_div_iff₀ (by positivity) hE0] at r
    rw [mul_div_assoc', div_le_div_iff₀ hD' (by linarith)]
    linarith
  have r1 : 1 ≤ (lvl F Y : ℝ) / lvl F w := (one_le_div hD').2 hDE
  rw [rsum_rn, mul_assoc, ← mul_pow]
  calc _ ≤ 2 * ((lvl F Y : ℝ) / lvl F w) := by
        rw [mul_div_assoc', le_div_iff₀ hD']; linarith
    _ ≤ _ := by
        gcongr
        exact (le_self_pow₀ r1 (by norm_num)).trans (pow_le_pow_left₀ (by linarith) r' 12)

/-! ### Sifting monic polynomials of one degree -/

/-- The condition `p ∣ X ^ d + u`. -/
def sh (d : ℕ) (p : Mon F) : Finset F[X] := {(-(X ^ d)) %ₘ (p : F[X])}

lemma mem_sh {d : ℕ} {p : Mon F} {u : F[X]} :
    u %ₘ (p : F[X]) ∈ sh d p ↔ (p : F[X]) ∣ X ^ d + u := by
  rw [sh, mem_singleton, res_eq (res_lt p _)]
  constructor
  · intro h; convert dvd_add h (res_dvd p (-(X ^ d))) using 1; ring
  · intro h; convert dvd_sub h (res_dvd p (-(X ^ d))) using 1; ring

lemma gd_sh (d : ℕ) : gd (sh (F := F) d) = rn := by
  funext p; simp [gd, sh, rn]

/-- Survivors of the sieve in one class of monic polynomials of degree `d`. -/
lemma sift_class {κ : ℕ} (hκ : Sieve F κ) {v : ℕ} (hv : 5 ≤ v) (d : ℕ) (B : Mon F) (r : F[X])
    (S : Finset (Mon F))
    (hS : ∀ a ∈ S, a.deg = d ∧ Rgh (lvl F v) a ∧ (B : F[X]) ∣ a - r) :
    (#S : ℝ) ≤ 2 * (sz d B * ∏ p ∈ (sp v).filter (¬ · ∣ B), (1 - rn p)) + (v : ℝ) ^ κ := by
  set P := (sp (F := F) v).filter (¬ · ∣ B)
  have Sy : Sys B P (sh d) := sys_primes (fun p hp => (mem_sp.1 (mem_filter.1 hp).1).2.1)
    (fun p hp => (mem_filter.1 hp).2) (by simp [sh, res_lt])
  have h := (abs_le.1 (hκ d B (r - X ^ d) v P (sh d) hv (filter_subset _ _) Sy
    (by simp [sh]))).2
  rw [gd_sh] at h
  have h0 : 0 ≤ sz d B * ∏ p ∈ P, (1 - rn p) := mul_nonneg (sz_nonneg _ _)
    (euler_pos fun p hp => (mem_sp.1 (mem_filter.1 hp).1).2.1).le
  have hc : #S ≤ #({u ∈ cls d B (r - X ^ d) | ∀ p ∈ P, u %ₘ (p : F[X]) ∉ sh d p}) := by
    refine card_le_card_of_injOn (fun a : Mon F => (a : F[X]) - X ^ d) (fun a ha => ?_)
      fun a _ b _ h => ext' (sub_left_injective h)
    obtain ⟨hd, hr, hb⟩ := hS a ha
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_ofDeg.2 hd)
    simp only [coe_shift hu, add_sub_cancel_left] at hb ⊢
    refine mem_filter.2 ⟨mem_cls.2 ⟨mem_low.1 hu, by convert hb using 1; ring⟩, fun p hp hm => ?_⟩
    rw [mem_sh, ← coe_shift hu] at hm
    exact absurd (hr p (mem_sp.1 (mem_filter.1 hp).1).2.1 (dvd_iff.2 hm))
      (not_le.2 (N_lt_iff.1 (mem_sp.1 (mem_filter.1 hp).1).1))
  have := Nat.cast_le (α := ℝ).2 hc
  linarith

/-! ### Summing over degrees -/

lemma nlev {y Y : ℕ} (hy : 1 ≤ y) (hyY : y ≤ Y) :
    ((lvl F Y - lvl F y : ℕ) : ℝ) ≤ (1 + 1 / log (qq F)) * (log ((Y : ℝ) / y) + 1) := by
  have hL := log_qq_pos (F := F)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hl : 0 ≤ log ((Y : ℝ) / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
  have hq := qq_pos (F := F)
  have key : ((lvl F Y - lvl F y : ℕ) : ℝ) ≤ log ((Y : ℝ) / y) / log (qq F) + 1 := by
    rcases (lvl_mono (F := F) hyY).eq_or_lt with h | h
    · rw [h, Nat.sub_self, Nat.cast_zero]; positivity
    rw [Nat.cast_sub h.le]
    have h1 := lvl_le_log (F := F) (w := Y) (by omega)
    have h2 : log y ≤ lvl F y * log (qq F) := log_le_lvl y
    have : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    rw [log_div (by positivity) hy0.ne', ← sub_le_iff_le_add, le_div_iff₀ hL]
    linarith
  refine key.trans ?_
  have : 0 ≤ 1 / log (qq F) := by positivity
  rw [div_eq_mul_one_div (log _)]
  nlinarith

lemma iroot_one (y : ℝ) : iroot 1 y = 1 / y := by rw [iroot]; simp [rpow_neg_one]

/-- From a bound in each degree to a bound for the sum. -/
lemma sum_levels {y Y : ℕ} (hy : 1 ≤ y) (S : Finset (Mon F)) {A E : ℝ} (hE : 0 ≤ E)
    (hS : ∀ a ∈ S, y ≤ a.N ∧ a.N < Y)
    (h : ∀ d ∈ Ico (lvl F y) (lvl F Y),
      (#(S.filter fun a => a.deg = d) : ℝ) ≤ (qq F : ℝ) ^ d * A + E) :
    (arith F).rsum S ≤ ((lvl F Y - lvl F y : ℕ) : ℝ) * (A + E * (1 / y)) := by
  have hq := qq_pos (F := F)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  rw [rsum_rn, ← sum_fiberwise_of_maps_to (g := deg) (t := Ico (lvl F y) (lvl F Y))
    fun a ha => mem_Ico.2 ⟨le_N_iff.1 (hS a ha).1, N_lt_iff.1 (hS a ha).2⟩]
  rw [← Nat.card_Ico, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [sum_congr rfl fun a ha => show rn a = 1 / (qq F : ℝ) ^ d by
    rw [rn, (mem_filter.1 ha).2], sum_const, nsmul_eq_mul, mul_one_div,
    div_le_iff₀ (by positivity)]
  refine (h d hd).trans ?_
  have : (y : ℝ) ≤ (qq F : ℝ) ^ d := by exact_mod_cast lvl_le.1 (mem_Ico.1 hd).1
  have : E ≤ E * (1 / y) * (qq F : ℝ) ^ d := by
    rw [mul_assoc]
    refine le_mul_of_one_le_right hE ?_
    rw [one_div_mul_eq_div, one_le_div hy0]; exact this
  linarith

variable (F) in
/-- The constant in Lemma 9(b),(c). -/
def cB : ℝ := (1 + 1 / log (qq F)) * (2 * (log (qq F) / small F) + 1)

lemma cB_pos : 0 < cB F := by
  have := log_qq_pos (F := F); have := small_pos (F := F); unfold cB; positivity

/-- Assembly of a window bound. -/
lemma window_le {v y Y κ : ℕ} (hv : 5 ≤ v) (hy : 1 ≤ y) (hyY : y ≤ Y) (S : Finset (Mon F))
    {θ E C θ' E' : ℝ} (hθ : 0 ≤ θ) (hE : 0 ≤ E) (hC : cB F ≤ C) (hθ' : θ ≤ θ')
    (hE' : cB F * E ≤ E') (hS : ∀ a ∈ S, y ≤ a.N ∧ a.N < Y)
    (h : ∀ d ∈ Ico (lvl F y) (lvl F Y), (#(S.filter fun a => a.deg = d) : ℝ) ≤
      (qq F : ℝ) ^ d * (2 * θ * ∏ p ∈ sp (F := F) v, (1 - rn p)) + E * (v : ℝ) ^ κ) :
    (arith F).rsum S ≤ (log ((Y : ℝ) / y) + 1) *
      (C * θ' / log v + E' * (v : ℝ) ^ κ * iroot 1 y) := by
  have hL := log_qq_pos (F := F)
  have hs := small_pos (F := F)
  have lv := one_le_log hv
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hl : 0 ≤ log ((Y : ℝ) / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
  have h0 := euler_pos (P := sp (F := F) v) fun _ hp => (mem_sp.1 hp).2.1
  have hcB := cB_pos (F := F)
  have hθ0 : 0 ≤ θ' := hθ.trans hθ'
  have hC0 : 0 ≤ C := hcB.le.trans hC
  have hE0 : 0 ≤ E' := le_trans (by positivity) hE'
  rw [iroot_one]
  refine (sum_levels hy S (by positivity) hS h).trans ?_
  set m := 1 + 1 / log (qq F) with hm
  set e := log (qq F) / small F with he
  have hm0 : 0 ≤ m := by positivity
  have he0 : 0 ≤ e := by positivity
  have c1 : m * (2 * e) ≤ cB F := by rw [cB, ← hm, ← he]; nlinarith
  have c2 : m ≤ cB F := by rw [cB, ← hm, ← he]; nlinarith
  calc _ ≤ m * (log ((Y : ℝ) / y) + 1) * (2 * θ * (e / log v) + E * (v : ℝ) ^ κ * (1 / y)) := by
        have := euler_sp (F := F) hv
        have := nlev (F := F) hy hyY
        gcongr
    _ = (log ((Y : ℝ) / y) + 1) * (m * (2 * e) * θ / log v + m * E * (v : ℝ) ^ κ * (1 / y)) := by
        ring
    _ ≤ _ := by
        have : m * (2 * e) ≤ C := c1.trans hC
        have : m * E ≤ E' := le_trans (by gcongr) hE'
        gcongr

/-- Lemma 9(b). -/
lemma sumB {κ v w y Y : ℕ} (hκ : Sieve F κ) {C : ℝ} (hC : cB F ≤ C) (hv : 5 ≤ v) (hvw : v ≤ w)
    (hwy : w ≤ y) (hyY : y ≤ Y) (S : Finset (Mon F))
    (hS : ∀ a ∈ S, (arith F).Rough w a ∧ y ≤ a.N ∧ a.N < Y) :
    (arith F).rsum S ≤ (log ((Y : ℝ) / y) + 1) * (C / log v + C * (v : ℝ) ^ κ * iroot 1 y) := by
  have := window_le (κ := κ) (θ := 1) (E := 1) (E' := C) hv (by omega) hyY S zero_le_one zero_le_one hC
    le_rfl (by rwa [mul_one]) (fun a ha => (hS a ha).2) fun d _ => ?_
  · rwa [mul_one] at this
  have h := sift_class hκ hv d 1 0 (S.filter fun a => a.deg = d) fun a ha =>
    ⟨(mem_filter.1 ha).2, fun p hp hd => (lvl_mono hvw).trans
      (rgh_iff.1 (hS a (mem_filter.1 ha).1).1 p hp hd), one_dvd _⟩
  have hf : (sp (F := F) v).filter (¬ · ∣ (1 : Mon F)) = sp v := filter_true_of_mem fun p hp hd =>
    Prime.not_dvd_one (mem_sp.1 hp).2.1 (dvd_iff.1 hd)
  rw [sz_one, hf] at h
  linarith

/-! ### Classes -/

/-- Prime factors of `V`. -/
def pf (V : Mon F) : Finset (Mon F) := {p ∈ pr (V.deg + 1) | p ∣ V}

lemma mem_pf {V p : Mon F} : p ∈ pf V ↔ p.IsP ∧ p ∣ V := by
  rw [pf, mem_filter, mem_pr]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Nat.lt_succ_of_le (deg_le h.2), h.1⟩, h.2⟩⟩

lemma sum_pf_le (V : Mon F) : ∑ p ∈ pf V, p.deg ≤ V.deg := by
  rw [← deg_prod]
  exact deg_le (dvd_iff.2 (prod_dvd (fun p hp => (mem_pf.1 hp).1)
    fun p hp => dvd_iff.1 (mem_pf.1 hp).2))

/-- Residues prime to `V`. -/
def units (V : Mon F) : Finset F[X] := {r ∈ low V.deg | IsCoprime r (V : F[X])}

lemma card_units (V : Mon F) :
    (#(units V) : ℝ) = (qq F : ℝ) ^ V.deg * ∏ p ∈ pf V, (1 - rn p) := by
  refine Eq.trans ?_ (card_avoid (fun p hp => (mem_pf.1 hp).1) (sum_pf_le V))
  congr 2
  refine filter_congr fun r _ => ⟨fun h p hp hd => ?_, fun h => ?_⟩
  · exact Prime.not_isUnit (mem_pf.1 hp).1 (h.isUnit_of_dvd' hd (dvd_iff.1 (mem_pf.1 hp).2))
  · exact (cop_of fun p hp h1 h2 => h p (mem_pf.2 ⟨hp, h1⟩) h2).symm

lemma euler_cancel (V : Mon F) (v : ℕ) :
    (∏ p ∈ pf V, (1 - rn p)) * ∏ p ∈ (sp v).filter (¬ · ∣ V), (1 - rn p) ≤
      ∏ p ∈ sp (F := F) v, (1 - rn p) := by
  rw [← prod_filter_mul_prod_filter_not (sp v) (· ∣ V)]
  refine mul_le_mul_of_nonneg_right ?_
    (euler_pos fun p hp => (mem_sp.1 (mem_filter.1 hp).1).2.1).le
  have hsub : (sp v).filter (· ∣ V) ⊆ pf V := fun p hp =>
    mem_pf.2 ⟨(mem_sp.1 (mem_filter.1 hp).1).2.1, (mem_filter.1 hp).2⟩
  rw [← prod_sdiff hsub]
  refine mul_le_of_le_one_left (euler_pos fun p hp => (mem_pf.1 (hsub hp)).1).le
    (prod_le_one₀ (fun p hp => ?_) fun p _ => ?_)
  · linarith [rn_le_half (mem_pf.1 (mem_sdiff.1 hp).1).1]
  · linarith [rn_pos p]

/-- Lemma 9(c): elements lying in at most a proportion `θ` of the classes prime to `V`. -/
lemma sumC {κ v w Y : ℕ} (hκ : Sieve F κ) {C θ θ' : ℝ} (hC : cB F ≤ C) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ θ') (V : Mon F) (R : ℕ → Finset F[X]) (hR : ∀ d, R d ⊆ units V)
    (hRc : ∀ d, (#(R d) : ℝ) ≤ θ * #(units V)) (hv : 5 ≤ v) (hvw : v ≤ w) (hwY : w ≤ Y)
    (S : Finset (Mon F))
    (hS : ∀ a ∈ S, (arith F).Rough w a ∧ a ≠ 1 ∧ a.N < Y ∧ (a : F[X]) %ₘ (V : F[X]) ∈ R a.deg) :
    (arith F).rsum S ≤ (log ((Y : ℝ) / w) + 1) *
      (C * θ' / log v + cB F * (qq F : ℝ) ^ V.deg * (v : ℝ) ^ κ * iroot 1 w) := by
  have hq := qq_pos (F := F)
  refine window_le (κ := κ) hv (by omega) hwY S hθ (by positivity) hC hθ' le_rfl
    (fun a ha => ⟨(hS a ha).1.le (hS a ha).2.1, (hS a ha).2.2.1⟩) fun d _ => ?_
  set T := S.filter fun a => a.deg = d
  set e := ∏ p ∈ (sp v).filter (¬ · ∣ V), (1 - rn p)
  have he : 0 ≤ e := (euler_pos fun p hp => (mem_sp.1 (mem_filter.1 hp).1).2.1).le
  have hT : ∀ a ∈ T, (a : F[X]) %ₘ (V : F[X]) ∈ R d := fun a ha => by
    rw [← (mem_filter.1 ha).2]; exact (hS a (mem_filter.1 ha).1).2.2.2
  have h1 : (#T : ℝ) ≤ #(R d) * (2 * (sz d V * e) + (v : ℝ) ^ κ) := by
    rw [card_eq_sum_card_fiberwise (f := fun a : Mon F => (a : F[X]) %ₘ (V : F[X])) hT,
      Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun r hr => sift_class hκ hv d V r _ fun a ha => ?_
    obtain ⟨ha, hr'⟩ := mem_filter.1 ha
    exact ⟨(mem_filter.1 ha).2, fun p hp hd => (lvl_mono hvw).trans
      (rgh_iff.1 (hS a (mem_filter.1 ha).1).1 p hp hd),
      (res_eq (mem_low.1 (mem_filter.1 (hR d hr)).1)).1 hr'⟩
  have h2 : (#(R d) : ℝ) ≤ (qq F : ℝ) ^ V.deg := by
    rw [← Nat.cast_pow, ← card_low (F := F)]
    exact_mod_cast card_le_card ((hR d).trans (filter_subset _ _))
  have h3 : (#(R d) : ℝ) * (sz d V * e) ≤
      (qq F : ℝ) ^ d * (θ * ∏ p ∈ sp (F := F) v, (1 - rn p)) := by
    have := sz_nonneg d V
    calc _ ≤ θ * #(units V) * (sz d V * e) := by gcongr; exact hRc d
      _ = (qq F : ℝ) ^ d * (θ * ((∏ p ∈ pf V, (1 - rn p)) * e)) := by
          rw [card_units, sz]; field_simp
      _ ≤ _ := by gcongr; exact euler_cancel V v
  have h4 : (#(R d) : ℝ) * (v : ℝ) ^ κ ≤ (qq F : ℝ) ^ V.deg * (v : ℝ) ^ κ := by gcongr
  linarith

end

end Polys
