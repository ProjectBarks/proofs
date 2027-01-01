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

public import QuaternionKernel.Mass.Scale

/-!
# Members of the family and the choice of `c`
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real NumberField InfinitePlace Ideal Module

variable {K : Type} [Field K] [NumberField K]

theorem coe_ne {x : 𝓞 K} (hx : x ≠ 0) : (x : K) ≠ 0 := by simpa using hx

theorem coe_cof (A c z : 𝓞 K) : ((cof A c z : 𝓞 K) : K) = A + (c : K) ^ 2 * z := by
  simp [cof]

theorem coe_radicand (A c z : 𝓞 K) :
    ((radicand A c z : 𝓞 K) : K) = z * (A + (c : K) ^ 2 * z) := by
  simp [radicand, cof]

/-- The trace of `t`. -/
noncomputable def trace (A c z : 𝓞 K) : K := 2 + 4 * (c : K) ^ 2 * z / A

/-- A family: a pair `(A, c)` with its box. -/
structure Fam (P : Pls K) where
  A : 𝓞 K
  c : 𝓞 K
  pair : P.Pair A c
  B : Box K
  A_eq : B.A = A
  c_eq : B.c = c

/-- The family attached to a choice of `A` and to `c`. -/
def Pick.fam {P : Pls K} {J : Type} {ok : ℕ → J → 𝓞 K → (InfinitePlace K → Option ℝ) → Prop}
    {dens : ℕ → J → ℝ} {G : Growth} {κ : ℝ} {s T : ℕ} (W : Pick P ok dens G κ s T) {c : 𝓞 K}
    (hc : P.Pair W.A c) : Fam P :=
  ⟨W.A, c, hc, ⟨W.A, c, W.cfg, coe_ne W.A_ne, coe_ne hc.c_ne, W.large, W.real⟩, rfl, rfl⟩

namespace Fam

variable {P : Pls K} (Φ : Fam P)

/-- `h`. -/
def h (z : 𝓞 K) : 𝓞 K := cof Φ.A Φ.c z

/-- `F`. -/
def F (z : 𝓞 K) : 𝓞 K := radicand Φ.A Φ.c z

/-- The trace of `t`. -/
noncomputable def tr (z : 𝓞 K) : K := trace Φ.A Φ.c z

/-- The scale `Nm(A) ∏ exp(e_w R_w/2)`. -/
noncomputable def S : ℝ := nm Φ.B.A * Φ.B.arch

theorem coe_h (z : 𝓞 K) : (Φ.h z : K) = Φ.B.h z := by rw [h, coe_cof, Box.h, Φ.A_eq, Φ.c_eq]

theorem coe_F (z : 𝓞 K) : (Φ.F z : K) = Φ.B.F z := by
  rw [F, coe_radicand, Box.F, Box.h, Φ.A_eq, Φ.c_eq]

theorem tr_eq (z : 𝓞 K) : Φ.tr z = Φ.B.tr z := by rw [tr, trace, Box.tr, Φ.A_eq, Φ.c_eq]

theorem tr_injective : Function.Injective Φ.tr := fun x y hxy => by
  rw [tr_eq, tr_eq] at hxy
  exact RingOfIntegers.coe_injective (Φ.B.tr_injective hxy)

theorem S_pos : 0 < Φ.S := mul_pos (nm_pos Φ.B.A_ne) Φ.B.arch_pos

theorem one_le_c : 1 ≤ nm Φ.B.c := Φ.c_eq ▸ one_le_nm Φ.pair.c_ne

theorem c_pos : 0 < nm Φ.B.c := one_pos.trans_le Φ.one_le_c

/-- `32^d vol Nm(c)² ≥ S`. -/
theorem le_vol : Φ.S ≤ 32 ^ finrank ℚ K * nm Φ.B.c ^ 2 * Φ.B.vol := by
  have h := Φ.B.vol_bounds.1
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

theorem vol_le : Φ.B.vol ≤ Φ.S :=
  (le_mul_of_one_le_right Φ.B.vol_pos.le (one_le_pow₀ Φ.one_le_c)).trans Φ.B.vol_bounds.2

/-- What holds for every point of the coset in the box. -/
structure Mem (z : 𝓞 K) : Prop where
  mem : Φ.B.Mem z
  good : P.Good Φ.A Φ.c z
  lt_z : (absNorm P.q0 : ℝ) < nm (z : K)
  lt_h : 1 < nm (Φ.h z : K)

variable {Φ}

theorem Mem.le_F {z : 𝓞 K} (m : Φ.Mem z) :
    Φ.S ^ 2 ≤ 32 ^ (2 * finrank ℚ K) * nm Φ.B.c ^ 2 * nm (Φ.F z : K) := by
  have h := m.mem.nm_F.1
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  rw [coe_F]; exact h.trans_eq (by ring)

theorem Mem.F_le {z : 𝓞 K} (m : Φ.Mem z) :
    nm (Φ.F z : K) ≤ 100 ^ finrank ℚ K * Φ.S ^ 2 := by
  rw [coe_F]
  exact (le_mul_of_one_le_right (nm_nonneg _) (one_le_pow₀ Φ.one_le_c)).trans m.mem.nm_F.2

theorem Mem.nm_h_le {z : 𝓞 K} (m : Φ.Mem z) :
    nm (Φ.h z : K) ≤ 10 ^ finrank ℚ K * Φ.S := by
  rw [coe_h]; exact m.mem.nm_h.2

theorem Mem.nm_z_le {z : 𝓞 K} (m : Φ.Mem z) :
    nm (z : K) ≤ 10 ^ finrank ℚ K * Φ.S :=
  m.mem.nm_z.2.trans (by gcongr; exact Φ.vol_le)

/-- The factorization `(z) = q₀ [z]` with `1 < Nm [z] ≤ Nm z`. -/
theorem Mem.factor {z : 𝓞 K} (m : Φ.Mem z) :
    ∃ J, span {z} = P.q0 * J ∧ P.Outside J ∧ 1 < absNorm J ∧ (absNorm J : ℝ) ≤ nm (z : K) := by
  obtain ⟨J, hJ, ho⟩ := m.good.factor_z
  have h1 := m.lt_z
  have h2 := one_le_absNorm P.q0_ne_bot
  have hn : nm (z : K) = absNorm P.q0 * absNorm J := by rw [nm_coe, hJ, map_mul, Nat.cast_mul]
  rw [hn] at h1
  refine ⟨J, hJ, ho, ?_, hn ▸ le_mul_of_one_le_left (by positivity) h2⟩
  have : (1 : ℝ) < absNorm J := lt_of_mul_lt_mul_left (by rwa [mul_one]) (by positivity)
  exact_mod_cast this

theorem Mem.F_ne {z : 𝓞 K} (m : Φ.Mem z) : Φ.F z ≠ 0 := fun h =>
  m.mem.F_ne (by rw [← coe_F, h]; simp)

theorem Mem.one_lt_F {z : 𝓞 K} (m : Φ.Mem z) : 1 < nm (Φ.F z : K) := by
  have h1 := (one_le_absNorm P.q0_ne_bot).trans_lt m.lt_z
  rw [coe_F, Box.F, nm_mul, ← coe_h]
  exact one_lt_mul_of_lt_of_le h1 m.lt_h.le

/-- `F` is not a square once `(F)` is squarefree. -/
theorem Mem.not_isSquare {z : 𝓞 K} (m : Φ.Mem z) (hs : SqFree (Φ.F z)) :
    ¬ IsSquare (Φ.F z : K) := by
  refine Pls.not_isSquare_of_sqFree hs fun hu => ?_
  have := m.one_lt_F
  rw [nm_coe, span_singleton_eq_top.2 hu, absNorm_top] at this
  simp at this

/-- The window condition in terms of the trace. -/
theorem Mem.window {z : 𝓞 K} (m : Φ.Mem z) {w : InfinitePlace K} {R : ℝ}
    (hw : Φ.B.cfg w = some R) {τ : ℂ} (hτ : τ ^ 2 - w.embedding (Φ.tr z) * τ + 1 = 0) :
    R ≤ |2 * log ‖τ‖| ∧ |2 * log ‖τ‖| ≤ R + 1 :=
  m.mem.window hw (by rwa [← tr_eq])

theorem Mem.F_neg {z : 𝓞 K} (m : Φ.Mem z) {w : InfinitePlace K} (hw : Φ.B.cfg w = none) :
    embedding_of_isReal (Φ.B.real w hw) (Φ.F z) < 0 := by
  rw [coe_F]; exact m.mem.F_neg hw _

theorem Mem.F_pos {z : 𝓞 K} (m : Φ.Mem z) {w : InfinitePlace K} {R : ℝ}
    (hw : Φ.B.cfg w = some R) (hr : IsReal w) : 0 < embedding_of_isReal hr (Φ.F z) := by
  rw [coe_F]; exact m.mem.F_pos hw hr

end Fam

/-! ### The choice of `c` -/

/-- Conditions on `c` alone. -/
structure Pls.Coeff (P : Pls K) (c : 𝓞 K) : Prop where
  c_ne : c ≠ 0
  c_out : ∀ v ∈ P.Sf, c ∉ v.asIdeal
  c_in : ∀ v ∈ P.outer, c ∈ v.asIdeal ^ depth v

/-- A way to choose `c` for each level, with `Nm(c) ≤ Kc (size l)^e`. -/
structure Levels (P : Pls K) (L : Type) (size : L → ℝ) (fits : L → 𝓞 K → Prop) where
  Kc : ℝ
  e : ℕ
  Kc_pos : 0 < Kc
  size_nonneg : ∀ l, 0 ≤ size l
  choose : ∀ l, ∃ c, P.Coeff c ∧ fits l c ∧ nm (c : K) ≤ Kc * size l ^ e

/-- `c` generates `(lev E M₀)^|Cl(k)|`, where `E` is any fixed extra factor prime to `S_f`. -/
theorem nonempty_levels (P : Pls K) {L : Type} (lev : L → Ideal (𝓞 K))
    (hlev : ∀ l, lev l ≠ ⊥ ∧ ∀ v ∈ P.Sf, ¬ lev l ≤ v.asIdeal) {E : Ideal (𝓞 K)} (hE : E ≠ ⊥)
    (hE' : ∀ v ∈ P.Sf, ¬ E ≤ v.asIdeal) :
    Nonempty (Levels P L (fun l => absNorm (lev l)) fun l c => c ∈ lev l * E) := by
  have h0 := one_le_absNorm (mul_ne_zero hE P.M0_ne_bot)
  refine ⟨⟨(absNorm (E * P.M0) : ℝ) ^ classNumber K, classNumber K, by positivity, fun _ => by positivity,
    fun l => ?_⟩⟩
  obtain ⟨hl, hl'⟩ := hlev l
  obtain ⟨c, hc, hcs⟩ := exists_gen_pow (mul_ne_zero (mul_ne_zero hl hE) P.M0_ne_bot) dvd_rfl
  have hle : lev l * E * P.M0 ∣ span {c} := hcs ▸ dvd_pow_self _ (classNumber_pos K).ne'
  refine ⟨c, ⟨hc, fun v hv hcv => ?_, fun v hv => ?_⟩, ?_, ?_⟩
  · rw [← dvd_span_singleton, hcs] at hcv
    rcases v.prime.dvd_mul.1 (v.prime.dvd_of_dvd_pow hcv) with h | h
    · exact (v.prime.dvd_mul.1 h).elim (fun h => hl' v hv (le_of_dvd h))
        fun h => hE' v hv (le_of_dvd h)
    · exact (P.mem_outer.1 ((ppow_le_iff (s := P.outer) (e := depth)).1 (le_of_dvd h)).1).2 hv
  · exact (mem_ppow (s := P.outer) (e := depth)).1
      (dvd_span_singleton.1 (dvd_of_mul_left_dvd hle)) v hv
  · exact dvd_span_singleton.1 (dvd_of_mul_right_dvd hle)
  · rw [nm_coe, hcs, mul_assoc, map_pow, map_mul, Nat.cast_pow, Nat.cast_mul, mul_pow,
      mul_comm]

end QuaternionKernel.Mass
