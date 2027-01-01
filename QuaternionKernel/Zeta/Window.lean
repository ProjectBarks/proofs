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

public import QuaternionKernel.Zeta.Nodes

/-!
# Choice of the window and the lower bound for the residue
-/

@[expose] public section

set_option autoImplicit false
set_option linter.all false

namespace QuaternionKernel.Zeta

open NumberField Module Finset Ideal Real Filter

variable {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- The total additive error. -/
noncomputable def errC (g : Gen k L) (W : ℝ) : ℝ := inertC k W + finrank ℚ k + log (nm (2 * g.ω))

/-- The upper exponent of the window. -/
noncomputable def topE (k : Type*) [Field k] [NumberField k] (m : ℕ) : ℕ :=
  4 * (finrank ℚ k + 1) * (100 * m)

theorem log_two_pow (m : ℕ) : log ((2 : ℝ) ^ m) = m * log 2 := log_pow _ _

/-- Some set of primes of `L` below `2 ^ topE k m` carries mass at least `10 m log 2`. -/
theorem Gen.exists_mass (g : Gen k L) {W : ℝ} (hW0 : 0 ≤ W) (hW : ∀ v, ab v g.ω ≤ W) {m : ℕ}
    (hm : 1 ≤ m) (hR : inertR k W ≤ 2 ^ m) (hC : errC g W + 2 * finrank ℚ k ≤ m)
    (hM : ∀ x : ℝ, 2 ^ m ≤ x → 9 / 10 * log x ≤ mass k (primes k x)) :
    ∃ Sp : Finset (Ideal (𝓞 L)), (∀ Q ∈ Sp, Prime Q ∧ N Q ≤ 2 ^ topE k m) ∧
      10 * (m * log 2) ≤ mass L Sp := by
  classical
  have hl2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hl2' : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hpow : ∀ j, m ≤ j → (2 : ℝ) ^ m ≤ 2 ^ j := fun j hj => pow_le_pow_right₀ one_le_two hj
  have hab : 100 * m ≤ topE k m := Nat.le_mul_of_pos_left _ (by omega)
  have hC0 : 0 ≤ inertC k W := by
    have := one_le_nodeV (k := k) hW0
    have : 0 ≤ log (2 * nodeV k W) := log_nonneg (by linarith)
    unfold inertC detC; positivity
  have hnm : 0 ≤ log (nm (2 * g.ω)) := log_nonneg (one_le_nm g.two_mul_ne)
  unfold errC at hC
  by_cases hex : ∃ q ∈ primes k (2 ^ topE k m), g.Inert q ∧ (2 : ℝ) ^ (100 * m) < N q
  · obtain ⟨q₀, hq₀, hi, hlt⟩ := hex
    obtain ⟨hp₀, hle₀⟩ := mem_primes.1 hq₀
    have hge := (hpow (100 * m) (by omega)).trans hlt.le
    have hP : ∀ q ∈ primes k (N q₀), Prime q := fun q hq => (mem_primes.1 hq).1
    obtain ⟨Sp, hSp, hsum⟩ := g.exists_split _ hP
    refine ⟨Sp, fun Q hQ => ?_, ?_⟩
    · obtain ⟨h1, q, hq, -, e⟩ := hSp Q hQ
      exact ⟨h1, e ▸ (mem_primes.1 hq).2.trans hle₀⟩
    have h1 := hM _ hge
    have h2 := g.inert_le hW0 hW hp₀ hi (hR.trans hge) ((primes k (N q₀)).filter g.Inert)
      fun q hq => by
        obtain ⟨hq, hi'⟩ := mem_filter.1 hq
        exact ⟨hP q hq, Nat.cast_le.1 (mem_primes.1 hq).2, hi'⟩
    have h3 := log_le_log (by positivity) hlt.le
    rw [log_two_pow] at h3
    push_cast at h3
    change _ ≤ 13 / 20 * log (N q₀) + _ at h2
    nlinarith
  · push Not at hex
    obtain ⟨Sp, hSp, hsum⟩ := g.exists_split (primes k (2 ^ topE k m))
      fun q hq => (mem_primes.1 hq).1
    refine ⟨Sp, fun Q hQ => ?_, ?_⟩
    · obtain ⟨h1, q, hq, -, e⟩ := hSp Q hQ
      exact ⟨h1, e ▸ (mem_primes.1 hq).2⟩
    have h1 := hM _ (hpow (topE k m) (by omega))
    have h2 := mass_le (P := (primes k (2 ^ topE k m)).filter g.Inert)
      (one_le_pow₀ one_le_two (n := 100 * m)) fun q hq => by
        obtain ⟨hq, hi'⟩ := mem_filter.1 hq
        exact ⟨(mem_primes.1 hq).1, hex q hq hi'⟩
    rw [log_two_pow] at h1 h2
    have hb : (topE k m : ℝ) = 4 * (finrank ℚ k + 1) * (100 * m) := by
      rw [topE]; push_cast; ring
    rw [hb] at h1
    push_cast at h2
    have h3 : 0 ≤ (finrank ℚ k : ℝ) * (m * log 2) := by positivity
    nlinarith

theorem cntC_pos (n : ℕ) : 0 < cntC n := by unfold cntC multB; positivity

/-- The constant in the lower bound for the residue. -/
noncomputable def resC (k : Type*) [Field k] [NumberField k] : ℝ :=
  9 / ((topE k 1 + 1) * topE k 1 * cntC (finrank ℚ k * 2))

theorem topE_eq (m : ℕ) : (topE k m : ℝ) = topE k 1 * m := by
  rw [topE, topE]; push_cast; ring

theorem topE_pos : (0 : ℝ) < topE k 1 := by rw [topE]; positivity

theorem resC_pos : 0 < resC k := by
  have := cntC_pos (finrank ℚ k * 2); have := topE_pos (k := k); unfold resC; positivity

theorem residue_ge' (g : Gen k L) {W : ℝ} (hW0 : 0 ≤ W) (hW : ∀ v, ab v g.ω ≤ W) {m : ℕ}
    (hm : 1 ≤ m) (hthr : thr (finrank ℚ L) (dsc L) ≤ 2 ^ m) (hR : inertR k W ≤ 2 ^ m)
    (hC : errC g W + 2 * finrank ℚ k ≤ m)
    (hM : ∀ x : ℝ, 2 ^ m ≤ x → 9 / 10 * log x ≤ mass k (primes k x)) :
    resC k / m ≤ dedekindZeta_residue L := by
  obtain ⟨Sp, hSp, hmass⟩ := g.exists_mass hW0 hW hm hR hC hM
  have hl2 : 0 < log 2 := log_pos one_lt_two
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hml : 0 < m * log 2 := by positivity
  have h := residue_ge Sp hthr (one_le_pow₀ one_le_two) (topE k m) hSp
    (by rw [log_two_pow]; linarith)
  rw [log_two_pow, topE_eq, g.finrank_eq'] at h
  have hc := cntC_pos (finrank ℚ k * 2)
  have ht := topE_pos (k := k)
  rw [resC, div_div, div_le_iff₀ (by positivity)]
  generalize (topE k 1 : ℝ) = t at *
  generalize cntC (finrank ℚ k * 2) = c at *
  generalize dedekindZeta_residue L = κ at *
  refine le_of_mul_le_mul_right ?_ hml
  calc 9 * (m * log 2) ≤ mass L Sp - m * log 2 := by linarith
    _ ≤ _ := h
    _ = _ := by ring

/-! ### Uniform choice of `m` -/

/-- `f D` is at most `C D ^ e`. -/
def PolyB (f : ℝ → ℝ) : Prop := ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ ∀ D, 1 ≤ D → 0 ≤ f D ∧ f D ≤ C * D ^ e

theorem PolyB.const {c : ℝ} (hc : 0 ≤ c) : PolyB fun _ => c :=
  ⟨c + 1, 0, by linarith, fun D _ => ⟨hc, by simp⟩⟩

theorem PolyB.id : PolyB fun D => D := ⟨1, 1, le_rfl, fun D hD => ⟨by linarith, by simp⟩⟩

theorem PolyB.add {f g : ℝ → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB fun D => f D + g D := by
  obtain ⟨C, e, hC, hf⟩ := hf
  obtain ⟨C', e', hC', hg⟩ := hg
  refine ⟨C + C', e + e', by linarith, fun D hD => ⟨add_nonneg (hf D hD).1 (hg D hD).1, ?_⟩⟩
  rw [add_mul]
  exact add_le_add ((hf D hD).2.trans (by gcongr; omega)) ((hg D hD).2.trans (by gcongr; omega))

theorem PolyB.mul {f g : ℝ → ℝ} (hf : PolyB f) (hg : PolyB g) : PolyB fun D => f D * g D := by
  obtain ⟨C, e, hC, hf⟩ := hf
  obtain ⟨C', e', hC', hg⟩ := hg
  refine ⟨C * C', e + e', one_le_mul_of_one_le_of_one_le hC hC', fun D hD =>
    ⟨mul_nonneg (hf D hD).1 (hg D hD).1, ?_⟩⟩
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hf D hD).2 (hg D hD).2 (hg D hD).1 (by positivity)

theorem PolyB.pow {f : ℝ → ℝ} (hf : PolyB f) (j : ℕ) : PolyB fun D => f D ^ j := by
  obtain ⟨C, e, hC, hf⟩ := hf
  refine ⟨C ^ j, e * j, one_le_pow₀ hC, fun D hD => ⟨pow_nonneg (hf D hD).1 _, ?_⟩⟩
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (hf D hD).1 (hf D hD).2 _

theorem PolyB.mono {f : ℝ → ℝ} (hf : PolyB f) (m₀ : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D, 3 ≤ D → ∃ m : ℕ, m₀ ≤ m ∧ 1 ≤ m ∧ (m : ℝ) ≤ A * log D ∧
      f D ≤ 2 ^ m ∧ log (f D) ≤ m := by
  obtain ⟨C, e, hC, hf⟩ := hf
  have hl2 : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hlC := log_nonneg hC
  refine ⟨m₀ + 2 * log C + 2 * e + 3, by positivity, fun D hD => ?_⟩
  have hlD : 1 ≤ log D := by
    rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = log C + e * log D := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hft : log (C * D ^ e) = t := by
    rw [log_mul (by positivity) (by positivity), log_pow, ht]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = m₀ + ⌈2 * t⌉₊ + 1 := ⟨_, rfl⟩
  have hm1 : (m₀ : ℝ) + 2 * t + 1 ≤ m := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (2 * t)]
  have hm2 : (m : ℝ) ≤ m₀ + 2 * t + 2 := by
    rw [hm]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * t by positivity)]
  have hm00 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  obtain ⟨f0, f1⟩ := hf D (by linarith)
  refine ⟨m, by omega, by omega, ?_, f1.trans ?_, ?_⟩
  · rw [ht] at hm2
    nlinarith
  · rw [← log_le_log_iff (by positivity) (by positivity), hft, log_two_pow]
    nlinarith
  · rcases f0.eq_or_lt with h | h
    · rw [← h, log_zero]; positivity
    · have := log_le_log h f1; linarith

/-- The size bound for the generator. -/
noncomputable def genW (n : ℕ) (D : ℝ) : ℝ := 2 * primB n D

theorem genW_nonneg (n : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ genW n D := by
  unfold genW primB; positivity

theorem thr_mono (n : ℕ) {D D' : ℝ} (hD : 0 ≤ D) (h : D ≤ D') : thr n D ≤ thr n D' := by
  have hD' := hD.trans h
  unfold thr primB; gcongr

variable (k) in
/-- The exponential of the additive errors. -/
noncomputable def errE (D : ℝ) : ℝ :=
  (2 * nodeV k (genW (finrank ℚ k * 2) D)) ^ (finrank ℚ k * 2) *
    (2 * genW (finrank ℚ k * 2) D) ^ (finrank ℚ k * 2) *
    exp (detC (finrank ℚ k) (finrank ℚ k * 2) + 3 * finrank ℚ k)

theorem polyB_genW (n : ℕ) : PolyB (genW n) :=
  (PolyB.const zero_le_two).mul ((PolyB.const (by positivity)).mul PolyB.id)

theorem polyB_nodeV (n : ℕ) : PolyB fun D => nodeV k (genW n D) :=
  (PolyB.const (add_nonneg coB_nonneg zero_le_one)).mul
    ((polyB_genW n).add (PolyB.const zero_le_one))

theorem polyB_thr (n : ℕ) : PolyB (thr n) :=
  ((PolyB.const (by positivity)).mul PolyB.id).mul
    (((PolyB.const (by norm_num)).mul ((PolyB.const (Nat.cast_nonneg n)).mul
      (((PolyB.const (by positivity)).mul PolyB.id).pow n))).pow n)

theorem polyB_inertR : PolyB fun D => inertR k (genW (finrank ℚ k * 2) D) :=
  (PolyB.const (by positivity)).add
    (((PolyB.const (by norm_num)).mul (polyB_nodeV _)).pow _)

theorem polyB_errE : PolyB (errE k) :=
  ((((PolyB.const zero_le_two).mul (polyB_nodeV _)).pow _).mul
    (((PolyB.const zero_le_two).mul (polyB_genW _)).pow _)).mul (PolyB.const (exp_pos _).le)

theorem errC_le (g : Gen k L) {D : ℝ} (hD : 1 ≤ D)
    (hW : ∀ v, ab v g.ω ≤ genW (finrank ℚ L) D) :
    errC g (genW (finrank ℚ L) D) + 2 * finrank ℚ k ≤ log (errE k D) := by
  have hW0 := genW_nonneg (finrank ℚ L) (D := D) (by linarith)
  have hnm : nm (2 * g.ω) ≤ (2 * genW (finrank ℚ L) D) ^ finrank ℚ L := nm_le_pow fun v => by
    rw [ab_mul, show (2 : 𝓞 L) = ((2 : ℕ) : 𝓞 L) by simp, ab_natCast]
    push_cast; linarith [hW v]
  have hlog := log_le_log (one_pos.trans_le (one_le_nm g.two_mul_ne)) hnm
  rw [g.finrank_eq'] at hlog hW0 ⊢
  unfold errE errC inertC
  set n := finrank ℚ k * 2
  have hV := one_le_nodeV (k := k) hW0
  have hW1 : 0 < genW n D := by unfold genW primB; positivity
  have e1 := log_mul (x := (2 * nodeV k (genW n D)) ^ n * (2 * genW n D) ^ n)
    (y := exp (detC (finrank ℚ k) n + 3 * finrank ℚ k)) (by positivity) (exp_pos _).ne'
  have e2 := log_mul (x := (2 * nodeV k (genW n D)) ^ n) (y := (2 * genW n D) ^ n)
    (by positivity) (by positivity)
  have e3 : log ((2 * nodeV k (genW n D)) ^ n) = n * log (2 * nodeV k (genW n D)) := log_pow _ _
  rw [e1, e2, e3, log_exp]
  linarith

variable (k) in
/-- A polynomial majorant for all thresholds. -/
noncomputable def major (D : ℝ) : ℝ :=
  thr (finrank ℚ k * 2) D + inertR k (genW (finrank ℚ k * 2) D) + errE k D

theorem polyB_major : PolyB (major k) :=
  ((polyB_thr _).add polyB_inertR).add polyB_errE

theorem major_spec (g : Gen k L) {D : ℝ} (hD : dsc L ≤ D)
    (hW : ∀ v, ab v g.ω ≤ genW (finrank ℚ L) (dsc L)) {m : ℕ}
    (h1 : major k D ≤ 2 ^ m) (h2 : log (major k D) ≤ m) :
    (∀ v, ab v g.ω ≤ genW (finrank ℚ L) D) ∧ thr (finrank ℚ L) (dsc L) ≤ 2 ^ m ∧
      inertR k (genW (finrank ℚ L) D) ≤ 2 ^ m ∧
      errC g (genW (finrank ℚ L) D) + 2 * finrank ℚ k ≤ m := by
  have hD0 : 1 ≤ dsc L := one_le_dsc
  have hD1 : 1 ≤ D := hD0.trans hD
  have hW' : ∀ v, ab v g.ω ≤ genW (finrank ℚ L) D := fun v => (hW v).trans (by
    unfold genW primB; gcongr)
  have hC := errC_le g hD1 hW'
  refine ⟨hW', ?_⟩
  rw [g.finrank_eq'] at hC ⊢
  obtain ⟨C1, e1, -, f1⟩ := polyB_thr (finrank ℚ k * 2)
  obtain ⟨C2, e2, -, f2⟩ := polyB_inertR (k := k)
  obtain ⟨C3, e3, -, f3⟩ := polyB_errE (k := k)
  have a1 := (f1 D hD1).1
  have a2 := (f2 D hD1).1
  have a3 : 0 < errE k D := by
    have := one_le_nodeV (k := k) (genW_nonneg (finrank ℚ k * 2) (D := D) (by linarith))
    have : 0 < genW (finrank ℚ k * 2) D := by unfold genW primB; positivity
    unfold errE; positivity
  unfold major at h1 h2
  refine ⟨(thr_mono _ (by linarith) hD).trans (by linarith), by linarith,
    hC.trans ((log_le_log a3 (by linarith)).trans h2)⟩

end QuaternionKernel.Zeta
