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

public import SuperApproximation.Local.Span

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli ball gens)
open Calculus.LieLat (Gen GenMod brSum adSum Spreads Fam)
open scoped NumberField
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! # The system of components over a modulus -/

instance instPrimePF {l : ℕ} (s : l.primeFactors) : Fact s.1.Prime :=
  ⟨Nat.prime_of_mem_primeFactors s.2⟩

/-- The components over the primes dividing `l`. -/
abbrev Idx (𝔤 : LieModel) (l : ℕ) : Type := Σ s : l.primeFactors, Comp s.1 𝔤

variable (𝔤 : LieModel) in
/-- A bound on the number of components over one prime. -/
def r₀ : ℕ := ∑ i, Module.finrank ℚ (𝔤.K i)

variable (𝔤 : LieModel) in
/-- Classes of components. -/
abbrev Cls : Type := Σ i : Fin 𝔤.r, Fin (Module.finrank ℚ (𝔤.K i))

variable {𝔤 : LieModel}

theorem card_cls (𝔤 : LieModel) : Fintype.card (Cls 𝔤) = r₀ 𝔤 := by simp [r₀]

/-- The class of a component: distinct components over one prime have distinct classes. -/
def cls {p : ℕ} [Fact p.Prime] (κ : Comp p 𝔤) : Cls 𝔤 :=
  ⟨κ.i, Fin.castLE (kdec p (𝔤.K κ.i)).n_le κ.k⟩

theorem cls_inj {p : ℕ} [Fact p.Prime] : Function.Injective (cls (𝔤 := 𝔤) (p := p)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Fin.castLE_injective _ (eq_of_heq h)
  rfl

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- The setting for large exponents over the modulus `l`. -/
structure Cfg (M : Model q₀ d Ω) where
  l : ℕ
  hl : l ∈ moduli q₀
  /-- The uniform loss. -/
  c : ℕ
  /-- The number of units. -/
  T : ℕ
  /-- The base depth in units. -/
  na : ℕ
  good : ∀ (p : ℕ) [Fact p.Prime], Good M.𝔤 c p
  hT : 0 < T
  hna : 0 < na
  big : ∀ p ∈ l.primeFactors, c + 16 ≤ l.factorization p / T

namespace Cfg
variable {M : Model q₀ d Ω} (X : Cfg M)

abbrev I : Type := Idx M.𝔤 X.l

variable {X}

/-- The prime of a component. -/
abbrev pr (i : X.I) : ℕ := i.1.1
/-- The component. -/
abbrev cp (i : X.I) : Comp (pr i) M.𝔤 := i.2

variable (X)

/-- The unit at `p`. -/
def unit (p : ℕ) : ℕ := X.l.factorization p / X.T
/-- The modulus of the base subgroup. -/
def mod (k : ℕ) : ℕ := Shared.ppow X.l fun m => k * (m / X.T) + X.c

variable {X}

/-- The unit. -/
def t (i : X.I) : ℕ := X.unit (pr i)
/-- The depth `k` units. -/
def dp (k : ℕ) (i : X.I) : ℤ := (k * t i : ℕ)
/-- The final depth. -/
def mf (i : X.I) : ℕ := X.l.factorization (pr i)
/-- The weight of one unit. -/
def u (i : X.I) : ℝ := t i * log (pr i)
/-- The weight of a set of components. -/
def wt (C : Finset X.I) : ℝ := ∑ i ∈ C, u i

theorem ndvd (i : X.I) : ¬ pr i ∣ q₀ := (Shared.prime_of_mem_pf X.hl i.1.2).2
theorem gd (i : X.I) : Good M.𝔤 X.c (pr i) := X.good _
theorem t_ge (i : X.I) : X.c + 16 ≤ t i := X.big _ i.1.2
theorem t_mul_le (i : X.I) : X.T * t i ≤ mf i := Nat.mul_div_le _ _
theorem mf_le (i : X.I) : mf i ≤ 2 * X.T * t i := by
  have h1 : mf i < X.T * (t i + 1) := Nat.lt_mul_div_succ _ X.hT
  have h3 := t_ge i
  have : X.T * (t i + 1) ≤ X.T * (2 * t i) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem dp_nonneg (k : ℕ) (i : X.I) : 0 ≤ dp k i := Int.natCast_nonneg _
theorem dp_def (k : ℕ) (i : X.I) : dp k i = k * t i := by simp [dp]
theorem dp_add (k k' : ℕ) (i : X.I) : dp (k + k') i = dp k i + dp k' i := by simp [dp, add_mul]
theorem dp_mono {k k' : ℕ} (h : k ≤ k') (i : X.I) : dp k i ≤ dp k' i := by
  unfold dp; exact_mod_cast Nat.mul_le_mul_right _ h
theorem dp_mul (k k' : ℕ) (i : X.I) : dp (k * k') i = k * dp k' i := by simp [dp, mul_assoc]
theorem c_le_dp {k : ℕ} (hk : 1 ≤ k) (i : X.I) : (X.c + 16 : ℤ) ≤ dp k i :=
  le_trans (by simp only [dp, one_mul]; exact_mod_cast t_ge i) (dp_mono hk i)
theorem dp_le_mf {k : ℕ} (hk : k ≤ X.T) (i : X.I) : dp k i ≤ mf i := by
  unfold dp; exact_mod_cast (Nat.mul_le_mul_right _ hk).trans (t_mul_le i)
theorem mf_le_dp {k : ℕ} (hk : 2 * X.T ≤ k) (i : X.I) : (mf i : ℤ) ≤ dp k i :=
  le_trans (by unfold dp; exact_mod_cast mf_le i) (dp_mono hk i)

/-! ### Weights -/

theorem u_nonneg (i : X.I) : 0 ≤ u i := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
theorem wt_nonneg (C : Finset X.I) : 0 ≤ wt C := sum_nonneg fun i _ => u_nonneg i
theorem wt_mono {C C' : Finset X.I} (h : C ⊆ C') : wt C ≤ wt C' :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => u_nonneg i
@[simp] theorem wt_empty : wt (∅ : Finset X.I) = 0 := sum_empty
theorem wt_union {C C' : Finset X.I} (h : Disjoint C C') : wt (C ∪ C') = wt C + wt C' :=
  sum_union h
theorem wt_sdiff {C C' : Finset X.I} (h : C' ⊆ C) : wt (C \ C') = wt C - wt C' := by
  rw [wt, sum_sdiff_eq_sub h]; rfl
theorem wt_filter_add (C : Finset X.I) (P : X.I → Prop) [DecidablePred P] :
    wt (C.filter P) + wt (C.filter fun i => ¬ P i) = wt C := sum_filter_add_sum_filter_not _ _ _

/-- At most one component over each prime. -/
def Thin (C : Finset X.I) : Prop := ∀ i ∈ C, ∀ j ∈ C, pr i = pr j → i = j

theorem Thin.mono {C C' : Finset X.I} (h : Thin C) (h' : C' ⊆ C) : Thin C' :=
  fun i hi j hj => h i (h' hi) j (h' hj)

theorem thin_cls (C : Finset X.I) (r : Cls M.𝔤) : Thin (C.filter fun i => cls (cp i) = r) := by
  rintro ⟨s, κ⟩ hi ⟨s', κ'⟩ hj h
  obtain rfl : s = s' := Subtype.ext h
  obtain rfl : κ = κ' := cls_inj ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
  rfl

theorem wt_cls (C : Finset X.I) : ∑ r, wt (C.filter fun i => cls (cp i) = r) = wt C :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

variable (X) in
theorem log_ppow (f : ℕ → ℕ) : log (Shared.ppow X.l f) =
    ∑ p ∈ X.l.primeFactors, (f (X.l.factorization p) : ℝ) * log p := by
  rw [Shared.ppow, Nat.cast_prod, Real.log_prod fun p hp => by
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  simp [Real.log_pow]

theorem log_prod_thin {C : Finset X.I} (hC : Thin C) (k : X.I → ℕ) :
    log (∏ i ∈ C, pr i ^ k i : ℕ) = ∑ i ∈ C, (k i : ℝ) * log (pr i) := by
  rw [Nat.cast_prod, Real.log_prod fun i _ => by
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors i.1.2).ne_zero]
  simp [Real.log_pow]

theorem sum_thin_le {C : Finset X.I} (hC : Thin C) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ i ∈ C, f (pr i) ≤ ∑ p ∈ X.l.primeFactors, f p := by
  rw [← sum_image (f := f) (g := pr) fun i hi j hj h => hC i hi j hj h]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp; exact i.1.2) fun p _ _ => hf p

theorem wt_thin_le {C : Finset X.I} (hC : Thin C) : X.T * wt C ≤ log X.l := by
  rw [wt, mul_sum, Shared.log_eq_sum]
  refine (sum_thin_le hC (fun p => X.T * (X.unit p * log p)) fun p =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg p))).trans (sum_le_sum fun p _ => ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le _ _)
    (Real.log_natCast_nonneg p)

theorem wt_le (C : Finset X.I) : X.T * wt C ≤ r₀ M.𝔤 * log X.l := by
  rw [← wt_cls C, mul_sum]
  refine (sum_le_sum fun r _ => wt_thin_le (thin_cls C r)).trans ?_
  simp [r₀]

/-! ### Moduli -/

variable (X) in
theorem mod_mem (k : ℕ) : X.mod k ∈ moduli q₀ :=
  prod_mem_moduli _ _ fun _ hp => Shared.prime_of_mem_pf X.hl hp

variable (X) in
theorem ppow_mem (f : ℕ → ℕ) : Shared.ppow X.l f ∈ moduli q₀ :=
  prod_mem_moduli _ _ fun _ hp => Shared.prime_of_mem_pf X.hl hp

theorem dvd_ppow (f : ℕ → ℕ) (i : X.I) : pr i ^ f (mf i) ∣ Shared.ppow X.l f :=
  dvd_prod_of_mem (fun p => p ^ f (X.l.factorization p)) i.1.2

theorem dpG_of_mod {k : ℕ} {g : gen Ω} (hg : g ∈ M.ker (X.mod k)) (i : X.I) :
    DpG (pr i) M (dp k i + X.c) g := by
  have := mem_ker_of_dvd (p := pr i) (X.mod_mem k) (dvd_ppow _ i) hg (ndvd i)
  exact_mod_cast this

theorem sixteen_le (i : X.I) : (16 : ℤ) ≤ dp X.na i := by
  have := c_le_dp (X := X) X.hna i; omega

theorem dpG16 {g : gen Ω} (hg : g ∈ M.ker (X.mod X.na)) (i : X.I) : DpG (pr i) M 16 g :=
  (dpG_of_mod hg i).mono (by have := sixteen_le i; omega)

/-- The logarithm on a component. -/
def lg (i : X.I) (g : gen Ω) : PMat (pr i) M.𝔤.D := (cp i).e * lgP (pr i) M g

theorem lg_mem_of {i : X.I} {s : ℤ} (hs : 2 ≤ s) {g : gen Ω} (hg : DpG (pr i) M 16 g)
    (hk : DpG (pr i) M (s + X.c) g) : lg i g ∈ (cp i).lat.F s :=
  (gd i).proj' _ (lgP_mem (ndvd i) hg) (dp_lgP (by omega) hk)

theorem lg_mem_mod {k : ℕ} {g : gen Ω} (hg : g ∈ M.ker (X.mod X.na)) (hk : g ∈ M.ker (X.mod k))
    (i : X.I) : lg i g ∈ (cp i).lat.F (dp k i) := by
  have h1 := dpG_of_mod hg i
  have h2 := sixteen_le i
  rcases le_total (dp k i) (dp X.na i) with h | h
  · exact LieLat.F_le (lg_mem_of (by omega) (dpG16 hg i) h1) h
  · exact lg_mem_of (by omega) (dpG16 hg i) (dpG_of_mod hk i)

theorem lg_mem' {g : gen Ω} (hg : g ∈ M.ker (X.mod X.na)) (i : X.I) :
    lg i g ∈ (cp i).lat.F (dp X.na i) := lg_mem_mod hg hg i

variable (X) in
/-- The system of components. -/
abbrev S : Sys (gen Ω) X.I where
  p := pr
  d := M.𝔤.D
  lat i := (cp i).lat
  H := M.ker (X.mod X.na)
  a := dp X.na
  m i := mf i
  lg := lg
  base := sixteen_le
  lg_mem i _ hg := lg_mem' hg i
  lg_mul i g hg h hh := by
    have h2 : ∀ {g}, g ∈ M.ker (X.mod X.na) → Dp 2 (lg i g) := fun hg =>
      (Comp.F_dp (lg_mem' hg i)).mono (by have := sixteen_le i; omega)
    have h3 := h2 (mul_mem hg hh)
    unfold lg at h3 ⊢
    rw [lgP_mul (dpG16 hg i).two (dpG16 hh i).two] at h3 ⊢
    exact (lmul_cut (cp i).e_mul_e (dp_lgP le_rfl (dpG16 hg i).two)
      (dp_lgP le_rfl (dpG16 hh i).two) (h2 hg) (h2 hh) h3
      ((cp i).commV (lgP_mem (ndvd i) (dpG16 hg i)))
      ((cp i).commV (lgP_mem (ndvd i) (dpG16 hh i)))).symm

variable {g h : gen Ω}

theorem conj_mem (g : gen Ω) (hh : h ∈ X.S.H) : g * h * g⁻¹ ∈ X.S.H :=
  (Expansion.mker_normal M (X.mod_mem X.na)).conj_mem h hh g

theorem lg_conj (g : gen Ω) (hh : h ∈ X.S.H) (i : X.I) :
    lg i (g * h * g⁻¹) = apq (pr i) M.𝔤 (gP (pr i) M g) (lg i h) := by
  rw [lg, lgP_conj (ndvd i) (dpG16 hh i), (cp i).proj_apq (gP_mem_Env g)
    (lgP_mem (ndvd i) (dpG16 hh i))]; rfl

theorem conj_F (g : gen Ω) (i : X.I) {s : ℤ} {Y : PMat (pr i) M.𝔤.D} (hY : Y ∈ (cp i).lat.F s) :
    apq (pr i) M.𝔤 (gP (pr i) M g) Y ∈ (cp i).lat.F s := by
  refine Comp.mem_F.2 ⟨(cp i).apq_mem_V (gP_mem_Env g) (Comp.F_V hY), ?_⟩
  rw [apq_gP g (Comp.F_Vq hY)]
  exact ((dp_gP (ndvd i) g).mul (Comp.F_dp hY)).mul' (dp_gP (ndvd i) _) (by omega)

theorem lg_conj_F (g : gen Ω) (hh : h ∈ X.S.H) {i : X.I} {s : ℤ} (hs : lg i h ∈ (cp i).lat.F s) :
    lg i (g * h * g⁻¹) ∈ (cp i).lat.F s := lg_conj g hh i ▸ conj_F g i hs

theorem conj_mem_deep {C : Set X.I} {s : X.I → ℤ} (g : gen Ω) (hh : h ∈ X.S.deep C s) :
    g * h * g⁻¹ ∈ X.S.deep C s := ⟨conj_mem g hh.1, fun i hi => lg_conj_F g hh.1 (hh.2 i hi)⟩

theorem lg_pow (hh : h ∈ X.S.H) (n : ℕ) (i : X.I) : lg i (h ^ n) = (n : ℚ_[pr i]) • lg i h := by
  rw [lg, lgP_pow (dpG16 hh i).two, mul_smul_comm]; rfl

/-- `Fills` on a finset, with all elements in `H`. -/
def Fl (A : Set (gen Ω)) (B : ℕ) (C : Finset X.I) (s e : X.I → ℤ) : Prop :=
  X.S.Fills (ball A B ∩ X.S.H) C s e

theorem Fl.mono {A : Set (gen Ω)} {B B' : ℕ} {C C' : Finset X.I} {s e s' e' : X.I → ℤ}
    (h : Fl A B C s e) (hB : B ≤ B') (hC : C' ⊆ C) (hs : ∀ i ∈ C', s i ≤ s' i)
    (he : ∀ i ∈ C', e' i ≤ e i) (hse : ∀ i ∈ C', s' i ≤ e i) : Fl A B' C' s' e' :=
  Sys.Fills.mono h (fun _ hy => ⟨ball_le hy.1 hB, hy.2⟩) (coe_subset.2 hC) hs he hse

theorem Fl.of {A Y : Set (gen Ω)} {B : ℕ} {C : Finset X.I} {s e : X.I → ℤ}
    (h : X.S.Fills Y C s e) (hY : Y ⊆ ball A B) : Fl A B C s e := fun t ht =>
  let ⟨y, hy, hyH, h'⟩ := h t ht; ⟨y, ⟨hY hy, hyH⟩, hyH, h'⟩

end Cfg

end

end Calculus.Ad
