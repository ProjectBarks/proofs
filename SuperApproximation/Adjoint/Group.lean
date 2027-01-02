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

public import SuperApproximation.Calculus.Summer
public import SuperApproximation.Bounded.ModelKernels
public import SuperApproximation.Adjoint.PadicAlgebra
public import SuperApproximation.Escape.Rigid

/-!
# The group of the adjoint model over `ℚ_p`
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli pow_mem_moduli
  mem_moduli_of_dvd mul_mem_moduli den_one_iff num_cast sint_of_den)
open Expansion (sint coprime_den num_eq dvdS_iff sA sqm sqm_sA mem_mker_dv mker_fin mker_normal
  mker_anti dv_smat_iff dv_iff_dvdS)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Divisibility -/

section Div
variable {q₀ p D : ℕ} [hp : Fact p.Prime]

theorem coprime_p (hq : ¬ p ∣ q₀) : p.Coprime q₀ := hp.out.coprime_iff_not_dvd.2 hq

theorem ds_sint (hq : ¬ p ∣ q₀) {x : ℚ} (hx : InSInt q₀ x) : Ds 0 (x : ℚ_[p]) := by
  have hden : ‖(x.den : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 (coprime_den hx (coprime_p hq)).symm
  have := congrArg (fun r : ℚ => ‖(r : ℚ_[p])‖) (num_eq x)
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, norm_mul, hden, mul_one] at this
  simpa [Ds, ← this] using Padic.norm_int_le_one (p := p) x.num

theorem ds_pow (n : ℕ) : Ds n ((p : ℚ_[p]) ^ n) := by simpa using Ds.zpow (p := p) n

/-- Divisibility of an `S`-integer by `p^n` is depth `n`. -/
theorem dvdS_iff_ds (hq : ¬ p ∣ q₀) {x : ℚ} (hx : InSInt q₀ x) (n : ℕ) :
    DvdS q₀ (p ^ n) x ↔ Ds n (x : ℚ_[p]) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := (ds_pow (p := p) n).mul (ds_sint hq hy)
    simpa using this
  · intro h
    have hc : (p ^ n).Coprime q₀ := (coprime_p hq).pow_left n
    have hden := coprime_den hx hc
    have hnum : (x.num : ℚ_[p]) = x * x.den := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) (num_eq x)
    have h1 : (p ^ n : ℤ) ∣ x.num := (Ds.int_iff n _).1 (by
      rw [hnum]; simpa using h.mul (Ds.nat x.den))
    refine (dvdS_iff hc (pow_pos hp.out.pos n) ⟨x, hx⟩).2 ?_
    refine (Expansion.ratMod_eq_iff hden 0).2 ?_
    rw [zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h1


theorem dp_sqm_iff (hq : ¬ p ∣ q₀) (x : Expansion.SMat q₀ D) (n : ℕ) :
    Expansion.Dv (p ^ n) x ↔ Dp n (tp p (sqm q₀ D x)) := by
  rw [dv_smat_iff]
  exact forall₂_congr fun a b => dv_iff_dvdS.trans (dvdS_iff_ds hq (x a b).2 n)

/-- A natural number prime to `p` is a unit. -/
theorem not_ds_coprime {n : ℕ} (h : n.Coprime p) : ¬ Ds 1 (n : ℚ_[p]) :=
  Ds.not_of (i := 0) (by rw [Padic.norm_natCast_eq_one_iff.2 h.symm]; simp)

theorem ds_inv_coprime {n : ℕ} (h : n.Coprime p) : Ds 0 (n : ℚ_[p])⁻¹ :=
  Ds.inv (i := 0) (not_ds_coprime h)

theorem ds_pow_smul_iff (n : ℕ) {i : ℤ} {r : ℚ_[p]} : Ds (n + i) ((p : ℚ_[p]) ^ n * r) ↔ Ds i r := by
  simpa using Ds.zpow_mul_iff (p := p) (i := i) (r := r) n

/-- Approximation of a `p`-adic integer. -/
theorem exists_nat_ds {r : ℚ_[p]} (h : Ds 0 r) (k : ℕ) : ∃ n : ℕ, Ds k (r - (n : ℚ_[p])) := by
  obtain ⟨z, rfl⟩ := h.toPint
  obtain ⟨n, r', rfl⟩ := exists_nat_approx z k
  refine ⟨n, ?_⟩
  simpa using (ds_pow (p := p) k).mul (Ds.pint r')

/-- Approximation of an integral vector. -/
theorem exists_nat_dv {x : PVec p D} (h : Dv 0 x) (k : ℕ) :
    ∃ n : Fin D → ℕ, Dv k (x - fun a => (n a : ℚ_[p])) := by
  choose n hn using fun a => exists_nat_ds (h a) k
  exact ⟨n, hn⟩

theorem dv_zpow_iff (k : ℤ) {i : ℤ} {x : PVec p D} :
    Dv (k + i) ((p : ℚ_[p]) ^ k • x) ↔ Dv i x := forall_congr' fun _ => Ds.zpow_mul_iff k

theorem dv_pow_iff (k : ℕ) {i : ℤ} {x : PVec p D} :
    Dv (k + i) ((p : ℚ_[p]) ^ k • x) ↔ Dv i x := forall_congr' fun _ => ds_pow_smul_iff k

theorem dp_pow_smul (k : ℕ) {i : ℤ} {x : PMat p D} (h : Dp i x) : Dp (k + i) ((p : ℚ_[p]) ^ k • x) :=
  ds_smul_dp (ds_pow k) h

theorem dp_nsmul_cast (n : ℕ) (x : PMat p D) : (n : ℚ_[p]) • x = n • x :=
  Nat.cast_smul_eq_nsmul _ _ _

/-- A bounded loss for any linear map at one prime. -/
theorem exists_lossMM (f : PMat p D →ₗ[ℚ_[p]] PMat p D) : ∃ c : ℕ, LossMM c f := by
  obtain ⟨c, hc⟩ := (EvB.all fun a => EvB.all fun b =>
    (show EvB fun c => Dp (-c) (f (single a b 1)) from
      let ⟨i, hi⟩ := Dp.exists_bound (f (single a b 1))
      ⟨(-i).toNat, fun c hc => hi.mono (by omega)⟩)).get
  exact ⟨c, lossMM_of_single f hc⟩

theorem evB_dp (x : PMat p D) : EvB fun c => Dp (-c) x :=
  let ⟨i, hi⟩ := Dp.exists_bound x; ⟨(-i).toNat, fun c hc => hi.mono (by omega)⟩

theorem evB_ds (x : ℚ_[p]) : EvB fun c => Ds (-c) x :=
  let ⟨i, hi⟩ := Ds.exists_bound x; ⟨(-i).toNat, fun c hc => hi.mono (by omega)⟩

theorem evB_dv (x : PVec p D) : EvB fun c => Dv (-c) x := EvB.all fun a => evB_ds (x a)

/-- `n` divides `p^c` in `ℤ_p` for a `c` independent of `p`. -/
theorem unif_dvdPow {n : ℕ} (hn : 0 < n) : Unif fun c p _ => DvdPow p n c :=
  ⟨n, fun c hc p _ => by
    have h : ¬ Ds ((n : ℤ) + 1) (n : ℚ_[p]) := fun h => not_ds_nat hn (h.mono (by omega))
    have h0 := Ds.ne_zero h
    have h1 : Ds 0 ((p : ℚ_[p]) ^ c * (n : ℚ_[p])⁻¹) := ((ds_pow c).mul (Ds.inv h)).mono (by omega)
    obtain ⟨r, hr⟩ := h1.toPint
    refine ⟨r, PadicInt.coe_inj.1 ?_⟩
    push_cast
    rw [hr]; field_simp⟩

end Div

/-! ### Moduli -/

theorem not_dvd_of_mem {q₀ q p : ℕ} (hq : q ∈ moduli q₀) (hp : p.Prime) (h : p ∣ q) : ¬ p ∣ q₀ :=
  hp.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_left h hq.2)

theorem prod_mem_moduli {q₀ : ℕ} (J : Finset ℕ) (e : ℕ → ℕ) (h : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀) :
    ∏ p ∈ J, p ^ e p ∈ moduli q₀ :=
  ⟨prod_pos fun p hp => pow_pos (h p hp).1.pos _,
    Nat.Coprime.prod_left fun p hp => ((h p hp).1.coprime_iff_not_dvd.2 (h p hp).2).pow_left _⟩

theorem coprime_prod_primes {J : Finset ℕ} {e : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (h : ∀ s ∈ J, s.Prime ∧ s ≠ p) : (∏ s ∈ J, s ^ e s).Coprime p :=
  Nat.Coprime.prod_left fun s hs => ((Nat.coprime_primes (h s hs).1 hp).2 (h s hs).2).pow_left _

/-- The primes up to `B` not dividing `q₀`. -/
def smallP (q₀ B : ℕ) : Finset ℕ := (range (B + 1)).filter fun p => p.Prime ∧ ¬ p ∣ q₀

theorem mem_smallP {q₀ B p : ℕ} : p ∈ smallP q₀ B ↔ p ≤ B ∧ p.Prime ∧ ¬ p ∣ q₀ := by
  simp [smallP]

theorem smallP_spec {q₀ B : ℕ} : ∀ p ∈ smallP q₀ B, p.Prime ∧ ¬ p ∣ q₀ :=
  fun _ h => (mem_smallP.1 h).2

theorem factorization_prod_pow {J : Finset ℕ} (e : ℕ → ℕ) (h : ∀ p ∈ J, p.Prime) {p : ℕ}
    (hp : p ∈ J) : (∏ s ∈ J, s ^ e s).factorization p = e p := by
  rw [Nat.factorization_prod fun s hs => pow_ne_zero _ (h s hs).ne_zero, Finsupp.finsetSum_apply,
    sum_eq_single p]
  · simp [(h p hp).factorization_pow]
  · intro s hs hne
    rw [Nat.factorization_pow, Finsupp.smul_apply, (h s hs).factorization]
    simp [hne]
  · exact fun h' => absurd hp h'

theorem intV_nat {D : ℕ} (n : Fin D → ℕ) : IntV fun a => (n a : ℚ) := fun a => Rat.den_natCast _

/-! ### The group -/

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (p : ℕ) [hp : Fact p.Prime] (M : Model q₀ d Ω)

/-- `Ad g` over `ℚ_p`. -/
def gP : gen Ω →* PMat p M.𝔤.D := (tp p).toMonoidHom.comp ((Units.coeHom _).comp M.ρ)

/-- The logarithm of `Ad g`. -/
def lgP (g : gen Ω) : PMat p M.𝔤.D := plog (gP p M g)

/-- `g ≡ 1` modulo `p^a`. -/
def DpG (a : ℤ) (g : gen Ω) : Prop := Dp a (gP p M g - 1)

variable {p M} {g h : gen Ω} {a b : ℤ}

theorem gP_apply (g : gen Ω) : gP p M g = tp p (M.A g) := rfl

theorem dp_gP (hq : ¬ p ∣ q₀) (g : gen Ω) : Dp 0 (gP p M g) := fun a b => ds_sint hq (M.A_sint g a b)

theorem gP_mul_inv (g : gen Ω) : gP p M g * gP p M g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]
theorem gP_inv_mul (g : gen Ω) : gP p M g⁻¹ * gP p M g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem gP_mem_Env (g : gen Ω) : gP p M g ∈ Env p M.𝔤 := tp_mem_Env (M.A_mem g)

theorem mem_ker_iff (hq : ¬ p ∣ q₀) (n : ℕ) : g ∈ M.ker (p ^ n) ↔ DpG p M n g := by
  rw [mem_mker_dv M (pow_mem_moduli hp.out hq n), dp_sqm_iff hq]
  have : sqm q₀ M.𝔤.D (sA M g - 1) = M.A g - 1 := by rw [map_sub, map_one, sqm_sA]
  rw [this, map_sub, map_one]; rfl

theorem mem_ker_of_dvd {q n : ℕ} (hq : q ∈ moduli q₀) (h : p ^ n ∣ q) (hg : g ∈ M.ker q)
    (hq' : ¬ p ∣ q₀) : DpG p M n g :=
  (mem_ker_iff hq' n).1 (mker_anti M hq h hg)

theorem DpG.mono (h : DpG p M a g) (hb : b ≤ a) : DpG p M b g := Dp.mono h hb
theorem DpG.mul (ha : 0 ≤ a) (hg : DpG p M a g) (hh : DpG p M a h) : DpG p M a (g * h) := by
  unfold DpG; rw [map_mul]; exact dp_mul_sub_one ha hg hh
theorem DpG.inv (hq : ¬ p ∣ q₀) (hg : DpG p M a g) : DpG p M a g⁻¹ := by
  unfold DpG
  have : gP p M g⁻¹ - 1 = gP p M g⁻¹ * -(gP p M g - 1) := by
    rw [mul_neg, mul_sub, gP_inv_mul, mul_one, neg_sub]
  rw [this]; exact (dp_gP hq _).mul' (Dp.neg hg) (by omega)
theorem DpG.one (a : ℤ) : DpG p M a 1 := by unfold DpG; rw [map_one, sub_self]; exact Dp.zero a
theorem DpG.pow (ha : 0 ≤ a) (hg : DpG p M a g) (n : ℕ) : DpG p M a (g ^ n) := by
  induction n with
  | zero => simpa using DpG.one a
  | succ n ih => rw [pow_succ]; exact ih.mul ha hg
theorem DpG.conj (hq : ¬ p ∣ q₀) (hh : DpG p M a h) (g : gen Ω) : DpG p M a (g * h * g⁻¹) := by
  unfold DpG; rw [map_mul, map_mul]
  exact dp_conj (gP_mul_inv g) (dp_gP hq g) (dp_gP hq _) hh

theorem dp_lgP (ha : 2 ≤ a) (hg : DpG p M a g) : Dp a (lgP p M g) := dp_plog ha hg
theorem pexp_lgP (hg : DpG p M 2 g) : pexp (lgP p M g) = gP p M g := pexp_plog hg
theorem lgP_mem (hq : ¬ p ∣ q₀) (hg : DpG p M 16 g) : lgP p M g ∈ Vq p M.𝔤 :=
  by rw [← Vq_eq]; exact M.log_mem p hq g (deep_iff.2 hg)
theorem DpG.two (hg : DpG p M 16 g) : DpG p M 2 g := hg.mono (by omega)

theorem lgP_one : lgP p M 1 = 0 := by rw [lgP, map_one, plog_one]

theorem lgP_mul (hg : DpG p M 2 g) (hh : DpG p M 2 h) :
    lgP p M (g * h) = lmul (lgP p M g) (lgP p M h) := by
  rw [lmul, pexp_lgP hg, pexp_lgP hh, lgP, map_mul]

theorem lgP_inv (hg : DpG p M 2 g) : lgP p M g⁻¹ = -lgP p M g := by
  have h1 := dp_lgP le_rfl hg
  have : gP p M g⁻¹ = pexp (-lgP p M g) := by
    calc gP p M g⁻¹ = gP p M g⁻¹ * (gP p M g * pexp (-lgP p M g)) := by
          rw [← pexp_lgP hg, pexp_mul_neg h1, mul_one]
      _ = _ := by rw [← mul_assoc, gP_inv_mul, one_mul]
  rw [lgP, this, plog_pexp h1.neg]

theorem lgP_pow (hg : DpG p M 2 g) (n : ℕ) : lgP p M (g ^ n) = (n : ℚ_[p]) • lgP p M g := by
  have h1 := dp_lgP le_rfl hg
  rw [dp_nsmul_cast, lgP, map_pow, ← pexp_lgP hg, pexp_pow h1, plog_pexp (h1.nsmul n)]

/-- `Ad g` acts by conjugation. -/
theorem gP_mul_adq (g : gen Ω) (x : PVec p M.𝔤.D) :
    gP p M g * adq p M.𝔤 x = adq p M.𝔤 (gP p M g *ᵥ x) * gP p M g :=
  vec_ind (LinearMap.mulLeft ℚ_[p] (gP p M g) ∘ₗ adq p M.𝔤)
    (LinearMap.mulRight ℚ_[p] (gP p M g) ∘ₗ adq p M.𝔤 ∘ₗ (gP p M g).mulVecLin)
    (fun x => by simp [gP_apply, tp_mulVec, ← map_mul, (M.aut g).2 x]) x

theorem apq_gP (g : gen Ω) {X : PMat p M.𝔤.D} (hX : X ∈ Vq p M.𝔤) :
    apq p M.𝔤 (gP p M g) X = gP p M g * X * gP p M g⁻¹ := by
  obtain ⟨x, rfl⟩ := hX
  rw [apq_adq, gP_mul_adq, mul_assoc, gP_mul_inv, mul_one]

theorem lgP_conj (hq : ¬ p ∣ q₀) (hh : DpG p M 16 h) (g : gen Ω) :
    lgP p M (g * h * g⁻¹) = apq p M.𝔤 (gP p M g) (lgP p M h) := by
  rw [apq_gP g (lgP_mem hq hh), lgP, map_mul, map_mul]
  exact plog_conj (gP_mul_inv g) (gP_inv_mul g) (dp_gP hq g) (dp_gP hq _) hh.two

theorem lgP_mul_sub (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : DpG p M a g) (hh : DpG p M b h) :
    Dp (a + b - 2) (lgP p M (g * h) - (lgP p M g + lgP p M h)) := by
  rw [lgP_mul (hg.mono ha) (hh.mono hb)]; exact plog_mul ha hb (dp_lgP ha hg) (dp_lgP hb hh)

theorem lgP_prod {n : ℕ} (ha : 2 ≤ a) (f : Fin n → gen Ω) (hf : ∀ k, DpG p M a (f k)) :
    DpG p M a (List.ofFn f).prod ∧
      Dp (a + a - 2) (lgP p M (List.ofFn f).prod - ∑ k, lgP p M (f k)) := by
  induction n with
  | zero => simpa [lgP_one] using And.intro (DpG.one (p := p) (M := M) a) (Dp.zero _)
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun k => f k.succ) fun k => hf _
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    refine ⟨(hf 0).mul (by omega) h1, ?_⟩
    convert (lgP_mul_sub ha ha (hf 0) h1).add h2 using 1; abel

/-- The isometry property. -/
theorem dpG_inv_mul_iff (hg : DpG p M 2 g) (hh : DpG p M 2 h) :
    DpG p M b (g⁻¹ * h) ↔ Dp b (lgP p M h - lgP p M g) := by
  rw [← dp_neg_mul_iff (dp_lgP le_rfl hg) (dp_lgP le_rfl hh), ← lgP_inv hg, pexp_lgP hh]
  unfold DpG
  rw [map_mul]
  have : pexp (lgP p M g⁻¹) = gP p M g⁻¹ := by
    rw [lgP_inv hg]
    calc pexp (-lgP p M g) = gP p M g⁻¹ * (gP p M g * pexp (-lgP p M g)) := by
          rw [← mul_assoc, gP_inv_mul, one_mul]
      _ = _ := by rw [← pexp_lgP hg, pexp_mul_neg (dp_lgP le_rfl hg), mul_one]
  rw [this]

theorem dpG_of_lgP (hb : 2 ≤ b) (hg : DpG p M 2 g) (h : Dp b (lgP p M g)) : DpG p M b g := by
  unfold DpG; rw [← pexp_lgP hg]; exact dp_pexp hb h

/-- One step of successive approximation. -/
theorem approx_step (ha : 2 ≤ a) (hab : a ≤ b) {t : PMat p M.𝔤.D} (hg : DpG p M a g)
    (hh : DpG p M b h) (ht : Dp b (t - lgP p M g)) (hd : Dp (b + 1) (t - lgP p M g - lgP p M h))
    (ha3 : 3 ≤ a) : DpG p M a (g * h) ∧ Dp (b + 1) (t - lgP p M (g * h)) := by
  refine ⟨hg.mul (by omega) (hh.mono hab), ?_⟩
  have := (lgP_mul_sub ha (ha.trans hab) hg hh).mono (j := b + 1) (by omega)
  convert hd.sub this using 1; abel

/-- Successive approximation in the group. -/
theorem approx_iter {H : Subgroup (gen Ω)} (ha : 3 ≤ a) {t : PMat p M.𝔤.D} (ht : Dp a t)
    (step : ∀ b, a ≤ b → ∀ r, Dp b r → (∃ g ∈ H, DpG p M a g ∧ r = t - lgP p M g) →
      ∃ h ∈ H, DpG p M b h ∧ Dp (b + 1) (r - lgP p M h)) (n : ℕ) :
    ∃ g ∈ H, DpG p M a g ∧ Dp (a + n) (t - lgP p M g) := by
  induction n with
  | zero => exact ⟨1, one_mem _, DpG.one a, by simpa [lgP_one] using ht⟩
  | succ n ih =>
    obtain ⟨g, hg, hg', hd⟩ := ih
    obtain ⟨h, hh, hh', hd'⟩ := step (a + n) (by omega) _ hd ⟨g, hg, hg', rfl⟩
    obtain ⟨h1, h2⟩ := approx_step (by omega) (by omega) hg' hh' hd hd' ha
    exact ⟨g * h, mul_mem hg hh, h1, h2.mono (by omega)⟩

/-! ### Rigidity -/

variable (M) in
/-- The rigidity structure of the model. -/
def rig : Esc.Rigid (gen Ω) := Esc.rigidOf M.ρ Shared.zariski M.conn

theorem pf_gP : (rig M).PF ℚ_[p] (gP p M) := fun l => by
  have : (fun g => l (gP p M g)) = ∑ a, ∑ b, l (single a b 1) •
      Esc.Rigid.lift ℚ_[p] (fun g => (M.ρ g : QMat M.𝔤.D) a b) := by
    funext g
    rw [mat_eq_sum (gP p M g)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
  rw [this]
  exact Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ =>
    Subalgebra.smul_mem _ ((rig M).lift_mem (Esc.entry_mem M.ρ _ _ a b)) _

/-- A subspace containing `Ad h - 1` on a subgroup of finite index contains `E`. -/
theorem Env_le_of_fin {W : Submodule ℚ_[p] (PMat p M.𝔤.D)} (H : Subgroup (gen Ω))
    (hH : H.FiniteIndex) (h : ∀ g ∈ H, gP p M g - 1 ∈ W) : Env p M.𝔤 ≤ W := by
  have h1 : ∀ g, gP p M g - 1 ∈ W :=
    (pf_gP.sub (Esc.Rigid.PF.const 1)).mem_of_fin H hH h
  refine spanP_le fun y hy => ?_
  have := tp_mem_spanP' (p := p) (M.span_sub y hy)
  refine spanP_le (T := W) ?_ this
  rintro _ ⟨g, rfl⟩
  simpa [gP_apply] using h1 g

theorem Env_le_span : Env p M.𝔤 ≤ Submodule.span ℚ_[p] (Set.range (gP p M)) :=
  spanP_le fun y hy => spanP_le (T := Submodule.span ℚ_[p] (Set.range (gP p M)))
    (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩) (tp_mem_spanP' (M.span y hy))

/-- A subspace stable under the group is stable under `E`. -/
theorem Env_stable {W : Submodule ℚ_[p] (PVec p M.𝔤.D)}
    (h : ∀ g, ∀ x ∈ W, gP p M g *ᵥ x ∈ W) {y : PMat p M.𝔤.D} (hy : y ∈ Env p M.𝔤)
    {x : PVec p M.𝔤.D} (hx : x ∈ W) : y *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap (evAt x))).2 (by rintro _ ⟨g, rfl⟩; exact h g x hx)
    (Env_le_span hy)

end

end Calculus.Ad
