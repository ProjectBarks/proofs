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

public import SuperApproximation.Extraction.Cover
public import SuperApproximation.Adjoint.Comp

/-!
# Openness of the closure
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli pow_mem_moduli
  mem_moduli_of_dvd exists_common_den den_one_iff redM)
open Expansion (sint sA sqm sqm_sA mker_fin mker_normal mker_anti toS sqm_toS sint_of_intM
  redM_eq_smod smod_eq_iff red_eq_mred mred_apply)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Arithmetic -/

section Arith
variable {p D : ℕ} [hp : Fact p.Prime]

theorem not_ds_fact {N : ℕ} (hN : N ≠ 0) : ¬ Ds ((N.factorization p : ℤ) + 1) (N : ℚ_[p]) := by
  intro h
  have : ((p ^ (N.factorization p + 1) : ℕ) : ℤ) ∣ (N : ℤ) := by
    exact_mod_cast (Ds.int_iff (N.factorization p + 1) N).1 (by exact_mod_cast h)
  exact Nat.pow_succ_factorization_not_dvd hN hp.out (Int.natCast_dvd_natCast.1 this)

theorem ds_fact (N : ℕ) : Ds (N.factorization p) (N : ℚ_[p]) := by
  have := (Ds.int_iff (p := p) (N.factorization p) N).2
    (by exact_mod_cast Nat.ordProj_dvd N p)
  exact_mod_cast this

theorem ds_inv_fact {N : ℕ} (hN : N ≠ 0) : Ds (-(N.factorization p : ℤ)) (N : ℚ_[p])⁻¹ :=
  Ds.inv (not_ds_fact hN)

theorem ds_of_den_mul {N : ℕ} (hN : N ≠ 0) {x : ℚ} (h : ((N : ℚ) * x).den = 1) :
    Ds (-(N.factorization p : ℤ)) (x : ℚ_[p]) := by
  have h1 := (ds_inv_fact (p := p) hN).mul (ds_rat_int h)
  have h0 : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hN
  rwa [add_zero, Rat.cast_mul, Rat.cast_natCast, inv_mul_cancel_left₀ h0] at h1

/-- A common denominator bounding the loss of `unq`. -/
theorem exists_den_un (𝔤 : LieModel) : ∃ N : ℕ, 0 < N ∧ ∀ (p : ℕ) [Fact p.Prime] (i : ℤ) x,
    Dp i x → Dv (i - N.factorization p) (unq p 𝔤 x) := by
  obtain ⟨N, hN, h⟩ := exists_common_den fun t : Fin 𝔤.D × Fin 𝔤.D × Fin 𝔤.D =>
    un 𝔤 (single t.1 t.2.1 1) t.2.2
  refine ⟨N, hN, fun p _ i x hx => ?_⟩
  change Dv _ (∑ a, ∑ b, x a b • vp p (un 𝔤 (single a b 1)))
  exact Dv.sum fun a _ => Dv.sum fun b _ =>
    Dv.smul (r := x a b) (hx a b) fun c => ds_of_den_mul hN.ne' (h (a, b, c))

/-- Approximation of a scalar of depth `m` by a multiple of `p^m`. -/
theorem exists_nat_mul {r : ℚ_[p]} (m k : ℕ) (h : Ds m r) :
    ∃ n : ℕ, Ds (m + k) (r - ((p ^ m * n : ℕ) : ℚ_[p])) := by
  have h1 : Ds 0 ((p : ℚ_[p]) ^ (-(m : ℤ)) * r) := by
    have := (Ds.zpow_mul_iff (p := p) (i := m) (r := r) (-m)).2 h
    simpa using this
  obtain ⟨n, hn⟩ := exists_nat_ds h1 k
  refine ⟨n, ?_⟩
  have h2 := (ds_pow_smul_iff (p := p) m).2 hn
  rw [mul_sub, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ p_ne] at h2
  simpa using h2

theorem exists_nat_mulV {x : PVec p D} (m k : ℕ) (h : Dv m x) :
    ∃ n : Fin D → ℕ, Dv (m + k) (x - (p : ℚ_[p]) ^ m • fun a => (n a : ℚ_[p])) := by
  choose n hn using fun a => exists_nat_mul m k (h a)
  exact ⟨n, fun a => by simpa using hn a⟩

theorem dp_nat_pow_smul (m n : ℕ) {i : ℤ} {x : PMat p D} (h : Dp i x) :
    Dp (m + i) (((p ^ m * n : ℕ) : ℚ_[p]) • x) := by
  rw [Nat.cast_mul, Nat.cast_pow, mul_smul]
  exact dp_pow_smul m ((ds_smul_dp (Ds.nat n) h).mono (by omega))

theorem dp_nat_smul (n : ℕ) {i : ℤ} {x : PMat p D} (h : Dp i x) : Dp i ((n : ℚ_[p]) • x) :=
  (ds_smul_dp (Ds.nat n) h).mono (by omega)

end Arith

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (p : ℕ) [hp : Fact p.Prime] (M : Model q₀ d Ω)

/-! ### Successive approximation with a loss -/

/-- Every remainder of depth `b ≥ a` is improved by an element of `K` of depth `b - ℓ`. -/
def Steps (K : Subgroup (gen Ω)) (a ℓ : ℕ) : Prop :=
  ∀ b : ℕ, a ≤ b → ∀ r ∈ Vq p M.𝔤, Dp b r →
    ∃ h ∈ K, DpG p M (b - ℓ : ℕ) h ∧ Dp (b + 1) (r - lgP p M h)

variable {p M}

theorem Steps.fill {K : Subgroup (gen Ω)} {a ℓ : ℕ} (hS : Steps p M K a ℓ) (hq : ¬ p ∣ q₀)
    (ha : 16 + 2 * ℓ ≤ a) {t : PMat p M.𝔤.D} (htV : t ∈ Vq p M.𝔤) (ht : Dp a t) (n : ℕ) :
    ∃ g ∈ K, DpG p M (a - ℓ : ℕ) g ∧ Dp (a + n : ℕ) (t - lgP p M g) := by
  induction n with
  | zero => exact ⟨1, one_mem _, DpG.one _, by simpa [lgP_one] using ht⟩
  | succ n ih =>
    obtain ⟨g, hg, hg', hd⟩ := ih
    have hg16 : DpG p M 16 g := hg'.mono (by omega)
    obtain ⟨h, hh, hh', hd'⟩ := hS (a + n) (by omega) _ (sub_mem htV (lgP_mem hq hg16)) hd
    refine ⟨g * h, mul_mem hg hh, hg'.mul (by omega) (hh'.mono (by omega)), ?_⟩
    have := (lgP_mul_sub (by omega) (by omega) hg' hh').mono (j := (a + (n + 1) : ℕ)) (by omega)
    have hd'' : Dp (a + (n + 1) : ℕ) (t - lgP p M g - lgP p M h) := hd'.mono (by omega)
    convert hd''.sub this using 1; abel

/-! ### The logarithms span -/

variable (p M) in
/-- The span of the logarithms of elements of `H`. -/
def logSpan (H : Subgroup (gen Ω)) : Submodule ℚ_[p] (PMat p M.𝔤.D) :=
  Submodule.span ℚ_[p] (lgP p M '' H)

theorem apq_mem_of_stable {W : Submodule ℚ_[p] (PMat p M.𝔤.D)}
    (h : ∀ g, ∀ X ∈ W, apq p M.𝔤 (gP p M g) X ∈ W) {y X : PMat p M.𝔤.D} (hy : y ∈ Env p M.𝔤)
    (hXV : X ∈ Vq p M.𝔤) (hX : X ∈ W) : apq p M.𝔤 y X ∈ W := by
  obtain ⟨x, rfl⟩ := hXV
  rw [apq_adq]
  exact Env_stable (W := W.comap (adq p M.𝔤)) (fun g x hx => by
    have := h g _ hx; rwa [apq_adq] at this) hy hX

/-- An `E`-stable subspace meeting a component nontrivially contains it. -/
theorem Comp.V_le {κ : Comp p M.𝔤} {W : Submodule ℚ_[p] (PMat p M.𝔤.D)}
    (hW : ∀ y ∈ Env p M.𝔤, ∀ X ∈ W, apq p M.𝔤 y X ∈ W) {X : PMat p M.𝔤.D} (hX : X ∈ W)
    (hXV : X ∈ Vq p M.𝔤) (h0 : κ.e * X ≠ 0) {Y : PMat p M.𝔤.D} (hY : Y ∈ κ.V) : Y ∈ W := by
  obtain ⟨c, hc⟩ : ∃ c, κ.cf c X ≠ 0 := by
    by_contra hc; push Not at hc
    apply h0
    rw [← κ.recon (κ.proj_mem hXV)]
    exact sum_eq_zero fun c _ => by rw [κ.cf_mul κ.e_mem hXV, hc, mul_zero, zero_mul]
  obtain ⟨w, hw, hcw⟩ := κ.exists_inv (κ.loc_cf c X) hc
  rw [← κ.recon hY]
  refine sum_mem fun a _ => ?_
  have := hW _ (Env_mul (Zq_le_Env _ ((κ.loc_cf a Y).mul hw).1) (κ.u_env a c)) X hX
  rwa [apq_mul, κ.apq_u, apq_eq_mul (Zq_mul (κ.loc_cf a Y).1 hw.1)
    (Comp.mem_V.1 (κ.loc_act (κ.loc_cf c X) (Comp.mem_V.1 (κ.b_mem a)).1)).1, mul_assoc, ← mul_assoc w,
    Zq_comm hw.1 (κ.loc_cf c X).1, hcw, (Comp.mem_V.1 (κ.b_mem a)).2] at this

theorem Vq_le_logSpan (hq : ¬ p ∣ q₀) {H : Subgroup (gen Ω)} (hN : H.Normal) (hF : H.FiniteIndex)
    (hH : ∀ g ∈ H, DpG p M 16 g) : Vq p M.𝔤 ≤ logSpan p M H := by
  have hle : logSpan p M H ≤ Vq p M.𝔤 :=
    Submodule.span_le.2 (by rintro _ ⟨h, hh, rfl⟩; exact lgP_mem hq (hH h hh))
  have hW : ∀ y ∈ Env p M.𝔤, ∀ X ∈ logSpan p M H, apq p M.𝔤 y X ∈ logSpan p M H := by
    intro y hy X hX
    refine apq_mem_of_stable (fun g X hX => ?_) hy (hle hX) hX
    refine (Submodule.span_le (p := (logSpan p M H).comap (apB (gP p M g)))).2 ?_ hX
    rintro _ ⟨h, hh, rfl⟩
    change apq p M.𝔤 _ _ ∈ logSpan p M H
    rw [← lgP_conj hq (hH h hh)]
    exact Submodule.subset_span ⟨_, hN.conj_mem h hh g, rfl⟩
  have key : ∀ κ : Comp p M.𝔤, ∀ Y ∈ κ.V, Y ∈ logSpan p M H := by
    intro κ Y hY
    by_cases hex : ∃ h ∈ H, κ.e * lgP p M h ≠ 0
    · obtain ⟨h, hh, h0⟩ := hex
      exact Comp.V_le hW (Submodule.subset_span ⟨h, hh, rfl⟩) (lgP_mem hq (hH h hh)) h0 hY
    · push Not at hex
      have := Env_le_of_fin (W := LinearMap.ker (LinearMap.mulLeft ℚ_[p] κ.e)) H hF fun g hg => by
        rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← pexp_lgP (hH g hg).two]
        exact mul_pexp_sub_one (dp_lgP le_rfl (hH g hg).two) (hex g hg)
      have h1 : κ.e * κ.e = 0 := this κ.e_env
      rw [κ.e_mul_e] at h1
      exact absurd h1 κ.e_ne
  intro X hX
  rw [← Comp.sum_proj X]
  exact sum_mem fun κ _ => key κ _ (κ.proj_mem hX)

/-! ### Small primes -/

/-- A finite spanning family of logarithms with bounded coefficients. -/
theorem exists_family {H : Subgroup (gen Ω)} (hsp : Vq p M.𝔤 ≤ logSpan p M H) :
    ∃ (n ℓ : ℕ) (h : Fin n → gen Ω) (ρ : Fin n → PMat p M.𝔤.D → ℚ_[p]), (∀ k, h k ∈ H) ∧
      (∀ X ∈ Vq p M.𝔤, ∑ k, ρ k X • lgP p M (h k) = X) ∧
      ∀ k (i : ℤ) X, Dp i X → Ds (i - ℓ) (ρ k X) := by
  have := fun i : Fin M.𝔤.D => exists_comb (hsp (adq_mem (Pi.single i 1)))
  choose n c v hv hs using this
  choose h hh hv' using hv
  let I := Σ i, Fin (n i)
  let E := (Fintype.equivFin I).symm
  obtain ⟨ℓ, hℓ⟩ := (EvB.all fun t : I => EvB.all fun a => EvB.all fun b =>
    evB_ds (vp p (un M.𝔤 (single a b 1)) t.1 * c t.1 t.2)).get
  refine ⟨_, ℓ, fun k => h (E k).1 (E k).2, fun k X => unq p M.𝔤 X (E k).1 * c (E k).1 (E k).2,
    fun k => hh _ _, fun X hX => ?_, fun k i X hX => ?_⟩
  · rw [E.sum_comp fun t => (unq p M.𝔤 X t.1 * c t.1 t.2) • lgP p M (h t.1 t.2),
      Fintype.sum_sigma]
    conv_rhs => rw [← adq_unq hX, vec_eq_sum (unq p M.𝔤 X), map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hs i, smul_sum]
    exact sum_congr rfl fun k _ => by simp only [hv', mul_smul]
  · have e : unq p M.𝔤 X (E k).1 * c (E k).1 (E k).2 =
        ∑ a, ∑ b, X a b * (vp p (un M.𝔤 (single a b 1)) (E k).1 * c (E k).1 (E k).2) := by
      change (∑ a, ∑ b, X a b • vp p (un M.𝔤 (single a b 1))) _ * _ = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
    simp only [e]
    exact Ds.sum fun a _ => Ds.sum fun b _ => Ds.mul (r := X a b) (hX a b) (hℓ (E k) a b)

theorem prod_mem_sub {n : ℕ} {K : Subgroup (gen Ω)} {f : Fin n → gen Ω} (hf : ∀ k, f k ∈ K) :
    (List.ofFn f).prod ∈ K := list_prod_mem fun _ h => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h; exact hf k

/-- At a fixed prime, powers of fixed elements of `H` fill an open set. -/
theorem exists_steps_small (hq : ¬ p ∣ q₀) {H : Subgroup (gen Ω)} (hN : H.Normal)
    (hF : H.FiniteIndex) (hH : ∀ g ∈ H, DpG p M 16 g) :
    ∃ ℓ : ℕ, ∀ u : ℕ, u.Coprime p → ∀ K : Subgroup (gen Ω), (∀ g ∈ H, g ^ u ∈ K) →
      Steps p M K (16 + 2 * ℓ) ℓ := by
  obtain ⟨n, ℓ, h, ρ, hh, hs, hρ⟩ := exists_family (Vq_le_logSpan hq hN hF hH)
  refine ⟨ℓ, fun u hu K hK b hb r hr hrb => ?_⟩
  have hu0 : (u : ℚ_[p]) ≠ 0 := Ds.ne_zero (not_ds_coprime hu)
  have h1 : ∀ k, Ds (b - ℓ : ℕ) ((u : ℚ_[p])⁻¹ * ρ k r) := fun k =>
    ((ds_inv_coprime hu).mul (hρ k b r hrb)).mono (by omega)
  choose m hm using fun k => exists_nat_mul (b - ℓ) (ℓ + 1) (h1 k)
  have h2 : ∀ k, DpG p M 2 (h k) := fun k => (hH _ (hh k)).two
  have h3 : ∀ k, lgP p M ((h k ^ u) ^ (p ^ (b - ℓ) * m k)) =
      ((p ^ (b - ℓ) * m k : ℕ) : ℚ_[p]) • ((u : ℚ_[p]) • lgP p M (h k)) := fun k => by
    rw [lgP_pow ((h2 k).pow (by omega) u), lgP_pow (h2 k)]
  obtain ⟨h4, h5⟩ := lgP_prod (a := (b - ℓ : ℕ)) (by omega)
    (fun k => (h k ^ u) ^ (p ^ (b - ℓ) * m k)) fun k =>
      dpG_of_lgP (by omega) (((h2 k).pow (by omega) u).pow (by omega) _) (by
        rw [h3]; exact (dp_nat_pow_smul _ _ (dp_nat_smul u (dp_lgP le_rfl (h2 k)))).mono
          (by omega))
  refine ⟨_, prod_mem_sub fun k => pow_mem (hK _ (hh k)) _, h4, ?_⟩
  have h6 : Dp (b + 1) (r - ∑ k, lgP p M ((h k ^ u) ^ (p ^ (b - ℓ) * m k))) := by
    conv => enter [2, 1]; rw [← hs r hr]
    rw [← sum_sub_distrib]
    refine Dp.sum fun k _ => ?_
    rw [h3, smul_smul, ← sub_smul]
    have e : ρ k r - ((p ^ (b - ℓ) * m k : ℕ) : ℚ_[p]) * u =
        u * ((u : ℚ_[p])⁻¹ * ρ k r - ((p ^ (b - ℓ) * m k : ℕ) : ℚ_[p])) := by field_simp
    rw [e]
    exact (ds_smul_dp ((Ds.nat u).mul (hm k)) (dp_lgP (by omega) (hH _ (hh k)))).mono (by omega)
  convert h6.sub (h5.mono (by omega)) using 1; abel

/-! ### Large primes -/

variable (p M) in
/-- The layers at `p` are full. -/
def FullLayers : Prop := ∀ j : ℕ, 1 ≤ j → ∀ x : QVec M.𝔤.D, IntV x →
  ∃ g ∈ M.ker (p ^ j), SuperApproximation.red (p ^ (j + 1)) (M.ρ g) =
    redM (p ^ (j + 1)) (1 + ((p : ℚ) ^ j) • M.𝔤.ad x)

theorem exists_layer (hq : ¬ p ∣ q₀) (hL : FullLayers p M) {j : ℕ} (hj : 16 ≤ j)
    (n : Fin M.𝔤.D → ℕ) : ∃ g, DpG p M j g ∧
      Dp (j + 1 : ℕ) (lgP p M g - adq p M.𝔤 ((p : ℚ_[p]) ^ j • fun a => (n a : ℚ_[p]))) := by
  obtain ⟨g, hg, he⟩ := hL j (by omega) _ (intV_nat n)
  have hg' := (mem_ker_iff hq j).1 hg
  refine ⟨g, hg', ?_⟩
  set x : QVec M.𝔤.D := ((p ^ j : ℕ) : ℚ) • fun a => (n a : ℚ)
  have hx : IntV x := fun a => (den_one_iff _).2 ⟨(p ^ j * n a : ℕ), by simp [x]⟩
  have hmat : (1 + ((p : ℚ) ^ j) • M.𝔤.ad fun a => (n a : ℚ)) = 1 + M.𝔤.ad x := by
    simp [x]
  rw [hmat] at he
  have hI : ∀ a b, (1 + M.𝔤.ad x) a b ∈ sint q₀ := fun a b =>
    add_mem (Shared.one_sint a b) (sint_of_intM (M.𝔤.ad_int x hx) a b)
  have hmod := pow_mem_moduli hp.out hq (j + 1)
  rw [red_eq_mred M hmod.2, redM_eq_smod hmod.2 hI, mred_apply, smod_eq_iff hmod,
    dp_sqm_iff hq, map_sub, sqm_sA, sqm_toS hI, map_sub, map_add, map_one,
    ← adq_vp, sub_add_eq_sub_sub] at he
  have hvx : vp p x = (p : ℚ_[p]) ^ j • fun a => (n a : ℚ_[p]) := by
    ext a; simp [x]
  rw [hvx] at he
  have := (dp_plog_rem (by omega) hg').mono (j := (j + 1 : ℕ)) (by omega)
  exact this.trans he

theorem steps_large (hq : ¬ p ∣ q₀) (hL : FullLayers p M)
    (hun : ∀ (i : ℤ) x, Dp i x → Dv i (unq p M.𝔤 x)) {e : ℕ} (he : e ≠ 0)
    {K R : Subgroup (gen Ω)} (hK : ∀ g ∈ R, g ^ e ∈ K)
    (hR : ∀ (j : ℕ) g, DpG p M j g → ∃ g' ∈ R, DpG p M j g' ∧ DpG p M (j + 1 : ℕ) (g'⁻¹ * g)) :
    Steps p M K (16 + 2 * e.factorization p) (e.factorization p) := by
  intro b hb r hr hrb
  set v := e.factorization p
  have he0 : (e : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 he
  have h1 : Dv (b - v : ℕ) ((e : ℚ_[p])⁻¹ • unq p M.𝔤 r) :=
    (Dv.smul (ds_inv_fact he) (hun b r hrb)).mono (by omega)
  obtain ⟨n, hn⟩ := exists_nat_mulV (b - v) 1 h1
  obtain ⟨g, hg, hgd⟩ := exists_layer hq hL (j := b - v) (by omega) n
  obtain ⟨g', hg'R, hg', hgg⟩ := hR _ g hg
  have hg2 : DpG p M 2 g' := hg'.mono (by omega)
  have h2 := ((dpG_inv_mul_iff hg2 (hg.mono (by omega))).1 hgg).symm.trans hgd
  refine ⟨g' ^ e, hK g' hg'R, dpG_of_lgP (by omega) (hg2.pow (by omega) e) ?_, ?_⟩
  · rw [lgP_pow hg2]
    exact (ds_smul_dp (ds_fact e) (dp_lgP (by omega) hg')).mono (by omega)
  · rw [lgP_pow hg2]
    have h3 := ((dp_adq hn).mono (by omega)).add h2.symm
    rw [map_sub, sub_add_sub_cancel, map_smul, adq_unq hr] at h3
    have h4 := ds_smul_dp (ds_fact (p := p) e) h3
    rw [smul_sub, smul_smul, mul_inv_cancel₀ he0, one_smul] at h4
    exact h4.mono (by omega)

/-! ### Assembly -/

variable (M) in
/-- `g` approximates `exp (ad x)` modulo `p^n`. -/
def Near (x : QVec M.𝔤.D) (n : ℕ) (g : gen Ω) (p : ℕ) : Prop :=
  ∀ [Fact p.Prime], Dp n (gP p M g - pexp (adq p M.𝔤 (vp p x)))

theorem Near.mul {x : QVec M.𝔤.D} {n : ℕ} {g h : gen Ω} (hq : ¬ p ∣ q₀)
    (hg : Dp n (gP p M g - pexp (adq p M.𝔤 (vp p x)))) (hh : DpG p M n h) :
    Dp n (gP p M (g * h) - pexp (adq p M.𝔤 (vp p x))) := by
  have : gP p M (g * h) - pexp (adq p M.𝔤 (vp p x)) =
      gP p M g * (gP p M h - 1) + (gP p M g - pexp (adq p M.𝔤 (vp p x))) := by
    rw [map_mul, mul_sub, mul_one]; abel
  rw [this]; exact ((dp_gP hq g).mul' hh (by omega)).add hg

/-- Correct `g₀` successively at the primes of `J`, keeping depth `m s` at the others. -/
theorem assemble {H : Subgroup (gen Ω)} {x : QVec M.𝔤.D} {n m : ℕ → ℕ} (hmn : ∀ s, n s ≤ m s)
    (J : Finset ℕ) (hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀) (g₀ : gen Ω)
    (hg₀ : ∀ s ∈ J, ∀ [Fact s.Prime], DpG s M (m s) g₀)
    (step : ∀ p ∈ J, ∀ [Fact p.Prime], ∀ g, DpG p M (m p) g →
      ∃ h ∈ H, Near M x (n p) (g * h) p ∧
        ∀ s ∈ J, s ≠ p → ∀ [Fact s.Prime], DpG s M (m s) h) :
    ∃ g, g₀⁻¹ * g ∈ H ∧ ∀ p ∈ J, Near M x (n p) g p := by
  suffices ∀ I ⊆ J, ∃ g, g₀⁻¹ * g ∈ H ∧ (∀ p ∈ I, Near M x (n p) g p) ∧
      ∀ s ∈ J, s ∉ I → ∀ [Fact s.Prime], DpG s M (m s) g from
    let ⟨g, hg, h, _⟩ := this J subset_rfl; ⟨g, hg, h⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact fun _ => ⟨g₀, by simp, by simp, fun s hs _ _ => hg₀ s hs⟩
  | insert p I hp ih =>
    intro hI
    obtain ⟨g, hg, hgood, hdeep⟩ := ih ((subset_insert _ _).trans hI)
    have hpJ := hI (mem_insert_self p I)
    have : Fact p.Prime := ⟨(hJ p hpJ).1⟩
    obtain ⟨h, hh, h1, h2⟩ := step p hpJ g (hdeep p hpJ hp)
    refine ⟨g * h, by rw [← mul_assoc]; exact mul_mem hg hh, fun s hs => ?_,
      fun s hs hsI _ => ?_⟩
    · rcases mem_insert.1 hs with rfl | hs
      · exact h1
      · have hsJ := hI (mem_insert_of_mem hs)
        intro _
        exact Near.mul (hJ s hsJ).2 (hgood s hs)
          ((h2 s hsJ fun e => hp (e ▸ hs)).mono (by exact_mod_cast hmn s))
    · rw [mem_insert, not_or] at hsI
      exact (hdeep s hs hsI.2).mul (by omega) (h2 s hs hsI.1)

theorem near_of_steps (hq : ¬ p ∣ q₀) {K : Subgroup (gen Ω)} {a ℓ : ℕ} (hS : Steps p M K a ℓ)
    (ha : 16 + 2 * ℓ ≤ a) {x : QVec M.𝔤.D} (hx : Dv a (vp p x)) {g : gen Ω}
    (hg : DpG p M a g) (n : ℕ) :
    ∃ h ∈ K, Dp n (gP p M (g * h) - pexp (adq p M.𝔤 (vp p x))) := by
  have hg2 : DpG p M 2 g := hg.mono (by omega)
  have ht := dp_adq hx
  have ht2 : Dp 2 (adq p M.𝔤 (vp p x)) := ht.mono (by omega)
  set r := lmul (-lgP p M g) (adq p M.𝔤 (vp p x))
  have hr : Dp a r := (dp_lmul_neg_iff (dp_lgP le_rfl hg2) ht2 (by omega)).2
    (ht.sub (dp_lgP (by omega) hg))
  have hrV : r ∈ Vq p M.𝔤 := lmul_mem Vq_lie (dp_lgP le_rfl hg2).neg ht2
    (neg_mem (lgP_mem hq (hg.mono (by omega)))) (adq_mem _)
  obtain ⟨h, hh, hh', hd⟩ := hS.fill hq ha hrV hr n
  refine ⟨h, hh, ?_⟩
  have hh2 : DpG p M 2 h := hh'.mono (by omega)
  have h1 := dp_pexp_sub (hr.mono (by omega)) (dp_lgP le_rfl hh2) (hd.mono (j := n) (by omega))
  rw [pexp_lmul (dp_lgP le_rfl hg2).neg ht2, pexp_lgP hh2] at h1
  have h2 := (dp_gP hq g).mul' h1.symm (k := n) (by omega)
  rwa [mul_sub, ← mul_assoc, ← pexp_lgP hg2, pexp_mul_neg (dp_lgP le_rfl hg2), one_mul,
    pexp_lgP hg2, ← map_mul] at h2

end

end Calculus.Ad
