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

public import SuperApproximation.Shared.AffineLink
public import SuperApproximation.AffineBuild.Hom
public import SuperApproximation.Return.NilGrp
public import SuperApproximation.Return.Calc
public import SuperApproximation.Return.Core

/-!
# Local coordinates of elements of the Levi kernel

`LocAt C p k G` says that every `g ∈ G` in `M.kH (p ^ (m + k))` is congruent modulo `p ^ m`
to `exp (C.emb z)`, with `M.v g` congruent to `φ (C.emb z)`, for a vector `z` determined
modulo `p ^ (m + k)`. At large primes `k = 0` and `G` is the subgroup of `LeviAt`; at small
primes `G` consists of deep elements.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Finset
open Shared (QMat QVec PMat pexp plog AffModel AffLink radOf glMat sRep dv_symm dv_trans
  dv_of_sub dv_pw' LeviAt)
open Shared.AffModel (KH_iff KA_iff dv_vP modp)
open Calculus (Dp deep_iff dp_plog)
open Calculus.Ad (PVec tp vp Ds Dv un un_ad lgP dp_lgP dp_sqm_iff dvdS_iff_ds)
open ModelSetup (vmQ mvQ mmQ vmQ_vp mvQ_tp mmQ_tp lieQ)
open ModelSetup.PO (radSys oInt oRep Dg lg lg_mem lg_link)
open Expansion (SMat sqm toS sqm_toS)
open IsNilpotent (exp)

noncomputable section

/-! ### Bridges -/

section Bridge
variable {q₀ d n p : ℕ} [hp : Fact p.Prime]

theorem inM_mL_iff (hq : ¬ p ∣ q₀) {x : QMat d} (hx : x ∈ mL q₀ d) (m : ℕ) :
    InM (mL q₀ d) (p ^ m) x ↔ Dp m (tp p x) :=
  inM_mL.trans (forall₂_congr fun i j => dvdS_iff_ds hq (hx i j) m)

theorem inM_vL_iff (hq : ¬ p ∣ q₀) {x : QVec n} (hx : x ∈ vL q₀ n) (m : ℕ) :
    InM (vL q₀ n) (p ^ m) x ↔ Dv m (vp p x) :=
  inM_vL.trans (forall_congr' fun i => dvdS_iff_ds hq (hx i) m)

end Bridge

variable {q₀ d r N : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

/-- The given embedding over `ℤ[1/q₀]`. -/
abbrev rho (M : AffModel q₀ d Ω) : SuperApproximation.gen Ω →* SMat q₀ d := sRep (SuperApproximation.gen Ω).subtype (oInt M.toModel)

theorem nilLie_rad (L : AffLink M) : ∃ r, 1 ≤ r ∧ NilLie (radOf Ω L.π) r := by
  obtain ⟨r, hr⟩ := L.quot.nil
  exact ⟨r + 1, by omega, fun x hx y hy => (radSys L.quot).bq_mem_rad hx.1 hy,
    fun l hl => hr l (by omega)⟩

/-- The maps of the core. -/
def maps (L : AffLink M) (C : RCoord q₀ (radOf Ω L.π) N L.φ) :
    Maps d M.𝔤.D M.n N (lieQ (SuperApproximation.gen Ω)) where
  ad := M.𝔤.ad ∘ₗ L.π
  lev := (radSys L.quot).σ ∘ₗ un M.𝔤
  co := C.co ∘ₗ (radSys L.quot).rp
  emb := C.emb
  phi := L.φ
  phiL := L.φ ∘ₗ (radSys L.quot).σ ∘ₗ un M.𝔤
  phiE := L.φ ∘ₗ C.emb
  rec' x hx := by
    have e : (radSys L.quot).rp x = x - (radSys L.quot).σ (L.π x) := by
      simp [ModelSetup.PO.RadSys.rp, ModelSetup.PO.pj_fix hx]
    simp only [LinearMap.comp_apply, un_ad]
    rw [C.emb_co _ ((radSys L.quot).rp_mem x), e]
  phiL_eq _ := rfl
  phiE_eq _ := rfl

variable {L : AffLink M} (C : RCoord q₀ (radOf Ω L.π) N L.φ)

/-- The exponential of the element with coordinates `z`. -/
abbrev ex (z : Fin N → ℕ) : QMat d := exp (C.emb (zq z))

variable (p : ℕ) [hp : Fact p.Prime]

/-- Local coordinates with loss `k` on the elements of `G`. -/
def LocAt (k : ℕ) (G : Subgroup (SuperApproximation.gen Ω)) : Prop :=
  ∀ m, 1 ≤ m → ∀ g ∈ G, M.KH p (m + k) g → ∃ z : Fin N → ℕ, ∀ z', Cong (p ^ (m + k)) z z' →
    InM (mL q₀ d) (p ^ m) (gm (rho M) g - ex C z') ∧
    InM (vL q₀ M.n) (p ^ m) (L.φ (C.emb (zq z')) - M.v g)

variable {C p}

theorem ad_lg (hq : ¬ p ∣ q₀) {h : SuperApproximation.gen Ω} (h1 : Dg (oRep p (SuperApproximation.gen Ω)) 16 h)
    (h2 : M.KH p 16 h) : mmQ (maps L C).ad (lg (oRep p (SuperApproximation.gen Ω)) h) = lgP p M.toModel h := by
  rw [lg_link L.quot hq h1 (h2.G hq)]
  exact Calculus.Ad.mat_ind (mmQ (M.𝔤.ad ∘ₗ L.π)) (Calculus.Ad.adq p M.𝔤 ∘ₗ mvQ L.π)
    (fun y => by simp) _

/-- The core applied to `h = g ^ p ^ E`. -/
theorem core_at {c E s k m : ℕ} (hn : NilLie (radOf Ω L.π) r) (hq : ¬ p ∣ q₀) (hF : (maps L C).Loss c p) (hs : c ≤ s)
    (hk : c ≤ k) (hc : 2 * c + 2 ≤ E + s) (h16 : 16 ≤ E + s) (h16' : 16 ≤ E + m + k)
    (h2 : 2 ≤ E + m) (h1 : 1 ≤ E + s + k) {g : SuperApproximation.gen Ω} (hg : Dg (oRep p (SuperApproximation.gen Ω)) (E + s) (g ^ p ^ E))
    (hH : M.KH p (E + m + k) (g ^ p ^ E)) (hv : Dv (E + s : ℕ) (M.vP p (g ^ p ^ E)))
    (hv' : Dv (E + m : ℕ) (M.vP p (g ^ p ^ E) - (p : ℚ_[p]) ^ E • M.vP p g)) :
    ∃ z : Fin N → ℕ, ∀ z', Cong (p ^ (m + k)) z z' →
      Dp (E + m : ℕ) (oRep p (SuperApproximation.gen Ω) (g ^ p ^ E) - tp p (ex C z') ^ p ^ E) ∧
      InM (vL q₀ M.n) (p ^ m) (L.φ (C.emb (zq z')) - M.v g) := by
  set h := g ^ p ^ E
  have hg16 := hg.mono h16
  have hH16 := hH.mono hq h16'
  have hT : Dp 16 (tp p (glMat (M.τ h)) - 1) :=
    dp_tau (a := 16) hq hH16 (hv.mono (by omega))
  have hlog : (fun i : Fin M.n => plog (tp p (glMat (M.τ h))) i.succ 0) =
      mvQ (maps L C).phi (lg (oRep p (SuperApproximation.gen Ω)) h) :=
    funext (L.log p hq h (deep_iff.2 hg16) (deep_iff.2 hT))
  have hw := log_lowM (k := E + m) (tau_sub_one h) (hT.mono (by omega)) (by omega) (hH.S hq) hv
    (by omega)
  rw [hlog] at hw
  obtain ⟨z, hz⟩ := Maps.core hF hs hk hc h2 (lg_mem (hg.mono (by omega))) (hg.dl (by omega))
    (by rw [ad_lg hq hg16 hH16]; exact dp_lgP (by omega) (hH.G hq)) hw hv'
  refine ⟨z, fun z' hz' => ?_⟩
  obtain ⟨a0, a, b⟩ := hz z' hz'
  refine ⟨?_, (inM_vL_iff hq (sub_mem (C.int_phi z') (M.v_int g)) m).2 ?_⟩
  · change Dp 2 ((p ^ E) • tp p (C.emb (zq z'))) at a0
    change Dp _ (pexp _ - pexp ((p ^ E) • tp p (C.emb (zq z')))) at a
    rwa [(hg.mono (by omega)).ex, ← map_nsmul, pexp_tp hn (nsmul_mem (C.mem _) _)
      (by rwa [map_nsmul]), hn.exp_nsmul (C.mem _), map_pow (tp p)] at a
  · rw [Calculus.Ad.vp_sub]; exact b

theorem inM_ex (hq : ¬ p ∣ q₀) {g : SuperApproximation.gen Ω} {z : Fin N → ℕ} {m : ℕ}
    (h : Dp m (oRep p (SuperApproximation.gen Ω) g - tp p (ex C z))) :
    InM (mL q₀ d) (p ^ m) (gm (rho M) g - ex C z) :=
  (inM_mL_iff hq (sub_mem (gm_mem _ _) (C.int_exp z)) m).2 (by rwa [map_sub])

/-! ### Small primes -/

/-- The depth and loss used at small primes. -/
abbrev smK (c : ℕ) : ℕ := 2 * c + 16

theorem locAt_small {c : ℕ} (hn : NilLie (radOf Ω L.π) r) (hq : ¬ p ∣ q₀)
    (hF : (maps L C).Loss c p) :
    LocAt C p (smK c) (ModelSetup.PO.kO M.toModel (p ^ smK c) ⊓ M.kA (p ^ smK c)) := by
  intro m hm g hg hH
  obtain ⟨z, hz⟩ := core_at (E := 0) (s := 2 * c + 16) (k := 2 * c + 15) (m := m + 1) (g := g)
    hn hq hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by simpa using (ModelSetup.PO.mem_kO hq).1 hg.1)
    (by rw [show 0 + (m + 1) + (2 * c + 15) = m + smK c by unfold smK; omega, pow_zero, pow_one]; exact hH)
    (by simpa using ((KA_iff hq).1 hg.2).2) (by simpa using Dv.zero _)
  refine ⟨z, fun z' hz' => ?_⟩
  obtain ⟨h1, h2⟩ := hz z' (by rwa [show m + 1 + (2 * c + 15) = m + smK c by unfold smK; omega])
  have hd := pow_dvd_pow p m.le_succ
  exact ⟨(inM_ex hq (by simpa using h1)).of_dvd hd, h2.of_dvd hd⟩

/-! ### Large primes -/

/-- The conclusion of `RootC` at one prime. -/
def RootAt (q₀ d p : ℕ) : Prop :=
  ∀ a a' b b' : SMat q₀ d, a * a' = 1 → b * b' = 1 →
    Expansion.Dv p ((a - 1) ^ d) → Expansion.Dv p ((b - 1) ^ d) → ∀ E m : ℕ,
    Expansion.Dv (p ^ (E + m)) (a ^ p ^ E - b ^ p ^ E) → Expansion.Dv (p ^ m) (a - b)

theorem dv_ex (hn : NilLie (radOf Ω L.π) r) (z : Fin N → ℕ) (m : ℕ) :
    Expansion.Dv m ((toS q₀ (ex C z) - 1) ^ d) := by
  have : (toS q₀ (ex C z) - 1) ^ d = 0 := Expansion.sqm_inj (by
    rw [map_pow, map_sub, map_one, map_zero, sqm_toS (C.int_exp z)]
    exact pow_dim ⟨_, hn.exp_pow (C.mem _)⟩)
  rw [this]; exact Expansion.Dv.zero

theorem ex_mul_inv (hn : NilLie (radOf Ω L.π) r) (z : Fin N → ℕ) :
    toS q₀ (ex C z) * toS q₀ (exp (-C.emb (zq z))) = 1 := Expansion.sqm_inj (by
  rw [map_mul, map_one, sqm_toS (C.int_exp z),
    sqm_toS (hn.iu_neg (q₀ := q₀) ⟨C.mem _, C.int_exp z⟩).2]
  exact hn.exp_mul_neg (C.mem _))

theorem orig_iff (hq : ¬ p ∣ q₀) (M : AffModel q₀ d Ω) (g : SuperApproximation.gen Ω) :
    Shared.Orig p g ↔ Expansion.Dv p (rho M g - 1) :=
  (Shared.dv_sub_one_iff (rho M) (Expansion.prime_mem_moduli hp.out hq) g).symm

theorem locAt_large (hn : NilLie (radOf Ω L.π) r) (hq : ¬ p ∣ q₀) (hF : (maps L C).Loss 0 p)
    (hR : RootAt q₀ d p) (hp2 : 2 < p) (hd : d ≤ p) {P : Subgroup (SuperApproximation.gen Ω)}
    (hP : ∀ g ∈ P, ∃ k : ℕ, Shared.Orig p (g ^ p ^ k)) : LocAt C p 0 P := by
  intro m hm g hg hH
  rw [Nat.add_zero] at hH
  have hu : Expansion.Dv p ((rho M g - 1) ^ d) := by
    obtain ⟨k, hk⟩ := hP g hg
    rw [orig_iff hq M, map_pow] at hk
    exact unip_of_pow hq hk
  have h1 : Dg (oRep p (SuperApproximation.gen Ω)) 1 (g ^ p) := by
    have := (dp_sqm_iff hq _ 1).1 (by rw [pow_one]; exact pow_of_unip hq hd hu)
    rw [map_sub, map_pow, map_one, map_sub, map_pow, map_one] at this
    unfold Dg; rwa [map_pow]
  have hD : Dg (oRep p (SuperApproximation.gen Ω)) (17 + 0) (g ^ p ^ 17) := by
    have := dp_pow_ppow le_rfl h1 16
    rwa [← map_pow, ← pow_mul, ← pow_succ'] at this
  have hH1 : M.KH p 1 g := hH.mono hq hm
  have hv' := vP_pow_ppow hq hp2 le_rfl hH1 17
  have hv2 : Dv (17 + m : ℕ) (M.vP p (g ^ p ^ 17) - (p : ℚ_[p]) ^ 17 • M.vP p g) :=
    (vP_pow_ppow hq hp2 hm hH 17).mono (by omega)
  obtain ⟨z, hz⟩ := core_at (E := 17) (s := 0) (k := 0) (m := m) hn hq hF le_rfl le_rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) hD
    (by rw [Nat.add_zero]; exact KH_pow hq (by omega) hH 17)
    (dv_of_sub (hv'.mono (by omega)) (dv_pw' (k := 17) (j := 17) (dv_vP hq g) (by omega))) hv2
  refine ⟨z, fun z' hz' => ⟨?_, (hz z' hz').2⟩⟩
  have h3 := hR (rho M g) (rho M g⁻¹) _ _ (by rw [← map_mul, mul_inv_cancel, map_one])
    (ex_mul_inv hn z') hu (dv_ex hn z' p) 17 m ((dp_sqm_iff hq _ _).2 (by
      rw [map_sub, map_pow, map_pow, sqm_toS (C.int_exp z'), map_sub, map_pow, map_pow]
      have := (hz z' hz').1
      rw [map_pow] at this
      exact this))
  have := inM_iff_dv.2 h3
  rwa [map_sub, sqm_toS (C.int_exp z')] at this

end

end ProductTheory.Ret.Loc
