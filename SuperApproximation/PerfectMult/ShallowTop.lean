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

public import SuperApproximation.PerfectMult.DeepIndependence
public import SuperApproximation.PerfectMult.ShallowNil
public import SuperApproximation.Perfect.VecFillClosed

@[expose] public section

set_option linter.all false

open SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_add sc_sub sc_neg sc_nat dp_plog dp_pexp deep_iff sc_sc_neg)
open Calculus.Ad
open ModelSetup
open ModelSetup.PO
open scoped commutatorElement

namespace SumProduct.PT

noncomputable section

/-!
# The top layer of the shallow radical

At a large prime, every element of `P` that is deep in the Levi factor has a witness in the
radical, and a normal subgroup covering the Levi reduction realizes the top layer through
commutators with pure vectors.
-/

open IsNilpotent (exp log)
open Shared.AffModel (KH KH_iff KH.G KH.S KH.mono IsV sP vP dv_vP dp_sP modp)

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

theorem brkOf_le (W : Submodule ℚ (QMat d)) : brkOf W ≤ bS W W :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact mem_bS hx hy)

theorem exists_nalg (L : AffLink M) : ∃ r, NAlg (radOf Ω L.π) r :=
  let ⟨r, hr⟩ := L.quot.nil
  ⟨r, (radSys L.quot).bS_rad_le, fun l hl h => hr l hl h⟩

/-- A section of `φ`. -/
def sec (L : AffLink M) : QVec M.n →ₗ[ℚ] QMat d := (exists_sec L.surj).choose

theorem sec_mem (L : AffLink M) (w : QVec M.n) : sec L w ∈ radOf Ω L.π :=
  (exists_sec L.surj).choose_spec.1 w

theorem φ_sec (L : AffLink M) (w : QVec M.n) : L.φ (sec L w) = w :=
  (exists_sec L.surj).choose_spec.2 w

section One
variable {p : ℕ} [hp : Fact p.Prime]

variable (p Ω) in
/-- The given embedding. -/
abbrev oF : gen Ω →* PMat p d := oRep p (gen Ω)

theorem sub_sec_mem (L : AffLink M) {x : PMat p d} (hx : x ∈ sp p (radOf Ω L.π)) :
    x - vmQ (sec L) (mvQ L.φ x) ∈ sp p (lc (radOf Ω L.π) 1) := by
  have e := sp_eq (W := radOf Ω L.π) (p := p)
    (mmQ (pj (bS (radOf Ω L.π) (radOf Ω L.π))) ∘ₗ (LinearMap.id - vmQ (sec L) ∘ₗ mvQ L.φ))
    (LinearMap.id - vmQ (sec L) ∘ₗ mvQ L.φ) (fun y hy => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, mvQ_tp, vmQ_vp,
        ← map_sub, mmQ_tp]
      rw [pj_fix (brkOf_le _ ((L.ker _ (sub_mem hy (sec_mem L _))).1
        (by rw [map_sub, φ_sec, sub_self])))]) hx
  exact mem_sp_iff.2 e

theorem isV_pow (hq : ¬ p ∣ q₀) {T : ℕ} {w : PVec p M.n} {g : gen Ω} (h : M.IsV p T w g)
    (k : ℕ) : M.IsV p T (k • w) (g ^ k) := by
  induction k with
  | zero => rw [zero_smul, pow_zero]; exact Shared.AffModel.isV_one hq
  | succ k ih => rw [succ_nsmul, pow_succ]; exact ih.mul hq h

theorem dp_tau (hq : ¬ p ∣ q₀) {T : ℕ} {g : gen Ω} (h : M.KA p T g) :
    Dp T (pRep M.τ p g - 1) := by
  rw [Shared.AffModel.KA, Shared.AffModel.kA_eq (modp hq T), Subgroup.mem_inf] at h
  exact (mem_kfam_pow M.τ M.tau_int hq T g).1 ((redFam_kfam _ _ _ (modp hq T) g).2
    ((Shared.AffModel.redFam_rker _ _ (modp hq T) g).1 h.2))

theorem tau_v (g : gen Ω) (i : Fin M.n) :
    (pRep M.τ p g - 1) i.succ 0 = M.vP p g i := by
  rw [pRep_apply, M.τ_eq, Matrix.sub_apply, Matrix.one_apply_ne (Fin.succ_ne_zero i), sub_zero]
  rfl

theorem φ_link (L : AffLink M) (hq : ¬ p ∣ q₀) {g : gen Ω} (h1 : Dg (oF Ω p) 16 g)
    (h2 : Dp (16 : ℕ) (pRep M.τ p g - 1)) :
    mvQ L.φ (lg (oF Ω p) g) = fun i => plog (pRep M.τ p g) i.succ 0 :=
  funext fun i => (L.log p hq g (deep_iff.2 h1) (deep_iff.2 h2) i).symm

theorem dv_of_sc {D m : ℕ} {i j : ℤ} {x : PVec p D} (h : Dv j ((p : ℚ_[p]) ^ (m : ℤ) • x))
    (hj : m + i ≤ j) : Dv i x := (dv_zpow_iff (m : ℤ)).1 (h.mono hj)

/-- The data at one large prime. -/
structure Sh (L : AffLink M) (r p : ℕ) [Fact p.Prime] (n m B c₀ : ℕ) (P : Subgroup (gen Ω)) :
    Prop where
  hq : ¬ p ∣ q₀
  hm : 16 ≤ m
  hn : n + 1 ≤ m
  hK : trK d (n + m) < p
  ctx : Ctx (oF Ω p) (radOf Ω L.π) r
  levi : LeviAt M.toModel B p P
  hB : B < p
  hc₀ : 0 < c₀ ∧ c₀ < p
  fill : ∀ w : Fin M.n → ℤ, ∃ g, M.IsVec (p ^ (m + n)) (fun i => (c₀ : ℚ) * w i) g
  un : ∀ i x, Dp i x → Dv i (mvQ (p := p) (un M.𝔤) x)
  σ : ∀ i x, Dv i x → Dp i (vmQ (p := p) (radSys L.quot).σ x)
  φ : ∀ i x, Dp i x → Dv i (mvQ (p := p) L.φ x)
  sc' : ∀ i x, Dv i x → Dp i (vmQ (p := p) (sec L) x)

namespace Sh
variable {L : AffLink M} {r n m B c₀ : ℕ} {P : Subgroup (gen Ω)} (A : Sh L r p n m B c₀ P)
  {g : gen Ω} {x y : PMat p d}

theorem lam_eq (g : gen Ω) : sc m (lam m (oF Ω p g)) = lg (oF Ω p) (g ^ p ^ m) := by
  rw [sc_lam, lg, map_pow]

include A

theorem mvQ_lam {D : ℕ} (f : QMat d →ₗ[ℚ] QVec D) (g : gen Ω) :
    (p : ℚ_[p]) ^ ((m : ℕ) : ℤ) • mvQ f (lam m (oF Ω p g)) = mvQ f (lg (oF Ω p) (g ^ p ^ m)) := by
  rw [← lam_eq, sc, map_smul]

/-- Every element of `P` deep in the Levi factor has a witness close to its logarithm. -/
theorem wit (hg : g ∈ P) (hK : M.KH p (m + n) g) :
    Dg (oF Ω p) m (g ^ p ^ m) ∧ ∃ x, Wt (oF Ω p) (radOf Ω L.π) n 0 g x ∧
      Dp n (lam m (oF Ω p g) - x) := by
  obtain ⟨k, hk⟩ := A.levi.2.2.2.2.2.2 g hg
  have hm := A.hm
  have hn := A.hn
  obtain ⟨h1, -, h3⟩ := lam_spec (n := n) (by omega) A.hK (A.ctx.int g)
    (dp_pow_of_order _ (oInt M.toModel) A.hq
      ((mem_kfam _ _ (Expansion.prime_mem_moduli hp.out A.hq) _).2 hk))
  have h1' : Dg (oF Ω p) m (g ^ p ^ m) := by rw [Dg, map_pow]; exact h1
  have hG : DpG p M.toModel (m + n : ℕ) (g ^ p ^ m) := KH.G A.hq (pow_mem hK _)
  have hL : Dv n (mvQ L.π (lam m (oF Ω p g))) := by
    refine dv_of_sc (m := m) ?_ (j := (m + n : ℕ)) (by omega)
    rw [A.mvQ_lam, ← unq_adq (mvQ L.π _), ← lg_link L.quot A.hq (h1'.mono hm) (hG.mono (by omega))]
    exact A.un _ _ (dp_lgP (by omega) hG)
  have hmem : lam m (oF Ω p g) ∈ sp p (lieQ (gen Ω)) := by
    rw [lam, ← map_pow]; exact sc_mem _ (lg_mem (h1'.mono (by omega)))
  have hx := (radSys L.quot).sub_mem_sp hmem
  have e : Dp n (lam m (oF Ω p g) - (lam m (oF Ω p g) -
      vmQ (radSys L.quot).σ (mvQ L.π (lam m (oF Ω p g))))) := by
    rw [sub_sub_cancel]; exact A.σ _ _ hL
  obtain ⟨x0, x1⟩ := h3 _ (A.ctx.alg.nilLie.nilp hx) e
  exact ⟨h1', _, ⟨hx, x0, x1⟩, e⟩

/-- The vector part of the logarithm is the vector of `g`. -/
theorem φ_lam (h1 : Dg (oF Ω p) m (g ^ p ^ m)) (hK : M.KH p (m + n) g) :
    Dv n (mvQ L.φ (lam m (oF Ω p g)) - M.vP p g) := by
  have hm := A.hm
  have hn := A.hn
  have hv : Dv (m + n : ℕ) (M.vP p (g ^ p ^ m) - (p ^ m) • M.vP p g) :=
    (isV_pow A.hq (w := M.vP p g) ⟨hK, by rw [sub_self]; exact Dv.zero _⟩ (p ^ m)).2
  have hs : (p ^ m) • M.vP p g = (p : ℚ_[p]) ^ ((m : ℕ) : ℤ) • M.vP p g := by
    rw [zpow_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [hs] at hv
  have hvm : Dv m (M.vP p (g ^ p ^ m)) := dv_of_sub (hv.mono (by omega))
    (((dv_zpow_iff (m : ℤ)).2 (dv_vP A.hq g)).mono (by omega))
  have ht : Dp m (pRep M.τ p (g ^ p ^ m) - 1) := dp_tau A.hq
    ((Shared.AffModel.KA_iff A.hq).2 ⟨KH.mono A.hq (pow_mem hK _) (by omega), hvm⟩)
  have e := φ_link L A.hq (h1.mono hm) (ht.mono (by omega))
  have hr : Dv (m + n : ℕ) ((fun i => plog (pRep M.τ p (g ^ p ^ m)) i.succ 0) -
      M.vP p (g ^ p ^ m)) := fun i => by
    rw [Pi.sub_apply, ← tau_v]
    exact ((Calculus.dp_plog_rem (by omega) ht).mono (j := (m + n : ℕ)) (by omega)) i.succ 0
  refine dv_of_sc (m := m) ?_ (j := (m + n : ℕ)) (by omega)
  rw [smul_sub, A.mvQ_lam, e]
  exact dv_trans hr hv

/-- Pure vectors in `P`. -/
theorem vec {w : PVec p M.n} (hw : Dv 0 w) : ∃ u ∈ P, M.IsV p (m + n) w u := by
  have := A.levi.1
  have := A.levi.2.1
  obtain ⟨E, hE⟩ : ∃ E, E = B.factorial * c₀ := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Nat.mul_pos (Nat.factorial_pos _) A.hc₀.1
  have hcop : E.Coprime p := by
    rw [hE]
    refine Nat.Coprime.mul_left (hp.out.coprime_iff_not_dvd.2 fun h => ?_).symm
      (hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt A.hc₀.1 A.hc₀.2)).symm
    exact absurd (hp.out.dvd_factorial.1 h) (by have := A.hB; omega)
  have hEne : (E : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hE0.ne'
  obtain ⟨z, hz⟩ := exists_nat_dv ((Dv.smul (ds_inv_coprime hcop) hw).mono (j := 0) (by omega))
    (m + n)
  obtain ⟨u, hu, hu'⟩ := A.fill fun i => z i
  have hu1 : M.IsV p (m + n) ((c₀ : ℚ_[p]) • fun i => (z i : ℚ_[p])) u := ⟨hu, fun i => by
    have hi : (((c₀ : ℚ) * ((z i : ℤ) : ℚ) : ℚ)) ∈ Expansion.sint q₀ := by
      push_cast; exact mul_mem (natCast_mem _ _) (natCast_mem _ _)
    have := (dvdS_iff_ds A.hq (sub_mem (M.v_int u i) hi) (m + n)).1 (hu' i)
    push_cast at this
    exact this⟩
  refine ⟨u ^ B.factorial, pow_fact_mem A.levi.2.2.2.1
    (Expansion.mker_anti M.toModel (modp A.hq _) (dvd_pow_self p (by have := A.hm; omega))
      (Shared.AffModel.kH_le_ker (modp A.hq _) hu)), (isV_pow A.hq hu1 _).congr A.hq ?_⟩
  have e : B.factorial • (c₀ : ℚ_[p]) • (fun i => (z i : ℚ_[p])) - w =
      (E : ℚ_[p]) • ((fun i => (z i : ℚ_[p])) - (E : ℚ_[p])⁻¹ • w) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hEne, one_smul, ← Nat.cast_smul_eq_nsmul ℚ_[p],
      smul_smul, hE, Nat.cast_mul]
  rw [e]
  exact dv_nat (dv_symm hz) E

variable {D : Subgroup (gen Ω)}

/-- Realizability depends only on the vector part. -/
theorem transfer (hy : y ∈ A.ctx.rl D n 0) (hx : x ∈ sp p (radOf Ω L.π)) (hx0 : Dp 0 x)
    (h : Dv n (mvQ L.φ (y - x))) : x ∈ A.ctx.rl D n 0 := by
  obtain ⟨y1, -, g, g1, z, w, e⟩ := hy
  set t := vmQ (sec L) (mvQ L.φ (y - x))
  have ht : Dp n t := A.sc' _ _ h
  have w2 := A.ctx.pert w (sub_mem w.mem (show t ∈ sp p (radOf Ω L.π) from vmQ_mem (sec_mem L) _))
    (w.int.sub (ht.mono (by omega))) (by rwa [sub_sub_cancel])
  refine ⟨hx, hx0, g, g1, _, w2, ?_⟩
  have := add_mem e (sub_sec_mem L (sub_mem y1 hx))
  rwa [show z - y + (y - x - t) = z - t - x by abel] at this

/-- A pure vector in `D` realizes its vector part. -/
theorem rl_of {w : PVec p M.n} (hD : g ∈ D) (hg : g ∈ P) (hv : M.IsV p (m + n) w g)
    (hx : x ∈ sp p (radOf Ω L.π)) (hx0 : Dp 0 x) (hw : Dv n (w - mvQ L.φ x)) :
    x ∈ A.ctx.rl D n 0 := by
  obtain ⟨h1, y, wy, e⟩ := A.wit hg hv.1
  refine A.transfer ⟨wy.mem, wy.int, g, hD, y, wy, by simp⟩ hx hx0 ?_
  rw [map_sub]
  have e' := A.φ _ _ e.symm
  rw [map_sub] at e'
  exact dv_trans e' (dv_trans (A.φ_lam h1 hv.1) (dv_trans (hv.2.mono (by omega)) hw))

/-- Realizing the top layer from a fixed certificate. -/
theorem top [D.Normal] {N : ℕ} {c : Fin N → ℚ} {G : Fin N → gen Ω}
    (hG : ∑ k, c k • (M.S (G k) - 1) = 1) (hc : ∀ k, Ds 0 (c k : ℚ_[p]))
    (hcov : KCovers (M.kH (p ^ (m + n))) D) (hx : x ∈ sp p (radOf Ω L.π)) (hx0 : Dp 0 x) :
    x ∈ A.ctx.rl D n 0 := by
  have := A.levi.1
  set w := mvQ L.φ x
  have hw : Dv 0 w := A.φ _ _ hx0
  choose u hu hu' using fun k => A.vec ((Dv.smul (hc k) hw).mono (j := 0) (by omega))
  choose h hh hh' using fun k => hcov (G k)
  have hsum : ∑ k, (M.sP p (G k) - 1) *ᵥ ((c k : ℚ_[p]) • w) = w := by
    have e := congrArg (tp p) hG
    rw [map_sum, map_one] at e
    conv_rhs => rw [← one_mulVec w, ← e, sum_mulVec]
    refine sum_congr rfl fun k _ => ?_
    rw [tp_smul, map_sub, map_one, smul_mulVec, mulVec_smul]; rfl
  have hk : ∀ k, M.IsV p (m + n) ((M.sP p (G k) - 1) *ᵥ ((c k : ℚ_[p]) • w)) ⁅h k, u k⁆ :=
    fun k => ((hu' k).comm A.hq (h k)).congr A.hq (by
      have e1 : M.sP p (G k) - M.sP p (h k) = M.sP p (h k) * (M.sP p ((h k)⁻¹ * G k) - 1) := by
        rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]
      rw [← sub_mulVec, sub_sub_sub_cancel_right, ← neg_sub, e1, neg_mulVec]
      exact dv_neg (dv_mv ((dp_sP A.hq _).mul' (KH.S A.hq (hh' k)) (k := (m + n : ℕ))
        (by omega)) ((Dv.smul (hc k) hw).mono (j := 0) (by omega)) (by omega)))
  have hP : ∀ k, ⁅h k, u k⁆ ∈ P := fun k => by
    rw [commutatorElement_def]; exact mul_mem (this.conj_mem _ (hu k) _) (inv_mem (hu k))
  have := IsV.prod A.hq _ _ hk
  rw [hsum] at this
  exact A.rl_of (prod_mem' fun k => Expansion.comm_mem_left (hh k) _) (prod_mem' hP) this hx hx0
    (by rw [sub_self]; exact Dv.zero _)

end Sh
end One


/-! ### Covering -/

section Grp
variable {G : Type} [Group G]

theorem mem_of_two {C P K : Subgroup G} [C.Normal] {p E : ℕ} (hE : E.Coprime p)
    (hP : KCovers P C) (hpow : ∀ u ∈ P, ∃ j, u ^ p ^ j ∈ C)
    (hE' : ∀ k ∈ K, k ^ E ∈ P) (hint : ∀ u ∈ P, u ∈ K → u ∈ C) {k : G} (hk : k ∈ K) : k ∈ C := by
  obtain ⟨b, hb, hu⟩ := hP k
  obtain ⟨j, hj⟩ := hpow _ hu
  have e1 : (k : G ⧸ C) = ((b⁻¹ * k : G) : G ⧸ C) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff b).2 hb, inv_one,
      one_mul]
  have d1 : orderOf (k : G ⧸ C) ∣ p ^ j := orderOf_dvd_of_pow_eq_one (by
    rw [e1, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hj)
  have d2 : orderOf (k : G ⧸ C) ∣ E := orderOf_dvd_of_pow_eq_one (by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (hint _ (hE' k hk) (pow_mem hk _)))
  exact (QuotientGroup.eq_one_iff k).1 (orderOf_eq_one_iff.1
    (Nat.eq_one_of_dvd_coprimes (hE.pow_right j) d2 d1))

/-- If `C` covers both `P` and `K` and contains their intersection, where `P` is a `p`-group
modulo `C` and `K` has exponent prime to `p` modulo `P`, then `C` is everything. -/
theorem eq_top_of_two {C P K : Subgroup G} [C.Normal] {p E : ℕ} (hE : E.Coprime p)
    (hP : KCovers P C) (hK : KCovers K C) (hpow : ∀ u ∈ P, ∃ j, u ^ p ^ j ∈ C)
    (hE' : ∀ k ∈ K, k ^ E ∈ P) (hint : ∀ u ∈ P, u ∈ K → u ∈ C) : ⊤ ≤ C := fun g _ => by
  obtain ⟨a, ha, hk⟩ := hK g
  simpa using mul_mem ha (mem_of_two hE hP hpow hE' hint hk)

/-- Lifting a cover through a central extension. -/
theorem covers_central {K J H : Subgroup G} [K.Normal] [J.Normal] [H.Normal]
    (hc : ∀ g ∈ K, ∀ h, ⁅g, h⁆ ∈ J) (hperf : commutator G ⊔ J = ⊤) (hH : KCovers K H) :
    KCovers J (⁅H, H⁆ : Subgroup G) :=
  Expansion.kcovers_iff_sup.2 (top_le_iff.1 (hperf.ge.trans (sup_le
    (ModelSetup.comm_le_of_central (D := ⊤) hc (Expansion.kcovers_iff_sup.1 hH).ge) le_sup_right)))

end Grp

theorem coprime_fact {p B : ℕ} (hp : p.Prime) (hB : B < p) : B.factorial.Coprime p :=
  (hp.coprime_iff_not_dvd.2 fun h => absurd (hp.dvd_factorial.1 h) (by omega)).symm

/-- The commutator subgroup covers the adjoint reduction modulo powers of large primes. -/
theorem lrg_perf (hS : StrongC) (hLa : LayersC) (M : Model q₀ d Ω) :
    Lrg fun p _ => ¬ p ∣ q₀ → ∀ T, commutator (gen Ω) ⊔ M.ker (p ^ T) = ⊤ := by
  obtain ⟨p₀, hI⟩ := exists_indep_cover (M := M) hS hLa
  refine ⟨p₀ + 1, fun p hp hlt hq T => ?_⟩
  have := Expansion.mker_normal M (pow_mem_moduli hp.out hq T)
  exact Expansion.kcovers_iff_sup.1 (covers_mono (hI ⊤ ∅ {p} 0 (fun _ h => absurd h (notMem_empty _))
    (fun r hr => by rw [mem_singleton.1 hr]; exact ⟨hp.out, hq, by omega⟩) (disjoint_empty_left _)
    (fun r hr => by rw [mem_singleton.1 hr, Subgroup.index_top]; omega) 0 T)
    (iInf₂_le p (mem_singleton_self p)) (Subgroup.commutator_mono le_top le_top))

/-- At large primes, the derived group of a normal subgroup covering the adjoint reduction
modulo `p ^ (n + 17 + n)` covers the reduction modulo `p ^ n` in the given embedding. -/
theorem lrg_cover (hS : StrongC) (hLa : LayersC) (L : AffLink M) (n : ℕ) :
    Lrg fun p _ => ¬ p ∣ q₀ → ∀ (H : Subgroup (gen Ω)) [H.Normal],
      KCovers (M.ker (p ^ (n + 17 + n))) H → ⊤ ≤ ⁅H, H⁆ ⊔ kO M.toModel (p ^ n) := by
  obtain ⟨r, hr⟩ := exists_nalg L
  obtain ⟨B, hB⟩ := L.levi
  obtain ⟨c₀, hc₀, hfill⟩ := ModelSetup.vecFill' q₀ d Ω M
  obtain ⟨_, _, henv, -⟩ := M.gen_f
  obtain ⟨N, c, G, hG, -⟩ := Expansion.exists_comb_dense M henv 0
  refine ((Lrg.lt (trK d (n + (n + 17)) + d + B + c₀ + M.c)).and ((lrg_fill hr).and
    ((lrg_mvQ (un M.𝔤)).and ((lrg_vmQ (radSys L.quot).σ).and ((lrg_mvQ L.φ).and
    ((lrg_vmQ (sec L)).and ((Lrg.all fun k => lrg_rat (c k)).and
      (lrg_perf hS hLa M.toModel)))))))).imp ?_
  rintro p hp ⟨hlt, hF, u1, u2, u3, u4, hc, hperf⟩ hq H _ hH
  have hbig : ¬ p ∣ M.c := Nat.not_dvd_of_pos_of_lt M.c_mem.1 (by omega)
  obtain ⟨P, hP⟩ := hB p hp.out hq hbig
  have hT := pow_mem_moduli hp.out hq (n + 17 + n)
  have hN := pow_mem_moduli hp.out hq n
  have A : Sh L r p n (n + 17) B c₀ P :=
    ⟨hq, by omega, by omega, by omega, ⟨hr, by omega, dp_pRep _ (oInt M.toModel) hq⟩, hP,
      by omega, ⟨hc₀, by omega⟩, hfill _ hT, u1, u2, u3, u4⟩
  have := hP.1
  have := hP.2.1
  have := Expansion.mker_normal M.toModel hT
  have := M.famH.normal _ hT
  have fam := fam_kfam (gen Ω).subtype (oInt M.toModel)
  have := fam.normal _ hN
  have hle : M.ker (p ^ (n + 17 + n)) ≤ M.ker p :=
    Expansion.mker_anti M.toModel hT (dvd_pow_self p (by omega))
  have hC2 := hperf hq (n + 17 + n)
  have cP := covers_central (fun g hg => hP.2.2.2.2.1 g (hle hg))
    (hP.2.2.2.2.2.1 (top_le_iff.1 (hC2.ge.trans (sup_le_sup_left hle _)))) hH
  have cK := covers_central (M.central p _ hp.out hq hbig)
    (M.perfect p _ hp.out hq hbig hC2) hH
  have hfill' := hF (oF Ω p) A.ctx.int ⁅H, H⁆ n fun x hx h0 => A.top hG hc cK hx h0
  have hBp : B < p := A.hB
  refine eq_top_of_two (coprime_fact hp.out hBp) (covers_mono cP le_rfl le_sup_left)
    (covers_mono cK le_rfl le_sup_left) (fun u hu => ?_)
    (fun k hk => pow_fact_mem hP.2.2.2.1 (hle (Shared.AffModel.kH_le_ker hT hk)))
    fun u hu hk => ?_
  · obtain ⟨k, hk⟩ := hP.2.2.2.2.2.2 u hu
    refine ⟨k + n, Subgroup.mem_sup_right ?_⟩
    rw [pow_add, pow_mul]
    exact pow_mem_kfam _ (oInt M.toModel) hp.out hq
      ((origFam M.toModel _ (Expansion.prime_mem_moduli hp.out hq) _).2 hk) n
  · obtain ⟨-, x, w, -⟩ := A.wit hu hk
    obtain ⟨h, hh, e⟩ := hfill' u x w
    exact mul_mem_sup' hh ((mem_kO hq).2 e)

end

end SumProduct.PT
