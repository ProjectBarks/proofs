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

public import SuperApproximation.Adjoint.OpenMain
public import SuperApproximation.Multiplicity.Link

/-!
# Heisenberg witnesses at large exponents
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Mu

open Finset Matrix
open SuperApproximation (gen)
open Shared (QMat QVec PMat toP IntV LieModel Model moduli Linked pexp plog DvdS
  pow_mem_moduli prime_of_mem_pf)
open Calculus (Dp deep_iff dp_pexp dp_plog_sub plog_pexp plog_comm sc dp_sc sc_nat sc_sc
  sc_sub sc_sum br_sc_left br_sc_right br_sub_left br_sub_right p_ne)
open Calculus.Ad (EvB PVec vp Dv Ds Unif unif_mat unif_vec unif_MV gP lgP DpG adq unq Vq
  adq_vp adq_unq adq_br dp_adq mem_ker_iff dp_lgP pexp_lgP lgP_mem lgP_inv lgP_pow lgP_prod
  dpG_inv_mul_iff dpG_of_lgP exists_nat_mulV intV_nat dv_pow_iff dv_zpow_iff ds_inv_coprime
  prod_mem_moduli coprime_prod_primes factorization_prod_pow fact_le_self)
open Calculus renaming br → lb
open Calculus.Ad renaming tp → tm
open scoped commutatorElement

noncomputable section

/-! ### Decomposition into brackets -/

theorem exists_brackets (𝔤 : LieModel) : ∃ (r L : ℕ) (a : Fin r → QVec 𝔤.D),
    ∀ (p : ℕ) [Fact p.Prime], (∀ k, Dv (-L) (vp p (a k))) ∧
      ∀ (i : ℤ) (X : PMat p 𝔤.D), X ∈ Vq p 𝔤 → Dp i X →
        ∃ w : Fin r → PVec p 𝔤.D, (∀ k, Dv (i - L) (w k)) ∧
          ∑ k, lb (adq p 𝔤 (vp p (a k))) (adq p 𝔤 (w k)) = X := by
  obtain ⟨R, r, z, f, h⟩ := Calculus.Ad.exists_decomp 𝔤
  set W : Fin r → QMat 𝔤.D := fun k => (List.ofFn fun l => 𝔤.ad (f k l)).prod
  obtain ⟨L, hL⟩ := EvB.get (((Unif.all fun k => unif_vec (z k)).and
    ((Unif.all fun k => unif_mat (W k)).and (unif_MV (Calculus.Ad.un 𝔤)))).scale 2 0
    (Q := fun c p _ => (∀ k, Dv (-c) (vp p (z k))) ∧ ∀ (i : ℤ) (X : PMat p 𝔤.D), Dp i X →
      ∀ k, Dv (i - c) (tm p (W k) *ᵥ unq p 𝔤 X))
    fun c c' p _ hc ⟨h1, h2, h3⟩ => ⟨fun k => (h1 k).mono (by omega), fun i X hX k =>
      (Dv.mulVec' (h2 k) (h3 i X hX)).mono (by omega)⟩)
  refine ⟨r, L, z, fun p _ => ⟨(hL p).1, fun i X hV hX => ⟨_, (hL p).2 i X hX, ?_⟩⟩⟩
  simp_rw [← adq_br, ← map_sum, mulVec_mulVec, adq_vp, ← map_mul, ← sum_mulVec, ← map_sum]
  rw [show ∑ k, 𝔤.ad (z k) * W k = 1 from h, map_one, one_mulVec, adq_unq hV]

/-! ### Realization -/

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- Every vector of depth `A` is approximated modulo `p^n` by the logarithm of an element
of `D`. -/
def Realizes (p : ℕ) [Fact p.Prime] (M : Model q₀ d Ω) (D : Subgroup (gen Ω)) (A n : ℕ) : Prop :=
  ∀ v : PVec p M.𝔤.D, Dv A v → ∃ g ∈ D, DpG p M A g ∧ Dp n (lgP p M g - adq p M.𝔤 v)

theorem dvdS_nat {m k : ℕ} (h : m ∣ k) : DvdS q₀ m (k : ℚ) := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨l, ⟨0, by simp⟩, by simp⟩

theorem dpG_near {p : ℕ} [Fact p.Prime] {M : Model q₀ d Ω} {g : gen Ω} {x : QVec M.𝔤.D}
    {a n : ℕ} (ha : 2 ≤ a) (han : a ≤ n) (hx : Dv a (vp p x))
    (hg : Shared.Deep n (toP p (M.A g) - pexp (toP p (M.𝔤.ad x)))) :
    DpG p M a g ∧ Dp n (lgP p M g - adq p M.𝔤 (vp p x)) := by
  rw [deep_iff, ← Calculus.Ad.tp_eq, ← Calculus.Ad.tp_eq, ← adq_vp, ← Calculus.Ad.gP_apply] at hg
  have hX := dp_adq hx
  have hX2 : Dp 2 (adq p M.𝔤 (vp p x)) := hX.mono (by omega)
  have he := dp_pexp (by omega) hX
  have hg' : DpG p M a g := by
    unfold DpG
    rw [← sub_add_sub_cancel _ (pexp (adq p M.𝔤 (vp p x)))]
    exact (hg.mono (by omega)).add he
  refine ⟨hg', ?_⟩
  have := dp_plog_sub (hg'.mono (b := 2) (by omega)) (dp_pexp le_rfl hX2) hg
  rwa [plog_pexp hX2] at this

/-- The openness statement at one model. -/
def OpenAt (M : Model q₀ d Ω) (c : ℕ) : Prop :=
  ∀ q ∈ moduli q₀, ∀ x : QVec M.𝔤.D, IntV x →
    (∀ p ∈ q.primeFactors, ∀ i, DvdS q₀ (p ^ (16 + c.factorization p)) (x i)) →
    ∃ g : gen Ω, ∀ (p : ℕ) [Fact p.Prime], p ∣ q →
      Shared.Deep (q.factorization p) (toP p (M.A g) - pexp (toP p (M.𝔤.ad x)))

theorem realizes {M : Model q₀ d Ω} {c q p A n : ℕ} [hp : Fact p.Prime] (hO : OpenAt M c)
    (hq : q ∈ moduli q₀) (hpq : p ∈ q.primeFactors) (hA : 16 + c ≤ A) (hAn : A ≤ n) :
    Realizes p M (loc M.ker q p ⊓ M.ker p) A n := by
  intro v hv
  have hP : ∀ s ∈ q.primeFactors, s.Prime ∧ ¬ s ∣ q₀ := fun s hs => prime_of_mem_pf hq hs
  set E := q + n + 16 + c with hE
  set I := q.primeFactors.erase p
  set R := ∏ s ∈ I, s ^ E with hR
  have hI : ∀ s ∈ I, s.Prime ∧ s ≠ p := fun s hs =>
    ⟨(hP s (mem_of_mem_erase hs)).1, ne_of_mem_erase hs⟩
  have hRc : R.Coprime p := coprime_prod_primes hp.out hI
  have hR0 : (R : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2
    (prod_pos fun s hs => pow_pos (hI s hs).1.pos _).ne'
  have hv' : Dv A ((R : ℚ_[p])⁻¹ • v) := ((Dv.smul (ds_inv_coprime hRc) hv)).mono (by omega)
  obtain ⟨m, hm⟩ := exists_nat_mulV A E hv'
  set N : Fin M.𝔤.D → ℕ := fun i => R * p ^ A * m i with hN
  set x : QVec M.𝔤.D := fun i => (N i : ℚ)
  have hxp : vp p x = (R : ℚ_[p]) • ((p : ℚ_[p]) ^ A • fun a => (m a : ℚ_[p])) := by
    ext i; simp [x, N, mul_assoc]
  have hdvd : ∀ s ∈ q.primeFactors, ∀ i, s ^ (16 + c.factorization s) ∣ N i := fun s hs i => by
    have hc := fact_le_self c s
    refine Dvd.dvd.mul_right ?_ _
    by_cases e : s = p
    · subst e; exact (pow_dvd_pow s (by omega)).mul_left _
    · exact ((pow_dvd_pow s (by omega)).trans
        (dvd_prod_of_mem (fun s => s ^ E) (mem_erase.2 ⟨e, hs⟩))).mul_right _
  set Q := ∏ s ∈ q.primeFactors, s ^ E
  have hQf : ∀ s ∈ q.primeFactors, Q.factorization s = E := fun s hs =>
    factorization_prod_pow (fun _ => E) (fun s hs => (hP s hs).1) hs
  have hQd : ∀ s ∈ q.primeFactors, s ∣ Q := fun s hs =>
    (dvd_pow_self s (by omega)).trans (dvd_prod_of_mem (fun s => s ^ E) hs)
  obtain ⟨g, hg⟩ := hO Q (prod_mem_moduli _ _ hP) x (intV_nat N) fun s hs i => by
    obtain ⟨hs1, hs2, -⟩ := Nat.mem_primeFactors.1 hs
    obtain ⟨t, ht, hst⟩ := (hs1.prime.dvd_finsetProd_iff _).1 hs2
    rw [(Nat.prime_dvd_prime_iff_eq hs1 (hP t ht).1).1 (hs1.dvd_of_dvd_pow hst)]
    exact dvdS_nat (hdvd t ht i)
  have hgp := hg p (hQd p hpq)
  rw [hQf p hpq] at hgp
  have hdiff : Dp n (lgP p M g - adq p M.𝔤 v) ∧ DpG p M A g := by
    have hxd : Dv A (vp p x) := by
      rw [hxp]
      exact (Dv.smul (Ds.nat R) (((dv_pow_iff A).2 fun a => Ds.nat (m a)).mono (j := A)
        (by omega))).mono (by omega)
    obtain ⟨h1, h2⟩ := dpG_near (by omega) (by omega) hxd hgp
    refine ⟨(h2.mono (by omega)).trans ?_, h1⟩
    rw [← map_sub, hxp]
    have h3 : Dv (A + E : ℕ) (v - (R : ℚ_[p]) • ((p : ℚ_[p]) ^ A • fun a => (m a : ℚ_[p]))) := by
      have := Dv.smul (Ds.nat R) hm
      rw [smul_sub, smul_inv_smul₀ hR0] at this
      exact this.mono (by push_cast; omega)
    rw [← neg_sub, map_neg]
    exact ((dp_adq (𝔤 := M.𝔤) h3).neg).mono (j := n) (by omega)
  refine ⟨g, ⟨mem_loc.2 fun s hs hne => ?_, ?_⟩, hdiff.2, hdiff.1⟩
  · have : Fact s.Prime := ⟨(hP s hs).1⟩
    have hgs := hg s (hQd s hs)
    rw [hQf s hs] at hgs
    have hxs : Dv E (vp s x) := fun i => by
      have hd : s ^ E ∣ N i :=
        ((dvd_prod_of_mem (fun s => s ^ E) (mem_erase.2 ⟨hne, hs⟩)).mul_right _).mul_right _
      obtain ⟨l, hl⟩ := hd
      change Ds E ((N i : ℚ) : ℚ_[s])
      rw [hl]
      simpa using (Calculus.Ad.ds_pow (p := s) E).mul (Ds.nat l)
    exact (mem_ker_iff (hP s hs).2 _).2 ((dpG_near (by omega) le_rfl hxs hgs).1.mono
      (by have := fact_le_self q s; omega))
  · have := k_anti (M := M) hp.out (hP p hpq).2 (a := 1) (b := A) (by omega)
      ((mem_ker_iff (hP p hpq).2 _).2 hdiff.2)
    rwa [pow_one] at this

/-! ### The witness -/

section Prime
variable {p : ℕ} [hp : Fact p.Prime] {M : Model q₀ d Ω} {g h : gen Ω}

theorem lgP_comm_sub (hq : ¬ p ∣ q₀) {a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hg : DpG p M a g)
    (hh : DpG p M b h) :
    Dp (a + b + min a b - 4) (lgP p M ⁅g, h⁆ - lb (lgP p M g) (lgP p M h)) := by
  have hg2 := hg.mono ha
  have hh2 := hh.mono hb
  have := plog_comm ha hb (dp_lgP ha hg) (dp_lgP hb hh)
  rwa [← lgP_inv hg2, ← lgP_inv hh2, pexp_lgP hg2, pexp_lgP hh2, pexp_lgP (hg2.inv hq),
    pexp_lgP (hh2.inv hq), ← map_mul, ← map_mul, ← map_mul] at this

theorem lgP_pow_sc (hg : DpG p M 2 g) (t : ℕ) : lgP p M (g ^ p ^ t) = sc t (lgP p M g) := by
  rw [lgP_pow hg, sc_nat, Nat.cast_smul_eq_nsmul]

theorem adq_sc (i : ℤ) (v : PVec p M.𝔤.D) :
    adq p M.𝔤 ((p : ℚ_[p]) ^ i • v) = sc i (adq p M.𝔤 v) := map_smul _ _ _

theorem dp_br_sub {a b n : ℤ} {X X' Y Y' : PMat p M.𝔤.D} (hX : Dp n (X - X'))
    (hY : Dp n (Y - Y')) (hYd : Dp b Y) (hXd : Dp a X') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Dp n (lb X Y - lb X' Y') := by
  rw [show lb X Y - lb X' Y' = lb (X - X') Y + lb X' (Y - Y') by
    rw [br_sub_left, br_sub_right]; abel]
  exact ((hX.br hYd).mono (by omega)).add ((hXd.br hY).mono (by omega))

variable (hq : ¬ p ∣ q₀)
include hq

/-- One pair of a deep Heisenberg configuration. -/
theorem deep_pair {D : Subgroup (gen Ω)} {A n t L : ℕ} (hR : Realizes p M D A n)
    (hA0 : 2 ≤ A) (hA : A ≤ 4 * t) (ht : 2 * L + 30 ≤ t) (hn : 10 * t ≤ n) (hn' : n < 10 * t + 10)
    {a w : PVec p M.𝔤.D} (ha : Dv (-L) a) (hw : Dv ((n - 1 : ℕ) - L) w) :
    ∃ x ∈ D, ∃ y ∈ D, x ∈ M.ker (p ^ (4 * t)) ∧ y ∈ M.ker (p ^ (4 * t)) ∧
      DpG p M (8 * t : ℕ) (⁅x, y⁆ ^ p ^ t) ∧
      Dp n (lgP p M (⁅x, y⁆ ^ p ^ t) - lb (adq p M.𝔤 a) (adq p M.𝔤 w)) := by
  set i : ℤ := ((4 * t + L : ℕ) : ℤ)
  set j : ℤ := -((5 * t + L : ℕ) : ℤ)
  have h1 : Dv (4 * t : ℕ) ((p : ℚ_[p]) ^ i • a) := ((dv_zpow_iff i).2 ha).mono (by omega)
  have h2 : Dv (4 * t : ℕ) ((p : ℚ_[p]) ^ j • w) := ((dv_zpow_iff j).2 hw).mono (by omega)
  obtain ⟨x, hx, hxd, hxe⟩ := hR _ (h1.mono (by omega))
  obtain ⟨y, hy, hyd, hye⟩ := hR _ (h2.mono (by omega))
  have hxd' : DpG p M (4 * t : ℕ) x := dpG_of_lgP (by omega) (hxd.mono (by omega))
    ((hxe.mono (by omega)).of_sub (dp_adq h1))
  have hyd' : DpG p M (4 * t : ℕ) y := dpG_of_lgP (by omega) (hyd.mono (by omega))
    ((hye.mono (by omega)).of_sub (dp_adq h2))
  have hxk := (mem_ker_iff hq _).2 hxd'
  have hyk := (mem_ker_iff hq _).2 hyd'
  have hz : DpG p M (4 * t + 4 * t : ℕ) ⁅x, y⁆ :=
    (mem_ker_iff hq _).1 (k_comm hp.out hq hxk hyk le_rfl)
  have hz2 : DpG p M 2 ⁅x, y⁆ := hz.mono (by omega)
  refine ⟨x, hx, y, hy, hxk, hyk, dpG_of_lgP (by omega) (hz2.pow (by omega) _) ?_, ?_⟩
  · rw [lgP_pow_sc hz2]; exact (dp_sc.2 (dp_lgP (by omega) hz)).mono (by omega)
  · rw [lgP_pow_sc hz2]
    have e1 := lgP_comm_sub hq (by omega) (by omega) hxd' hyd'
    have e2 := dp_br_sub hxe hye (dp_lgP (by omega) hyd') (dp_adq h1) (by omega) (by omega)
    have e3 := (dp_sc (i := t)).2 ((e1.mono (j := n) (by omega)).trans e2) |>.mono (j := n) (by omega)
    rwa [sc_sub, adq_sc, adq_sc, br_sc_left, br_sc_right, sc_sc, sc_sc,
      show (t : ℤ) + i + j = 0 by omega, Calculus.sc_zero] at e3

end Prime

variable {M : Model q₀ d Ω} {c B : ℕ} {J : ℕ → Subgroup (gen Ω)}

/-- Heisenberg witnesses at large exponents. -/
theorem exists_deep (hO : Shared.OpenC) (hL : Linked M c B J) : ∃ N₀ : ℕ,
    ∀ q ∈ moduli q₀, ∀ p ∈ q.primeFactors, N₀ ≤ q.factorization p →
      ∀ F, Acts J q p F → Wit (J q) F (loc M.ker q p ⊓ M.ker p) (p ^ (q.factorization p / 10)) := by
  obtain ⟨c', -, hO⟩ := hO q₀ d Ω M
  obtain ⟨r, L, a, ha⟩ := exists_brackets M.𝔤
  refine ⟨10 * (2 * L + c' + 50), fun q hq p hpq hN F ⟨hF, hact⟩ => ?_⟩
  obtain ⟨hpr, hq₀⟩ := prime_of_mem_pf hq hpq
  have : Fact p.Prime := ⟨hpr⟩
  set n := q.factorization p with hn
  set t := n / 10 with ht
  have hR := realizes (M := M) (A := 4 * t) (n := n) hO hq hpq (by omega) (by omega)
  obtain ⟨g, ⟨hgl, hgj⟩, hgF⟩ : ∃ g ∈ loc J q p ⊓ J (p ^ (n - 1)), g ∉ F := by
    by_contra hc; push Not at hc; exact hact fun g hg => hc g hg
  have hgd : DpG p M (n - 1 : ℕ) g := (mem_ker_iff hq₀ _).1 (j_le' hL hpr hq₀ hgj)
  obtain ⟨had, hdec⟩ := ha p
  obtain ⟨w, hw, hsum⟩ := hdec _ _ (lgP_mem hq₀ (hgd.mono (by omega))) (dp_lgP (by omega) hgd)
  choose x hx y hy hxk hyk hzd hze using fun k =>
    deep_pair hq₀ hR (by omega) le_rfl (by omega) (by omega) (by omega) (had k) (hw k)
  set z : Fin r → gen Ω := fun k => ⁅x k, y k⁆ ^ p ^ t
  obtain ⟨hpd, hpe⟩ := lgP_prod (by omega) z hzd
  have hpe' : Dp n (lgP p M (List.ofFn z).prod - lgP p M g) := by
    refine (hpe.mono (by omega)).trans ?_
    rw [← hsum, ← sum_sub_distrib]
    exact Dp.sum fun k _ => hze k
  have hdiff : (List.ofFn z).prod⁻¹ * g ∈ M.ker (p ^ n) :=
    (mem_ker_iff hq₀ _).2 ((dpG_inv_mul_iff (hpd.mono (by omega)) (hgd.mono (by omega))).2
      hpe'.symm)
  have hzJ : ∀ k, z k ∈ loc J q p ⊓ J (p ^ (4 * t + 4 * t)) := fun k =>
    pow_mem (⟨comm_loc hL hq (hx k).1 _, j_comm₂ hL hpr hq₀ (by omega) (hxk k) (hyk k) le_rfl⟩ :
      ⁅x k, y k⁆ ∈ loc J q p ⊓ J (p ^ (4 * t + 4 * t))) _
  have hpJ := prod_mem hzJ
  have hJ : (List.ofFn z).prod⁻¹ * g ∈ J q := by
    obtain ⟨_, hfam⟩ := hL.fam
    exact mem_of_loc hfam hq (mul_mem (inv_mem hpJ.1) hgl)
      (j_agree hL hpr hq₀ (a := 4 * t + 4 * t) (by omega)
        (mul_mem (inv_mem hpJ.2) (j_anti hL hpr hq₀ (by omega) hgj)) hdiff)
  obtain ⟨k, hk⟩ : ∃ k, z k ∉ F := by
    by_contra hc; push Not at hc
    exact hgF (by simpa using mul_mem (prod_mem hc) (hF hJ))
  exact wit_heis hL hpr hq₀ (n := n) (t := t) (by omega)
    (fun u hu hJu => mem_of_comm_loc hL hq
      (Subgroup.commutator_mono inf_le_left inf_le_left hu) hJu)
    (hx k) (hy k) (hxk k) (hyk k) (by omega) (by omega) hk
    (Nat.pow_le_pow_right hpr.pos t.le_succ)

end

end StrongApprox.Mu
