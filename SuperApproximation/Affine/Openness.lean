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

public import SuperApproximation.Affine.Levi
public import SuperApproximation.Affine.Vectors
public import SuperApproximation.Affine.Board

/-!
# Openness of the closure in `H ⋉ V`
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

open Calculus.Ad (dvdS_iff_ds dv_vp_int not_dvd_of_mem Unif vp_sub adq_vp lgP pexp_lgP
  prod_mem_moduli)

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}

/-- Local data at all primes with one constant. -/
theorem exists_loc (M : AffModel q₀ d Ω) : ∃ (G : Alg M) (κ : ℕ), 16 ≤ κ ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → Nonempty (Loc G p κ) := by
  obtain ⟨G⟩ := nonempty_alg M
  obtain ⟨c, hc⟩ := G.unif_raw.get
  exact ⟨G, (G.R + 2) * c + 16, by omega, fun p _ hq => G.nonempty_loc hq (hc p) le_rfl⟩

theorem dvdS_of_ds {q : ℕ} (hq : q ∈ moduli q₀) {x : ℚ} (hx : InSInt q₀ x)
    (h : ∀ p ∈ q.primeFactors, ∀ [Fact p.Prime], Ds (q.factorization p) (x : ℚ_[p])) :
    DvdS q₀ q x := by
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← Nat.prod_factorization_pow_eq_self hq.1.ne']
  refine Expansion.dvdS_prod _ _ (fun p hp => pow_pos (hpr p hp).pos _)
    (fun p hp r hr hne => Nat.Coprime.pow _ _ ((Nat.coprime_primes (hpr p hp) (hpr r hr)).2 hne))
    hx fun p hp => ?_
  have : Fact p.Prime := ⟨hpr p hp⟩
  exact (dvdS_iff_ds (not_dvd_of_mem hq this.out (Nat.dvd_of_mem_primeFactors hp)) hx _).2
    (h p hp)

theorem primes_of_moduli {q : ℕ} (hq : q ∈ moduli q₀) : Primes q₀ q.primeFactors :=
  fun _ hp => ⟨Nat.prime_of_mem_primeFactors hp,
    not_dvd_of_mem hq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

/-- Local data at every prime. -/
def Locs (G : Alg M) (κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → Nonempty (Loc G p κ)

variable (M) in
/-- The elements deep at all primes of `J`. -/
def kAll (J : Finset ℕ) (a : ℕ) : Subgroup (gen Ω) := M.kH (∏ p ∈ J, p ^ a)

variable (M) in
/-- The elements deep in `H ⋉ V` at all primes of `J`. -/
def kaAll (J : Finset ℕ) (a : ℕ) : Subgroup (gen Ω) := M.kA (∏ p ∈ J, p ^ a)

theorem mem_prod_iff {K : ℕ → Subgroup (gen Ω)} {n : ℕ} (hF : KFam (moduli q₀) K n)
    {J : Finset ℕ} (hJ : Primes q₀ J) {e : ℕ → ℕ} {g : gen Ω} :
    g ∈ K (∏ p ∈ J, p ^ e p) ↔ ∀ p ∈ J, g ∈ K (p ^ e p) := by
  have hm := prod_mem_moduli J e hJ
  refine ⟨fun hg p hp => hF.anti _ hm _ (dvd_prod_of_mem (fun p => p ^ e p) hp) hg,
    fun hg => hF.mem_of_ppow hm fun p hp => ?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 (Nat.dvd_of_mem_primeFactors hp)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpp (hJ r hr).1).1 (hpp.dvd_of_dvd_pow hd)
  rw [Calculus.Ad.factorization_prod_pow _ (fun p hp => (hJ p hp).1) hr]
  exact hg p hr

theorem ka_of_comm {J : Finset ℕ} (hJ : Primes q₀ J) {a : ℕ} {g h : gen Ω}
    (hg : g ∈ kAll M J a) (hh : h ∈ kAll M J a) : ⁅g, h⁆ ∈ kaAll M J a :=
  (mem_prod_iff M.famA hJ).2 fun p hp => by
    have := (hJ.mem hp).1
    exact (KA_iff (hJ p hp).2).2 ⟨((mem_prod_iff M.famH hJ).1 hg p hp |> fun h1 =>
      KH.mono (hJ p hp).2 (KH.comm (hJ p hp).2 h1 ((mem_prod_iff M.famH hJ).1 hh p hp))
        (by omega)), dv_vP_comm (hJ p hp).2 ((mem_prod_iff M.famH hJ).1 hg p hp)
          ((mem_prod_iff M.famH hJ).1 hh p hp)⟩

theorem ka_comm_right {J : Finset ℕ} (hJ : Primes q₀ J) {a : ℕ} {g h : gen Ω}
    (hg : g ∈ kAll M J a) (hh : h ∈ kaAll M J a) : ⁅g, h⁆ ∈ kaAll M J a :=
  ka_of_comm hJ hg (kA_le_kH (prod_mem_moduli J (fun _ => a) hJ) hh)

theorem ka_comm_left {J : Finset ℕ} (hJ : Primes q₀ J) {a : ℕ} {g h : gen Ω}
    (hg : g ∈ kaAll M J a) : ⁅g, h⁆ ∈ kaAll M J a :=
  (mem_prod_iff M.famA hJ).2 fun p hp => by
    have := (hJ.mem hp).1
    have hq := (hJ p hp).2
    have h1 : M.KA p a g := (mem_prod_iff M.famA hJ).1 hg p hp
    have := M.famA.normal _ (modp hq a)
    have h2 := mul_mem h1 (inv_mem (this.conj_mem _ h1 h))
    rwa [show g * (h * g * h⁻¹)⁻¹ = ⁅g, h⁆ by rw [commutatorElement_def]; group] at h2

theorem nest_mem_left {Γ : Type*} [Group Γ] {H K : Subgroup Γ}
    (hc : ∀ g ∈ K, ∀ h ∈ H, ⁅g, h⁆ ∈ H) {R : ℕ} {h : Fin R → Γ} {u : Γ} (hh : ∀ i, h i ∈ K)
    (hu : u ∈ H) : nest h u ∈ H := by
  induction R with
  | zero => exact hu
  | succ R ih => exact hc _ (hh 0) _ (ih fun i => hh _)

section Local
variable {p : ℕ} [hp : Fact p.Prime]

/-- The board with one prime. -/
abbrev board1 (L : Loc G p κ) (m : ℕ) : Board G κ Unit := ⟨fun _ => p, fun _ => L, fun _ => m⟩

open Classical in
/-- A section at `p` whose values are deep at the primes of `J`. -/
theorem LevOpen.sec1 {a : ℕ} (hO : LevOpen M a) (ha : 16 ≤ a) (L : Loc G p κ) {J : Finset ℕ}
    (hJ : Primes q₀ J) (hpJ : p ∉ J) {m T : ℕ} (hT : a ≤ T) :
    (board1 L m).Sec (kAll M J T) fun _ => a := by
  intro x hx
  have hJ' : Primes q₀ (insert p J) := fun r hr => by
    rcases mem_insert.1 hr with rfl | hr
    exacts [⟨hp.out, L.hq⟩, hJ r hr]
  let y : Fam M.𝔤.D := fun r _ => if e : p = r then e ▸ x () else 0
  have hy : y p = x () := dite_eq_left rfl
  obtain ⟨g, hg⟩ := hO _ hJ' (m + T) y fun r _ _ => by
    by_cases e : p = r
    · subst e; rw [hy]; exact hx ()
    · simp only [y, e, dite_false]; exact Dv.zero _
  refine ⟨g, (mem_prod_iff M.famH hJ).2 fun r hr => ?_, fun _ => ?_⟩
  · have := (hJ.mem hr).1
    have e : p ≠ r := fun e => hpJ (e ▸ hr)
    have hn := (hg r (mem_insert_of_mem hr)).2
    simp only [y, e, dite_false] at hn
    exact hn.kh (hJ r hr).2 (Dv.zero _) (by omega) (by omega)
  · have hn := (hg p (mem_insert_self _ _)).2
    rw [hy] at hn
    exact ⟨hn.1, hn.2.mono (by change (m : ℤ) ≤ _; omega)⟩

variable (M p) in
/-- The logarithms `y` and `x` agree to depth `m` in both representations. -/
def NearLog (m : ℕ) (y x : PVec p M.𝔤.D) : Prop :=
  Dp m (adq p M.𝔤 (y - x)) ∧ Dp m (M.fq p (y - x))

theorem NearLog.of_dv {m : ℕ} {y x : PVec p M.𝔤.D} (h : Dv m (y - x)) : NearLog M p m y x :=
  ⟨dp_adq h, dp_fq h⟩

theorem NearLog.mono {m m' : ℕ} {y x : PVec p M.𝔤.D} (h : NearLog M p m y x) (hm : m' ≤ m) :
    NearLog M p m' y x := ⟨h.1.mono (by omega), h.2.mono (by omega)⟩

theorem NearLog.of_kh (hq : ¬ p ∣ q₀) {m : ℕ} {g h : gen Ω} {x : PVec p M.𝔤.D}
    (hg : M.KH p 16 g) (hh : M.KH p 16 h) (hgh : M.KH p m (h⁻¹ * g))
    (hx : NearLog M p m (M.xP p h) x) : NearLog M p m (M.xP p g) x := by
  obtain ⟨h1, h2⟩ := (KH_inv_mul_iff hq hh hg).1 hgh
  unfold NearLog
  rw [← sub_add_sub_cancel (M.xP p g) (M.xP p h) x, map_add, map_add]
  exact ⟨h1.add hx.1, h2.add hx.2⟩

/-- The depth at which the closure is open. -/
def openDepth (R κ a c : ℕ) : ℕ :=
  let γ := a + 4 * κ
  let s := γ + γ + κ + κ + genDepth κ γ c
  let β := κ + s + 2
  let e := β + R * β + κ + s
  e + e + κ

namespace Loc
variable (L : Loc G p κ)
include L

/-- Pre-isolating generators by commutators with approximately clean elements. -/
theorem isolate {ι : Type*} [Fintype ι] {Y : Set (gen Ω)} {K : Subgroup (gen Ω)}
    (hK : ∀ g ∈ Y, ∀ h ∈ Y, ⁅g, h⁆ ∈ K) (hK' : ∀ g ∈ K, ∀ h, ⁅g, h⁆ ∈ K)
    {a m γ β s : ℕ} (hS : (board1 L m).Sec Y fun _ => a) (ha : a ≤ γ) (hγ : 3 * κ + 1 ≤ γ)
    (hβ : γ + γ + κ ≤ β) (hm : 2 * β ≤ m) (u : ι → gen Ω)
    (hu : ∀ j, M.KH p m (u j)) (hs : lat s ≤ genMod (fun j => M.vP p (u j)) m) :
    ∃ z : ι × Fin M.𝔤.D → gen Ω, (∀ j, z j ∈ K ∧ M.KH p m (z j)) ∧
      lat (β + κ + s : ℕ) ≤ genMod (fun j => M.vP p (z j)) m := by
  have h16 := L.hκ
  have one : ∀ i, ∃ c ∈ K, M.Nr p (2 * β) c (pw p β • L.Y i) := fun i => by
    obtain ⟨c, k, hc, hk, h⟩ := Board.clean hS (γ := fun _ => γ) (δ := fun _ => 1) (fun _ => ha)
      (fun _ => hγ) (fun _ => (by omega : γ ≤ m)) m (fun _ => (by omega : m ≤ γ + m * 1 + γ + κ))
      (fun _ => pw p β • L.Y i) fun _ => (dvb' β (L.Y_int i)).mono (by omega)
    obtain ⟨h1, -, h3⟩ := h ()
    refine ⟨_, prod_mem' fun n => prod_mem' fun j => hK _ (hc j) _ (hk n j),
      KH.mono L.hq h1 (by omega), dv_symm (h3.mono ?_)⟩
    change ((2 * β : ℕ) : ℤ) ≤ (min m m : ℕ); omega
  choose c hc hc' using one
  let z : ι × Fin M.𝔤.D → gen Ω := fun ji => ⁅c ji.2, u ji.1⁆
  have hz : ∀ ji, M.IsV p m ((M.sP p (c ji.2) - 1) *ᵥ M.vP p (u ji.1)) (z ji) := fun ji =>
    IsV.comm L.hq ⟨hu ji.1, by rw [sub_self]; exact Dv.zero _⟩ _
  refine ⟨z, fun ji => ⟨hK' _ (hc _) _, (hz ji).1⟩, ?_⟩
  have hN : M.Stab p (genMod (M := M) (fun j => M.vP p (z j)) m) := stab_genMod
  refine lat_le_of_single hN fun e => ?_
  rw [← pw_smul_smul]
  have hx' : pw p s • (Pi.single e 1 : PVec p M.n) ∈ genMod (fun j => M.vP p (u j)) m :=
    hs (dvb' s (dv_single e))
  refine genMod_le (hN.div (β + κ)) (fun y hy => mem_divN.2 (lat_le_genMod
    (dv_pw' (mem_lat.1 hy) (by omega)))) (fun j => mem_divN.2 ?_) hx'
  refine L.mem_of_gen hN (by omega) le_rfl hc' fun i => ?_
  have h1 := mem_genMod_self (M := M) (w := fun j => M.vP p (z j)) (T := m) (j, i)
  have h2 := lat_le_genMod (M := M) (w := fun j => M.vP p (z j)) (mem_lat.2 (hz (j, i)).2)
  have h3 := sub_mem h1 h2
  rwa [sub_sub_cancel] at h3

/-- Realizing a logarithm and a vector at `p` by an element deep at the primes of `J`. -/
theorem open1 {a c : ℕ} (hO : LevOpen M a) (ha : 16 ≤ a) (hD : DenseAt M c p) {J : Finset ℕ}
    (hJ : Primes q₀ J) (hpJ : p ∉ J) (t : ℕ) {x : PVec p M.𝔤.D} {w : PVec p M.n}
    (hx : Dv (openDepth G.R κ a c) x) (hw : Dv (openDepth G.R κ a c) w) :
    ∃ g ∈ kaAll M J t, M.KH p 16 g ∧ NearLog M p t (M.xP p g) x ∧ Dv t (M.vP p g - w) := by
  have h16 := L.hκ
  unfold openDepth at hx hw
  simp only at hx hw
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = a + 4 * κ := ⟨_, rfl⟩
  rw [← hγ] at hx hw
  obtain ⟨s, hs⟩ : ∃ s, s = γ + γ + κ + κ + genDepth κ γ c := ⟨_, rfl⟩
  rw [← hs] at hx hw
  obtain ⟨β, hβ⟩ : ∃ β, β = κ + s + 2 := ⟨_, rfl⟩
  rw [← hβ] at hx hw
  obtain ⟨e, he⟩ : ∃ e, e = β + G.R * β + κ + s := ⟨_, rfl⟩
  rw [← he] at hx hw
  obtain ⟨m, hm⟩ : ∃ m, m = t + 3 * (c + 2 * γ + 8 * κ) + 2 * e := ⟨_, rfl⟩
  let C : Chart L γ m := Chart.mk' L (M.kH (p ^ γ)) (by omega) (by omega) (fun g hg => hg)
    fun y hy => by
      obtain ⟨g, -, hg⟩ := hO.one L.hq m (hy.mono (j := a) (by omega))
      exact ⟨g, hg.kh L.hq hy (by omega) (by omega), hg.2⟩
  obtain ⟨n, v, hv, hv'⟩ := exists_fin_genSet (fun i => pw p (genDepth κ γ c) •
    (Pi.single i 1 : PVec p M.n)) fun i =>
      L.gen_of_realized hD C (M.famH.normal _ (modp L.hq γ)) (by omega) m (dvb' _ (dv_single i))
  choose u _ hu using hv
  have hs0 : lat (genDepth κ γ c) ≤ genMod (fun j => M.vP p (u j)) m := by
    refine (lat_le_of_single stab_genMod hv').trans (genMod_le stab_genMod lat_le_genMod
      fun j => ?_)
    have h1 := mem_genMod_self (M := M) (w := fun j => M.vP p (u j)) (T := m) j
    have h3 := add_mem h1 (lat_le_genMod (mem_lat.2 (dv_symm (hu j).2)))
    rwa [add_sub_cancel] at h3
  have hS := hO.sec1 ha L hJ hpJ (m := m) (T := m) (by omega)
  obtain ⟨z, hz, hz'⟩ := L.isolate (K := kaAll M J m) (γ := γ) (β := γ + γ + κ)
    (fun g hg h hh => ka_of_comm hJ hg hh) (fun g hg h => ka_comm_left hJ hg) hS (by omega)
    (by omega) le_rfl (by omega) u (fun j => (hu j).1) hs0
  rw [← hs] at hz'
  obtain ⟨c', k, hc, hk, hcl⟩ := Board.clean hS (γ := fun _ => e) (δ := fun _ => 1)
    (fun _ => by omega) (fun _ => by omega) (fun _ => (by omega : e ≤ m)) m
    (fun _ => (by omega : m ≤ e + m * 1 + e + κ)) (fun _ => x) fun _ => hx.mono (by omega)
  obtain ⟨g, hg, h1, h2, h3⟩ : ∃ g ∈ kaAll M J m, M.Clean p e m m x g :=
    ⟨_, prod_mem' fun n => prod_mem' fun j => ka_of_comm hJ (hc j) (hk n j), hcl ()⟩
  obtain ⟨h, k', hh, hk', hf⟩ := Board.fill hS (β := fun _ => β) (s := fun _ => s)
    (fun _ => by omega) (fun _ => by omega) (fun _ => (by omega : 2 * β ≤ m)) z
    (fun _ => hz') (fun j _ => (hz j).2) (fun _ => w - M.vP p g)
    fun _ => by rw [← he]; exact (hw.mono (by omega)).sub h2
  have hfK : fillElt h k' z ∈ kaAll M J m := fprod_mem fun ij => ka_comm_right hJ (hk' ij)
    (nest_mem_left (fun g hg h hh => ka_comm_right hJ hg hh) (hh ij.2) (hz ij.1).1)
  have hf' : M.IsV p m (w - M.vP p g) (fillElt h k' z) := hf ()
  obtain ⟨f1, f2⟩ := combine L.hq hf'
  have g16 : M.KH p 16 g := KH.mono L.hq h1 (by omega)
  have fg16 : M.KH p 16 (fillElt h k' z * g) := mul_mem (KH.mono L.hq hf'.1 (by omega)) g16
  have h3' : Dv m (M.xP p g - x) := dv_symm (by simpa using h3)
  refine ⟨fillElt h k' z * g, ?_, fg16,
    (NearLog.of_kh L.hq fg16 g16 (by simpa using inv_mem f1) (NearLog.of_dv h3')).mono
      (by omega), f2.mono (by omega)⟩
  exact (mem_prod_iff M.famA hJ).2 fun r hr => by
    have := (hJ.mem hr).1
    exact KA.mono (hJ r hr).2 ((mem_prod_iff M.famA hJ).1 (mul_mem hfK hg) r hr) (by omega)

end Loc
end Local

/-- The conclusion of openness at `p`. -/
def Realizes (M : AffModel q₀ d Ω) (p : ℕ) [Fact p.Prime] (t : ℕ) (x : QVec M.𝔤.D)
    (w : QVec M.n) (g : gen Ω) : Prop :=
  M.KH p 16 g ∧ NearLog M p t (M.xP p g) (vp p x) ∧ Dv t (M.vP p g - vp p w)

theorem Realizes.mul_right {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {t : ℕ} {x : QVec M.𝔤.D}
    {w : QVec M.n} {g h : gen Ω} (hg : Realizes M p t x w g) (hh : M.KA p (t + 16) h) :
    Realizes M p t x w (g * h) := by
  obtain ⟨h1, h2⟩ := (KA_iff hq).1 hh
  have h16 := h1.mono hq (b := 16) (by omega)
  refine ⟨mul_mem hg.1 h16, NearLog.of_kh hq (mul_mem hg.1 h16) hg.1 ?_ hg.2.1, ?_⟩
  · rw [inv_mul_cancel_left]; exact h1.mono hq (by omega)
  · rw [vP_mul, add_sub_right_comm]
    exact hg.2.2.add (dv_mv (dp_sP hq g) h2 (by omega))

theorem Realizes.mul_left {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {t : ℕ} {x : QVec M.𝔤.D}
    {w : QVec M.n} {g h : gen Ω} (hg : Realizes M p t x w g) (hh : M.KA p (t + 16) h) :
    Realizes M p t x w (h * g) := by
  obtain ⟨h1, h2⟩ := (KA_iff hq).1 hh
  have h16 := h1.mono hq (b := 16) (by omega)
  refine ⟨mul_mem h16 hg.1, NearLog.of_kh hq (mul_mem h16 hg.1) hg.1 ?_ hg.2.1, ?_⟩
  · have := KH.conj hq (h1.mono hq (b := t) (by omega)) g⁻¹
    rwa [show g⁻¹ * h * g⁻¹⁻¹ = g⁻¹ * (h * g) by group] at this
  · rw [vP_mul]
    convert (hg.2.2.add (h2.mono (j := t) (by omega))).add
      (dv_act hq (h1.mono hq (b := t) (by omega)) (dv_vP hq g)) using 1
    abel

theorem realizes_all {a c : ℕ} (hL : Locs G κ) (hO : LevOpen M a) (ha : 16 ≤ a)
    (hD : ∀ (p : ℕ) [Fact p.Prime], DenseAt M c p) (t : ℕ → ℕ) {x : QVec M.𝔤.D}
    {w : QVec M.n} {J : Finset ℕ} (hJ : Primes q₀ J)
    (hx : ∀ p ∈ J, ∀ [Fact p.Prime], Dv (openDepth G.R κ a c) (vp p x) ∧
      Dv (openDepth G.R κ a c) (vp p w)) :
    ∃ g, ∀ p ∈ J, ∀ [Fact p.Prime], Realizes M p (t p) x w g := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ p ∈ J, t p + 16 ≤ T :=
    ⟨∑ p ∈ J, (t p + 16), fun p hp => single_le_sum (f := fun p => t p + 16)
      (fun _ _ => Nat.zero_le _) hp⟩
  suffices ∀ I ⊆ J, ∃ g, ∀ p ∈ J, ∀ [Fact p.Prime],
      (p ∈ I → Realizes M p (t p) x w g) ∧ (p ∉ I → M.KA p T g) by
    obtain ⟨g, hg⟩ := this J subset_rfl
    exact ⟨g, fun p hp _ => (hg p hp).1 hp⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact fun _ => ⟨1, fun p _ _ => ⟨by simp, fun _ => Subgroup.one_mem _⟩⟩
  | insert r I hrI ih =>
    intro hI
    obtain ⟨g, hg⟩ := ih ((subset_insert r I).trans hI)
    have hr := hI (mem_insert_self r I)
    obtain ⟨_, hq⟩ := hJ.mem hr
    obtain ⟨L⟩ := hL r hq
    have hJ' : Primes q₀ (J.erase r) := fun p hp => hJ p (mem_of_mem_erase hp)
    obtain ⟨h, hh, h1, h2, h3⟩ := L.open1 hO ha (hD r) hJ' (notMem_erase r J) T (hx r hr).1
      (hx r hr).2
    refine ⟨g * h, fun p hp _ => ?_⟩
    by_cases e : p = r
    · subst e
      have h1' : Realizes M p (t p) x w h := ⟨h1, h2.mono (by have := hT p hp; omega),
        h3.mono (by have := hT p hp; omega)⟩
      exact ⟨fun _ => h1'.mul_left hq (KA.mono hq ((hg p hp).2 hrI) (hT p hp)),
        fun hn => absurd (mem_insert_self _ _) hn⟩
    · obtain ⟨-, hqp⟩ := hJ.mem hp
      have hh' : M.KA p T h := (mem_prod_iff M.famA hJ').1 hh p (mem_erase.2 ⟨e, hp⟩)
      rw [mem_insert, or_iff_right e]
      exact ⟨fun hi => ((hg p hp).1 hi).mul_right hqp (hh'.mono hqp (hT p hp)),
        fun hi => mul_mem ((hg p hp).2 hi) hh'⟩

theorem dv_of_dvdV {p D k : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {x : QVec D} (hx : IntV x)
    (h : DvdV q₀ (p ^ k) x) : Dv k (vp p x) := fun i => (dvdS_iff_ds hq (sint_of_den (hx i)) k).1 (h i)

/-- The closure of the image in `H ⋉ V` is open. -/
theorem affOpen (hO : OpenC) : AffOpenC' := fun q₀ d Ω M => by
  obtain ⟨G, κ, hκ, hL⟩ := exists_loc M
  obtain ⟨a, ha, hO⟩ := exists_levOpen hO M hL hκ
  obtain ⟨c, hc⟩ := (unif_dense M).get
  have h16 : 16 ≤ openDepth G.R κ a c := by unfold openDepth; simp only; omega
  refine ⟨openDepth G.R κ a c, h16, fun q hq x w hx hw hd => ?_⟩
  have hJ := primes_of_moduli hq
  have hd' : ∀ p ∈ q.primeFactors, ∀ [Fact p.Prime], Dv (openDepth G.R κ a c) (vp p x) ∧
      Dv (openDepth G.R κ a c) (vp p w) := fun p hp _ =>
    ⟨dv_of_dvdV (hJ p hp).2 hx (hd p hp).1, dv_of_dvdV (hJ p hp).2 hw (hd p hp).2⟩
  obtain ⟨g, hg⟩ := realizes_all hL hO ha hc (q.factorization ·) hJ hd'
  refine ⟨g, fun i => dvdS_of_ds hq (sub_mem (M.v_int g i) (sint_of_den (hw i))) fun p hp _ =>
    (hg p hp).2.2 i, fun p _ hp => ?_⟩
  have hp' : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨Fact.out, hp, hq.1.ne'⟩
  have hqp := (hJ p hp').2
  obtain ⟨h1, ⟨h2, h3⟩, -⟩ := hg p hp'
  have hx2 : Dv 2 (vp p x) := (hd' p hp').1.mono (by omega)
  rw [map_sub, adq_xP hqp h1, adq_vp] at h2
  rw [map_sub, fq_vp] at h3
  refine ⟨Calculus.deep_iff.2 ?_, Calculus.deep_iff.2 ?_⟩
  · have := Calculus.dp_pexp_sub ((dp_adx hqp le_rfl h1).mono (j := 2) (by omega) |> fun h =>
      adq_xP hqp h1 ▸ h) (adq_vp (p := p) x ▸ dp_adq hx2) h2
    rwa [pexp_lgP (h1.G hqp).two] at this
  · have := Calculus.dp_pexp_sub ((dp_fx hqp le_rfl h1).mono (j := 2) (by omega))
      (fq_vp (M := M) (p := p) x ▸ dp_fq hx2) h3
    rwa [pexp_fx hqp h1] at this

end

end Shared
