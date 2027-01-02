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

public import SuperApproximation.BoundedAffine.Kernels
public import SuperApproximation.Nori.Reduction
public import SuperApproximation.Setup.Bound

/-!
# The joint congruence kernels

`T.jt c q` is the kernel of reduction modulo `q` in the adjoint representation and modulo
`q / gcd q c` in the given embedding. We also find a finite index subgroup whose joint
reductions modulo large primes are perfect.
-/

@[expose] public section

set_option linter.all false

open SuperApproximation Shared Finset
open Calculus (Dp)
open scoped commutatorElement

namespace ModelSetup

noncomputable section

/-! ### Removing a fixed factor -/

/-- `q` with its common factor with `c` removed. -/
def cut (c q : ℕ) : ℕ := q / q.gcd c

theorem cut_dvd (c q : ℕ) : cut c q ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q c)

theorem cut_mul_gcd (c q : ℕ) : cut c q * q.gcd c = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q c)

theorem cut_dvd_iff {c q m : ℕ} (hc : 0 < c) : cut c q ∣ m ↔ q ∣ m * c := by
  have hg : 0 < q.gcd c := Nat.gcd_pos_of_pos_right q hc
  have e : cut c q * c = q.lcm c := Nat.eq_of_mul_eq_mul_left hg (by
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm (q.gcd c), cut_mul_gcd])
  rw [← Nat.mul_dvd_mul_iff_right hc, e, Nat.lcm_dvd_iff]
  exact and_iff_left (dvd_mul_left c m)

theorem cut_dvd_cut {c q r : ℕ} (hc : 0 < c) (h : r ∣ q) : cut c r ∣ cut c q :=
  (cut_dvd_iff hc).2 (h.trans ((cut_dvd_iff hc).1 dvd_rfl))

theorem cut_mul_dvd {c q r : ℕ} (hc : 0 < c) (h : q.Coprime r) :
    cut c (q * r) ∣ cut c q * cut c r :=
  (cut_dvd_iff hc).2 (h.mul_dvd_of_dvd_of_dvd
    ((cut_dvd_iff hc).1 (dvd_mul_right _ _)) ((cut_dvd_iff hc).1 (dvd_mul_left _ _)))

theorem cut_pow_of_not_dvd {c p : ℕ} (hp : p.Prime) (h : ¬ p ∣ c) (n : ℕ) :
    cut c (p ^ n) = p ^ n := by
  rw [cut, ((hp.coprime_iff_not_dvd.2 h).pow_left n).gcd_eq_one, Nat.div_one]

theorem cut_pow_dvd {c p e : ℕ} (hc : 0 < c) (h : p ^ e ∣ c) (n : ℕ) :
    cut c (p ^ n) ∣ p ^ (n - e) :=
  (cut_dvd_iff hc).2 ((pow_dvd_pow p (show n ≤ n - e + e by omega)).trans
    (by rw [pow_add]; exact Nat.mul_dvd_mul_left _ h))

theorem cut_one (c : ℕ) : cut c 1 = 1 := by simp [cut]

/-! ### Central extensions -/

section Abs
variable {G : Type} [Group G] {D H K J : Subgroup G}

theorem comm_le_of_central [K.Normal] [H.Normal] (hc : ∀ g ∈ K, ∀ h, ⁅g, h⁆ ∈ J)
    (hD : D ≤ H ⊔ K) : ⁅D, D⁆ ≤ ⁅H, H⁆ ⊔ J := by
  have h1 : ∀ X : Subgroup G, ⁅K, X⁆ ≤ ⁅H, H⁆ ⊔ J := fun X =>
    Subgroup.commutator_le.2 fun g hg h _ => Subgroup.mem_sup_right (hc g hg h)
  refine (Subgroup.commutator_mono hD hD).trans ?_
  rw [Subgroup.commutator_sup_left, Subgroup.commutator_sup_right,
    Subgroup.commutator_comm (H ⊔ K) K]
  exact sup_le (sup_le le_sup_left (h1 _)) (h1 _)

theorem relIndex_sup_le [K.Normal] [H.Normal] [J.Normal] [J.FiniteIndex] (hJ : J ≤ K)
    (hD : D ≤ H ⊔ K) :
    (H ⊔ J).relIndex D ≤ J.relIndex K := by
  have h0 : J.relIndex (H ⊔ K) ≠ 0 := relIndex_ne_zero'
  have h1 : (H ⊔ J).relIndex (H ⊔ K) ≠ 0 := fun e =>
    h0 (Subgroup.relIndex_eq_zero_of_le_left le_sup_right e)
  refine (Subgroup.relIndex_le_of_le_right hD h1).trans ?_
  have e : H ⊔ K = (H ⊔ J) ⊔ K := by rw [sup_assoc, sup_eq_right.2 hJ]
  rw [e, Subgroup.relIndex_sup_left]
  exact Subgroup.relIndex_le_of_le_left le_sup_right relIndex_ne_zero'

/-- A finite index subgroup of `D` whose images in a family of central extensions of
bounded kernel are perfect. -/
theorem exists_perfect_sub (s : Finset G) (hs : Subgroup.closure (s : Set G) = ⊤)
    (D : Subgroup G) [D.Normal] [D.FiniteIndex] (K J : ℕ → Subgroup G) (P : ℕ → Prop) (B : ℕ)
    (hP : ∀ p, P p → (K p).Normal ∧ (J p).Normal ∧ (J p).FiniteIndex ∧ J p ≤ K p ∧
      (J p).relIndex (K p) ≤ B ∧ (∀ g ∈ K p, ∀ h, ⁅g, h⁆ ∈ J p) ∧ D ≤ ⁅D, D⁆ ⊔ K p) :
    ∃ H : Subgroup G, H ≤ D ∧ H.FiniteIndex ∧ ∀ p, P p → H ≤ ⁅H, H⁆ ⊔ J p := by
  obtain ⟨t, -, ht⟩ := D.exists_finset_card_le_mul hs
  obtain ⟨Δ, hΔ, hle⟩ := StrongApprox.exists_le_of_index_le t ht B
  let H : Subgroup G := D ⊓ ⨅ p : {p // P p}, ⁅D, D⁆ ⊔ J p
  have hmem : ∀ g, g ∈ H ↔ g ∈ D ∧ ∀ p, P p → g ∈ ⁅D, D⁆ ⊔ J p := fun g => by
    simp [H, Subgroup.mem_iInf]
  have hcomm : ⁅D, D⁆ ≤ H := fun g hg =>
    (hmem g).2 ⟨Subgroup.commutator_le_left D D hg, fun p _ => Subgroup.mem_sup_left hg⟩
  have : H.Normal := ⟨fun g hg x => (hmem _).2 ⟨‹D.Normal›.conj_mem _ ((hmem g).1 hg).1 x,
    fun p hp => by
      have := (hP p hp).2.1
      exact (inferInstance : (⁅D, D⁆ ⊔ J p).Normal).conj_mem _ (((hmem g).1 hg).2 p hp) x⟩⟩
  have hfin : H.FiniteIndex := by
    have hsub : Δ ≤ H.subgroupOf D := fun g hg => (hmem g).2 ⟨g.2, fun p hp => by
      obtain ⟨_, _, _, hJ, hB, -, hD⟩ := hP p hp
      have : (⁅D, D⁆ ⊔ J p).FiniteIndex := Subgroup.finiteIndex_of_le (le_sup_right : J p ≤ _)
      have h0 : (⁅D, D⁆ ⊔ J p).relIndex D ≠ 0 := relIndex_ne_zero'
      exact hle ((⁅D, D⁆ ⊔ J p).subgroupOf D) (Nat.pos_of_ne_zero h0)
        ((relIndex_sup_le hJ hD).trans hB) hg⟩
    have := Subgroup.finiteIndex_of_le hsub
    refine ⟨?_⟩
    rw [← Subgroup.relIndex_mul_index (show H ≤ D from inf_le_left)]
    exact mul_ne_zero this.index_ne_zero ‹D.FiniteIndex›.index_ne_zero
  refine ⟨H, inf_le_left, hfin, fun p hp g hg => ?_⟩
  obtain ⟨_, _, _, -, -, hc, hD⟩ := hP p hp
  exact sup_le (comm_le_of_central hc (hD.trans (sup_le_sup_right hcomm _))) le_sup_right
    (((hmem g).1 hg).2 p hp)

end Abs

/-! ### Normal subgroups modulo large primes -/

section Red
open StrongApprox Expansion
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω} [hp : Fact p.Prime]

theorem not_comm_le {G : Type*} [Group G] {X Y L : Subgroup G} [L.Normal]
    (hX : X ⊔ L = ⊤) (hY : Y ⊔ L = ⊤) {a b : G} (hab : ⁅a, b⁆ ∉ L) : ¬ ⁅X, Y⁆ ≤ L := by
  intro hle
  obtain ⟨x, hx, _, hx', rfl⟩ := exists_of_sup_top hX a
  obtain ⟨y, hy, _, hy', rfl⟩ := exists_of_sup_top hY b
  have h1 : ∀ g, QuotientGroup.mk' L g = 1 ↔ g ∈ L := fun g => QuotientGroup.eq_one_iff g
  have := (h1 _).2 (hle (Subgroup.commutator_mem_commutator hx hy))
  rw [← h1, map_commutatorElement, map_mul, map_mul, (h1 _).2 hx', (h1 _).2 hy', mul_one,
    mul_one] at hab
  rw [map_commutatorElement] at this
  exact hab this

/-- The image of a normal subgroup modulo a large prime is perfect. -/
theorem le_comm_sup_ker (h : RedAt M p) (D : Subgroup (gen Ω)) [D.Normal] :
    D ≤ ⁅D, D⁆ ⊔ M.ker p := by
  classical
  have := mker_normal M h.mod
  intro g hg
  have hpr : ∀ y ∈ places M.𝔤 p, Prim (zred M.𝔤 p) y := fun y =>
    (mem_places M.𝔤 hp.out.ne_zero).1
  have key : ∀ S : Finset (Mat M.𝔤.D (ZMod p)), S ⊆ places M.𝔤 p →
      ∃ c ∈ ⁅D, D⁆, ∀ x ∈ S, c⁻¹ * g ∈ plker M p x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
    | insert x S hx ih =>
      intro hS
      have hS' := (subset_insert x S).trans hS
      have hxp := hpr x (hS (mem_insert_self _ _))
      obtain ⟨c, hc, H⟩ := ih hS'
      have hcg : c⁻¹ * g ∈ D := mul_mem (inv_mem (Subgroup.commutator_le_left D D hc)) hg
      rcases h.dich hxp D with hle | htop
      · refine ⟨c, hc, fun z hz => ?_⟩
        rcases mem_insert.1 hz with rfl | hz
        exacts [hle hcg, H z hz]
      obtain ⟨a, b, hab⟩ := h.exists_noncomm hxp
      let L := meetK (plker M p) S
      have hL : L ⊔ plker M p x = ⊤ := kcovers_iff.1 fun g => by
        obtain ⟨v, hv, hv'⟩ := h.exists_lift hxp g
        exact ⟨v, mem_meetK.2 fun y hy => hv' y (hpr y (hS' hy)) fun e' => hx (e' ▸ hy), hv⟩
      have hDL : D ⊓ L ⊔ plker M p x = ⊤ := (h.dich hxp _).resolve_left fun hle =>
        not_comm_le htop hL hab ((le_inf (Subgroup.commutator_le_left D L)
          (Subgroup.commutator_le_right D L)).trans hle)
      have hN : ⁅D, D⁆ ⊓ L ⊔ plker M p x = ⊤ := (h.dich hxp _).resolve_left fun hle =>
        not_comm_le htop hDL hab ((le_inf (Subgroup.commutator_mono le_rfl inf_le_left)
          ((Subgroup.commutator_le_right D _).trans inf_le_right)).trans hle)
      obtain ⟨u, hu, y, hy, e'⟩ := exists_of_sup_top hN (c⁻¹ * g)
      refine ⟨c * u, mul_mem hc hu.1, fun z hz => ?_⟩
      rcases mem_insert.1 hz with rfl | hz
      · rwa [_root_.mul_inv_rev, mul_assoc, ← e', inv_mul_cancel_left]
      · rw [_root_.mul_inv_rev, mul_assoc]
        exact mul_mem (inv_mem (mem_meetK.1 hu.2 z hz)) (H z hz)
  obtain ⟨c, hc, H⟩ := key _ subset_rfl
  simpa using Subgroup.mul_mem_sup hc (mem_mker_of_plker M h.mod H)

end Red

/-! ### The joint family -/

/-- The family `K (cut c q)`. -/
theorem fam_cut {G : Type} [Group G] {q₀ c N : ℕ} {K : ℕ → Subgroup G}
    (hK : KFam (moduli q₀) K N) (hc : c ∈ moduli q₀)
    (hcomm : KComm (moduli q₀) fun q => K (cut c q)) :
    KFam (moduli q₀) (fun q => K (cut c q)) N :=
  have hm : ∀ q ∈ moduli q₀, cut c q ∈ moduli q₀ := fun q hq => mem_moduli_of_dvd hq (cut_dvd c q)
  { pos := hK.pos
    dvd_mem := hK.dvd_mem
    normal := fun q hq => hK.normal _ (hm q hq)
    fin := fun q hq => hK.fin _ (hm q hq)
    anti := fun q hq r hr => hK.anti _ (hm q hq) _ (cut_dvd_cut hc.1 hr)
    crt := fun q hq r hr h => (hK.crt _ (hm q hq) _ (hm r hr)
      ((h.coprime_dvd_left (cut_dvd c q)).coprime_dvd_right (cut_dvd c r))).trans
      (hK.anti _ (mul_mem_moduli (hm q hq) (hm r hr)) _ (cut_mul_dvd hc.1 h))
    size := fun q hq => (hK.size _ (hm q hq)).trans
      (Nat.pow_le_pow_left (Nat.le_of_dvd hq.1 (cut_dvd c q)) _)
    comm := fun p j hp hj => hcomm p j _ hp hj le_rfl }

theorem not_dvd_of_pow_mem {q₀ p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (h : p ^ k ∈ moduli q₀) :
    ¬ p ∣ q₀ := Calculus.Ad.not_dvd_of_mem h hp (dvd_pow_self p hk)

namespace Cmp
variable {d : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} {S : AdSys Γ} {q₀ : ℕ} {G : Type} [Group G]
  (T : Cmp S q₀ G)

/-- The joint kernels. -/
def jt (c q : ℕ) : Subgroup G := T.kA q ⊓ T.kO (cut c q)

theorem famA : KFam (moduli q₀) T.kA (S.𝔤.D ^ 2) := fam_kfam _ _
theorem famO : KFam (moduli q₀) T.kO (d ^ 2) := fam_kfam _ _

theorem mem_kA {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) (n : ℕ) (g : G) :
    g ∈ T.kA (p ^ n) ↔ Dp n (T.aP p g - 1) := mem_kfam_pow _ _ hq n g

theorem mem_kO {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) (n : ℕ) (g : G) :
    g ∈ T.kO (p ^ n) ↔ Dp n (T.oP p g - 1) := mem_kfam_pow _ _ hq n g

theorem jt_pow {c p : ℕ} (hp : p.Prime) (h : ¬ p ∣ c) (n : ℕ) :
    T.jt c (p ^ n) = T.kA (p ^ n) ⊓ T.kO (p ^ n) := by rw [jt, cut_pow_of_not_dvd hp h]

/-- The primes at most `p₀`, each to the power `e`. -/
def badC (q₀ p₀ e : ℕ) : ℕ := ∏ p ∈ Calculus.Ad.smallP q₀ p₀, p ^ e

theorem badC_mem (q₀ p₀ e : ℕ) : badC q₀ p₀ e ∈ moduli q₀ :=
  Calculus.Ad.prod_mem_moduli _ _ Calculus.Ad.smallP_spec

theorem dvd_badC {q₀ p₀ e p : ℕ} (h : p ∈ Calculus.Ad.smallP q₀ p₀) : p ^ e ∣ badC q₀ p₀ e :=
  dvd_prod_of_mem (fun p => p ^ e) h

theorem mem_of_dvd_badC {q₀ p₀ e p : ℕ} (hp : p.Prime) (h : p ∣ badC q₀ p₀ e) :
    p ∈ Calculus.Ad.smallP q₀ p₀ := by
  obtain ⟨r, hr, h⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (Calculus.Ad.smallP_spec r hr).1).1 (hp.dvd_of_dvd_pow h)]

theorem lt_of_not_dvd_badC {q₀ p₀ e p : ℕ} (he : e ≠ 0) (hp : p.Prime) (hq : ¬ p ∣ q₀)
    (h : ¬ p ∣ badC q₀ p₀ e) : p₀ < p :=
  not_le.1 fun hle => h ((dvd_pow_self p he).trans (dvd_badC (Calculus.Ad.mem_smallP.2 ⟨hle, hp, hq⟩)))

/-- The subgroup of elements deep at all small primes. -/
def deepK (p₀ e : ℕ) : Subgroup G :=
  T.kA (badC q₀ p₀ (e + 16)) ⊓ T.kO (badC q₀ p₀ (e + 16))

/-- The properties of the comparison at primes above `p₀`. -/
structure Big (B p₀ : ℕ) : Prop where
  good : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → T.Good p 0
  bound : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → (T.kO p).relIndex (T.kA p) ≤ B
  central : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → ∀ (a : ℤ) (g h : G),
    Dp a (T.aP p g - 1) → Dp a (T.oP p ⁅g, h⁆ - 1)

theorem exists_big : ∃ B p₀ : ℕ, T.Big B p₀ := by
  obtain ⟨B, a, ha⟩ := T.exists_bound
  obtain ⟨b, hb⟩ := T.bnd_good.large
  obtain ⟨c, hc⟩ := T.bnd_central.large
  refine ⟨B, a + b + c, fun p _ h => hb p (by omega), fun p _ h => ha p (by omega),
    fun p _ h hq i g g' hg => ?_⟩
  simpa using hc p (by omega) hq i g g' hg

theorem Big.mono {B p₀ p₁ : ℕ} (h : T.Big B p₀) (hle : p₀ ≤ p₁) : T.Big B p₁ :=
  ⟨fun p _ hp => h.good p (by omega), fun p _ hp => h.bound p (by omega),
    fun p _ hp => h.central p (by omega)⟩

section Big
variable {T} {B p₀ p : ℕ} [hp : Fact p.Prime] (hB : T.Big B p₀) (hlt : p₀ < p) (hq : ¬ p ∣ q₀)
include hB hlt hq

theorem Big.agree {n : ℕ} (hn : 1 ≤ n) {g : G} (h1 : g ∈ T.kO (p ^ n))
    (h2 : g ∈ T.kA (p ^ (n + 1))) : g ∈ T.kO (p ^ (n + 1)) := by
  rw [mem_kO _ hq] at h1 ⊢
  rw [mem_kA _ hq] at h2
  push_cast at h2 ⊢
  exact (hB.good p hlt).agree T (by exact_mod_cast hn) h1 h2

theorem Big.agree' {n : ℕ} {g : G} (h1 : g ∈ T.kO p) (h2 : g ∈ T.kA (p ^ n)) :
    g ∈ T.kO (p ^ n) := by
  induction n with
  | zero => exact (T.mem_kO hq 0 g).2 ((dp_pRep T.σ T.σ_int hq g).sub Dp.one)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rwa [zero_add, pow_one]
    exact hB.agree hlt hq hn (ih (T.famA.anti _ (pow_mem_moduli hp.out hq _) _
      (pow_dvd_pow p n.le_succ) h2)) h2

theorem Big.comm_mem {n : ℕ} {g : G} (h : g ∈ T.kA (p ^ n)) (g' : G) :
    ⁅g, g'⁆ ∈ T.kA (p ^ n) ⊓ T.kO (p ^ n) := by
  have := T.famA.normal _ (pow_mem_moduli hp.out hq n)
  exact ⟨Subgroup.commutator_le_left _ ⊤
    (Subgroup.commutator_mem_commutator h (Subgroup.mem_top g')),
    (T.mem_kO hq n _).2 (hB.central p hlt hq n g g' ((T.mem_kA hq n g).1 h))⟩

theorem Big.relIndex_le (n : ℕ) : (T.kO (p ^ n)).relIndex (T.kA (p ^ n)) ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subgroup.relIndex_eq_one.2 fun g _ => (T.mem_kO hq 0 g).2
      ((dp_pRep T.σ T.σ_int hq g).sub Dp.one)]
    have := T.famO.fin _ (Expansion.prime_mem_moduli hp.out hq)
    exact (Nat.pos_of_ne_zero relIndex_ne_zero').trans_le (hB.bound p hlt hq)
  have := T.famO.fin _ (Expansion.prime_mem_moduli hp.out hq)
  have e : (T.kO (p ^ n)).relIndex (T.kA (p ^ n)) = (T.kO p).relIndex (T.kA (p ^ n)) := by
    rw [← Subgroup.inf_relIndex_right (T.kO (p ^ n)), ← Subgroup.inf_relIndex_right (T.kO p)]
    congr 1
    exact le_antisymm (inf_le_inf_right _ (T.famO.anti _ (pow_mem_moduli hp.out hq n) _
      (dvd_pow_self p hn.ne'))) fun g hg => ⟨hB.agree' hlt hq hg.1 hg.2, hg.2⟩
  rw [e]
  exact (Subgroup.relIndex_le_of_le_right (T.famA.anti _ (pow_mem_moduli hp.out hq n) _
    (dvd_pow_self p hn.ne')) relIndex_ne_zero').trans (hB.bound p hlt hq)

end Big

/-- At small primes the adjoint representation controls the embedding on deep elements. -/
theorem small_mem {l e p₀ p : ℕ} (H : ∀ (p : ℕ) [Fact p.Prime], T.Good p l) (hl : l ≤ e)
    (he : e ≠ 0) (hp : p.Prime) (hpc : p ∣ badC q₀ p₀ e) {n : ℕ} {g : G}
    (hg : g ∈ T.deepK p₀ e) (h : g ∈ T.kA (p ^ n)) : g ∈ T.jt (badC q₀ p₀ e) (p ^ n) := by
  have : Fact p.Prime := ⟨hp⟩
  have hm := mem_of_dvd_badC hp hpc
  have hq := (Calculus.Ad.smallP_spec p hm).2
  have hU := (T.mem_kO hq _ g).1 (T.famO.anti _ (badC_mem q₀ p₀ _) _ (dvd_badC hm) hg.2)
  have hV := (T.mem_kA hq _ g).1 (T.famA.anti _ (badC_mem q₀ p₀ _) _ (dvd_badC hm) hg.1)
  have hV' := (T.mem_kA hq _ g).1 h
  have hmax : Dp (max n (e + 16) : ℕ) (T.aP p g - 1) := by
    rcases le_total n (e + 16) with h' | h'
    · rwa [max_eq_right h']
    · rwa [max_eq_left h']
  have := (H p).small T (hU.mono (by omega)) (hV.mono (by omega)) (by omega) hmax
  refine ⟨h, T.famO.anti _ (pow_mem_moduli hp hq (n - e)) _
    (cut_pow_dvd (badC_mem q₀ p₀ e).1 (dvd_badC hm) n) ((T.mem_kO hq _ g).2 (this.mono ?_))⟩
  omega

end Cmp

end

end ModelSetup
