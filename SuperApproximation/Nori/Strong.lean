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

public import SuperApproximation.Nori.Rich
public import SuperApproximation.Nori.Orbit
public import SuperApproximation.Nori.Sl2
public import SuperApproximation.Adjoint.Indep

/-!
# Strong approximation modulo large primes

Distinct large primes share no common quotient, because an element of order `p'` conjugate
to its square powers has no nontrivial linear action of dimension `D` in characteristic `p`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Filter
open SuperApproximation (red gen)
open Shared (QMat QVec LieModel redM Model moduli Presents KCovers)
open Expansion (zred plker places mem_places prime_mem_moduli mker_normal meetK mem_meetK
  exists_of_sup_top mker_anti mfam)
open Calculus.Ad (covers_mono covers_inf covers_iInf comm_congr der der_normal der_covers
  mul_mem_sup')
open scoped commutatorElement

noncomputable section

/-! ### Abstract tools -/

section Abs
variable {Γ : Type} [Group Γ]

/-- `u` modulo `K` has order dividing `p` and is conjugate to its square powers. -/
def RichK (p : ℕ) (K : Subgroup Γ) (u : Γ) : Prop :=
  u ^ p ∈ K ∧ ∀ t : ZMod p, t ≠ 0 → ∃ g : Γ, (g * u)⁻¹ * (u ^ (t ^ 2).val * g) ∈ K

theorem RichK.mono {p : ℕ} {K L : Subgroup Γ} {u : Γ} (h : RichK p K u) (hKL : K ≤ L) :
    RichK p L u := ⟨hKL h.1, fun t ht => let ⟨g, hg⟩ := h.2 t ht; ⟨g, hKL hg⟩⟩

theorem RichK.map {p : ℕ} {K : Subgroup Γ} {u : Γ} {A : Type*} [Monoid A] (h : RichK p K u)
    (φ : Γ →* A) (hφ : ∀ g ∈ K, φ g = 1) : Rich p (φ u) :=
  ⟨by rw [← map_pow]; exact hφ _ h.1, fun t ht => by
    obtain ⟨g, hg⟩ := h.2 t ht
    exact ⟨φ g, φ g⁻¹, hom_mul_inv φ g, by
      rw [← map_pow, ← map_mul, ← map_mul]; exact (hom_eq_iff _ _ _).2 (hφ _ hg)⟩⟩

theorem richK_of {p : ℕ} {K : Subgroup Γ} {u : Γ} {A : Type*} [Monoid A] (φ : Γ →* A)
    (hφ : ∀ g, φ g = 1 → g ∈ K) (h1 : φ u ^ p = 1)
    (h2 : ∀ t : ZMod p, t ≠ 0 → ∃ g : Γ, φ g * φ u = φ u ^ (t ^ 2).val * φ g) : RichK p K u :=
  ⟨hφ _ (by rw [map_pow, h1]), fun t ht => let ⟨g, hg⟩ := h2 t ht
    ⟨g, hφ _ ((hom_eq_iff _ _ _).1 (by rw [map_mul, map_mul, map_pow, hg]))⟩⟩

theorem sup_top_mono {H H' K K' : Subgroup Γ} (h : H ⊔ K = ⊤) (hH : H ≤ H') (hK : K ≤ K') :
    H' ⊔ K' = ⊤ := top_le_iff.1 (h ▸ sup_le_sup hH hK)

/-- The kernel of Goursat's correspondence. -/
theorem gker_normal {H A B : Subgroup Γ} [hA : A.Normal] [hB : B.Normal] (h : H ⊔ A = ⊤) :
    (H ⊓ B ⊔ A).Normal := ⟨fun n hn g => by
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top h g
  have h1 : y * n * y⁻¹ ∈ H ⊓ B ⊔ A := by
    have : y * n * y⁻¹ = n * ((n⁻¹ * y * n⁻¹⁻¹) * y⁻¹) := by group
    rw [this]
    exact mul_mem hn (Subgroup.mem_sup_right (mul_mem (hA.conj_mem y hy _) (inv_mem hy)))
  have h2 : H ⊓ B ⊔ A ≤ (H ⊓ B ⊔ A).comap (MulAut.conj x).toMonoidHom :=
    sup_le (fun z hz => Subgroup.mem_sup_left (show x * z * x⁻¹ ∈ H ⊓ B from
      ⟨H.mul_mem (H.mul_mem hx hz.1) (H.inv_mem hx),
      hB.conj_mem z hz.2 x⟩)) fun z hz => Subgroup.mem_sup_right (hA.conj_mem z hz x)
  have := h2 h1
  change x * (y * n * y⁻¹) * x⁻¹ ∈ H ⊓ B ⊔ A at this
  rwa [show x * y * n * (x * y)⁻¹ = x * (y * n * y⁻¹) * x⁻¹ by group]⟩

theorem mem_gker {H A B : Subgroup Γ} [A.Normal] (hAB : ∀ g ∈ H, g ∈ A → g ∈ B) {g : Γ}
    (hg : g ∈ H) : g ∈ H ⊓ B ⊔ A ↔ g ∈ B := by
  refine ⟨fun h => ?_, fun h => Subgroup.mem_sup_left ⟨hg, h⟩⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
  exact mul_mem hx.2 (hAB y ((H.mul_mem_cancel_left hx.1).1 hg) hy)

/-- Transfer of richness along a Goursat correspondence. -/
theorem RichK.transfer {p : ℕ} {H A B : Subgroup Γ} [A.Normal] (hH : H ⊔ A = ⊤)
    (hAB : ∀ g ∈ H, g ∈ A → g ∈ B) {u : Γ} (hu : u ∈ H) (h : RichK p A u) : RichK p B u := by
  refine ⟨hAB _ (pow_mem hu _) h.1, fun t ht => ?_⟩
  obtain ⟨g, hg⟩ := h.2 t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top hH g
  refine ⟨x, hAB _ (mul_mem (inv_mem (mul_mem hx hu)) (mul_mem (pow_mem hu _) hx)) ?_⟩
  rw [← QuotientGroup.eq] at hg ⊢
  have hy' : (y : Γ ⧸ A) = 1 := (QuotientGroup.eq_one_iff y).2 hy
  simpa [hy'] using hg

theorem RichK.congr {p : ℕ} {K : Subgroup Γ} [K.Normal] {u v : Γ} (h : RichK p K u)
    (hv : v⁻¹ * u ∈ K) : RichK p K v := by
  have e : (v : Γ ⧸ K) = u := QuotientGroup.eq.2 hv
  refine ⟨?_, fun t ht => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, e, ← QuotientGroup.mk_pow,
      QuotientGroup.eq_one_iff]; exact h.1
  · obtain ⟨g, hg⟩ := h.2 t ht
    refine ⟨g, ?_⟩
    rw [← QuotientGroup.eq] at hg ⊢
    simpa [e] using hg

end Abs

section Model
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- The elements acting trivially at every place above `p` other than `e`. -/
def supp (M : Model q₀ d Ω) (p : ℕ) (e : Mat M.𝔤.D (ZMod p)) : Subgroup (gen Ω) :=
  meetK (plker M p) ((places M.𝔤 p).erase e)

instance (e : Mat M.𝔤.D (ZMod p)) : (supp M p e).Normal := Expansion.meetK_normal _

/-- The reduction modulo `p` has rich elements at every place. -/
structure RichAt (M : Model q₀ d Ω) (p : ℕ) [Fact p.Prime] : Prop extends RedAt M p where
  rich : ∀ (e : Mat M.𝔤.D (ZMod p)) G, PairM M.𝔤 e G G → e ≠ 0 → CritM M.𝔤 e G →
    ∃ u, RichM G u
  big : 2 * M.𝔤.D + 1 < p

variable (M) in
theorem large_richAt : Large fun p => ∀ [Fact p.Prime], ¬ p ∣ q₀ → RichAt M p :=
  (((large_red M).and (large_rich M.𝔤)).and (Large.gt (2 * M.𝔤.D + 1))).mono
    fun _ _ h _ hq => ⟨h.1.1 hq, h.1.2, h.2⟩

namespace RedAt
variable [hp : Fact p.Prime] (h : RedAt M p)
include h

theorem prim_of_mem {e : Mat M.𝔤.D (ZMod p)} (he : e ∈ places M.𝔤 p) :
    Expansion.Prim (zred M.𝔤 p) e := (mem_places M.𝔤 hp.out.ne_zero).1 he

variable {e : Mat M.𝔤.D (ZMod p)} (hpr : Expansion.Prim (zred M.𝔤 p) e)
include hpr

theorem exists_supp (g : gen Ω) : ∃ u ∈ supp M p e, u⁻¹ * g ∈ plker M p e := by
  obtain ⟨u, h1, h2⟩ := h.exists_lift hpr g
  exact ⟨u, mem_meetK.2 fun f hf => h2 f (h.prim_of_mem (mem_of_mem_erase hf))
    (ne_of_mem_erase hf), h1⟩

omit hpr in
theorem mem_ker_of_supp {u : gen Ω} (hu : u ∈ supp M p e) (he : u ∈ plker M p e) :
    u ∈ M.ker p := Expansion.mem_mker_of_plker M h.mod fun f hf => by
  by_cases hfe : f = e
  · exact hfe ▸ he
  · exact mem_meetK.1 hu f (mem_erase.2 ⟨hfe, hf⟩)

omit hpr

/-- A normal subgroup covering every place covers the reduction. -/
theorem covers_of_places {N : Subgroup (gen Ω)} [N.Normal]
    (hN : ∀ e ∈ places M.𝔤 p, N ⊔ plker M p e = ⊤) : N ⊔ M.ker p = ⊤ := by
  have := mker_normal M h.mod
  refine kcovers_iff.1 (covers_mono (covers_iInf (K := plker M p) (places M.𝔤 p)
    (fun e he => kcovers_iff.2 (hN e he))
    (fun e he => kcovers_iff.2 (h.comm_sup (h.prim_of_mem he))) fun e he T hT heT => ?_)
    (fun g hg => Expansion.mem_mker_of_plker M h.mod fun x hx =>
      Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg x) hx) le_rfl)
  exact kcovers_iff.1 fun g => let ⟨u, h1, h2⟩ := h.exists_lift (h.prim_of_mem he) g
    ⟨u, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.2 fun hf =>
      h2 f (h.prim_of_mem (hT hf)) fun e' => heT (e' ▸ hf), h1⟩

theorem exists_le_plker {N : Subgroup (gen Ω)} [N.Normal] (hN : N ⊔ M.ker p ≠ ⊤) :
    ∃ e ∈ places M.𝔤 p, N ≤ plker M p e := by
  by_contra hc
  push Not at hc
  exact hN (h.covers_of_places fun e he => (h.dich (h.prim_of_mem he) N).resolve_left (hc e he))

/-- Simplicity at a place. -/
theorem simple {e : QMat M.𝔤.D} (he : M.𝔤.IsPlace p e) {G : Type} [Group G] [Fintype G]
    {π : gen Ω →* G} (hπ : Presents (M.placeKer p e) π) :
    IsSimpleGroup G ∧ (∃ g h : G, g * h ≠ h * g) ∧ p ≤ Fintype.card G := by
  have hpr := prim_of_place he
  have hk : ∀ g, π g = 1 ↔ g ∈ plker M p (redM p e) := fun g =>
    (hπ.2 g).trans (Expansion.mem_placeKer M h.mod he g)
  obtain ⟨a, b, hab⟩ := h.exists_noncomm hpr
  rw [← hk, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hab
  refine ⟨@IsSimpleGroup.mk _ _ ⟨⟨_, _, hab⟩⟩ fun N hN => ?_, ⟨_, _, hab⟩, ?_⟩
  · rcases h.dich hpr (N.comap π) with H | H
    · refine Or.inl (eq_bot_iff.2 fun x hx => ?_)
      obtain ⟨g, rfl⟩ := hπ.1 x
      exact (hk g).2 (H hx)
    · refine Or.inr (eq_top_iff.2 fun x _ => ?_)
      obtain ⟨g, rfl⟩ := hπ.1 x
      obtain ⟨n, hn, y, hy, rfl⟩ := exists_of_sup_top H g
      rwa [map_mul, (hk y).2 hy, mul_one]
  · have ek : π.ker = plker M p (redM p e) := Subgroup.ext hk
    have := h.dvd_index hpr
    rw [← ek, Subgroup.index_ker, MonoidHom.range_eq_top.2 hπ.1, Subgroup.card_top,
      Nat.card_eq_fintype_card] at this
    exact Nat.le_of_dvd Fintype.card_pos this

end RedAt

/-- A rich element supported on one place. -/
theorem RichAt.exists_rich [Fact p.Prime] (h : RichAt M p) {e : Mat M.𝔤.D (ZMod p)}
    (hpr : Expansion.Prim (zred M.𝔤 p) e) :
    ∃ u ∈ supp M p e, u ∉ plker M p e ∧ RichK p (M.ker p) u := by
  obtain ⟨_, ⟨⟨⟨g, rfl⟩, h1⟩, hne, h2⟩⟩ := h.rich e _ (h.pair_cut hpr.1) hpr.2.1 (h.crit_cut _)
  obtain ⟨u, hu, hug⟩ := h.exists_supp hpr g
  have eu : h.cut hpr.1 u = h.cut hpr.1 g :=
    (hom_eq_iff _ _ _).2 ((h.cut_eq_one hpr.1 _).2 hug)
  have key : ∀ v ∈ supp M p e, h.cut hpr.1 v = 1 → v ∈ M.ker p := fun v hv hv1 =>
    h.mem_ker_of_supp hv ((h.cut_eq_one hpr.1 _).1 hv1)
  refine ⟨u, hu, fun h' => hne (eu ▸ (h.cut_eq_one hpr.1 _).2 h'),
    key _ (pow_mem hu _) (by rw [map_pow, eu, h1]), fun t ht => ?_⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h2 t ht
  obtain ⟨v, hv, hvk⟩ := h.exists_supp hpr k
  have ev : h.cut hpr.1 v = h.cut hpr.1 k :=
    (hom_eq_iff _ _ _).2 ((h.cut_eq_one hpr.1 _).2 hvk)
  refine ⟨v, key _ (mul_mem (inv_mem (mul_mem hv hu)) (mul_mem (pow_mem hu _) hv))
    ((hom_eq_iff _ _ _).1 ?_)⟩
  rw [map_mul, map_mul, map_pow, eu, ev, hk]

/-- No common quotient of the reductions modulo two distinct primes. -/
theorem noDiag_of {p' : ℕ} [hp : Fact p.Prime] [hp' : Fact p'.Prime] (h : RichAt M p)
    (h' : RichAt M p') (hne : p ≠ p') : Expansion.NoDiag (M.ker p) (M.ker p') := by
  intro H hH hA hB
  have := mker_normal M h.mod
  have := mker_normal M h'.mod
  by_cases hN : H ⊓ M.ker p' ⊔ M.ker p = ⊤
  · rw [← top_le_iff, ← hB]
    refine sup_le le_rfl fun g hg => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top (H := H ⊓ M.ker p') (N := M.ker p) hN g
    exact mul_mem hx.1 (hH ⟨hy, ((M.ker p').mul_mem_cancel_left hx.2).1 hg⟩)
  have := gker_normal (A := M.ker p) (B := M.ker p') hA
  obtain ⟨e, he, hle⟩ := h.exists_le_plker (N := H ⊓ M.ker p' ⊔ M.ker p) (by rwa [sup_assoc, sup_idem])
  have hpr := h.prim_of_mem he
  have := gker_normal (A := M.ker p') (B := plker M p e) hB
  have hAB : ∀ g ∈ H, g ∈ M.ker p' → g ∈ plker M p e := fun g hg h1 =>
    hle (Subgroup.mem_sup_left ⟨hg, h1⟩)
  have hC : H ⊓ plker M p e ⊔ M.ker p' ≠ ⊤ := fun hC => h.plker_ne_top hpr (top_le_iff.1
    (hA ▸ sup_le (fun g hg => (mem_gker hAB hg).1 (hC ▸ Subgroup.mem_top g))
      (Expansion.mker_le_plker M h.mod hpr.1)))
  obtain ⟨f, hf, hle'⟩ := h'.exists_le_plker (N := H ⊓ plker M p e ⊔ M.ker p') (by rwa [sup_assoc, sup_idem])
  obtain ⟨u, -, hu, hr⟩ := h'.exists_rich (h'.prim_of_mem hf)
  obtain ⟨v, hv, y, hy, rfl⟩ := exists_of_sup_top hB u
  have hvu : v⁻¹ * (v * y) ∈ M.ker p' := by rwa [inv_mul_cancel_left]
  have hr' := (hr.congr hvu).transfer hB hAB hv
  have hK : (p' : ZMod p) ≠ 0 := fun h0 => hne ((Nat.prime_dvd_prime_iff_eq hp.out hp'.out).1
    ((ZMod.natCast_eq_zero_iff _ _).1 h0))
  have := (hr'.map (h.cut hpr.1) fun g => (h.cut_eq_one hpr.1 g).2).le_card hK fun h1 =>
    hu (mul_mem (hle' (Subgroup.mem_sup_left ⟨hv, (h.cut_eq_one hpr.1 v).1 h1⟩))
      (Expansion.mker_le_plker M h'.mod (h'.prim_of_mem hf).1 hy))
  rw [Fintype.card_fin] at this
  have := h'.big
  omega

/-! ### Independence of coprime moduli -/

/-- The elements congruent to `1` modulo every prime factor of `q`. -/
def radK (M : Model q₀ d Ω) (q : ℕ) : Subgroup (gen Ω) := meetK (mfam M).ext q.primeFactors

instance (q : ℕ) : (radK M q).Normal := Expansion.meetK_normal _

theorem mem_radK {q : ℕ} (hq : q ∈ moduli q₀) {g : gen Ω} :
    g ∈ radK M q ↔ ∀ p ∈ q.primeFactors, g ∈ M.ker p := by
  rw [radK, mem_meetK]
  exact forall₂_congr fun p hp => by
    rw [(mfam M).ext_eq (Shared.mem_moduli_of_dvd hq (Nat.dvd_of_mem_primeFactors hp))]

theorem pf_moduli {q : ℕ} (hq : q ∈ moduli q₀) (hp : p ∈ q.primeFactors) :
    ∀ n, p ^ n ∈ moduli q₀ :=
  Shared.pow_mem_moduli (Shared.prime_of_mem_pf hq hp).1 (Shared.prime_of_mem_pf hq hp).2

theorem ker_le_radK {q : ℕ} (hq : q ∈ moduli q₀) : M.ker q ≤ radK M q := fun _ hg =>
  (mem_radK hq).2 fun _ hp => mker_anti M hq (Nat.dvd_of_mem_primeFactors hp) hg

theorem der_radK_le {q : ℕ} (hq : q ∈ moduli q₀) : der (radK M q) q ≤ M.ker q := fun g hg =>
  (mfam M).mem_of_ppow hq fun p hp => by
    have key : ∀ t, der (radK M q) t ≤ M.ker (p ^ (t + 1)) := fun t => by
      induction t with
      | zero => rw [zero_add, pow_one]; exact fun _ h => (mem_radK hq).1 h p hp
      | succ t ih =>
        refine Subgroup.commutator_le.2 fun a ha b hb => ?_
        have := Expansion.mker_comm M (pf_moduli hq hp _) (pf_moduli hq hp _) (ih ha) (ih hb)
        rw [← pow_add] at this
        exact mker_anti M (pf_moduli hq hp _) (pow_dvd_pow p (by omega)) this
    exact mker_anti M (pf_moduli hq hp _) (pow_dvd_pow p
      ((Nat.factorization_lt p hq.1.ne').le.trans (Nat.le_succ _))) (key q hg)

theorem dv_pow_sub {A : Type*} [Ring A] {m : ℕ} {a : A} (ha : Expansion.Dv m (a - 1)) (k : ℕ) :
    Expansion.Dv (m * m) (a ^ k - 1 - k • (a - 1)) := by
  induction k with
  | zero => simpa using Expansion.Dv.zero
  | succ k ih =>
    have e : a ^ (k + 1) - 1 - (k + 1) • (a - 1) =
        (a ^ k - 1 - k • (a - 1)) * a + k • ((a - 1) * (a - 1)) := by
      rw [pow_succ, succ_nsmul, ← smul_mul_assoc]
      have : (a ^ k - 1 - k • (a - 1)) * a = (a ^ k - 1) * a - k • (a - 1) * a := sub_mul _ _ _
      rw [this, mul_sub (k • (a - 1)), mul_one]
      noncomm_ring
    rw [e]
    exact (ih.mul_right a).add ((ha.mul ha).nsmul k)

theorem pow_mem_ker_succ {j : ℕ} (hm : ∀ n, p ^ n ∈ moduli q₀) {g : gen Ω}
    (hg : g ∈ M.ker (p ^ (j + 1))) : g ^ p ∈ M.ker (p ^ (j + 1 + 1)) := by
  rw [Expansion.mem_mker_dv M (hm _)] at hg ⊢
  rw [map_pow]
  have h1 := (dv_pow_sub hg p).of_dvd (n := p ^ (j + 1 + 1))
    (by rw [← pow_add]; exact pow_dvd_pow p (by omega))
  have h2 := hg.smul_smul p
  rw [← pow_succ'] at h2
  simpa using h1.add h2

theorem pow_mem_of_radK {q : ℕ} (hq : q ∈ moduli q₀) {g : gen Ω} (hg : g ∈ radK M q) :
    g ^ q ^ q ∈ M.ker q :=
  (mfam M).mem_of_ppow hq fun p hp => by
    have key : ∀ t, g ^ p ^ t ∈ M.ker (p ^ (t + 1)) := fun t => by
      induction t with
      | zero => simpa using (mem_radK hq).1 hg p hp
      | succ t ih => rw [pow_succ p t, pow_mul]; exact pow_mem_ker_succ (pf_moduli hq hp) ih
    obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) q
    rw [hc, pow_mul]
    exact mker_anti M (pf_moduli hq hp _) (pow_dvd_pow p
      ((Nat.factorization_lt p hq.1.ne').le.trans (Nat.le_succ _))) (pow_mem (key q) c)

/-- Coprime powers in a subgroup. -/
theorem mem_of_pow_coprime {Γ : Type} [Group Γ] {N : Subgroup Γ} {g : Γ} {a b : ℕ}
    (hab : a.Coprime b) (ha : g ^ a ∈ N) (hb : g ^ b ∈ N) : g ∈ N := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have : g ^ ((a : ℤ) * a.gcdA b + b * a.gcdB b) ∈ N := by
    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem ha _) (zpow_mem hb _)
  rwa [← h, zpow_one] at this

/-- The hypotheses on the prime factors of a modulus. -/
structure RadAt (M : Model q₀ d Ω) (q : ℕ) : Prop where
  mod : q ∈ moduli q₀
  rich : ∀ p ∈ q.primeFactors, ∃ _ : Fact p.Prime, RichAt M p

namespace RadAt
variable {q r : ℕ} (h : RadAt M q)
include h

theorem ext_eq (hp : p ∈ q.primeFactors) : (mfam M).ext p = M.ker p :=
  (mfam M).ext_eq (Shared.mem_moduli_of_dvd h.mod (Nat.dvd_of_mem_primeFactors hp))

theorem perfect (hp : p ∈ q.primeFactors) :
    KCovers ((mfam M).ext p) (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ :
      Subgroup (gen Ω)) := by
  obtain ⟨_, hr⟩ := h.rich p hp
  have := mker_normal M hr.mod
  rw [h.ext_eq hp]
  exact kcovers_iff.2 hr.perfect

theorem ne_of_coprime (h' : RadAt M r) (hc : q.Coprime r) {p' : ℕ} (hp : p ∈ q.primeFactors)
    (hp' : p' ∈ r.primeFactors) : p ≠ p' := fun e => by
  subst e
  exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc
    (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp'))

/-- Independence of distinct primes. -/
theorem sup_prime (h' : RadAt M r) {p' : ℕ} (hp : p ∈ q.primeFactors)
    (hp' : p' ∈ r.primeFactors) (hne : p ≠ p') : M.ker p ⊔ M.ker p' = ⊤ := by
  obtain ⟨_, a⟩ := h.rich p hp
  obtain ⟨_, b⟩ := h'.rich p' hp'
  have := mker_normal M a.mod
  have := mker_normal M b.mod
  by_contra hn
  obtain ⟨e, he, hle⟩ := b.exists_le_plker hn
  obtain ⟨f, hf, hle'⟩ := a.exists_le_plker (N := plker M p' e) fun ht =>
    b.plker_ne_top (b.prim_of_mem he) (top_le_iff.1 (ht ▸ sup_le le_rfl hle))
  obtain ⟨u, hu, hu', hr⟩ := a.exists_rich (a.prim_of_mem hf)
  have hpr := b.prim_of_mem he
  have hK : (p : ZMod p') ≠ 0 := fun h0 => hne ((Nat.prime_dvd_prime_iff_eq
    (Fact.out : p'.Prime) (Fact.out : p.Prime)).1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)).symm
  have := (hr.map (b.cut hpr.1) fun g hg => (b.cut_eq_one hpr.1 g).2 (hle hg)).le_card hK fun h1 =>
    hu' (hle' ((b.cut_eq_one hpr.1 u).1 h1))
  rw [Fintype.card_fin] at this
  have := a.big
  omega

theorem goursat {H : Subgroup (gen Ω)} (hH : ∀ p ∈ q.primeFactors, H ⊔ M.ker p = ⊤) :
    H ⊔ radK M q = ⊤ :=
  Expansion.goursat _ (fun p hp p' hp' hne => by
    obtain ⟨_, a⟩ := h.rich p hp
    obtain ⟨_, b⟩ := h.rich p' hp'
    rw [h.ext_eq hp, h.ext_eq hp']
    exact ⟨noDiag_of a b hne, h.sup_prime h hp hp' hne⟩) subset_rfl fun p hp => by
      rw [h.ext_eq hp]; exact hH p hp

theorem half (h' : RadAt M r) (hc : q.Coprime r) : M.ker q ⊔ radK M r = ⊤ :=
  h'.goursat fun p' hp' => by
    have h1 : KCovers ((mfam M).ext p') (radK M q) := kcovers_iff.2 (by
      rw [sup_comm]
      exact h.goursat fun p hp => by
        rw [h'.ext_eq hp']
        exact h'.sup_prime h hp' hp (h.ne_of_coprime h' hc hp hp').symm)
    rw [← h'.ext_eq hp']
    exact sup_top_mono (kcovers_iff.1 (der_covers h1 (h'.perfect hp') q)) (der_radK_le h.mod)
      le_rfl

/-- Independence of coprime moduli. -/
theorem crt (h' : RadAt M r) (hc : q.Coprime r) : M.ker q ⊔ M.ker r = ⊤ := by
  have := mker_normal M h.mod
  have := mker_normal M h'.mod
  have h1 : M.ker q ⊔ M.ker r ⊔ radK M q = ⊤ := by
    exact sup_top_mono (h'.half h hc.symm) le_sup_right le_rfl
  have h2 : M.ker q ⊔ M.ker r ⊔ radK M r = ⊤ :=
    sup_top_mono (h.half h' hc) le_sup_left le_rfl
  refine top_le_iff.1 (h2 ▸ sup_le le_rfl fun g hg => ?_)
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top h1 g
  refine mem_of_pow_coprime (a := q ^ q) (b := r ^ r) (hc.pow _ _) ?_
    (Subgroup.mem_sup_right (pow_mem_of_radK h'.mod hg))
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff x).2 hx, one_mul, ← QuotientGroup.mk_pow,
    QuotientGroup.eq_one_iff]
  exact Subgroup.mem_sup_left (pow_mem_of_radK h.mod hy)

end RadAt

variable (M) in
theorem exists_richAt : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    ∃ _ : Fact p.Prime, RichAt M p :=
  let ⟨p₀, H⟩ := large_richAt M
  ⟨p₀, fun p hp hq hlt => ⟨⟨hp⟩, have : Fact p.Prime := ⟨hp⟩; H p hp hlt hq⟩⟩

end Model

/-- Distinct large primes have no common quotient. -/
theorem noCommon : Shared.NoCommonC := by
  intro q₀ d Ω M
  obtain ⟨p₀, H⟩ := exists_richAt M
  refine ⟨p₀, fun p p' hp hp' hne hq hq' h0 h0' => ?_⟩
  obtain ⟨_, a⟩ := H p hp hq h0
  obtain ⟨_, b⟩ := H p' hp' hq' h0'
  exact noDiag_of a b hne

/-- Strong approximation modulo large primes. -/
theorem strong : Shared.StrongC := by
  intro q₀ d Ω M
  obtain ⟨p₀, H⟩ := exists_richAt M
  obtain ⟨p₁, r, σ, v, hσ, hsp⟩ := span_clause M
  have H' : ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → max p₀ p₁ < p → ∃ _ : Fact p.Prime, RichAt M p :=
    fun p hp hq hlt => H p hp hq (lt_of_le_of_lt (le_max_left _ _) hlt)
  have crt : ∀ q ∈ moduli q₀, ∀ r ∈ moduli q₀, q.Coprime r →
      (∀ p ∈ (q * r).primeFactors, max p₀ p₁ < p) → M.ker q ⊔ M.ker r = ⊤ := by
    intro q hq r hr hc hb
    rw [Nat.primeFactors_mul hq.1.ne' hr.1.ne'] at hb
    have R : ∀ m ∈ moduli q₀, (∀ p ∈ m.primeFactors, max p₀ p₁ < p) → RadAt M m :=
      fun m hm hb => ⟨hm, fun p hp => H' p (Shared.prime_of_mem_pf hm hp).1
        (Shared.prime_of_mem_pf hm hp).2 (hb p hp)⟩
    exact (R q hq fun p hp => hb p (mem_union_left _ hp)).crt
      (R r hr fun p hp => hb p (mem_union_right _ hp)) hc
  refine ⟨max p₀ p₁, fun p hp hq hlt e he G _ _ π hπ => ?_, fun p hp hq hlt e he g => ?_,
    ⟨r, σ, v, hσ, fun p hp hq hlt => hsp p hp hq (lt_of_le_of_lt (le_max_right _ _) hlt)⟩,
    crt, fun p p' hp hp' hne hq hq' h0 h0' N _ hN => ?_⟩
  · obtain ⟨_, a⟩ := H' p hp hq hlt
    exact a.simple he hπ
  · obtain ⟨_, a⟩ := H' p hp hq hlt
    obtain ⟨u, h1, h2⟩ := a.exists_lift (prim_of_place he) g
    exact ⟨u, (Expansion.mem_placeKer M a.mod he _).2 h1, fun f hf hne =>
      (Expansion.mem_placeKer M a.mod hf _).2 (h2 _ (prim_of_place hf) hne)⟩
  · refine top_le_iff.1 ((crt p (prime_mem_moduli hp hq) p' (prime_mem_moduli hp' hq')
      ((Nat.coprime_primes hp hp').2 hne) fun t ht => ?_).symm.le.trans hN)
    rw [Nat.primeFactors_mul hp.ne_zero hp'.ne_zero, hp.primeFactors, hp'.primeFactors] at ht
    simp only [mem_union, mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h0, h0']

end

end StrongApprox
