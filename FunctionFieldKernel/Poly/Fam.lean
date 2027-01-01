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

public import FunctionFieldKernel.Poly.Sums

/-!
# A family of pairs of affine forms
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon UniqueFactorizationMonoid
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-! ### The part prime to `M` -/

/-- The largest monic divisor of `x` prime to `M`. -/
def part (M x : F[X]) : F[X] := ((normalizedFactors x).filter fun p => ¬ p ∣ M).prod

lemma part_mem {M x p : F[X]} (h : p ∈ (normalizedFactors x).filter fun p => ¬ p ∣ M) :
    Irreducible p ∧ p.Monic ∧ p ∣ x ∧ ¬ p ∣ M := by
  rw [Multiset.mem_filter] at h
  have hx : x ≠ 0 := fun e => by simp [e] at h
  obtain ⟨h1, h2, h3⟩ := (Polynomial.mem_normalizedFactors_iff hx).1 h.1
  exact ⟨h1, h2, h3, h.2⟩

lemma part_monic (M x : F[X]) : (part M x).Monic :=
  Multiset.prod_induction Monic _ (fun _ _ => Monic.mul) monic_one fun _ h => (part_mem h).2.1

lemma part_dvd (M x : F[X]) : part M x ∣ x :=
  (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    ⟨C x.leadingCoeff, by rw [mul_comm, leadingCoeff_mul_prod_normalizedFactors]⟩

lemma part_cop (M x : F[X]) : IsCoprime (part M x) M := by
  refine Multiset.prod_induction (fun y => IsCoprime y M) _ (fun _ _ => IsCoprime.mul_left)
    isCoprime_one_left fun p hp => ?_
  exact (part_mem hp).1.coprime_iff_not_dvd.2 (part_mem hp).2.2.2

lemma dvd_part {M x a : F[X]} (hx : x ≠ 0) (ha : IsCoprime a M) : a ∣ part M x ↔ a ∣ x := by
  refine ⟨fun h => h.trans (part_dvd M x), fun h => ?_⟩
  have h1 : ((normalizedFactors x).filter fun p => p ∣ M).prod * part M x = normalize x := by
    rw [part, ← Multiset.prod_add, Multiset.filter_add_not, prod_normalizedFactors_eq hx]
  have h2 : IsCoprime a ((normalizedFactors x).filter fun p => p ∣ M).prod := by
    refine Multiset.prod_induction (fun y => IsCoprime a y) _ (fun _ _ => IsCoprime.mul_right)
      isCoprime_one_right fun p hp => ?_
    exact ha.of_isCoprime_of_dvd_right (Multiset.mem_filter.1 hp).2
  exact h2.dvd_of_dvd_mul_left (by rw [h1]; exact (dvd_normalize_iff).2 h)

/-! ### Affine forms -/

/-- The root of `α + β u` modulo `p`. -/
def root (p : Mon F) (α β : F[X]) : F[X] :=
  Classical.epsilon fun r : F[X] => (p : F[X]) ∣ α + β * r

lemma exists_root {p β : F[X]} (h : IsCoprime β p) (α : F[X]) : ∃ r, p ∣ α + β * r := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨-(a * α), b * α, by linear_combination (-α) * hab⟩

lemma root_spec {p : Mon F} {α β : F[X]} (h : IsCoprime β p) : (p : F[X]) ∣ α + β * root p α β :=
  Classical.epsilon_spec (exists_root h α)

lemma aff_sub {b α β u v : F[X]} (hc : IsCoprime b β) (hu : b ∣ α + β * u)
    (hv : b ∣ α + β * v) : b ∣ u - v :=
  hc.dvd_of_dvd_mul_left (by convert dvd_sub hu hv using 1; ring)

lemma aff_congr {b α β u v : F[X]} (h : b ∣ u - v) (hv : b ∣ α + β * v) : b ∣ α + β * u := by
  convert dvd_add hv (dvd_mul_of_dvd_right h β) using 1; ring

/-- A family of pairs `(α₁ + β₁ u, α₂ + β₂ u)` for `u` of degree less than `n`. -/
structure Fam (F : Type) [Field F] where
  M : F[X]
  α₁ : F[X]
  β₁ : F[X]
  α₂ : F[X]
  β₂ : F[X]
  n : ℕ

namespace Fam

variable (I : Fam F)

def f₁ (u : F[X]) : F[X] := I.α₁ + I.β₁ * u
def f₂ (u : F[X]) : F[X] := I.α₂ + I.β₂ * u

/-- The size of the family. -/
def X : ℝ := (qq F : ℝ) ^ I.n

def fam : Family (Mon F) F[X] :=
  ⟨I.X, low I.n, fun u => of (part I.M (I.f₁ u)), fun u => of (part I.M (I.f₂ u))⟩

/-- Standing hypotheses. -/
structure Hyp : Prop where
  small : ∀ p : Mon F, p.IsP → p.N < 5 → (p : F[X]) ∣ I.M
  β₁ : ∀ p : Mon F, p.IsP → ¬ (p : F[X]) ∣ I.M → ¬ (p : F[X]) ∣ I.β₁
  β₂ : ∀ p : Mon F, p.IsP → ¬ (p : F[X]) ∣ I.M → (p : F[X]) ∣ I.β₂ → ¬ (p : F[X]) ∣ I.α₂
  disj : ∀ p : Mon F, p.IsP → ¬ (p : F[X]) ∣ I.M → ∀ u, (p : F[X]) ∣ I.f₁ u →
    ¬ (p : F[X]) ∣ I.f₂ u
  ne₁ : ∀ u ∈ low I.n, I.f₁ u ≠ 0
  ne₂ : ∀ u ∈ low I.n, I.f₂ u ≠ 0

/-- The excluded residues modulo `p`. -/
def R (p : Mon F) : Finset F[X] :=
  if (p : F[X]) ∣ I.β₂ then {root p I.α₁ I.β₁ %ₘ (p : F[X])}
  else {root p I.α₁ I.β₁ %ₘ (p : F[X]), root p I.α₂ I.β₂ %ₘ (p : F[X])}

/-- The sifting primes. -/
def P (w : ℕ) : Finset (Mon F) := {p ∈ sp w | ¬ (p : F[X]) ∣ I.M}

/-- Density of survivors. -/
def V (w : ℕ) : ℝ := ∏ p ∈ I.P w, (1 - gd I.R p)

lemma card_R (p : Mon F) : #(I.R p) ≤ 2 := by
  unfold R; split_ifs
  · simp
  · exact card_le_two

lemma R_lt (p : Mon F) : ∀ s ∈ I.R p, s.degree < p.deg := by
  unfold R; split_ifs <;> simp [res_lt]

lemma gd_le (p : Mon F) : 0 ≤ gd I.R p ∧ gd I.R p ≤ 2 * rn p := by
  refine ⟨by unfold gd; positivity, ?_⟩
  rw [gd, rn, mul_one_div]; gcongr; exact_mod_cast I.card_R p

lemma mem_P {w : ℕ} {p : Mon F} : p ∈ I.P w ↔ (p.N < w ∧ p.IsP ∧ 5 ≤ p.N) ∧ ¬ (p : F[X]) ∣ I.M := by
  rw [P, mem_filter, mem_sp]

lemma gd_half {w : ℕ} {p : Mon F} (hp : p ∈ I.P w) : gd I.R p ≤ 1 := by
  have : (5 : ℝ) ≤ (qq F : ℝ) ^ p.deg := by rw [← N_cast]; exact_mod_cast ((I.mem_P).1 hp).1.2.2
  refine (I.gd_le p).2.trans ?_
  rw [rn, mul_one_div, div_le_one (by linarith)]; linarith

lemma V_nonneg (w : ℕ) : 0 ≤ I.V w := surv_nonneg fun _ hp => I.gd_half hp

lemma dens {w : ℕ} (hw : 5 ≤ w) : cm F / log w ^ 12 ≤ I.V w := by
  have h5 := one_le_log (le_refl 5)
  have := one_le_log hw
  have := cm_pos (F := F)
  refine le_trans ?_ (mertens le_rfl hw (I.P w) (gd I.R) fun p hp => ?_)
  · rw [div_eq_mul_one_div, ← one_div_pow]
    gcongr
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := I.mem_P.1 hp
    exact ⟨h2, h3, h1, I.gd_le p⟩

lemma ratio {v w : ℕ} (hv : 5 ≤ v) (hvw : v ≤ w) :
    cm F * (log v / log w) ^ 12 * I.V v ≤ I.V w := by
  have hsub : I.P v ⊆ I.P w := fun p hp => by
    rw [mem_P] at hp ⊢; exact ⟨⟨hp.1.1.trans_le hvw, hp.1.2⟩, hp.2⟩
  rw [V, V, ← prod_sdiff hsub]
  refine mul_le_mul_of_nonneg_right (mertens hv hvw _ _ fun p hp => ?_) (I.V_nonneg v)
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
  rw [mem_P] at h1 h2
  exact ⟨h1.1.2.1, not_lt.1 fun h => h2 ⟨⟨h, h1.1.2⟩, h1.2⟩, h1.1.1, I.gd_le p⟩

lemma coe₁ (u : F[X]) : (I.fam.z u : F[X]) = part I.M (I.f₁ u) := coe_of_monic (part_monic _ _)
lemma coe₂ (u : F[X]) : (I.fam.h u : F[X]) = part I.M (I.f₂ u) := coe_of_monic (part_monic _ _)

lemma cop₁ (u : F[X]) : IsCoprime (I.fam.z u : F[X]) I.M := by rw [coe₁]; exact part_cop _ _
lemma cop₂ (u : F[X]) : IsCoprime (I.fam.h u : F[X]) I.M := by rw [coe₂]; exact part_cop _ _

lemma not_dvd_M {p : Mon F} {a M : F[X]} (hp : p.IsP) (ha : IsCoprime a M)
    (h : (p : F[X]) ∣ a) : ¬ (p : F[X]) ∣ M := fun h' =>
  Prime.not_isUnit hp (ha.isUnit_of_dvd' h h')

variable {I}

namespace Hyp

variable (H : I.Hyp)
include H

lemma d₁ {u : F[X]} (hu : u ∈ low I.n) {a : Mon F} (ha : IsCoprime (a : F[X]) I.M) :
    a ∣ I.fam.z u ↔ (a : F[X]) ∣ I.f₁ u := by rw [dvd_iff, coe₁, dvd_part (H.ne₁ u hu) ha]

lemma d₂ {u : F[X]} (hu : u ∈ low I.n) {a : Mon F} (ha : IsCoprime (a : F[X]) I.M) :
    a ∣ I.fam.h u ↔ (a : F[X]) ∣ I.f₂ u := by rw [dvd_iff, coe₂, dvd_part (H.ne₂ u hu) ha]

lemma c₁ {a : Mon F} (ha : IsCoprime (a : F[X]) I.M) : IsCoprime (a : F[X]) I.β₁ :=
  cop_of fun p hp h1 => H.β₁ p hp (not_dvd_M hp ha (dvd_iff.1 h1))

lemma c₂ {a : Mon F} {u : F[X]} (ha : IsCoprime (a : F[X]) I.M) (hu : (a : F[X]) ∣ I.f₂ u) :
    IsCoprime (a : F[X]) I.β₂ :=
  cop_of fun p hp h1 h2 => H.β₂ p hp (not_dvd_M hp ha (dvd_iff.1 h1)) h2
    ((dvd_add_left (dvd_mul_of_dvd_left h2 u)).1 ((dvd_iff.1 h1).trans hu))

lemma mem_R {p : Mon F} (hp : p.IsP) (hM : ¬ (p : F[X]) ∣ I.M) (u : F[X]) :
    u %ₘ (p : F[X]) ∈ I.R p ↔ (p : F[X]) ∣ I.f₁ u ∨ (p : F[X]) ∣ I.f₂ u := by
  have key : ∀ {α β : F[X]}, ¬ (p : F[X]) ∣ β →
      (u %ₘ (p : F[X]) = root p α β %ₘ (p : F[X]) ↔ (p : F[X]) ∣ α + β * u) := fun {α β} h => by
    have hc := (hp.irr.coprime_iff_not_dvd.2 h)
    have hr := root_spec (α := α) hc.symm
    rw [res_eq (res_lt p _)]
    have := res_dvd p (root p α β)
    constructor
    · intro h'; exact aff_congr (by convert dvd_add h' this using 1; ring) hr
    · intro h'; convert dvd_sub (aff_sub hc h' hr) this using 1; ring
  unfold R f₁ f₂
  split_ifs with h
  · rw [mem_singleton, key (H.β₁ p hp hM)]
    exact ⟨Or.inl, fun h' => h'.resolve_right fun h' =>
      H.β₂ p hp hM h ((dvd_add_left (dvd_mul_of_dvd_left h u)).1 h')⟩
  · rw [mem_insert, mem_singleton, key (H.β₁ p hp hM), key h]

lemma cop (u : F[X]) (hu : u ∈ low I.n) : IsCoprime (I.fam.z u : F[X]) (I.fam.h u) :=
  cop_of fun p hp h1 h2 => by
    have hM := not_dvd_M hp (I.cop₁ u) (dvd_iff.1 h1)
    have hc := hp.irr.coprime_iff_not_dvd.2 hM
    exact H.disj p hp hM u ((H.d₁ hu hc).1 h1) ((H.d₂ hu hc).1 (dvd_iff.2 h2))

lemma mem_U {w : ℕ} {u : F[X]} (hu : u ∈ low I.n) :
    u ∈ I.fam.U (arith F) w ↔ ∀ p ∈ I.P w, u %ₘ (p : F[X]) ∉ I.R p := by
  rw [Family.mem_U]
  constructor
  · rintro ⟨-, r1, r2⟩ p hp hm
    obtain ⟨⟨h1, h2, -⟩, hM⟩ := I.mem_P.1 hp
    have hc := h2.irr.coprime_iff_not_dvd.2 hM
    rcases (H.mem_R h2 hM u).1 hm with h | h
    · exact absurd (r1 p h2 ((H.d₁ hu hc).2 h)) (not_le.2 h1)
    · exact absurd (r2 p h2 ((H.d₂ hu hc).2 h)) (not_le.2 h1)
  · intro h
    have key : ∀ p : Mon F, p.IsP → ¬ (p : F[X]) ∣ I.M →
        ((p : F[X]) ∣ I.f₁ u ∨ (p : F[X]) ∣ I.f₂ u) → w ≤ p.N := fun p hp hM hd =>
      not_lt.1 fun hlt => h p (I.mem_P.2 ⟨⟨hlt, hp, not_lt.1 fun h5 => hM (H.small p hp h5)⟩, hM⟩)
        ((H.mem_R hp hM u).2 hd)
    refine ⟨hu, fun p hp hd => ?_, fun p hp hd => ?_⟩
    · have hM := not_dvd_M hp (I.cop₁ u) (dvd_iff.1 hd)
      exact key p hp hM (Or.inl ((H.d₁ hu (hp.irr.coprime_iff_not_dvd.2 hM)).1 hd))
    · have hM := not_dvd_M hp (I.cop₂ u) (dvd_iff.1 hd)
      exact key p hp hM (Or.inr ((H.d₂ hu (hp.irr.coprime_iff_not_dvd.2 hM)).1 hd))

lemma sub_sub {w : ℕ} {a b : Mon F} (oa : IsCoprime (a : F[X]) I.M)
    (ob : IsCoprime (b : F[X]) I.M) {u : F[X]} (hu : u ∈ I.fam.sub (arith F) w a b) :
    I.fam.sub (arith F) w a b ⊆ cls I.n (a * b) u := by
  obtain ⟨hu, ua, ub⟩ := Family.mem_sub.1 hu
  have hu' : u ∈ low I.n := (Family.mem_U.1 hu).1
  have hab : IsCoprime (a : F[X]) b :=
    ((H.cop u hu').of_isCoprime_of_dvd_left (dvd_iff.1 ua)).of_isCoprime_of_dvd_right (dvd_iff.1 ub)
  intro v hv
  obtain ⟨hv, va, vb⟩ := Family.mem_sub.1 hv
  have hv' : v ∈ low I.n := (Family.mem_U.1 hv).1
  have ub' := (H.d₂ hu' ob).1 ub
  exact mem_cls.2 ⟨mem_low.1 hv', hab.mul_dvd
    (aff_sub (H.c₁ oa) ((H.d₁ hv' oa).1 va) ((H.d₁ hu' oa).1 ua))
    (aff_sub (H.c₂ ob ub') ((H.d₂ hv' ob).1 vb) ub')⟩

end Hyp

variable (I)

lemma sys {w : ℕ} {B : Mon F} (hB : ∀ p ∈ I.P w, ¬ p ∣ B) : Sys B (I.P w) I.R :=
  sys_primes (fun _ hp => (I.mem_P.1 hp).1.2.1) hB fun p _ => I.R_lt p

lemma sz_fam (a : Mon F) : sz I.n a = I.X / ((arith F).N a : ℝ) := by rw [arith_N, N_cast]; rfl

variable {I}

lemma err_ge {C : Consts} {κ : ℕ} (hCe : 1 ≤ C.Ce) (hκ : κ ≤ C.κ) {Y : ℝ} (hY : 0 ≤ Y)
    {w : ℕ} (hw : 5 ≤ w) : (w : ℝ) ^ κ ≤ C.err Y w := by
  have := bd_nonneg C.d hY
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  unfold Consts.err
  refine (pow_le_pow_right₀ hw1 hκ).trans (le_mul_of_one_le_left (by positivity) ?_)
  nlinarith

lemma err_nonneg (C : Consts) {Y : ℝ} (hY : 0 ≤ Y) (w : ℕ) : 0 ≤ C.err Y w := by
  have := bd_nonneg C.d hY
  have := C.Ce_nonneg
  unfold Consts.err; positivity

lemma Hyp.sq_one (H : I.Hyp) {w : ℕ} {a b : Mon F} (oa : IsCoprime (a : F[X]) I.M)
    (ob : IsCoprime (b : F[X]) I.M) :
    (#(I.fam.sub (arith F) w a b) : ℝ) ≤ sz I.n (a * b) + 1 := by
  have := sz_nonneg I.n (a * b)
  rcases (I.fam.sub (arith F) w a b).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  exact (Nat.cast_le.2 (card_le_card (H.sub_sub oa ob hu))).trans (card_cls_le _ _ _)

/-- The sieve estimates for the family. -/
lemma Hyp.sifted (H : I.Hyp) {C : Consts} {κ : ℕ} (hκ : Sieve F κ) (he : C.e = 12)
    (hc : C.c = cm F) (hCe : 2 ≤ C.Ce) (hκC : κ ≤ C.κ) {G : Type} [AddCommGroup G]
    {D : Det (Mon F) G} (hD : ∀ a, D.ok a → IsCoprime (a : F[X]) I.M) :
    Sifted C (arith F) D I.fam I.V := by
  have hX0 : 0 ≤ I.X := by unfold X; positivity
  refine ⟨fun w hw => ?_, fun v w hv hvw => ?_, fun w hw => ?_,
    fun v w a b hv hvw ra rb oa ob => ?_, fun w q _ oq => ?_⟩
  · rw [he, hc]; exact I.dens hw
  · rw [he, hc]; exact I.ratio hv hvw
  · have h1 := (abs_le.1 (hκ I.n 1 0 w (I.P w) I.R hw (filter_subset _ _)
      (I.sys fun p hp hd => Prime.not_dvd_one (I.mem_P.1 hp).1.2.1 (dvd_iff.1 hd))
      fun p _ => I.card_R p)).1
    have h2 := err_ge (by linarith) hκC hX0 hw
    have h3 : I.fam.U (arith F) w = {u ∈ cls I.n (1 : Mon F) 0 | ∀ p ∈ I.P w, u %ₘ (p : F[X]) ∉ I.R p} := by
      ext u
      rw [mem_filter, cls_one]
      exact ⟨fun h => ⟨(Family.mem_U.1 h).1, (H.mem_U (Family.mem_U.1 h).1).1 h⟩,
        fun h => (H.mem_U h.1).2 h.2⟩
    rw [sz_one] at h1
    rw [h3]
    change I.X * I.V w / 2 - C.err I.X w ≤ _
    unfold V; unfold X at h2 ⊢
    linarith
  · have hY0 := sz_nonneg I.n (a * b)
    have hV0 := I.V_nonneg v
    have hE0 := err_nonneg C hY0 v
    have h2 := err_ge (by linarith) hκC hY0 hv
    rw [sz_fam] at hE0 h2
    have e : 2 * I.V v * I.fam.X * (1 / ((arith F).N (a * b) : ℝ)) =
        2 * (sz I.n (a * b) * I.V v) := by rw [sz_fam]; change 2 * _ * I.X * _ = _; ring
    rw [e]
    change _ ≤ _ + C.err (I.X / _) v
    have hYV : 0 ≤ sz I.n (a * b) * I.V v := by positivity
    rcases (I.fam.sub (arith F) w a b).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    have h1 := (abs_le.1 (hκ I.n (a * b) u v (I.P v) I.R hv (filter_subset _ _)
      (I.sys fun p hp hd => absurd ((ra.mul rb) p (I.mem_P.1 hp).1.2.1 hd)
        (not_le.2 ((I.mem_P.1 hp).1.1.trans_le hvw))) fun p _ => I.card_R p)).2
    have h3 : #(I.fam.sub (arith F) w a b) ≤
        #({x ∈ cls I.n (a * b) u | ∀ p ∈ I.P v, x %ₘ (p : F[X]) ∉ I.R p}) := by
      refine card_le_card fun x hx => mem_filter.2 ⟨H.sub_sub (hD a oa) (hD b ob) hu hx,
        fun p hp => ?_⟩
      have hx' := (Family.mem_sub.1 hx).1
      obtain ⟨⟨k1, k2⟩, k3⟩ := I.mem_P.1 hp
      exact (H.mem_U (Family.mem_U.1 hx').1).1 hx' p (I.mem_P.2 ⟨⟨k1.trans_le hvw, k2⟩, k3⟩)
    have h4 := Nat.cast_le (α := ℝ).2 h3
    unfold V at hYV hV0 ⊢
    linarith
  · have oq' : IsCoprime ((q * q : Mon F) : F[X]) I.M := (hD q oq).mul_left (hD q oq)
    have o1 : IsCoprime ((1 : Mon F) : F[X]) I.M := isCoprime_one_left
    have h1 := H.sq_one (w := w) oq' o1
    have h2 := H.sq_one (w := w) o1 oq'
    rw [mul_one, sz_fam, (arith F).N_mul, Nat.cast_mul] at h1
    rw [one_mul, sz_fam, (arith F).N_mul, Nat.cast_mul] at h2
    change _ ≤ C.Ce * (I.X / _ + bd C.d (I.X / _) + 1)
    set Y := I.X / ((arith F).N q * (arith F).N q : ℝ)
    have hY0 : 0 ≤ Y := by positivity
    have := bd_nonneg C.d hY0
    have : 2 * (Y + bd C.d Y + 1) ≤ C.Ce * (Y + bd C.d Y + 1) := by gcongr
    linarith

end Fam

end

end Polys
