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

public import SuperApproximation.Bounded.Layer
public import SuperApproximation.Bounded.SquareFree

/-!
# Bounded commutator width

Modulo a large prime every element is a product of boundedly many commutators, by the
product theorem in each simple factor. In each deeper layer every element is a product of
commutators `⁅h k, g k⁆` with fixed `h k`. The Chinese remainder theorem glues the primes.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Products of commutators -/

section CProd
variable {G H : Type*} [Group G] [Group H] {n m : ℕ}

/-- The product of the commutators `⁅a i, b i⁆`. -/
def cprod (a b : Fin n → G) : G := (List.ofFn fun i => ⁅a i, b i⁆).prod

theorem cprod_zero (a b : Fin 0 → G) : cprod a b = 1 := rfl

theorem cprod_succ (a b : Fin (n + 1) → G) :
    cprod a b = ⁅a 0, b 0⁆ * cprod (fun i => a i.succ) (fun i => b i.succ) := by
  rw [cprod, List.ofFn_succ, List.prod_cons]; rfl

theorem cprod_one : cprod (fun _ : Fin n => (1 : G)) (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cprod_succ, ih]; simp

theorem cprod_append (a b : Fin n → G) (a' b' : Fin m → G) :
    cprod (Fin.append a a') (Fin.append b b') = cprod a b * cprod a' b' := by
  have : (fun i => ⁅Fin.append a a' i, Fin.append b b' i⁆) =
      Fin.append (fun i => ⁅a i, b i⁆) (fun i => ⁅a' i, b' i⁆) := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [cprod, this, List.ofFn_fin_append, List.prod_append]; rfl

theorem map_cprod (f : G →* H) (a b : Fin n → G) :
    f (cprod a b) = cprod (fun i => f (a i)) (fun i => f (b i)) := by
  simp [cprod, map_list_prod, Function.comp_def]

/-- `g` is a product of `n` commutators. -/
def IsCP (n : ℕ) (g : G) : Prop := ∃ a b : Fin n → G, cprod a b = g

theorem IsCP.mul {g h : G} (hg : IsCP n g) (hh : IsCP m h) : IsCP (n + m) (g * h) := by
  obtain ⟨a, b, rfl⟩ := hg; obtain ⟨a', b', rfl⟩ := hh
  exact ⟨_, _, cprod_append a b a' b'⟩

theorem IsCP.mono {g : G} (hg : IsCP n g) (h : n ≤ m) : IsCP m g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using hg.mul (m := k) ⟨_, _, cprod_one⟩

theorem IsCP.single (a b : G) : IsCP 1 ⁅a, b⁆ := ⟨fun _ => a, fun _ => b, by simp [cprod]⟩

theorem cprod_mem_commProds {G : Type} [Group G] (a b : Fin n → G) : cprod a b ∈ commProds Set.univ n :=
  ⟨_, by simp, fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact ⟨a i, trivial, b i, trivial, rfl⟩, rfl⟩

/-- The set of commutators. -/
def cset (G : Type*) [Group G] : Set G := {c | ∃ a b : G, ⁅a, b⁆ = c}

theorem isCP_of_ball {g : G} (h : g ∈ ball (cset G) n) : IsCP n g := by
  obtain ⟨l, hl, hc, rfl⟩ := h
  refine IsCP.mono ?_ hl
  clear hl
  induction l with
  | nil => exact ⟨Fin.elim0, Fin.elim0, rfl⟩
  | cons c l ih =>
    obtain ⟨a, b, e⟩ : ∃ a b : G, ⁅a, b⁆ = c := by
      rcases hc c (by simp) with h | ⟨a, b, e⟩
      · exact h
      · exact ⟨b, a, by rw [← commutatorElement_inv, e, inv_inv]⟩
    rw [List.prod_cons, List.length_cons, add_comm, ← e]
    exact (IsCP.single a b).mul (ih fun c hc' => hc c (by simp [hc']))

end CProd

/-! ### One simple factor -/

section Factor
variable {G : Type} [Group G] [Fintype G] {L m : ℕ} {δ : ℝ}

theorem closure_cset : Subgroup.closure (cset G) = commutator G := by
  rw [_root_.commutator_def, Subgroup.commutator_def]
  congr 1; ext c; simp [cset]

theorem closure_cset_top (hV : VarjuHyp G L m δ) : Subgroup.closure (cset G) = ⊤ := by
  have := hV.simple
  rw [closure_cset]
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator G)).resolve_left ?_
  intro h
  obtain ⟨g, k, hgk⟩ := hV.nonabelian
  have : ⁅g, k⁆ ∈ commutator G := Subgroup.commutator_mem_commutator trivial trivial
  rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
  exact hgk this

theorem index_le_card_cset (hV : VarjuHyp G L m δ) :
    (Fintype.card G : ℝ) ^ (1 / (L : ℝ)) ≤ (cset G).ncard := by
  obtain ⟨a, b, hab⟩ := hV.nonabelian
  let C := Subgroup.centralizer ({a} : Set G)
  have hC : C ≠ ⊤ := fun h => hab (Subgroup.mem_centralizer_singleton_iff.1
    (show b ∈ C from h ▸ Subgroup.mem_top b)).symm
  refine (hV.index C hC).trans ?_
  let f : G ⧸ C → G := Quotient.lift (fun g => ⁅a, g⁆) fun g k hgk => by
    have h1 : g⁻¹ * k ∈ C := QuotientGroup.leftRel_apply.1 hgk
    have h2 : g⁻¹ * k * a = a * (g⁻¹ * k) := Subgroup.mem_centralizer_singleton_iff.1 h1
    have : k * a⁻¹ * k⁻¹ = g * a⁻¹ * g⁻¹ := by
      have h3 : a⁻¹ * (g⁻¹ * k) = (g⁻¹ * k) * a⁻¹ := (Commute.inv_right (show Commute _ _ from h2)).symm
      calc k * a⁻¹ * k⁻¹ = g * ((g⁻¹ * k) * a⁻¹) * k⁻¹ := by group
        _ = g * (a⁻¹ * (g⁻¹ * k)) * k⁻¹ := by rw [h3]
        _ = _ := by group
    simp only [commutatorElement_def, mul_assoc] at this ⊢
    rw [this]
  have hf : Function.Injective f := by
    intro x y
    induction x using QuotientGroup.induction_on with | H g => ?_
    induction y using QuotientGroup.induction_on with | H k => ?_
    intro e
    change ⁅a, g⁆ = ⁅a, k⁆ at e
    rw [QuotientGroup.eq]
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    have e' : g * a⁻¹ * g⁻¹ = k * a⁻¹ * k⁻¹ := by
      simpa [commutatorElement_def, mul_assoc] using e
    have : Commute (g⁻¹ * k) a⁻¹ := by
      change _ = _
      calc g⁻¹ * k * a⁻¹ = g⁻¹ * (k * a⁻¹ * k⁻¹) * k := by group
        _ = g⁻¹ * (g * a⁻¹ * g⁻¹) * k := by rw [e']
        _ = _ := by group
    exact (Commute.inv_right_iff.1 this).eq
  have hsub : Set.range f ⊆ cset G := by
    rintro _ ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with | H g => exact ⟨a, g, rfl⟩
  have := Set.ncard_le_ncard hsub
  rw [Set.ncard_range_of_injective hf] at this
  exact_mod_cast this

theorem one_mem_cset : (1 : G) ∈ cset G := ⟨1, 1, by simp⟩

theorem inv_mem_cset : ∀ x ∈ cset G, x⁻¹ ∈ cset G := fun _ ⟨a, b, e⟩ =>
  ⟨b, a, by rw [← e, commutatorElement_inv]⟩

theorem card_ball_cset (hV : VarjuHyp G L m δ) (hδ : 0 < δ) (i : ℕ) :
    exp (min (log (Fintype.card G)) ((1 + δ) ^ i * (log (Fintype.card G) / L))) ≤
      (ball (cset G) (3 ^ i)).ncard := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction i with
  | zero =>
    have h := index_le_card_cset hV
    rw [rpow_exp Fintype.card_pos] at h
    refine (Real.exp_le_exp.2 (min_le_right _ _)).trans (le_trans (le_of_eq ?_)
      (h.trans (Nat.cast_le.2 (Set.ncard_le_ncard fun x hx => mem_ball hx le_rfl))))
    congr 1; ring
  | succ i ih =>
    set X := ball (cset G) (3 ^ i)
    have hcl : Subgroup.closure X = ⊤ := top_le_iff.1 (closure_cset_top hV ▸
      Subgroup.closure_mono fun x hx => mem_ball hx (Nat.one_le_pow _ _ (by norm_num)))
    have h := hV.prod X one_mem_ball (fun x => inv_mem_ball) hcl
    have hsub : ball X 3 ⊆ ball (cset G) (3 ^ (i + 1)) := by
      rw [pow_succ']; exact ball_ball
    refine le_trans ?_ (h.trans (Nat.cast_le.2 (Set.ncard_le_ncard hsub)))
    refine le_min ?_ ?_
    · refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le ih (by linarith))
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      rcases min_choice (log (Fintype.card G)) ((1 + δ) ^ i * (log (Fintype.card G) / L))
        with e | e <;> rw [e]
      · have := Real.log_natCast_nonneg (Fintype.card G)
        exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (le_of_eq (by ring))
    · exact (Real.exp_le_exp.2 (min_le_left _ _)).trans (Real.exp_log hG).le

/-- Bounded commutator width in a group satisfying Varjú's hypotheses. -/
theorem exists_width (hL : 2 ≤ L) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ (G : Type) [Group G] [Fintype G], VarjuHyp G L m δ → ∀ g : G, IsCP C g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (L : ℝ) (show (1 : ℝ) < 1 + δ by linarith)
  refine ⟨3 ^ i, fun G _ _ hV g => isCP_of_ball ?_⟩
  have h := card_ball_cset hV hδ i
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  rw [min_eq_left, Real.exp_log hG] at h
  · have : ball (cset G) (3 ^ i) = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; exact_mod_cast h)
    rw [this]; trivial
  · rw [mul_div_assoc', le_div_iff₀ hL0, mul_comm]
    exact mul_le_mul_of_nonneg_right hi.le (Real.log_natCast_nonneg _)

end Factor

/-! ### Gluing -/

section Glue
variable {Γ : Type} [Group Γ]

theorem cprod_congr (K : Subgroup Γ) [K.Normal] {n : ℕ} {a b a' b' : Fin n → Γ}
    (ha : ∀ i, (a i)⁻¹ * a' i ∈ K) (hb : ∀ i, (b i)⁻¹ * b' i ∈ K) :
    (cprod a b)⁻¹ * cprod a' b' ∈ K := by
  rw [← QuotientGroup.eq]
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  rw [map_cprod, map_cprod]
  congr 1 <;> funext i
  exacts [QuotientGroup.eq.2 (ha i), QuotientGroup.eq.2 (hb i)]

theorem ofFn_congr (K : Subgroup Γ) [K.Normal] {n : ℕ} {a a' : Fin n → Γ}
    (ha : ∀ i, (a i)⁻¹ * a' i ∈ K) : (List.ofFn a).prod⁻¹ * (List.ofFn a').prod ∈ K := by
  rw [← QuotientGroup.eq]
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  simp only [map_list_prod, List.map_ofFn]
  congr 2; funext i; exact QuotientGroup.eq.2 (ha i)

theorem conj_congr (K : Subgroup Γ) [K.Normal] {a a' : Γ} (ha : (a)⁻¹ * a' ∈ K) (u : Γ) :
    (a * u * a⁻¹)⁻¹ * (a' * u * a'⁻¹) ∈ K := by
  rw [← QuotientGroup.eq]
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  have : QuotientGroup.mk' K a = QuotientGroup.mk' K a' := QuotientGroup.eq.2 ha
  simp only [map_mul, map_inv, this]

theorem commProds_mono {C D : ℕ} {Y : Set Γ} (h : C ≤ D) : commProds Y C ⊆ commProds Y D :=
  fun _ ⟨l, hl, hc, e⟩ => ⟨l, hl.trans h, hc, e⟩

end Glue

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- A set of primes outside `q₀` larger than `p₀`. -/
def PSet (q₀ p₀ : ℕ) (J : Finset ℕ) : Prop := ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p

theorem PSet.mono {q₀ p₀ p₁ : ℕ} {J : Finset ℕ} (h : PSet q₀ p₁ J) (hle : p₀ ≤ p₁) :
    PSet q₀ p₀ J := fun p hp => ⟨(h p hp).1, (h p hp).2.1, hle.trans_lt (h p hp).2.2⟩

theorem PSet.sub {q₀ p₀ : ℕ} {I J : Finset ℕ} (h : PSet q₀ p₀ J) (hle : I ⊆ J) :
    PSet q₀ p₀ I := fun p hp => h p (hle hp)

theorem prod_pow_moduli {q₀ p₀ : ℕ} {J : Finset ℕ} (h : PSet q₀ p₀ J) (n : ℕ) :
    (∏ p ∈ J, p ^ n) ∈ moduli q₀ :=
  ⟨prod_pos fun p hp => pow_pos (h p hp).1.pos _, Nat.Coprime.prod_left fun p hp =>
    (pow_mem_moduli (h p hp).1 (h p hp).2.1 n).2⟩

theorem coprime_prod_pow {q₀ p₀ : ℕ} {J : Finset ℕ} (h : PSet q₀ p₀ J) {p : ℕ} (hp : p.Prime)
    (hpJ : p ∉ J) (n k : ℕ) : (∏ r ∈ J, r ^ n).Coprime (p ^ k) :=
  Nat.Coprime.prod_left fun r hr => Nat.Coprime.pow _ _
    ((Nat.coprime_primes (h r hr).1 hp).2 fun e => hpJ (e ▸ hr))

theorem mem_pf_prod_pow {q₀ p₀ : ℕ} {J : Finset ℕ} (h : PSet q₀ p₀ J) {n r : ℕ}
    (hr : r ∈ (∏ p ∈ J, p ^ n).primeFactors) : r ∈ J := by
  obtain ⟨h1, h2, -⟩ := Nat.mem_primeFactors.1 hr
  obtain ⟨p, hp, hd⟩ := (h1.prime.dvd_finsetProd_iff _).1 h2
  rwa [(Nat.prime_dvd_prime_iff_eq h1 (h p hp).1).1 (h1.dvd_of_dvd_pow hd)]

theorem mem_mker_prod_pow {p₀ : ℕ} {J : Finset ℕ} (h : PSet q₀ p₀ J) (n : ℕ) (g : gen Ω) :
    g ∈ M.ker (∏ p ∈ J, p ^ n) ↔ ∀ p ∈ J, g ∈ M.ker (p ^ n) := by
  refine ⟨fun hg p hp => mker_anti M (prod_pow_moduli h n) (dvd_prod_of_mem _ hp) hg, ?_⟩
  induction J using Finset.induction_on with
  | empty => exact fun _ => (mfam M).mem_of_ppow (prod_pow_moduli h n) (by simp)
  | insert p J hp ih =>
    intro hg
    have h' := h.sub (subset_insert p J)
    rw [prod_insert hp]
    exact mker_crt M (pow_mem_moduli (h p (mem_insert_self _ _)).1 (h p (mem_insert_self _ _)).2.1 n)
      (prod_pow_moduli h' n) (coprime_prod_pow h' (h p (mem_insert_self _ _)).1 hp n n).symm
      ⟨hg p (mem_insert_self _ _), ih h' fun r hr => hg r (mem_insert_of_mem hr)⟩

/-- The Chinese remainder theorem in the model. -/
theorem exists_mcrt {p₀ : ℕ} (hSt : Strong M p₀) {J : Finset ℕ} (hJ : PSet q₀ p₀ J) (n : ℕ)
    (t : ℕ → gen Ω) : ∃ g, ∀ p ∈ J, (t p)⁻¹ * g ∈ M.ker (p ^ n) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert p J hp ih =>
    have hJ' := hJ.sub (subset_insert p J)
    obtain ⟨g, hg⟩ := ih hJ'
    obtain ⟨hpp, hq, h0⟩ := hJ p (mem_insert_self _ _)
    have hm := pow_mem_moduli hpp hq n
    have hm' := prod_pow_moduli hJ' n
    have := mker_normal M hm
    have := mker_normal M hm'
    have hcrt := hSt.crt _ hm' _ hm (coprime_prod_pow hJ' hpp hp n n) fun r hr => by
      rw [Nat.primeFactors_mul hm'.1.ne' hm.1.ne', mem_union] at hr
      rcases hr with hr | hr
      · exact (hJ' r (mem_pf_prod_pow hJ' hr)).2.2
      · rwa [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hpp).1
          ((Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr))]
    obtain ⟨u, hu, v, hv, e⟩ := exists_of_sup_top hcrt (g⁻¹ * t p)
    refine ⟨g * u, fun r hr => ?_⟩
    rcases mem_insert.1 hr with rfl | hr
    · have : (t r)⁻¹ * (g * u) = v⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, mul_assoc, mul_assoc, e]; group
      rw [this]; exact inv_mem hv
    · rw [← mul_assoc]; exact mul_mem (hg r hr) ((mem_mker_prod_pow M hJ' n u).1 hu r hr)

/-- Gluing tuples. -/
theorem exists_mcrt_pi {p₀ : ℕ} (hSt : Strong M p₀) {J : Finset ℕ} (hJ : PSet q₀ p₀ J) (n : ℕ)
    {ι : Type*} (t : ℕ → ι → gen Ω) : ∃ g : ι → gen Ω, ∀ p ∈ J, ∀ i, (t p i)⁻¹ * g i ∈ M.ker (p ^ n) := by
  choose g hg using fun i => exists_mcrt M hSt hJ n fun p => t p i
  exact ⟨g, fun p hp i => hg i p hp⟩

/-- Commutator width modulo a product of large primes. -/
theorem exists_width_one (hS : StrongC) (hFa : FactorsC) :
    ∃ C p₀ : ℕ, ∀ J, PSet q₀ p₀ J → ∀ g : gen Ω, ∃ a b : Fin C → gen Ω,
      (cprod a b)⁻¹ * g ∈ M.ker (∏ p ∈ J, p) := by
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨L, m, p₁, δ, hL, hδ, hFa⟩ := hFa q₀ d Ω M
  obtain ⟨C, hC⟩ := exists_width (m := m) hL hδ
  refine ⟨C, max p₀ p₁, fun J hJ g => ?_⟩
  obtain ⟨Dc, -, hF, -, hker⟩ := exists_decomp' M hSt (P := fun _ G _ _ => VarjuHyp G L m δ)
    hFa hJ
  choose a b hab using fun i => hC _ (hF i).2 ((Dc.F i).π g)
  choose A hA using fun k => Dc.surj fun i => a i k
  choose B hB using fun k => Dc.surj fun i => b i k
  refine ⟨A, B, (hker J subset_rfl _).2 fun i _ => ?_⟩
  rw [map_mul, map_inv, inv_mul_eq_one, map_cprod, ← hab i]
  congr 1 <;> funext k
  exacts [congrFun (hA k) i, congrFun (hB k) i]

/-- Commutator width modulo `p^L` for one large prime. -/
theorem exists_width_pow (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (L : ℕ) :
    ∃ C p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∀ g : gen Ω, ∃ a b : Fin C → gen Ω,
      (cprod a b)⁻¹ * g ∈ M.ker (p ^ L) := by
  obtain ⟨C, p₀, hC⟩ := exists_width_one M hS hFa
  obtain ⟨p₁, hG⟩ := exists_goodPrime M hLa
  obtain ⟨n, p₂, h, hh⟩ := exists_shift M
  set P := max p₀ (max p₁ p₂)
  have key : ∀ L : ℕ, ∃ C : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → P < p → ∀ g : gen Ω,
      ∃ a b : Fin C → gen Ω, (cprod a b)⁻¹ * g ∈ M.ker (p ^ (L + 1)) := by
    intro L
    induction L with
    | zero =>
      refine ⟨C, fun p hp hq hlt g => ?_⟩
      simpa using hC {p} (by simpa [PSet] using ⟨hp, hq, (max_lt_iff.1 hlt).1⟩) g
    | succ j ih =>
      obtain ⟨C', ih⟩ := ih
      refine ⟨C' + n, fun p hp hq hlt g => ?_⟩
      obtain ⟨h1, h2⟩ := max_lt_iff.1 (max_lt_iff.1 hlt).2
      have G := hG p hp hq h1
      obtain ⟨a, b, hab⟩ := ih p hp hq hlt g
      obtain ⟨x, hx⟩ := G.exists_lv (Nat.le_add_left 1 j) hab
      obtain ⟨y, hy⟩ := hh p hp hq h2 x
      choose c hc using fun k => G.full (j + 1) (Nat.le_add_left 1 j) (y k)
      have hcp : Lv M p (j + 1) (cprod h c) x :=
        hy ▸ Lv.ofFn_prod G (Nat.le_add_left 1 j) fun k => (hc k).shift G (Nat.le_add_left 1 j) _
      refine ⟨Fin.append a h, Fin.append b c, ?_⟩
      rw [cprod_append, mul_inv_rev, mul_assoc]
      exact (hcp.mem_iff G (Nat.le_add_left 1 j) hx).2 rfl
  obtain ⟨C', hC'⟩ := key L
  exact ⟨C', P, fun p hp hq hlt g => let ⟨a, b, e⟩ := hC' p hp hq hlt g
    ⟨a, b, mker_anti M (pow_mem_moduli hp hq _) (pow_dvd_pow p L.le_succ) e⟩⟩

/-- Commutator width modulo `(∏ J)^L`. -/
theorem exists_width_prod (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (L : ℕ) :
    ∃ C p₀ : ℕ, ∀ J, PSet q₀ p₀ J → ∀ g : gen Ω, ∃ a b : Fin C → gen Ω,
      ∀ p ∈ J, (cprod a b)⁻¹ * g ∈ M.ker (p ^ L) := by
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨C, p₁, H⟩ := exists_width_pow M hS hFa hLa L
  refine ⟨C, max p₀ p₁, fun J hJ g => ?_⟩
  have : ∀ p, ∃ a b : Fin C → gen Ω, p ∈ J → (cprod a b)⁻¹ * g ∈ M.ker (p ^ L) := fun p => by
    by_cases hp : p ∈ J
    · obtain ⟨a, b, e⟩ := H p (hJ p hp).1 (hJ p hp).2.1 (max_lt_iff.1 (hJ p hp).2.2).2 g
      exact ⟨a, b, fun _ => e⟩
    · exact ⟨1, 1, fun h => absurd h hp⟩
  choose a b hab using this
  have hJ' := hJ.mono (le_max_left p₀ p₁)
  obtain ⟨A, hA⟩ := exists_mcrt_pi M hSt hJ' L a
  obtain ⟨B, hB⟩ := exists_mcrt_pi M hSt hJ' L b
  refine ⟨A, B, fun p hp => ?_⟩
  have := mker_normal M (pow_mem_moduli (hJ p hp).1 (hJ p hp).2.1 L)
  have := mul_mem (inv_mem (cprod_congr _ (hA p hp) (hB p hp))) (hab p hp)
  simpa [mul_assoc] using this

end Model

/-- Bounded commutator width. -/
theorem commWidth (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) : CommWidthC := by
  intro q₀ d Ω M L
  obtain ⟨C, p₀, H⟩ := exists_width_prod M hS hFa hLa L
  refine ⟨C, p₀, fun q hq hL g => ?_⟩
  obtain ⟨a, b, e⟩ := H q.primeFactors (fun p hp =>
    ⟨(prime_of_mem_pf hq hp).1, (prime_of_mem_pf hq hp).2, (hL p hp).1⟩) g
  exact ⟨_, cprod_mem_commProds a b, (mfam M).mem_of_ppow hq fun p hp =>
    mker_anti M (pow_mem_moduli (prime_of_mem_pf hq hp).1 (prime_of_mem_pf hq hp).2 L)
      (pow_dvd_pow p (hL p hp).2) (e p hp)⟩

end

end Expansion
