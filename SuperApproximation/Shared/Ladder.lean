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

public import SuperApproximation.Shared.Parts

/-!
# Combining bounded and large exponents

Growth at bounded exponents and growth at large exponents combine to growth at all moduli.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset
open Real (exp log)
open scoped commutatorElement

noncomputable section

theorem exp_pow_le {q : ℕ} {x : ℝ} {e : ℝ} (hx : 0 ≤ x) (h : x ≤ exp (e * log q)) (k : ℕ) :
    x ^ k ≤ exp (k * e * log q) := by
  rw [mul_assoc, Real.exp_nat_mul]; exact pow_le_pow_left₀ hx h k

theorem le_exp_of_pow_le {q k : ℕ} (hk : 0 < k) {x e : ℝ} (h : x ^ k ≤ exp (k * e * log q)) :
    x ≤ exp (e * log q) := by
  rw [mul_assoc, Real.exp_nat_mul] at h
  exact le_of_pow_le_pow_left₀ hk.ne' (Real.exp_pos _).le h

theorem exp_mono' {q : ℕ} {a b : ℝ} (h : a ≤ b) : exp (a * log q) ≤ exp (b * log q) :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg q))

theorem exp_add' (q : ℕ) (a b : ℝ) : exp ((a + b) * log q) = exp (a * log q) * exp (b * log q) := by
  rw [add_mul, Real.exp_add]

theorem exists_nat_ge_div (a : ℝ) {b : ℝ} (hb : 0 < b) : ∃ k : ℕ, 0 < k ∧ a ≤ k * b := by
  obtain ⟨k, hk⟩ := exists_nat_ge (a / b)
  refine ⟨k + 1, k.succ_pos, ?_⟩
  rw [div_le_iff₀ hb] at hk
  push_cast; nlinarith

section

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K : ℕ → Subgroup Γ} {M : ℕ}

theorem ball_subset_of {A : Set Γ} {H : Subgroup Γ} (h : A ⊆ H) (C : ℕ) : ball A C ⊆ H := by
  rintro _ ⟨l, -, hl, rfl⟩
  refine H.list_prod_mem fun a ha => ?_
  rcases hl a ha with h' | h'
  · exact h h'
  · simpa using H.inv_mem (h h')

theorem comm_list {S H H' : Subgroup Γ} [S.Normal] {A Y : Set Γ} {C : ℕ}
    (hY : KCovers S Y) (hYA : Y ⊆ ball A C)
    (hYH : Y ⊆ H) (hH : ∀ g ∈ H, ∀ h ∈ H, ⁅g, h⁆ ∈ H') (l : List Γ)
    (hlc : ∀ c ∈ l, ∃ a ∈ (Set.univ : Set Γ), ∃ b ∈ (Set.univ : Set Γ), c = ⁅a, b⁆) :
    ∃ c' ∈ ball A (l.length * (4 * C)) ∩ (H' : Set Γ),
      (QuotientGroup.mk' S c') = QuotientGroup.mk' S l.prod := by
  induction l with
  | nil => exact ⟨1, ⟨one_mem_ball, H'.one_mem⟩, rfl⟩
  | cons c l ih =>
    obtain ⟨c', ⟨h1, h2⟩, h3⟩ := ih fun c hc => hlc c (by simp [hc])
    obtain ⟨a, -, b, -, rfl⟩ := hlc c (by simp)
    obtain ⟨a', ha', ha⟩ := hY a
    obtain ⟨b', hb', hb⟩ := hY b
    have ea : QuotientGroup.mk' S a' = QuotientGroup.mk' S a := mk_eq_mk.2 ha
    have eb : QuotientGroup.mk' S b' = QuotientGroup.mk' S b := mk_eq_mk.2 hb
    refine ⟨⁅a', b'⁆ * c', ⟨?_, H'.mul_mem (hH a' (hYH ha') b' (hYH hb')) h2⟩, ?_⟩
    · rw [List.length_cons, Nat.succ_mul, add_comm]
      exact mul_mem_ball (comm_mem_ball (hYA ha') (hYA hb')) h1
    · rw [List.prod_cons, map_mul, map_mul, map_commutatorElement, map_commutatorElement,
        ea, eb, h3]

/-- One round of commutators. -/
theorem comm_round {S H H' : Subgroup Γ} [S.Normal] {A Y : Set Γ} {C W : ℕ}
    (hW : KCovers S (commProds Set.univ W)) (hY : KCovers S Y) (hYA : Y ⊆ ball A C)
    (hYH : Y ⊆ H) (hH : ∀ g ∈ H, ∀ h ∈ H, ⁅g, h⁆ ∈ H') :
    KCovers S (ball A (W * (4 * C)) ∩ H') := by
  intro g
  obtain ⟨c, ⟨l, hl, hlc, rfl⟩, hg⟩ := hW g
  obtain ⟨c', ⟨h1, h2⟩, h3⟩ := comm_list hY hYA hYH hH l hlc
  refine ⟨c', ⟨ball_le (Nat.mul_le_mul_right _ hl) h1, h2⟩, mk_eq_mk.1 ?_⟩
  exact h3.trans (mk_eq_mk.2 hg)

/-- `r` rounds of commutators. -/
theorem comm_rounds (hF : KFam F K M) (hc : KComm F K) {S : Subgroup Γ} [S.Normal]
    {A : Set Γ} {C W l D : ℕ} (hW : KCovers S (commProds Set.univ W)) (hl : l ∈ F) (hD : 0 < D)
    (hlD : ∀ p ∈ l.primeFactors, D ≤ l.factorization p)
    (hY : KCovers S (ball A C ∩ K (ppow l (· / D)))) (r : ℕ) :
    KCovers S (ball A (C * (4 * W) ^ r) ∩ K (ppow l fun m => min m (2 ^ r * (m / D)))) := by
  induction r with
  | zero =>
    have : (ppow l fun m => min m (2 ^ 0 * (m / D))) = ppow l (· / D) :=
      ppow_congr fun m => by simp [Nat.div_le_self]
    rw [this]; simpa using hY
  | succ r ih =>
    have := comm_round (H' := K (ppow l fun m => min m (2 ^ (r + 1) * (m / D)))) hW ih
      Set.inter_subset_left Set.inter_subset_right (fun g hg h hh => by
        have := hF.comm_double hc hl (fun m => min m (2 ^ r * (m / D))) (fun p hp => by
          have := hlD p hp
          have : 1 ≤ l.factorization p / D := (Nat.one_le_div_iff hD).2 this
          exact ⟨le_min (by omega) (Nat.mul_pos (by positivity) this), min_le_left _ _⟩) hg hh
        convert this using 3
        funext m
        rw [mul_min, ← mul_assoc, ← pow_succ']
        omega)
    rw [pow_succ, show C * ((4 * W) ^ r * (4 * W)) = W * (4 * (C * (4 * W) ^ r)) by ring]
    exact this

/-- The assembly count. -/
theorem assemble (hF : KFam F K M) {q s s' u l : ℕ} (hq : q ∈ F) (e : s * (u * l) = q)
    (c1 : s.Coprime (u * l)) (c2 : u.Coprime l) (hs' : ExactDvd s' s)
    {Y B Z : Set Γ} (hY : KCovers (K s') Y) (hY' : Y ⊆ K l) (hZ : ∀ b ∈ B, ∀ y ∈ Y, b * y ∈ Z)
    {x y : ℝ} (hx : x * (K l).index ≤ kcard (K l) B) (hy : (s : ℝ) * u ≤ y * s') :
    x * (K q).index ≤ y ^ M * kcard (K q) Z := by
  obtain ⟨t, rfl⟩ := hs'.1
  have hs0 : 0 < s' := Nat.pos_of_ne_zero fun h => by
    have := hF.pos q hq; simp [h] at e; omega
  have cst : s'.Coprime t := by simpa [Nat.mul_div_cancel_left _ hs0] using hs'.2
  subst e
  have hsd : s' * t ∈ F := hF.mem_of_dvd hq (dvd_mul_right _ _)
  have hul : u * l ∈ F := hF.mem_of_dvd hq (dvd_mul_left _ _)
  have fs := hF.mem_of_dvd hsd (dvd_mul_right s' t)
  have ft := hF.mem_of_dvd hsd (dvd_mul_left t s')
  have fu := hF.mem_of_dvd hul (dvd_mul_right u l)
  have fl := hF.mem_of_dvd hul (dvd_mul_left l u)
  have := hF.fin _ hq
  have := hF.fin _ fs
  have := hF.fin _ fl
  have h1 : ((K (s' * t * (u * l))).index : ℝ) ≤
      (K s').index * (t : ℝ) ^ M * ((u : ℝ) ^ M * (K l).index) :=
    (hF.index_mul_le hq c1).trans (mul_le_mul
      ((hF.index_mul_le hsd cst).trans (mul_le_mul_of_nonneg_left (hF.index_le ft) (by positivity)))
      ((hF.index_mul_le hul c2).trans (mul_le_mul_of_nonneg_right (hF.index_le fu) (by positivity)))
      (by positivity) (by positivity))
  have h2 := mul_le_kcard (hF.anti _ hq _ ((dvd_mul_right s' t).trans (dvd_mul_right _ _)))
    (hF.anti _ hq _ ((dvd_mul_left l u).trans (dvd_mul_left _ _))) hY hY' hZ
  have h3 : (t : ℝ) * u ≤ y := by
    have : (0 : ℝ) < s' := by exact_mod_cast hs0
    push_cast at hy
    nlinarith
  have h4 : (t : ℝ) ^ M * (u : ℝ) ^ M ≤ y ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 M
  rcases le_or_gt x 0 with hx0 | hx0
  · have : 0 ≤ y := le_trans (by positivity) h3
    exact (mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)).trans
      (mul_nonneg (by positivity) kcard_nonneg)
  calc x * (K (s' * t * (u * l))).index
      ≤ x * ((K s').index * (t : ℝ) ^ M * ((u : ℝ) ^ M * (K l).index)) := by gcongr
    _ = ((t : ℝ) ^ M * (u : ℝ) ^ M) * ((K s').index * (x * (K l).index)) := by ring
    _ ≤ y ^ M * kcard (K (s' * t * (u * l))) Z :=
      mul_le_mul h4 ((mul_le_mul_of_nonneg_left hx (by positivity)).trans h2) (by positivity)
        (le_trans (by positivity) h4)

theorem le_two_pow_mul_div {m D : ℕ} (hD : 0 < D) (hm : D ≤ m) : m ≤ 2 ^ (D + 1) * (m / D) := by
  have h1 := (Nat.one_le_div_iff hD).2 hm
  have h2 : m < D * (m / D + 1) := Nat.lt_mul_div_succ _ hD
  have h3 : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
  calc m ≤ D * (2 * (m / D)) := h2.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 2 ^ D * (2 * (m / D)) := Nat.mul_le_mul_right _ h3
    _ = _ := by ring

/-- The part of `q` with exponents above `L`. -/
def above (q L : ℕ) : ℕ := part q fun m => L < m

/-- The part of `q` with exponents in `(L, L']`. -/
def between (q L L' : ℕ) : ℕ := part q fun m => L < m ∧ m ≤ L'

theorem above_split (q : ℕ) {L L' : ℕ} (h : L ≤ L') :
    between q L L' * above q L' = above q L := by
  unfold between above
  rw [part_add fun m h => by omega]
  exact part_congr fun m => by omega

theorem split_three {q L L' : ℕ} (hq : q ≠ 0) (h : L ≤ L') :
    part q (· ≤ L) * (between q L L' * above q L') = q := by
  rw [above_split q h, above, part_congr (P := fun m => L < m) (Q := fun m => ¬ m ≤ L)
    fun m => by omega]
  exact part_mul_part hq

theorem lt_of_mem_above {q L p : ℕ} (hp : p ∈ (above q L).primeFactors) :
    L < (above q L).factorization p := by
  unfold above at *; rw [fact_part hp]; exact (mem_pf_part.1 hp).2

/-- Growth for the moduli satisfying `P`. -/
def GrowsIf (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) (τ : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q → P q →
    ∀ A : Finset Γ, Heavy Ω q ε C A →
      exp (-τ * log q) * (K q).index ≤ kcard (K q) (ball (A : Set Γ) C)

variable {Ω : Finset Γ}

theorem GrowsIf.imp {τ : ℝ} {P Q : ℕ → Prop} (h : GrowsIf Ω F K τ P)
    (hPQ : ∀ q ∈ F, Q q → P q) : GrowsIf Ω F K τ Q := by
  obtain ⟨ε, hε, C, N, H⟩ := h
  exact ⟨ε, hε, C, N, fun q hq hN hQ => H q hq hN (hPQ q hq hQ)⟩

theorem GrowsIf.or {τ : ℝ} {P Q : ℕ → Prop} (hF : KFam F K M) (h : GrowsIf Ω F K τ P)
    (h' : GrowsIf Ω F K τ Q) : GrowsIf Ω F K τ fun q => P q ∨ Q q := by
  obtain ⟨ε, hε, C, N, H⟩ := h
  obtain ⟨ε', hε', C', N', H'⟩ := h'
  refine ⟨min ε ε', lt_min hε hε', max C C', max N N', fun q hq hN hPQ A hA => ?_⟩
  have := hF.fin q hq
  rcases hPQ with h | h
  · exact (H q hq (le_of_max_le_left hN) h A
      (hA.mono (hF.pos q hq) (min_le_left _ _) (le_max_left _ _))).trans
      (kcard_mono (ball_le (le_max_left _ _)))
  · exact (H' q hq (le_of_max_le_right hN) h A
      (hA.mono (hF.pos q hq) (min_le_right _ _) (le_max_right _ _))).trans
      (kcard_mono (ball_le (le_max_right _ _)))

/-- One rung of the ladder. -/
theorem rung (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (hF : KFam F K M) (hc : KComm F K)
    (hB : ∀ L, BoundedGrowth Ω F K L) (hW : ∀ L, CommWidth F K L) {τ t εd : ℝ} {Cd L₀ Nd : ℕ}
    (ht : 0 < t) (hτ : t + M * (t + t) ≤ τ) (hεd : 0 < εd)
    (hd : ∀ q ∈ F, Nd ≤ q → ∀ l : ℕ, ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
      ∀ A : Finset Γ, Heavy Ω q εd Cd A →
        (q : ℝ) ^ (-t) * (K l).index ≤ kcard (K l) (ball (A : Set Γ) Cd))
    {L : ℕ} (hL : L₀ ≤ L) :
    ∃ L', L ≤ L' ∧ GrowsIf Ω F K τ fun q => (between q L L' : ℝ) ≤ exp (t * log q) := by
  obtain ⟨W, p₀, HW⟩ := hW L
  obtain ⟨β, hβ, Cb, Nb, HB⟩ := hB L p₀ t ht
  obtain ⟨D, hD, hDM⟩ := exists_nat_ge_div (M : ℝ) (half_pos hβ)
  refine ⟨max L D, le_max_left _ _, min εd (β / 4), lt_min hεd (by positivity),
    max (max Cd Cb) (Cd + Cb * 2 * (4 * W) ^ (D + 1)), max Nd Nb, fun q hq hN hu A hA => ?_⟩
  have hq0 := hF.pos q hq
  set l := above q (max L D) with hl
  have hsplit := split_three hq0.ne' (le_max_left L D)
  have hlq : ExactDvd l q := exact_part hq0.ne'
  have hlf : l ∈ F := hF.mem_of_dvd hq hlq.1
  have hl0 := (hF.pos l hlf).ne'
  have hlD : ∀ p ∈ l.primeFactors, D ≤ l.factorization p := fun p hp =>
    (le_max_right L D).trans (lt_of_mem_above hp).le
  have hdeep := hd q hq (le_of_max_le_left hN) l hlq
    (fun p hp => lt_of_le_of_lt (hL.trans (le_max_left _ _)) (lt_of_mem_above hp)) A
    (hA.mono hq0 (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _)))
  rw [rpow_exp hq0] at hdeep
  -- the shallow kernel
  set a := ppow l (· / D) with ha
  have had : a ^ D ∣ l := by
    have := ppow_dvd (q := l) (f := fun m => m / D * D) (g := id) fun p _ => Nat.div_mul_le_self _ _
    rwa [ppow_id hl0, ← ppow_pow] at this
  have haf : a ∈ F := hF.mem_of_dvd hlf ((dvd_pow_self a hD.ne').trans had)
  have := hF.fin a haf
  have hidx : ((K a).index : ℝ) ≤ exp (β / 2 * log q) := by
    refine le_exp_of_pow_le hD ?_
    calc ((K a).index : ℝ) ^ D ≤ ((a : ℝ) ^ M) ^ D := pow_le_pow_left₀ (by positivity) (hF.index_le haf) D
      _ = ((a ^ D : ℕ) : ℝ) ^ M := by push_cast; ring
      _ ≤ (q : ℝ) ^ M := by
        gcongr; exact Nat.le_of_dvd hq0 (had.trans hlq.1)
      _ = exp (M * log q) := by rw [← rpow_exp hq0, Real.rpow_natCast]
      _ ≤ _ := exp_mono' hDM
  obtain ⟨hsym, n, hn, hm⟩ := hA.mono hq0 (min_le_right _ _)
    ((le_max_right Cd Cb).trans (le_max_left _ _))
  rw [rpow_exp hq0] at hm
  have hheavy : Heavy Ω q β Cb (sqIn A (K a)) := by
    refine ⟨sqIn_symm hsym, n + n, hn.trans (by exact_mod_cast Nat.le_add_right n n), ?_⟩
    rw [rpow_exp hq0]
    have h1 := sq_walk_le (K := K a) hs hsym n
    have h2 : exp (β / 2 * log q) * exp (-β * log q) ≤ walk Ω n (· ∈ A) ^ 2 := by
      rw [← exp_add', show β / 2 + -β = ((2 : ℕ) : ℝ) * -(β / 4) by push_cast; ring, mul_assoc,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hm 2
    exact le_of_mul_le_mul_left ((h2.trans h1).trans
      (mul_le_mul_of_nonneg_right hidx (walk_nonneg _ _ _))) (Real.exp_pos _)
  obtain ⟨s', hs', hp₀, hloss, hcov⟩ := HB q hq (le_of_max_le_right hN) (part q (· ≤ L))
    (exact_part hq0.ne') (fun p hp => by rw [fact_part hp]; exact (mem_pf_part.1 hp).2) _ hheavy
  have hsf : s' ∈ F := hF.mem_of_dvd hq (hs'.1.trans (part_dvd hq0.ne'))
  have := hF.normal s' hsf
  have hwidth := HW s' hsf fun p hp => by
    have hp' : p ∈ (part q (· ≤ L)).primeFactors := Nat.primeFactors_mono hs'.1 (ppow_ne_zero q _) hp
    refine ⟨hp₀ p hp, ?_⟩
    have h1 : s'.factorization p ≤ (part q (· ≤ L)).factorization p :=
      (Nat.factorization_le_iff_dvd (hF.pos s' hsf).ne' (ppow_ne_zero q _)).2 hs'.1 p
    rw [fact_part hp'] at h1
    exact h1.trans (mem_pf_part.1 hp').2
  have hY0 : KCovers (K s') (ball (A : Set Γ) (Cb * 2) ∩ K a) := fun g => by
    obtain ⟨y, hy, hg⟩ := hcov g
    exact ⟨y, ⟨ball_ball (ball_mono sqIn_subset le_rfl hy), ball_subset_of sqIn_le _ hy⟩, hg⟩
  have hY := comm_rounds hF hc hwidth hlf hD hlD hY0 (D + 1)
  have hfull : (ppow l fun m => min m (2 ^ (D + 1) * (m / D))) = l := by
    refine Eq.trans (Finset.prod_congr rfl fun p hp => ?_) (ppow_id hl0)
    exact congrArg (p ^ ·) (min_eq_left (le_two_pow_mul_div hD (hlD p hp)))
  rw [hfull] at hY
  have c1 : (part q (· ≤ L)).Coprime (between q L (max L D) * l) := by
    rw [hl, above_split q (le_max_left L D)]
    exact coprime_part (P := (· ≤ L)) (Q := fun m => L < m) fun m h => by omega
  have c2 : (between q L (max L D)).Coprime l :=
    coprime_part (P := fun m => L < m ∧ m ≤ max L D) (Q := fun m => max L D < m) fun m h => by omega
  have hass := assemble hF hq hsplit c1 c2 hs' hY Set.inter_subset_right
    (Z := ball (A : Set Γ) (max (max Cd Cb) (Cd + Cb * 2 * (4 * W) ^ (D + 1))))
    (fun b hb y hy => ball_le (le_max_right _ _) (mul_mem_ball hb hy.1)) hdeep
    (y := exp ((t + t) * log q)) (by
      rw [rpow_exp hq0] at hloss
      rw [exp_add', mul_right_comm]
      exact mul_le_mul hloss hu (by positivity) (by positivity))
  rw [← Real.exp_nat_mul, ← mul_assoc] at hass
  refine le_of_mul_le_mul_left (a := exp (M * (t + t) * log q)) ?_ (Real.exp_pos _)
  refine le_trans ?_ hass
  rw [← mul_assoc, ← exp_add']
  exact mul_le_mul_of_nonneg_right (exp_mono' (by linarith)) (by positivity)

/-- The search for a light rung. -/
theorem rungs (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (hF : KFam F K M) (hc : KComm F K)
    (hB : ∀ L, BoundedGrowth Ω F K L) (hW : ∀ L, CommWidth F K L) {τ t εd : ℝ} {Cd L₀ Nd : ℕ}
    (ht : 0 < t) (hτ : t + M * (t + t) ≤ τ) (hεd : 0 < εd)
    (hd : ∀ q ∈ F, Nd ≤ q → ∀ l : ℕ, ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
      ∀ A : Finset Γ, Heavy Ω q εd Cd A →
        (q : ℝ) ^ (-t) * (K l).index ≤ kcard (K l) (ball (A : Set Γ) Cd))
    (R : ℕ) : ∀ L, L₀ ≤ L →
      GrowsIf Ω F K τ fun q => (above q L : ℝ) ≤ exp ((R + 1) * t * log q) := by
  induction R with
  | zero =>
    intro L hL
    obtain ⟨L', hL', H⟩ := rung hs hF hc hB hW ht hτ hεd hd hL
    refine H.imp fun q _ h => le_trans ?_ (by simpa using h)
    rw [← above_split q hL']
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (ppow_pos q fun m => if L' < m then m else 0))
  | succ R ih =>
    intro L hL
    obtain ⟨L', hL', H⟩ := rung hs hF hc hB hW ht hτ hεd hd hL
    refine (H.or hF (ih L' (hL.trans hL'))).imp fun q _ h => ?_
    rw [or_iff_not_imp_left, not_le]
    intro hu
    rw [← above_split q hL', Nat.cast_mul] at h
    refine le_of_mul_le_mul_left (a := exp (t * log q)) ?_ (Real.exp_pos _)
    rw [← exp_add']
    refine (mul_le_mul_of_nonneg_right hu.le (by positivity)).trans (h.trans_eq ?_)
    congr 2; push_cast; ring

end

theorem ladder : LadderC' := by
  intro Γ _ Ω F K M hs hF hc hB hW hDeep τ hτ
  have ht : 0 < τ / (2 * M + 1) := by positivity
  set t := τ / (2 * M + 1) with htdef
  have htτ : t + M * (t + t) ≤ τ := le_of_eq (by rw [htdef]; field_simp; ring)
  obtain ⟨εd, hεd, Cd, L₀, Nd, hd⟩ := hDeep t ht
  obtain ⟨R, -, hR⟩ := exists_nat_ge_div 1 ht
  obtain ⟨ε, hε, C, N, H⟩ := rungs hs hF hc hB hW ht htτ hεd hd R L₀ le_rfl
  refine ⟨ε, hε, C, N, fun q hq hN A hA => ?_⟩
  have hq0 := hF.pos q hq
  rw [rpow_exp hq0]
  refine H q hq hN ?_ A hA
  calc (above q L₀ : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq0 (part_dvd hq0.ne')
    _ = exp (1 * log q) := by rw [one_mul, Real.exp_log (by exact_mod_cast hq0)]
    _ ≤ _ := exp_mono' (by linarith)

end

end Shared
