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

public import SuperApproximation.Shared.Ladder

/-!
# Combining bounded and large exponents for exact covers
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset
open Real (exp log)

noncomputable section

section

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K : ℕ → Subgroup Γ} {M : ℕ}

theorem CoversIn.mono {H K : Subgroup Γ} {Y Z : Set Γ} (h : CoversIn H K Y) (hYZ : Y ⊆ Z) :
    CoversIn H K Z := fun g hg => let ⟨y, hy, h'⟩ := h g hg; ⟨y, hYZ hy, h'⟩

/-- Assembly of two covers over coprime moduli. -/
theorem covers_assemble (hF : KFam F K M) {s l e : ℕ} (hq : s * l ∈ F) (hc : s.Coprime l)
    {Y B Z : Set Γ} (hY : KCovers (K s) Y) (hY' : Y ⊆ K l) (hB : CoversIn (K e) (K l) B)
    (hZ : ∀ b ∈ B, ∀ y ∈ Y, b * y ∈ Z) : CoversIn (K e) (K (s * l)) Z := by
  intro g hg
  obtain ⟨b, hb, hbg⟩ := hB g hg
  obtain ⟨y, hy, hyg⟩ := hY (b⁻¹ * g)
  refine ⟨b * y, hZ b hb y hy, ?_⟩
  rw [mul_inv_rev, mul_assoc]
  exact hF.ker_mul hq hc ⟨hyg, (K l).mul_mem ((K l).inv_mem (hY' hy)) hbg⟩

/-- Exact covers for the moduli satisfying `P`. -/
def CoversIf (Ω : Finset Γ) (F : Set ℕ) (K : ℕ → Subgroup Γ) (τ : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C N₀ : ℕ, ∀ q ∈ F, N₀ ≤ q → P q →
    ∀ A : Finset Γ, Heavy Ω q ε C A →
      ∃ q' e : ℕ, ExactDvd q' q ∧ e ∣ q' ∧ (e : ℝ) * q ≤ exp (τ * log q) * q' ∧
        CoversIn (K e) (K q') (ball (A : Set Γ) C)

variable {Ω : Finset Γ}

theorem CoversIf.imp {τ : ℝ} {P Q : ℕ → Prop} (h : CoversIf Ω F K τ P)
    (hPQ : ∀ q ∈ F, Q q → P q) : CoversIf Ω F K τ Q := by
  obtain ⟨ε, hε, C, N, H⟩ := h
  exact ⟨ε, hε, C, N, fun q hq hN hQ => H q hq hN (hPQ q hq hQ)⟩

theorem CoversIf.or {τ : ℝ} {P Q : ℕ → Prop} (hF : KFam F K M) (h : CoversIf Ω F K τ P)
    (h' : CoversIf Ω F K τ Q) : CoversIf Ω F K τ fun q => P q ∨ Q q := by
  obtain ⟨ε, hε, C, N, H⟩ := h
  obtain ⟨ε', hε', C', N', H'⟩ := h'
  refine ⟨min ε ε', lt_min hε hε', max C C', max N N', fun q hq hN hPQ A hA => ?_⟩
  rcases hPQ with h | h
  · obtain ⟨a, e, h1, h2, h3, h4⟩ := H q hq (le_of_max_le_left hN) h A
      (hA.mono (hF.pos q hq) (min_le_left _ _) (le_max_left _ _))
    exact ⟨a, e, h1, h2, h3, h4.mono (ball_le (le_max_left _ _))⟩
  · obtain ⟨a, e, h1, h2, h3, h4⟩ := H' q hq (le_of_max_le_right hN) h A
      (hA.mono (hF.pos q hq) (min_le_right _ _) (le_max_right _ _))
    exact ⟨a, e, h1, h2, h3, h4.mono (ball_le (le_max_right _ _))⟩

/-- The arithmetic of the assembly. -/
theorem assemble_cover (hF : KFam F K M) {q s s' u l l' e : ℕ} (hq : q ∈ F)
    (hsplit : s * (u * l) = q) (c1 : s.Coprime (u * l)) (c2 : u.Coprime l)
    (hs' : ExactDvd s' s) (hl' : ExactDvd l' l) (he : e ∣ l') {Y B Z : Set Γ}
    (hY : KCovers (K s') Y) (hY' : Y ⊆ K l) (hB : CoversIn (K e) (K l') B)
    (hZ : ∀ b ∈ B, ∀ y ∈ Y, b * y ∈ Z) {x y z w : ℝ}
    (hx : (s : ℝ) ≤ x * s') (hy : (u : ℝ) ≤ y) (hz : (e : ℝ) * l ≤ z * l') (hw : x * y * z ≤ w) :
    ∃ q' e : ℕ, ExactDvd q' q ∧ e ∣ q' ∧ (e : ℝ) * q ≤ w * q' ∧ CoversIn (K e) (K q') Z := by
  have hq0 := hF.pos q hq
  subst hsplit
  obtain ⟨⟨a, rfl⟩, hs2⟩ := hs'
  obtain ⟨⟨b, rfl⟩, hl2⟩ := hl'
  have hs0 : 0 < s' := Nat.pos_of_ne_zero fun e => by simp [e] at hq0
  have hl0 : 0 < l' := Nat.pos_of_ne_zero fun e => by simp [e] at hq0
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at hq0
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun e => by simp [e] at hq0
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun e => by simp [e] at hq0
  rw [Nat.mul_div_cancel_left _ hs0] at hs2
  rw [Nat.mul_div_cancel_left _ hl0] at hl2
  have cs : s'.Coprime (u * (l' * b)) := c1.coprime_dvd_left (dvd_mul_right _ _)
  have csl : s'.Coprime l' := cs.coprime_dvd_right ((dvd_mul_right _ _).mul_left _)
  have hdvd : s' * l' ∣ s' * a * (u * (l' * b)) :=
    mul_dvd_mul (dvd_mul_right _ _) ((dvd_mul_right _ _).mul_left _)
  have hlf : l' * b ∈ F := hF.mem_of_dvd hq ((dvd_mul_left _ _).mul_left _)
  refine ⟨s' * l', e, ⟨hdvd, ?_⟩, he.mul_left _, ?_, covers_assemble hF (hF.mem_of_dvd hq hdvd)
    csl hY (hY'.trans (hF.anti _ hlf _ (dvd_mul_right _ _))) hB hZ⟩
  · rw [show s' * a * (u * (l' * b)) = s' * l' * (a * (u * b)) by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hs0 hl0)]
    have cl : l'.Coprime u := c2.symm.coprime_dvd_left (dvd_mul_right _ _)
    have c3 : l'.Coprime a :=
      (c1.symm.coprime_dvd_left ((dvd_mul_right _ _).mul_left _)).coprime_dvd_right
        (dvd_mul_left _ _)
    exact Nat.Coprime.mul_left
      (hs2.mul_right ((cs.coprime_dvd_right (dvd_mul_right _ _)).mul_right
        (cs.coprime_dvd_right ((dvd_mul_left _ _).mul_left _))))
      (c3.mul_right (cl.mul_right hl2))
  · push_cast at hx hz ⊢
    have hx' : (a : ℝ) ≤ x := le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 hs0)
    have hz' : (e : ℝ) * b ≤ z := le_of_mul_le_mul_right (by linarith) (Nat.cast_pos.2 hl0)
    have h1 : (a : ℝ) * u * (e * b) ≤ w :=
      le_trans (mul_le_mul (mul_le_mul hx' hy (by positivity) (le_trans (by positivity) hx')) hz'
        (by positivity) (mul_nonneg (le_trans (by positivity) hx') (le_trans (by positivity) hy))) hw
    calc (e : ℝ) * (s' * a * (u * (l' * b))) = a * u * (e * b) * (s' * l') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem crung (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (hF : KFam F K M) (hc : KComm F K)
    (hB : ∀ L, BoundedGrowth Ω F K L) (hW : ∀ L, CommWidth F K L) {τ t εd : ℝ} {Cd L₀ Nd : ℕ}
    (ht : 0 < t) (hτ : t + t + t ≤ τ) (hεd : 0 < εd)
    (hd : ∀ q ∈ F, Nd ≤ q → ∀ l : ℕ, ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
      ∀ A : Finset Γ, Heavy Ω q εd Cd A →
        ∃ l' e : ℕ, ExactDvd l' l ∧ e ∣ l' ∧ (e : ℝ) * l ≤ (q : ℝ) ^ t * l' ∧
          CoversIn (K e) (K l') (ball (A : Set Γ) Cd))
    {L : ℕ} (hL : L₀ ≤ L) :
    ∃ L', L ≤ L' ∧ CoversIf Ω F K τ fun q => (between q L L' : ℝ) ≤ exp (t * log q) := by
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
  obtain ⟨l', e, hl', he, hdl, hdeep⟩ := hd q hq (le_of_max_le_left hN) l hlq
    (fun p hp => lt_of_le_of_lt (hL.trans (le_max_left _ _)) (lt_of_mem_above hp)) A
    (hA.mono hq0 (min_le_left _ _) ((le_max_left _ _).trans (le_max_left _ _)))
  rw [rpow_exp hq0] at hdl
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
  rw [rpow_exp hq0] at hloss
  exact assemble_cover hF hq hsplit c1 c2 hs' hl' he hY Set.inter_subset_right hdeep
    (fun b hb y hy => ball_le (le_max_right _ _) (mul_mem_ball hb hy.1)) hloss hu hdl
    (by rw [← exp_add', ← exp_add']; exact exp_mono' hτ)

theorem crungs (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) (hF : KFam F K M) (hc : KComm F K)
    (hB : ∀ L, BoundedGrowth Ω F K L) (hW : ∀ L, CommWidth F K L) {τ t εd : ℝ} {Cd L₀ Nd : ℕ}
    (ht : 0 < t) (hτ : t + t + t ≤ τ) (hεd : 0 < εd)
    (hd : ∀ q ∈ F, Nd ≤ q → ∀ l : ℕ, ExactDvd l q → (∀ p ∈ l.primeFactors, L₀ < l.factorization p) →
      ∀ A : Finset Γ, Heavy Ω q εd Cd A →
        ∃ l' e : ℕ, ExactDvd l' l ∧ e ∣ l' ∧ (e : ℝ) * l ≤ (q : ℝ) ^ t * l' ∧
          CoversIn (K e) (K l') (ball (A : Set Γ) Cd))
    (R : ℕ) : ∀ L, L₀ ≤ L →
      CoversIf Ω F K τ fun q => (above q L : ℝ) ≤ exp ((R + 1) * t * log q) := by
  induction R with
  | zero =>
    intro L hL
    obtain ⟨L', hL', H⟩ := crung hs hF hc hB hW ht hτ hεd hd hL
    refine H.imp fun q _ h => le_trans ?_ (by simpa using h)
    rw [← above_split q hL']
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (ppow_pos q fun m => if L' < m then m else 0))
  | succ R ih =>
    intro L hL
    obtain ⟨L', hL', H⟩ := crung hs hF hc hB hW ht hτ hεd hd hL
    refine (H.or hF (ih L' (hL.trans hL'))).imp fun q _ h => ?_
    rw [or_iff_not_imp_left, not_le]
    intro hu
    rw [← above_split q hL', Nat.cast_mul] at h
    refine le_of_mul_le_mul_left (a := exp (t * log q)) ?_ (Real.exp_pos _)
    rw [← exp_add']
    refine (mul_le_mul_of_nonneg_right hu.le (by positivity)).trans (h.trans_eq ?_)
    congr 2; push_cast; ring

end

theorem coverLadder : CoverLadderC := by
  intro Γ _ Ω F K M hs hF hc hB hW hDeep τ hτ
  have ht : 0 < τ / 3 := by positivity
  set t := τ / 3 with htdef
  have htτ : t + t + t ≤ τ := le_of_eq (by rw [htdef]; field_simp; ring)
  obtain ⟨εd, hεd, Cd, L₀, Nd, hd⟩ := hDeep t ht
  obtain ⟨R, -, hR⟩ := exists_nat_ge_div 1 ht
  obtain ⟨ε, hε, C, N, H⟩ := crungs hs hF hc hB hW ht htτ hεd hd R L₀ le_rfl
  refine ⟨ε, hε, C, N, fun q hq hN A hA => ?_⟩
  have hq0 := hF.pos q hq
  rw [rpow_exp hq0]
  refine H q hq hN ?_ A hA
  calc (above q L₀ : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq0 (part_dvd hq0.ne')
    _ = exp (1 * log q) := by rw [one_mul, Real.exp_log (by exact_mod_cast hq0)]
    _ ≤ _ := exp_mono' (by linarith)

end

end Shared
