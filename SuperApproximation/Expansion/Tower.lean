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

public import SuperApproximation.Expansion.Levels

/-!
# A uniform spectral gap over a divisor-closed family of quotients

`Tower Γ` is a family of finite quotients of `Γ` indexed by a divisor-closed set of positive
integers, with the quotient at `r` a quotient of the one at `q` when `r ∣ q`.

`Tower.gap_of_growth` is the analogue of [Salehi Golsefidy, Super-approximation II,
Proposition 21]: growth of heavy sets in the sense of `Tower.Growth`, a polynomial lower bound
`Tower.MultBound` for the dimension of new representations, and a polynomial upper bound for
the orders of the quotients give a uniform spectral gap. No freeness of the generators and no
initial flatness are needed.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset Module
open Real (exp log exp_log exp_nat_mul exp_add exp_le_exp rpow_def_of_pos le_log_iff_exp_le rpow_le_rpow log_mul)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- A finite quotient of `Γ`. -/
structure FQuot (Γ : Type) [Group Γ] where
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  [dec : DecidableEq G]
  π : Γ →* G
  surj : Function.Surjective π

attribute [instance] FQuot.grp FQuot.fin FQuot.dec

/-- The trivial quotient. -/
def FQuot.triv (Γ : Type) [Group Γ] : FQuot Γ :=
  { G := Unit, π := 1, surj := fun _ => ⟨1, rfl⟩ }

/-- A divisor-closed family of finite quotients of `Γ`. Values of `quot` outside `mods` are
irrelevant. -/
structure Tower (Γ : Type) [Group Γ] where
  mods : Set ℕ
  pos : ∀ q ∈ mods, 0 < q
  dvd_mem : ∀ q ∈ mods, ∀ r, r ∣ q → r ∈ mods
  quot : ℕ → FQuot Γ
  ker_le : ∀ q ∈ mods, ∀ r, r ∣ q → (quot q).π.ker ≤ (quot r).π.ker

theorem rpow_eq_exp {q : ℕ} (hq : 0 < q) (e : ℝ) : (q : ℝ) ^ e = exp (e * log q) := by
  rw [rpow_def_of_pos (Nat.cast_pos.2 hq), mul_comm]

/-- A minimum of finitely many positive numbers. -/
theorem exists_pos_le_all (P : ℕ → ℝ → Prop) (hmono : ∀ q c c', P q c → c' ≤ c → P q c')
    (n : ℕ) (h : ∀ q < n, ∃ c, 0 < c ∧ P q c) : ∃ c, 0 < c ∧ ∀ q < n, P q c := by
  induction n with
  | zero => exact ⟨1, one_pos, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨c, hc, H⟩ := ih fun q hq => h q (by omega)
    obtain ⟨c', hc', H'⟩ := h n (by omega)
    refine ⟨min c c', lt_min hc hc', fun q hq => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · exact hmono _ _ _ (H q hq) (min_le_left _ _)
    · exact hmono _ _ _ H' (min_le_right _ _)

namespace Tower

variable {Γ : Type} [Group Γ] (T : Tower Γ)

/-- The kernel in `quot q` of the map to `quot r`. -/
def ker (q r : ℕ) : Subgroup (T.quot q).G := (T.quot r).π.ker.map (T.quot q).π

/-- New functions at level `q`: mean zero, and sum zero on every fibre of the map to the
quotient at any proper divisor of `q`. -/
def IsNew (q : ℕ) (f : (T.quot q).G → ℝ) : Prop :=
  ∑ x, f x = 0 ∧ ∀ r, r ∣ q → r ≠ q → CosetNull (T.ker q r) f

/-- Growth of heavy sets: for every `τ > 0` there are `ε > 0` and `C` such that for large `q`,
every finite symmetric `A ⊆ Γ` with `μ^{*n}(A) ≥ q ^ (-ε)` for some `n ≥ C log q` satisfies
`|π_q(A^{≤C})| ≥ q ^ (-τ) |π_q(Γ)|`. -/
def Growth (Ω : Finset Γ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∃ C q₁ : ℕ, ∀ q ∈ T.mods, q₁ ≤ q →
    ∀ (A : Finset Γ) (n : ℕ), (∀ g ∈ A, g⁻¹ ∈ A) → C * log q ≤ n →
      (q : ℝ) ^ (-ε) ≤ walkMass Ω n A →
      (q : ℝ) ^ (-τ) * Fintype.card (T.quot q).G ≤
        ((T.quot q).π '' Calculus.wordBall (A : Set Γ) C).ncard

/-- For large `q`, every nonzero right-invariant space of new real functions at level `q` has
dimension at least `q ^ δ`. -/
def MultBound (δ : ℝ) : Prop :=
  ∃ q₁ : ℕ, ∀ q ∈ T.mods, q₁ ≤ q → ∀ E : Submodule ℝ ((T.quot q).G → ℝ), E ≠ ⊥ → RInv E →
    (∀ f ∈ E, T.IsNew q f) → (q : ℝ) ^ δ ≤ finrank ℝ E

/-- The law of one step of the walk at level `q`. -/
def law (Ω : Finset Γ) (q : ℕ) : (T.quot q).G → ℝ := push Ω (T.quot q).π

variable {T}

theorem exists_factor {q r : ℕ} (hq : q ∈ T.mods) (hr : r ∣ q) :
    ∃ φ : (T.quot q).G →* (T.quot r).G, φ.comp (T.quot q).π = (T.quot r).π ∧
      Function.Surjective φ ∧ φ.ker = T.ker q r := by
  set π := (T.quot q).π
  set σ := (T.quot r).π
  let φ : (T.quot q).G →* (T.quot r).G :=
    π.liftOfSurjective (T.quot q).surj ⟨σ, T.ker_le q hq r hr⟩
  have hφ : ∀ g, φ (π g) = σ g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  refine ⟨φ, MonoidHom.ext hφ, fun y => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := (T.quot r).surj y
    exact ⟨π g, hφ g⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨g, rfl⟩ := (T.quot q).surj x
      exact ⟨g, (hφ g).symm.trans hx, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact (hφ g).trans hg

/-- One inductive step. -/
theorem gap_step {Ω : Finset Γ} (hΩ : Ω.Nonempty) {q : ℕ} (hq : q ∈ T.mods) {c : ℝ}
    (hold : ∀ r, r ∣ q → r ≠ q → Gap (T.law Ω r) c)
    (hnew : ∀ V : Submodule ℝ ((T.quot q).G → ℝ), (∀ f ∈ V, avg (T.law Ω q) f ∈ V) → RInv V →
      (∀ f ∈ V, T.IsNew q f) → BoundOn (T.law Ω q) V (1 - c)) : Gap (T.law Ω q) c := by
  set D := (q.divisors.filter (· ≠ q)).toList with hD
  have hmem : ∀ r, r ∈ D ↔ r ∣ q ∧ r ≠ q := fun r => by
    simp [hD, (T.pos q hq).ne']
  have hN : ∀ N ∈ D.map (T.ker q), N.Normal := by
    intro N hN
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hN
    obtain ⟨φ, -, -, h⟩ := exists_factor hq ((hmem r).1 hr).1
    rw [← h]; infer_instance
  refine gap_of_levels (isProb_push hΩ _) _ hN ?_ ?_
  · intro N hNL f hf hf0
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hNL
    obtain ⟨hr, hrq⟩ := (hmem r).1 hr
    obtain ⟨φ, hcomp, hsurj, hker⟩ := exists_factor hq hr
    rw [← hker] at hf
    exact bound_of_quot hΩ _ φ hsurj (by rw [hcomp]; exact hold r hr hrq) f hf hf0
  · refine hnew _ (fun f hf => avg_mem_newFns hN _ hf) (rInv_newSpace _) fun f hf => ?_
    obtain ⟨h0, h1⟩ := mem_newFns.1 hf
    exact ⟨h0, fun r hr hrq => h1 _ (List.mem_map_of_mem ((hmem r).2 ⟨hr, hrq⟩))⟩

/-- A uniform gap over a divisor-closed family of quotients. -/
theorem gap_of_growth {Ω : Finset Γ} (hΩ : Ω.Nonempty) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    (hgen : Subgroup.closure (Ω : Set Γ) = ⊤) {δ : ℝ} (hδ : 0 < δ) (hmult : T.MultBound δ)
    (M : ℕ) (hM : ∀ q ∈ T.mods, Fintype.card (T.quot q).G ≤ q ^ M) (hgrow : T.Growth Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ T.mods, Gap (T.law Ω q) c := by
  obtain ⟨τ, hτ, H⟩ := bound_of_grows.{0} hδ
  obtain ⟨ε, hε, C, q₁, hG⟩ := hgrow τ hτ
  obtain ⟨q₂, hmult⟩ := hmult
  obtain ⟨c, hc, ℓ₀, H⟩ := H ε hε C (C + 2) (M + 1) (by positivity) (by positivity)
  obtain ⟨q₃, hq₃⟩ := exists_nat_ge (exp (max ℓ₀ 1))
  set q₄ := max (max q₁ q₂) q₃ with hq₄
  obtain ⟨c', hc', hsmall⟩ := exists_pos_le_all (fun q c => q ∈ T.mods → Gap (T.law Ω q) c)
    (fun q c c' h hle hq => (h hq).mono hle) q₄ fun q _ => by
      obtain ⟨c, hc, h⟩ := exists_gap_push hΩ hgen (T.quot q).π (T.quot q).surj
      exact ⟨c, hc, fun _ => h⟩
  refine ⟨min c c', lt_min hc hc', fun q => ?_⟩
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq
  by_cases hlt : q < q₄
  · exact (hsmall q hlt hq).mono (min_le_right _ _)
  push Not at hlt
  have hq0 := T.pos q hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq0
  have hℓ : max ℓ₀ 1 ≤ log q := by
    rw [le_log_iff_exp_le hqR]
    exact hq₃.trans (Nat.cast_le.2 (le_trans (le_max_right _ _) hlt))
  have hℓ1 : 1 ≤ log q := (le_max_right _ _).trans hℓ
  refine gap_step hΩ hq (fun r hr hrq => ih r
    (lt_of_le_of_ne (Nat.le_of_dvd hq0 hr) hrq) (T.dvd_mem q hq r hr)) fun V hV hR hV' => ?_
  set n₀ := ⌈(C : ℝ) * log q⌉₊ + 1 with hn₀
  have hn₀C : (C : ℝ) * log q ≤ n₀ := by
    rw [hn₀]; push_cast; linarith [Nat.le_ceil ((C : ℝ) * log q)]
  have hn₀B : (n₀ : ℝ) ≤ (C + 2) * log q := by
    rw [hn₀]; push_cast
    linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ C * log q by positivity)]
  have hcard : (Fintype.card (T.quot q).G : ℝ) ≤ exp ((M + 1) * log q) := by
    calc _ ≤ (q : ℝ) ^ M := by exact_mod_cast hM q hq
      _ = exp (M * log q) := by rw [exp_nat_mul, exp_log hqR]
      _ ≤ _ := exp_le_exp.2 (by linarith)
  have hgr : Grows (T.law Ω q) C n₀ (exp (-ε * log q))
      (exp (-τ * log q) * Fintype.card (T.quot q).G) := by
    refine grows_of_lift hs _ fun A n hA hn hmass => ?_
    have := hG q hq (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlt) A n hA
      (hn₀C.trans (Nat.cast_le.2 hn))
    rw [rpow_eq_exp hq0, rpow_eq_exp hq0] at this
    exact this hmass
  have hb := H _ (T.law Ω q) (isProb_push hΩ _) (isSymm_push hs _) V (log q) n₀
    ((le_max_left _ _).trans hℓ) (Nat.succ_pos _) hn₀B hcard hgr hV hR fun E hE hne hRE => by
      rw [← rpow_eq_exp hq0]
      exact hmult q hq (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlt) E hne hRE
        fun f hf => hV' f (hE hf)
  exact fun f hf => (hb f hf).trans
    (mul_le_mul_of_nonneg_right (by linarith [min_le_left c c']) (nsq_nonneg f))

/-- A multiplicity bound `c |π_q(Γ)| ^ δ` together with `|π_q(Γ)| ≥ c' q` gives
`MultBound (δ / 2)`. -/
theorem multBound_of_card {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) {q₁ : ℕ}
    (hcard : ∀ q ∈ T.mods, q₁ ≤ q → b * q ≤ Fintype.card (T.quot q).G)
    (h : ∀ q ∈ T.mods, q₁ ≤ q → ∀ E : Submodule ℝ ((T.quot q).G → ℝ), E ≠ ⊥ → RInv E →
      (∀ f ∈ E, T.IsNew q f) → a * (Fintype.card (T.quot q).G : ℝ) ^ δ ≤ finrank ℝ E) :
    T.MultBound (δ / 2) := by
  obtain ⟨q₂, hq₂⟩ := exists_nat_ge (exp (2 * (-(log a + δ * log b)) / δ))
  refine ⟨max q₁ q₂, fun q hq hq' E hne hR hE => ?_⟩
  have hq1 : q₁ ≤ q := (le_max_left _ _).trans hq'
  have hq0 := T.pos q hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq0
  have hℓ : 2 * (-(log a + δ * log b)) / δ ≤ log q := by
    rw [le_log_iff_exp_le hqR]
    exact hq₂.trans (Nat.cast_le.2 ((le_max_right _ _).trans hq'))
  rw [div_le_iff₀ hδ] at hℓ
  refine le_trans ?_ (h q hq hq1 E hne hR hE)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (hcard q hq hq1) hδ.le) ha.le)
  rw [rpow_eq_exp hq0, rpow_def_of_pos (by positivity), log_mul hb.ne' hqR.ne', ← exp_log ha,
    ← exp_add, exp_le_exp]
  linarith

end Tower

end

end Expansion
