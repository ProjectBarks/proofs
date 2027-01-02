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

public import SuperApproximation.Expansion.Cheeger

/-!
# Cayley graphs, pushforwards and pointwise mixing

`unif S` is the uniform probability on a finite set `S`, and `push φ μ` the image of a measure
under a map. The main results are `gap_push_of_expands` (expansion of the Cayley graph of the
image set gives a gap for the image measure) and `cpow_le_of_gap_sq` (the pointwise bound
for a possibly bipartite walk).
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- The uniform probability on `S`. -/
def unif (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 / #S else 0

/-- The number of edges of the Cayley graph of `S` leaving `A`. -/
def boundary (S A : Finset G) : ℕ := ∑ s ∈ S, #{x ∈ A | s * x ∉ A}

/-- The Cheeger constant of the Cayley graph of `S` is at least `h`. -/
def CayleyExpands (S : Finset G) (h : ℝ) : Prop :=
  ∀ A : Finset G, 2 * #A ≤ Fintype.card G → h * #A ≤ boundary S A

theorem sum_unif_mul (S : Finset G) (f : G → ℝ) : ∑ x, unif S x * f x = (∑ x ∈ S, f x) / #S := by
  simp [unif, div_eq_inv_mul, mul_sum]

theorem isProb_unif {S : Finset G} (hS : S.Nonempty) : IsProb (unif S) := by
  refine ⟨fun s => by unfold unif; split_ifs <;> positivity, ?_⟩
  have := sum_unif_mul S fun _ => 1
  simp only [mul_one] at this
  rw [this]
  simp [hS.card_pos.ne']

theorem isSymm_unif {S : Finset G} (hS : ∀ s ∈ S, s⁻¹ ∈ S) : IsSymm (unif S) := fun s => by
  have : s⁻¹ ∈ S ↔ s ∈ S := ⟨fun h => by simpa using hS _ h, hS s⟩
  simp [unif, this]

theorem cut_unif (S A : Finset G) : cut (unif S) A = boundary S A / #S := by
  rw [cut_eq_card, sum_unif_mul, boundary, Nat.cast_sum]

theorem CayleyExpands.expands {S : Finset G} {h : ℝ} (H : CayleyExpands S h) :
    Expands (unif S) (h / #S) := fun A hA => by
  rw [cut_unif, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (H A hA) (Nat.cast_nonneg _)

theorem Expands.cayley {S : Finset G} {h : ℝ} (hS : S.Nonempty) (H : Expands (unif S) h) :
    CayleyExpands S (h * #S) := fun A hA => by
  have := H A hA
  rw [cut_unif, le_div_iff₀ (Nat.cast_pos.2 hS.card_pos)] at this
  linarith

theorem CayleyExpands.gap {S : Finset G} {h : ℝ} (hS : S.Nonempty) (hh : 0 ≤ h)
    (H : CayleyExpands S h) : Gap (unif S) ((h / #S) ^ 2 / 8) := by
  have := H.expands.gap (isProb_unif hS).nonneg (by positivity) (by rw [(isProb_unif hS).sum_eq]; norm_num)
  rwa [(isProb_unif hS).sum_eq, mul_one] at this

/-- The image under `φ` of the uniform probability on a finite set `Ω`. -/
def push {α : Type*} (Ω : Finset α) (φ : α → G) (x : G) : ℝ := #{a ∈ Ω | φ a = x} / #Ω

theorem sum_push_mul {α : Type*} (Ω : Finset α) (φ : α → G) (f : G → ℝ) :
    ∑ x, push Ω φ x * f x = (∑ a ∈ Ω, f (φ a)) / #Ω := by
  rw [← sum_fiberwise_of_maps_to (g := φ) (t := univ) (fun _ _ => mem_univ _), sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul, push]
  ring

theorem avg_push {α : Type*} (Ω : Finset α) (φ : α → G) (f : G → ℝ) (x : G) :
    avg (push Ω φ) f x = (∑ a ∈ Ω, f ((φ a)⁻¹ * x)) / #Ω := sum_push_mul Ω φ _

theorem isProb_push {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty) (φ : α → G) :
    IsProb (push Ω φ) := by
  refine ⟨fun s => by unfold push; positivity, ?_⟩
  have := sum_push_mul Ω φ fun _ => 1
  simp only [mul_one] at this
  rw [this]
  simp [hΩ.card_pos.ne']

theorem isSymm_push {Γ : Type*} [Group Γ] {Ω : Finset Γ} (hΩ : ∀ s ∈ Ω, s⁻¹ ∈ Ω) (φ : Γ →* G) :
    IsSymm (push Ω φ) := fun x => by
  unfold push
  congr 2
  refine card_nbij' (·⁻¹) (·⁻¹) ?_ ?_ (by simp [Set.LeftInvOn]) (by simp [Set.LeftInvOn])
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨hΩ a ha.1, by simp [ha.2]⟩
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨hΩ a ha.1, by simp [ha.2]⟩

theorem unif_le_push {α : Type*} (Ω : Finset α) (φ : α → G) (x : G) :
    1 / #Ω * unif (Ω.image φ) x ≤ push Ω φ x := by
  unfold unif push
  split_ifs with hx
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    have h1 : (1 : ℝ) ≤ #(Ω.image φ) := Nat.one_le_cast.2 (card_pos.2 ⟨_, hx⟩)
    have h2 : (1 : ℝ) ≤ #{b ∈ Ω | φ b = φ a} := Nat.one_le_cast.2 (card_pos.2 ⟨a, by simp [ha]⟩)
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right ((div_le_self zero_le_one h1).trans h2) (Nat.cast_nonneg _)
  · rw [mul_zero]; positivity

/-- Expansion of the Cayley graph of the image set gives a gap for the image measure. -/
theorem gap_push_of_expands {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty) (φ : α → G) {h : ℝ}
    (hh : 0 ≤ h) (H : CayleyExpands (Ω.image φ) h) :
    Gap (push Ω φ) ((h / #Ω) ^ 2 / (8 * #Ω)) := by
  have h1 := (H.gap (hΩ.image φ) hh).of_le (a := 1 / #Ω) (by positivity) (unif_le_push Ω φ)
  refine h1.mono ?_
  have h2 : (#(Ω.image φ) : ℝ) ≤ #Ω := Nat.cast_le.2 card_image_le
  have h3 : (0 : ℝ) < #(Ω.image φ) := Nat.cast_pos.2 (hΩ.image φ).card_pos
  calc (h / #Ω) ^ 2 / (8 * #Ω) = 1 / #Ω * ((h / #Ω) ^ 2 / 8) := by ring
    _ ≤ _ := by gcongr

/-- Conversely, a gap for the image measure gives expansion of the Cayley graph. -/
theorem expands_of_gap_push {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty) (φ : α → G) {c : ℝ}
    (hc : 0 ≤ c) (H : Gap (push Ω φ) c) : CayleyExpands (Ω.image φ) (c / 2) := by
  have h3 : (0 : ℝ) < #(Ω.image φ) := Nat.cast_pos.2 (hΩ.image φ).card_pos
  have hle : ∀ x, 1 / #(Ω.image φ) * push Ω φ x ≤ unif (Ω.image φ) x := fun x => by
    unfold unif
    split_ifs with hx
    · exact mul_le_of_le_one_right (by positivity) ((isProb_push hΩ φ).le_one x)
    · have : #{a ∈ Ω | φ a = x} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha e =>
        hx (mem_image.2 ⟨a, ha, e⟩))
      simp [push, this]
  have := ((H.of_le (by positivity) hle).expands (by positivity)).cayley (hΩ.image φ)
  rwa [show 1 / (#(Ω.image φ) : ℝ) * c / 2 * #(Ω.image φ) = c / 2 by field_simp] at this

/-! ### Mixing inside a subgroup -/

/-- Restriction of a function to a subgroup. -/
def restrict (N : Subgroup G) (f : G → ℝ) : N → ℝ := fun x => f x

variable {N : Subgroup G} [Fintype N]

theorem sum_restrict {f : G → ℝ} (hf : ∀ x, x ∉ N → f x = 0) :
    ∑ x : N, f x = ∑ x, f x := by
  classical
  rw [← sum_subtype (univ.filter (· ∈ N)) (by simp) f]
  exact sum_filter_of_ne fun x _ hx => by_contra fun h => hx (hf x h)

theorem restrict_avg {w : G → ℝ} (hw : ∀ x, x ∉ N → w x = 0) (f : G → ℝ) :
    restrict N (avg w f) = avg (restrict N w) (restrict N f) := by
  funext x
  exact (sum_restrict (f := fun s => w s * f (s⁻¹ * x)) fun s hs => by simp [hw s hs]).symm

theorem cpow_eq_zero {w : G → ℝ} (hw : ∀ x, x ∉ N → w x = 0) (n : ℕ) {x : G} (hx : x ∉ N) :
    cpow w n x = 0 := by
  induction n generalizing x with
  | zero =>
    have : x ≠ 1 := fun e => hx (e ▸ N.one_mem)
    simp [cpow_zero, dirac, this]
  | succ n ih =>
    refine sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ N
    · rw [ih fun h => hx (by simpa using N.mul_mem hs h), mul_zero]
    · rw [hw s hs, zero_mul]

theorem restrict_cpow {w : G → ℝ} (hw : ∀ x, x ∉ N → w x = 0) (n : ℕ) :
    restrict N (cpow w n) = cpow (restrict N w) n := by
  induction n with
  | zero => funext x; simp [restrict, cpow_zero, dirac]
  | succ n ih => rw [cpow_succ, cpow_succ, restrict_avg hw, ih]

/-- Pointwise mixing for a walk whose two-step measure is supported on a subgroup `N` and
has a gap there. This covers bipartite Cayley graphs. -/
theorem cpow_le_of_gap_sq {w : G → ℝ} (hw : IsProb w) (hs : IsSymm w)
    (hN : ∀ x, x ∉ N → avg w w x = 0) {c : ℝ} (hc : c ≤ 1)
    (H : Gap (restrict N (avg w w)) c) (k : ℕ) {n : ℕ} (hn : 2 * (k + 1) ≤ n) (x : G) :
    cpow w n x ≤ 1 / Fintype.card N + (1 - c) ^ (k + 1) := by
  have hp : IsProb (restrict N (avg w w)) :=
    ⟨fun s => (hw.mul hw).nonneg _, (sum_restrict hN).trans (hw.mul hw).sum_eq⟩
  have hpos : ∀ f : N → ℝ, 0 ≤ ip (avg (restrict N (avg w w)) f) f := fun f => by
    classical
    set F : G → ℝ := fun x => if h : x ∈ N then f ⟨x, h⟩ else 0 with hF
    have e : restrict N F = f := by funext x; simp [restrict, hF]
    have := nsq_nonneg (avg w F)
    rw [← ip_avg_sq_nonneg hs] at this
    rw [← e, ← restrict_avg hN]
    unfold ip
    rw [show (∑ x : N, restrict N (avg (avg w w) F) x * restrict N F x) =
      ∑ x : N, (fun y => avg (avg w w) F y * F y) x from rfl,
      sum_restrict (f := fun y => avg (avg w w) F y * F y) fun y hy => by simp [hF, hy]]
    exact this
  have hC : Contracts (restrict N (avg w w)) (1 - c) :=
    contracts_of_nonneg (fun s => hs.sq s) (by linarith) (fun f _ => hpos f)
      fun f hf => by simpa [hp.sum_eq] using H f hf
  refine hw.cpow_le hn (fun y => ?_) x
  rw [cpow_mul, show cpow w 2 = avg w w by rw [cpow_succ, cpow_one]]
  by_cases hy : y ∈ N
  · have := hC.cpow_le hp (by linarith) k ⟨y, hy⟩
    rwa [← restrict_cpow hN] at this
  · rw [cpow_eq_zero hN _ hy]
    have : 0 ≤ 1 - c := by linarith
    positivity

/-- The time after which `(1 - c) ^ k ≤ 1 / M` is logarithmic in `M`. -/
theorem exists_log_time {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∀ k : ℕ, C * (1 + Real.log M) ≤ k → (1 - c) ^ k ≤ 1 / M := by
  refine ⟨1 / c, by positivity, fun M hM k hk => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 : (1 - c) ^ k ≤ Real.exp (-c) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) k
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans ?_
  rw [one_div, ← Real.exp_log hM0, ← Real.exp_neg, Real.exp_le_exp]
  rw [one_div, inv_mul_le_iff₀ hc] at hk
  linarith

/-- If the Cayley graph of `φ(Ω)²` on the subgroup `N` expands with constant `h`, the
two-step walk has a gap on `N` depending only on `|Ω|` and `h`. -/
theorem gap_sq_of_expands {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty) (φ : α → G)
    (ψ : α × α → N) (hψ : ∀ a ∈ Ω ×ˢ Ω, (ψ a : G) = φ a.1 * φ a.2) {h : ℝ} (hh : 0 ≤ h)
    (H : CayleyExpands ((Ω ×ˢ Ω).image ψ) h) :
    (∀ x, x ∉ N → avg (push Ω φ) (push Ω φ) x = 0) ∧
      Gap (restrict N (avg (push Ω φ) (push Ω φ))) ((h / #Ω ^ 2) ^ 2 / (8 * #Ω ^ 2)) := by
  have e : avg (push Ω φ) (push Ω φ) = push (Ω ×ˢ Ω) fun a => φ a.1 * φ a.2 := by
    funext x
    rw [avg_push]
    have e1 : ∀ y, push (Ω ×ˢ Ω) (fun a => φ a.1 * φ a.2) y =
        ∑ y', push (Ω ×ˢ Ω) (fun a => φ a.1 * φ a.2) y' * (if y' = y then 1 else 0) := by simp
    rw [e1, sum_push_mul, sum_product, card_product, Nat.cast_mul, ← div_div]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    have e2 : ∀ y, push Ω φ y = ∑ y', push Ω φ y' * (if y' = y then 1 else 0) := by simp
    rw [e2, sum_push_mul]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    simp only [eq_inv_mul_iff_mul_eq]
  have hsupp : ∀ x, x ∉ N → avg (push Ω φ) (push Ω φ) x = 0 := fun x hx => by
    have : #{a ∈ Ω ×ˢ Ω | φ a.1 * φ a.2 = x} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha e' => hx (by rw [← e', ← hψ a ha]; exact (ψ a).2))
    rw [e]; simp [push, this]
  refine ⟨hsupp, ?_⟩
  have e3 : restrict N (avg (push Ω φ) (push Ω φ)) = push (Ω ×ˢ Ω) ψ := by
    funext x
    rw [restrict, e, push, push]
    congr 3
    exact filter_congr fun a ha => by rw [← hψ a ha, Subtype.coe_inj]
  rw [e3]
  have := gap_push_of_expands (hΩ.product hΩ) ψ hh H
  rwa [card_product, Nat.cast_mul, ← sq] at this

end

end Expansion
