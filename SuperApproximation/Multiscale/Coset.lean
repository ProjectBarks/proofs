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

public import SuperApproximation.Expansion.Expectation

/-!
# Mass of cosets

`mass μ P` is the mass that `μ` gives to the set `P`, and `cm μ H g` the mass of the left coset
`g H`. `Spread μ 𝒞 t` says that every left coset of every member of `𝒞` has mass at most `t`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Conj
variable {G : Type*} [Group G]

/-- The conjugate `g H g⁻¹`. -/
def cj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

theorem mem_cj {g x : G} {H : Subgroup G} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem cj_cj (g h : G) (H : Subgroup G) : cj g (cj h H) = cj (g * h) H := by
  ext x; simp [mem_cj, mul_assoc]

theorem cj_one (H : Subgroup G) : cj 1 H = H := by ext x; simp [mem_cj]

theorem cj_inj {g : G} {H K : Subgroup G} : cj g H = cj g K ↔ H = K :=
  ⟨fun h => by simpa [cj_cj, cj_one] using congrArg (cj g⁻¹) h, fun h => h ▸ rfl⟩

theorem cj_eq_self_iff {g : G} {H : Subgroup G} :
    cj g H = H ↔ g ∈ Subgroup.normalizer (H : Set G) :=
  Subgroup.mem_normalizer_iff_map_conj_eq.symm

theorem normalizer_ne_top [IsSimpleGroup G] {H : Subgroup G} (h1 : H ≠ ⊥) (h2 : H ≠ ⊤) :
    Subgroup.normalizer (H : Set G) ≠ ⊤ := fun h => by
  have := Subgroup.normalizer_eq_top_iff.1 h
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal H).elim h1 h2

end Conj

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- The mass of the set `P`. -/
def mass (μ : G → ℝ) (P : G → Prop) : ℝ := ∑ x, μ x * bit (P x)

theorem mass_nonneg {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (P : G → Prop) : 0 ≤ mass μ P :=
  sum_nonneg fun x _ => mul_nonneg (hμ x) (bit_nonneg _)

theorem mass_mono {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {P Q : G → Prop} (h : ∀ x, P x → Q x) :
    mass μ P ≤ mass μ Q :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bit_mono (h x)) (hμ x)

theorem mass_congr (μ : G → ℝ) {P Q : G → Prop} (h : ∀ x, P x ↔ Q x) : mass μ P = mass μ Q := by
  unfold mass; congr 1; funext x; rw [bit_congr (h x)]

theorem mass_le_sum {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (P : G → Prop) : mass μ P ≤ ∑ x, μ x :=
  sum_le_sum fun x _ => mul_le_of_le_one_right (hμ x) (bit_le_one _)

theorem IsProb.mass_le_one {μ : G → ℝ} (hμ : IsProb μ) (P : G → Prop) : mass μ P ≤ 1 :=
  hμ.sum_eq ▸ mass_le_sum hμ.nonneg P

theorem mass_eq_zero (μ : G → ℝ) {P : G → Prop} (h : ∀ x, ¬ P x) : mass μ P = 0 :=
  sum_eq_zero fun x _ => by rw [bit_neg (h x), mul_zero]

theorem exists_of_mass_pos {μ : G → ℝ} {P : G → Prop} (h : 0 < mass μ P) : ∃ x, P x := by
  by_contra h'
  push Not at h'
  rw [mass_eq_zero μ h'] at h
  exact lt_irrefl _ h

/-- Union bound. -/
theorem mass_exists_le {ι : Type*} {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : Finset ι)
    (P : ι → G → Prop) : mass μ (fun x => ∃ i ∈ E, P i x) ≤ ∑ i ∈ E, mass μ (P i) := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hμ x)
  by_cases h : ∃ i ∈ E, P i x
  · rw [bit_pos h]
    obtain ⟨i, hi, h⟩ := h
    exact (bit_pos h).symm.le.trans (single_le_sum (f := fun i => bit (P i x))
      (fun _ _ => bit_nonneg _) hi)
  · rw [bit_neg h]; exact sum_nonneg fun _ _ => bit_nonneg _

theorem sum_avg_mul (u v f : G → ℝ) :
    ∑ x, avg u v x * f x = ∑ a, u a * ∑ b, v b * f (a * b) := by
  simp only [avg, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul_left' a]
  simp

theorem mass_avg (u v : G → ℝ) (P : G → Prop) :
    mass (avg u v) P = ∑ a, u a * mass v fun b => P (a * b) := sum_avg_mul _ _ _

theorem mass_avg' (u v : G → ℝ) (P : G → Prop) :
    mass (avg u v) P = ∑ b, v b * mass u fun a => P (a * b) := by
  rw [mass_avg]
  simp only [mass, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

theorem mass_flp (u : G → ℝ) (P : G → Prop) : mass (flp u) P = mass u fun x => P x⁻¹ := by
  unfold mass flp
  rw [← sum_inv']
  simp

theorem isProb_flp {u : G → ℝ} (hu : IsProb u) : IsProb (flp u) :=
  ⟨fun _ => hu.nonneg _, by rw [sum_flp, hu.sum_eq]⟩

/-- The point mass at `y`. -/
def pt (y : G) : G → ℝ := fun x => bit (x = y)

theorem sum_pt_mul (y : G) (f : G → ℝ) : ∑ x, pt y x * f x = f y := by
  rw [sum_eq_single y (fun x _ hx => by rw [pt, bit_neg hx, zero_mul]) (by simp), pt,
    bit_pos rfl, one_mul]

theorem isProb_pt (y : G) : IsProb (pt y) :=
  ⟨fun _ => bit_nonneg _, by simpa using sum_pt_mul y fun _ => 1⟩

theorem avg_pt (y : G) (v : G → ℝ) (x : G) : avg (pt y) v x = v (y⁻¹ * x) := sum_pt_mul y _

theorem mass_avg_pt (y : G) (v : G → ℝ) (P : G → Prop) :
    mass (avg (pt y) v) P = mass v fun b => P (y * b) := by
  rw [mass_avg, sum_pt_mul]

theorem flp_pt (y : G) : flp (pt y) = pt y⁻¹ :=
  funext fun x => bit_congr inv_eq_iff_eq_inv

theorem mass_unif (A : Finset G) (P : G → Prop) : mass (unif A) P = (∑ x ∈ A, bit (P x)) / #A :=
  sum_unif_mul A _

theorem mass_push {α : Type*} (B : Finset α) (φ : α → G) (P : G → Prop) :
    mass (push B φ) P = (∑ a ∈ B, bit (P (φ a))) / #B := sum_push_mul B φ _

theorem sum_le_of_le {μ f : G → ℝ} (hμ : IsProb μ) {t : ℝ} (h : ∀ x, f x ≤ t) :
    ∑ x, μ x * f x ≤ t := by
  calc ∑ x, μ x * f x ≤ ∑ x, μ x * t :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ.nonneg x)
    _ = t := by rw [← sum_mul, hμ.sum_eq, one_mul]

/-! ### Cosets -/

/-- The mass of the left coset `g H`. -/
def cm (μ : G → ℝ) (H : Subgroup G) (g : G) : ℝ := mass μ fun x => g⁻¹ * x ∈ H

theorem cm_one (μ : G → ℝ) (H : Subgroup G) : cm μ H 1 = mass μ (· ∈ H) := by simp [cm]

/-- Every left coset of every member of `𝒞` has mass at most `t`. -/
def Spread (μ : G → ℝ) (𝒞 : Set (Subgroup G)) (t : ℝ) : Prop := ∀ H ∈ 𝒞, ∀ g, cm μ H g ≤ t

theorem cm_avg (u v : G → ℝ) (H : Subgroup G) (g : G) :
    cm (avg u v) H g = ∑ a, u a * cm v H (a⁻¹ * g) := by
  simp only [cm, mass_avg, mul_inv_rev, inv_inv, mul_assoc]

theorem cm_avg' (u v : G → ℝ) (H : Subgroup G) (g : G) :
    cm (avg u v) H g = ∑ b, v b * cm u (cj b H) (g * b⁻¹) := by
  rw [cm, mass_avg']
  refine sum_congr rfl fun b _ => ?_
  congr 1
  exact mass_congr _ fun a => by simp [mem_cj, mul_assoc]

theorem cm_flp (u : G → ℝ) (H : Subgroup G) (g : G) : cm (flp u) H g = cm u (cj g H) g⁻¹ := by
  rw [cm, cm, mass_flp]
  refine mass_congr _ fun x => ?_
  rw [mem_cj, ← H.inv_mem_iff]
  simp

theorem Spread.mono {μ : G → ℝ} {𝒞 𝒟 : Set (Subgroup G)} {s t : ℝ} (h : Spread μ 𝒞 s)
    (hD : 𝒟 ⊆ 𝒞) (hst : s ≤ t) : Spread μ 𝒟 t := fun H hH g => (h H (hD hH) g).trans hst

theorem Spread.left {u v : G → ℝ} {𝒞 : Set (Subgroup G)} {t : ℝ} (h : Spread v 𝒞 t)
    (hu : IsProb u) : Spread (avg u v) 𝒞 t := fun H hH g => by
  rw [cm_avg]; exact sum_le_of_le hu fun a => h H hH _

theorem Spread.right {u v : G → ℝ} {𝒞 : Set (Subgroup G)} {t : ℝ} (h : Spread u 𝒞 t)
    (hC : Shared.ConjInv 𝒞) (hv : IsProb v) : Spread (avg u v) 𝒞 t := fun H hH g => by
  rw [cm_avg']; exact sum_le_of_le hv fun b => h _ (hC H hH b) _

theorem Spread.flip {u : G → ℝ} {𝒞 : Set (Subgroup G)} {t : ℝ} (h : Spread u 𝒞 t)
    (hC : Shared.ConjInv 𝒞) : Spread (flp u) 𝒞 t := fun H hH g => by
  rw [cm_flp]; exact h _ (hC H hH g) _

theorem Spread.conv_pow {u : G → ℝ} {𝒞 : Set (Subgroup G)} {t : ℝ} (h : Spread u 𝒞 t)
    (hu : IsProb u) (k : ℕ) : Spread (cpow u (k + 1)) 𝒞 t := by
  rw [cpow_add, cpow_one]
  exact Spread.left h (isProb_cpow hu k)

/-- A subgroup almost contained in `K` has cosets of mass at most `L` times those of `K`. -/
theorem cm_le_of_almostLe {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {L : ℕ} {H K : Subgroup G}
    (hL : Shared.AlmostLe L H K) {t : ℝ} (ht : ∀ g, cm μ K g ≤ t) (g : G) :
    cm μ H g ≤ L * t := by
  classical
  have ht0 : 0 ≤ t := (mass_nonneg hμ _).trans (ht 1)
  set M := elts (H ⊓ K) with hM
  have hcard : #(elts H) = (K.subgroupOf H).index * #M := by
    have h1 : ∀ N : Subgroup G, #(elts N) = Nat.card N := fun N => by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => mem_elts)
    rw [hM, h1, h1, inf_comm]
    exact (Subgroup.relIndex_mul_card (H := K) (K := H)).symm
  have hcount : ∀ x, (#M : ℝ) * bit (g⁻¹ * x ∈ H) =
      ∑ h ∈ elts H, bit (g⁻¹ * x ∈ H ∧ (g * h)⁻¹ * x ∈ K) := fun x => by
    by_cases hx : g⁻¹ * x ∈ H
    · rw [bit_pos hx, mul_one]
      have e : M = {h ∈ elts H | h ∈ K} := by ext h; simp [hM, mem_elts]
      have e2 : #({h ∈ elts H | h ∈ K}) = #({h ∈ elts H | (g * h)⁻¹ * x ∈ K}) := by
        refine card_nbij' (fun h => g⁻¹ * x * h) (fun h => (g⁻¹ * x)⁻¹ * h) ?_ ?_ ?_ ?_
        · intro h hh
          simp only [coe_filter, Set.mem_ofPred_eq, mem_elts] at hh ⊢
          refine ⟨mul_mem hx hh.1, ?_⟩
          rw [show (g * (g⁻¹ * x * h))⁻¹ * x = h⁻¹ by group, K.inv_mem_iff]; exact hh.2
        · intro h hh
          simp only [coe_filter, Set.mem_ofPred_eq, mem_elts] at hh ⊢
          refine ⟨mul_mem (inv_mem hx) hh.1, ?_⟩
          rw [show (g⁻¹ * x)⁻¹ * h = ((g * h)⁻¹ * x)⁻¹ by group, K.inv_mem_iff]; exact hh.2
        · intro h _; group
        · intro h _; group
      rw [e, e2, ← sum_boole]
      refine sum_congr rfl fun h _ => ?_
      by_cases hK : (g * h)⁻¹ * x ∈ K <;> simp [bit, hx]
    · rw [bit_neg hx, mul_zero]
      exact (sum_eq_zero fun h _ => bit_neg fun h' => hx h'.1).symm
  have key : (#M : ℝ) * cm μ H g ≤ #(elts H) * t := by
    calc (#M : ℝ) * cm μ H g = ∑ h ∈ elts H, mass μ fun x => g⁻¹ * x ∈ H ∧ (g * h)⁻¹ * x ∈ K := by
          unfold cm mass
          rw [mul_sum, sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_left_comm, hcount, mul_sum]
      _ ≤ ∑ h ∈ elts H, t := sum_le_sum fun h _ =>
          (mass_mono hμ fun x hx => hx.2).trans (ht _)
      _ = _ := by simp
  rw [hcard, Nat.cast_mul] at key
  refine le_of_mul_le_mul_left (key.trans ?_) (card_elts_pos (H ⊓ K))
  have : ((K.subgroupOf H).index : ℝ) ≤ L := Nat.cast_le.2 hL
  calc _ = (#M : ℝ) * ((K.subgroupOf H).index * t) := by ring
    _ ≤ _ := by gcongr

/-! ### From a heavy coset to heavy subgroups -/

/-- If `a⁻¹ a' ∈ K` for all `a, a'` in `P`, the mass of `P` is controlled by `μ̃ * μ (K)`. -/
theorem sq_mass_le_corr {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {P : G → Prop} {K : Subgroup G}
    (h : ∀ a b, P a → P b → a⁻¹ * b ∈ K) : mass μ P ^ 2 ≤ mass (avg (flp μ) μ) (· ∈ K) := by
  rw [mass_avg, sq, ← sum_inv' fun a => flp μ a * _]
  simp only [flp, inv_inv]
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : P a
  · rw [bit_pos ha, mul_one]
    exact mul_le_mul_of_nonneg_left (mass_mono hμ fun b hb => h a b ha hb) (hμ a)
  · rw [bit_neg ha, mul_zero, zero_mul]
    exact mul_nonneg (hμ a) (mass_nonneg hμ _)

theorem sq_mass_le_corr' {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {P : G → Prop} {K : Subgroup G}
    (h : ∀ a b, P a → P b → a * b⁻¹ ∈ K) : mass μ P ^ 2 ≤ mass (avg μ (flp μ)) (· ∈ K) := by
  have := sq_mass_le_corr (μ := flp μ) (P := fun x => P x⁻¹) (K := K) (fun _ => hμ _)
    fun a b ha hb => by simpa using h a⁻¹ b⁻¹ ha hb
  rwa [flp_flp, mass_flp, mass_congr μ (Q := P) fun x => by simp] at this

/-- A heavy coset of `u * δ_y * v` comes from a heavy subgroup for `ũ * u` whose conjugate by
`y⁻¹` is heavy for `v * ṽ`. -/
theorem exists_heavy_pair {u v : G → ℝ} (hu : IsProb u) (hv : IsProb v) {y g : G}
    {H : Subgroup G} {t : ℝ} (ht : 0 ≤ t) (h : 2 * t < cm (avg u (avg (pt y) v)) H g) :
    ∃ c : G, t ^ 2 < mass (avg (flp u) u) (· ∈ cj c H) ∧
      t ^ 2 < mass (avg v (flp v)) (· ∈ cj y⁻¹ (cj c H)) := by
  set q : G → ℝ := fun a => cm (avg (pt y) v) H (a⁻¹ * g) with hq
  set r : G → ℝ := fun a => mass u fun a' => a⁻¹ * a' ∈ cj (a⁻¹ * g) H with hr
  have hsame : ∀ a b a', g⁻¹ * (a * b) ∈ H →
      (g⁻¹ * (a' * b) ∈ H ↔ a⁻¹ * a' ∈ cj (a⁻¹ * g) H) := fun a b a' hab => by
    rw [mem_cj, show (a⁻¹ * g)⁻¹ * (a⁻¹ * a') * (a⁻¹ * g) =
      g⁻¹ * (a' * b) * (g⁻¹ * (a * b))⁻¹ by group]
    exact (H.mul_mem_cancel_right (H.inv_mem hab)).symm
  by_contra hne
  have hsplit : ∀ a, q a ≤ t ∨ r a ≤ t := fun a => by
    by_contra h'
    rw [not_or, not_le, not_le] at h'
    refine hne ⟨a⁻¹ * g, ?_, ?_⟩
    · have h1 : r a ^ 2 ≤ mass (avg (flp u) u) (· ∈ cj (a⁻¹ * g) H) :=
        sq_mass_le_corr (P := fun a' => a⁻¹ * a' ∈ cj (a⁻¹ * g) H) hu.nonneg fun a₁ a₂ h₁ h₂ => by
          simpa [mul_assoc] using mul_mem (inv_mem h₁) h₂
      exact (pow_lt_pow_left₀ h'.2 ht two_ne_zero).trans_le h1
    · have hq' : q a = mass v fun b => (a⁻¹ * g)⁻¹ * (y * b) ∈ H := mass_avg_pt y v _
      rw [hq'] at h'
      refine (pow_lt_pow_left₀ h'.1 ht two_ne_zero).trans_le ?_
      refine sq_mass_le_corr' (P := fun b => (a⁻¹ * g)⁻¹ * (y * b) ∈ H) hv.nonneg
        fun b₁ b₂ h₁ h₂ => ?_
      rw [cj_cj, mem_cj, show (y⁻¹ * (a⁻¹ * g))⁻¹ * (b₁ * b₂⁻¹) * (y⁻¹ * (a⁻¹ * g)) =
        (a⁻¹ * g)⁻¹ * (y * b₁) * ((a⁻¹ * g)⁻¹ * (y * b₂))⁻¹ by group]
      exact mul_mem h₁ (inv_mem h₂)
  have hw := (isProb_pt y).mul hv
  have h2 : ∑ a, u a * (bit (r a ≤ t) * q a) ≤ t := by
    have e : ∑ a, u a * (bit (r a ≤ t) * q a) = ∑ b, avg (pt y) v b *
        mass u fun a => r a ≤ t ∧ g⁻¹ * (a * b) ∈ H := by
      simp only [hq, cm, mass, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
      rw [← bit_mul, show (a⁻¹ * g)⁻¹ * b = g⁻¹ * (a * b) by group]; ring
    rw [e]
    refine sum_le_of_le hw fun b => ?_
    by_cases hex : ∃ a, r a ≤ t ∧ g⁻¹ * (a * b) ∈ H
    · obtain ⟨a, ha, hab⟩ := hex
      exact (mass_mono hu.nonneg fun a' h' => (hsame a b a' hab).1 h'.2).trans ha
    · rw [mass_eq_zero _ fun a h' => hex ⟨a, h'⟩]; exact ht
  have h3 : cm (avg u (avg (pt y) v)) H g ≤ ∑ a, u a * (t + bit (r a ≤ t) * q a) := by
    rw [cm_avg]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hu.nonneg a)
    change q a ≤ _
    by_cases ha : r a ≤ t
    · rw [bit_pos ha]; linarith
    · rw [bit_neg ha]; simpa using (hsplit a).resolve_right ha
  simp only [mul_add, sum_add_distrib, ← sum_mul, hu.sum_eq, one_mul] at h3
  linarith

/-- Few sets of large mass with small pairwise intersections. -/
theorem card_mul_le_two {ι : Type*} {μ : G → ℝ} (hμ : IsProb μ) (E : Finset ι)
    (P : ι → G → Prop) {τ c : ℝ} (hτ : 0 < τ) (hc : 2 * c ≤ τ ^ 2)
    (hP : ∀ i ∈ E, τ ≤ mass μ (P i))
    (hPP : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → mass μ (fun x => P i x ∧ P j x) ≤ c) :
    #E * τ ≤ 2 := by
  classical
  set s := ∑ i ∈ E, mass μ (P i) with hs
  have hs1 : #E * τ ≤ s := by simpa using card_nsmul_le_sum E _ τ hP
  have hs0 : 0 ≤ s := le_trans (by positivity) hs1
  set f : G → ℝ := fun x => ∑ i ∈ E, bit (P i x) with hf
  have hsf : s = ∑ x, μ x * f x := by
    simp only [hs, hf, mass, mul_sum]; exact sum_comm
  have hcs : s ^ 2 ≤ ∑ x, μ x * f x ^ 2 := by
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun x => μ x * f x) (f := μ)
      (g := fun x => μ x * f x ^ 2) (fun x _ => hμ.nonneg x)
      (fun x _ => mul_nonneg (hμ.nonneg x) (sq_nonneg _)) fun x _ => le_of_eq (by ring)
    rwa [hμ.sum_eq, one_mul, ← hsf] at this
  have hexp : ∑ x, μ x * f x ^ 2 = ∑ i ∈ E, ∑ j ∈ E, mass μ fun x => P i x ∧ P j x := by
    have e : ∀ x, μ x * f x ^ 2 = ∑ i ∈ E, ∑ j ∈ E, μ x * (bit (P i x) * bit (P j x)) :=
      fun x => by
        simp only [hf, sq, mul_sum]
        exact sum_congr rfl fun i _ => by rw [sum_mul, mul_sum]; simp [mul_comm]
    simp only [e, mass, ← bit_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hrow : ∀ i ∈ E, ∑ j ∈ E, (mass μ fun x => P i x ∧ P j x) ≤ mass μ (P i) + #E * max c 0 := by
    intro i hi
    calc _ ≤ ∑ j ∈ E, ((if j = i then mass μ (P i) else 0) + max c 0) := by
          refine sum_le_sum fun j hj => ?_
          split_ifs with h
          · subst h
            rw [mass_congr μ (Q := P j) fun x => and_self_iff]
            exact le_add_of_nonneg_right (le_max_right _ _)
          · rw [zero_add]; exact (hPP i hi j hj (Ne.symm h)).trans (le_max_left _ _)
      _ = _ := by rw [sum_add_distrib]; simp [hi]
  have hmain : s ^ 2 ≤ s + #E * (#E * max c 0) := by
    refine hcs.trans ?_
    rw [hexp]
    refine (sum_le_sum hrow).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hc' : 2 * max c 0 ≤ τ ^ 2 := by
    rcases le_total c 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rwa [max_eq_left h]
  have h4 : 2 * (#E * (#E * max c 0)) ≤ s ^ 2 := by
    calc 2 * (#E * (#E * max c 0)) = (#E : ℝ) ^ 2 * (2 * max c 0) := by ring
      _ ≤ (#E : ℝ) ^ 2 * τ ^ 2 := by gcongr
      _ = (#E * τ) ^ 2 := by ring
      _ ≤ s ^ 2 := by gcongr
  refine hs1.trans ?_
  nlinarith

end

end Expansion
