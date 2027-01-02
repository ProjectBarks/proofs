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

public import SuperApproximation.Bilinear.AlmostHom
public import SuperApproximation.Shared.Kernels
public import SuperApproximation.Tools.Amplify

/-!
# Abstract extraction of vectors from a section
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset
open Expansion (bsum)

set_option linter.unusedSectionVars false

noncomputable section

theorem ofFn_mem_ball {Γ : Type*} [Group Γ] {A : Set Γ} {n C : ℕ} {f : Fin n → Γ}
    (h : ∀ i, f i ∈ ball A C) : (List.ofFn f).prod ∈ ball A (n * C) := by
  simpa using prod_mem_ball (List.ofFn f) fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact h i

def bprod {Γ : Type*} [Group Γ] {m : ℕ} (v : Fin m → Γ) (b : Fin m → Bool) : Γ :=
  (List.ofFn fun i => if b i then v i else 1).prod

def vcost (m C₀ : ℕ) : ℕ := m * (C₀ + C₀ + C₀) + (2 + (C₀ + C₀))

theorem iterate_gain' {ι : Type*} (w : ι → ℝ) {S : ℕ → Type*} (s₀ : S 0)
    (U : ∀ t, S t → Finset ι) (Φ : ∀ t, S t → ℝ) {c M θ : ℝ}
    (hc : 0 ≤ c) (h0 : 0 ≤ Φ 0 s₀) (hM : ∀ t s, Φ t s ≤ M)
    (hstep : ∀ t s, θ < ∑ i ∈ U t s, w i → ∃ s',
      Φ t s + c * ∑ i ∈ U t s, w i ≤ Φ (t + 1) s')
    (T : ℕ) (hT : M < T * (c * θ)) : ∃ t ≤ T, ∃ s : S t, ∑ i ∈ U t s, w i ≤ θ := by
  have key : ∀ t, (∃ t' ≤ t, ∃ s : S t', ∑ i ∈ U t' s, w i ≤ θ) ∨
      ∃ s : S t, t * (c * θ) ≤ Φ t s := by
    intro t
    induction t with
    | zero => exact Or.inr ⟨s₀, by simpa using h0⟩
    | succ t ih =>
      rcases ih with ⟨t', ht', h⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨t', ht'.trans t.le_succ, h⟩
      by_cases hθ : ∑ i ∈ U t s, w i ≤ θ
      · exact Or.inl ⟨t, t.le_succ, s, hθ⟩
      obtain ⟨s', hΦ⟩ := hstep t s (not_le.1 hθ)
      have := mul_le_mul_of_nonneg_left (not_le.1 hθ).le hc
      exact Or.inr ⟨s', by push_cast; linarith⟩
  obtain h | ⟨s, hs⟩ := key T
  · exact h
  · exact absurd (hs.trans (hM T s)) (not_le.2 hT)

section Dich
variable {Γ Q : Type} [Group Γ] [Group Q] [Fintype Q]

/-- The defect of a section. -/
def sdef (sec : Q → Γ) (z : Q × Q) : Γ := sec z.1 * sec z.2 * (sec (z.1 * z.2))⁻¹

theorem sdef_mem_ker {π : Γ →* Q} {sec : Q → Γ} (hs : ∀ x, π (sec x) = x) (z : Q × Q) :
    sdef sec z ∈ π.ker := by
  simp [sdef, hs]

/-- Two homomorphisms agreeing on more than half of a finite group are equal. -/
theorem hom_eq_of_half {H : Type*} [Group H] (f g : Q →* H) (S : Finset Q)
    (hS : Fintype.card Q < 2 * #S) (h : ∀ x ∈ S, f x = g x) : f = g := by
  classical
  ext x
  obtain ⟨y, hy⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ S)
    (subset_univ (S.image (x * ·))) (by
      rw [card_image_of_injective _ (mul_right_injective x), card_univ]; omega)
  obtain ⟨hy, hy'⟩ := mem_inter.1 hy
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy'
  have := h _ hy
  rw [map_mul, map_mul, h z hz] at this
  exact mul_right_cancel this

/-- The defect of `a` against a section. -/
def adef (φ : Γ →* Q) (sec : Q → Γ) (a : Γ) (x : Q) : Γ := a * (sec x * sec (x⁻¹ * φ a))⁻¹

theorem adef_mem_ker {φ : Γ →* Q} {sec : Q → Γ} (hs : ∀ x, φ (sec x) = x) (a : Γ) (x : Q) :
    adef φ sec a x ∈ φ.ker := by
  simp [adef, hs]

/-- A section of `Γ / K → Γ / N` agreeing with `sec` on most of `Q`. -/
structure NearSec (φ : Γ →* Q) (sec : Q → Γ) (K N : Subgroup Γ) (u : Γ → Γ) (S : Finset Q) :
    Prop where
  card : 977 * Fintype.card Q < 1000 * #S
  proj : ∀ g, (u g)⁻¹ * g ∈ K
  mul : ∀ g h, (u g * u h)⁻¹ * u (g * h) ∈ N
  ker : ∀ g ∈ K, u g ∈ N
  agree : ∀ g, φ g ∈ S → (sec (φ g))⁻¹ * u g ∈ N

/-- The elements `x` with `x` and `x⁻¹ y` in `S`. -/
theorem card_both [DecidableEq Q] {S : Finset Q} (hS : 977 * Fintype.card Q < 1000 * #S)
    (y : Q) : Fintype.card Q ≤ 2 * #{x ∈ S | x⁻¹ * y ∈ S} := by
  have h1 := card_filter_add_card_filter_not (s := S) fun x => x⁻¹ * y ∈ S
  have h2 : #{x ∈ S | ¬ x⁻¹ * y ∈ S} ≤ #(univ \ S) :=
    card_le_card_of_injOn (fun x => x⁻¹ * y) (fun x hx => by simpa using (mem_filter.1 hx).2)
      fun x _ x' _ e => inv_injective (mul_right_cancel e)
  have h3 := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at h3
  omega

theorem NearSec.adef_mem {φ : Γ →* Q} (hφ : Function.Surjective φ) {sec : Q → Γ}
    {K N : Subgroup Γ} [N.Normal] {u : Γ → Γ} {S : Finset Q} (H : NearSec φ sec K N u S)
    {a : Γ} {x : Q} (hx : x ∈ S) (hx' : x⁻¹ * φ a ∈ S) :
    (sec x * sec (x⁻¹ * φ a))⁻¹ * u a ∈ N := by
  obtain ⟨g, rfl⟩ := hφ x
  have e : (φ g)⁻¹ * φ a = φ (g⁻¹ * a) := by simp
  rw [e] at hx' ⊢
  have h1 := H.mul g (g⁻¹ * a)
  rw [mul_inv_cancel_left] at h1
  refine (fun h2 => by simpa [mul_assoc] using mul_mem h2 h1)
    (?_ : (sec (φ g) * sec (φ (g⁻¹ * a)))⁻¹ * (u g * u (g⁻¹ * a)) ∈ N)
  rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.eq.2 (H.agree g hx), QuotientGroup.eq.2 (H.agree _ hx')]



open Classical in
/-- `defect_dich` when `K / ker` and `K / N` have coprime exponents. -/
theorem defect_dich' {φ : Γ →* Q} (hφ : Function.Surjective φ) {sec : Q → Γ}
    (hs : ∀ x, φ (sec x) = x) (K N : Subgroup Γ) [K.Normal] [N.Normal] (hNK : N ≤ K)
    (hker : φ.ker ≤ K) {r s : ℕ} (hrs : r.Coprime s) (hr : ∀ g ∈ K, φ g ^ r = 1)
    (hs' : ∀ g ∈ K, g ^ s ∈ N) :
    Fintype.card Q ^ 2 < 2000 * #{z : Q × Q | sdef sec z ∉ N} ∨
      ∃ u S, NearSec φ sec K N u S := by
  let σ := QuotientGroup.mk' N
  have hσ : ∀ g, σ g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  have hσe : ∀ g h, σ g = σ h ↔ g⁻¹ * h ∈ N := fun g h => QuotientGroup.eq
  have hdef : Calculus.homDefect (fun x => σ (sec x)) = #{z : Q × Q | sdef sec z ∉ N} := by
    unfold Calculus.homDefect
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, ← hσ, sdef, map_mul, map_inv, mul_inv_eq_one]
    exact ne_comm
  rcases Calculus.almostHom_dichotomy fun x => σ (sec x) with h | ⟨f, S, hS, hf⟩
  · left; rwa [hdef] at h
  right
  let τ : Γ ⧸ N →* Γ ⧸ K := QuotientGroup.map N K (MonoidHom.id Γ) hNK
  let ρ : Q →* Γ ⧸ K := (MonoidHom.liftOfSurjective φ hφ) ⟨QuotientGroup.mk' K, by
    rwa [QuotientGroup.ker_mk']⟩
  have hρ : ∀ g, ρ (φ g) = QuotientGroup.mk' K g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hτ : ∀ g, τ (σ g) = QuotientGroup.mk' K g := fun g => rfl
  have hcomp : τ.comp f = ρ := hom_eq_of_half _ _ S (by omega) fun x hx => by
    rw [MonoidHom.comp_apply, ← hf x hx, hτ, ← hρ, hs]
  let u : Γ → Γ := fun g => Function.surjInv (QuotientGroup.mk'_surjective N) (f (φ g))
  have hu : ∀ g, σ (u g) = f (φ g) := fun g => Function.surjInv_eq _ _
  have hproj : ∀ g, (u g)⁻¹ * g ∈ K := fun g => by
    refine QuotientGroup.eq.1 ?_
    change τ (σ (u g)) = QuotientGroup.mk' K g
    rw [hu, ← hρ, ← hcomp]; rfl
  refine ⟨u, S, hS, hproj, fun g h => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [← hσe, map_mul, hu, hu, hu, map_mul, map_mul]
  · have hK : u g ∈ K := by simpa using mul_mem hg (inv_mem (hproj g))
    have h1 : orderOf (σ (u g)) ∣ r := orderOf_dvd_of_pow_eq_one (by
      rw [hu, ← map_pow, hr g hg, map_one])
    have h2 : orderOf (σ (u g)) ∣ s := orderOf_dvd_of_pow_eq_one (by
      rw [← map_pow, hσ]; exact hs' _ hK)
    rw [← hσ, ← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes hrs h1 h2
  · rw [← hσe, hu, hf _ hg]

end Dich

/-! ### Iteration -/

section Iter
variable {Γ Q ι F : Type} [Group Γ] [Group Q] [Fintype Q] [Fintype ι]

/-- Data for extracting seeds at the coordinates `ι`. -/
structure ExtSys (Γ Q ι F : Type) [Group Γ] [Group Q] [Fintype Q] where
  φ : Γ →* Q
  sec : Q → Γ
  hs : ∀ x, φ (sec x) = x
  /-- The weight of a coordinate. -/
  w : ι → ℝ
  w0 : ∀ i, 0 ≤ w i
  /-- The coordinates at which the seeds do not yet suffice. -/
  act : ∀ {t : ℕ}, (Fin t → Γ) → ι → Prop
  /-- `g` brings progress at `i`. -/
  new : ∀ {t : ℕ}, (Fin t → Γ) → ι → Γ → Prop
  pot : ∀ {t : ℕ}, (Fin t → Γ) → ι → ℝ
  pot0 : ∀ i, 0 ≤ pot (t := 0) Fin.elim0 i
  potMax : ℝ
  potle : ∀ {t : ℕ} (u : Fin t → Γ) (i : ι), pot u i ≤ potMax * w i
  mono : ∀ {t : ℕ} (u : Fin t → Γ) (g : Γ) (i : ι), pot u i ≤ pot (Fin.cons g u) i
  gain : ∀ {t : ℕ} (u : Fin t → Γ) (g : Γ) (i : ι), g ∈ φ.ker → new u i g →
    pot u i + w i ≤ pot (Fin.cons g u) i
  /-- The target group in which progress is additive. -/
  V : ι → Type
  [grp : ∀ i, AddCommGroup (V i)]
  val : ∀ i, Γ → V i
  W : ∀ {t : ℕ}, (Fin t → Γ) → ∀ i, AddSubgroup (V i)
  new_iff : ∀ {t : ℕ} (u : Fin t → Γ) (i : ι) (g : Γ), new u i g ↔ val i g ∉ W u i
  val_bprod : ∀ (i : ι) {n : ℕ} (v : Fin n → Γ), (∀ j, v j ∈ φ.ker) → ∀ b,
    val i (bprod v b) = bsum (fun j => val i (v j)) b
  /-- `g` is bad for the form `f` at `i`. -/
  bad : ι → F → Γ → Prop
  ok : ι → F → Prop

  dich : ∀ {t : ℕ} (u : Fin t → Γ) (i : ι), act u i → open Classical in
    Fintype.card (Q × Q) ≤ 2000 * #{z : Q × Q | new u i (sdef sec z)} ∨
      ∃ f, ok i f ∧ ∀ g, ¬ bad i f g → Fintype.card Q ≤ 2 * #{x | new u i (adef φ sec g x)}

attribute [instance] ExtSys.grp

namespace ExtSys
variable (E : ExtSys Γ Q ι F) [Nonempty F]

open Classical in
/-- The weight of the coordinates of `U` at which `g` is bad. -/
def badw (U : Finset ι) (f : ι → F) (g : Γ) : ℝ := ∑ i ∈ U, if E.bad i (f i) g then E.w i else 0

/-- Some element of `B` is bad on little weight. -/
def Sel (B : Set Γ) (ϑ : ℝ) : Prop :=
  ∀ (U : Finset ι) (f : ι → F), (∀ i ∈ U, E.ok i (f i)) → ∃ g ∈ B, E.badw U f g ≤ ϑ

open Classical in
def unfin {t : ℕ} (u : Fin t → Γ) : Finset ι := {i | E.act u i}

open Classical in
def tot {t : ℕ} (U : Finset ι) (u : Fin t → Γ) (g : Γ) : ℝ := ∑ i ∈ U with E.new u i g, E.w i

theorem tot_mono {t : ℕ} {U U' : Finset ι} (h : U ⊆ U') (u : Fin t → Γ) (g : Γ) :
    E.tot U u g ≤ E.tot U' u g := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) fun i _ _ => E.w0 i

variable {A : Set Γ} {B : Set Γ} {C₀ : ℕ}

open Classical in
/-- Choosing the next seed. -/
theorem next (hb : ∀ x, E.sec x ∈ ball A C₀) (hB : B ⊆ ball A 2) {ϑ : ℝ} (hsel : E.Sel B ϑ)
    (hϑ : 0 ≤ ϑ) {t : ℕ} (u : Fin t → Γ) :
    ∃ g ∈ ball A (vcost 2000 C₀ + 1), g ∈ E.φ.ker ∧
      1 / 8 * (∑ i ∈ E.unfin u, E.w i - ϑ) ≤ E.tot (E.unfin u) u g := by
  let U := E.unfin u
  let wt : Finset ι → ℝ := fun U => ∑ i ∈ U, E.w i
  have wt0 : ∀ U, 0 ≤ wt U := fun U => sum_nonneg fun i _ => E.w0 i
  let F1 : ι → Prop := fun i => Fintype.card (Q × Q) ≤ 2000 * #{z : Q × Q | E.new u i (sdef E.sec z)}
  let U1 := {i ∈ U | F1 i}
  let U2 := U \ U1
  have hsplit : wt U2 + wt U1 = wt U := sum_sdiff (filter_subset _ _)
  have hU1 : U1 ⊆ U := filter_subset _ _
  have hU2 : U2 ⊆ U := sdiff_subset
  have h0 := wt0 U1
  have h0' := wt0 U2
  change ∃ g ∈ _, _ ∧ 1 / 8 * (wt U - ϑ) ≤ _
  by_cases hcase : wt U2 - ϑ ≤ wt U1
  · obtain ⟨ω, hω⟩ := Calculus.exists_weight_ge (Ω := (Fin 2000 → Q × Q) × (Fin 2000 → Bool))
      U1 E.w (fun i _ => E.w0 i)
      (fun ω i => bsum (fun j => E.val i (sdef E.sec (ω.1 j))) ω.2 ∉ E.W u i) (1 / 4)
      fun i hi => by
        refine Expansion.quarter_le_bsum (fun z => E.val i (sdef E.sec z)) _ (by omega) ?_
        refine (mem_filter.1 hi).2.trans (Nat.mul_le_mul_left _ (card_le_card fun z hz => ?_))
        simp only [mem_filter, E.new_iff] at hz ⊢; exact hz
    have hdef : ∀ z, sdef E.sec z ∈ E.φ.ker := sdef_mem_ker E.hs
    refine ⟨bprod (fun i => sdef E.sec (ω.1 i)) ω.2, ball_le ((Nat.le_add_right _ _).trans
      (Nat.le_succ _)) (ofFn_mem_ball (C := C₀ + C₀ + C₀) fun i => ?_),
      list_prod_mem fun c hc => ?_, ?_⟩
    · split_ifs
      · exact mul_mem_ball (mul_mem_ball (hb _) (hb _)) (inv_mem_ball (hb _))
      · exact one_mem_ball
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      split_ifs
      exacts [hdef _, one_mem _]
    · refine le_trans ?_ (E.tot_mono hU1 u _)
      have e : E.tot U1 u (bprod (fun i => sdef E.sec (ω.1 i)) ω.2) = ∑ i ∈ U1 with
          bsum (fun j => E.val i (sdef E.sec (ω.1 j))) ω.2 ∉ E.W u i, E.w i :=
        sum_congr (filter_congr fun i _ => by rw [E.new_iff, E.val_bprod i _ fun j => hdef _])
          fun _ _ => rfl
      rw [e]
      refine le_trans ?_ hω
      change _ ≤ 1 / 4 * wt U1
      linarith
  · have : ∀ i, ∃ f, i ∈ U2 → E.ok i f ∧ ∀ g, ¬ E.bad i f g →
        Fintype.card Q ≤ 2 * #{x | E.new u i (adef E.φ E.sec g x)} := fun i => by
      by_cases hi : i ∈ U2
      · obtain ⟨hi', hn⟩ := mem_sdiff.1 hi
        rcases E.dich u i (mem_filter.1 hi').2 with h | ⟨f, h⟩
        · exact absurd (mem_filter.2 ⟨hi', h⟩) hn
        · exact ⟨f, fun _ => h⟩
      · exact ⟨Classical.ofNonempty, fun h => absurd h hi⟩
    choose f hf using this
    obtain ⟨g, hg, hbad⟩ := hsel U2 f fun i hi => (hf i hi).1
    let U3 := {i ∈ U2 | ¬ E.bad i (f i) g}
    have hU3 : U3 ⊆ U2 := filter_subset _ _
    have h3 : wt U2 - ϑ ≤ wt U3 := by
      have : E.badw U2 f g + wt U3 = wt U2 := by
        simp only [badw, wt, U3, sum_filter, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
      linarith
    obtain ⟨x, hx⟩ := Calculus.exists_weight_ge (Ω := Q) U3 E.w (fun i _ => E.w0 i)
      (fun x i => E.new u i (adef E.φ E.sec g x)) (1 / 4) fun i hi => by
        obtain ⟨hi, hn⟩ := mem_filter.1 hi
        have := (Nat.cast_le (α := ℝ)).2 ((hf i hi).2 g hn)
        push_cast at this
        have := Nat.cast_nonneg (α := ℝ) #{x | E.new u i (adef E.φ E.sec g x)}
        linarith
    have hgb : adef E.φ E.sec g x ∈ ball A (2 + (C₀ + C₀)) :=
      mul_mem_ball (hB hg) (inv_mem_ball (mul_mem_ball (hb _) (hb _)))
    refine ⟨_, ball_le (by unfold vcost; omega) hgb, adef_mem_ker E.hs g x,
      le_trans ?_ (le_trans hx (E.tot_mono (hU3.trans hU2) u _))⟩
    change _ ≤ 1 / 4 * wt U3
    linarith

/-- After at most `T` rounds little weight is unfinished. -/
theorem seeds (hb : ∀ x, E.sec x ∈ ball A C₀) (hB : B ⊆ ball A 2) {θ : ℝ} (hθ : 0 < θ)
    (hsel : E.Sel B (θ / 2)) (T : ℕ) (hT : 16 * (E.potMax * ∑ i, E.w i) < T * θ) :
    ∃ t ≤ T, ∃ u : Fin t → Γ, (∀ j, u j ∈ ball A (vcost 2000 C₀ + 1) ∧ u j ∈ E.φ.ker) ∧
      ∑ i ∈ E.unfin u, E.w i ≤ θ := by
  classical
  let S : ℕ → Type := fun t => {u : Fin t → Γ //
    ∀ j, u j ∈ ball A (vcost 2000 C₀ + 1) ∧ u j ∈ E.φ.ker}
  obtain ⟨t, ht, s, hs⟩ := iterate_gain' (S := S) E.w ⟨Fin.elim0, fun i => i.elim0⟩
    (fun _ s => E.unfin s.1) (fun _ s => ∑ i, E.pot s.1 i) (c := 1 / 16)
    (M := E.potMax * ∑ i, E.w i) (θ := θ) (by norm_num) (sum_nonneg fun i _ => E.pot0 i)
    (fun _ s => by rw [mul_sum]; exact sum_le_sum fun i _ => E.potle s.1 i)
    (fun t s hs' => by
      obtain ⟨g, hg, hk, hgain⟩ := E.next hb hB hsel (half_pos hθ).le s.1
      refine ⟨⟨Fin.cons g s.1, Fin.cases ⟨hg, hk⟩ s.2⟩, ?_⟩
      have : ∑ i, E.pot s.1 i + E.tot univ s.1 g ≤ ∑ i, E.pot (Fin.cons g s.1) i := by
        rw [tot, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        split_ifs with h
        exacts [E.gain _ _ _ hk h, by simpa using E.mono s.1 g i]
      have := E.tot_mono (subset_univ (E.unfin s.1)) s.1 g
      change θ < ∑ i ∈ E.unfin s.1, E.w i at hs'
      change ∑ i, E.pot s.1 i + 1 / 16 * ∑ i ∈ E.unfin s.1, E.w i ≤ ∑ i, E.pot (Fin.cons g s.1) i
      linarith) T (by linarith)
  exact ⟨t, ht, s.1, s.2, hs⟩

end ExtSys
end Iter

end

end Shared
