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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.MP.Split
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Obstruction groups -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option autoImplicit false
namespace KernelCore.MP

noncomputable section

namespace QM

variable {D H : Type} [DivisionRing D] [Group H] (Q : QM D H)

/-- `q (r s⁻¹)` and `q (r' s⁻¹)` commute when `s = r + r'`. -/
theorem stein {r r' s : D} (hr : r ≠ 0) (hr' : r' ≠ 0) (hs : s ≠ 0) (e : r + r' = s) :
    Commute (Q.q r * (Q.q s)⁻¹) (Q.q r' * (Q.q s)⁻¹) := by
  have h1 := mul_ne_zero hr (inv_ne_zero hs)
  have h2 := mul_ne_zero hr' (inv_ne_zero hs)
  have e' : r' * s⁻¹ = 1 - r * s⁻¹ := by
    rw [eq_sub_iff_add_eq, ← add_mul, add_comm, e, mul_inv_cancel₀ hs]
  have c : Commute (r * s⁻¹) (r' * s⁻¹) := by
    rw [e']; exact (Commute.one_right _).sub_right (Commute.refl _)
  rw [← Q.inv hs, ← Q.mul hr (inv_ne_zero hs), ← Q.mul hr' (inv_ne_zero hs)]
  show _ * _ = _ * _
  rw [← Q.mul h1 h2, ← Q.mul h2 h1, c.eq]

/-- The obstruction group `X_A(z)`. -/
def X (A : Pts D) (z : D) : Subgroup H :=
  Subgroup.closure {g | ∃ a ∈ A.A, g = Q.q a * (Q.q (a - z))⁻¹}

variable {Q} {A B : Pts D} {z : D}

theorem mem_X {a : D} (ha : a ∈ A.A) : Q.q a * (Q.q (a - z))⁻¹ ∈ Q.X A z :=
  Subgroup.subset_closure ⟨a, ha, rfl⟩

theorem X_mono (h : A.A ⊆ B.A) : Q.X A z ≤ Q.X B z :=
  Subgroup.closure_mono fun _ ⟨a, ha, e⟩ ↦ ⟨a, h ha, e⟩

theorem X_le (hz : z ∉ A.A) : Q.X A z ≤ Q.im :=
  (Subgroup.closure_le _).2 fun _ ⟨a, ha, e⟩ ↦ e ▸ mul_mem (Q.mem_im (A.nz a ha))
    (inv_mem (Q.mem_im (sub_ne_zero.2 fun (e' : a = z) ↦ hz (e' ▸ ha))))

theorem ua_of_X (hz : z ∉ A.A) (h : Q.X A z = ⊥) : Q.UA A z := fun a ha ↦ by
  have := mem_X (Q := Q) (z := z) ha
  rw [h, Subgroup.mem_bot, mul_inv_eq_one] at this
  exact ⟨fun e ↦ hz (e ▸ ha), this.symm⟩

/-- The centralizer of `X` in the image. -/
def cen (Q : QM D H) (X : Subgroup H) : Subgroup H := Q.im ⊓ Subgroup.centralizer X

theorem mem_cen {g : H} : g ∈ Q.cen (Q.X A z) ↔
    g ∈ Q.im ∧ ∀ a ∈ A.A, Commute (Q.q a * (Q.q (a - z))⁻¹) g := by
  rw [cen, Subgroup.mem_inf, X, Subgroup.centralizer_closure, Subgroup.mem_centralizer_iff]
  exact and_congr_right fun _ ↦ ⟨fun h a ha ↦ h _ ⟨a, ha, rfl⟩, fun h _ ⟨a, ha, e⟩ ↦ e ▸ h a ha⟩

theorem commute_delta (hz : z ∉ A.A) {a b : D} (ha : a ∈ A.A) (hb : Q.UA A b) (hbz : b ≠ z) :
    Commute (Q.q a * (Q.q (a - z))⁻¹) (Q.q (b - z) * (Q.q (a - z))⁻¹) := by
  rw [← (hb a ha).2]
  exact Q.stein (sub_ne_zero.2 (hb a ha).1.symm) (sub_ne_zero.2 hbz)
    (sub_ne_zero.2 fun (e : a = z) ↦ hz (e ▸ ha)) (by abel)

theorem ratio_mem (hz : z ∉ A.A) {b c : D} (hb : Q.UA A b) (hc : Q.UA A c) (hbz : b ≠ z)
    (hcz : c ≠ z) : Q.q (b - z) * (Q.q (c - z))⁻¹ ∈ Q.cen (Q.X A z) :=
  mem_cen.2 ⟨mul_mem (Q.mem_im (sub_ne_zero.2 hbz)) (inv_mem (Q.mem_im (sub_ne_zero.2 hcz))),
    fun a ha ↦ by
      simpa using (commute_delta hz ha hb hbz).mul_right
        (commute_delta hz ha hc hcz).inv_right⟩

theorem near_of_X (hcen : Q.Centerless) (hz : z ∉ A.A) (hz0 : z ≠ 0) (h : Q.X A z = Q.im)
    {m : D} (hm : Q.UA A m) (hmz : m ≠ z) : Q.Near z m := by
  obtain ⟨h1, h2⟩ := ratio_mem hz hm (ua_zero A) hmz hz0.symm
  rw [h, zero_sub, Q.neg hz0] at *
  refine ⟨hmz, ?_⟩
  rw [Q.sub_comm hmz.symm]
  exact mul_inv_eq_one.1 (hcen _ h1 fun g hg ↦ (Subgroup.mem_centralizer_iff.1 h2 g hg).symm)

/-- Representatives of all pairs `(q t, q (1 - t))`. -/
structure Reps (Q : QM D H) where
  Φ : Finset D
  ok : ∀ f ∈ Φ, f ≠ 0 ∧ f ≠ 1
  pair : ∀ t, t ≠ 0 → t ≠ 1 → ∃ f ∈ Φ, Q.q f = Q.q t ∧ Q.q (1 - f) = Q.q (1 - t)
  all : ∀ g ∈ Q.im, ∃ f ∈ Φ, Q.q f = g

open Classical in
theorem nonempty_reps [CharZero D] [Finite H] : Nonempty Q.Reps := by
  let R : H × H → D → Prop := fun p t ↦ (t ≠ 0 ∧ t ≠ 1) ∧ (Q.q t, Q.q (1 - t)) = p
  have h2 : (2 : D) ≠ 0 := two_ne_zero
  have h21 : (2 : D) ≠ 1 := by norm_num
  have : Fintype (H × H) := Fintype.ofFinite _
  have pair : ∀ t, t ≠ 0 → t ≠ 1 → ∃ f ∈ Finset.univ.image
      (fun p ↦ if h : ∃ t, R p t then h.choose else 2), Q.q f = Q.q t ∧ Q.q (1 - f) = Q.q (1 - t) := by
    intro t ht ht1
    have h : ∃ t', R (Q.q t, Q.q (1 - t)) t' := ⟨t, ⟨ht, ht1⟩, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Q.q t, Q.q (1 - t))), by
      rw [dif_pos h]; exact Prod.mk.inj h.choose_spec.2⟩
  refine ⟨⟨_, fun f hf ↦ ?_, pair, ?_⟩⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
    split_ifs with h
    · exact h.choose_spec.1
    · exact ⟨h2, h21⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_cases ht1 : t = 1
    · subst ht1
      obtain ⟨f, hf, e, -⟩ := pair (-1) (by simp) (by norm_num)
      exact ⟨f, hf, e.trans (Q.neg ht)⟩
    · obtain ⟨f, hf, e, -⟩ := pair t ht ht1
      exact ⟨f, hf, e⟩

open Classical in
/-- The enlargement `E(A)`. -/
theorem exists_ext [CharZero D] [Finite H] (R : Q.Reps) (A : Pts D) :
    ∃ (c : D) (E : Pts D), c ≠ 0 ∧ A.A ⊆ E.A ∧ c ∈ E.A ∧ Q.UA A c ∧
      ∀ f ∈ R.Φ, f * c ∈ E.A ∧ Q.UA A (f * c) := by
  obtain ⟨c, ⟨hc, hc'⟩, hc0⟩ := Nb.nz (Q := Q) ((nb_ua A).and
    (Q.flt.all R.Φ fun f _ ↦ (nb_ua (Q := Q) A).left f))
  refine ⟨c, ⟨A.A ∪ insert c (R.Φ.image (· * c)), fun a ha ↦ ?_⟩, hc0,
    Finset.subset_union_left, by simp, hc, fun f hf ↦ ⟨?_, hc' f hf⟩⟩
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image] at ha
    rcases ha with ha | rfl | ⟨f, hf, rfl⟩
    exacts [A.nz a ha, hc0, mul_ne_zero (R.ok f hf).1 hc0]
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (· * c) hf))

/-- `Q.im` splits nontrivially. -/
def HasSplit (Q : QM D H) : Prop :=
  ∃ X Y : Subgroup H, DSplit Q.im X Y ∧ X ≠ ⊥ ∧ Y ≠ ⊥

theorem hasSplit_of_eq (R : Q.Reps) (hcen : Q.Centerless) {c : D} {E : Pts D}
    (hcE : c ∈ E.A) (hc : Q.UA A c) (hE : ∀ f ∈ R.Φ, f * c ∈ E.A ∧ Q.UA A (f * c))
    (hAE : A.A ⊆ E.A) (hz : z ∉ E.A) (hX : Q.X A z = Q.X E z) (h0 : Q.X A z ≠ ⊥)
    (h1 : Q.X A z ≠ Q.im) : Q.HasSplit := by
  have hcz : c ≠ z := fun e ↦ hz (e ▸ hcE)
  have hzA : z ∉ A.A := fun h ↦ hz (hAE h)
  have dec : ∀ g ∈ Q.im, ∃ x ∈ Q.X A z, ∃ y ∈ Q.cen (Q.X A z), g = x * y := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := R.all g hg
    obtain ⟨hfE, hfA⟩ := hE f hf
    have hfz : f * c ≠ z := fun e ↦ hz (e ▸ hfE)
    have hy := ratio_mem hzA hfA hc hfz hcz
    have d1 := mem_X (Q := Q) (z := z) hfE
    have d2 := inv_mem (mem_X (Q := Q) (z := z) hcE)
    rw [← hX] at d1 d2
    refine ⟨_, mul_mem d1 d2, _, hy, ?_⟩
    have cm := Subgroup.mem_centralizer_iff.1 hy.2 _ d2
    rw [mul_assoc, cm, Q.mul (R.ok f hf).1 (E.nz c hcE)]
    group
  have S : DSplit Q.im (Q.X A z) (Q.cen (Q.X A z)) :=
    ⟨X_le hzA, inf_le_left, fun x hx y hy ↦ Subgroup.mem_centralizer_iff.1 hy.2 x hx, dec,
      fun x hx hy ↦ hcen x hy.1 fun g hg ↦ by
        obtain ⟨x', hx', y, hy', rfl⟩ := dec g hg
        exact Commute.mul_right (Subgroup.mem_centralizer_iff.1 hy.2 x' hx').symm
          (Subgroup.mem_centralizer_iff.1 hy'.2 x hx)⟩
  refine ⟨_, _, S, h0, fun hY ↦ h1 (le_antisymm S.leX fun g hg ↦ ?_)⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := dec g hg
  rw [hY, Subgroup.mem_bot] at hy
  simpa [hy] using hx

variable [CharZero D] [Finite H]

theorem exists_chain (R : Q.Reps) (hcen : Q.Centerless) (n : ℕ) (A : Pts D) :
    ∃ B : Pts D, A.A ⊆ B.A ∧ ∀ z ∉ B.A, Q.X A z = ⊥ ∨ Q.HasSplit ∨ Q.X B z = Q.im ∨
      n + Nat.card (Q.X A z) ≤ Nat.card (Q.X B z) := by
  induction n generalizing A with
  | zero => exact ⟨A, subset_rfl, fun _ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨c, E, -, hAE, hcE, hc, hE⟩ := exists_ext R A
    obtain ⟨B, hEB, hB⟩ := ih E
    refine ⟨B, hAE.trans hEB, fun z hz ↦ ?_⟩
    by_cases h0 : Q.X A z = ⊥
    · exact .inl h0
    right
    have hzE : z ∉ E.A := fun h ↦ hz (hEB h)
    by_cases hX : Q.X A z = Q.X E z
    · by_cases h1 : Q.X A z = Q.im
      · exact .inr (.inl (le_antisymm (X_le hz) (h1 ▸ X_mono (hAE.trans hEB))))
      · exact .inl (hasSplit_of_eq R hcen hcE hc hE hAE hzE hX h0 h1)
    have lt := Subgroup.card_lt_of_lt (lt_of_le_of_ne (X_mono hAE) hX)
    rcases hB z hz with h | h | h | h
    · exact absurd (le_bot_iff.1 (h ▸ X_mono hAE)) h0
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by omega))

theorem stable_or_split (hcen : Q.Centerless) : Q.Stable ∨ Q.HasSplit := by
  by_cases hs : Q.HasSplit
  · exact .inr hs
  left
  obtain ⟨R⟩ := nonempty_reps (Q := Q)
  rintro _ ⟨A, hA⟩
  obtain ⟨B, hAB, hB⟩ := exists_chain R hcen (Nat.card Q.im) A
  refine (nb_ua B).mono fun m hm x hx ↦ ?_
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (hA _ (ua_zero A))
  by_cases hxB : x ∈ B.A
  · exact hm x hxB
  have hmx : m ≠ x := by rintro rfl; exact hx (hA _ fun a ha ↦ hm a (hAB ha))
  rcases hB x hxB with h | h | h | h
  · exact absurd (hA _ (ua_of_X (fun h ↦ hxB (hAB h)) h)) hx
  · exact absurd h hs
  · exact near_of_X hcen hxB hx0 h hm hmx
  · have := Subgroup.card_le_of_le (X_le (Q := Q) hxB)
    have : 0 < Nat.card (Q.X A x) := Nat.card_pos
    omega

/-- A property of kernels that holds for every V-open kernel and is closed under
intersections holds for the kernel of every centerless finite quotient. -/
theorem opn_ker (Opn : (D → Prop) → Prop) (top : Opn (· ≠ 0))
    (inter : ∀ {K K' L : D → Prop}, Opn K → Opn K' → (∀ x, K x → K' x → L x) → Opn L)
    (base : ∀ T : VT D, ∀ K : D → Prop, T.N (fun x ↦ K (1 - x)) → Opn K) (Q : QM D H)
    (hcen : Q.Centerless) : Opn Q.ker := by
  induction hn : Nat.card Q.im using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
  subst hn
  by_cases htr : ∀ g, g ≠ 0 → Q.q g = 1
  · exact inter top top fun x hx _ ↦ ⟨hx, htr x hx⟩
  push Not at htr
  obtain ⟨g, hg, hg1⟩ := htr
  rcases stable_or_split hcen with hS | ⟨X, Y, S, hX, hY⟩
  · exact base (hS.vt hg hg1) _ ((nb_near (Q := Q) one_ne_zero).mono fun x hx ↦
      ⟨sub_ne_zero.2 hx.1.symm, hx.2.trans Q.one⟩)
  · have h1 := ih _ (by rw [im_proj]; exact S.card_lt hX) _ (centerless_proj S hcen) rfl
    have h2 := ih _ (by rw [im_proj]; exact S.symm.card_lt hY) _ (centerless_proj S.symm hcen) rfl
    exact inter h1 h2 fun _ ↦ ker_of_proj S

end QM

end

end KernelCore.MP
end
