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
public import DegreeSixKernel.CountCover.Cnt.Red
public import DegreeSixKernel.CountCover.Cnt.Num
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The counting theorem behind Proposition 18

`card_wit_le`: the number of cubics having a witness whose isometric images all lie in a set
`B` of residues modulo `P` is `O(H⁵ (|B|/P⁶ + 1/Q))`, provided `Q¹⁰⁰ ≤ H` and `P ≤ Q`.
The averaging over Siegel sets is replaced by counting `2^k` unipotent translates in the
dyadic cell `k`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.Cnt

open Matrix hiding J
open CountCover.Sg Finset

noncomputable section
theorem count_mult {α β ι : Type*} (S : Finset α) (I : Finset ι) (g : α → ι → β)
    (hinj : ∀ s ∈ S, ∀ i ∈ I, ∀ s' ∈ S, ∀ i' ∈ I, g s i = g s' i' → s = s' ∧ i = i')
    {M : ℝ} (hM : ∀ T : Finset β, (∀ t ∈ T, ∃ s ∈ S, ∃ i ∈ I, g s i = t) → (T.card : ℝ) ≤ M) :
    (I.card : ℝ) * S.card ≤ M := by
  classical
  have hc : ((S ×ˢ I).image fun p => g p.1 p.2).card = (S ×ˢ I).card := by
    refine card_image_of_injOn ?_
    rintro ⟨s, i⟩ h ⟨s', i'⟩ h' e
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 h)
    obtain ⟨h3, h4⟩ := mem_product.1 (mem_coe.1 h')
    obtain ⟨rfl, rfl⟩ := hinj s h1 i h2 s' h3 i' h4 e
    rfl
  have := hM ((S ×ˢ I).image fun p => g p.1 p.2) fun t ht => by
    obtain ⟨⟨s, i⟩, h, rfl⟩ := mem_image.1 ht
    exact ⟨s, (mem_product.1 h).1, i, (mem_product.1 h).2, rfl⟩
  rw [hc, card_product] at this
  push_cast at this; linarith

theorem sum_half_le (T : Finset ℕ) (K : ℕ) (h : ∀ k ∈ T, K ≤ k) :
    ∑ k ∈ T, (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2) ^ K := by
  set n := T.sup id + 1
  have hsub : T ⊆ Ico K (K + n) := fun k hk => mem_Ico.2 ⟨h k hk, by
    have : k ≤ T.sup id := le_sup (f := id) hk
    omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left, pow_add, ← mul_sum]
  have := sum_geometric_two_le n
  nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) K]

theorem card_le_dyadic {α : Type*} (S : Finset α) (key : α → ℕ) (K : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ s ∈ S, K ≤ key s)
    (h : ∀ k, K ≤ k → (2 : ℝ) ^ k * (S.filter fun s => key s = k).card ≤ M) :
    (S.card : ℝ) ≤ 2 * M / 2 ^ K := by
  classical
  have hT : ∀ k ∈ S.image key, K ≤ k := fun k hk => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hk; exact hK s hs
  calc (S.card : ℝ) = ∑ k ∈ S.image key, ((S.filter fun s => key s = k).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_image key S
    _ ≤ ∑ k ∈ S.image key, M * (1 / 2) ^ k := sum_le_sum fun k hk => by
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact h k (hT k hk)
    _ ≤ M * (2 * (1 / 2) ^ K) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_half_le _ K hT) hM
    _ = _ := by rw [one_div, inv_pow]; ring

/-- The count of shifts in one cell. -/
theorem cell_mult {α : Type*} {C H M : ℝ} {P : ℕ} {B : Finset (V6 (ZMod P))} (hH : 0 < H)
    (S : Finset α) (f : α → ℤ × ℤ × ℤ) (hf : Function.Injective f) (r : ∀ a, RW C H B (f a))
    (K0 k : ℕ)
    (hc : ∀ (T : Finset (V6 ℤ)) (pt : V6 ℤ → Pt),
      (∀ x ∈ T, ∃ a, ∃ s < K0, ∃ i < 2 ^ k, (r a).R.k = k ∧
        (r a).x s i = x ∧ (r a).pt s i = pt x) → (T.card : ℝ) ≤ M) :
    (2 : ℝ) ^ k * ((S ×ˢ range K0).filter fun p => (r p.1).R.k = k).card ≤ M := by
  classical
  have := count_mult ((S ×ˢ range K0).filter fun p => (r p.1).R.k = k) (range (2 ^ k))
    (fun p i => (r p.1).x p.2 i) (M := M) (fun p hp i _ p' hp' i' _ e => ?_)
    (fun T hT => ?_)
  · simpa using this
  · obtain ⟨a, s⟩ := p; obtain ⟨a', s'⟩ := p'
    obtain ⟨e1, rfl⟩ := (r a).eq_of_x (r a') hH e
    obtain rfl := hf e1
    exact ⟨rfl, (r a).x_inj s e⟩
  · let W : V6 ℤ → Pt → Prop := fun x w => ∃ a, ∃ s < K0, ∃ i < 2 ^ k,
      (r a).R.k = k ∧ (r a).x s i = x ∧ (r a).pt s i = w
    have hW : ∀ x ∈ T, ∃ w, W x w := fun x hx => by
      obtain ⟨p, hp, i, hi, rfl⟩ := hT x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨_, p.1, p.2, mem_range.1 (mem_product.1 h1).2, i, mem_range.1 hi, h2, rfl, rfl⟩
    refine hc T (fun x => if h : ∃ w, W x w then h.choose else ⟨0, 0, 0, 1⟩) fun x hx => ?_
    simp only [dite_eq_left (hW x hx)]; exact (hW x hx).choose_spec

/-- The depth of the cusp is limited. -/
theorem cusp_le {C C' H : ℝ} {P : ℕ} {B : Finset (V6 (ZMod P))} {f : ℤ × ℤ × ℤ}
    (r : RW C H B f) {s i : ℕ} (hH : 0 < H)
    (h : (r.pt s i).Ok C' (kap (sc r.R.k) H) (r.x s i)) (k : Fin 6) :
    kap (sc r.R.k) H k ≤ 27 * C' ^ 2 := by
  have h0 : |kap (sc r.R.k) H 0 * r.x s i 0| ≤ 27 * C' ^ 2 := h.bnd_nm 0 0
  have hs := scales r.R.k hH
  have e : kap (sc r.R.k) H 0 = (2 ^ r.R.k) ^ 2 / H := by simp [kap, ix, jx, sc, sq]
  have one : (1 : ℝ) ≤ |(r.x s i 0 : ℝ)| := by exact_mod_cast Int.one_le_abs (r.x00 s i)
  rw [abs_mul, abs_of_pos (hs.pos 0)] at h0
  refine le_trans ?_ ((le_mul_of_one_le_right (hs.pos 0).le one).trans h0)
  rw [e, le_div_iff₀ hH, mul_comm]; exact hs.le k

/-- **Counting bad witnesses.** -/
theorem card_wit_le : ∃ (A : ℝ) (Q0 : ℕ), 0 < A ∧ ∀ (H : ℝ) (Q P : ℕ) [NeZero P],
    Q0 ≤ Q → (Q : ℝ) ^ 100 ≤ H → P ≤ Q →
    ∀ (B : Finset (V6 (ZMod P))) (S : Finset (ℤ × ℤ × ℤ)), (∀ f ∈ S, Nonempty (Wit H B f)) →
      (S.card : ℝ) ≤ A * H ^ 5 * (B.card / (P : ℝ) ^ 6 + 1 / Q) := by
  classical
  obtain ⟨C, hC, hR⟩ := exists_rdc
  set C' := 1 + C + 2 * C ^ 2 with hC'
  have c1 : C ≤ C' := by rw [hC']; nlinarith
  have c2 : 2 * C ^ 2 ≤ C' := by rw [hC']; linarith
  obtain ⟨A, hA, hcell⟩ := exists_cell (C := C') (by rw [hC']; nlinarith)
  set V := (54 * C' ^ 2 + 3 * (27 * C' ^ 2)) ^ 6 with hV
  have V0 : 0 ≤ V := by positivity
  refine ⟨4 * (A + V), ⌈A⌉₊ + 100, by positivity, ?_⟩
  intro H Q P _ hQ hH hPQ B S hS
  have hQ' : A + 100 ≤ Q := by
    have : (⌈A⌉₊ : ℝ) + 100 ≤ Q := by exact_mod_cast hQ
    linarith [Nat.le_ceil A]
  have q0 : (0 : ℝ) < Q := by linarith
  have H100 : (100 : ℝ) ≤ H := le_trans (by linarith) ((le_self_pow₀ (by linarith)
    (by norm_num)).trans hH)
  have H0 : 0 < H := by linarith
  have P1 : (1 : ℝ) ≤ P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have Qn : Q ≠ 0 := by rintro rfl; simp at hQ
  let r : ∀ f : S, RW C H B f := fun f => (nonempty_RW hR H0 (hS f f.2).some).some
  set K0 := ⌊H⌋₊ with hK0
  have K0le : (K0 : ℝ) ≤ H := Nat.floor_le H0.le
  have K0ge : H ≤ 2 * K0 := by have := Nat.lt_floor_add_one H; rw [← hK0] at this; linarith
  let key : S × ℕ → ℕ := fun p => (r p.1).R.k
  set I := (univ : Finset S) ×ˢ range K0 with hI
  set Kc := Nat.log 2 Q + 1 with hKc
  set δ : ℝ := B.card / (P : ℝ) ^ 6 with hδ
  have δ0 : 0 ≤ δ := by positivity
  -- the data in one cell
  have data : ∀ k (T : Finset (V6 ℤ)) (pt : V6 ℤ → Pt),
      (∀ x ∈ T, ∃ f, ∃ s < K0, ∃ i < 2 ^ k, (r f).R.k = k ∧
        (r f).x s i = x ∧ (r f).pt s i = pt x) →
      ∀ x ∈ T, (pt x).Ok C' (kap (sc k) H) x ∧ Cond B (H * (pt x).l) x ∧
        ∀ j, kap (sc k) H j ≤ 27 * C' ^ 2 := by
    intro k T pt hT x hx
    obtain ⟨f, s, hs, i, hi, rfl, rfl, e⟩ := hT x hx
    have o := (r f).ok (C' := C') H100 c1 c2
      ((Nat.cast_le.2 hs.le).trans K0le) hi
    rw [← e]; exact ⟨o, (r f).cond H0 s i, cusp_le _ H0 o⟩
  have filt : ∀ (p : ℕ → Prop) [DecidablePred p] k, p k →
      (I.filter fun a => p (key a)).filter (fun a => key a = k) = I.filter fun a => key a = k :=
    fun p _ k hk => by
      rw [filter_filter]; exact filter_congr fun a _ => ⟨And.right, fun e => ⟨e ▸ hk, e⟩⟩
  -- main body
  have body : ((I.filter fun a => key a < Kc).card : ℝ) ≤ 2 * (A * H ^ 6 * (δ + 1 / Q)) := by
    have := card_le_dyadic (I.filter fun a => key a < Kc) key 0 (M := A * H ^ 6 * (δ + 1 / Q))
      (by positivity) (fun _ _ => Nat.zero_le _) fun k _ => ?_
    · simpa using this
    by_cases hk : k < Kc
    swap
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha (e : key a = k) => hk (e ▸ (mem_filter.1 ha).2))]
      simp; positivity
    rw [filt (· < Kc) k hk]
    refine cell_mult H0 univ _ Subtype.val_injective r K0 k fun T pt hT => ?_
    have tq : (2 : ℝ) ^ k ≤ Q := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 hk)).trans
        (Nat.pow_log_le_self 2 Qn)
    have hs := scales k H0
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := num_cell hA (by linarith) hH hs.hθ
      (pow_le_pow_left₀ (by positivity) tq 2) P1 (by exact_mod_cast hPQ)
    have := hcell (N := Q ^ 30) hs (by positivity) n1 n2 (by push_cast; exact n3)
      (by push_cast; exact n4) (by push_cast; exact n5) B T pt
      (fun x hx => (data k T pt hT x hx).1) (fun x hx => (data k T pt hT x hx).2.1)
    push_cast at this
    refine this.trans ?_
    gcongr
  -- cusp
  have cusp : ((I.filter fun a => ¬ key a < Kc).card : ℝ) ≤ 2 * (V * H ^ 6) / Q := by
    have := card_le_dyadic (I.filter fun a => ¬ key a < Kc) key Kc (M := V * H ^ 6)
      (by positivity) (fun a ha => not_lt.1 (mem_filter.1 ha).2) fun k hk => ?_
    · refine this.trans ?_
      gcongr
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) Q).le
    rw [filt (fun k => ¬ k < Kc) k (not_lt.2 hk)]
    refine cell_mult H0 univ _ Subtype.val_injective r K0 k fun T pt hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp; positivity
    exact card_bx_le (scales k H0) (data k T pt hT x hx).2.2 fun y hy =>
      (data k T pt hT y hy).1.mem (scales k H0).pos
  have tot : (S.card : ℝ) * K0 ≤ 2 * (A * H ^ 6 * (δ + 1 / Q)) + 2 * (V * H ^ 6) / Q := by
    have : I.card = S.card * K0 := by rw [hI, card_product, card_range, card_univ, Fintype.card_coe]
    rw [← Nat.cast_mul, ← this, ← card_filter_add_card_filter_not (fun a => key a < Kc)]
    push_cast; exact add_le_add body cusp
  have fin : (S.card : ℝ) * H ≤ 4 * (A + V) * H ^ 5 * (δ + 1 / Q) * H := by
    calc (S.card : ℝ) * H ≤ S.card * (2 * K0) := by gcongr
      _ = 2 * (S.card * K0) := by ring
      _ ≤ 2 * (2 * (A * H ^ 6 * (δ + 1 / Q)) + 2 * (V * H ^ 6) / Q) := by gcongr
      _ ≤ 2 * (2 * (A * H ^ 6 * (δ + 1 / Q)) + 2 * (V * H ^ 6) * (δ + 1 / Q)) := by
          gcongr
          rw [div_eq_mul_one_div]; gcongr; linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_right fin H0

end

end CountCover.Cnt
end
