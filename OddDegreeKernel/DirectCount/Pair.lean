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

public import OddDegreeKernel.DirectCount.Assign
import all OddDegreeKernel.DirectCount.Assign

/-! # The count for a fixed pair of forms -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz red KerAt KerCount kerCount)

/-- The characteristic polynomial of an element. -/
def cp (A B₀ : Mat n ℤ) (γ : GZ n) : Polynomial ℤ := (A.adjugate * pb (mz γ) B₀).charpoly

/-- The classes modulo `q` allowed by `Φ`. -/
def Ev (B₀ : Mat n ℤ) {q : ℕ} (Φ : Finset (Mat n (ZMod q))) : Set (GQ n q) :=
  {x | pb x.1 (castM (ZMod q) B₀) ∈ Φ}

lemma mem_Ev {B₀ : Mat n ℤ} {q : ℕ} {Φ : Finset (Mat n (ZMod q))} {γ : GZ n}
    (h : castM (ZMod q) (pb (mz γ) B₀) ∈ Φ) : red q γ ∈ Ev B₀ Φ := by
  rw [castM_pb] at h; exact h

section
variable {Z W : Side n} {hn : 3 ≤ n} {q : ℕ} {Φ : Finset (Mat n (ZMod q))} {X : ℝ}
  {S : Finset (GZ n)} {s : GZ n → Asg Z W}

lemma count_left {θ ε Kc t : ℝ} (hθ : 0 < θ) (hKc : 0 ≤ Kc) (hcu : Z.CuspX θ ε Kc X)
    (hX : 0 ≤ X) (ht : 1 ≤ t) (hs : ∀ γ ∈ S, (s γ).Ok hn Φ X γ)
    (hS : Set.InjOn (cp Z.A W.A) S) (hd : ∀ γ ∈ S, t < Z.al (s γ).c) :
    (S.card : ℝ) ≤ Z.cK θ Kc * (X ^ ((pairs n : ℝ) + ε) * t ^ (-θ)) := by
  classical
  refine count_image S (fun γ => pb (mz γ) W.A) (fun B => (Z.A.adjugate * B).charpoly) hS
    fun U hU hi => Z.deep_count hn hθ hKc hcu hX ht U hi fun B hB => ?_
  obtain ⟨γ, hγ, rfl⟩ := hU B hB
  have h := hs γ hγ
  refine ⟨(s γ).c, (s γ).T₁.image fun δ => pb (mz δ) (pb (mz γ) W.A), h.ok₁, hd γ hγ,
    by rw [card_image_of_injOn h.i₁]; exact h.w₁, fun B' hB' => ?_⟩
  obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hB'
  exact ⟨(h.t₁ δ hδ).2, (h.t₁ δ hδ).1.charpoly Z.S.unimod.2 _⟩

lemma count_right {θ ε Kc t : ℝ} (hθ : 0 < θ) (hKc : 0 ≤ Kc) (hcu : W.CuspX θ ε Kc X)
    (hX : 0 ≤ X) (ht : 1 ≤ t) (hs : ∀ γ ∈ S, (s γ).Ok hn Φ X γ)
    (hS : Set.InjOn (cp Z.A W.A) S) (hd : ∀ γ ∈ S, t < W.al (s γ).l) :
    (S.card : ℝ) ≤ W.cK θ Kc * (X ^ ((pairs n : ℝ) + ε) * t ^ (-θ)) := by
  classical
  have hS' : Set.InjOn (fun γ => (W.A.adjugate * dual Z.A W.A (mz γ)).charpoly) S :=
    fun a ha b hb e => hS ha hb (by
      simpa only [cp, charpoly_dual W.S.unimod.2] using e)
  refine count_image S (fun γ => dual Z.A W.A (mz γ)) (fun B => (W.A.adjugate * B).charpoly) hS'
    fun U hU hi => W.deep_count hn hθ hKc hcu hX ht U hi fun B hB => ?_
  obtain ⟨γ, hγ, rfl⟩ := hU B hB
  have h := hs γ hγ
  refine ⟨(s γ).l, (s γ).T₂.image fun δ => pb (mz δ) (dual Z.A W.A (mz γ)), h.ok₂, hd γ hγ,
    by rw [card_image_of_injOn h.i₂]; exact h.w₂, fun B' hB' => ?_⟩
  obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hB'
  exact ⟨(h.t₂ δ hδ).2, (h.t₂ δ hδ).1.charpoly W.S.unimod.2 _⟩

lemma card_mv {γ : GZ n} {s : Asg Z W} (h : s.Ok hn Φ X γ) :
    ((s.T₁ ×ˢ s.T₂).image fun p => mv γ p.1 p.2).card = s.T₁.card * s.T₂.card := by
  rw [← card_product]
  refine card_image_of_injOn ?_
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' e
  rw [mem_coe, mem_product] at hab hab'
  simp only at e hab hab'
  have e1 := congrArg (fun x => pb (mz x) W.A) e
  have e2 := congrArg (fun x => dual Z.A W.A (mz x)) e
  simp only [pb_mv γ _ (h.t₂ b hab.2).1, pb_mv γ _ (h.t₂ b' hab'.2).1] at e1
  simp only [dual_mv Z.S.unimod.2 γ (h.t₁ a hab.1).1 (h.t₂ b hab.2).1,
    dual_mv Z.S.unimod.2 γ (h.t₁ a' hab'.1).1 (h.t₂ b' hab'.2).1] at e2
  rw [h.i₁ hab.1 hab'.1 e1, h.i₂ hab.2 hab'.2 e2]

lemma sum_prod_le (hodd : Odd n) (cells : Finset (Z.Cl × W.Cl))
    (h : ∀ k ∈ cells, k.1.1 ∈ Z.Ξ ∧ k.2.1 ∈ W.Ξ) :
    loss n Z.d * loss n W.d * ∑ k ∈ cells, (Z.w k.1 * W.w k.2)⁻¹ ≤ Z.mK * W.mK := by
  classical
  have h1 := Z.sum_w_le hodd (cells.image Prod.fst) fun c hc => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc; exact (h k hk).1
  have h2 := W.sum_w_le hodd (cells.image Prod.snd) fun c hc => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hc; exact (h k hk).2
  have hL : 0 ≤ loss n Z.d * loss n W.d := mul_nonneg (loss_nonneg _ _) (loss_nonneg _ _)
  have h3 : ∑ k ∈ cells, (Z.w k.1 * W.w k.2)⁻¹ ≤
      (∑ c ∈ cells.image Prod.fst, (Z.w c)⁻¹) * ∑ l ∈ cells.image Prod.snd, (W.w l)⁻¹ := by
    rw [sum_mul_sum, ← sum_product']
    simp only [mul_inv]
    exact sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_product.2 ⟨mem_image_of_mem _ hk, mem_image_of_mem _ hk⟩)
      fun k _ _ => mul_nonneg (inv_nonneg.2 (Z.w_pos _).le) (inv_nonneg.2 (W.w_pos _).le)
  calc _ ≤ loss n Z.d * loss n W.d * _ := mul_le_mul_of_nonneg_left h3 hL
    _ = _ := by ring
    _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (loss_nonneg _ _)
      (sum_nonneg fun l _ => inv_nonneg.2 (W.w_pos _).le)) Z.mK_nonneg

lemma count_main (hodd : Odd n) {C e ε t : ℝ} (hK : KerAt hn (radK Z W) C e (Ev W.A Φ) ε X)
    (hM : 0 ≤ (C * DirectPart.K.dens (Ev W.A Φ) + ε) * X ^ pairs n)
    (ht1 : Z.a * t ≤ X ^ e) (ht2 : W.a * t ≤ X ^ e) (hs : ∀ γ ∈ S, (s γ).Ok hn Φ X γ)
    (hS : Set.InjOn (cp Z.A W.A) S) (hd : ∀ γ ∈ S, Z.al (s γ).c ≤ t ∧ W.al (s γ).l ≤ t) :
    (S.card : ℝ) ≤ Z.mK * W.mK * ((C * DirectPart.K.dens (Ev W.A Φ) + ε) * X ^ pairs n) := by
  classical
  have hL : 0 ≤ loss n Z.d * loss n W.d := mul_nonneg (loss_nonneg _ _) (loss_nonneg _ _)
  have := count_gen S (fun γ => ((s γ).c, (s γ).l))
    (fun γ => ((s γ).T₁ ×ˢ (s γ).T₂).image fun p => mv γ p.1 p.2) (cp Z.A W.A) (cp Z.A W.A) hS
    (fun γ hγ x hx => ?_) (fun k => Z.w k.1 * W.w k.2)
    (fun k => mul_pos (Z.w_pos _) (W.w_pos _)) hL (fun γ hγ => ?_)
    (M := (C * DirectPart.K.dens (Ev W.A Φ) + ε) * X ^ pairs n) fun γ hγ U hU => ?_
  · refine this.trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right (sum_prod_le hodd _ fun k hk => ?_) hM
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hk
    exact ⟨(hs γ hγ).ok₁.1, (hs γ hγ).ok₂.1⟩
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hx
    rw [mem_product] at hab
    rw [cp, pb_mv γ a ((hs γ hγ).t₂ b hab.2).1]
    exact ((hs γ hγ).t₁ a hab.1).1.charpoly Z.S.unimod.2 _
  · rw [card_mv (hs γ hγ), Nat.cast_mul, mul_mul_mul_comm]
    exact mul_le_mul (hs γ hγ).w₁ (hs γ hγ).w₂ (W.w_pos _).le
      (mul_nonneg (loss_nonneg _ _) (Nat.cast_nonneg _))
  · obtain ⟨o1, o2, o3, o4, o5, o6⟩ :=
      outer hodd (hs γ hγ).ok₁ (hs γ hγ).ok₂ (hd γ hγ).1 (hd γ hγ).2 ht1 ht2
    refine hK _ _ o1 o2 o3 o4 o5 o6 U fun x hx => ?_
    obtain ⟨γ', hγ', ek, hx⟩ := hU x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hx
    rw [mem_product] at hab
    obtain ⟨m1, m2⟩ := (hs γ' hγ').both a hab.1 b hab.2
    obtain ⟨e1, e2⟩ := Prod.mk.inj ek
    rw [e1, e2] at m2
    exact ⟨mem_Ev m1, m2⟩

end

end

end DirectPart.A
