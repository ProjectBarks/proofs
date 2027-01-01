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

public import OddDegreeKernel.DirectCount.Pair
import all OddDegreeKernel.DirectCount.Pair

/-! # The eventual bound for a fixed pair of forms -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz red KerAt KerCount kerCount)

/-- The conclusion for one pair of forms. -/
def PairBound (A B₀ : Mat n ℤ) (CP : ℝ) : Prop :=
  ∀ (q : ℕ) (Φ : Finset (Mat n (ZMod q))) (V : ℝ), q ≠ 0 → 0 < V → Stable A Φ →
    DirectPart.K.dens (Ev B₀ Φ) ≤ V → ∀ᶠ X in atTop, ∀ S : Finset (GZ n),
      (∀ γ ∈ S, Pt A Φ X (pb (mz γ) B₀)) → Set.InjOn (cp A B₀) S →
        (S.card : ℝ) ≤ CP * (V * X ^ pairs n)

lemma ev_outer {e : ℝ} (he : 0 < e) (a : ℝ) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X ^ (e / 2) ∧ a * X ^ (e / 2) ≤ X ^ e := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), ev_le_rpow (half_pos he) a] with X hX h
  refine ⟨Real.one_le_rpow hX (half_pos he).le, ?_⟩
  have : X ^ e = X ^ (e / 2) * X ^ (e / 2) := by
    rw [← Real.rpow_add (by linarith), add_halves]
  rw [this]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma pair_arith {a b c k m C d V y : ℝ} (h1 : a + b ≤ y) (h2 : c ≤ k * ((C * d + V) * m))
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hm : 0 ≤ m) (hd : d ≤ V) (hy : y = V * m) :
    a + (b + c) ≤ (k * (C + 1) + 1) * (V * m) := by
  have : k * ((C * d + V) * m) ≤ k * ((C * V + V) * m) := by gcongr
  have e : (k * (C + 1) + 1) * (V * m) = k * ((C * V + V) * m) + V * m := by ring
  linarith

lemma pairBound (hdeg : Deg n) (hn : 3 ≤ n) (Z W : Side n) {θ : ℝ} (hθ : 0 < θ)
    (hZ : Z.Cusp θ) (hW : W.Cusp θ) : ∃ CP, PairBound Z.A W.A CP := by
  classical
  obtain ⟨C, e, hC, he, hK⟩ := kerCount hn (radK Z W)
  obtain ⟨K₁, hK₁, hc₁⟩ := hZ (θ * (e / 2) / 2) (by positivity)
  obtain ⟨K₂, hK₂, hc₂⟩ := hW (θ * (e / 2) / 2) (by positivity)
  have hk : 0 ≤ Z.mK * W.mK := mul_nonneg Z.mK_nonneg W.mK_nonneg
  refine ⟨Z.mK * W.mK * (C + 1) + 1, fun q Φ V hq hV hΦ hdV => ?_⟩
  filter_upwards [hK q hq (Ev W.A Φ) V hV, hc₁, hc₂, ev_outer he Z.a, ev_outer he W.a,
    eventually_ge_atTop (1 : ℝ),
    ev_cusp hθ (half_pos he) hV (Z.cK θ K₁ + W.cK θ K₂) (pairs n)]
    with X hK hc₁ hc₂ ⟨ht, o₁⟩ ⟨_, o₂⟩ hX hsmall S hS hinj
  have hX0 : 0 < X := by linarith
  have : Inhabited (Asg Z W) := ⟨⟨(0, 0), (0, 0), ∅, ∅⟩⟩
  choose! s hs using fun γ hγ => exists_asg hdeg hn Z W hΦ hX0 γ (hS γ hγ)
  set t := X ^ (e / 2)
  let S₁ := S.filter fun γ => t < Z.al (s γ).c
  let S' := S.filter fun γ => ¬ t < Z.al (s γ).c
  let S₂ := S'.filter fun γ => t < W.al (s γ).l
  let S₃ := S'.filter fun γ => ¬ t < W.al (s γ).l
  have m₁ : ∀ γ ∈ S₁, γ ∈ S ∧ t < Z.al (s γ).c := fun γ h => mem_filter.1 h
  have m' : ∀ γ ∈ S', γ ∈ S ∧ ¬ t < Z.al (s γ).c := fun γ h => mem_filter.1 h
  have m₂ : ∀ γ ∈ S₂, γ ∈ S ∧ t < W.al (s γ).l := fun γ h =>
    ⟨(m' γ (mem_filter.1 h).1).1, (mem_filter.1 h).2⟩
  have m₃ : ∀ γ ∈ S₃, γ ∈ S ∧ Z.al (s γ).c ≤ t ∧ W.al (s γ).l ≤ t := fun γ h =>
    ⟨(m' γ (mem_filter.1 h).1).1, not_lt.1 (m' γ (mem_filter.1 h).1).2,
      not_lt.1 (mem_filter.1 h).2⟩
  have hcard : (S.card : ℝ) = S₁.card + (S₂.card + S₃.card) := by
    have a1 := card_filter_add_card_filter_not (s := S) fun γ => t < Z.al (s γ).c
    have a2 := card_filter_add_card_filter_not (s := S') fun γ => t < W.al (s γ).l
    have : S.card = S₁.card + (S₂.card + S₃.card) := by rw [← a1]; exact congrArg _ a2.symm
    exact_mod_cast this
  have c₁ := count_left hθ hK₁ hc₁ hX0.le ht (fun γ h => hs γ (m₁ γ h).1)
    (hinj.mono fun γ h => (m₁ γ h).1) fun γ h => (m₁ γ h).2
  have c₂ := count_right hθ hK₂ hc₂ hX0.le ht (fun γ h => hs γ (m₂ γ h).1)
    (hinj.mono fun γ h => (m₂ γ h).1) fun γ h => (m₂ γ h).2
  have := DirectPart.K.dens_nonneg (Ev W.A Φ)
  have c₃ := count_main hdeg.1 hK (by positivity) o₁ o₂ (fun γ h => hs γ (m₃ γ h).1)
    (hinj.mono fun γ h => (m₃ γ h).1) fun γ h => (m₃ γ h).2
  rw [hcard]
  rw [add_mul] at hsmall
  exact pair_arith ((add_le_add c₁ c₂).trans hsmall) c₃ hk hC (by positivity) hdV rfl

end

end DirectPart.A
