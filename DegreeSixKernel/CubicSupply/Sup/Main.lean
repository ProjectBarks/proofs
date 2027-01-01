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
public import DegreeSixKernel.CubicSupply.Sup.Good
public import DegreeSixKernel.CubicSupply.Sup.Sel
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Assembly of the supply of good elements -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

noncomputable section

open NumberField Module Finset Filter DegreeSixKernel KernelCore KernelCore.Ord CubicSupply.Ar Real

/-- The constant in `hR_lower`. -/
def cst (c a : ℝ) (k : ℕ) : ℝ := c * a / 25 ^ k

/-- From the class bound to a bound in terms of `X`. -/
theorem hR_lower {c X a D W : ℝ} {k : ℕ} (hc : 0 < c) (ha : 0 < a)
    (hX : 32 ≤ X) (hlX : 1 ≤ log X) (hD : 1 ≤ D)
    (h1 : a * X ^ 6 ≤ √D) (h2 : D ≤ 32 * X ^ 12)
    (hW : c * √D / (1 + log D) ^ k ≤ W) : cst c a k * X ^ 6 / log X ^ k ≤ W := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hlD : 0 ≤ log D := log_nonneg hD
  have hD2 : D ≤ X ^ 13 := by
    calc D ≤ 32 * X ^ 12 := h2
      _ ≤ X * X ^ 12 := by gcongr
      _ = X ^ 13 := by ring
  have hl : 1 + log D ≤ 25 * log X := by
    have := log_le_log hD0 hD2
    rw [log_pow] at this
    push_cast at this
    linarith
  have hlX0 : 0 < log X := by linarith
  calc cst c a k * X ^ 6 / log X ^ k = c * (a * X ^ 6) / (25 * log X) ^ k := by
        rw [cst, mul_pow]; ring
    _ ≤ c * √D / (1 + log D) ^ k := by gcongr
    _ ≤ W := hW

theorem disc_of {f : Cub} {L : Type} [Field L] [NumberField L] {w : 𝓞 L} (F : Cf f L w)
    {X : ℝ} (hX : 32 ≤ X) (hb : f.InBox X) {d : ℕ} (hd : d ≠ 0) (hi : idx w ≤ d ^ 3) :
    1 ≤ |(discr L : ℝ)| ∧ 1 / (d : ℝ) ^ 3 * X ^ 6 ≤ √|(discr L : ℝ)| ∧
      |(discr L : ℝ)| ≤ 32 * X ^ 12 := by
  let E := Emb.any F.deg
  obtain ⟨h1, h2, -⟩ := disc_bounds (H := X ^ 2) (by nlinarith) hb
  rw [E.abs_dsc F.nr F.rt, ← idx_eq] at h1 h2
  push_cast at h1 h2
  rw [show (X ^ 2) ^ 6 = X ^ 12 by ring] at h1 h2
  have hD : (1 : ℝ) ≤ |(discr L : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hI : (1 : ℝ) ≤ idx w := by exact_mod_cast E.idx_pos F.nr F.rt
  have hI' : (idx w : ℝ) ≤ (d : ℝ) ^ 3 := by exact_mod_cast hi
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hX0 : 0 < X := by linarith
  refine ⟨hD, ?_, ?_⟩
  · rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    have : X ^ 6 ≤ idx w * √|(discr L : ℝ)| := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, sq_sqrt (by positivity), show (X ^ 6) ^ 2 = X ^ 12 by ring]
      linarith [pow_pos hX0 12]
    rw [mul_comm]
    exact this.trans (by gcongr)
  · exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hI)).trans h2

variable {Z : Setup} (I : Invol Z)

/-- The conclusion of `Shell` at a fixed `X`. -/
def ShellAt (μ : Z.Gamma →₀ ℝ) (c : ℝ) (k : ℕ) (X : ℝ) : Prop :=
  ∀ f : Cub, f.InBox X →
    ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w → IsCC L →
    ∀ (ψ : L →ₐ[ℚ] Z.D) (g : Z.Gamma), I.Over ψ w g →
      c * Units.regulator L / (X ^ 16 * log X ^ k) ≤ mass μ (I.dcoset g)

/-- The conclusion of `Orbits` at a fixed `X`. -/
def OrbitsAt (level : ℕ) (R : Req) (N : ℕ) (κ X : ℝ) : Prop :=
  ∀ f : Cub, Member R N X f →
    ∀ (L : Type) [Field L] [NumberField L] (w : 𝓞 L), IsField L f w →
    ∀ ε : (𝓞 L)ˣ, NormOne ε →
    ∃ T : Finset Z.Gamma, κ * classNumber L ≤ T.card ∧
      (∀ g ∈ T, ∀ g' ∈ T, g' ∈ I.dcoset g → g = g') ∧
      ∀ g ∈ T, ∃ (ψ : L →ₐ[ℚ] Z.D) (t e : Z.Gamma), I.Over ψ w g ∧ I.Deep level g t ∧
        Z.elt e = ψ ((ε : 𝓞 L) : L)

/-- The conclusion of `ClassBound`. -/
def ClassAt (c : ℝ) (k : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsCC L →
    c * √|(discr L : ℝ)| / (1 + log |(discr L : ℝ)|) ^ k ≤ classNumber L * Units.regulator L

/-- `g` lies over the cubic `f`. -/
def OverC (f : Cub) (g : Z.Gamma) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (w : 𝓞 L) (ψ : L →ₐ[ℚ] Z.D),
    Cf f L w ∧ I.Over ψ w g

/-- Representatives of distinct good double cosets over `f`. -/
structure Reps (level : ℕ) (s : Finset Place) (f : Cub) (T : Finset Z.Gamma) : Prop where
  disj : ∀ g ∈ T, ∀ g' ∈ T, g' ∈ I.dcoset g → g = g'
  lies : ∀ g ∈ T, OverC I f g
  good : ∀ g ∈ T, ∃ v ∈ s, I.dcoset g ⊆ Gd I level v

variable {I}

theorem sum_reps_le {level : ℕ} {s : Finset Place} {μ : Z.Gamma →₀ ℝ} (hμ : ∀ g, 0 ≤ μ g)
    (F : Finset Cub) (T : Cub → Finset Z.Gamma) (hT : ∀ f ∈ F, Reps I level s f (T f)) :
    ∑ f ∈ F, ∑ g ∈ T f, mass μ (I.dcoset g) ≤ ∑ v ∈ s, mass μ (Gd I level v) :=
  sum_sets_le hμ F T I.dcoset s (Gd I level) (fun f h => (hT f h).good)
    fun f h g hg f' h' g' hg' x a b => by
      obtain ⟨L, _, _, w, ψ, C, o⟩ := (hT f h).lies g hg
      obtain ⟨L', _, _, w', ψ', C', o'⟩ := (hT f' h').lies g' hg'
      obtain rfl := cub_eq C C' o o' a b
      exact ⟨rfl, (hT f h).disj g hg g' hg' (mem_trans a (mem_symm b))⟩

/-- The constant attached to one member. -/
def cstA (d k : ℕ) (κ c₀ c₁ : ℝ) : ℝ := κ * c₁ * cst c₀ (1 / (d : ℝ) ^ 3) k

theorem cstA_pos {d : ℕ} (hd : d ≠ 0) (k : ℕ) {κ c₀ c₁ : ℝ} (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) : 0 < cstA d k κ c₀ c₁ := by
  have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  unfold cstA cst; positivity

theorem exists_reps' {level N k k₁ : ℕ} {R : Req} {κ c₀ c₁ X : ℝ} {μ : Z.Gamma →₀ ℝ} {f : Cub}
    {s : Finset Place} {v : Place} (hl : level ≠ 0) (hvs : v ∈ s) (hv : TestPrime v.prime)
    (hvM : ¬ v.prime ∣ R.Mf) (hκ : 0 < κ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hcl : ClassAt c₀ k)
    (horb : OrbitsAt I level R N κ X) (hsh : ShellAt I μ c₁ k₁ X) (hX : 32 ≤ X)
    (hlX : 1 ≤ log X) (hM : Member R N X f) (hD : Detects v.prime f) :
    ∃ T, Reps I level s f T ∧
      cstA R.d k κ c₀ c₁ / (X ^ 10 * log X ^ (k + k₁)) ≤ ∑ g ∈ T, mass μ (I.dcoset g) := by
  obtain ⟨L, _, _, w, hw⟩ := hM.field
  obtain ⟨hcc, hidx, hle, -⟩ := hM.props L w hw
  obtain ⟨ε, hε, hns⟩ := hD.2 L w hw
  obtain ⟨T, hcard, hdisj, hT⟩ := horb f hM L w hw ε hε
  have F := cf_of (R.irr f hM.cong) hw
  have hn : ¬ v.prime ∣ idx w := fun h => hvM (hidx _ (Nat.mem_primeFactors.2
    ⟨hv.1, h, ((Emb.any F.deg).idx_pos F.nr F.rt).ne'⟩))
  refine ⟨T, ⟨hdisj, fun g hg => ?_, fun g hg => ?_⟩, ?_⟩
  · obtain ⟨ψ, -, -, ho, -⟩ := hT g hg
    exact ⟨L, _, _, w, ψ, F, ho⟩
  · obtain ⟨ψ, t, e, ho, hd, he⟩ := hT g hg
    exact ⟨v, hvs, dcoset_sub F hl hv hD.1 hn hε hns ho hd he⟩
  have hd := R.pos.2.2.2
  obtain ⟨d1, d2, d3⟩ := disc_of F hX hM.box hd hle
  have hW := hR_lower hc₀ (by have := Nat.pos_of_ne_zero hd; positivity) hX hlX d1 d2 d3
    (hcl L hcc)
  have hR := Units.regulator_pos L
  have hX0 : 0 < X := by linarith
  have hlX0 : 0 < log X := by linarith
  have hsum := card_nsmul_le_sum T (fun g => mass μ (I.dcoset g))
    (c₁ * Units.regulator L / (X ^ 16 * log X ^ k₁)) fun g hg => by
      obtain ⟨ψ, -, -, ho, -⟩ := hT g hg
      exact hsh f hM.box L w hw hcc ψ g ho
  rw [nsmul_eq_mul] at hsum
  calc _ = κ * c₁ / (X ^ 16 * log X ^ k₁) *
        (cst c₀ (1 / (R.d : ℝ) ^ 3) k * X ^ 6 / log X ^ k) := by
        rw [cstA, pow_add]; field_simp
    _ ≤ κ * c₁ / (X ^ 16 * log X ^ k₁) * (classNumber L * Units.regulator L) := by gcongr
    _ = κ * classNumber L * (c₁ * Units.regulator L / (X ^ 16 * log X ^ k₁)) := by ring
    _ ≤ _ := by gcongr
    _ ≤ _ := hsum

/-- At least half of the members are detected. -/
theorem exists_detected {R : Req} {N k : ℕ} {c K θ X : ℝ} {S : Finset Cub} {s : Finset Place}
    (hK0 : 0 ≤ K) (hc : 0 < c) (hX : 0 < X) (hlX : 1 ≤ log X) (hK : 4 * K ≤ c * log X)
    (hS : c * X ^ 10 / log X ^ k ≤ S.card) (hθ : θ ^ s.card ≤ 1 / log X ^ (k + 1))
    (hbad : ∀ B : Finset Cub, (∀ f ∈ B, Member R N X f ∧ ∀ v ∈ s, ¬ Detects v.prime f) →
      B.card ≤ K * X ^ 10 * (θ ^ s.card + 1 / log X ^ (k + 1)))
    (hM : ∀ f ∈ S, Member R N X f) :
    ∃ F : Finset Cub, c / 2 * X ^ 10 / log X ^ k ≤ F.card ∧
      ∀ f ∈ F, Member R N X f ∧ ∃ v ∈ s, Detects v.prime f := by
  classical
  let F := S.filter fun f => ∃ v ∈ s, Detects v.prime f
  let B := S.filter fun f => ¬ ∃ v ∈ s, Detects v.prime f
  have hsum : (F.card : ℝ) + B.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) _
  have hB := hbad B fun f hf => ⟨hM f (mem_filter.1 hf).1, fun v hv h =>
    (mem_filter.1 hf).2 ⟨v, hv, h⟩⟩
  have hlX0 : 0 < log X := by linarith
  have hB2 : (B.card : ℝ) ≤ c / 2 * X ^ 10 / log X ^ k := by
    calc (B.card : ℝ) ≤ _ := hB
      _ ≤ K * X ^ 10 * (1 / log X ^ (k + 1) + 1 / log X ^ (k + 1)) := by gcongr
      _ = (4 * K) / 2 * X ^ 10 / (log X ^ k * log X) := by rw [pow_succ]; ring
      _ ≤ (c * log X) / 2 * X ^ 10 / (log X ^ k * log X) := by gcongr
      _ = _ := by field_simp
  refine ⟨F, ?_, fun f hf => ⟨hM f (mem_filter.1 hf).1, (mem_filter.1 hf).2⟩⟩
  have : c * X ^ 10 / log X ^ k = 2 * (c / 2 * X ^ 10 / log X ^ k) := by ring
  linarith

theorem supply' (Z : Setup) (hsv : Sieve) (hbb : BadBound) (hcl : ClassBound)
    (hapi : OrderApi Z) (horb : Orbits Z) (hsh : Shell Z) :
    ∃ I : Invol Z, ∀ d : Datum, NoCover (d.Allowed I) (Gd I d.level) := by
  obtain ⟨k₂, hsv⟩ := hsv
  obtain ⟨c₃, v₀, θ, hc₃, hθ, hθ1, hbb⟩ := hbb
  obtain ⟨c₀, k, hc₀, hcl⟩ := hcl
  obtain ⟨I, horb⟩ := horb
  obtain ⟨μ, c₁, k₁, hc₁, hμ, heq, hsh⟩ := hsh I
  refine ⟨I, fun d => ?_⟩
  obtain ⟨R, κ, hκ, horb⟩ := horb d.level d.level_pos
  obtain ⟨N, c₂, hN, hc₂, hsv⟩ := hsv R
  obtain ⟨K, hbb⟩ := hbb (k₂ + 1) R N hN
  have hM : R.Mf * N * c₃ ≠ 0 := mul_ne_zero (mul_ne_zero R.pos.1 hN) hc₃
  obtain ⟨B, hB⟩ := exists_bound I d hapi.finite_ram hM v₀
  have hA := cstA_pos R.pos.2.2.2 k hκ hc₀ hc₁
  refine noCover_of_mass (c := c₂ / 2 * cstA R.d k κ c₀ c₁) (k := k₂ + (k + k₁)) hμ heq
    (by positivity) (P := Fits R N c₃ v₀ (k₂ + 1) θ) ?_
    (exists_sel d.abundant _ hθ hθ1 fun v a b c =>
      let h := hB v a b c; ⟨h.1, h.1.2.1, h.2⟩)
  filter_upwards [hsh, hsv, hbb, horb N hN, eventually_ge_atTop (32 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 1 (4 * max K 0 / c₂))]
    with X hsh ⟨S, hS, hmem⟩ hbb horb hX hlX s ⟨hs, hprod, hθs⟩
  have hlX1 : 1 ≤ log X := (le_max_left _ _).trans hlX
  have hlX0 : 0 < log X := by linarith
  have hX0 : 0 < X := by linarith
  have hK : 4 * max K 0 ≤ c₂ * log X := by
    have := (div_le_iff₀ hc₂).1 ((le_max_right _ _).trans hlX); linarith
  have hcard : (s.image Place.prime).card = s.card := card_image_of_injective _ prime_injective
  obtain ⟨F, hF, hF'⟩ := exists_detected (K := max K 0) (le_max_right _ _) hc₂ hX0 hlX1 hK hS hθs
    (fun B hB => by
      have := hbb (s.image Place.prime) (forall_mem_image.2 hs)
        (by rwa [prod_image fun _ _ _ _ e => prime_injective e]) B
        fun f hf => ⟨(hB f hf).1, forall_mem_image.2 (hB f hf).2⟩
      rw [hcard] at this
      exact this.trans (by gcongr; exact le_max_left _ _)) hmem
  have key : ∀ f : Cub, ∃ T, f ∈ F → Reps I d.level s f T ∧
      cstA R.d k κ c₀ c₁ / (X ^ 10 * log X ^ (k + k₁)) ≤
        ∑ g ∈ T, mass (μ X) (I.dcoset g) := fun f => by
    by_cases h : f ∈ F
    · obtain ⟨hm, v, hv, hdet⟩ := hF' f h
      obtain ⟨T, hT⟩ := exists_reps' d.level_pos hv (hs v hv).1
        (fun h' => (hs v hv).2.2.1 ((h'.mul_right _).mul_right _)) hκ hc₀ hc₁ hcl horb hsh hX
        hlX1 hm hdet
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose T hT using key
  calc _ = c₂ / 2 * X ^ 10 / log X ^ k₂ *
        (cstA R.d k κ c₀ c₁ / (X ^ 10 * log X ^ (k + k₁))) := by
        rw [pow_add]; field_simp
    _ ≤ F.card * (cstA R.d k κ c₀ c₁ / (X ^ 10 * log X ^ (k + k₁))) := by gcongr
    _ ≤ ∑ f ∈ F, ∑ g ∈ T f, mass (μ X) (I.dcoset g) := by
        simpa using card_nsmul_le_sum F (fun f => ∑ g ∈ T f, mass (μ X) (I.dcoset g)) _
          fun f h => (hT f h).2
    _ ≤ _ := sum_reps_le (hμ X) F T fun f h => (hT f h).1

end

end CubicSupply.Sup
end
