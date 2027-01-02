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

public import SuperApproximation.Nori.Jordan
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Jordan's theorem modulo `p`

A representation modulo `p` of a finite group of order prime to `p` lifts to `ℤ_[p]` and
specializes to `ℂ`. Hence for some `N` depending only on the dimension, the `N`-th powers of
its elements commute.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter Topology

noncomputable section

section Avg
variable {G A : Type} [Group G] [Fintype G] [Ring A]

/-- `x ∈ m A`. -/
def Mul' (m : ℕ) (x : A) : Prop := ∃ y, x = m • y

namespace Mul'
variable {m : ℕ} {x y : A}
theorem zero : Mul' m (0 : A) := ⟨0, by simp⟩
theorem add (hx : Mul' m x) (hy : Mul' m y) : Mul' m (x + y) :=
  let ⟨a, ha⟩ := hx; let ⟨b, hb⟩ := hy; ⟨a + b, by rw [ha, hb, smul_add]⟩
theorem neg (hx : Mul' m x) : Mul' m (-x) := let ⟨a, ha⟩ := hx; ⟨-a, by rw [ha, smul_neg]⟩
theorem sub (hx : Mul' m x) (hy : Mul' m y) : Mul' m (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem mul (hx : Mul' m x) (hy : Mul' m y) : Mul' (m * m) (x * y) :=
  let ⟨a, ha⟩ := hx; let ⟨b, hb⟩ := hy; ⟨a * b, by rw [ha, hb, smul_mul_smul_comm]⟩
theorem mulR (hx : Mul' m x) (y : A) : Mul' m (x * y) :=
  let ⟨a, ha⟩ := hx; ⟨a * y, by rw [ha, smul_mul_assoc]⟩
theorem nsmul (hx : Mul' m x) (c : ℕ) : Mul' m (c • x) :=
  let ⟨a, ha⟩ := hx; ⟨c • a, by rw [ha, smul_comm]⟩
theorem sum {ι : Type} (s : Finset ι) (f : ι → A) (h : ∀ i, Mul' m (f i)) : Mul' m (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Mul' m) (fun _ _ => add) zero fun i _ => h i
theorem of_dvd {n : ℕ} (h : n ∣ m) (hx : Mul' m x) : Mul' n x := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨a, rfl⟩ := hx; exact ⟨k • a, mul_smul _ _ _⟩
end Mul'

/-- The defect of multiplicativity. -/
def dft (s : G → A) (g h : G) : A := s g * s h - s (g * h)

/-- The correction term. -/
def corr (s : G → A) (g : G) : A := ∑ k, dft s g k * s k⁻¹

/-- The corrected map. -/
def corr' (c : ℕ) (s : G → A) (g : G) : A := s g - c • corr s g

theorem dft_cocycle (s : G → A) (g h k : G) :
    s g * dft s h k = dft s (g * h) k - dft s g (h * k) + dft s g h * s k := by
  simp only [dft, mul_sub, sub_mul, mul_assoc]; abel

theorem corr_id (s : G → A) (g h : G) :
    Fintype.card G • dft s g h - (s g * corr s h + corr s g * s h - corr s (g * h)) =
      -∑ k, (dft s g h * (dft s k k⁻¹ + (s 1 - 1)) + dft s g k * dft s k⁻¹ h) := by
  have e1 : ∑ k, dft s g (h * k) * s k⁻¹ = ∑ k, dft s g k * s (k⁻¹ * h) :=
    Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => by simp
  have e2 : s g * corr s h + corr s g * s h - corr s (g * h) =
      ∑ k, (dft s g h * (s k * s k⁻¹) + dft s g k * dft s k⁻¹ h) := by
    simp only [corr, mul_sum, sum_mul, ← mul_assoc, dft_cocycle, add_mul, sub_mul,
      sum_add_distrib, sum_sub_distrib, e1]
    have e3 : ∀ k, dft s g k * s k⁻¹ * s h = dft s g k * s (k⁻¹ * h) + dft s g k * dft s k⁻¹ h :=
      fun k => by rw [← mul_add, mul_assoc]; congr 1; simp [dft]
    simp only [e3, sum_add_distrib]
    abel
  have e4 : ∀ k : G, dft s g h * (s k * s k⁻¹) + dft s g k * dft s k⁻¹ h =
      dft s g h + (dft s g h * (dft s k k⁻¹ + (s 1 - 1)) + dft s g k * dft s k⁻¹ h) := fun k => by
    have : s k * s k⁻¹ = 1 + (dft s k k⁻¹ + (s 1 - 1)) := by
      simp only [dft, mul_inv_cancel]; abel
    rw [this, mul_add, mul_one, add_assoc]
  rw [e2]
  simp only [e4, sum_add_distrib, sum_const, card_univ]
  abel

theorem dft_corr' {c m r : ℕ} (hc : c * Fintype.card G = 1 + m * r) (s : G → A)
    (hd : ∀ g h, Mul' m (dft s g h)) (h1 : Mul' m (s 1 - 1)) (g h : G) :
    Mul' (m * m) (dft (corr' c s) g h) := by
  have hb : ∀ g, Mul' m (corr s g) := fun g => Mul'.sum _ _ fun k => (hd g k).mulR _
  have e : dft (corr' c s) g h = c • (Fintype.card G • dft s g h -
      (s g * corr s h + corr s g * s h - corr s (g * h))) - (m * r) • dft s g h +
      (c * c) • (corr s g * corr s h) := by
    have : (c * Fintype.card G) • dft s g h = dft s g h + (m * r) • dft s g h := by
      rw [hc, add_smul, one_smul]
    rw [mul_smul] at this
    rw [smul_sub, this]
    rw [show dft (corr' c s) g h = dft s g h - c • (s g * corr s h +
      corr s g * s h - corr s (g * h)) + (c * c) • (corr s g * corr s h) by
        simp only [corr', dft, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
          mul_smul]; abel]
    abel
  rw [e, corr_id]
  refine (((Mul'.sum _ _ fun k => ((hd g h).mul ((hd k k⁻¹).add h1)).add
    ((hd g k).mul (hd k⁻¹ h))).neg.nsmul c).sub ?_).add (((hb g).mul (hb h)).nsmul _)
  obtain ⟨a, ha⟩ := hd g h
  exact ⟨r • a, by rw [ha, smul_smul, smul_smul, mul_right_comm]⟩

theorem one_corr' {c m r : ℕ} (hc : c * Fintype.card G = 1 + m * r) (s : G → A)
    (hd : ∀ g h, Mul' m (dft s g h)) (h1 : Mul' m (s 1 - 1)) :
    Mul' (m * m) (corr' c s 1 - 1) := by
  have e : corr s 1 = Fintype.card G • (s 1 - 1) +
      (s 1 - 1) * ∑ k, (dft s k k⁻¹ + (s 1 - 1)) := by
    have : ∀ k, dft s 1 k * s k⁻¹ = s 1 - 1 + (s 1 - 1) * (dft s k k⁻¹ + (s 1 - 1)) := fun k => by
      have h1 : dft s 1 k = (s 1 - 1) * s k := by simp [dft, sub_mul]
      have h2 : s k * s k⁻¹ = 1 + (dft s k k⁻¹ + (s 1 - 1)) := by
        simp only [dft, mul_inv_cancel]; abel
      rw [h1, mul_assoc, h2, mul_add, mul_one]
    simp only [corr, this, mul_sum]
    rw [sum_add_distrib, sum_const, card_univ]
  have e2 : corr' c s 1 - 1 = -((m * r) • (s 1 - 1)) -
      c • ((s 1 - 1) * ∑ k, (dft s k k⁻¹ + (s 1 - 1))) := by
    rw [corr', e, smul_add, smul_smul, hc, add_smul, one_smul]; abel
  rw [e2]
  refine Mul'.sub (Mul'.neg ?_) ((h1.mul (Mul'.sum _ _ fun k => (hd k k⁻¹).add h1)).nsmul c)
  obtain ⟨a, ha⟩ := h1
  exact ⟨r • a, by rw [ha, smul_smul, smul_smul, mul_right_comm]⟩

end Avg

/-! ### Lifting to `ℤ_[p]` -/

section Padic
variable {p D : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]

theorem mul'_iff {m : ℕ} {x : Matrix (Fin D) (Fin D) ℤ_[p]} :
    Mul' m x ↔ ∀ i j, (m : ℤ_[p]) ∣ x i j := by
  constructor
  · rintro ⟨y, rfl⟩ i j; exact ⟨y i j, by simp⟩
  · intro h
    choose y hy using h
    exact ⟨Matrix.of y, by ext i j; simp [hy]⟩

theorem toZMod_eq_zero {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem isClosed_mul' (m : ℕ) : IsClosed {x : Matrix (Fin D) (Fin D) ℤ_[p] | Mul' m x} := by
  have : {x : Matrix (Fin D) (Fin D) ℤ_[p] | Mul' m x} = Set.range fun y => m • y := by
    ext x; exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  rw [this]
  have : CompactSpace (Matrix (Fin D) (Fin D) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin D → Fin D → ℤ_[p]))
  exact (isCompact_range (continuous_const_smul m)).isClosed

/-- Lifting a representation of a group of order prime to `p`. -/
theorem exists_lift_padic (ρ : G →* Matrix (Fin D) (Fin D) (ZMod p))
    (hG : p.Coprime (Fintype.card G)) :
    ∃ σ : G →* Matrix (Fin D) (Fin D) ℤ_[p], ∀ g, (σ g).map PadicInt.toZMod = ρ g := by
  let red : Matrix (Fin D) (Fin D) ℤ_[p] →+* Matrix (Fin D) (Fin D) (ZMod p) :=
    PadicInt.toZMod.mapMatrix
  have hred : ∀ x y, red x = red y ↔ Mul' p (x - y) := fun x y => by
    rw [← sub_eq_zero, ← map_sub, mul'_iff, ← Matrix.ext_iff]
    simp only [← toZMod_eq_zero]; rfl
  let s0 : G → Matrix (Fin D) (Fin D) ℤ_[p] := fun g => (ρ g).map fun a => (a.val : ℤ_[p])
  have hs0 : ∀ g, red (s0 g) = ρ g := fun g => by ext i j; simp [red, s0]
  have hinv : ∀ j : ℕ, ∃ c r : ℕ, c * Fintype.card G = 1 + p ^ j * r := fun j => by
    have hpos : 0 < (p ^ j).totient := Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos _)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_one_of_ne_zero hpos.ne'
    have h := Nat.ModEq.pow_totient (hG.symm.pow_right j)
    rw [ht, pow_succ] at h
    have hle : 1 ≤ Fintype.card G ^ t * Fintype.card G :=
      Nat.mul_pos (pow_pos Fintype.card_pos _) Fintype.card_pos
    obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' hle).1 h.symm
    exact ⟨Fintype.card G ^ t, r, by omega⟩
  let Good (j : ℕ) (s : G → Matrix (Fin D) (Fin D) ℤ_[p]) : Prop :=
    (∀ g h, Mul' (p ^ (j + 1)) (dft s g h)) ∧ Mul' (p ^ (j + 1)) (s 1 - 1) ∧
      ∀ g, Mul' p (s g - s0 g)
  have hgood : ∀ j, ∃ s, Good j s := fun j => by
    induction j with
    | zero =>
      refine ⟨s0, fun g h => ?_, ?_, fun g => by rw [sub_self]; exact Mul'.zero⟩
      · rw [zero_add, pow_one, dft, ← hred, map_mul, hs0, hs0, hs0, map_mul]
      · rw [zero_add, pow_one, ← hred, hs0, map_one, map_one]
    | succ j ih =>
      obtain ⟨s, hd, h1, h0⟩ := ih
      obtain ⟨c, r, hc⟩ := hinv (j + 1)
      have hdv : p ^ (j + 1 + 1) ∣ p ^ (j + 1) * p ^ (j + 1) :=
        pow_succ p (j + 1) ▸ mul_dvd_mul_left _ (dvd_pow_self p (Nat.succ_ne_zero j))
      refine ⟨corr' c s, fun g h => (dft_corr' hc s hd h1 g h).of_dvd hdv,
        (one_corr' hc s hd h1).of_dvd hdv, fun g => ?_⟩
      rw [corr', sub_right_comm]
      exact (h0 g).sub ((Mul'.sum _ _ fun k => (hd g k).mulR _).nsmul c |>.of_dvd
        (dvd_pow_self p (Nat.succ_ne_zero j)))
  choose s hs using hgood
  have : CompactSpace (Matrix (Fin D) (Fin D) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin D → Fin D → ℤ_[p]))
  obtain ⟨t, -, ht⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map s) (by simp)
  have hlim : ∀ (m : ℕ) (f : (G → Matrix (Fin D) (Fin D) ℤ_[p]) → Matrix (Fin D) (Fin D) ℤ_[p]),
      Continuous f → (∀ᶠ j in atTop, Mul' m (f (s j))) → Mul' m (f t) := fun m f hf h =>
    (isClosed_mul' m).mem_of_tendsto ((hf.tendsto t).comp ht) (h.filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite))
  have hz : ∀ f : (G → Matrix (Fin D) (Fin D) ℤ_[p]) → Matrix (Fin D) (Fin D) ℤ_[p],
      Continuous f → (∀ j, Mul' (p ^ (j + 1)) (f (s j))) → f t = 0 := fun f hf h => by
    ext1 i k
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    have := hlim (p ^ n) f hf ((eventually_ge_atTop n).mono fun j hj =>
      (h j).of_dvd (pow_dvd_pow p (by omega)))
    rw [Matrix.zero_apply, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
    simpa using mul'_iff.1 this i k
  refine ⟨⟨⟨t, sub_eq_zero.1 (hz (fun s => s 1 - 1) (by fun_prop) fun j => (hs j).2.1)⟩,
    fun g h => (sub_eq_zero.1 (hz (fun s => dft s g h) (by unfold dft; fun_prop)
      fun j => (hs j).1 g h)).symm⟩, fun g => ?_⟩
  exact ((hred _ _).2 (hlim p (fun s => s g - s0 g) (by fun_prop)
    (Eventually.of_forall fun j => (hs j).2.2 g))).trans (hs0 g)

end Padic

/-! ### Specialization to `ℂ` -/

/-- Jordan's theorem for representations over any field of characteristic zero. -/
theorem jordan_char0 (D : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ (K : Type) [Field K] [CharZero K]
    (G : Type) [Group G] [Finite G] (σ : G →* Matrix (Fin D) (Fin D) K) (g h : G),
    σ g ^ N * σ h ^ N = σ h ^ N * σ g ^ N := by
  obtain ⟨J, hJ⟩ := Jordan.jordan D
  refine ⟨J.factorial, J.factorial_pos, fun K _ _ G _ _ σ g h => ?_⟩
  let A := Algebra.adjoin ℚ (Set.range fun x : G × Fin D × Fin D => σ x.1 x.2.1 x.2.2)
  have : Algebra.FiniteType ℚ A := .adjoin_of_finite (Set.finite_range _)
  let ι : Matrix (Fin D) (Fin D) A →+* Matrix (Fin D) (Fin D) K := A.val.toRingHom.mapMatrix
  have hι : Function.Injective ι := Matrix.map_injective Subtype.val_injective
  let τ : G → Matrix (Fin D) (Fin D) A := fun g =>
    Matrix.of fun i j => ⟨σ g i j, Algebra.subset_adjoin ⟨(g, i, j), rfl⟩⟩
  have hτ : ∀ g, ι (τ g) = σ g := fun _ => rfl
  let τ' : G →* Matrix (Fin D) (Fin D) A :=
    ⟨⟨τ, hι (by rw [hτ, map_one, map_one])⟩, fun a b => hι (by rw [map_mul, hτ, hτ, hτ, map_mul])⟩
  let x := τ' g ^ J.factorial * τ' h ^ J.factorial - τ' h ^ J.factorial * τ' g ^ J.factorial
  have hx : x = 0 := by
    ext1 i j
    refine TauCeti.eq_of_forall_algHom_apply_eq (k := ℚ) (K := ℂ) fun f => ?_
    let ψ : Matrix (Fin D) (Fin D) A →+* Matrix (Fin D) (Fin D) ℂ := f.toRingHom.mapMatrix
    let u := (ψ.toMonoidHom.comp τ').toHomUnits
    have : Finite u.range := (Set.finite_range u).to_subtype
    obtain ⟨B, -, hB, hidx⟩ := hJ u.range this
    have hmem : ∀ a, u a ^ J.factorial ∈ B := fun a =>
      (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (H := B) (K := u.range)
        Subgroup.index_ne_zero_of_finite ⟨a, rfl⟩ fun m hm hle =>
          Nat.dvd_factorial hm (hle.trans hidx)).1
    have := congrArg Units.val (hB _ (hmem g) _ (hmem h))
    have h0 : ψ x = 0 := by
      simp only [x, map_sub, map_mul, map_pow, sub_eq_zero]; exact this
    rw [Matrix.zero_apply, map_zero]; exact congrFun (congrFun h0 i) j
  have := congrArg ι hx
  simp only [x, map_sub, map_mul, map_pow, map_zero, sub_eq_zero] at this
  exact this

/-- Jordan's theorem modulo `p`. -/
theorem jordan_mod (D : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [Fintype G], p.Coprime (Fintype.card G) →
    ∀ (ρ : G →* Matrix (Fin D) (Fin D) (ZMod p)) (g h : G),
      ρ g ^ N * ρ h ^ N = ρ h ^ N * ρ g ^ N := by
  obtain ⟨N, hN, H⟩ := jordan_char0 D
  refine ⟨N, hN, fun p _ G _ _ hG ρ g h => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_lift_padic ρ hG
  let ι : Matrix (Fin D) (Fin D) ℤ_[p] →+* Matrix (Fin D) (Fin D) ℚ_[p] :=
    PadicInt.Coe.ringHom.mapMatrix
  have hι : Function.Injective ι := Matrix.map_injective Subtype.val_injective
  have h1 : σ g ^ N * σ h ^ N = σ h ^ N * σ g ^ N := hι (by
    simp only [map_mul, map_pow]; exact H ℚ_[p] G (ι.toMonoidHom.comp σ) g h)
  have h2 := congrArg (PadicInt.toZMod.mapMatrix (m := Fin D)) h1
  simp only [map_mul, map_pow, RingHom.mapMatrix_apply, hσ] at h2
  exact h2

end

end StrongApprox
