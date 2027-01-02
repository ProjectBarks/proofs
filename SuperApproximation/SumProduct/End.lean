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

public import SuperApproximation.SumProduct.Cover
public import SuperApproximation.SumProduct.Homo

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Real (exp log)
open VF (red rep)
open Calculus (bilinLen bilinSpan bilin_cover)

/-! # The endgame: covering a progression by products -/

namespace VF
variable {L : Type} [Field L] (V : VF L)

/-- A map with values in `ϖ^a O`, additive modulo `ϖ^(a+b)`. -/
structure AH (G : Type) [AddCommGroup G] (a b : ℤ) where
  f : G → L
  mem : ∀ x, V.D a (f x)
  add : ∀ x y, V.D (a + b) (f (x + y) - (f x + f y))

/-- `ϖ^a O / ϖ^(a+b) O → O / ϖ^b O`. -/
def emb (a b : ℤ) (z : L) : V.Q 0 b := red 0 b (V.π ^ (-a) * z)

variable {V} {a b : ℤ} {x y x' y' : L}

theorem sh_iff (a c : ℤ) : V.D c (V.π ^ (-a) * x) ↔ V.D (a + c) x := by
  rw [← V.zpow_mul_iff (-a) (i := a + c), neg_add_cancel_left]

theorem sh0 (h : V.D a x) : V.D 0 (V.π ^ (-a) * x) := (sh_iff a 0).2 (by rwa [add_zero])

theorem emb_add (hx : V.D a x) (hy : V.D a y) : V.emb a b (x + y) = V.emb a b x + V.emb a b y := by
  rw [emb, mul_add, red_add (sh0 hx) (sh0 hy)]; rfl

theorem emb_sub (hx : V.D a x) (hy : V.D a y) : V.emb a b (x - y) = V.emb a b x - V.emb a b y := by
  rw [emb, mul_sub, red_sub (sh0 hx) (sh0 hy)]; rfl

theorem emb_eq_iff (hx : V.D a x) (hy : V.D a y) :
    V.emb a b x = V.emb a b y ↔ V.D (a + b) (x - y) := by
  rw [emb, emb, red_eq_iff (sh0 hx) (sh0 hy), ← mul_sub, sh_iff]

theorem emb_nsmul (t : ℕ) (hx : V.D a x) : V.emb a b ((t : L) * x) = t • V.emb a b x := by
  rw [emb, emb, ← red_nsmul t (sh0 hx), nsmul_eq_mul, mul_left_comm]

theorem d_int_mul (z : ℤ) (hx : V.D a x) : V.D a ((z : L) * x) := V.mul' (V.int z) hx (by simp)
theorem d_nat_mul (z : ℕ) (hx : V.D a x) : V.D a ((z : L) * x) := V.mul' (V.nat z) hx (by simp)

/-- `emb` as a homomorphism. -/
def embH (a b : ℤ) : V.ball a →+ V.Q 0 b :=
  AddMonoidHom.mk' (fun z => V.emb a b z) fun x y => emb_add x.2 y.2

theorem emb_zsmul (z : ℤ) (hx : V.D a x) : V.emb a b ((z : L) * x) = z • V.emb a b x := by
  have := map_zsmul (embH (V := V) a b) z ⟨x, hx⟩
  rw [← zsmul_eq_mul]; exact this

theorem emb_sum {κ : Type*} (s : Finset κ) (f : κ → L) (h : ∀ j, V.D a (f j)) :
    V.emb a b (∑ j ∈ s, f j) = ∑ j ∈ s, V.emb a b (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [emb]
  | insert j s hj ih => rw [sum_insert hj, sum_insert hj, emb_add (h j) (V.sum fun j _ => h j), ih]

theorem mul2 (hx : V.D a x) (hy : V.D a y) : V.D (a + a) (x * y) := V.mul hx hy

theorem mul_congr (hx : V.D a x) (hy' : V.D a y') (h1 : V.D (a + b) (x - x'))
    (h2 : V.D (a + b) (y - y')) : V.D (a + a + b) (x * y - x' * y') := by
  have := V.add (V.mul' hx h2 (k := a + a + b) (by omega)) (V.mul' h1 hy' (k := a + a + b) (by omega))
  convert this using 1; ring

namespace AH
variable {G : Type} [AddCommGroup G] (Φ : V.AH G a b)

theorem sub (x y : G) : V.D (a + b) (Φ.f (x - y) - (Φ.f x - Φ.f y)) := by
  have := Φ.add (x - y) y
  rw [sub_add_cancel] at this
  convert V.neg this using 1; ring

theorem zero : V.D (a + b) (Φ.f 0) := by
  have := Φ.add 0 0
  rw [add_zero] at this
  convert V.neg this using 1; ring

/-- The product of two values. -/
def pr (x y : G) : V.Q 0 b := V.emb (a + a) b (Φ.f x * Φ.f y)

theorem pr_add_left (x x' y : G) : Φ.pr (x + x') y = Φ.pr x y + Φ.pr x' y := by
  rw [pr, pr, pr, ← emb_add (mul2 (Φ.mem x) (Φ.mem y)) (mul2 (Φ.mem x') (Φ.mem y)), ← add_mul,
    emb_eq_iff (mul2 (Φ.mem _) (Φ.mem y)) (mul2 (V.add (Φ.mem x) (Φ.mem x')) (Φ.mem y))]
  exact mul_congr (Φ.mem _) (Φ.mem y) (Φ.add x x') (by simpa using V.zero _)

theorem pr_comm (x y : G) : Φ.pr x y = Φ.pr y x := by rw [pr, pr, mul_comm]

/-- The biadditive product. -/
def bil : G →+ G →+ V.Q 0 b :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (Φ.pr x) fun y y' => by
    rw [pr_comm, pr_add_left, pr_comm Φ y, pr_comm Φ y']) fun x x' =>
    AddMonoidHom.ext fun y => Φ.pr_add_left x x' y

theorem bil_apply (x y : G) : Φ.bil x y = V.emb (a + a) b (Φ.f x * Φ.f y) := rfl

end AH
end VF

open VF

/-- The combination of products in the bilinear covering lemma. -/
def bcomb {R G : Type*} [CommRing R] {l : ℕ} (f : G → R) (x₀ : G) (A B : Fin l → G × G) : R :=
  ∑ j, ((f (A j).1 - f x₀) * (f (A j).2 - f x₀) - (f (B j).1 - f x₀) * (f (B j).2 - f x₀))

namespace VF
variable {L : Type} [Field L] {V : VF L} {a b : ℤ} {G : Type} [AddCommGroup G] {l : ℕ}

theorem d_bcomb (f : G → L) (hf : ∀ x, V.D a (f x)) (x₀ : G) (A B : Fin l → G × G) :
    V.D (a + a) (bcomb f x₀ A B) :=
  V.sum fun _ _ => V.sub (mul2 (V.sub (hf _) (hf _)) (V.sub (hf _) (hf _)))
    (mul2 (V.sub (hf _) (hf _)) (V.sub (hf _) (hf _)))

theorem emb_bcomb (Φ : V.AH G a b) (f : G → L) (hf : ∀ x, V.D a (f x)) (x₀ : G)
    (A B : Fin l → G × G) (h0 : V.D (a + b) (f x₀ - Φ.f x₀))
    (h : ∀ j, ∀ x ∈ [(A j).1, (A j).2, (B j).1, (B j).2], V.D (a + b) (f x - Φ.f x)) :
    V.emb (a + a) b (bcomb f x₀ A B) =
      ∑ j, (Φ.bil ((A j).1 - x₀) ((A j).2 - x₀) - Φ.bil ((B j).1 - x₀) ((B j).2 - x₀)) := by
  have key : ∀ x y, V.D (a + b) (f x - Φ.f x) → V.D (a + b) (f y - Φ.f y) →
      V.emb (a + a) b ((f x - f x₀) * (f y - f x₀)) = Φ.bil (x - x₀) (y - x₀) := by
    intro x y hx hy
    have k1 : ∀ x, V.D (a + b) (f x - Φ.f x) → V.D (a + b) (f x - f x₀ - Φ.f (x - x₀)) :=
      fun x hx => by
        convert V.sub (V.sub hx h0) (Φ.sub x x₀) using 1; ring
    rw [AH.bil_apply, emb_eq_iff (mul2 (V.sub (hf _) (hf _)) (V.sub (hf _) (hf _)))
      (mul2 (Φ.mem _) (Φ.mem _))]
    exact mul_congr (V.sub (hf _) (hf _)) (Φ.mem _) (k1 x hx) (k1 y hy)
  have hm : ∀ x y, V.D (a + a) ((f x - f x₀) * (f y - f x₀)) := fun x y =>
    mul2 (V.sub (hf _) (hf _)) (V.sub (hf _) (hf _))
  rw [bcomb, emb_sum _ _ fun j => V.sub (hm _ _) (hm _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [emb_sub (hm _ _) (hm _ _), key _ _ (h j _ (by simp)) (h j _ (by simp)),
    key _ _ (h j _ (by simp)) (h j _ (by simp))]

end VF

namespace Pl
variable (P : Pl)

/-- A natural number prime to `p` is a unit. -/
theorem ex_nat {t : ℕ} (ht : ¬ P.p ∣ t) : P.V.Ex 0 (t : P.L) := by
  refine ⟨P.V.nat t, fun h => P.V.not_one ?_⟩
  have hc : Nat.Coprime t P.p := ((Nat.Prime.coprime_iff_not_dvd P.hp.out).2 ht).symm
  have h1 := Nat.gcd_eq_gcd_ab t P.p
  rw [hc, Nat.cast_one] at h1
  have h2 : (1 : P.L) = (Nat.gcdA t P.p : P.L) * t + (Nat.gcdB t P.p : P.L) * P.p := by
    have := congrArg (Int.cast : ℤ → P.L) h1
    push_cast at this; rw [this]; ring
  rw [h2]
  exact P.V.add (d_int_mul _ h) (d_int_mul _ (P.V.mono P.ex_p.1 (by exact_mod_cast P.e_pos)))

theorem dvd_of_d {t j : ℕ} (ht : t ≠ 0) (h : P.V.D (P.e * j) (t : P.L)) : P.p ^ j ∣ t := by
  obtain ⟨v, t', ht', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht P.p P.hp.out.ne_one
  have hx := P.V.ex_mul (P.ex_ppow v) (P.ex_nat ht')
  rw [add_zero] at hx
  rw [Nat.cast_mul] at h
  refine (pow_dvd_pow _ (le_of_not_gt fun hlt => hx.2 (P.V.mono h ?_))).mul_right _
  have h1 : (v : ℤ) + 1 ≤ j := by exact_mod_cast hlt
  have h2 : (1 : ℤ) ≤ P.e := by exact_mod_cast P.e_pos
  nlinarith

end Pl


/-- The most frequent pattern. -/
theorem exists_pattern {X κ : Type*} [Fintype X] [Nonempty X] (J : Finset κ) (pat : X → Finset κ)
    (h : ∀ x, pat x ⊆ J) :
    ∃ P ⊆ J, ∃ X' : Finset X, X'.Nonempty ∧ (∀ x ∈ X', pat x = P) ∧
      Fintype.card X ≤ 2 ^ #J * #X' := by
  obtain ⟨P, hP, hmax⟩ := exists_max_image J.powerset (fun P => #{x | pat x = P})
    ⟨∅, empty_mem_powerset _⟩
  have h1 : Fintype.card X ≤ 2 ^ #J * #{x | pat x = P} := by
    rw [← card_powerset, ← card_univ, mul_comm]
    exact card_le_mul_card_image_of_maps_to (f := pat)
      (fun x _ => mem_powerset.2 (h x)) _ hmax
  refine ⟨P, mem_powerset.1 hP, _, ?_, fun x hx => (mem_filter.1 hx).2, h1⟩
  rw [← card_pos]
  have : 0 < Fintype.card X := Fintype.card_pos
  by_contra hc
  rw [show #{x | pat x = P} = 0 by omega] at h1
  omega

theorem log_two_le {p : ℕ} (hp : p.Prime) : log 2 ≤ log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] (S : Sys ι Ω E)

/-- The group of the endgame. -/
abbrev W (n : ℕ) : Type := S.G (S.un n)

/-- The size of the output of the endgame. -/
def endW (d sz : ℕ) : ℕ := bilinLen d * ((2 * (sz + sz) * (sz + sz)) + (2 * (sz + sz) * (sz + sz)))

variable {S}

theorem Rl.bcomb {X : Type*} {deg sz l : ℕ} (f : X → S.Gl) (hf : ∀ x, S.Rl deg sz (f x)) (x₀ : X)
    (A B : Fin l → X × X) :
    S.Rl (deg + deg) (l * ((2 * (sz + sz) * (sz + sz)) + (2 * (sz + sz) * (sz + sz))))
      (bcomb f x₀ A B) := by
  have := Rl.sum (fun j => (f (A j).1 - f x₀) * (f (A j).2 - f x₀) -
    (f (B j).1 - f x₀) * (f (B j).2 - f x₀)) fun j =>
    (((hf _).sub (hf _)).mul ((hf _).sub (hf _))).sub (((hf _).sub (hf _)).mul ((hf _).sub (hf _)))
  rwa [Fintype.card_fin] at this

theorem bcomb_apply {X : Type*} {l : ℕ} (f : X → S.Gl) (x₀ : X) (A B : Fin l → X × X) (i : ι) :
    bcomb f x₀ A B i = bcomb (fun x => f x i) x₀ A B := by
  simp [bcomb]

/-- The conclusion of the core argument: a progression on `J`. -/
def Concl (S : Sys ι Ω E) (deg sz Lw : ℕ) (w₀ : ℝ) (bd : ι → ℤ) : Prop :=
  ∃ (J : Finset ι) (τ : S.Gl) (v : ι → ℤ), w₀ ≤ S.wt J ∧
    (∀ i ∈ J, 0 ≤ v i ∧ (S.V i).Ex (v i) (τ i) ∧ v i + S.un Lw i ≤ bd i) ∧
    ∀ z : ℤ, ∃ w, S.Rl deg sz w ∧ ∀ i ∈ J, (S.V i).D (v i + S.un Lw i) ((z : (S.P i).L) * τ i - w i)

theorem card_le_wt (hu : ∀ i, 1 ≤ S.u i) (J : Finset ι) : #J * log 2 ≤ S.wt J := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => (log_two_le (S.P i).hp.out).trans ?_
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast hu i)

theorem _root_.SumProduct.Sys.split (S : Sys ι Ω E) (J : Finset ι) (Q : ι → Prop) :
    ∃ B J', (∀ i ∈ B, Q i) ∧ J' ⊆ J ∧ (∀ i ∈ J', ¬ Q i) ∧ S.wt B + S.wt J' = S.wt J :=
  ⟨_, _, fun _ h => (mem_filter.1 h).2, filter_subset _ _, fun _ h => (mem_filter.1 h).2,
    sum_filter_add_sum_filter_not J Q S.w⟩

/-- Places where `δ` is deep have small weight. -/
theorem wt_deep_le (hp : Function.Injective fun i => (S.P i).p) (J : Finset ι) {δ : ℕ}
    (hδ : δ ≠ 0) (Λ : ℕ) :
    ∃ J' ⊆ J, (∀ i ∈ J', ¬ (S.P i).p ^ (Λ * S.u i) ∣ δ) ∧ Λ * (S.wt J - S.wt J') ≤ log δ := by
  obtain ⟨B, J', hB, hJ', hJ2, hs⟩ := S.split J fun i => (S.P i).p ^ (Λ * S.u i) ∣ δ
  refine ⟨J', hJ', hJ2, ?_⟩
  rw [← hs, add_sub_cancel_right]
  have hdvd : ∏ i ∈ B, (S.P i).p ^ (Λ * S.u i) ∣ δ :=
    prod_dvd_of_isRelPrime (fun i _ j _ h => Nat.coprime_iff_isRelPrime.1
      (Nat.coprime_pow_primes _ _ (S.P i).hp.out (S.P j).hp.out (hp.ne h)))
      hB
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ) hdvd
  have hpos : 0 < ∏ i ∈ B, (S.P i).p ^ (Λ * S.u i) :=
    prod_pos fun i _ => pow_pos (S.P i).hp.out.pos _
  refine le_trans (le_of_eq ?_) (Real.log_le_log (by exact_mod_cast hpos) (Nat.cast_le.2 hle))
  rw [Nat.cast_prod, Real.log_prod fun i _ => by
    exact_mod_cast pow_ne_zero _ (S.P i).hp.out.ne_zero, wt, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, Real.log_pow, w]; push_cast; ring

end Sys


/-- The zero map. -/
def _root_.SumProduct.VF.AH.nil {L : Type} [Field L] (V : VF L) (G : Type) [AddCommGroup G]
    (a b : ℤ) : V.AH G a b := ⟨fun _ => 0, fun _ => V.zero _, fun _ _ => by simpa using V.zero _⟩

/-- A componentwise biadditive map. -/
def bilPi {G κ : Type*} [AddCommGroup G] {H : κ → Type*} [∀ i, AddCommGroup (H i)]
    (β : ∀ i, G →+ G →+ H i) : G →+ G →+ ∀ i, H i :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y i => β i x y) fun y y' =>
    funext fun i => map_add _ _ _) fun x x' => AddMonoidHom.ext fun y =>
    funext fun i => by simp

theorem log_le_of_pow {δ c X N : ℕ} (hδ : 0 < δ) (hX : 0 < X) (h1 : δ * X ^ 4 ≤ N ^ 4)
    (h2 : N ≤ 2 ^ c * X) : log δ ≤ 4 * (c * log 2) := by
  have h3 : δ ≤ (2 ^ c) ^ 4 := by
    refine Nat.le_of_mul_le_mul_right (h1.trans ?_) (pow_pos hX 4)
    rw [← mul_pow]; gcongr
  have := Real.log_le_log (by exact_mod_cast hδ) (Nat.cast_le.2 h3)
  push_cast at this
  rwa [Real.log_pow, Real.log_pow] at this

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E}

theorem hom_W {n d : ℕ} (hd : ∀ i, (S.P i).d = d)
    (hp : Function.Injective fun i => (S.P i).p) :
    Calculus.Homocyclic (S.W n) (∏ i, (S.P i).p ^ (n * S.u i)) d :=
  homocyclic_prod S.P (fun i => n * S.u i) d hd hp

/-- **The endgame.** -/
theorem endgame {n d deg sz Lw : ℕ} (hd : ∀ i, (S.P i).d = d)
    (hp : Function.Injective fun i => (S.P i).p) (hu : ∀ i, 1 ≤ S.u i)
    (a sx : ι → ℤ) (ha : ∀ i, 0 ≤ a i) (Φ : ∀ i, (S.V i).AH (S.W n) (a i) (S.un n i))
    (f : S.W n → S.Gl) (hf : ∀ γ, S.Rl deg sz (f γ))
    (J : Finset ι) (hmem : ∀ i ∈ J, ∀ γ, (S.V i).D (a i) (f γ i))
    (hbad : ∀ γ, 4 * S.wt {i ∈ J | ¬ (S.V i).D (a i + S.un n i) (f γ i - (Φ i).f γ)} ≤ S.wt J)
    (γs : S.W n) (hγs : ∀ i ∈ J, ¬ (S.V i).D (a i + sx i) ((Φ i).f γs))
    (hn : ∀ i ∈ J, 2 * sx i + 2 * S.un 16 i + S.un Lw i ≤ S.un n i) :
    S.Concl (deg + deg) (endW d sz) Lw (S.wt J / 2) fun i => a i + a i + S.un n i := by
  let pat : S.W n → Finset ι := fun γ =>
    {i ∈ J | ¬ (S.V i).D (a i + S.un n i) (f γ i - (Φ i).f γ)}
  obtain ⟨P, hPJ, X, hX, hXP, hcard⟩ := exists_pattern J pat fun γ => filter_subset _ _
  let β : S.W n →+ S.W n →+ S.W n := bilPi fun i => (Φ i).bil
  obtain ⟨δ, hδ, hδ4, x₀, hx₀, hcov⟩ :=
    bilin_cover (hom_W hd hp) β X hX
  have hδ0 : 0 < δ := Nat.pos_of_mem_divisors hδ
  have hlog := log_le_of_pow hδ0 (card_pos.2 hX) hδ4 hcard
  have hP4 : 4 * S.wt P ≤ S.wt J := by
    rw [← hXP x₀ hx₀]; exact hbad x₀
  have hgood : ∀ γ ∈ X, ∀ i ∈ J \ P, (S.V i).D (a i + S.un n i) (f γ i - (Φ i).f γ) := by
    intro γ hγ i hi
    by_contra hc
    exact (mem_sdiff.1 hi).2 (hXP γ hγ ▸ mem_filter.2 ⟨(mem_sdiff.1 hi).1, hc⟩)
  obtain ⟨J', hsub, hJ2, hdeep⟩ := wt_deep_le hp (J \ P) hδ0.ne' 16
  have hdiff : S.wt (J \ P) + S.wt P = S.wt J := sum_sdiff hPJ

  let τ : S.Gl := fun i => ((δ * δ : ℕ) : (S.P i).L) * ((Φ i).f γs * (Φ i).f γs)
  have hτ : ∀ i, (S.V i).D (a i + a i) (τ i) := fun i =>
    d_nat_mul _ (mul2 ((Φ i).mem _) ((Φ i).mem _))

  have hv : ∀ i ∈ J', ∃ v, (S.V i).Ex v (τ i) ∧ a i + a i ≤ v ∧
      v + S.un Lw i ≤ a i + a i + S.un n i := by
    intro i hi
    have hiJ := (mem_sdiff.1 (hsub hi)).1
    obtain ⟨v₁, -, hv₁, e₁⟩ := (S.V i).exists_ex_of ((Φ i).mem _) (hγs i hiJ)
    have hnd : ¬ (S.V i).D (S.un 16 i) (δ : (S.P i).L) := fun h =>
      hJ2 i hi ((S.P i).dvd_of_d hδ0.ne' (by simpa [un] using h))
    obtain ⟨v₂, -, hv₂, e₂⟩ := (S.V i).exists_ex_of ((S.V i).nat δ) hnd
    have e₃ := (S.V i).ex_mul ((S.V i).ex_mul e₂ e₂) ((S.V i).ex_mul e₁ e₁)
    rw [← Nat.cast_mul] at e₃
    refine ⟨_, e₃, le_of_not_gt fun h => e₃.2 ((S.V i).mono (hτ i) h), ?_⟩
    have := hn i hiJ
    omega
  choose! v hv1 hv2 hv3 using hv
  refine ⟨J', τ, v, ?_, fun i hi => ⟨by have := ha i; have := hv2 i hi; omega, hv1 i hi,
    hv3 i hi⟩, fun z => ?_⟩
  · have := card_le_wt hu J
    norm_num at hdeep

    linarith
  have hspan : z • β γs γs ∈ bilinSpan β :=
    zsmul_mem (AddSubgroup.subset_closure (show ∃ x y, β x y = β γs γs from ⟨γs, γs, rfl⟩)) z
  obtain ⟨A, B, hAB, hsum⟩ := hcov _ hspan
  refine ⟨bcomb f x₀ A B, Rl.bcomb f hf x₀ A B, fun i hi => ?_⟩
  have hiJ := (mem_sdiff.1 (hsub hi)).1
  have hm := hmem i hiJ
  refine (S.V i).mono ?_ (hv3 i hi)
  rw [bcomb_apply, ← emb_eq_iff (d_int_mul z (hτ i)) (d_bcomb _ hm _ _ _),
    emb_bcomb (Φ i) _ hm x₀ A B (hgood x₀ hx₀ i (hsub hi))
      fun j x hx => hgood x (hAB j x hx).1 i (hsub hi), emb_zsmul z (hτ i)]
  have h1 := congrFun hsum i
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply] at h1
  refine Eq.trans ?_ h1.symm
  rw [smul_comm]
  simp only [τ]
  rw [emb_nsmul _ (mul2 ((Φ i).mem _) ((Φ i).mem _))]
  rfl

end Sys

end

end SumProduct
