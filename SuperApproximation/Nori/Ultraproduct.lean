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

public import SuperApproximation.Shared.Definitions
public import SuperApproximation.Dimension.Ultraproduct

/-!
# Ultraproducts of prime fields

An `UP` is an ultraproduct `K` of prime fields `𝔽_{p n}` with `p n → ∞`. A statement about
large primes holds if it holds eventually along every `UP`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Filter Matrix Finset
open Shared.Dim Shared.Dim.LP

noncomputable section

abbrev Mat (D : ℕ) (R : Type) := Matrix (Fin D) (Fin D) R
abbrev Vec (D : ℕ) (R : Type) := Fin D → R

/-- Sequences vanishing along `U`. -/
def nullIdeal (k : ℕ → Type) [∀ n, Field (k n)] (U : Ultrafilter ℕ) : Ideal (∀ n, k n) where
  carrier := {a | ∀ᶠ n in (U : Filter ℕ), a n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun {a b} ha hb => by
    filter_upwards [ha, hb] with n h1 h2
    simp [h1, h2]
  smul_mem' := fun c a ha => by
    filter_upwards [ha] with n h1
    simp [h1]

theorem nullIdeal_max {k : ℕ → Type} [∀ n, Field (k n)] (U : Ultrafilter ℕ) :
    (nullIdeal k U).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x le hx hJ => ?_⟩
  · obtain ⟨n, hn⟩ := Eventually.exists h
    exact one_ne_zero hn
  · have : 1 - (fun n => (x n)⁻¹) * x ∈ nullIdeal k U :=
      (Ultrafilter.eventually_not.2 hx).mono fun n hn => by simp [hn]
    simpa using J.add_mem (le this) (J.mul_mem_left (fun n => (x n)⁻¹) hJ)

theorem ev_all {U : Ultrafilter ℕ} {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → Prop}
    (h : ∀ a : ∀ n, α n, ∀ᶠ n in (U : Filter ℕ), P n (a n)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ a, P n a := by
  have : ∀ n, ∃ a, P n a → ∀ b, P n b := fun n => by
    by_cases e : ∀ b, P n b
    · exact ⟨Classical.arbitrary _, fun _ => e⟩
    · obtain ⟨b, hb⟩ := not_forall.1 e
      exact ⟨b, fun x => (hb x).elim⟩
  choose a ha using this
  exact (h a).mono ha

theorem ev_ex {U : Ultrafilter ℕ} {α : ℕ → Type} [∀ n, Nonempty (α n)] {P : ∀ n, α n → Prop}
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ a, P n a) :
    ∃ a : ∀ n, α n, ∀ᶠ n in (U : Filter ℕ), P n (a n) := by
  by_contra e
  have := ev_all (U := U) (P := fun n a => ¬ P n a) fun a =>
    Ultrafilter.eventually_not.2 fun x => e ⟨a, x⟩
  obtain ⟨n, ⟨a, h1⟩, h2⟩ := (h.and this).exists
  exact h2 a h1

/-- An ultraproduct of prime fields of unbounded characteristic. -/
structure UP where
  p : ℕ → ℕ
  [prime : ∀ n, Fact (p n).Prime]
  U : Ultrafilter ℕ
  tendsto : Tendsto p U atTop
  K : Type
  [field : Field K]
  [cz : CharZero K]
  π : (∀ n, ZMod (p n)) →+* K
  up : IsUltraproduct U π

attribute [instance] UP.prime UP.field UP.cz

/-- The compactness principle. -/
theorem large_of_up {P : ℕ → Prop}
    (h : ∀ W : UP, ∀ᶠ n in (W.U : Filter ℕ), P (W.p n)) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → P p := by
  by_contra hc
  push Not at hc
  choose p hp hlt hP using hc
  have : ∀ n, Fact (p n).Prime := fun n => ⟨hp n⟩
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have ht : Tendsto p U atTop := by
    have h1 : Tendsto p atTop atTop := tendsto_atTop_mono (fun j => (hlt j).le) tendsto_id
    have h2 : (U : Filter ℕ) ≤ atTop := by
      rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
    exact h1.mono_left h2
  have := nullIdeal_max (k := fun n => ZMod (p n)) U
  let K := (∀ n, ZMod (p n)) ⧸ nullIdeal (fun n => ZMod (p n)) U
  let : Field K := Ideal.Quotient.field _
  let π : (∀ n, ZMod (p n)) →+* K := Ideal.Quotient.mk _
  have hup : IsUltraproduct U π := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have : CharZero K := charZero_of_inj_zero fun m hm => by
    rw [← map_natCast π m, hup.2] at hm
    by_contra hne
    obtain ⟨j, h1, h2⟩ := (hm.and (ht.eventually_gt_atTop m)).exists
    have h3 : (m : ZMod (p j)) = 0 := by simpa using h1
    have h4 := (ZMod.natCast_eq_zero_iff m (p j)).1 h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)
  obtain ⟨n, hn⟩ := (h ⟨p, U, ht, K, π, hup⟩).exists
  exact hP n hn

/-- `P` holds for all large primes. -/
def Large (P : ℕ → Prop) : Prop := ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → P p

theorem Large.and {P Q : ℕ → Prop} (h : Large P) (h' : Large Q) : Large fun p => P p ∧ Q p :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'
  ⟨max a b, fun p hp hlt => ⟨ha p hp (by omega), hb p hp (by omega)⟩⟩

theorem Large.mono {P Q : ℕ → Prop} (h : Large P) (h' : ∀ p, p.Prime → P p → Q p) : Large Q :=
  let ⟨a, ha⟩ := h; ⟨a, fun p hp hlt => h' p hp (ha p hp hlt)⟩

theorem Large.gt (m : ℕ) : Large fun p => m < p := ⟨m, fun _ _ h => h⟩

theorem Large.all {ι : Type} [Finite ι] {P : ι → ℕ → Prop} (h : ∀ i, Large (P i)) :
    Large fun p => ∀ i, P i p := by
  choose a ha using h
  obtain ⟨b, hb⟩ := (Set.finite_range a).bddAbove
  exact ⟨b, fun p hp hlt i => ha i p hp ((hb ⟨i, rfl⟩).trans_lt hlt)⟩

namespace UP

variable (W : UP)

/-- The `n`-th prime field. -/
abbrev F (n : ℕ) : Type := ZMod (W.p n)

/-- `P` holds along the ultrafilter. -/
abbrev Ev (P : ℕ → Prop) : Prop := ∀ᶠ n in (W.U : Filter ℕ), P n

theorem ev_gt (m : ℕ) : W.Ev fun n => m < W.p n := W.tendsto.eventually_gt_atTop m

theorem ev_large {P : ℕ → Prop} (h : Large P) : W.Ev fun n => P (W.p n) :=
  let ⟨a, ha⟩ := h; (W.ev_gt a).mono fun n hn => ha _ (W.prime n).out hn

theorem geo : Geo W.K := geoT W.K

/-- The size of the `n`-th field. -/
def N (n : ℕ) : ℝ := W.p n

theorem tendstoN : Tendsto W.N W.U atTop := tendsto_natCast_atTop_atTop.comp W.tendsto

/-- `|a n| ≤ p n ^ (α + o(1))`. -/
abbrev Le (a : ℕ → ℕ) (α : ℝ) : Prop := UltrafilterExponentLe W.U W.N a α

variable {W}

theorem eq_iff {a b : ∀ n, W.F n} : W.π a = W.π b ↔ W.Ev fun n => a n = b n := pi_eq W.up a b

theorem zero_iff {a : ∀ n, W.F n} : W.π a = 0 ↔ W.Ev fun n => a n = 0 := W.up.2 a

theorem ne_iff {a b : ∀ n, W.F n} : W.π a ≠ W.π b ↔ W.Ev fun n => a n ≠ b n := by
  rw [Ne, eq_iff, ← Ultrafilter.eventually_not]

theorem surj (x : W.K) : ∃ a, W.π a = x := W.up.1 x

theorem π_natCast (m : ℕ) : W.π (fun n => (m : W.F n)) = m := map_natCast W.π m
theorem π_intCast (m : ℤ) : W.π (fun n => (m : W.F n)) = m := map_intCast W.π m

theorem π_inv (a : ∀ n, W.F n) : W.π (fun n => (a n)⁻¹) = (W.π a)⁻¹ := by
  by_cases h : W.π a = 0
  · rw [h, _root_.inv_zero, zero_iff]
    exact (zero_iff.1 h).mono fun n hn => by simp [hn]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one W.π, eq_iff]
    exact (Ultrafilter.eventually_not.2 (mt zero_iff.2 h)).mono fun n hn => by simp [hn]

theorem π_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, W.F n) :
    W.π (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.π (f i) := by
  rw [← map_sum]; congr 1; ext n; simp

theorem π_rat (x : ℚ) : W.π (fun n => SuperApproximation.ratMod (W.p n) x) = x := by
  unfold SuperApproximation.ratMod
  have : W.π (fun n => (x.num : W.F n) * (x.den : W.F n)⁻¹) =
      W.π (fun n => (x.num : W.F n)) * W.π (fun n => (x.den : W.F n)⁻¹) := map_mul W.π _ _
  rw [this, π_inv, π_intCast, π_natCast, ← div_eq_mul_inv, Rat.cast_def]

/-! ### Vectors -/

variable (W) in
/-- The limit of a sequence of vectors. -/
def v {σ : Type} (a : ∀ n, σ → W.F n) : σ → W.K := lv W.π a

variable {σ τ : Type}

theorem v_apply (a : ∀ n, σ → W.F n) (i : σ) : W.v a i = W.π fun n => a n i := rfl
theorem v_surj (x : σ → W.K) : ∃ a, W.v a = x :=
  let ⟨a, h⟩ := ultralimitVec_surjective W.up x; ⟨a, h.symm⟩
theorem v_eq [Finite σ] {a b : ∀ n, σ → W.F n} : W.v a = W.v b ↔ W.Ev fun n => a n = b n :=
  ultralimitVec_eq_iff W.up a b
@[simp] theorem v_add (a b : ∀ n, σ → W.F n) : W.v (fun n => a n + b n) = W.v a + W.v b :=
  funext fun _ => map_add W.π _ _
@[simp] theorem v_sub (a b : ∀ n, σ → W.F n) : W.v (fun n => a n - b n) = W.v a - W.v b :=
  funext fun _ => map_sub W.π _ _
@[simp] theorem v_neg (a : ∀ n, σ → W.F n) : W.v (fun n => -a n) = -W.v a :=
  funext fun _ => map_neg W.π _
@[simp] theorem v_zero : W.v (fun n => (0 : σ → W.F n)) = 0 := funext fun _ => map_zero W.π
@[simp] theorem v_smul (c : ∀ n, W.F n) (a : ∀ n, σ → W.F n) :
    W.v (fun n => c n • a n) = W.π c • W.v a := funext fun _ => map_mul W.π _ _
theorem v_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, σ → W.F n) :
    W.v (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.v (f i) := by
  ext j; simp only [v_apply, Finset.sum_apply, π_sum]
theorem v_single [DecidableEq σ] (i : σ) :
    W.v (fun n => (Pi.single i 1 : σ → W.F n)) = Pi.single i 1 := by
  ext j; by_cases h : j = i
  · subst h; simp only [v_apply, Pi.single_eq_same]; exact map_one W.π
  · simp only [v_apply, Pi.single_eq_of_ne h]; exact map_zero W.π

variable (W) in
/-- The internal set attached to a sequence of sets. -/
def S (A : ∀ n, Set (σ → W.F n)) : Set (σ → W.K) := st W.U W.π A

theorem mem_S [Finite σ] {A : ∀ n, Set (σ → W.F n)} {a : ∀ n, σ → W.F n} :
    W.v a ∈ W.S A ↔ W.Ev fun n => a n ∈ A n := mem_st W.up A a

theorem ev_sub [Finite σ] {A B : ∀ n, Set (σ → W.F n)} (h : W.S A ⊆ W.S B) :
    W.Ev fun n => A n ⊆ B n := ev_subset W.up h

theorem S_mono {A B : ∀ n, Set (σ → W.F n)} (h : ∀ n, A n ⊆ B n) : W.S A ⊆ W.S B := st_mono h

/-! ### Matrices -/

variable {D : ℕ}

variable (W D) in
/-- The limit of a sequence of matrices. -/
def m : (∀ n, Mat D (W.F n)) →+* Mat D W.K :=
  W.π.mapMatrix.comp (Matrix.piRingEquiv (ι := ℕ) (n := Fin D) (β := W.F)).symm.toRingHom

theorem m_apply (a : ∀ n, Mat D (W.F n)) (i j : Fin D) : W.m D a i j = W.π fun n => a n i j := rfl

theorem m_surj (x : Mat D W.K) : ∃ a, W.m D a = x := by
  obtain ⟨a, h⟩ := v_surj (W := W) (σ := Fin D × Fin D) fun ij => x ij.1 ij.2
  exact ⟨fun n => Matrix.of fun i j => a n (i, j), Matrix.ext fun i j => congrFun h (i, j)⟩

theorem m_eq {a b : ∀ n, Mat D (W.F n)} : W.m D a = W.m D b ↔ W.Ev fun n => a n = b n := by
  simp only [← Matrix.ext_iff, m_apply, eq_iff, Ev, eventually_all]

theorem m_zero {a : ∀ n, Mat D (W.F n)} : W.m D a = 0 ↔ W.Ev fun n => a n = 0 := by
  rw [← map_zero (W.m D), m_eq]; rfl

theorem m_one {a : ∀ n, Mat D (W.F n)} : W.m D a = 1 ↔ W.Ev fun n => a n = 1 := by
  rw [← map_one (W.m D), m_eq]; rfl

@[simp] theorem m_add (a b : ∀ n, Mat D (W.F n)) : W.m D (fun n => a n + b n) = W.m D a + W.m D b :=
  map_add _ a b
@[simp] theorem m_sub (a b : ∀ n, Mat D (W.F n)) : W.m D (fun n => a n - b n) = W.m D a - W.m D b :=
  map_sub _ a b
@[simp] theorem m_mul (a b : ∀ n, Mat D (W.F n)) : W.m D (fun n => a n * b n) = W.m D a * W.m D b :=
  map_mul _ a b
@[simp] theorem m_pow (a : ∀ n, Mat D (W.F n)) (k : ℕ) : W.m D (fun n => a n ^ k) = W.m D a ^ k :=
  map_pow _ a k
@[simp] theorem m_neg (a : ∀ n, Mat D (W.F n)) : W.m D (fun n => -a n) = -W.m D a := map_neg _ a
@[simp] theorem m_one' : W.m D (fun _ => 1) = 1 := map_one _
@[simp] theorem m_zero' : W.m D (fun _ => 0) = 0 := map_zero _
@[simp] theorem m_smul (c : ∀ n, W.F n) (a : ∀ n, Mat D (W.F n)) :
    W.m D (fun n => c n • a n) = W.π c • W.m D a := Matrix.ext fun _ _ => map_mul W.π _ _

theorem m_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, Mat D (W.F n)) :
    W.m D (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.m D (f i) := by
  rw [← map_sum]; congr 1; funext n; exact (Finset.sum_apply n s f).symm

theorem m_mulVec (a : ∀ n, Mat D (W.F n)) (x : ∀ n, Vec D (W.F n)) :
    W.v (fun n => a n *ᵥ x n) = W.m D a *ᵥ W.v x := by
  ext i
  simp only [v_apply, mulVec, dotProduct, π_sum, m_apply]
  exact sum_congr rfl fun j _ => map_mul W.π _ _

theorem m_trace (a : ∀ n, Mat D (W.F n)) : W.π (fun n => (a n).trace) = (W.m D a).trace :=
  π_sum _ _

theorem m_red (x : Mat D ℚ) :
    W.m D (fun n => Shared.redM (W.p n) x) = x.map (Rat.cast : ℚ → W.K) :=
  Matrix.ext fun i j => π_rat (x i j)

variable (W) in
/-- The internal set attached to a sequence of sets of matrices. -/
def SM (A : ∀ n, Set (Mat D (W.F n))) : Set (Mat D W.K) :=
  {y | ∃ a, W.Ev (fun n => a n ∈ A n) ∧ W.m D a = y}

theorem mem_SM {A : ∀ n, Set (Mat D (W.F n))} {a : ∀ n, Mat D (W.F n)} :
    W.m D a ∈ W.SM A ↔ W.Ev fun n => a n ∈ A n := by
  refine ⟨fun ⟨b, hb, e⟩ => ?_, fun h => ⟨a, h, rfl⟩⟩
  filter_upwards [hb, m_eq.1 e] with n h1 h2
  rwa [← h2]

theorem ev_subM {A B : ∀ n, Set (Mat D (W.F n))} (h : W.SM A ⊆ W.SM B) :
    W.Ev fun n => A n ⊆ B n :=
  ev_all fun a => Ultrafilter.eventually_imp.2 fun ha => mem_SM.1 (h (mem_SM.2 ha))

theorem SM_mono {A B : ∀ n, Set (Mat D (W.F n))} (h : W.Ev fun n => A n ⊆ B n) :
    W.SM A ⊆ W.SM B := fun _ ⟨a, ha, e⟩ => ⟨a, (h.and ha).mono fun _ x => x.1 x.2, e⟩

/-! ### Spans -/

/-- Every element of a span in a space of dimension `≤ r` is a combination of `r` elements. -/
theorem exists_comb_le {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {r : ℕ} (hr : Module.finrank K V ≤ r) {A : Set V} {x : V}
    (hx : x ∈ Submodule.span K A) :
    ∃ (c : Fin r → K) (a : Fin r → V), (∀ i, c i = 0 ∨ a i ∈ A) ∧ ∑ i, c i • a i = x := by
  classical
  obtain ⟨B, hB, hspan, hli⟩ := exists_linearIndependent K A
  rw [← hspan] at hx
  have : Finite B := hli.finite
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ r := hli.fintype_card_le_finrank.trans hr
  rw [← Subtype.range_coe (s := B), ← Fintype.range_linearCombination] at hx
  obtain ⟨c, rfl⟩ := hx
  let e : B ↪ Fin r := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend e c 0, Function.extend e Subtype.val 0, fun i => ?_, ?_⟩
  · by_cases h : ∃ b, e b = i
    · obtain ⟨b, rfl⟩ := h
      right; rw [e.injective.extend_apply]; exact hB b.2
    · left; rw [Function.extend_apply' _ _ _ h]; rfl
  · rw [Fintype.linearCombination_apply]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun b => ?_
    · rw [Function.extend_apply' _ _ _ hi]; simp
    · rw [e.injective.extend_apply, e.injective.extend_apply]

theorem span_v_le [Fintype σ] {A : ∀ n, Set (σ → W.F n)} {a : ∀ n, σ → W.F n}
    (h : W.Ev fun n => a n ∈ Submodule.span (W.F n) (A n)) :
    W.v a ∈ Submodule.span W.K (W.S A) := by
  have : ∀ n, ∃ (c : Fin (Fintype.card σ) → W.F n) (b : Fin (Fintype.card σ) → σ → W.F n),
      a n ∈ Submodule.span (W.F n) (A n) → (∀ i, c i = 0 ∨ b i ∈ A n) ∧ ∑ i, c i • b i = a n := by
    intro n
    by_cases hn : a n ∈ Submodule.span (W.F n) (A n)
    · obtain ⟨c, b, h1⟩ := exists_comb_le (r := Fintype.card σ) (Module.finrank_fintype_fun_eq_card (W.F n)).le hn
      exact ⟨c, b, fun _ => h1⟩
    · exact ⟨0, 0, fun x => (hn x).elim⟩
  choose c b hcb using this
  have e : W.v a = W.v fun n => ∑ i, c n i • b n i := v_eq.2 (h.mono fun n hn => (hcb n hn).2.symm)
  rw [e, v_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [v_smul]
  rcases Ultrafilter.eventually_or.1 (h.mono fun n hn => (hcb n hn).1 i) with h0 | h1
  · rw [zero_iff.2 h0, zero_smul]; exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_S.2 h1))

theorem span_v_ge [Finite σ] {A : ∀ n, Set (σ → W.F n)} {x : σ → W.K}
    (h : x ∈ Submodule.span W.K (W.S A)) :
    ∃ a, W.v a = x ∧ ∀ n, a n ∈ Submodule.span (W.F n) (A n) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    classical
    refine ⟨fun n => if a n ∈ A n then a n else 0, v_eq.2 (ha.mono fun n hn => by simp [hn]),
      fun n => ?_⟩
    dsimp only; split_ifs with hn
    · exact Submodule.subset_span hn
    · exact zero_mem _
  | zero => exact ⟨fun _ => 0, v_zero, fun _ => zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨_, v_add a b, fun n => add_mem (ha n) (hb n)⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨c, rfl⟩ := surj r
    exact ⟨_, v_smul c a, fun n => Submodule.smul_mem _ _ (ha n)⟩

theorem mem_span_v [Fintype σ] {A : ∀ n, Set (σ → W.F n)} {a : ∀ n, σ → W.F n} :
    W.v a ∈ Submodule.span W.K (W.S A) ↔ W.Ev fun n => a n ∈ Submodule.span (W.F n) (A n) := by
  refine ⟨fun h => ?_, span_v_le⟩
  obtain ⟨b, e, hb⟩ := span_v_ge h
  exact (v_eq.1 e).mono fun n hn => hn ▸ hb n

end UP

/-- Flattening a matrix. -/
def fl {D : ℕ} {R : Type} (a : Mat D R) : Fin D × Fin D → R := fun ij => a ij.1 ij.2
/-- Unflattening a matrix. -/
def ufl {D : ℕ} {R : Type} (a : Fin D × Fin D → R) : Mat D R := Matrix.of fun i j => a (i, j)
@[simp] theorem ufl_fl {D : ℕ} {R : Type} (a : Mat D R) : ufl (fl a) = a := rfl
@[simp] theorem fl_ufl {D : ℕ} {R : Type} (a : Fin D × Fin D → R) : fl (ufl a) = a := rfl
theorem fl_inj {D : ℕ} {R : Type} : Function.Injective (fl (D := D) (R := R)) :=
  Function.LeftInverse.injective ufl_fl

/-- Flattening as a linear equivalence. -/
def flL {D : ℕ} (R : Type) [CommRing R] : Mat D R ≃ₗ[R] (Fin D × Fin D → R) where
  toFun := fl
  invFun := ufl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace UP
variable {W : UP} {D : ℕ}

theorem S_fl (A : ∀ n, Set (Mat D (W.F n))) : W.S (fun n => fl '' A n) = fl '' W.SM A := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨W.m D fun n => ufl (a n), ⟨_, ha.mono fun n hn => ?_, rfl⟩, rfl⟩
    obtain ⟨b, hb, e⟩ := hn
    rwa [← e]
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨fun n => fl (a n), ha.mono fun n hn => ⟨_, hn, rfl⟩, rfl⟩

theorem mem_span_fl {K : Type} [Field K] {A : Set (Mat D K)} {x : Mat D K} :
    fl x ∈ Submodule.span K (fl '' A) ↔ x ∈ Submodule.span K A := by
  change flL K x ∈ Submodule.span K ((flL (D := D) K).toLinearMap '' A) ↔ _
  rw [← Submodule.map_span]
  exact ⟨fun ⟨y, hy, e⟩ => (flL K).injective e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem mem_span_m {A : ∀ n, Set (Mat D (W.F n))} {a : ∀ n, Mat D (W.F n)} :
    W.m D a ∈ Submodule.span W.K (W.SM A) ↔
      W.Ev fun n => a n ∈ Submodule.span (W.F n) (A n) := by
  rw [← mem_span_fl, ← S_fl]
  change W.v (fun n => fl (a n)) ∈ _ ↔ _
  rw [mem_span_v]
  simp only [Ev, mem_span_fl]

end UP

end

end StrongApprox
