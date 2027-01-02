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

public import SuperApproximation.Product.Eigenvalues
public import SuperApproximation.Product.Layer
public import SuperApproximation.Product.Escape

/-!
# Ultraproducts of algebraic closures of prime fields

A `Lim` is an ultraproduct of the algebraic closures of `𝔽_{p n}` with `p n → ∞`. A `Rep`
represents a sequence of finite groups faithfully by matrices. The calculus of limits follows
`SuperApproximation.Nori.Ultraproduct`.
-/

@[expose] public section

set_option linter.all false

open Matrix Filter Shared.Dim Shared.Dim.LP
open StrongApprox (nullIdeal nullIdeal_max ev_all ev_ex rm)

namespace ProductTheory

noncomputable section

/-- An ultraproduct of algebraically closed fields of unbounded characteristic. -/
structure Lim where
  p : ℕ → ℕ
  [prime : ∀ n, Fact (p n).Prime]
  U : Ultrafilter ℕ
  tendsto : Tendsto p U atTop
  K : Type
  [field : Field K]
  [cz : CharZero K]
  [ac : IsAlgClosed K]
  π : (∀ n, AlgebraicClosure (ZMod (p n))) →+* K
  up : IsUltraproduct U π

attribute [instance] Lim.prime Lim.field Lim.cz Lim.ac

theorem isAlgClosed_of_up {k : ℕ → Type} [∀ n, Field (k n)] [∀ n, IsAlgClosed (k n)]
    {K : Type} [Field K] {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} (h : IsUltraproduct U π) :
    IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun f hf hirr => ?_
  obtain ⟨g, hg, -, hgm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts f).2 fun n => h.1 _) hf
  have hroot : ∀ n, ∃ x : k n, g.eval₂ (Pi.evalRingHom k n) x = 0 := fun n => by
    have hmon := hgm.map (Pi.evalRingHom k n)
    have hdeg : (g.map (Pi.evalRingHom k n)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hgm.natDegree_map, ← hgm.natDegree_map π, hg]
      exact_mod_cast hirr.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨x, by rwa [← Polynomial.eval_map]⟩
  choose x hx using hroot
  refine ⟨π x, ?_⟩
  have : g.eval x = 0 := funext fun n => by
    have := Polynomial.eval₂_at_apply (p := g) (Pi.evalRingHom k n) x
    exact this.symm.trans (hx n)
  rw [← hg, Polynomial.eval_map, Polynomial.eval₂_at_apply, this, map_zero]

/-- Compactness: if every sequence of primes tending to infinity eventually satisfies `P`,
then `P` holds for all large primes. -/
theorem large_of_lim {P : ℕ → ℕ → Prop}
    (h : ∀ W : Lim, ∀ᶠ n in (W.U : Filter ℕ), P n (W.p n)) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → P p₀ p := by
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
  let k : ℕ → Type := fun n => AlgebraicClosure (ZMod (p n))
  have := nullIdeal_max (k := k) U
  let K := (∀ n, k n) ⧸ nullIdeal k U
  let : Field K := Ideal.Quotient.field _
  let π : (∀ n, k n) →+* K := Ideal.Quotient.mk _
  have hup : IsUltraproduct U π := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have : CharZero K := charZero_of_inj_zero fun m hm => by
    rw [← map_natCast π m, hup.2] at hm
    by_contra hne
    obtain ⟨j, h1, h2⟩ := (hm.and (ht.eventually_gt_atTop m)).exists
    have h3 : (m : k j) = 0 := by simpa using h1
    have h4 := (CharP.cast_eq_zero_iff (k j) (p j) m).1 h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)
  have := isAlgClosed_of_up hup
  obtain ⟨n, hn⟩ := (h ⟨p, U, ht, K, π, hup⟩).exists
  exact hP n hn

namespace Lim
variable (W : Lim)

abbrev k (n : ℕ) : Type := AlgebraicClosure (ZMod (W.p n))
abbrev Ev (P : ℕ → Prop) : Prop := ∀ᶠ n in (W.U : Filter ℕ), P n

variable {W}

theorem eq_iff {a b : ∀ n, W.k n} : W.π a = W.π b ↔ W.Ev fun n => a n = b n := pi_eq W.up a b
theorem zero_iff {a : ∀ n, W.k n} : W.π a = 0 ↔ W.Ev fun n => a n = 0 := W.up.2 a
theorem ne_zero_iff {a : ∀ n, W.k n} : W.π a ≠ 0 ↔ W.Ev fun n => a n ≠ 0 := by
  rw [Ne, zero_iff, ← Ultrafilter.eventually_not]

theorem π_sum {ι : Type*} (s : Finset ι) (f : ι → ∀ n, W.k n) :
    W.π (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.π (f i) := by
  rw [← map_sum]; congr 1; ext n; simp

theorem π_inv (a : ∀ n, W.k n) : W.π (fun n => (a n)⁻¹) = (W.π a)⁻¹ := by
  by_cases h : W.π a = 0
  · rw [h, _root_.inv_zero, zero_iff]
    exact (zero_iff.1 h).mono fun n hn => by simp [hn]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one W.π, eq_iff]
    exact (ne_zero_iff.1 h).mono fun n hn => by simp [hn]

theorem π_rat (x : ℚ) :
    W.π (fun n => algebraMap (ZMod (W.p n)) (W.k n) (SuperApproximation.ratMod (W.p n) x)) = x := by
  unfold SuperApproximation.ratMod
  simp only [map_mul, map_intCast, map_inv₀, map_natCast]
  have : W.π (fun n => (x.num : W.k n) * (x.den : W.k n)⁻¹) =
      W.π (fun n => (x.num : W.k n)) * W.π (fun n => (x.den : W.k n)⁻¹) := map_mul W.π _ _
  rw [this, π_inv, show W.π (fun n => (x.num : W.k n)) = x.num from map_intCast W.π _,
    show W.π (fun n => (x.den : W.k n)) = x.den from map_natCast W.π _, ← div_eq_mul_inv,
    Rat.cast_def]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (W ι) in
/-- The limit of a sequence of matrices. -/
def m : (∀ n, Mat ι (W.k n)) →+* Mat ι W.K :=
  W.π.mapMatrix.comp (Matrix.piRingEquiv (ι := ℕ) (n := ι) (β := W.k)).symm.toRingHom

theorem m_apply (a : ∀ n, Mat ι (W.k n)) (i j : ι) : W.m ι a i j = W.π fun n => a n i j := rfl

theorem m_surj (x : Mat ι W.K) : ∃ a, W.m ι a = x := by
  obtain ⟨a, h⟩ := ultralimitVec_surjective W.up (co x)
  exact ⟨fun n => ofCo (a n), congrArg ofCo h.symm⟩

theorem m_eq {a b : ∀ n, Mat ι (W.k n)} : W.m ι a = W.m ι b ↔ W.Ev fun n => a n = b n := by
  simp only [← Matrix.ext_iff, m_apply, eq_iff, Ev, eventually_all]

theorem m_zero {a : ∀ n, Mat ι (W.k n)} : W.m ι a = 0 ↔ W.Ev fun n => a n = 0 := by
  rw [← map_zero (W.m ι), m_eq]; rfl

theorem m_one {a : ∀ n, Mat ι (W.k n)} : W.m ι a = 1 ↔ W.Ev fun n => a n = 1 := by
  rw [← map_one (W.m ι), m_eq]; rfl

@[simp] theorem m_add (a b : ∀ n, Mat ι (W.k n)) : W.m ι (fun n => a n + b n) = W.m ι a + W.m ι b :=
  map_add _ a b
@[simp] theorem m_sub (a b : ∀ n, Mat ι (W.k n)) : W.m ι (fun n => a n - b n) = W.m ι a - W.m ι b :=
  map_sub _ a b
@[simp] theorem m_mul (a b : ∀ n, Mat ι (W.k n)) : W.m ι (fun n => a n * b n) = W.m ι a * W.m ι b :=
  map_mul _ a b
@[simp] theorem m_one' : W.m ι (fun _ => 1) = 1 := map_one _
@[simp] theorem m_zero' : W.m ι (fun _ => 0) = 0 := map_zero _
@[simp] theorem m_smul (c : ∀ n, W.k n) (a : ∀ n, Mat ι (W.k n)) :
    W.m ι (fun n => c n • a n) = W.π c • W.m ι a := Matrix.ext fun _ _ => map_mul W.π _ _

theorem m_sum {κ : Type*} (s : Finset κ) (f : κ → ∀ n, Mat ι (W.k n)) :
    W.m ι (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, W.m ι (f i) := by
  rw [← map_sum]; congr 1; funext n; exact (Finset.sum_apply n s f).symm

variable (W) in
/-- The `n`-th reduction of a rational matrix. -/
def red {D : ℕ} (n : ℕ) (x : Shared.QMat D) : Mat (Fin D) (W.k n) :=
  (Shared.redM (W.p n) x).map (algebraMap (ZMod (W.p n)) (W.k n))

theorem m_red {D : ℕ} (x : Shared.QMat D) : W.m (Fin D) (fun n => W.red n x) = rm W.K x :=
  Matrix.ext fun i j => π_rat (x i j)

theorem π_gram (r : ℕ) (a : ∀ n, Mat ι (W.k n)) :
    W.π (fun n => gram r (a n)) = gram r (W.m ι a) := by
  let b : Mat ι (∀ n, W.k n) := Matrix.of fun i j n => a n i j
  change _ = gram r (b.map W.π)
  rw [← map_gram]
  congr 1
  exact funext fun n => (map_gram (Pi.evalRingHom W.k n) r b).symm

/-- A linear map of matrices in the limit comes from linear maps in the factors. -/
theorem lift_lin (L : Mat ι W.K →ₗ[W.K] Mat ι W.K) :
    ∃ l : ∀ n, Mat ι (W.k n) → Mat ι (W.k n), ∀ a, W.m ι (fun n => l n (a n)) = L (W.m ι a) := by
  choose b hb using fun ij : ι × ι => m_surj (L (Matrix.single ij.1 ij.2 1))
  refine ⟨fun n x => ∑ ij : ι × ι, x ij.1 ij.2 • b ij n, fun a => ?_⟩
  rw [m_sum]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (W.m ι a)]
  simp only [map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [m_smul, hb, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]; rfl

theorem lift_poly (P : MP ι W.K) :
    ∃ f : ∀ n, Mat ι (W.k n) → W.k n, ∀ a, ev (W.m ι a) P = W.π fun n => f n (a n) := by
  obtain ⟨f, hf⟩ := lift W.up P
  exact ⟨fun n x => f n (co x), fun a => hf fun n => co (a n)⟩

/-- Closures are cut out by finitely many equations. -/
theorem _root_.ProductTheory.exists_finset_mcl {K : Type} [Field K] (S : Set (Mat ι K)) :
    ∃ T : Finset (MP ι K), ∀ g, g ∈ mcl S ↔ ∀ P ∈ T, ev g P = 0 := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (Geo'.VanishingIdealOfSet (cs S)))
  have hmem : ∀ P, P ∈ Ideal.span (T : Set (MP ι K)) ↔ MVan S P := fun P => by
    rw [Ideal.span, hT, ← mvan_iff]; rfl
  refine ⟨T, fun g => ⟨fun h P hP => h P ((hmem P).1 (Ideal.subset_span hP)), fun h P hP => ?_⟩⟩
  exact (Ideal.span_le (I := RingHom.ker (ev g))).2 (fun Q hQ => h Q hQ) ((hmem P).2 hP)

/-- The closure of a set in the limit is internal. -/
theorem lift_mcl (S : Set (Mat ι W.K)) :
    ∃ z : ∀ n, Set (Mat ι (W.k n)), ∀ a, W.m ι a ∈ mcl S ↔ W.Ev fun n => a n ∈ z n := by
  obtain ⟨T, hT⟩ := exists_finset_mcl S
  obtain ⟨z, hz⟩ := zeros_int W.up T
  exact ⟨fun n => co ⁻¹' z n, fun a => (hT _).trans (hz fun n => co (a n))⟩

end Lim

/-! ### Representations of sequences of finite groups -/

/-- A faithful representation of a sequence of finite groups. -/
structure Rep (W : Lim) (ι : Type) [Fintype ι] [DecidableEq ι] where
  G : ℕ → Type
  [grp : ∀ n, Group (G n)]
  [fin : ∀ n, Fintype (G n)]
  ρ : ∀ n, G n →* Mat ι (W.k n)
  inj : ∀ n, Function.Injective (ρ n)

attribute [instance] Rep.grp Rep.fin

namespace Rep
variable {W : Lim} {ι : Type} [Fintype ι] [DecidableEq ι] (R : Rep W ι)

/-- The limit representation. -/
def σ : (∀ n, R.G n) →* Mat ι W.K := (W.m ι).toMonoidHom.comp
  { toFun := fun a n => R.ρ n (a n), map_one' := funext fun n => map_one _,
    map_mul' := fun a b => funext fun n => map_mul _ _ _ }

theorem σ_apply (a : ∀ n, R.G n) : R.σ a = W.m ι fun n => R.ρ n (a n) := rfl

theorem σ_eq {a b : ∀ n, R.G n} : R.σ a = R.σ b ↔ W.Ev fun n => a n = b n := by
  simp only [σ_apply, Lim.m_eq, (R.inj _).eq_iff]

/-- The coordinates of a sequence of subsets. -/
def C (S : ∀ n, Set (R.G n)) : ∀ n, Set (ι × ι → W.k n) := fun n => (fun g => co (R.ρ n g)) '' S n

/-- The limit of a sequence of subsets. -/
def S (S : ∀ n, Set (R.G n)) : Set (Mat ι W.K) := co ⁻¹' st W.U W.π (R.C S)

theorem cs_S (S : ∀ n, Set (R.G n)) : cs (R.S S) = st W.U W.π (R.C S) := rfl

theorem co_inj' (n : ℕ) : Function.Injective fun g => co (R.ρ n g) := co_inj.comp (R.inj n)

theorem ncard_C (S : ∀ n, Set (R.G n)) (n : ℕ) : (R.C S n).ncard = (S n).ncard :=
  Set.ncard_image_of_injective _ (R.co_inj' n)

theorem finite_C (S : ∀ n, Set (R.G n)) (n : ℕ) : (R.C S n).Finite := (Set.toFinite _).image _

theorem mem_C {S : ∀ n, Set (R.G n)} {n : ℕ} {g : R.G n} : co (R.ρ n g) ∈ R.C S n ↔ g ∈ S n :=
  (R.co_inj' n).mem_set_image

theorem mem_S {S : ∀ n, Set (R.G n)} {a : ∀ n, R.G n} :
    R.σ a ∈ R.S S ↔ W.Ev fun n => a n ∈ S n := by
  change lv W.π (fun n => co (R.ρ n (a n))) ∈ st W.U W.π (R.C S) ↔ _
  rw [mem_st W.up]
  simp only [Lim.Ev, R.mem_C]

theorem exists_of_mem_S {S : ∀ n, Set (R.G n)} {x : Mat ι W.K} (hx : x ∈ R.S S) :
    ∃ a, R.σ a = x ∧ W.Ev fun n => a n ∈ S n := by
  obtain ⟨b, hb, e⟩ := hx
  have : ∀ n, ∃ g, b n ∈ R.C S n → g ∈ S n ∧ co (R.ρ n g) = b n := fun n => by
    by_cases h : b n ∈ R.C S n
    · obtain ⟨g, hg⟩ := h; exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose a ha using this
  refine ⟨a, co_inj ?_, hb.mono fun n h => (ha n h).1⟩
  change lv W.π _ = co x
  rw [e]
  exact (ultralimitVec_eq_iff W.up _ _).2 (hb.mono fun n h => (ha n h).2)

theorem S_mono {S T : ∀ n, Set (R.G n)} (h : ∀ n, S n ⊆ T n) : R.S S ⊆ R.S T :=
  fun _ hx => st_mono (fun n => Set.image_mono (h n)) hx

theorem S_mono' {S T : ∀ n, Set (R.G n)} (h : W.Ev fun n => S n ⊆ T n) : R.S S ⊆ R.S T :=
  fun _ hx => let ⟨a, e, ha⟩ := R.exists_of_mem_S hx
    e ▸ R.mem_S.2 ((h.and ha).mono fun _ x => x.1 x.2)

theorem ev_sub {S T : ∀ n, Set (R.G n)} (h : R.S S ⊆ R.S T) : W.Ev fun n => S n ⊆ T n :=
  ev_all fun a => Ultrafilter.eventually_imp.2 fun ha => R.mem_S.1 (h (R.mem_S.2 ha))

/-- Every internal subset of `S` comes from subsets of the groups. -/
theorem exists_C {S : ∀ n, Set (R.G n)} {T : ∀ n, Set (ι × ι → W.k n)}
    (h : ∀ n, T n ⊆ R.C S n) : ∃ T' : ∀ n, Set (R.G n), (∀ n, T' n ⊆ S n) ∧ R.C T' = T :=
  ⟨fun n => (fun g => co (R.ρ n g)) ⁻¹' T n, fun n g hg => R.mem_C.1 (h n hg),
    funext fun n => Set.image_preimage_eq_of_subset ((h n).trans (Set.image_subset_range _ _))⟩

/-- The limit group. -/
def Γ : Set (Mat ι W.K) := R.S fun _ => Set.univ

theorem σ_mem (a : ∀ n, R.G n) : R.σ a ∈ R.Γ := R.mem_S.2 (Eventually.of_forall fun _ => trivial)

theorem S_sub (S : ∀ n, Set (R.G n)) : R.S S ⊆ R.Γ := R.S_mono fun _ => Set.subset_univ _

theorem mgrp : MGrp R.Γ where
  one := map_one R.σ ▸ R.σ_mem 1
  mul := fun _ ha _ hb => by
    obtain ⟨a, rfl, -⟩ := R.exists_of_mem_S ha
    obtain ⟨b, rfl, -⟩ := R.exists_of_mem_S hb
    exact map_mul R.σ a b ▸ R.σ_mem _
  inv := fun _ ha => by
    obtain ⟨a, rfl, -⟩ := R.exists_of_mem_S ha
    exact ⟨_, R.σ_mem a⁻¹, by rw [← map_mul, mul_inv_cancel, map_one]⟩

theorem mem_Γ {x : Mat ι W.K} : x ∈ R.Γ ↔ ∃ a, R.σ a = x :=
  ⟨fun h => let ⟨a, e, _⟩ := R.exists_of_mem_S h; ⟨a, e⟩, fun ⟨a, e⟩ => e ▸ R.σ_mem a⟩

/-- The bound `Bd` read on subsets of the groups. -/
theorem bd_apply {N : ℕ → ℝ} {A T : ∀ n, Set (R.G n)} {d : ℕ} {α : ℝ}
    (h : Bd W.U W.π N (R.C A) d α) (hT : ∀ n, T n ⊆ A n) (hd : MDim (R.S T) d) :
    Le W.U N (fun n => (T n).ncard) α := by
  simpa only [R.ncard_C] using h (R.C T) (fun n => Set.image_mono (hT n)) hd

/-- Escape in the limit gives escape for the Larsen-Pink inequality. -/
theorem lesc {A : ℕ → ∀ n, Set (R.G n)} {D : ℕ}
    (h : ∀ (j b : ℕ) (T : ∀ n, Set (R.G n)), (∀ n, T n ⊆ A j n) → MIrr (R.S T) →
      ¬ MDim (R.S T) b → MDim (R.S T) (b + 1) → 0 < b → b < D →
      ∃ (j' : ℕ) (c : ∀ n, R.G n), (∀ n, ∀ x ∈ T n, ∀ y ∈ T n, x * c n * y ∈ A j' n) ∧
        ¬ MDim (prod3 (R.S T) (R.σ c)) (b + 1)) :
    LEsc W.U W.π (fun j => R.C (A j)) D := by
  classical
  intro j b T0 hT0 hI hn hd hb hb'
  obtain ⟨T, hT, rfl⟩ := R.exists_C hT0
  obtain ⟨j', c, hc, hdim⟩ := h j b T hT hI hn hd hb hb'
  let f : ∀ n, ((ι × ι) ⊕ (ι × ι) → W.k n) → ι × ι → W.k n := fun n w => co (lf w * R.ρ n (c n) * rt w)
  have hf : ∀ n (x y : R.G n) (w : (ι × ι) ⊕ (ι × ι) → W.k n), w ∘ Sum.inl = co (R.ρ n x) →
      w ∘ Sum.inr = co (R.ρ n y) → f n w = co (R.ρ n (x * c n * y)) := fun n x y w e1 e2 => by
    simp only [f, lf, rt, e1, e2, ofCo_co, map_mul]
  refine ⟨j', tri (R.σ c), f, ⟨fun a => ?_, fun n w hw => ?_, fun n w hw v hv e e1 => ?_⟩, ?_⟩
  · rw [pmap_tri]
    change _ = co (W.m ι fun n => lf (a n) * R.ρ n (c n) * rt (a n))
    rw [Lim.m_mul, Lim.m_mul]; rfl
  · obtain ⟨⟨x, hx, e1⟩, y, hy, e2⟩ := hw
    exact ⟨_, hc n x hx y hy, (hf n x y w e1.symm e2.symm).symm⟩
  · obtain ⟨⟨x, hx, f1⟩, y, hy, f2⟩ := hw
    obtain ⟨⟨x', hx', g1⟩, y', hy', g2⟩ := hv
    rw [hf n x y w f1.symm f2.symm, hf n x' y' v g1.symm g2.symm] at e
    obtain rfl := R.co_inj' n (f1.trans (e1.trans g1.symm))
    obtain rfl := mul_left_cancel (R.co_inj' n e)
    rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr v, e1, ← f2, ← g2]
  · rwa [← cs_S, ← cs_prod3]

end Rep

end

end ProductTheory
