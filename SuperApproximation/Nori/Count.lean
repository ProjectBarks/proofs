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

public import SuperApproximation.Nori.Ultraproduct

/-!
# Counting points of internal sets

An internal set whose limit has dimension at most `d` has `O(p ^ d)` points; the image of a
polynomial map on `d`-space whose image has dimension `d` has `≫ p ^ d` points.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Filter Finset MvPolynomial
open Shared.Dim Shared.Dim.LP

noncomputable section

/-- A map given by polynomials. -/
def IsPoly {K σ τ : Type} [Field K] (F : (σ → K) → τ → K) : Prop :=
  ∃ φ : τ → MvPolynomial σ K, pmap φ = F

theorem IsPoly.lin {K σ τ : Type} [Field K] [Fintype σ] (L : (σ → K) →ₗ[K] (τ → K)) :
    IsPoly (L : (σ → K) → τ → K) := Geo'.lin_pmap L

theorem IsPoly.comp {K σ τ ρ : Type} [Field K] {F : (σ → K) → τ → K} {G : (τ → K) → ρ → K}
    (hG : IsPoly G) (hF : IsPoly F) : IsPoly fun x => G (F x) := by
  obtain ⟨φ, rfl⟩ := hF; obtain ⟨ψ, rfl⟩ := hG
  exact ⟨fun j => aeval φ (ψ j), funext fun x => funext fun j => (Geo'.ev_pmap x φ (ψ j)).symm⟩

theorem IsPoly.dimLt {K σ τ : Type} [Field K] {F : (σ → K) → τ → K} (hF : IsPoly F)
    {S : Set (σ → K)} {d : ℕ} (h : DimLt S d) : DimLt (F '' S) d := by
  obtain ⟨φ, rfl⟩ := hF; exact Geo'.image_dim φ h

namespace UP
variable {W : UP} {σ τ : Type}

variable (W) in
/-- `a n = O(p n ^ d)`. -/
def Bnd (a : ℕ → ℕ) (d : ℕ) : Prop := ∃ C : ℕ, W.Ev fun n => a n ≤ C * W.p n ^ d

variable {a b : ℕ → ℕ} {d e : ℕ}

theorem Bnd.of_le (h : W.Bnd b d) (hab : W.Ev fun n => a n ≤ b n) : W.Bnd a d :=
  let ⟨C, hC⟩ := h; ⟨C, (hC.and hab).mono fun _ x => x.2.trans x.1⟩

theorem Bnd.mono (h : W.Bnd a d) (hde : d ≤ e) : W.Bnd a e :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.mono fun n x => x.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (W.prime n).out.pos hde))⟩

theorem Bnd.const (C : ℕ) : W.Bnd (fun _ => C) d :=
  ⟨C, Eventually.of_forall fun n => Nat.le_mul_of_pos_right _ (pow_pos (W.prime n).out.pos _)⟩

theorem Bnd.add (h : W.Bnd a d) (h' : W.Bnd b d) : W.Bnd (fun n => a n + b n) d :=
  let ⟨C, hC⟩ := h; let ⟨C', hC'⟩ := h'
  ⟨C + C', (hC.and hC').mono fun _ x => by rw [add_mul]; exact Nat.add_le_add x.1 x.2⟩

theorem Bnd.mul (h : W.Bnd a d) (h' : W.Bnd b e) : W.Bnd (fun n => a n * b n) (d + e) :=
  let ⟨C, hC⟩ := h; let ⟨C', hC'⟩ := h'
  ⟨C * C', (hC.and hC').mono fun n x => by
    calc a n * b n ≤ C * W.p n ^ d * (C' * W.p n ^ e) := Nat.mul_le_mul x.1 x.2
      _ = _ := by ring⟩

theorem Bnd.sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ) (h : ∀ i ∈ s, W.Bnd (f i) d) :
    W.Bnd (fun n => ∑ i ∈ s, f i n) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bnd.const (W := W) (d := d) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- An `O(p ^ d)` quantity is eventually less than any fixed fraction of `p ^ (d + 1)`. -/
theorem Bnd.lt (h : W.Bnd a d) (k : ℕ) : W.Ev fun n => k * a n < W.p n ^ (d + 1) := by
  obtain ⟨C, hC⟩ := h
  filter_upwards [hC, W.ev_gt (k * C)] with n h1 h2
  calc k * a n ≤ k * (C * W.p n ^ d) := Nat.mul_le_mul_left _ h1
    _ = k * C * W.p n ^ d := by ring
    _ < W.p n * W.p n ^ d := Nat.mul_lt_mul_of_pos_right h2 (pow_pos (W.prime n).out.pos _)
    _ = _ := by ring

theorem bd_card [Fintype σ] (A : ∀ n, Set (σ → W.F n)) :
    W.Bnd (fun n => (A n).ncard) (Fintype.card σ) :=
  ⟨1, Eventually.of_forall fun n => by
    refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
    simp [Set.ncard_univ, Nat.card_fun]⟩

theorem bd_finite [Fintype σ] {A : ∀ n, Set (σ → W.F n)} (hf : (W.S A).Finite) :
    W.Bnd (fun n => (A n).ncard) 0 := by
  choose a ha using fun y : σ → W.K => v_surj y
  have hs : W.Ev fun n => A n ⊆ (fun y => a y n) '' W.S A :=
    ev_sub fun y hy => ⟨a y, Eventually.of_forall fun n => ⟨y, hy, rfl⟩, (ha y).symm⟩
  exact (Bnd.const (W.S A).ncard).of_le (hs.mono fun n hn =>
    (Set.ncard_le_ncard hn).trans (Set.ncard_image_le hf))

theorem bd_empty [Fintype σ] {A : ∀ n, Set (σ → W.F n)} (hf : W.S A = ∅) :
    W.Bnd (fun n => (A n).ncard) d :=
  (bd_finite (hf ▸ Set.finite_empty)).mono (Nat.zero_le _)

/-- Reduction to irreducible limits. -/
theorem bd_of_irr [Fintype σ] (A : ∀ n, Set (σ → W.F n))
    (H : ∀ X : ∀ n, Set (σ → W.F n), (∀ n, X n ⊆ A n) → Irr (W.S X) →
      W.Bnd (fun n => (X n).ncard) d) : W.Bnd (fun n => (A n).ncard) d := by
  obtain ⟨r, T, h1, h2⟩ := W.geo.comp (W.S A)
  choose z hz using fun i => zeros_int W.up (T i)
  have e : ∀ i, W.S (fun n => A n ∩ z i n) = {s ∈ W.S A | ∀ P ∈ T i, eval s P = 0} := by
    intro i
    ext y
    obtain ⟨a, rfl⟩ := v_surj y
    simp only [mem_S, Set.mem_inter_iff, Ev, eventually_and, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => (hz i a).symm
  have hs : W.Ev fun n => A n ⊆ ⋃ i, A n ∩ z i n := by
    apply ev_sub
    intro y hy
    obtain ⟨i, hi⟩ := h1 y hy
    have : y ∈ W.S (fun n => A n ∩ z i n) := by rw [e]; exact ⟨hy, hi⟩
    exact S_mono (B := fun n => ⋃ i, A n ∩ z i n)
      (fun n => Set.subset_iUnion (fun i => A n ∩ z i n) i) this
  refine (Bnd.sum Finset.univ (fun i n => (A n ∩ z i n).ncard) fun i _ =>
    H _ (fun n => Set.inter_subset_left) (by rw [e]; exact h2 i)).of_le ?_
  exact hs.mono fun n hn => (Set.ncard_le_ncard hn).trans (Set.ncard_iUnion_le_of_fintype _)

variable (W) in
/-- `f` lifts the map `F`. -/
def Lifts (F : (σ → W.K) → τ → W.K) (f : ∀ n, (σ → W.F n) → τ → W.F n) : Prop :=
  ∀ a, F (W.v a) = W.v fun n => f n (a n)

theorem exists_lift (φ : τ → MvPolynomial σ W.K) : ∃ f, W.Lifts (pmap φ) f := by
  choose p hp using fun j => lift W.up (φ j)
  exact ⟨fun n x j => p j n x, fun a => funext fun j => hp j a⟩

variable {F : (σ → W.K) → τ → W.K} {f : ∀ n, (σ → W.F n) → τ → W.F n}

theorem Lifts.image [Finite σ] [Finite τ] (hf : W.Lifts F f) (A : ∀ n, Set (σ → W.F n)) :
    W.S (fun n => f n '' A n) = F '' W.S A := by
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := ev_ex (P := fun n a => a ∈ A n ∧ f n a = b n) hb
    exact ⟨W.v a, mem_S.2 (ha.mono fun _ x => x.1), (hf a).trans (v_eq.2 (ha.mono fun _ x => x.2))⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ha.mono fun n x => ⟨a n, x, rfl⟩, hf a⟩

theorem Lifts.fibre [Finite σ] [Finite τ] (hf : W.Lifts F f) (A : ∀ n, Set (σ → W.F n))
    (y : ∀ n, τ → W.F n) :
    W.S (fun n => {w ∈ A n | f n w = y n}) = {w ∈ W.S A | F w = W.v y} := by
  ext x
  obtain ⟨a, rfl⟩ := v_surj x
  simp only [Set.mem_ofPred_eq, mem_S, hf a, v_eq, Ev, eventually_and]

theorem Lifts.bd [Fintype σ] [Fintype τ] (hf : W.Lifts F f) (A : ∀ n, Set (σ → W.F n))
    (h1 : W.Bnd (fun n => (f n '' A n).ncard) d)
    (h2 : ∀ y : ∀ n, τ → W.F n, W.Bnd (fun n => {w ∈ A n | f n w = y n}.ncard) e) :
    W.Bnd (fun n => (A n).ncard) (d + e) := by
  choose y hy using fun n => big_fibre (A n) (Set.toFinite _) (f n)
  exact (h1.mul (h2 y)).of_le (Eventually.of_forall hy)

/-- The generic part of a map with generically finite fibres. -/
theorem generic_part [Fintype σ] [Fintype τ] (φ : τ → MvPolynomial σ W.K)
    (hf : W.Lifts (pmap φ) f) {A : ∀ n, Set (σ → W.F n)} (hi : Irr (W.S A))
    (hd : DimLt (W.S A) (d + 1)) (h0 : ¬ DimLt (pmap φ '' W.S A) d) :
    ∃ z : ∀ n, Set (σ → W.F n), DimLt (W.S fun n => A n ∩ z n) d ∧
      ∀ y : ∀ n, τ → W.F n, W.Bnd (fun n => {w ∈ A n \ z n | f n w = y n}.ncard) 0 := by
  obtain ⟨c, ⟨w0, hw0, hc0⟩, hc⟩ := W.geo.fib (e := 0) φ hi (by simpa using hd) h0
  obtain ⟨z, hz⟩ := zero_int W.up (bind₁ φ c)
  refine ⟨z, ?_, fun y => bd_finite ?_⟩
  · refine W.geo.mono ?_ le_rfl (W.geo.cut (bind₁ φ c) hi hd ⟨w0, hw0, by rwa [eval_comp]⟩)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨fun R hR => hR _ ⟨a, ha.mono fun _ x => x.1, rfl⟩, (hz a).2 (ha.mono fun _ x => x.2)⟩
  · rw [hf.fibre]
    have s2 : W.S (fun n => A n \ z n) ⊆ W.S A := S_mono fun n => Set.sdiff_subset
    by_cases hy : eval (W.v y) c = 0
    · refine Set.finite_empty.subset ?_
      rintro _ ⟨⟨a, ha, rfl⟩, e⟩
      rw [← e, ← eval_comp] at hy
      obtain ⟨n, e1, e2⟩ := (ha.and ((hz a).1 hy)).exists
      exact e1.2 e2
    · exact W.geo.one.1 (W.geo.mono (fun w hw => And.intro (s2 hw.1) hw.2) le_rfl (hc _ hy))

/-- Upper bound. -/
theorem bd_of_dimLt [Fintype σ] (d : ℕ) : ∀ A : ∀ n, Set (σ → W.F n), DimLt (W.S A) (d + 1) →
    W.Bnd (fun n => (A n).ncard) d := by
  induction d with
  | zero => exact fun A h => bd_finite (W.geo.one.1 h)
  | succ d ih =>
    intro A hA
    refine bd_of_irr A fun X hX hi => ?_
    have hd := W.geo.mono (S_mono hX) le_rfl hA
    by_cases hc : DimLt (W.S X) (d + 1)
    · exact (ih X hc).mono (Nat.le_succ _)
    obtain ⟨φ, hφ⟩ : ∃ φ : Fin (d + 1) → MvPolynomial σ W.K, ¬ DimLt (pmap φ '' W.S X) (d + 1) := by
      unfold DimLt at hc
      push Not at hc
      obtain ⟨φ, hφ⟩ := hc
      refine ⟨φ, fun h => ?_⟩
      obtain ⟨Q, hQ, H⟩ := h MvPolynomial.X
      obtain ⟨s, hs, h⟩ := hφ Q hQ
      exact h (by simpa [Shared.Dim.pmap] using H _ ⟨s, hs, rfl⟩)
    obtain ⟨f, hf⟩ := exists_lift φ
    obtain ⟨z, hz, hfib⟩ := generic_part φ hf hi hd hφ
    have h1 := (ih _ hz).mono (Nat.le_succ _)
    have h2 := hf.bd (fun n => X n \ z n)       (by simpa using bd_card (W := W) (fun n => f n '' (X n \ z n))) hfib
    exact (h1.add h2).of_le (Eventually.of_forall fun n =>
      (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _).ge)

theorem S_univ : W.S (fun n => (Set.univ : Set (σ → W.F n))) = Set.univ :=
  Set.eq_univ_of_forall fun y => let ⟨a, h⟩ := v_surj y; ⟨a, Eventually.of_forall fun _ => trivial, h.symm⟩

/-- Lower bound. -/
theorem ge_of_image [Fintype τ] {d : ℕ} {g : ∀ n, (Fin d → W.F n) → τ → W.F n}
    {G : (Fin d → W.K) → τ → W.K} (hg : W.Lifts G g) (hG : IsPoly G)
    (h0 : ¬ DimLt (Set.range G) d) :
    ∃ C : ℕ, W.Ev fun n => W.p n ^ d ≤ C * (Set.range (g n)).ncard := by
  obtain ⟨φ, rfl⟩ := hG
  have hu := W.geo.univ (Fin d)
  rw [Fintype.card_fin] at hu
  obtain ⟨z, hz, hfib⟩ := generic_part (d := d) φ hg (A := fun _ => Set.univ)
    (by rw [S_univ]; exact hu.2) (by rw [S_univ]; exact hu.1)
    (by rw [S_univ, Set.image_univ]; exact h0)
  choose y hy using fun n => big_fibre (Set.univ \ z n) (Set.toFinite _) (g n)
  obtain ⟨C, hC⟩ := hfib y
  have hcard : ∀ n, (Set.univ : Set (Fin d → W.F n)).ncard = W.p n ^ d := fun n => by
    simp [Set.ncard_univ, Nat.card_fun]
  have hsum : ∀ n, (Set.univ ∩ z n).ncard + (Set.univ \ z n).ncard = W.p n ^ d := fun n => by
    rw [← hcard]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
  have hbad : W.Ev fun n => 2 * (Set.univ ∩ z n).ncard ≤ W.p n ^ d := by
    rcases d with _ | d
    · have := ev_sub (B := fun _ => ∅) (A := fun n => Set.univ ∩ z n)
        (by rw [W.geo.zero.1 hz]; exact Set.empty_subset _)
      exact this.mono fun n h => by rw [Set.subset_empty_iff.1 h]; simp
    · exact ((bd_of_dimLt d _ hz).lt 2).mono fun _ h => h.le
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hbad] with n h1 h2
  simp only [pow_zero, mul_one] at h1
  have h3 : (g n '' (Set.univ \ z n)).ncard ≤ (Set.range (g n)).ncard :=
    Set.ncard_le_ncard (Set.image_subset_range _ _)
  have h4 := (hy n).trans (Nat.mul_le_mul h3 h1)
  have := hsum n
  calc W.p n ^ d ≤ 2 * (Set.univ \ z n).ncard := by omega
    _ ≤ 2 * ((Set.range (g n)).ncard * C) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

theorem bd_mat {D : ℕ} {A : ∀ n, Set (Mat D (W.F n))} (h : DimLt (fl '' W.SM A) (d + 1)) :
    W.Bnd (fun n => (A n).ncard) d := by
  rw [← S_fl] at h
  simpa only [Set.ncard_image_of_injective _ fl_inj] using bd_of_dimLt d _ h

end UP

end

end StrongApprox
