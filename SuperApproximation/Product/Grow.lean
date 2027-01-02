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

public import SuperApproximation.Product.LarsenPink
public import SuperApproximation.Product.Torus

/-!
# Growth in an absolutely simple factor

The argument of Breuillard, Green and Tao: a torus containing one regular element of `X²`
contains about `|X| ^ (r / d)` of them; this property spreads to all conjugates of the torus;
counting the conjugates shows that `|G| ≤ |X| ^ (1 + o(1))`.
-/

@[expose] public section

set_option linter.all false

open Matrix Module Filter Shared.Dim Shared.Dim.LP
open StrongApprox (ev_all ev_ex)
open Shared (LieModel ball)

namespace ProductTheory

noncomputable section

/-! ### Exponents -/

section Exp
variable {U : Ultrafilter ℕ} {N : ℕ → ℝ} {a b c : ℕ → ℕ} {α β γ : ℝ}

theorem not_le_self (hN : Tendsto N U atTop) (h : Le U N a α) (hα : α < 1)
    (ha : ∀ᶠ n in (U : Filter ℕ), N n ≤ a n) : False := by
  obtain ⟨n, h1, h2, h3⟩ := ((h ((1 - α) / 2) (by linarith)).and
    (ha.and (hN.eventually_gt_atTop 1))).exists
  have : N n ^ (α + (1 - α) / 2) < N n ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt h3 (by linarith)
  rw [Real.rpow_one] at this
  linarith

/-- If `N ≤ a (b + c)` then `b` is large. -/
theorem ge_of_mul (hN : Tendsto N U atTop) (ha : Le U N a α) (hc : Le U N c γ) (hγ : γ < 1 - α)
    (h : ∀ᶠ n in (U : Filter ℕ), N n ≤ a n * (b n + c n)) : Ge U N b (1 - α) := by
  intro ε hε
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  set η := min ε (1 - α - γ) with hηdef
  have hη : 0 < η := lt_min hε (by linarith)
  have h1 : η ≤ ε := min_le_left _ _
  have h2 : η ≤ 1 - α - γ := min_le_right _ _
  have hb : Le U N b (1 - α - η) := fun δ hδ => by
    filter_upwards [hcon, hN.eventually_ge_atTop 1] with n h3 h4
    exact (not_le.1 h3).le.trans (Real.rpow_le_rpow_of_exponent_le h4 (by linarith))
  have := ha.mul hN (hb.add hN (hc.mono hN (by linarith)))
  exact not_le_self hN this (by linarith) (h.mono fun n h => by exact_mod_cast h)

theorem compare_aux {β ε x y : ℝ} (hβ : β < 1) (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1 - β - (1 - β) * min ε 1 / 4) * y ≤ (1 - β + 2 * ((1 - β) * min ε 1 / 4)) * x) :
    y ≤ (1 + ε) * x := by
  set δ := min ε 1 with hδdef
  have hδ : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  set s := 1 - β with hs
  have hs0 : 0 < s := by linarith
  set η := s * δ / 4 with hη
  have hη0 : 0 < η := by positivity
  have hη4 : 4 * η = s * δ := by rw [hη]; ring
  have hpos : 0 < s - η := by nlinarith
  have h3 : s + 2 * η ≤ (s - η) * (1 + ε) := by nlinarith
  refine le_of_mul_le_mul_left ?_ hpos
  calc (s - η) * y ≤ (s + 2 * η) * x := h
    _ ≤ (s - η) * (1 + ε) * x := mul_le_mul_of_nonneg_right h3 hx
    _ = (s - η) * ((1 + ε) * x) := by ring

/-- Comparing two scales. -/
theorem le_of_compare {G : ℕ → ℕ} (hN : Tendsto N U atTop)
    (hG : Tendsto (fun n => (G n : ℝ)) U atTop) (hβ : β < 1) (hb : Ge U N b β) (ha : Le U N a 1)
    (hc : Le U (fun n => (G n : ℝ)) c β) (h : ∀ᶠ n in (U : Filter ℕ), G n * b n ≤ a n * c n) :
    Le U N G 1 := by
  intro ε hε
  have hη : 0 < (1 - β) * min ε 1 / 4 := by
    have : 0 < 1 - β := by linarith
    have : 0 < min ε 1 := lt_min hε one_pos
    positivity
  set η := (1 - β) * min ε 1 / 4 with hηdef
  filter_upwards [hb η hη, ha η hη, hc η hη, h, hN.eventually_gt_atTop 1,
    hG.eventually_gt_atTop 1] with n h1 h2 h3 h4 h5 h6
  have hN0 : 0 < N n := by linarith
  have hG0 : (0 : ℝ) < G n := by linarith
  have h4' : (G n : ℝ) * b n ≤ a n * c n := by exact_mod_cast h4
  have key : (G n : ℝ) * N n ^ (β - η) ≤ N n ^ (1 + η) * (G n : ℝ) ^ (β + η) :=
    ((mul_le_mul_of_nonneg_left h1 hG0.le).trans h4').trans
      (mul_le_mul h2 h3 (by positivity) (by positivity))
  have key' := Real.log_le_log (by positivity) key
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hG0, Real.log_rpow hN0, Real.log_rpow hN0] at key'
  rw [Real.le_rpow_iff_log_le hG0 hN0]
  refine compare_aux hβ hε (Real.log_pos h5).le (Real.log_pos h6).le ?_
  rw [← hηdef]
  linarith

end Exp

/-! ### Counting in a finite group -/

section Count
variable {G : Type} [Group G] [Fintype G]

/-- `g⁻¹ z g` commutes with `t`. -/
def Cm (t g z : G) : Prop := (g⁻¹ * z * g) * t = t * (g⁻¹ * z * g)

theorem cm_mul (t g a z : G) : Cm t (a * g) z ↔ Cm t g (a⁻¹ * z * a) := by
  unfold Cm
  rw [show (a * g)⁻¹ * z * (a * g) = g⁻¹ * (a⁻¹ * z * a) * g by group]

/-- The good elements of `X²` in the conjugate by `g` of the centralizer of `t`. -/
def Zs (X : Set G) (gd : G → Prop) (t g : G) : Set G := {z ∈ ball X 2 | gd z ∧ Cm t g z}

/-- The orbit of `t` under `a⁻¹ X a`. -/
def Os (X : Set G) (k : ℕ) (a t : G) : Set G :=
  {y ∈ ball X (3 + k + 3) | ∃ x ∈ X, (a⁻¹ * x * a) * t * (a⁻¹ * x * a)⁻¹ = y}

/-- The bad elements of `X²` whose conjugate by `a⁻¹` commutes with `t`. -/
def Qs (X : Set G) (gd : G → Prop) (a t : G) : Set G := {w ∈ ball X 2 | ¬ gd w ∧ Cm t a w}

/-- The counting step. -/
theorem count_step {X : Set G} {gd : G → Prop} {k : ℕ} {t0 g a t : G} (ha : a ∈ ball X 1)
    (ht : t ∈ ball X k) (htr : ∀ q, q * t = t * q → Cm t0 g q) :
    X.ncard ≤ (Os X k a t).ncard * ((Zs X gd t0 (a * g)).ncard + (Qs X gd a t).ncard) := by
  let f : G → G := fun x => (a⁻¹ * x * a) * t * (a⁻¹ * x * a)⁻¹
  obtain ⟨y, hy⟩ := big_fibre X (Set.toFinite X) f
  refine hy.trans (Nat.mul_le_mul ?_ ?_)
  · refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨x, hx, rfl⟩
    have hb : a⁻¹ * x * a ∈ ball X 3 := by
      simpa using b_conj (b_inv ha) (b_mem hx)
    exact ⟨b_conj hb ht, x, hx, rfl⟩
  rcases ({w ∈ X | f w = y}).eq_empty_or_nonempty with h0 | ⟨x0, hx0, e0⟩
  · rw [h0]; simp
  refine le_trans ?_ (Set.ncard_union_le _ _)
  refine Set.ncard_le_ncard_of_injOn (fun x => x0⁻¹ * x) (fun x hx => ?_)
    (fun _ _ _ _ e => mul_left_cancel e) (Set.toFinite _)
  have hw : x0⁻¹ * x ∈ ball X 2 := b_mul (b_inv (b_mem hx0)) (b_mem hx.1)
  have hc : Cm t a (x0⁻¹ * x) := by
    have e : f x = f x0 := hx.2.trans e0.symm
    have := congrArg (fun w => (a⁻¹ * x0 * a)⁻¹ * w * (a⁻¹ * x * a)) e
    simp only [f, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this
    unfold Cm
    simpa [mul_assoc] using this
  by_cases hg : gd (x0⁻¹ * x)
  · exact Or.inl ⟨hw, hg, (cm_mul _ _ _ _).2 (htr _ hc)⟩
  · exact Or.inr ⟨hw, hg, hc⟩

/-- Double counting. -/
theorem double_count (Z : G → Set G) (Y : Set G) (hZ : ∀ g, Z g ⊆ Y) :
    ∃ g z, Fintype.card G * (Z g).ncard ≤ Y.ncard * {g | z ∈ Z g}.ncard := by
  classical
  obtain ⟨g, -, hg⟩ := Finset.exists_min_image Finset.univ (fun g => (Z g).ncard)
    Finset.univ_nonempty
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun z => {g | z ∈ Z g}.ncard)
    Finset.univ_nonempty
  refine ⟨g, z, ?_⟩
  have := Finset.card_mul_le_card_mul (s := Finset.univ) (t := Y.toFinset) (fun g z => z ∈ Z g)
    (m := (Z g).ncard) (n := {g | z ∈ Z g}.ncard)
    (fun g' _ => (hg g' (Finset.mem_univ _)).trans ?_)
    fun z' _ => le_trans ?_ (hz z' (Finset.mem_univ _))
  · rwa [Finset.card_univ, ← Set.ncard_eq_toFinset_card'] at this
  · rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun w hw => by simp [Finset.bipartiteAbove, hZ g' hw, hw])
      (Set.toFinite _)
  · rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun w hw => by simpa [Finset.bipartiteBelow] using hw)
      (Set.toFinite _)

end Count

/-! ### The argument -/

namespace Rep
variable {W : Lim} {𝔤 : LieModel} {R : Rep W (Fin 𝔤.D)} {F : Fac 𝔤 W.K}

variable (R F) in
/-- Goodness in the factors. -/
def gd (n : ℕ) (g : R.G n) : Prop := gram (F.n + 1) (R.ρ n g - 1) ≠ 0

theorem good_iff {a : ∀ n, R.G n} : F.Good (R.σ a) ↔ W.Ev fun n => R.gd F n (a n) := by
  rw [Fac.Good, R.σ_apply, ← Lim.m_one' (W := W) (ι := Fin 𝔤.D), ← Lim.m_sub, ← Lim.π_gram,
    Lim.ne_zero_iff]
  rfl

/-- A fixed torus through a good element `t0` of the limit group. -/
structure Base (R : Rep W (Fin 𝔤.D)) (F : Fac 𝔤 W.K) where
  hΓ : F.Dense R.Γ
  C : Frame F
  hn : C.n = F.n
  t0 : ∀ n, R.G n
  ht : R.σ t0 ∈ C.T
  hG : F.Good (R.σ t0)

theorem memG (hΓ : F.Dense R.Γ) (a : ∀ n, R.G n) : R.σ a ∈ F.G := hΓ.sub (R.σ_mem a)

namespace Base
variable (B : Base R F)

/-- `g⁻¹ z g`. -/
abbrev bk (g z : ∀ n, R.G n) : ∀ n, R.G n := fun n => (g n)⁻¹ * z n * g n

theorem bk_mem {g z : ∀ n, R.G n} (h : W.Ev fun n => Cm (B.t0 n) (g n) (z n)) :
    R.σ (bk g z) ∈ B.C.T :=
  (Frame.comm_iff B.hn B.ht B.hG (memG B.hΓ _)).1 (R.comm_iff.2 h)

theorem bk_good (B : Base R F) {g z : ∀ n, R.G n} : F.Good (R.σ (bk g z)) ↔ F.Good (R.σ z) := by
  have hg := memG B.hΓ g
  rw [R.σ_conj' B.hΓ]
  have := Fac.good_conj (Fac.inv_mem hg) (R.σ z)
  rwa [Fac.inv_inv hg] at this

theorem cm_trans {g t q : ∀ n, R.G n} (h1 : W.Ev fun n => Cm (B.t0 n) (g n) (t n))
    (h2 : W.Ev fun n => R.gd F n (t n)) (h3 : W.Ev fun n => q n * t n = t n * q n) :
    W.Ev fun n => Cm (B.t0 n) (g n) (q n) := by
  have hc : R.σ (bk g q) * R.σ (bk g t) = R.σ (bk g t) * R.σ (bk g q) := R.comm_iff.2 (h3.mono
    fun n h => by
      have := congrArg (fun w => (g n)⁻¹ * w * g n) h
      simpa [bk, mul_assoc] using this)
  exact R.comm_iff.1 (Frame.T_comm ((Frame.comm_iff B.hn (B.bk_mem h1)
    (B.bk_good.2 (good_iff.2 h2)) (memG B.hΓ _)).1 hc) B.ht)

theorem ev_trans : W.Ev fun n => ∀ g t q, Cm (B.t0 n) g t → R.gd F n t → q * t = t * q →
    Cm (B.t0 n) g q :=
  ev_all fun g => ev_all fun t => ev_all fun q => Ultrafilter.eventually_imp.2 fun h1 =>
    Ultrafilter.eventually_imp.2 fun h2 => Ultrafilter.eventually_imp.2 fun h3 =>
      B.cm_trans h1 h2 h3

/-- The dimension of a set carried into the torus. -/
theorem mdim_back (B : Base R F) (g : ∀ n, R.G n) {S : ∀ n, Set (R.G n)} {T : Set (Mat (Fin 𝔤.D) W.K)} {d : ℕ}
    (h : ∀ z, (W.Ev fun n => z n ∈ S n) → R.σ (bk g z) ∈ T) (hT : MDim T d) : MDim (R.S S) d := by
  refine Fac.mdim_conj (g := R.σ g) (fun x hx => ?_) hT (memG B.hΓ g)
  obtain ⟨z, rfl, hz⟩ := R.exists_of_mem_S hx
  rw [← R.σ_conj' B.hΓ]
  exact h z hz

end Base

variable {X : ∀ n, Set (R.G n)}

/-- The size of `X`. -/
abbrev sz (X : ∀ n, Set (R.G n)) : ℕ → ℝ := fun n => (X n).ncard

/-- The size of the groups. -/
abbrev gsz (R : Rep W (Fin 𝔤.D)) : ℕ → ℝ := fun n => Fintype.card (R.G n)

namespace Base
variable (B : Base R F) (hX : R.Gens X) (hN : Tendsto (sz X) W.U atTop)
  (hc : ∀ j, Le W.U (sz X) (fun n => (ball (X n) j).ncard) 1)
include hX hN hc

/-- The key step: one good element in a torus gives many in each neighbouring torus. -/
theorem step {g a t : ∀ n, R.G n} {k : ℕ} (ha : W.Ev fun n => a n ∈ ball (X n) 1)
    (ht : W.Ev fun n => t n ∈ ball (X n) k ∧ R.gd F n (t n) ∧ Cm (B.t0 n) (g n) (t n)) :
    Ge W.U (sz X) (fun n => (Zs (X n) (R.gd F n) (B.t0 n) (a n * g n)).ncard)
      (finrank W.K B.C.h / F.d) := by
  have hcard := B.C.card
  have hpos := B.C.pos
  obtain ⟨r, hr⟩ : ∃ r, finrank W.K B.C.h = r + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hd : (F.d : ℝ) = finrank W.K B.C.h + B.C.n := by exact_mod_cast hcard.symm
  have hd0 : (0 : ℝ) < F.d := by exact_mod_cast (show 0 < F.d by omega)
  have h1 : W.Ev fun n => Cm (B.t0 n) (g n) (t n) := ht.mono fun n h => h.2.2
  have h2 : W.Ev fun n => R.gd F n (t n) := ht.mono fun n h => h.2.1
  have hO : Le W.U (sz X) (fun n => (Os (X n) k (a n) (t n)).ncard) (B.C.n / F.d) := by
    refine lp_ball B.hΓ hX hN hc B.C.n (3 + k + 3) _ (fun n y hy => hy.1) ?_
    refine MDim.mono ?_ le_rfl (Frame.mdim_cls B.hn (B.bk_mem h1) (B.bk_good.2 (good_iff.2 h2)))
    intro y hy
    obtain ⟨y, rfl, hy'⟩ := R.exists_of_mem_S hy
    obtain ⟨x, hx⟩ := ev_ex (P := fun n x => ((a n)⁻¹ * x * a n) * t n * ((a n)⁻¹ * x * a n)⁻¹ = y n)
      (hy'.mono fun n h => let ⟨x, _, e⟩ := h.2; ⟨x, e⟩)
    refine ⟨R.σ (bk a x * g), memG B.hΓ _, ?_⟩
    rw [← R.σ_conj B.hΓ, R.σ_eq]
    filter_upwards [hx] with n e
    rw [← e]
    simp only [bk, Pi.mul_apply]
    group
  have hQ : Le W.U (sz X) (fun n => (Qs (X n) (R.gd F n) (a n) (t n)).ncard) (r / F.d) := by
    refine lp_ball B.hΓ hX hN hc r 2 _ (fun n y hy => hy.1) ?_
    rw [← hr]
    refine B.mdim_back (a * g) (T := {g ∈ B.C.T | ¬ F.Good g}) (fun w hw => ⟨B.bk_mem ?_, fun hgood => ?_⟩)
      (Frame.mdim_walls B.hn)
    · have := B.cm_trans (q := bk a w) h1 h2 (hw.mono fun n h => h.2.2)
      exact this.mono fun n h => (cm_mul _ _ _ _).2 h
    · obtain ⟨n, h3, h4⟩ := (hw.and (good_iff.1 (B.bk_good.1 hgood))).exists
      exact h3.2.1 h4
  have e : (finrank W.K B.C.h / F.d : ℝ) = 1 - B.C.n / F.d := by
    rw [eq_sub_iff_add_eq, ← add_div, ← hd, div_self hd0.ne']
  rw [e]
  refine ge_of_mul hN hO hQ ?_ ?_
  · rw [← e, hr]
    exact div_lt_div_of_pos_right (by exact_mod_cast r.lt_succ_self) hd0
  · filter_upwards [ha, ht, B.ev_trans] with n h3 h4 h5
    exact_mod_cast count_step (gd := R.gd F n) h3 h4.1 fun q => h5 _ _ q h4.2.2 h4.2.1

/-- Every conjugate of the torus contains many good elements of `X²`. -/
theorem spread {j : ℕ} (h0 : W.Ev fun n => B.t0 n ∈ ball (X n) j) :
    ∀ ε : ℝ, 0 < ε → W.Ev fun n => ∀ g,
      sz X n ^ ((finrank W.K B.C.h / F.d : ℝ) - ε) ≤ (Zs (X n) (R.gd F n) (B.t0 n) (g)).ncard := by
  intro ε hε
  set θ : ℕ → ℝ := fun n => sz X n ^ ((finrank W.K B.C.h / F.d : ℝ) - ε)
  have hstart : W.Ev fun n => θ n ≤ (Zs (X n) (R.gd F n) (B.t0 n) 1).ncard := by
    have := B.step hX hN hc (g := 1) (a := 1) (t := B.t0) (Eventually.of_forall fun _ => b_one)
      ((h0.and (good_iff.1 B.hG)).mono fun n h => ⟨h.1, h.2, by simp [Cm]⟩) ε hε
    simpa using this
  have hnext : W.Ev fun n => ∀ x g, x ∈ X n →
      θ n ≤ (Zs (X n) (R.gd F n) (B.t0 n) g).ncard →
      θ n ≤ (Zs (X n) (R.gd F n) (B.t0 n) (x * g)).ncard := by
    refine ev_all fun x => ev_all fun g => Ultrafilter.eventually_imp.2 fun hx =>
      Ultrafilter.eventually_imp.2 fun hg => ?_
    obtain ⟨t, ht⟩ := ev_ex (P := fun n t => t ∈ Zs (X n) (R.gd F n) (B.t0 n) (g n)) (by
      filter_upwards [hg, hN.eventually_gt_atTop 0] with n h1 h2
      have : (0 : ℝ) < (Zs (X n) (R.gd F n) (B.t0 n) (g n)).ncard :=
        (Real.rpow_pos_of_pos h2 _).trans_le h1
      exact (Set.ncard_pos (Set.toFinite _)).1 (by exact_mod_cast this))
    exact B.step hX hN hc (k := 2) (hx.mono fun n h => b_mem h) ht ε hε
  filter_upwards [hstart, hnext] with n h1 h2
  exact gen_ind (hX.inv n) (hX.gen n) _ h1 fun x hx g => h2 x g hx

/-- The groups are not much larger than `X`. -/
theorem le_card {j : ℕ} (h0 : W.Ev fun n => B.t0 n ∈ ball (X n) j) (hGc : Tendsto R.gsz W.U atTop) :
    Le W.U (sz X) (fun n => Fintype.card (R.G n)) 1 := by
  choose g z hgz using fun n => double_count (Zs (X n) (R.gd F n) (B.t0 n)) (ball (X n) 2)
    fun _ _ h => h.1
  have hcard := B.C.card
  have hnp := B.C.n_pos
  have hd0 : (0 : ℝ) < F.d := by exact_mod_cast (show 0 < F.d by omega)
  have hb : Ge W.U (sz X) (fun n => (Zs (X n) (R.gd F n) (B.t0 n) (g n)).ncard)
      (finrank W.K B.C.h / F.d) := fun ε hε => (B.spread hX hN hc h0 ε hε).mono fun n h => h _
  have hz : W.Ev fun n => R.gd F n (z n) := by
    filter_upwards [hb 1 one_pos, hN.eventually_gt_atTop 0] with n h1 h2
    have h3 : 0 < (Zs (X n) (R.gd F n) (B.t0 n) (g n)).ncard := by
      exact_mod_cast (Real.rpow_pos_of_pos h2 _).trans_le h1
    have h4 := (Nat.mul_pos Fintype.card_pos h3).trans_le (hgz n)
    obtain ⟨g', hg'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (Nat.pos_of_mul_pos_left h4)
    exact hg'.2.1
  have hM := lp_univ B.hΓ hGc (finrank W.K B.C.h)
    (fun n => {g | z n ∈ Zs (X n) (R.gd F n) (B.t0 n) g}) (fun _ => Set.subset_univ _)
    (MDim.mono (fun y hy => by
      obtain ⟨y, rfl, hy'⟩ := R.exists_of_mem_S hy
      refine ⟨memG B.hΓ y, ?_⟩
      rw [← R.σ_conj' B.hΓ]
      exact R.comm_iff.2 (hy'.mono fun n h => h.2.2)) le_rfl
      (Frame.mdim_carry B.hn B.ht B.hG _ (memG B.hΓ z) (good_iff.2 hz)))
  refine le_of_compare hN hGc ?_ hb (hc 2) hM (Eventually.of_forall hgz)
  rw [div_lt_one hd0]
  exact_mod_cast (show finrank W.K B.C.h < F.d by omega)

end Base

/-- Growth in an absolutely simple factor: if the balls around a generating set `X` have
size `|X| ^ (1 + o(1))`, then so do the groups. -/
theorem grow (hΓ : F.Dense R.Γ) (hX : R.Gens X) (hN : Tendsto (sz X) W.U atTop)
    (hc : ∀ j, Le W.U (sz X) (fun n => (ball (X n) j).ncard) 1) :
    Le W.U (sz X) (fun n => Fintype.card (R.G n)) 1 := by
  have hGc : Tendsto R.gsz W.U atTop := tendsto_atTop_mono (fun n => by
    have := Set.ncard_le_ncard (Set.subset_univ (X n)) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    exact_mod_cast this) hN
  have hpos : ¬ MDim R.Γ 1 := fun h => not_le_self hGc (lp_univ hΓ hGc 0 _ (fun _ => subset_rfl) h)
    (by simp) (Eventually.of_forall fun n => by simp [Set.ncard_univ])
  have hlie := hΓ.ad_mem hΓ.grp hΓ.sub hpos fun g hg y hy => sub_mcl _ (hΓ.conj hg hy)
  let M : Set (Mat (Fin 𝔤.D) W.K) := {y | ∃ j, y ∈ R.S fun n => ball (X n) j}
  have hcl : R.Γ ⊆ mcl M := (hX.lim M
    (fun y hy => ⟨1, R.S_mono (fun n x hx => b_mem hx) hy⟩) (by
      rintro _ ⟨j, ha0⟩ _ ⟨k, hb0⟩ - -
      obtain ⟨a, rfl, ha⟩ := R.exists_of_mem_S ha0
      obtain ⟨b, rfl, hb⟩ := R.exists_of_mem_S hb0
      exact ⟨j + k, map_mul R.σ a b ▸ R.mem_S.2 ((ha.and hb).mono fun n h => b_mul h.1 h.2)⟩)).trans
    (mcl_mono Set.inter_subset_left)
  obtain ⟨_, ⟨j, hs⟩, hseed, hgood⟩ := Fac.exists_good hΓ.grp hlie hcl
  obtain ⟨t0, rfl, ht0⟩ := R.exists_of_mem_S hs
  obtain ⟨C, hr, ht⟩ := Fac.exists_T (hΓ.sub (R.σ_mem t0)) hseed
  exact Base.le_card ⟨hΓ, C, Frame.n_eq hr, t0, ht, hgood⟩ hX hN hc ht0 hGc

end Rep

end

end ProductTheory
