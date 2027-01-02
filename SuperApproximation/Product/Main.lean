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

public import SuperApproximation.Product.Grow
public import SuperApproximation.Product.Balls

/-!
# The product theorem at places

A sequence of counterexamples with `p → ∞` and `δ → 0` is represented faithfully on one
absolutely simple factor of `𝔤` over the ultraproduct of the algebraic closures. The growth
theorem `Rep.grow` then contradicts Gowers' mixing lemma.
-/

@[expose] public section

set_option linter.all false

open Matrix Module Filter
open StrongApprox (rm ad ZK EK Idem Aut zf ZI comm_of_span rm_mem_spanK' mem_ZK mem_EK isHom_of_single
  ad_apply ad_single zf_mem zf_int)
open Shared (LieModel Model QMat redM ball Presents StrongC QuasiC GowersC ProductC Quasirandom)
open Expansion (mred sA sqm smod sqm_inj toS sqm_toS sint_of_intM redM_eq_smod corner corner_eq_one
  prime_mem_moduli comm_of_mem_Z)

open scoped commutatorElement

namespace ProductTheory

noncomputable section

/-! ### Descending a representation -/

section Desc
variable {Γ G A : Type*} [Group Γ] [Group G] [Ring A]

/-- The action on the corner cut out by `f`, descended along `π`. -/
theorem exists_desc (π : Γ →* G) (hπ : Function.Surjective π) (φ : Γ →* A) (f : A)
    (hf : f * f = f) (hc : ∀ g, φ g * f = f * φ g)
    (hk : ∀ g, (φ g - 1) * f = 0 ↔ π g = 1) :
    ∃ ρ : G →* A, Function.Injective ρ ∧ ∀ g, ρ (π g) = (φ g - 1) * f + 1 := by
  let ψ := (corner φ f hf hc).toHomUnits
  have hψ : ∀ g, ψ g = 1 ↔ π g = 1 := fun g => by
    rw [Units.ext_iff, ← hk]; exact corner_eq_one φ f hf hc g
  have hker : π.ker ≤ ψ.ker := fun g hg => (hψ g).2 hg
  let ρ := π.liftOfRightInverse (Function.surjInv hπ) (Function.rightInverse_surjInv hπ) ⟨ψ, hker⟩
  have hρ : ∀ g, ρ (π g) = ψ g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  refine ⟨(Units.coeHom A).comp ρ, (injective_iff_map_eq_one _).2 fun x hx => ?_, fun g => ?_⟩
  · obtain ⟨g, rfl⟩ := hπ x
    change ((ρ (π g) : Aˣ) : A) = 1 at hx
    rw [hρ] at hx
    exact (hψ g).1 (Units.ext hx)
  · change ((ρ (π g) : Aˣ) : A) = _
    rw [hρ]; rfl

/-- On a simple quotient a nontrivial action on a corner is faithful. -/
theorem ker_corner (π : Γ →* G) (hπ : Function.Surjective π) (hs : IsSimpleGroup G) (φ : Γ →* A)
    (f : A) (hf : f * f = f) (hc : ∀ g, φ g * f = f * φ g)
    (hk : ∀ g, π g = 1 → (φ g - 1) * f = 0) (hne : ∃ g, (φ g - 1) * f ≠ 0) (g : Γ) :
    (φ g - 1) * f = 0 ↔ π g = 1 := by
  refine ⟨fun h => ?_, hk g⟩
  let ψ := (corner φ f hf hc).toHomUnits
  have hψ : ∀ g, g ∈ ψ.ker ↔ (φ g - 1) * f = 0 := fun g => by
    rw [MonoidHom.mem_ker, Units.ext_iff]; exact corner_eq_one φ f hf hc g
  have := (MonoidHom.normal_ker ψ).map π hπ
  rcases hs.eq_bot_or_eq_top_of_normal (ψ.ker.map π) with h0 | h0
  · have : π g ∈ ψ.ker.map π := ⟨g, (hψ g).2 h, rfl⟩
    rwa [h0, Subgroup.mem_bot] at this
  · obtain ⟨g', hg'⟩ := hne
    obtain ⟨k, hk', e⟩ : π g' ∈ ψ.ker.map π := h0 ▸ Subgroup.mem_top _
    have h1 : (k⁻¹ * g') ∈ ψ.ker := (hψ _).2 (hk _ (by rw [map_mul, map_inv, e, inv_mul_cancel]))
    exact (hg' ((hψ g').1 (by simpa using mul_mem hk' h1))).elim

end Desc

/-! ### The model over the algebraic closure -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- The embedding of `𝔽_p` into its algebraic closure. -/
abbrev up (p D : ℕ) [Fact p.Prime] :
    Mat (Fin D) (ZMod p) →+* Mat (Fin D) (AlgebraicClosure (ZMod p)) :=
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).mapMatrix

theorem up_inj (p D : ℕ) [Fact p.Prime] : Function.Injective (up p D) :=
  Matrix.map_injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective

/-- The `i`-th structure matrix. -/
abbrev adI (i : Fin M.𝔤.D) : QMat M.𝔤.D := M.𝔤.ad (Pi.single i 1)

theorem adI_int (i : Fin M.𝔤.D) : Shared.IntM (adI M i) :=
  M.𝔤.ad_int _ fun j => by rw [Pi.single_apply]; split_ifs <;> simp

theorem ad_col {K : Type} [CommRing K] {D : ℕ} (L : (Fin D → K) →ₗ[K] Mat (Fin D) K)
    (g : Mat (Fin D) K) (i : Fin D) :
    L (g *ᵥ Pi.single i 1) = ∑ j, g j i • L (Pi.single j 1) := by
  rw [mulVec_single_one]
  conv_lhs => rw [pi_eq_sum_univ' (g.col i)]
  simp

variable {p : ℕ} (hp : p.Coprime q₀)

theorem mred_comm' {z : QMat M.𝔤.D} (hz : Shared.IntM z) (g : SuperApproximation.gen Ω)
    (h : M.A g * z = z * M.A g) : mred M hp g * redM p z = redM p z * mred M hp g := by
  rw [redM_eq_smod hp (sint_of_intM hz), Expansion.mred_apply, ← map_mul, ← map_mul]
  congr 1
  apply sqm_inj
  rw [map_mul, map_mul, sqm_toS (sint_of_intM hz)]; exact h

theorem mred_hom (g : SuperApproximation.gen Ω) (i : Fin M.𝔤.D) :
    mred M hp g * redM p (adI M i) =
      (∑ j, mred M hp g j i • redM p (adI M j)) * mred M hp g := by
  have hs := fun j => sint_of_intM (q₀ := q₀) (adI_int M j)
  let a := fun j => toS q₀ (adI M j)
  have ha : ∀ j, redM p (adI M j) = smod hp (a j) := fun j => redM_eq_smod hp (hs j)
  have hq : ∀ j, sqm q₀ _ (a j) = adI M j := fun j => sqm_toS (hs j)
  have key : sA M g * a i = (∑ j, sA M g j i • a j) * sA M g := by
    apply sqm_inj
    rw [map_mul, map_mul, map_sum, hq]
    have := (M.aut g).2 (Pi.single i 1)
    rw [ad_col] at this
    refine this.trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ • adI M j = _
    rw [← hq j]; rfl
  have := congrArg (smod hp) key
  rw [map_mul, map_mul, map_sum] at this
  simp only [ha]
  refine this.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  exact map_mul (Expansion.sintMod hp) _ _

variable {K : Type} [Field K] [CharZero K]

theorem EK_le_span : EK M.𝔤 K ≤ Submodule.span K (Set.range fun g => rm K (M.A g)) :=
  StrongApprox.EK_le fun y hy => StrongApprox.spanK_le (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨g, rfl⟩)
    (rm_mem_spanK' (M.span y hy))

theorem EK_le_span_sub : EK M.𝔤 K ≤ Submodule.span K (Set.range fun g => rm K (M.A g) - 1) :=
  StrongApprox.EK_le fun y hy => StrongApprox.spanK_le (by
    rintro _ ⟨g, rfl⟩; rw [map_sub, map_one]; exact Submodule.subset_span ⟨g, rfl⟩)
    (rm_mem_spanK' (M.span_sub y hy))

end Model

/-! ### A sequence of counterexamples -/

/-- A counterexample to the product theorem at a place. -/
structure Cex {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) (p : ℕ) (δ c : ℝ) where
  hp : p.Coprime q₀
  e : QMat M.𝔤.D
  he : M.𝔤.IsPlace p e
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  π : SuperApproximation.gen Ω →* G
  hπ : Presents (M.placeKer p e) π
  simple : IsSimpleGroup G
  X : Set G
  hX : (1 : G) ∈ X ∧ (∀ x ∈ X, x⁻¹ ∈ X) ∧ Subgroup.closure X = ⊤
  small : ((ball X 3).ncard : ℝ) < min ((X.ncard : ℝ) ^ (1 + δ)) (Fintype.card G)
  mix : (Fintype.card G : ℝ) ^ c * (X.ncard : ℝ) ^ 3 < 8 * (Fintype.card G : ℝ) ^ 3

attribute [instance] Cex.grp Cex.fin

section Seq
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω} {W : Lim} {c : ℝ}
  (C : ∀ n, Cex M (W.p n) (dl n) c)

namespace Cex

/-- The reduction over the algebraic closure. -/
def φ (n : ℕ) : SuperApproximation.gen Ω →* Mat (Fin M.𝔤.D) (W.k n) :=
  (up (W.p n) M.𝔤.D).toMonoidHom.comp (mred M (C n).hp)

theorem φ_apply (n : ℕ) (g : SuperApproximation.gen Ω) : φ C n g = W.red n (M.A g) := rfl

theorem red_eq (n : ℕ) (x : QMat M.𝔤.D) : W.red n x = up (W.p n) _ (redM (W.p n) x) := rfl

/-- The limit of a sequence of elements. -/
def lim (g : ℕ → SuperApproximation.gen Ω) : Mat (Fin M.𝔤.D) W.K := W.m _ fun n => φ C n (g n)

theorem lim_const (g : SuperApproximation.gen Ω) : lim C (fun _ => g) = rm W.K (M.A g) := Lim.m_red _

theorem lim_mul (g h : ℕ → SuperApproximation.gen Ω) : lim C (g * h) = lim C g * lim C h := by
  rw [lim, lim, lim, ← Lim.m_mul]; simp

theorem lim_one : lim C 1 = 1 := by rw [lim, ← Lim.m_one' (W := W) (ι := Fin M.𝔤.D)]; simp

theorem φ_comm (n : ℕ) {z : QMat M.𝔤.D} (hz : Shared.IntM z) (g : SuperApproximation.gen Ω)
    (h : M.A g * z = z * M.A g) : φ C n g * W.red n z = W.red n z * φ C n g := by
  change up _ _ (mred M (C n).hp g) * up _ _ _ = up _ _ _ * up _ _ (mred M (C n).hp g)
  rw [← map_mul, ← map_mul, mred_comm' M _ hz g h]

theorem lim_comm (g : ℕ → SuperApproximation.gen Ω) {z : QMat M.𝔤.D} (hz : Shared.IntM z)
    (h : ∀ g, M.A g * z = z * M.A g) : lim C g * rm W.K z = rm W.K z * lim C g := by
  rw [lim, ← Lim.m_red, ← Lim.m_mul, ← Lim.m_mul]
  exact congrArg _ (funext fun n => φ_comm C n hz _ (h _))

theorem aut_lim (g : ℕ → SuperApproximation.gen Ω) : Aut (lim C g) := by
  refine ⟨isHom_of_single ⟨⟨lim C g, lim C g⁻¹, ?_, ?_⟩, rfl⟩ fun i => ?_,
    mem_EK.2 fun k => lim_comm C g (zf_int k) fun g => M.A_mem g _ _⟩
  · rw [← lim_mul, mul_inv_cancel, lim_one]
  · rw [← lim_mul, inv_mul_cancel, lim_one]
  change lim C g * _ = ad M.𝔤 W.K (lim C g *ᵥ _) * lim C g
  rw [ad_col]
  simp only [ad_single, ← Lim.m_red, lim, ← Lim.m_smul, ← Lim.m_sum, ← Lim.m_mul, Lim.m_apply]
  refine congrArg _ (funext fun n => ?_)
  have := congrArg (up (W.p n) _) (mred_hom M (C n).hp (g n) i)
  rw [map_mul, map_mul, map_sum] at this
  refine this.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [φ, Lim.red]

/-- The idempotent of the place. -/
def E (n : ℕ) : Mat (Fin M.𝔤.D) (W.k n) := W.red n (C n).e

theorem E_idem (n : ℕ) : E C n * E C n = E C n := by
  rw [E, red_eq, ← map_mul, (C n).he.2.2.1]

theorem E_ne (n : ℕ) : E C n ≠ 0 := fun h =>
  (C n).he.2.2.2.1 (up_inj _ _ (h.trans (map_zero _).symm))

theorem E_comm (n : ℕ) (g : SuperApproximation.gen Ω) : φ C n g * E C n = E C n * φ C n g :=
  φ_comm C n (C n).he.2.1 g (comm_of_mem_Z _ (M.A_mem g) (C n).he.1)

theorem E_ker (n : ℕ) (g : SuperApproximation.gen Ω) : (φ C n g - 1) * E C n = 0 ↔ (C n).π g = 1 := by
  rw [(C n).hπ.2]
  change (up _ _ (mred M (C n).hp g) - 1) * up _ _ _ = 0 ↔ (mred M (C n).hp g - 1) * _ = 0
  rw [← map_one (up (W.p n) M.𝔤.D), ← map_sub, ← map_mul, ← map_zero (up (W.p n) M.𝔤.D),
    (up_inj _ _).eq_iff]

theorem idem_E : Idem (W.m _ (E C)) := by
  refine ⟨mem_ZK fun x => comm_of_span ?_ (EK_le_span M (StrongApprox.ad_mem_EK x)), ?_⟩
  · rintro _ ⟨g, rfl⟩
    dsimp only
    rw [← lim_const C, lim, ← Lim.m_mul, ← Lim.m_mul]
    exact congrArg _ (funext fun n => (E_comm C n g).symm)
  · rw [← Lim.m_mul]; exact congrArg _ (funext (E_idem C))

/-- Central elements lift to matrices commuting with the group. -/
theorem lift_ZK {z : Mat (Fin M.𝔤.D) W.K} (hz : z ∈ ZK M.𝔤 W.K) :
    ∃ f : ∀ n, Mat (Fin M.𝔤.D) (W.k n), W.m _ f = z ∧ ∀ n g, φ C n g * f n = f n * φ C n g := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨_, Lim.m_red _, fun n g => φ_comm C n (zf_int k) g (M.A_mem g _ _)⟩
  | zero => exact ⟨_, Lim.m_zero', fun n g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨_, Lim.m_add a b, fun n g => by rw [mul_add, add_mul, ha, hb]⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl, ha⟩ := hx; obtain ⟨r, rfl⟩ := W.up.1 r
    exact ⟨_, Lim.m_smul r a, fun n g => by rw [mul_smul_comm, smul_mul_assoc, ha]⟩

/-- A faithful representation on one absolutely simple factor. -/
theorem exists_rep : ∃ (F : Fac M.𝔤 W.K) (ρ : ∀ n, (C n).G →* Mat (Fin M.𝔤.D) (W.k n))
    (hinj : ∀ n, Function.Injective (ρ n)), F.Dense (Rep.Γ (W := W) ⟨fun n => (C n).G, ρ, hinj⟩) := by
  classical
  obtain ⟨F, hF⟩ := exists_fac (idem_E C) fun h => by
    obtain ⟨n, hn⟩ := (Lim.m_zero.1 h).exists; exact E_ne C n hn
  obtain ⟨f, hf, hfc⟩ := lift_ZK C F.idem.mem
  obtain ⟨g0, hg0⟩ : ∃ g, (rm W.K (M.A g) - 1) * F.e ≠ 0 := by
    by_contra h
    push Not at h
    have : F.e ∈ (LinearMap.ker (LinearMap.mulRight W.K F.e)) :=
      (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h g) :
        _ ≤ LinearMap.ker (LinearMap.mulRight W.K F.e))
        (EK_le_span_sub M (StrongApprox.ZK_le_EK F.idem.mem))
    exact F.ne (F.idem.idem ▸ this)
  let Good : ℕ → Prop := fun n => f n * f n = f n ∧ E C n * f n = f n ∧ (φ C n g0 - 1) * f n ≠ 0
  have hgood : W.Ev Good := by
    have h1 : W.Ev fun n => f n * f n = f n := Lim.m_eq.1 (by rw [Lim.m_mul, hf, F.idem.idem])
    have h2 : W.Ev fun n => E C n * f n = f n := Lim.m_eq.1 (by rw [Lim.m_mul, hf, hF])
    have h3 : W.Ev fun n => (φ C n g0 - 1) * f n ≠ 0 := Ultrafilter.eventually_not.2 fun h => by
      have := Lim.m_zero.2 h
      rw [Lim.m_mul, Lim.m_sub, Lim.m_one', hf] at this
      exact hg0 (lim_const C g0 ▸ this)
    exact h1.and (h2.and h3)
  let f' : ∀ n, Mat (Fin M.𝔤.D) (W.k n) := fun n => if Good n then f n else E C n
  have hf' : W.m _ f' = F.e := by
    rw [← hf, Lim.m_eq]; exact hgood.mono fun n h => if_pos h
  have hrep : ∀ n, ∃ ρ : (C n).G →* Mat (Fin M.𝔤.D) (W.k n), Function.Injective ρ ∧
      ∀ g, ρ ((C n).π g) = (φ C n g - 1) * f' n + 1 := fun n => by
    by_cases h : Good n
    · simp only [f', if_pos h]
      refine exists_desc _ (C n).hπ.1 _ _ h.1 (hfc n) (ker_corner _ (C n).hπ.1 (C n).simple _ _
        h.1 (hfc n) (fun g hg => ?_) ⟨g0, h.2.2⟩)
      rw [← h.2.1, ← mul_assoc, (E_ker C n g).2 hg, zero_mul]
    · simp only [f', if_neg h]
      exact exists_desc _ (C n).hπ.1 _ _ (E_idem C n) (E_comm C n) (E_ker C n)
  choose ρ hinj hρ using hrep
  refine ⟨F, ρ, hinj, ?_⟩
  let R : Rep W (Fin M.𝔤.D) := ⟨fun n => (C n).G, ρ, hinj⟩
  have hσ : ∀ g : ℕ → SuperApproximation.gen Ω, R.σ (fun n => (C n).π (g n)) = (lim C g - 1) * F.e + 1 := fun g => by
    rw [← hf', lim, ← Lim.m_one', ← Lim.m_sub, ← Lim.m_mul, ← Lim.m_add]
    exact congrArg (W.m _) (funext fun n => hρ n (g n))
  refine ⟨R.mgrp, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := R.mem_Γ.1 hx
    choose g hg using fun n => (C n).hπ.1 (x n)
    obtain rfl : (fun n => (C n).π (g n)) = x := funext hg
    rw [hσ]
    have hA := aut_lim C g
    refine ⟨?_, by rw [add_sub_cancel_right, mul_assoc, F.idem.mul_compl, mul_zero]⟩
    have e : (lim C g - 1) * F.e + 1 = Aut.glue F.e (lim C g) 1 := by
      rw [Aut.glue, sub_mul, one_mul, mul_one, hA.comm F.idem.mem]; abel
    rw [e]
    exact hA.cut F.idem
  · refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span W.K R.Γ).comap
      (LinearMap.mulLeft W.K F.e)) (EK_le_span_sub M hy)
    rintro _ ⟨g, rfl⟩
    change F.e * (rm W.K (M.A g) - 1) ∈ Submodule.span W.K R.Γ
    have h1 := hσ fun _ => g
    rw [lim_const] at h1
    rw [← StrongApprox.comm_EK_ZK (sub_mem (StrongApprox.rm_mem_spanK (M.A_mem g)) StrongApprox.one_mem_EK)
      F.idem.mem, ← add_sub_cancel_right ((rm W.K (M.A g) - 1) * F.e) 1, ← h1]
    exact sub_mem (Submodule.subset_span (R.σ_mem _)) (Submodule.subset_span R.mgrp.one)

/-- There is no sequence of counterexamples. -/
theorem false (C : ∀ n, Cex M (W.p n) (dl n) c) (hc : 0 < c) (hU : (W.U : Filter ℕ) ≤ atTop) : False := by
  obtain ⟨F, ρ, hinj, hΓ⟩ := exists_rep C
  let R : Rep W (Fin M.𝔤.D) := ⟨fun n => (C n).G, ρ, hinj⟩
  have hX := fun n => (C n).hX
  have hs := fun n => (C n).small
  have hN := (tendsto_card hX hs).mono_left hU
  have hle : ∀ n, 1 ≤ (C n).X.ncard ∧ (C n).X.ncard ≤ Fintype.card (C n).G := fun n =>
    ⟨(Set.ncard_pos (Set.toFinite _)).2 ⟨1, (hX n).1⟩, (card_lt_seq hX hs n).le.trans (b_card_le 3)⟩
  refine gowers_contra hc (tendsto_atTop_mono (fun n => ?_) hN) hle (fun n => (C n).mix)
    (Rep.grow (R := R) (X := fun n => (C n).X) hΓ ⟨fun n => (hX n).1, fun n => (hX n).2.1,
      fun n => (hX n).2.2⟩ hN (le_card_b hX hs hU))
  exact_mod_cast (hle n).2

end Cex
end Seq

/-! ### The product theorem -/

/-- Compactness with witnesses at every index. -/
theorem large_of_lim' {P : ℕ → ℕ → Prop}
    (h : ∀ W : Lim, (W.U : Filter ℕ) ≤ atTop → (∀ n, n < W.p n ∧ ¬ P n (W.p n)) → False) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → P p₀ p := by
  by_contra hc
  push Not at hc
  choose p hp hlt hP using hc
  have : ∀ n, Fact (p n).Prime := fun n => ⟨hp n⟩
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have ht : Tendsto p U atTop :=
    (tendsto_atTop_mono (fun j => (hlt j).le) tendsto_id).mono_left hU
  let k : ℕ → Type := fun n => AlgebraicClosure (ZMod (p n))
  have := StrongApprox.nullIdeal_max (k := k) U
  let K := (∀ n, k n) ⧸ StrongApprox.nullIdeal k U
  let : Field K := Ideal.Quotient.field _
  let π : (∀ n, k n) →+* K := Ideal.Quotient.mk _
  have hup : Shared.Dim.IsUltraproduct U π :=
    ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have : CharZero K := charZero_of_inj_zero fun m hm => by
    rw [← map_natCast π m, hup.2] at hm
    by_contra hne
    obtain ⟨j, h1, h2⟩ := (hm.and (ht.eventually_gt_atTop m)).exists
    have h3 : (m : k j) = 0 := by simpa using h1
    have h4 := (CharP.cast_eq_zero_iff (k j) (p j) m).1 h3
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h4) (by omega)
  have := isAlgClosed_of_up hup
  exact h ⟨p, U, ht, K, π, hup⟩ hU fun n => ⟨hlt n, hP n⟩

/-- The product theorem at places. -/
theorem product (hS : StrongC) (hQ : QuasiC) (hG : GowersC) : ProductC := by
  intro q₀ d Ω M
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨κ, hκ, hQ⟩ := hQ q₀ d Ω M
  obtain ⟨p₁, hQ⟩ := hQ 1
  set D := M.𝔤.D
  have hD : (0 : ℝ) < (D : ℝ) ^ 2 := by have := M.𝔤.D_pos; positivity
  set c := κ / (D : ℝ) ^ 2 with hcdef
  have hc : 0 < c := div_pos hκ hD
  obtain ⟨n₀, hn₀⟩ := large_of_lim' (P := fun n p => ¬ Nonempty (Cex M p (dl n) c))
    fun W hU hW => Cex.false (fun n => (not_not.1 (hW n).2).some) hc hU
  refine ⟨dl n₀, max (max p₀ p₁) n₀, dl_pos n₀, fun p hp hq h0 e he G _ _ π hπ X h1 hi hg => ?_⟩
  simp only [max_lt_iff] at h0
  obtain ⟨⟨h0, h0'⟩, hn⟩ := h0
  by_contra hsmall
  rw [not_le] at hsmall
  obtain ⟨hs, hna, hsz⟩ := hSt.simple p hp hq h0 e he G π hπ
  have hmod := prime_mem_moduli hp hq
  have hker : M.ker p ≤ π.ker := fun g hg => (hπ.2 g).2 (by
    change (SuperApproximation.red p (M.ρ g) - 1) * redM p e = 0
    rw [(M.mem_ker p hmod g).1 hg, sub_self, zero_mul])
  have hcomm : commutator G = ⊤ := by
    rcases hs.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · obtain ⟨g, h', hne⟩ := hna
      refine (hne ?_).elim
      have : ⁅g, h'⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h')
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact h
  have hmap : π.ker.map π = ⊥ := (Subgroup.map_eq_bot_iff _).2 le_rfl
  have hqr := hQ p hp hq h0' G π π.ker hπ.1 hcomm hker (by rw [hmap]; exact bot_le)
    (by rw [hmap]; simp)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hGle : (Fintype.card G : ℝ) ^ c ≤ (p : ℝ) ^ κ := by
    have := Expansion.mker_fin M hmod
    have h2 : Fintype.card G ≤ p ^ (D ^ 2) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective π hπ.1).toEquiv]
      exact (Subgroup.index_antitone hker).trans (Expansion.mker_size M hmod)
    have h3 : (Fintype.card G : ℝ) ≤ (p : ℝ) ^ ((D : ℝ) ^ 2) := by
      rw [show ((D : ℝ) ^ 2) = ((D ^ 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      exact_mod_cast h2
    refine (Real.rpow_le_rpow (by positivity) h3 hc.le).trans_eq ?_
    rw [← Real.rpow_mul hp0.le, hcdef, mul_div_cancel₀ _ hD.ne']
  refine hn₀ p hp hn ⟨⟨hmod.2, e, he, G, π, hπ, hs, X, ⟨h1, hi, hg⟩, hsmall, ?_⟩⟩
  by_contra hmix
  rw [not_lt] at hmix
  have hfull := hG G _ (Real.rpow_pos_of_pos hp0 κ) hqr X X X (by
    refine hmix.trans ?_
    rw [mul_assoc, mul_assoc, ← pow_three]
    exact mul_le_mul_of_nonneg_right hGle (by positivity))
  have := (lt_min_iff.1 hsmall).2
  rw [card_b_of_full hfull] at this
  exact lt_irrefl _ this

end

end ProductTheory
