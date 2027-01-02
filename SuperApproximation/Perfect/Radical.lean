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

public import SuperApproximation.Algebraic.PerfLie
public import SuperApproximation.Algebraic.Necessity
public import SuperApproximation.LieAlgebra.Weyl

/-!
# The radical of a perfect Lie algebra

`RadSys` is a group `Γ` with connected perfect closure together with a projection of its Lie
algebra onto a semisimple `LieModel` whose kernel `R` is nilpotent. We show `R = [L, R]` and
that every element of `R` is, modulo `[R, R]`, a fixed combination of displacements
`Ad g x - x` of arbitrary lifts `x` of a basis of the quotient.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open ProductTheory (ev MVan evS expS evS_expS_eq_zero)
open Expansion.Alg (bk bk_skew bk_jacobi bk_add_l bk_smul_l mem_of_bk Coc2 whitehead2_zero)

namespace ModelSetup.PO

noncomputable section

variable {d : ℕ}

/-! ### Brackets -/

/-- The bracket of two matrices. -/
abbrev bq (x y : QMat d) : QMat d := x * y - y * x

theorem bq_skew (x y : QMat d) : bq x y = -bq y x := (neg_sub _ _).symm
theorem bq_add_l (x y z : QMat d) : bq (x + y) z = bq x z + bq y z := by
  simp only [bq, add_mul, mul_add]; abel
theorem bq_add_r (x y z : QMat d) : bq x (y + z) = bq x y + bq x z := by
  simp only [bq, add_mul, mul_add]; abel
theorem bq_sub_l (x y z : QMat d) : bq (x - y) z = bq x z - bq y z := by
  simp only [bq, sub_mul, mul_sub]; abel
theorem bq_sub_r (x y z : QMat d) : bq x (y - z) = bq x y - bq x z := by
  simp only [bq, sub_mul, mul_sub]; abel
theorem bq_smul_l (c : ℚ) (x y : QMat d) : bq (c • x) y = c • bq x y := by
  simp only [bq, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem bq_smul_r (c : ℚ) (x y : QMat d) : bq x (c • y) = c • bq x y := by
  simp only [bq, smul_mul_assoc, mul_smul_comm, smul_sub]
theorem bq_neg_l (x y : QMat d) : bq (-x) y = -bq x y := by
  simp only [bq, neg_mul, mul_neg]; abel
theorem bq_sum_l {ι : Type*} (s : Finset ι) (f : ι → QMat d) (y : QMat d) :
    bq (∑ i ∈ s, f i) y = ∑ i ∈ s, bq (f i) y := by
  simp only [bq, sum_mul, mul_sum, sum_sub_distrib]
theorem bq_sum_r {ι : Type*} (s : Finset ι) (f : ι → QMat d) (x : QMat d) :
    bq x (∑ i ∈ s, f i) = ∑ i ∈ s, bq x (f i) := by
  simp only [bq, sum_mul, mul_sum, sum_sub_distrib]
theorem bq_jac (x y z : QMat d) : bq x (bq y z) = bq (bq x y) z + bq y (bq x z) := by
  simp only [bq]; noncomm_ring

/-- The bracket as a bilinear map. -/
def bB (d : ℕ) : QMat d →ₗ[ℚ] QMat d →ₗ[ℚ] QMat d :=
  LinearMap.mk₂ ℚ bq bq_add_l bq_smul_l bq_add_r bq_smul_r

/-- The span of brackets `[A, B]`. -/
def bS (A B : Submodule ℚ (QMat d)) : Submodule ℚ (QMat d) := Submodule.map₂ (bB d) A B

variable {A B C : Submodule ℚ (QMat d)}

theorem mem_bS {x y : QMat d} (hx : x ∈ A) (hy : y ∈ B) : bq x y ∈ bS A B :=
  Submodule.apply_mem_map₂ (bB d) hx hy

theorem bS_le (h : ∀ x ∈ A, ∀ y ∈ B, bq x y ∈ C) : bS A B ≤ C := Submodule.map₂_le.2 h

theorem bS_ind {P : QMat d → Prop} (h : ∀ x ∈ A, ∀ y ∈ B, P (bq x y)) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (c : ℚ) x, P x → P (c • x)) {z : QMat d}
    (hz : z ∈ bS A B) : P z := by
  let S : Submodule ℚ (QMat d) :=
    { carrier := {x | P x}
      add_mem' := ha _ _
      zero_mem' := h0
      smul_mem' := hs }
  exact (bS_le (C := S) h) hz

theorem bS_comm (A B : Submodule ℚ (QMat d)) : bS A B ≤ bS B A :=
  bS_le fun x hx y hy => by rw [bq_skew]; exact neg_mem (mem_bS hy hx)

/-! ### The lower central series -/

/-- `F 0 = R`, `F (k+1) = [F k, R]`. -/
def lc (R : Submodule ℚ (QMat d)) : ℕ → Submodule ℚ (QMat d)
  | 0 => R
  | k + 1 => bS (lc R k) R

/-- The span of products of `k` elements of `R`. -/
def wd (R : Submodule ℚ (QMat d)) (k : ℕ) : Submodule ℚ (QMat d) :=
  Submodule.span ℚ {z | ∃ l : List (QMat d), l.length = k ∧ (∀ x ∈ l, x ∈ R) ∧ l.prod = z}

variable {R : Submodule ℚ (QMat d)}

theorem wd_mul_r {k : ℕ} {x y : QMat d} (hx : x ∈ wd R k) (hy : y ∈ R) : x * y ∈ wd R (k + 1) :=
  (Submodule.span_le (p := (wd R (k + 1)).comap (LinearMap.mulRight ℚ y))).2 (by
    rintro _ ⟨l, rfl, hl, rfl⟩
    exact Submodule.subset_span ⟨l ++ [y], by simp, fun z hz => by
      rcases List.mem_append.1 hz with h | h
      · exact hl z h
      · rw [List.mem_singleton.1 h]; exact hy, by simp⟩) hx

theorem wd_mul_l {k : ℕ} {x y : QMat d} (hx : x ∈ wd R k) (hy : y ∈ R) : y * x ∈ wd R (k + 1) :=
  (Submodule.span_le (p := (wd R (k + 1)).comap (LinearMap.mulLeft ℚ y))).2 (by
    rintro _ ⟨l, rfl, hl, rfl⟩
    exact Submodule.subset_span ⟨y :: l, by simp, fun z hz => by
      rcases List.mem_cons.1 hz with rfl | h
      · exact hy
      · exact hl z h, by simp⟩) hx

theorem lc_le_wd (k : ℕ) : lc R k ≤ wd R (k + 1) := by
  induction k with
  | zero => exact fun x hx => Submodule.subset_span ⟨[x], rfl, fun z hz => by rw [List.mem_singleton.1 hz]; exact hx, by simp⟩
  | succ k ih => exact bS_le fun x hx y hy => sub_mem (wd_mul_r (ih hx) hy) (wd_mul_l (ih hx) hy)

theorem lc_eq_bot {r : ℕ} (h : ∀ l : List (QMat d), r ≤ l.length → (∀ x ∈ l, x ∈ R) → l.prod = 0) :
    lc R r = ⊥ :=
  eq_bot_iff.2 ((lc_le_wd r).trans (Submodule.span_le.2 (by
    rintro _ ⟨l, hk, hl, rfl⟩
    exact h l (by omega) hl)))

theorem lc_succ_le (hR : bS R R ≤ R) (k : ℕ) : lc R (k + 1) ≤ lc R k := by
  induction k with
  | zero => exact hR
  | succ k ih => exact Submodule.map₂_le_map₂_left ih

theorem lc_le (hR : bS R R ≤ R) (k : ℕ) : lc R k ≤ R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (lc_succ_le hR k).trans ih

/-- `[F k, [R, R]] ≤ F (k+2)`. -/
theorem bq_mem_lc2 {k : ℕ} {x y : QMat d} (hx : x ∈ lc R k) (hy : y ∈ lc R 1) :
    bq x y ∈ lc R (k + 2) := by
  refine (bS_le (C := (lc R (k + 2)).comap (bB d x)) fun a ha b hb => ?_) hy
  change bq x (bq a b) ∈ lc R (k + 2)
  rw [bq_jac, bq_skew a (bq x b), ← sub_eq_add_neg]
  exact sub_mem (mem_bS (mem_bS hx ha) hb) (mem_bS (mem_bS hx hb) ha)

/-! ### Differentiating conjugation -/

/-- Conjugation as an operator. -/
def cj (g : GL (Fin d) ℚ) : Module.End ℚ (QMat d) :=
  ProductTheory.conjL (g : QMat d) ((g⁻¹ : GL (Fin d) ℚ) : QMat d)

theorem cj_apply (g : GL (Fin d) ℚ) (x : QMat d) : cj g x = AdQ g x := rfl

/-- The operator `x ↦ x ij • single kl 1`. -/
def opU (ij kl : Fin d × Fin d) : Module.End ℚ (QMat d) :=
  (entryLinearMap ℚ ℚ ij.1 ij.2).smulRight (single kl.1 kl.2 1)

theorem end_eq_sum (T : Module.End ℚ (QMat d)) :
    T = ∑ t : (Fin d × Fin d) × (Fin d × Fin d),
      T (single t.1.1 t.1.2 1) t.2.1 t.2.2 • opU t.1 t.2 := by
  refine LinearMap.ext fun x => ?_
  conv_lhs => rw [Calculus.Ad.mat_eq_sum x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Calculus.Ad.mat_eq_sum (T (single i j 1))]
  simp only [smul_sum, smul_smul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  change _ = _ • (x i j • single k l (1 : ℚ))
  rw [smul_smul, mul_comm]

/-- The span of the operators `Ad g - 1`. -/
def ops (Γ : Subgroup (GL (Fin d) ℚ)) : Submodule ℚ (Module.End ℚ (QMat d)) :=
  Submodule.span ℚ (Set.range fun g : Γ => cj g - 1)

/-- `ad y` lies in the span of the operators `Ad g - 1`. -/
theorem ad_mem_ops {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) {y : QMat d}
    (hy : y ∈ lieQ Γ) : bB d y ∈ ops Γ := mem_of_dual fun l hl => by
  let I := (Fin d × Fin d) × (Fin d × Fin d)
  let w : I → QMat d := fun t => single t.1.1 t.1.2 1
  let f : I → QMat d →ₗ[ℚ] ℚ := fun t => entryLinearMap ℚ ℚ t.2.1 t.2.2
  let a : I → ℚ := fun t => l (opU t.1 t.2)
  have hexp : ∀ T : Module.End ℚ (QMat d), l T = ∑ t : I, a t * f t (T (w t)) := fun T => by
    conv_lhs => rw [end_eq_sum T]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun t _ => mul_comm _ _
  let F : QPoly d := ∑ t : I, C (a t) * adP (w t) (f t)
  have hF : MVan (mq Γ) F := mvan_mq.2 fun g hg => by
    rw [← hl _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩), hexp]
    simp only [F, map_sum, map_mul, ProductTheory.ev_C, ev_adP _ _ (Units.mul_inv g),
      det_eq_one hc hg, one_mul]
    rfl
  have h2 : ∑ t : I, PowerSeries.C (a t) *
      _root_.ProductTheory.evS (adS y (w t)) (ProductTheory.linP (f t) - C (f t (w t))) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (det_expS_ne y)
    rw [← evS_expS_eq_zero (mgrpQ Γ) (mgrpQ Γ).one hy hF, mul_sum]
    simp only [F, map_sum, map_mul, ProductTheory.evS_C, evS_adP, mul_left_comm]
  rw [hexp, ← map_zero (PowerSeries.coeff (R := ℚ) 1), ← h2, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [PowerSeries.coeff_C_mul, AdSys.coeff_one_evS_adP]
  rfl

/-! ### The setting -/

/-- A linear section of a surjection from a subspace. -/
theorem exists_sec {D : ℕ} {L : Submodule ℚ (QMat d)} {π : QMat d →ₗ[ℚ] QVec D}
    (h : ∀ y, ∃ x ∈ L, π x = y) : ∃ σ : QVec D →ₗ[ℚ] QMat d, (∀ y, σ y ∈ L) ∧ ∀ y, π (σ y) = y := by
  obtain ⟨s, hs⟩ := (π ∘ₗ L.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun y => let ⟨x, hx, e⟩ := h y; ⟨⟨x, hx⟩, e⟩)
  exact ⟨L.subtype ∘ₗ s, fun y => (s y).2, fun y => LinearMap.congr_fun hs y⟩

/-- The linear extension of a family. -/
def ext {D : ℕ} (X : Fin D → QMat d) : QVec D →ₗ[ℚ] QMat d := Fintype.linearCombination ℚ X

theorem ext_apply {D : ℕ} (X : Fin D → QMat d) (e : QVec D) : ext X e = ∑ i, e i • X i :=
  Fintype.linearCombination_apply ..

theorem ext_eb {D : ℕ} (X : Fin D → QMat d) (i : Fin D) : ext X (Pi.single i 1) = X i := by
  simp [ext]

theorem ext_mem {D : ℕ} {X : Fin D → QMat d} (h : ∀ i, X i ∈ A) (e : QVec D) : ext X e ∈ A := by
  rw [ext_apply]; exact sum_mem fun i _ => A.smul_mem _ (h i)

/-- A perfect group whose Lie algebra projects onto `𝔤` with nilpotent kernel. -/
structure RadSys {d : ℕ} (Γ : Subgroup (GL (Fin d) ℚ)) (𝔤 : LieModel)
    (π : QMat d →ₗ[ℚ] QVec 𝔤.D) : Prop where
  conn : ConnPerfect Γ
  surj : ∀ y, ∃ x ∈ lieQ Γ, π x = y
  lie : ∀ x ∈ lieQ Γ, ∀ y ∈ lieQ Γ, π (bq x y) = bk (π x) (π y)
  ad : ∀ g ∈ Γ, ∀ x ∈ lieQ Γ, ∀ y ∈ lieQ Γ, π x = π y → π (AdQ g x) = π (AdQ g y)
  nil : ∃ r : ℕ, ∀ l : List (QMat d), r ≤ l.length →
    (∀ x ∈ l, x ∈ lieQ Γ ∧ π x = 0) → l.prod = 0

variable (Γ : Subgroup (GL (Fin d) ℚ)) {𝔤 : LieModel} (π : QMat d →ₗ[ℚ] QVec 𝔤.D) in
/-- The kernel of `π` on the Lie algebra. -/
def rad : Submodule ℚ (QMat d) := lieQ Γ ⊓ LinearMap.ker π

namespace RadSys
variable {Γ : Subgroup (GL (Fin d) ℚ)} {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D}
  (S : RadSys Γ 𝔤 π)

/-- A linear section. -/
def σ : QVec 𝔤.D →ₗ[ℚ] QMat d := (exists_sec S.surj).choose

theorem σ_mem (y : QVec 𝔤.D) : S.σ y ∈ lieQ Γ := (exists_sec S.surj).choose_spec.1 y
@[simp] theorem π_σ (y : QVec 𝔤.D) : π (S.σ y) = y := (exists_sec S.surj).choose_spec.2 y

theorem mem_rad {x : QMat d} : x ∈ rad Γ π ↔ x ∈ lieQ Γ ∧ π x = 0 := Iff.rfl

theorem sub_mem_rad {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ lieQ Γ) (h : π x = π y) :
    x - y ∈ rad Γ π := mem_rad.2 ⟨sub_mem hx hy, by rw [map_sub, h, sub_self]⟩

theorem sub_σ_mem {x : QMat d} (hx : x ∈ lieQ Γ) : x - S.σ (π x) ∈ rad Γ π :=
  sub_mem_rad hx (S.σ_mem _) (S.π_σ _).symm

include S in
theorem bq_mem_rad {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ rad Γ π) : bq x y ∈ rad Γ π :=
  mem_rad.2 ⟨brQ_mem hx hy.1, by
    rw [S.lie x hx y hy.1, LinearMap.mem_ker.1 hy.2]
    simp [bk]⟩

include S in
theorem bq_mem_rad' {x y : QMat d} (hx : x ∈ rad Γ π) (hy : y ∈ lieQ Γ) : bq x y ∈ rad Γ π := by
  rw [bq_skew]; exact neg_mem (S.bq_mem_rad hy hx)

include S in
theorem bS_rad_le : bS (rad Γ π) (rad Γ π) ≤ rad Γ π := bS_le fun _ hx _ hy => S.bq_mem_rad hx.1 hy

include S in
theorem exists_lc_bot : ∃ r, lc (rad Γ π) r = ⊥ :=
  let ⟨r, h⟩ := S.nil; ⟨r, lc_eq_bot h⟩

theorem def_mem (x y : QVec 𝔤.D) : bq (S.σ x) (S.σ y) - S.σ (bk x y) ∈ rad Γ π :=
  sub_mem_rad (brQ_mem (S.σ_mem x) (S.σ_mem y)) (S.σ_mem _) (by
    rw [S.lie _ (S.σ_mem x) _ (S.σ_mem y)]; simp)

/-! ### `R = [L, R]` -/

/-- The defect of the section, seen through `Q`. -/
def coc (Q : QMat d →ₗ[ℚ] QMat d) : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] QMat d :=
  LinearMap.mk₂ ℚ (fun x y => Q (bq (S.σ x) (S.σ y) - S.σ (bk x y)))
    (fun _ _ _ => by simp only [bk_add_l, map_add, bq_add_l, map_sub]; abel)
    (fun _ _ _ => by simp only [bk_smul_l, map_smul, bq_smul_l, ← smul_sub])
    (fun _ _ _ => by simp only [bk, mulVec_add, map_add, bq_add_r, map_sub]; abel)
    (fun _ _ _ => by simp only [bk, mulVec_smul, map_smul, bq_smul_r, ← smul_sub])

theorem coc_apply (Q : QMat d →ₗ[ℚ] QMat d) (x y : QVec 𝔤.D) :
    S.coc Q x y = Q (bq (S.σ x) (S.σ y) - S.σ (bk x y)) := rfl

theorem cyc_aux {a b c a' b' c' : QMat d} (h : a + b + c = 0) (h' : a' + b' + c' = 0) :
    a - a' + (b - b') + (c - c') = 0 := by
  have : a - a' + (b - b') + (c - c') = (a + b + c) - (a' + b' + c') := by abel
  rw [this, h, h', sub_zero]

theorem cyc_aux' {V : Type*} [AddCommGroup V] (a b : V) : a + -(a + b) + - -b = 0 := by abel

include S in
/-- The radical is generated by brackets with the whole algebra. -/
theorem rad_le_bS : rad Γ π ≤ bS (lieQ Γ) (rad Γ π) := by
  set N := bS (lieQ Γ) (rad Γ π)
  have hN : N ≤ rad Γ π := bS_le fun _ hx _ hy => S.bq_mem_rad hx hy
  obtain ⟨P, hP, hP'⟩ := exists_proj N
  obtain ⟨P', hP2, hP2'⟩ := exists_proj (rad Γ π)
  let Q : QMat d →ₗ[ℚ] QMat d := P' - P ∘ₗ P'
  have hQ : ∀ x ∈ rad Γ π, x - Q x ∈ N := fun x hx => by
    change x - (P' x - P (P' x)) ∈ N
    rw [hP2' x hx, sub_sub_cancel]; exact hP x
  have hQ0 : ∀ x ∈ N, Q x = 0 := fun x hx => by
    change P' x - P (P' x) = 0
    rw [hP2' x (hN hx), hP' x hx, sub_self]
  have hQR : ∀ x, Q x ∈ rad Γ π := fun x => sub_mem (hP2 x) (hN (hP _))
  have hcoc : Coc2 (0 : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ (QMat d)) (S.coc Q) := by
    refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · rw [coc_apply, coc_apply, ← map_neg, bq_skew, bk_skew x y, map_neg]; congr 1; abel
    · have key : ∀ x y z, S.coc Q (bk x y) z =
          Q (bq (bq (S.σ x) (S.σ y)) (S.σ z)) - Q (S.σ (bk (bk x y) z)) := fun x y z => by
        have : Q (bq (bq (S.σ x) (S.σ y) - S.σ (bk x y)) (S.σ z)) = 0 :=
          hQ0 _ (bS_comm _ _ (mem_bS (S.def_mem x y) (S.σ_mem z)))
        rw [bq_sub_l, map_sub, sub_eq_zero] at this
        rw [coc_apply, map_sub, this]
      have j1 : bq (bq (S.σ x) (S.σ y)) (S.σ z) + bq (bq (S.σ y) (S.σ z)) (S.σ x) +
          bq (bq (S.σ z) (S.σ x)) (S.σ y) = 0 := by simp only [bq]; noncomm_ring
      have j2 : bk (bk x y) z + bk (bk y z) x + bk (bk z x) y = 0 := by
        rw [bk_skew (bk y z) x, bk_jacobi x y z, bk_skew z x, Expansion.Alg.bk_neg_l,
          bk_skew (bk x z) y]
        exact cyc_aux' _ _
      have k1 := congrArg Q j1
      have k2 := congrArg (fun v => Q (S.σ v)) j2
      simp only [map_add, map_zero] at k1 k2
      simp only [key, LinearMap.zero_apply, add_zero]
      rw [eq_comm]; exact cyc_aux k1 k2
  obtain ⟨ψ, hψ⟩ := whitehead2_zero hcoc fun _ _ _ => rfl
  let τ : QVec 𝔤.D →ₗ[ℚ] QMat d := S.σ - Q ∘ₗ ψ
  have hτ : ∀ x, τ x = S.σ x - Q (ψ x) := fun _ => rfl
  have hπ : ∀ x, π (τ x) = x := fun x => by
    rw [hτ, map_sub, S.π_σ, LinearMap.mem_ker.1 (hQR _).2, sub_zero]
  have hτL : ∀ x, τ x ∈ lieQ Γ := fun x => sub_mem (S.σ_mem x) (mem_rad.1 (hQR (ψ x))).1
  have hL : ∀ x ∈ lieQ Γ, x - τ (π x) ∈ rad Γ π := fun x hx =>
    sub_mem_rad hx (hτL _) (hπ _).symm
  have hbr : ∀ x y, bq (τ x) (τ y) - τ (bk x y) ∈ N := fun x y => by
    have h1 := S.def_mem x y
    have h2 := hQ _ h1
    have h3 : Q (bq (S.σ x) (S.σ y) - S.σ (bk x y)) = -Q (ψ (bk x y)) := by
      have := hψ x y
      rw [coc_apply] at this
      have e : Q (Q (bq (S.σ x) (S.σ y) - S.σ (bk x y))) = Q (bq (S.σ x) (S.σ y) - S.σ (bk x y)) := by
        have := hQ0 _ h2
        rw [map_sub, sub_eq_zero] at this; exact this.symm
      rw [← e, this, map_neg]
    have h4 : bq (S.σ x) (Q (ψ y)) ∈ N := mem_bS (S.σ_mem x) (hQR _)
    have h5 : bq (Q (ψ x)) (τ y) ∈ N :=
      bS_comm _ _ (mem_bS (hQR _) (hτL y))
    have e : bq (τ x) (τ y) - τ (bk x y) = (bq (S.σ x) (S.σ y) - S.σ (bk x y) -
        Q (bq (S.σ x) (S.σ y) - S.σ (bk x y))) - bq (S.σ x) (Q (ψ y)) - bq (Q (ψ x)) (τ y) := by
      rw [h3, hτ x, bq_sub_l, hτ y, bq_sub_r, hτ (bk x y)]; abel
    rw [e]; exact sub_mem (sub_mem h2 h4) h5
  have hall : brSpan (lieQ Γ) ≤ LinearMap.range τ ⊔ N := brSpan_le fun x hx y hy => by
    refine Submodule.mem_sup.2 ⟨τ (bk (π x) (π y)), ⟨_, rfl⟩, bq x y - τ (bk (π x) (π y)), ?_,
      add_sub_cancel _ _⟩
    have h1 : bq (x - τ (π x)) y ∈ N := bS_comm _ _ (mem_bS (hL x hx) hy)
    have h2 : bq (τ (π x)) (y - τ (π y)) ∈ N :=
      mem_bS (hτL _) (hL y hy)
    have := add_mem (add_mem h1 h2) (hbr (π x) (π y))
    rw [bq_sub_l, bq_sub_r] at this
    convert this using 1; abel
  intro x hx
  obtain ⟨_, ⟨v, rfl⟩, n, hn, rfl⟩ := Submodule.mem_sup.1 (hall (lieQ_le_brSpan S.conn hx.1))
  have : v = 0 := by
    have := LinearMap.mem_ker.1 hx.2
    rwa [map_add, hπ, LinearMap.mem_ker.1 (hN hn).2, add_zero] at this
  rwa [this, map_zero, zero_add]

/-! ### Certificates for the first layer -/

/-- `X` lifts the standard basis. -/
def IsLift (X : Fin 𝔤.D → QMat d) : Prop := ∀ i, X i ∈ lieQ Γ ∧ π (X i) = Pi.single i 1

theorem IsLift.mem {X : Fin 𝔤.D → QMat d} (h : IsLift (Γ := Γ) (π := π) X) (e : QVec 𝔤.D) :
    ext X e ∈ lieQ Γ := ext_mem (fun i => (h i).1) e

theorem IsLift.π_ext {X : Fin 𝔤.D → QMat d} (h : IsLift (Γ := Γ) (π := π) X) (e : QVec 𝔤.D) :
    π (ext X e) = e := by
  conv_rhs => rw [Calculus.Ad.vec_eq_sum e]
  simp only [ext_apply, map_sum, map_smul, fun i => (h i).2]

/-- The displacement of the `i`-th lift under `T`, as a function of the lifts. -/
def disp (i : Fin 𝔤.D) : Module.End ℚ (QMat d) →ₗ[ℚ] ((Fin 𝔤.D → QMat d) → QMat d) where
  toFun T X := T (X i) - ext X (π (T (S.σ (Pi.single i 1))))
  map_add' T T' := by ext X : 1; simp only [LinearMap.add_apply, map_add, Pi.add_apply]; abel
  map_smul' c T := by ext X : 1; simp [smul_sub]

theorem disp_apply (i : Fin 𝔤.D) (T : Module.End ℚ (QMat d)) (X : Fin 𝔤.D → QMat d) :
    S.disp i T X = T (X i) - ext X (π (T (S.σ (Pi.single i 1)))) := rfl

/-- One term of a certificate: `a • (Ad g (X i) - X i - ext X e)`. -/
abbrev Term (d D : ℕ) := ℚ × GL (Fin d) ℚ × Fin D × QVec D

/-- The value of a certificate. -/
def evC {D : ℕ} (c : List (Term d D)) (X : Fin D → QMat d) : QMat d :=
  (c.map fun t => t.1 • (AdQ t.2.1 (X t.2.2.1) - X t.2.2.1 - ext X t.2.2.2)).sum

variable (Γ π) in
/-- Every term of the certificate lies in the radical. -/
def GoodC (c : List (Term d 𝔤.D)) : Prop :=
  ∀ t ∈ c, t.2.1 ∈ Γ ∧ ∀ x ∈ lieQ Γ, π x = Pi.single t.2.2.1 1 →
    π (AdQ t.2.1 x - x) = t.2.2.2

theorem evC_append {D : ℕ} (c c' : List (Term d D)) (X : Fin D → QMat d) :
    evC (c ++ c') X = evC c X + evC c' X := by simp [evC]

theorem evC_scale {D : ℕ} (r : ℚ) (c : List (Term d D)) (X : Fin D → QMat d) :
    evC (c.map fun t => (r * t.1, t.2)) X = r • evC c X := by
  induction c with
  | nil => simp [evC]
  | cons t c ih =>
    simp only [evC, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

theorem GoodC.scale {c : List (Term d 𝔤.D)} (h : GoodC Γ π c) (r : ℚ) :
    GoodC Γ π (c.map fun t => (r * t.1, t.2)) := fun t ht => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  exact h u hu

theorem GoodC.append {c c' : List (Term d 𝔤.D)} (h : GoodC Γ π c) (h' : GoodC Γ π c') :
    GoodC Γ π (c ++ c') := fun t ht => (List.mem_append.1 ht).elim (h t) (h' t)

variable (Γ π) in
/-- The elements of the radical that are, modulo `[R, R]`, the value of a fixed certificate
at every family of lifts. -/
def cert : Submodule ℚ (QMat d) where
  carrier := {v | ∃ c : List (Term d 𝔤.D), GoodC Γ π c ∧
    ∀ X, IsLift (Γ := Γ) (π := π) X → evC c X - v ∈ lc (rad Γ π) 1}
  add_mem' := by
    rintro v v' ⟨c, g, hc⟩ ⟨c', g', hc'⟩
    refine ⟨c ++ c', g.append g', fun X hX => ?_⟩
    rw [evC_append, add_sub_add_comm]; exact add_mem (hc X hX) (hc' X hX)
  zero_mem' := ⟨[], fun _ h => by simp at h, fun X _ => by simp [evC]⟩
  smul_mem' r v := by
    rintro ⟨c, g, hc⟩
    exact ⟨_, g.scale r, fun X hX => by
      rw [evC_scale, ← smul_sub]; exact Submodule.smul_mem _ _ (hc X hX)⟩

theorem exists_comb_disp (i : Fin 𝔤.D) {T : Module.End ℚ (QMat d)} (hT : T ∈ ops Γ) :
    ∃ c : List (Term d 𝔤.D), GoodC Γ π c ∧ ∀ X, evC c X = S.disp i T X := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨g, rfl⟩ := hT
    refine ⟨[(1, g, i, π (AdQ g (S.σ (Pi.single i 1)) - S.σ (Pi.single i 1)))], ?_, fun X => ?_⟩
    · intro t ht
      rw [List.mem_singleton.1 ht]
      refine ⟨g.2, fun x hx e => ?_⟩
      change π (AdQ g x - x) = π (AdQ g (S.σ (Pi.single i 1)) - S.σ (Pi.single i 1))
      rw [← S.π_σ (Pi.single i 1)] at e
      rw [map_sub, map_sub, S.ad g g.2 x hx _ (S.σ_mem _) e, e]
    · simp only [evC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul]
      rfl
  | zero => exact ⟨[], fun _ h => by simp at h, fun X => by simp [evC]⟩
  | add T T' _ _ h h' =>
    obtain ⟨c, g, h⟩ := h
    obtain ⟨c', g', h'⟩ := h'
    exact ⟨c ++ c', g.append g', fun X => by rw [evC_append, h, h', map_add, Pi.add_apply]⟩
  | smul r T _ h =>
    obtain ⟨c, g, h⟩ := h
    exact ⟨_, g.scale r, fun X => by rw [evC_scale, h, map_smul, Pi.smul_apply]⟩

theorem bq_mem_cert {w : QMat d} (hw : w ∈ rad Γ π) (i : Fin 𝔤.D) :
    bq w (S.σ (Pi.single i 1)) ∈ cert Γ π := by
  obtain ⟨c, g, h⟩ := S.exists_comb_disp i (ad_mem_ops S.conn hw.1)
  have h0 : π (bB d w (S.σ (Pi.single i 1))) = 0 := (S.bq_mem_rad' hw (S.σ_mem _)).2
  refine ⟨c, g, fun X hX => ?_⟩
  rw [h, disp_apply, h0, map_zero, sub_zero]
  change bq w (X i) - _ ∈ _
  rw [← bq_sub_r]
  exact mem_bS hw (sub_mem_rad (hX i).1 (S.σ_mem _) (by rw [(hX i).2, S.π_σ]))

theorem lc1_le_cert : lc (rad Γ π) 1 ≤ cert Γ π := fun v hv =>
  ⟨[], fun _ h => by simp at h, fun X _ => by simpa [evC] using neg_mem hv⟩

include S in
/-- Every element of the radical has a certificate modulo `[R, R]`. -/
theorem rad_le_cert : rad Γ π ≤ cert Γ π := by
  refine S.rad_le_bS.trans ((bS_comm _ _).trans (bS_le fun w hw y hy => ?_))
  have h1 : bq w (y - S.σ (π y)) ∈ cert Γ π := lc1_le_cert (mem_bS hw (S.sub_σ_mem hy))
  have h2 : bq w (S.σ (π y)) ∈ cert Γ π := by
    rw [Calculus.Ad.vec_eq_sum (π y), map_sum, bq_sum_r]
    refine sum_mem fun i _ => ?_
    rw [map_smul, bq_smul_r]; exact Submodule.smul_mem _ _ (S.bq_mem_cert hw i)
  have := add_mem h1 h2
  rwa [← bq_add_r, sub_add_cancel] at this

include S in
theorem exists_cert {v : QMat d} (hv : v ∈ rad Γ π) :
    ∃ c : List (Term d 𝔤.D), GoodC Γ π c ∧
      ∀ X, IsLift (Γ := Γ) (π := π) X → evC c X - v ∈ lc (rad Γ π) 1 := rad_le_cert S hv

end RadSys

end

end ModelSetup.PO
